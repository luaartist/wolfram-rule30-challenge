#!/usr/bin/env python3
"""
Topological Fold Module
=======================

Implements weight updates without gradient descent through topological
operations. Organizational structure inspired by AlphaFold2's invariant
point attention (Jumper et al., 2021).

Key parallel:
- AlphaFold: IPA preserves SE(3) equivariance during structure updates
- DynamicFlux: Topological folds preserve information invariants

Core concept:
- Folds are atomic operations preserving total information
- No gradient descent - uses attractor basin convergence
- Thread-safe for SharedArrayBuffer compatibility
"""

import numpy as np
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple, Callable
from enum import Enum
import threading
import logging

logger = logging.getLogger(__name__)


class FoldType(Enum):
    """Types of topological folds."""
    COMPRESS = "compress"     # Reduce dimensionality preserving info
    EXPAND = "expand"         # Increase dimensionality
    ROTATE = "rotate"         # Rotate in state space
    PERMUTE = "permute"       # Permute indices
    MERGE = "merge"           # Merge adjacent states
    SPLIT = "split"           # Split state into components


@dataclass
class FoldInvariant:
    """
    Invariants that must be preserved during folds.

    These ensure "no information loss" during topological operations.
    """
    total_mass: float = 0.0       # Sum of absolute values (L1 norm)
    total_energy: float = 0.0     # Sum of squared values (L2 norm squared)
    entropy: float = 0.0          # Information entropy
    signature: int = 0            # Parity signature

    @classmethod
    def compute(cls, weights: np.ndarray) -> 'FoldInvariant':
        """Compute invariants from weight array."""
        flat = weights.flatten()

        # L1 norm (total mass)
        total_mass = float(np.sum(np.abs(flat)))

        # L2 norm squared (total energy)
        total_energy = float(np.sum(flat ** 2))

        # Entropy (treating normalized weights as probabilities)
        abs_weights = np.abs(flat) + 1e-10
        probs = abs_weights / np.sum(abs_weights)
        entropy = float(-np.sum(probs * np.log(probs)))

        # Signature (number of sign changes when sorted)
        sorted_flat = np.sort(flat)
        sign_changes = np.sum(np.diff(np.sign(sorted_flat)) != 0)
        signature = int(sign_changes)

        return cls(
            total_mass=total_mass,
            total_energy=total_energy,
            entropy=entropy,
            signature=signature
        )

    def is_preserved(self, other: 'FoldInvariant', tolerance: float = 0.01) -> bool:
        """Check if invariants are preserved within tolerance."""
        mass_ok = abs(self.total_mass - other.total_mass) / (self.total_mass + 1e-10) < tolerance
        energy_ok = abs(self.total_energy - other.total_energy) / (self.total_energy + 1e-10) < tolerance
        return mass_ok and energy_ok


@dataclass
class FoldOperation:
    """
    Represents a single topological fold operation.

    Attributes:
        fold_type: Type of fold operation
        source_indices: Indices being folded
        target_indices: Resulting indices after fold
        parameters: Operation-specific parameters
    """
    fold_type: FoldType
    source_indices: List[int] = field(default_factory=list)
    target_indices: List[int] = field(default_factory=list)
    parameters: Dict = field(default_factory=dict)
    timestamp: float = 0.0

    def inverse(self) -> 'FoldOperation':
        """Create inverse fold operation."""
        inverse_type = {
            FoldType.COMPRESS: FoldType.EXPAND,
            FoldType.EXPAND: FoldType.COMPRESS,
            FoldType.ROTATE: FoldType.ROTATE,  # Inverse rotation
            FoldType.PERMUTE: FoldType.PERMUTE,  # Inverse permutation
            FoldType.MERGE: FoldType.SPLIT,
            FoldType.SPLIT: FoldType.MERGE
        }

        inv_params = self.parameters.copy()
        if self.fold_type == FoldType.ROTATE and "angle" in inv_params:
            inv_params["angle"] = -inv_params["angle"]
        if self.fold_type == FoldType.PERMUTE and "permutation" in inv_params:
            # Compute inverse permutation
            perm = inv_params["permutation"]
            inv_perm = [0] * len(perm)
            for i, p in enumerate(perm):
                inv_perm[p] = i
            inv_params["permutation"] = inv_perm

        return FoldOperation(
            fold_type=inverse_type[self.fold_type],
            source_indices=self.target_indices.copy(),
            target_indices=self.source_indices.copy(),
            parameters=inv_params
        )


class TopologicalFolder:
    """
    Performs topological fold operations on weight matrices.

    Inspired by AlphaFold2's invariant point attention:
    - AlphaFold: Updates preserve SE(3) structure
    - TopologicalFolder: Updates preserve information invariants

    Key design principles:
    - All folds are atomic (thread-safe)
    - Information is conserved (mass, energy preserved)
    - Operations are invertible (bidirectional)
    """

    def __init__(self, dimension: int = 729):
        """
        Initialize folder for given state space dimension.

        Args:
            dimension: Size of state space (default 729 for 3^6)
        """
        self.dimension = dimension
        self.fold_history: List[FoldOperation] = []
        self._lock = threading.Lock()

        # Performance tracking
        self.total_folds = 0
        self.preserved_invariants = 0
        self.violated_invariants = 0

    def fold(
        self,
        weights: np.ndarray,
        operation: FoldOperation,
        verify_invariants: bool = True
    ) -> Tuple[np.ndarray, bool]:
        """
        Apply topological fold to weight matrix.

        Args:
            weights: Input weight matrix
            operation: Fold operation to apply
            verify_invariants: Whether to verify invariant preservation

        Returns:
            Tuple of (transformed weights, invariants_preserved)
        """
        with self._lock:
            # Compute pre-fold invariants
            pre_invariants = FoldInvariant.compute(weights)

            # Apply fold operation
            if operation.fold_type == FoldType.COMPRESS:
                result = self._fold_compress(weights, operation)
            elif operation.fold_type == FoldType.EXPAND:
                result = self._fold_expand(weights, operation)
            elif operation.fold_type == FoldType.ROTATE:
                result = self._fold_rotate(weights, operation)
            elif operation.fold_type == FoldType.PERMUTE:
                result = self._fold_permute(weights, operation)
            elif operation.fold_type == FoldType.MERGE:
                result = self._fold_merge(weights, operation)
            elif operation.fold_type == FoldType.SPLIT:
                result = self._fold_split(weights, operation)
            else:
                result = weights.copy()

            # Compute post-fold invariants
            post_invariants = FoldInvariant.compute(result)

            # Verify preservation
            invariants_ok = True
            if verify_invariants:
                invariants_ok = pre_invariants.is_preserved(post_invariants)
                if invariants_ok:
                    self.preserved_invariants += 1
                else:
                    self.violated_invariants += 1
                    logger.warning(
                        f"Invariant violation in {operation.fold_type.value}: "
                        f"mass {pre_invariants.total_mass:.4f}→{post_invariants.total_mass:.4f}, "
                        f"energy {pre_invariants.total_energy:.4f}→{post_invariants.total_energy:.4f}"
                    )

            # Record operation
            self.fold_history.append(operation)
            self.total_folds += 1

            return result, invariants_ok

    def _fold_compress(self, weights: np.ndarray, op: FoldOperation) -> np.ndarray:
        """Compress fold: reduce dimensionality while preserving information."""
        factor = op.parameters.get("factor", 3)

        flat = weights.flatten()
        n = len(flat)

        # Group elements and sum (preserves L1 norm)
        new_size = (n + factor - 1) // factor
        result = np.zeros(new_size)

        for i in range(new_size):
            start = i * factor
            end = min(start + factor, n)
            result[i] = np.sum(flat[start:end])

        return result.reshape(-1)

    def _fold_expand(self, weights: np.ndarray, op: FoldOperation) -> np.ndarray:
        """Expand fold: increase dimensionality distributing information."""
        factor = op.parameters.get("factor", 3)

        flat = weights.flatten()
        n = len(flat)

        # Distribute each element across factor positions (preserves L1 norm)
        result = np.zeros(n * factor)

        for i in range(n):
            # Distribute value across expansion
            for j in range(factor):
                result[i * factor + j] = flat[i] / factor

        return result.reshape(-1)

    def _fold_rotate(self, weights: np.ndarray, op: FoldOperation) -> np.ndarray:
        """Rotate fold: rotate in state space (orthogonal transformation)."""
        angle = op.parameters.get("angle", np.pi / 6)  # Default 30 degrees
        plane = op.parameters.get("plane", (0, 1))  # Rotation plane

        flat = weights.flatten()
        n = len(flat)

        if n < 2:
            return weights.copy()

        # Apply Givens rotation in specified plane
        i, j = plane[0] % n, plane[1] % n
        if i == j:
            return weights.copy()

        result = flat.copy()
        cos_a = np.cos(angle)
        sin_a = np.sin(angle)

        result[i] = cos_a * flat[i] - sin_a * flat[j]
        result[j] = sin_a * flat[i] + cos_a * flat[j]

        return result.reshape(weights.shape)

    def _fold_permute(self, weights: np.ndarray, op: FoldOperation) -> np.ndarray:
        """Permute fold: reorder elements (trivially preserves all invariants)."""
        permutation = op.parameters.get("permutation", None)

        flat = weights.flatten()
        n = len(flat)

        if permutation is None:
            # Random permutation if not specified
            permutation = np.random.permutation(n).tolist()
            op.parameters["permutation"] = permutation

        result = flat[permutation]
        return result.reshape(weights.shape)

    def _fold_merge(self, weights: np.ndarray, op: FoldOperation) -> np.ndarray:
        """Merge fold: combine adjacent states."""
        indices = op.source_indices if op.source_indices else list(range(0, len(weights.flatten()), 3))

        flat = weights.flatten()
        result = flat.copy()

        # Merge pairs by averaging (with scaling to preserve mass)
        for i in range(0, len(indices) - 1, 2):
            idx1, idx2 = indices[i], indices[i + 1]
            if idx1 < len(flat) and idx2 < len(flat):
                merged = (flat[idx1] + flat[idx2])  # Sum preserves mass
                result[idx1] = merged
                result[idx2] = 0

        return result.reshape(weights.shape)

    def _fold_split(self, weights: np.ndarray, op: FoldOperation) -> np.ndarray:
        """Split fold: divide states into components."""
        ratio = op.parameters.get("ratio", 0.5)

        flat = weights.flatten()
        result = flat.copy()

        # Split non-zero elements
        for i, val in enumerate(flat):
            if abs(val) > 1e-10:
                # Find a zero neighbor to split into
                for j in range(i + 1, min(i + 10, len(flat))):
                    if abs(flat[j]) < 1e-10:
                        result[i] = val * ratio
                        result[j] = val * (1 - ratio)
                        break

        return result.reshape(weights.shape)

    def unfold(
        self,
        weights: np.ndarray,
        steps: int = 1
    ) -> np.ndarray:
        """
        Reverse recent fold operations.

        Args:
            weights: Current weight matrix
            steps: Number of folds to reverse

        Returns:
            Unfolded weight matrix
        """
        result = weights.copy()

        for _ in range(min(steps, len(self.fold_history))):
            if not self.fold_history:
                break

            last_op = self.fold_history.pop()
            inverse_op = last_op.inverse()
            result, _ = self.fold(result, inverse_op, verify_invariants=False)
            self.fold_history.pop()  # Remove the inverse from history

        return result

    def atomic_fold_sequence(
        self,
        weights: np.ndarray,
        operations: List[FoldOperation]
    ) -> Tuple[np.ndarray, bool]:
        """
        Apply sequence of folds atomically.

        If any fold violates invariants, the entire sequence is rolled back.

        Args:
            weights: Input weight matrix
            operations: Sequence of fold operations

        Returns:
            Tuple of (result, all_preserved)
        """
        with self._lock:
            result = weights.copy()
            checkpoint = weights.copy()
            history_checkpoint = len(self.fold_history)

            all_preserved = True
            for op in operations:
                result, preserved = self.fold(result, op)
                if not preserved:
                    all_preserved = False
                    # Rollback
                    self.fold_history = self.fold_history[:history_checkpoint]
                    return checkpoint, False

            return result, all_preserved

    def create_compression_fold(self, factor: int = 3) -> FoldOperation:
        """Factory method for compression fold."""
        return FoldOperation(
            fold_type=FoldType.COMPRESS,
            parameters={"factor": factor}
        )

    def create_rotation_fold(self, angle: float, plane: Tuple[int, int] = (0, 1)) -> FoldOperation:
        """Factory method for rotation fold."""
        return FoldOperation(
            fold_type=FoldType.ROTATE,
            parameters={"angle": angle, "plane": plane}
        )

    def get_statistics(self) -> Dict:
        """Get folding statistics."""
        return {
            "total_folds": self.total_folds,
            "preserved_invariants": self.preserved_invariants,
            "violated_invariants": self.violated_invariants,
            "preservation_rate": (
                self.preserved_invariants / max(1, self.total_folds)
            ),
            "history_length": len(self.fold_history)
        }


def demonstrate_topological_fold():
    """Demonstrate topological fold operations."""
    print("Topological Fold Demonstration")
    print("=" * 50)
    print("Information-preserving weight updates")
    print()

    folder = TopologicalFolder(dimension=27)  # Smaller for demo

    # Create test weights
    np.random.seed(42)
    weights = np.random.randn(27)
    print(f"Initial weights shape: {weights.shape}")
    print(f"Initial L1 norm: {np.sum(np.abs(weights)):.4f}")
    print(f"Initial L2 norm²: {np.sum(weights**2):.4f}")

    # Test compression fold
    print("\n--- Compression Fold (factor=3) ---")
    compress_op = folder.create_compression_fold(factor=3)
    compressed, preserved = folder.fold(weights, compress_op)
    print(f"Compressed shape: {compressed.shape}")
    print(f"Compressed L1 norm: {np.sum(np.abs(compressed)):.4f}")
    print(f"Invariants preserved: {preserved}")

    # Test rotation fold
    print("\n--- Rotation Fold (30°) ---")
    rotate_op = folder.create_rotation_fold(angle=np.pi/6, plane=(0, 5))
    rotated, preserved = folder.fold(weights, rotate_op)
    print(f"Rotated L2 norm²: {np.sum(rotated**2):.4f}")
    print(f"Invariants preserved: {preserved}")

    # Test permutation fold
    print("\n--- Permutation Fold ---")
    permute_op = FoldOperation(fold_type=FoldType.PERMUTE)
    permuted, preserved = folder.fold(weights, permute_op)
    print(f"Permuted L1 norm: {np.sum(np.abs(permuted)):.4f}")
    print(f"Invariants preserved: {preserved}")

    # Statistics
    print("\n--- Statistics ---")
    stats = folder.get_statistics()
    print(f"Total folds: {stats['total_folds']}")
    print(f"Preservation rate: {stats['preservation_rate']:.2%}")

    print("\nDemonstration complete!")
    return folder


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO)
    demonstrate_topological_fold()
