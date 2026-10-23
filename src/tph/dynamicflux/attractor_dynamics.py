#!/usr/bin/env python3
"""
Attractor Basin Dynamics Module
===============================

Implements attractor basin detection and stability analysis for 729-state mesh.
Organizational structure inspired by AlphaFold2's iterative refinement (Jumper et al., 2021).

Key parallel:
- AlphaFold: Iterative refinement converges to stable structure
- DynamicFlux: State trajectories converge to attractor basins

Detection methods:
- DBSCAN clustering for basin identification
- Lyapunov exponents for stability measurement
- Fiedler eigenvalue for mesh connectivity
"""

import numpy as np
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple, Set
from enum import Enum
import logging

logger = logging.getLogger(__name__)


class AttractorType(Enum):
    """Types of attractors in the 729-state space."""
    POINT = "point"           # Fixed point attractor
    LIMIT_CYCLE = "limit_cycle"   # Periodic orbit
    STRANGE = "strange"       # Chaotic attractor
    TRANSIENT = "transient"   # Temporary state (not true attractor)


@dataclass
class AttractorBasin:
    """
    Represents an attractor basin in the 729-state mesh.

    Attributes:
        center: Central state index (0-728)
        basin_states: Set of state indices belonging to this basin
        depth: Basin depth (Lyapunov-based stability metric)
        attractor_type: Classification of attractor behavior
        volume: Estimated basin volume (fraction of state space)
    """
    center: int
    basin_states: Set[int] = field(default_factory=set)
    depth: float = 0.0
    attractor_type: AttractorType = AttractorType.POINT
    volume: float = 0.0
    stability_metric: float = 0.0

    def __post_init__(self):
        if not 0 <= self.center < 729:
            raise ValueError(f"Center must be 0-728, got {self.center}")
        if self.center not in self.basin_states:
            self.basin_states.add(self.center)

    def contains(self, state_index: int) -> bool:
        """Check if state belongs to this basin."""
        return state_index in self.basin_states

    def merge(self, other: 'AttractorBasin') -> 'AttractorBasin':
        """Merge two basins (for hierarchical clustering)."""
        merged_states = self.basin_states.union(other.basin_states)
        # Choose deeper basin as center
        new_center = self.center if self.depth > other.depth else other.center
        return AttractorBasin(
            center=new_center,
            basin_states=merged_states,
            depth=max(self.depth, other.depth),
            attractor_type=self.attractor_type,
            volume=len(merged_states) / 729
        )


@dataclass
class StateTrajectory:
    """Records state evolution for attractor analysis."""
    states: List[int] = field(default_factory=list)
    timestamps: List[float] = field(default_factory=list)

    def add_state(self, state: int, timestamp: float):
        """Add state observation."""
        self.states.append(state)
        self.timestamps.append(timestamp)

    def detect_periodicity(self, min_period: int = 3) -> Optional[int]:
        """Detect if trajectory exhibits periodic behavior."""
        if len(self.states) < min_period * 2:
            return None

        # Check for repeating patterns
        for period in range(min_period, len(self.states) // 2):
            is_periodic = True
            for i in range(period, len(self.states)):
                if self.states[i] != self.states[i - period]:
                    is_periodic = False
                    break
            if is_periodic:
                return period
        return None


class AttractorDetector:
    """
    Detects and analyzes attractor basins in 729-state mesh.

    Inspired by AlphaFold2's structure module iteration:
    - AlphaFold: 8 iterations refine structure toward energy minimum
    - AttractorDetector: Identifies energy minima (attractor basins)

    Methods:
    - DBSCAN clustering for basin identification
    - Lyapunov exponent estimation for stability
    - Monte Carlo basin volume estimation
    """

    TOTAL_STATES = 729  # 3^6

    def __init__(
        self,
        eps: float = 0.5,
        min_samples: int = 3,
        lyapunov_steps: int = 100
    ):
        """
        Initialize attractor detector.

        Args:
            eps: DBSCAN neighborhood radius
            min_samples: Minimum samples for core point
            lyapunov_steps: Steps for Lyapunov estimation
        """
        self.eps = eps
        self.min_samples = min_samples
        self.lyapunov_steps = lyapunov_steps

        # State space representation
        self.state_vectors = self._generate_state_vectors()

        # Detected basins
        self.basins: List[AttractorBasin] = []

        # Transition matrix (for dynamics)
        self.transition_matrix = np.zeros((self.TOTAL_STATES, self.TOTAL_STATES))

        # Fiedler eigenvalue cache
        self._fiedler_cache: Optional[float] = None

    def _generate_state_vectors(self) -> np.ndarray:
        """
        Generate 729 state vectors from base-3 representation.

        Each state maps to 6-dimensional vector in {-1, 0, +1}^6.
        """
        vectors = np.zeros((self.TOTAL_STATES, 6), dtype=np.int8)

        for state_idx in range(self.TOTAL_STATES):
            # Convert to base-3, then map to {-1, 0, +1}
            remaining = state_idx
            for level in range(6):
                digit = remaining % 3
                vectors[state_idx, level] = digit - 1  # Map {0,1,2} → {-1,0,1}
                remaining //= 3

        return vectors

    def record_transition(self, from_state: int, to_state: int, weight: float = 1.0):
        """Record observed state transition for dynamics learning."""
        if 0 <= from_state < self.TOTAL_STATES and 0 <= to_state < self.TOTAL_STATES:
            self.transition_matrix[from_state, to_state] += weight
            self._fiedler_cache = None  # Invalidate cache

    def detect_basins_dbscan(
        self,
        state_observations: np.ndarray,
        metric: str = "euclidean"
    ) -> List[AttractorBasin]:
        """
        Detect attractor basins using DBSCAN clustering.

        This implements a simplified DBSCAN without sklearn dependency.

        Args:
            state_observations: Array of observed state indices
            metric: Distance metric for clustering

        Returns:
            List of detected attractor basins
        """
        if len(state_observations) == 0:
            return []

        # Convert state indices to vectors
        unique_states = np.unique(state_observations)
        vectors = self.state_vectors[unique_states]

        # Compute pairwise distances
        n = len(unique_states)
        distances = np.zeros((n, n))
        for i in range(n):
            for j in range(i + 1, n):
                if metric == "euclidean":
                    dist = np.linalg.norm(vectors[i] - vectors[j])
                elif metric == "hamming":
                    dist = np.sum(vectors[i] != vectors[j]) / 6
                else:
                    dist = np.linalg.norm(vectors[i] - vectors[j])
                distances[i, j] = distances[j, i] = dist

        # Simple DBSCAN implementation
        labels = np.full(n, -1)  # -1 = noise
        cluster_id = 0

        for i in range(n):
            if labels[i] != -1:
                continue

            # Find neighbors
            neighbors = np.where(distances[i] <= self.eps)[0]

            if len(neighbors) < self.min_samples:
                continue  # Not a core point

            # Start new cluster
            labels[i] = cluster_id
            seed_set = list(neighbors)

            while seed_set:
                q = seed_set.pop(0)
                if labels[q] == -1:
                    labels[q] = cluster_id
                elif labels[q] != -1:
                    continue

                q_neighbors = np.where(distances[q] <= self.eps)[0]
                if len(q_neighbors) >= self.min_samples:
                    seed_set.extend(q_neighbors)

            cluster_id += 1

        # Convert clusters to attractor basins
        basins = []
        for cid in range(cluster_id):
            cluster_mask = labels == cid
            cluster_states = set(unique_states[cluster_mask].tolist())

            # Find centroid (closest to mean)
            cluster_vectors = vectors[cluster_mask]
            centroid = np.mean(cluster_vectors, axis=0)
            center_idx = np.argmin(np.linalg.norm(cluster_vectors - centroid, axis=1))
            center_state = unique_states[cluster_mask][center_idx]

            # Estimate depth from cluster tightness
            depth = 1.0 / (np.std(cluster_vectors) + 0.1)

            basin = AttractorBasin(
                center=int(center_state),
                basin_states=cluster_states,
                depth=float(depth),
                attractor_type=AttractorType.POINT,
                volume=len(cluster_states) / self.TOTAL_STATES
            )
            basins.append(basin)

        self.basins = basins
        logger.info(f"Detected {len(basins)} attractor basins via DBSCAN")
        return basins

    def estimate_lyapunov_exponent(
        self,
        trajectory: StateTrajectory,
        perturbation: float = 0.01
    ) -> float:
        """
        Estimate largest Lyapunov exponent from trajectory.

        Negative exponent → stable attractor
        Zero exponent → limit cycle
        Positive exponent → chaos

        Args:
            trajectory: Observed state trajectory
            perturbation: Initial separation magnitude

        Returns:
            Estimated Lyapunov exponent
        """
        if len(trajectory.states) < 10:
            return 0.0

        # Convert trajectory to vectors
        traj_vectors = self.state_vectors[trajectory.states]

        # Estimate local divergence rate
        divergences = []

        for i in range(len(traj_vectors) - 1):
            # Find nearest neighbor at time i
            current = traj_vectors[i]
            distances = np.linalg.norm(traj_vectors - current, axis=1)
            distances[i] = np.inf  # Exclude self

            nearest_idx = np.argmin(distances)
            d0 = distances[nearest_idx]

            if d0 < 1e-10 or i + 1 >= len(traj_vectors) or nearest_idx + 1 >= len(traj_vectors):
                continue

            # Measure divergence after one step
            d1 = np.linalg.norm(traj_vectors[i + 1] - traj_vectors[nearest_idx + 1])

            if d1 > 1e-10:
                divergences.append(np.log(d1 / d0))

        if not divergences:
            return 0.0

        lyapunov = float(np.mean(divergences))
        return lyapunov

    def compute_fiedler_eigenvalue(self) -> float:
        """
        Compute Fiedler eigenvalue (algebraic connectivity).

        The Fiedler eigenvalue is the second-smallest eigenvalue of the
        graph Laplacian. Higher value → better connected mesh.

        This measures how "well-mixed" the 729-state mesh is.
        """
        if self._fiedler_cache is not None:
            return self._fiedler_cache

        # Build adjacency matrix from transitions
        adj = (self.transition_matrix > 0).astype(float)
        adj = adj + adj.T  # Symmetrize
        np.fill_diagonal(adj, 0)

        # Degree matrix
        degrees = np.sum(adj, axis=1)
        D = np.diag(degrees)

        # Graph Laplacian: L = D - A
        L = D - adj

        # Compute eigenvalues
        try:
            eigenvalues = np.linalg.eigvalsh(L)
            eigenvalues = np.sort(eigenvalues)

            # Fiedler = second smallest (first is always 0 for connected graph)
            fiedler = eigenvalues[1] if len(eigenvalues) > 1 else 0.0
            self._fiedler_cache = float(fiedler)
        except np.linalg.LinAlgError:
            self._fiedler_cache = 0.0

        return self._fiedler_cache

    def estimate_basin_volume_montecarlo(
        self,
        basin: AttractorBasin,
        n_samples: int = 1000,
        max_steps: int = 100
    ) -> float:
        """
        Estimate basin volume via Monte Carlo sampling.

        Randomly sample states and simulate trajectory to see
        what fraction converges to this basin.

        Args:
            basin: Attractor basin to measure
            n_samples: Number of random samples
            max_steps: Maximum simulation steps

        Returns:
            Estimated basin volume (0.0 to 1.0)
        """
        if np.sum(self.transition_matrix) == 0:
            # No dynamics learned, use geometric estimate
            return basin.volume

        # Normalize transition matrix to probabilities
        row_sums = self.transition_matrix.sum(axis=1, keepdims=True)
        row_sums[row_sums == 0] = 1  # Avoid division by zero
        trans_prob = self.transition_matrix / row_sums

        converged_count = 0

        for _ in range(n_samples):
            # Random starting state
            state = np.random.randint(0, self.TOTAL_STATES)

            # Simulate trajectory
            for _ in range(max_steps):
                if state in basin.basin_states:
                    converged_count += 1
                    break

                # Transition based on learned dynamics
                probs = trans_prob[state]
                if np.sum(probs) > 0:
                    state = np.random.choice(self.TOTAL_STATES, p=probs)
                else:
                    break  # No transitions from this state

        volume = converged_count / n_samples
        basin.volume = volume
        return volume

    def classify_attractor(self, trajectory: StateTrajectory) -> AttractorType:
        """
        Classify attractor type from trajectory behavior.

        Returns:
            AttractorType classification
        """
        if len(trajectory.states) < 10:
            return AttractorType.TRANSIENT

        # Check for periodicity
        period = trajectory.detect_periodicity()
        if period is not None:
            if period == 1:
                return AttractorType.POINT
            else:
                return AttractorType.LIMIT_CYCLE

        # Check Lyapunov exponent
        lyapunov = self.estimate_lyapunov_exponent(trajectory)

        if lyapunov > 0.1:
            return AttractorType.STRANGE
        elif lyapunov < -0.1:
            return AttractorType.POINT
        else:
            return AttractorType.LIMIT_CYCLE

    def get_basin_for_state(self, state_index: int) -> Optional[AttractorBasin]:
        """Find which basin (if any) contains the given state."""
        for basin in self.basins:
            if basin.contains(state_index):
                return basin
        return None

    def get_stability_report(self) -> Dict:
        """Generate stability report for the mesh."""
        fiedler = self.compute_fiedler_eigenvalue()

        return {
            "num_basins": len(self.basins),
            "fiedler_eigenvalue": fiedler,
            "connectivity": "high" if fiedler > 1.0 else "medium" if fiedler > 0.1 else "low",
            "basins": [
                {
                    "center": b.center,
                    "size": len(b.basin_states),
                    "depth": b.depth,
                    "type": b.attractor_type.value,
                    "volume": b.volume
                }
                for b in self.basins
            ],
            "total_classified_states": sum(len(b.basin_states) for b in self.basins),
            "unclassified_states": self.TOTAL_STATES - sum(len(b.basin_states) for b in self.basins)
        }


def demonstrate_attractor_detection():
    """Demonstrate attractor basin detection."""
    print("Attractor Basin Detection Demonstration")
    print("=" * 50)
    print("729-state mesh stability analysis")
    print()

    detector = AttractorDetector(eps=1.5, min_samples=2)

    # Simulate some state observations clustered around attractors
    np.random.seed(42)

    # Create synthetic observations around 3 attractors
    attractor_centers = [100, 400, 650]
    observations = []

    for center in attractor_centers:
        # Generate nearby states
        for _ in range(20):
            # Random walk from center
            state = center
            for _ in range(3):
                delta = np.random.choice([-1, 0, 1])
                state = max(0, min(728, state + delta * 27))  # Move in state space
            observations.append(state)

    observations = np.array(observations)
    print(f"Generated {len(observations)} observations around {len(attractor_centers)} centers")

    # Detect basins
    basins = detector.detect_basins_dbscan(observations)

    print(f"\nDetected {len(basins)} attractor basins:")
    for i, basin in enumerate(basins):
        print(f"  Basin {i+1}: center={basin.center}, size={len(basin.basin_states)}, depth={basin.depth:.3f}")

    # Record some transitions
    print("\nRecording state transitions...")
    for i in range(len(observations) - 1):
        detector.record_transition(observations[i], observations[i+1])

    # Compute Fiedler eigenvalue
    fiedler = detector.compute_fiedler_eigenvalue()
    print(f"Fiedler eigenvalue: {fiedler:.4f}")

    # Generate report
    print("\nStability Report:")
    report = detector.get_stability_report()
    print(f"  Connectivity: {report['connectivity']}")
    print(f"  Total classified: {report['total_classified_states']}/{detector.TOTAL_STATES}")

    print("\nDemonstration complete!")
    return detector


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO)
    demonstrate_attractor_detection()
