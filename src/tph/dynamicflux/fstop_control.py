#!/usr/bin/env python3
"""
F-Stop Control Module
=====================

Implements F-Stop state machine over cyclic group Z/3Z.
Core concept: F = {-1, 0, +1} with period-3 advancement.

Mathematical foundation:
- Z/3Z cyclic group with elements {-1, 0, +1}
- 6 hierarchical levels: 3 → 9 → 27 → 81 → 243 → 729
- Total state space: (Z/3Z)^6 = 3^6 = 729 vacuum states

Inspired by AlphaFold2's triangle multiplicative update:
- AlphaFold: Triangle inequality constraint on residue distances
- DynamicFlux: Cyclic group constraint Z/3Z → -1 + 0 + 1 ≡ 0 (mod 3)

Reference: Jumper et al. (2021), Nature 596:583-589
"""

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple
from enum import IntEnum
import numpy as np


class FStopValue(IntEnum):
    """F-Stop values in Z/3Z cyclic group."""
    NEGATIVE = -1  # Contraction / Inhibition
    NEUTRAL = 0    # Equilibrium / Balance
    POSITIVE = 1   # Expansion / Activation


@dataclass
class FStopState:
    """
    F-Stop state for a single hierarchical level.

    Attributes:
        f_stop: Current F-Stop value in {-1, 0, +1}
        level: Hierarchical level (0-5)
        stability: Stability metric (0.0 to 1.0)
        history: State transition history
    """
    f_stop: int = 0
    level: int = 0
    stability: float = 1.0
    history: List[Dict] = field(default_factory=list)

    def __post_init__(self):
        if self.f_stop not in {-1, 0, 1}:
            raise ValueError(f"F-Stop must be in {{-1, 0, +1}}, got {self.f_stop}")
        if not 0 <= self.level <= 5:
            raise ValueError(f"Level must be 0-5, got {self.level}")

    def advance(self) -> 'FStopState':
        """
        Advance F-Stop through cyclic group: -1 → 0 → +1 → -1

        This implements Z/3Z group operation with period 3.
        """
        # Z/3Z advancement: map {-1,0,1} → {0,1,2} → add 1 → mod 3 → map back
        new_f = (self.f_stop + 2) % 3 - 1  # -1→0, 0→1, 1→-1

        new_state = FStopState(
            f_stop=new_f,
            level=self.level,
            stability=self.stability,
            history=self.history + [{"from": self.f_stop, "to": new_f, "action": "advance"}]
        )
        return new_state

    def retreat(self) -> 'FStopState':
        """
        Retreat F-Stop (inverse operation): -1 ← 0 ← +1 ← -1
        """
        new_f = (self.f_stop + 1) % 3 - 1  # -1→1, 0→-1, 1→0
        return FStopState(
            f_stop=new_f,
            level=self.level,
            stability=self.stability,
            history=self.history + [{"from": self.f_stop, "to": new_f, "action": "retreat"}]
        )

    def to_index(self) -> int:
        """
        Convert F-Stop state to index in 729-state space.

        Index = Σ(3^i * f_i) where f_i ∈ {0, 1, 2} for each level i
        """
        # Map F-Stop {-1, 0, +1} → index {0, 1, 2}
        f_index = self.f_stop + 1
        return f_index * (3 ** self.level)

    @classmethod
    def from_index(cls, index: int) -> 'FStopState':
        """Create F-Stop state from 729-space index."""
        if not 0 <= index < 729:
            raise ValueError(f"Index must be 0-728, got {index}")

        # Decompose index into base-3 representation
        level = 0
        remaining = index
        while remaining >= 3 and level < 5:
            remaining //= 3
            level += 1

        f_index = (index // (3 ** level)) % 3
        f_stop = f_index - 1  # Map {0, 1, 2} → {-1, 0, +1}

        return cls(f_stop=f_stop, level=level)


class FStopController:
    """
    F-Stop Controller managing 6 hierarchical levels.

    Total states: 3^6 = 729 (one for each vacuum state)

    Hierarchy:
    - Level 0: 3 states (base F-Stop)
    - Level 1: 9 states (3 × 3)
    - Level 2: 27 states (3 × 9)
    - Level 3: 81 states (3 × 27)
    - Level 4: 243 states (3 × 81)
    - Level 5: 729 states (3 × 243)
    """

    NUM_LEVELS = 6
    TOTAL_STATES = 729  # 3^6

    def __init__(self):
        # Initialize all 6 levels to neutral (0)
        self.levels: List[FStopState] = [
            FStopState(f_stop=0, level=i) for i in range(self.NUM_LEVELS)
        ]

        # Cascade configuration
        self.cascade_threshold = 0.7  # Stability threshold for cascading
        self.cascade_damping = 0.9    # Damping factor per level

        # State tracking
        self.global_coherence = 0.0
        self.transition_history: List[Dict] = []

    def get_combined_index(self) -> int:
        """
        Get combined index in 729-state space.

        Index = Σ(3^i * (f_i + 1)) for i = 0..5
        """
        index = 0
        for level_state in self.levels:
            f_index = level_state.f_stop + 1  # Map {-1,0,1} → {0,1,2}
            index += f_index * (3 ** level_state.level)
        return index

    def set_from_index(self, index: int):
        """Set all levels from combined 729-space index."""
        if not 0 <= index < self.TOTAL_STATES:
            raise ValueError(f"Index must be 0-728, got {index}")

        remaining = index
        for level in range(self.NUM_LEVELS):
            f_index = remaining % 3
            f_stop = f_index - 1
            self.levels[level] = FStopState(f_stop=f_stop, level=level)
            remaining //= 3

    def advance_level(self, level: int) -> bool:
        """
        Advance F-Stop at specific level.

        Returns True if advancement triggered cascade.
        """
        if not 0 <= level < self.NUM_LEVELS:
            raise ValueError(f"Level must be 0-5, got {level}")

        old_state = self.levels[level]
        new_state = old_state.advance()
        self.levels[level] = new_state

        # Record transition
        self.transition_history.append({
            "level": level,
            "from": old_state.f_stop,
            "to": new_state.f_stop,
            "action": "advance"
        })

        # Check for cascade trigger
        return self._check_cascade(level)

    def _check_cascade(self, source_level: int) -> bool:
        """
        Check if state change should cascade to adjacent levels.

        Cascade occurs when:
        1. Source level stability exceeds threshold
        2. Adjacent levels have compatible F-Stop values
        """
        if source_level >= self.NUM_LEVELS - 1:
            return False

        source_state = self.levels[source_level]
        target_level = source_level + 1
        target_state = self.levels[target_level]

        # Cascade condition: high stability and phase alignment
        if source_state.stability >= self.cascade_threshold:
            # Apply damped cascade
            target_state.stability *= self.cascade_damping

            # Align target F-Stop with source
            if source_state.f_stop != target_state.f_stop:
                self.levels[target_level] = target_state.advance()
                return True

        return False

    def synchronize_all(self, target_f_stop: int):
        """
        Synchronize all levels to target F-Stop value.

        Used for global state alignment (e.g., after attractor convergence).
        """
        if target_f_stop not in {-1, 0, 1}:
            raise ValueError(f"Target F-Stop must be in {{-1, 0, +1}}")

        for level in range(self.NUM_LEVELS):
            while self.levels[level].f_stop != target_f_stop:
                self.levels[level] = self.levels[level].advance()

    def compute_coherence(self) -> float:
        """
        Compute global coherence from level alignment.

        Coherence = 1 - (variance of F-Stop values across levels)
        Perfect alignment (all same) = coherence 1.0
        Maximum disorder = coherence 0.0
        """
        f_values = [state.f_stop for state in self.levels]
        variance = np.var(f_values)

        # Normalize: max variance for {-1, 0, 1} is ~0.67
        max_variance = 2/3
        coherence = 1.0 - (variance / max_variance)

        self.global_coherence = float(np.clip(coherence, 0.0, 1.0))
        return self.global_coherence

    def get_state_vector(self) -> np.ndarray:
        """Return F-Stop values as numpy array."""
        return np.array([state.f_stop for state in self.levels])

    def __repr__(self) -> str:
        f_values = [state.f_stop for state in self.levels]
        index = self.get_combined_index()
        return f"FStopController(index={index}, levels={f_values})"


def demonstrate_fstop():
    """Demonstrate F-Stop control system."""
    print("F-Stop Control Demonstration")
    print("=" * 50)
    print("Z/3Z cyclic group: F = {-1, 0, +1}")
    print("6 hierarchical levels → 729 total states")
    print()

    controller = FStopController()
    print(f"Initial state: {controller}")
    print(f"Combined index: {controller.get_combined_index()}")
    print(f"Coherence: {controller.compute_coherence():.3f}")
    print()

    # Advance level 0 three times (full cycle)
    print("Advancing level 0 through full cycle:")
    for i in range(3):
        controller.advance_level(0)
        print(f"  Step {i+1}: {controller.levels[0].f_stop}, index={controller.get_combined_index()}")

    print()
    print(f"Final coherence: {controller.compute_coherence():.3f}")

    return controller


if __name__ == "__main__":
    demonstrate_fstop()
