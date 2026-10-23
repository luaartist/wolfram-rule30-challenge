"""
DynamicFlux Module
==================

Ternary state control system inspired by AlphaFold2's organizational architecture
(Jumper et al., 2021, Nature). Implements F-Stop {-1, 0, +1} flow control over
cyclic group Z/3Z with 6 hierarchical levels → 729 states.

Components:
- fstop_control: F-Stop state machine and Z/3Z group operations
- attractor_dynamics: DBSCAN-based attractor basin detection
- topological_fold: Weight updates without gradient descent
- injection_protocol: 4 Hz metadata injection and Schumann sync
- bidirectional_feedback: Visualization ↔ model feedback loop
"""

from .fstop_control import FStopController, FStopState
from .attractor_dynamics import AttractorBasin, AttractorDetector
from .topological_fold import TopologicalFolder
from .injection_protocol import InjectionProtocol
from .bidirectional_feedback import BidirectionalFeedback

__all__ = [
    'FStopController',
    'FStopState',
    'AttractorBasin',
    'AttractorDetector',
    'TopologicalFolder',
    'InjectionProtocol',
    'BidirectionalFeedback',
]

__version__ = '0.1.0'
