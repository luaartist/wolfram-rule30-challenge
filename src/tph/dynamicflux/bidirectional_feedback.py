#!/usr/bin/env python3
"""
Bidirectional Feedback Module
=============================

Implements visualization ↔ model feedback loop for real-time interaction.
Organizational structure inspired by AlphaFold2's recycling mechanism
(Jumper et al., 2021) where output feeds back as input for refinement.

Key parallel:
- AlphaFold: Structure predictions recycle as input for refinement
- DynamicFlux: User interactions feed back to influence model state

Design principles:
- User intent detection from interaction patterns
- PID stabilization to prevent oscillations
- Implicit curriculum learning from visualization feedback
"""

import time
import numpy as np
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Callable, Any, Tuple
from enum import Enum
from collections import deque
import threading
import logging

logger = logging.getLogger(__name__)


class InteractionType(Enum):
    """Types of user interactions with visualization."""
    CLICK = "click"           # Point selection
    DRAG = "drag"             # Region selection or manipulation
    ZOOM = "zoom"             # Focus change
    HOVER = "hover"           # Attention indicator
    SCROLL = "scroll"         # Navigation
    KEYBOARD = "keyboard"     # Direct input


class UserIntent(Enum):
    """Detected user intent from interaction patterns."""
    EXPLORE = "explore"       # Browsing/exploring state space
    FOCUS = "focus"           # Concentrating on specific region
    COMPARE = "compare"       # Comparing states
    ADJUST = "adjust"         # Making corrections
    CONFIRM = "confirm"       # Approving current state
    REJECT = "reject"         # Disapproving current state
    UNKNOWN = "unknown"       # Unable to determine intent


@dataclass
class Interaction:
    """
    Records a single user interaction event.

    Attributes:
        interaction_type: Type of interaction
        state_index: State(s) affected (if applicable)
        coordinates: Screen coordinates (x, y)
        value: Interaction value (e.g., zoom level, scroll delta)
        timestamp: When interaction occurred
    """
    interaction_type: InteractionType
    state_index: Optional[int] = None
    coordinates: Tuple[float, float] = (0.0, 0.0)
    value: float = 0.0
    timestamp: float = field(default_factory=time.time)
    metadata: Dict[str, Any] = field(default_factory=dict)


@dataclass
class FeedbackSignal:
    """
    Processed feedback signal from user interactions.

    Converted from raw interactions to model-compatible format.
    """
    target_states: List[int]
    signal_strength: float  # -1 to +1 (negative = move away, positive = move toward)
    confidence: float       # 0 to 1
    intent: UserIntent
    source_interactions: List[Interaction] = field(default_factory=list)


class PIDController:
    """
    PID controller for feedback stabilization.

    Prevents oscillations between visualization and model updates.
    """

    def __init__(
        self,
        kp: float = 0.5,    # Proportional gain
        ki: float = 0.1,    # Integral gain
        kd: float = 0.05,   # Derivative gain
        setpoint: float = 0.0
    ):
        self.kp = kp
        self.ki = ki
        self.kd = kd
        self.setpoint = setpoint

        self._integral = 0.0
        self._last_error = 0.0
        self._last_time = time.time()

    def update(self, measurement: float) -> float:
        """
        Calculate PID output based on measurement.

        Args:
            measurement: Current measured value

        Returns:
            Control output
        """
        current_time = time.time()
        dt = current_time - self._last_time

        if dt <= 0:
            dt = 0.001  # Prevent division by zero

        # Error terms
        error = self.setpoint - measurement

        # Proportional
        p_term = self.kp * error

        # Integral (with anti-windup)
        self._integral += error * dt
        self._integral = np.clip(self._integral, -10, 10)
        i_term = self.ki * self._integral

        # Derivative
        d_error = (error - self._last_error) / dt
        d_term = self.kd * d_error

        # Update state
        self._last_error = error
        self._last_time = current_time

        output = p_term + i_term + d_term
        return float(np.clip(output, -1, 1))

    def reset(self):
        """Reset controller state."""
        self._integral = 0.0
        self._last_error = 0.0


class IntentDetector:
    """
    Detects user intent from interaction patterns.

    Uses sliding window analysis of recent interactions.
    """

    def __init__(self, window_size: int = 10, decay_rate: float = 0.9):
        """
        Initialize intent detector.

        Args:
            window_size: Number of recent interactions to analyze
            decay_rate: Exponential decay for older interactions
        """
        self.window_size = window_size
        self.decay_rate = decay_rate
        self.interaction_history: deque = deque(maxlen=window_size)

    def record_interaction(self, interaction: Interaction):
        """Record interaction for pattern analysis."""
        self.interaction_history.append(interaction)

    def detect_intent(self) -> Tuple[UserIntent, float]:
        """
        Analyze recent interactions to detect user intent.

        Returns:
            Tuple of (detected intent, confidence)
        """
        if len(self.interaction_history) < 2:
            return UserIntent.UNKNOWN, 0.0

        interactions = list(self.interaction_history)

        # Count interaction types
        type_counts = {}
        for interaction in interactions:
            t = interaction.interaction_type
            type_counts[t] = type_counts.get(t, 0) + 1

        # Analyze patterns
        total = len(interactions)

        # Focus pattern: multiple clicks/hovers on same region
        if type_counts.get(InteractionType.CLICK, 0) >= 3:
            # Check if clicks are on similar states
            click_states = [
                i.state_index for i in interactions
                if i.interaction_type == InteractionType.CLICK and i.state_index is not None
            ]
            if click_states:
                unique_ratio = len(set(click_states)) / len(click_states)
                if unique_ratio < 0.5:  # Repeated clicks on same area
                    return UserIntent.FOCUS, 0.8

        # Explore pattern: varied interactions across space
        if type_counts.get(InteractionType.SCROLL, 0) >= 2 or \
           type_counts.get(InteractionType.ZOOM, 0) >= 2:
            return UserIntent.EXPLORE, 0.7

        # Adjust pattern: drag operations
        if type_counts.get(InteractionType.DRAG, 0) >= 1:
            return UserIntent.ADJUST, 0.75

        # Compare pattern: alternating between states
        click_states = [
            i.state_index for i in interactions
            if i.interaction_type == InteractionType.CLICK and i.state_index is not None
        ]
        if len(click_states) >= 4:
            # Check for alternating pattern (A, B, A, B, ...)
            alternating = True
            for i in range(2, len(click_states)):
                if click_states[i] != click_states[i - 2]:
                    alternating = False
                    break
            if alternating and len(set(click_states)) == 2:
                return UserIntent.COMPARE, 0.7

        # Confirm/Reject based on keyboard or specific gestures
        keyboard_interactions = [
            i for i in interactions
            if i.interaction_type == InteractionType.KEYBOARD
        ]
        for kb in keyboard_interactions:
            key = kb.metadata.get("key", "")
            if key in ["enter", "y", "yes"]:
                return UserIntent.CONFIRM, 0.9
            elif key in ["escape", "n", "no", "backspace"]:
                return UserIntent.REJECT, 0.9

        return UserIntent.UNKNOWN, 0.3


class BidirectionalFeedback:
    """
    Manages bidirectional feedback between visualization and model.

    Inspired by AlphaFold2's recycling mechanism:
    - AlphaFold: Output structure recycled as input for refinement
    - BidirectionalFeedback: User interactions influence model state

    Features:
    - Real-time interaction processing
    - Intent detection for implicit signals
    - PID stabilization to prevent oscillations
    - Callback system for model updates
    """

    TOTAL_STATES = 729

    def __init__(
        self,
        on_feedback: Optional[Callable[[FeedbackSignal], None]] = None,
        stabilization_enabled: bool = True
    ):
        """
        Initialize bidirectional feedback system.

        Args:
            on_feedback: Callback when feedback signal is generated
            stabilization_enabled: Whether to use PID stabilization
        """
        self.on_feedback = on_feedback
        self.stabilization_enabled = stabilization_enabled

        # Intent detection
        self.intent_detector = IntentDetector()

        # PID controllers (one per state dimension for fine control)
        self.pid_controllers: Dict[int, PIDController] = {}

        # State tracking
        self.model_state = np.zeros(self.TOTAL_STATES)
        self.visualization_state = np.zeros(self.TOTAL_STATES)

        # Feedback history
        self.feedback_history: List[FeedbackSignal] = []

        # Threading
        self._lock = threading.Lock()

        # Metrics
        self.total_interactions = 0
        self.feedback_signals_generated = 0
        self.stabilization_interventions = 0

    def process_interaction(self, interaction: Interaction) -> Optional[FeedbackSignal]:
        """
        Process user interaction and generate feedback signal if appropriate.

        Args:
            interaction: User interaction event

        Returns:
            Generated feedback signal, or None if no signal warranted
        """
        with self._lock:
            self.total_interactions += 1
            self.intent_detector.record_interaction(interaction)

            # Detect intent
            intent, confidence = self.intent_detector.detect_intent()

            # Generate feedback signal based on intent
            signal = self._generate_signal(interaction, intent, confidence)

            if signal and signal.confidence > 0.5:
                # Apply stabilization
                if self.stabilization_enabled:
                    signal = self._stabilize_signal(signal)

                # Record
                self.feedback_history.append(signal)
                self.feedback_signals_generated += 1

                # Keep history bounded
                if len(self.feedback_history) > 500:
                    self.feedback_history = self.feedback_history[-250:]

                # Callback
                if self.on_feedback:
                    self.on_feedback(signal)

                return signal

            return None

    def _generate_signal(
        self,
        interaction: Interaction,
        intent: UserIntent,
        confidence: float
    ) -> Optional[FeedbackSignal]:
        """Generate feedback signal from interaction and detected intent."""

        # Determine target states
        target_states = []
        if interaction.state_index is not None:
            target_states = [interaction.state_index]
        else:
            # Infer from coordinates (simplified - map to state space)
            x, y = interaction.coordinates
            # Simple linear mapping to 729 states (would be more complex in practice)
            if x >= 0 and y >= 0:
                state = int((x * 27 + y) % self.TOTAL_STATES)
                target_states = [state]

        if not target_states:
            return None

        # Determine signal strength based on intent
        signal_strength = 0.0
        if intent == UserIntent.FOCUS:
            signal_strength = 0.5  # Positive: move toward
        elif intent == UserIntent.EXPLORE:
            signal_strength = 0.1  # Weak positive: encourage diversity
        elif intent == UserIntent.ADJUST:
            signal_strength = interaction.value  # Use drag delta
        elif intent == UserIntent.COMPARE:
            signal_strength = 0.0  # Neutral: maintain states
        elif intent == UserIntent.CONFIRM:
            signal_strength = 1.0  # Strong positive: reinforce
        elif intent == UserIntent.REJECT:
            signal_strength = -1.0  # Strong negative: discourage
        else:
            signal_strength = 0.0

        return FeedbackSignal(
            target_states=target_states,
            signal_strength=float(np.clip(signal_strength, -1, 1)),
            confidence=confidence,
            intent=intent,
            source_interactions=[interaction]
        )

    def _stabilize_signal(self, signal: FeedbackSignal) -> FeedbackSignal:
        """
        Apply PID stabilization to prevent oscillations.

        Returns stabilized signal.
        """
        stabilized_strength = signal.signal_strength

        for state_idx in signal.target_states:
            # Get or create PID controller for this state
            if state_idx not in self.pid_controllers:
                self.pid_controllers[state_idx] = PIDController(
                    kp=0.5, ki=0.1, kd=0.05,
                    setpoint=self.model_state[state_idx]
                )

            pid = self.pid_controllers[state_idx]

            # Current visualization state
            current = self.visualization_state[state_idx]

            # PID correction
            correction = pid.update(current)

            # Blend original signal with PID correction
            original_contribution = 0.7
            pid_contribution = 0.3
            stabilized_strength = (
                original_contribution * signal.signal_strength +
                pid_contribution * correction
            )

            if abs(correction) > 0.1:
                self.stabilization_interventions += 1

        return FeedbackSignal(
            target_states=signal.target_states,
            signal_strength=float(np.clip(stabilized_strength, -1, 1)),
            confidence=signal.confidence * 0.9,  # Slight confidence reduction
            intent=signal.intent,
            source_interactions=signal.source_interactions
        )

    def update_model_state(self, new_state: np.ndarray):
        """
        Update internal model state reference.

        Called when model state changes (e.g., after training step).
        """
        with self._lock:
            self.model_state = new_state.copy()

            # Update PID setpoints
            for state_idx, pid in self.pid_controllers.items():
                if state_idx < len(new_state):
                    pid.setpoint = new_state[state_idx]

    def update_visualization_state(self, new_state: np.ndarray):
        """
        Update internal visualization state reference.

        Called when visualization updates.
        """
        with self._lock:
            self.visualization_state = new_state.copy()

    def apply_feedback_to_state(
        self,
        state: np.ndarray,
        signal: FeedbackSignal,
        learning_rate: float = 0.1
    ) -> np.ndarray:
        """
        Apply feedback signal to modify state.

        This is the key function for model updates based on user feedback.

        Args:
            state: Current state vector
            signal: Feedback signal to apply
            learning_rate: How strongly to apply feedback

        Returns:
            Modified state vector
        """
        result = state.copy()

        for state_idx in signal.target_states:
            if 0 <= state_idx < len(result):
                # Apply signal with confidence weighting
                delta = signal.signal_strength * signal.confidence * learning_rate
                result[state_idx] += delta

                # Keep bounded
                result[state_idx] = np.clip(result[state_idx], -10, 10)

        return result

    def get_statistics(self) -> Dict:
        """Get feedback system statistics."""
        return {
            "total_interactions": self.total_interactions,
            "feedback_signals_generated": self.feedback_signals_generated,
            "stabilization_interventions": self.stabilization_interventions,
            "active_pid_controllers": len(self.pid_controllers),
            "signal_rate": (
                self.feedback_signals_generated / max(1, self.total_interactions)
            ),
            "history_length": len(self.feedback_history)
        }

    def get_recent_intents(self, n: int = 10) -> List[Dict]:
        """Get recent detected intents."""
        recent = self.feedback_history[-n:] if self.feedback_history else []
        return [
            {
                "intent": s.intent.value,
                "confidence": s.confidence,
                "targets": s.target_states,
                "strength": s.signal_strength
            }
            for s in recent
        ]


def demonstrate_bidirectional_feedback():
    """Demonstrate bidirectional feedback system."""
    print("Bidirectional Feedback Demonstration")
    print("=" * 50)
    print("Visualization ↔ Model feedback loop")
    print()

    # Track signals
    received_signals = []

    def on_signal(signal: FeedbackSignal):
        received_signals.append(signal)

    feedback = BidirectionalFeedback(on_feedback=on_signal)

    # Initialize states
    np.random.seed(42)
    model_state = np.random.randn(729) * 0.1
    viz_state = model_state + np.random.randn(729) * 0.01

    feedback.update_model_state(model_state)
    feedback.update_visualization_state(viz_state)

    # Simulate user interactions
    print("Simulating user interactions...")

    interactions = [
        Interaction(InteractionType.CLICK, state_index=100, coordinates=(10.0, 20.0)),
        Interaction(InteractionType.CLICK, state_index=100, coordinates=(10.0, 20.0)),
        Interaction(InteractionType.CLICK, state_index=100, coordinates=(10.0, 20.0)),
        Interaction(InteractionType.HOVER, state_index=101, coordinates=(11.0, 20.0)),
        Interaction(InteractionType.DRAG, state_index=100, value=0.5, coordinates=(10.0, 25.0)),
        Interaction(InteractionType.SCROLL, coordinates=(10.0, 20.0), value=-50),
        Interaction(InteractionType.SCROLL, coordinates=(15.0, 20.0), value=30),
        Interaction(InteractionType.KEYBOARD, metadata={"key": "enter"}),
    ]

    for interaction in interactions:
        signal = feedback.process_interaction(interaction)
        if signal:
            print(f"  {interaction.interaction_type.value} → Intent: {signal.intent.value}, "
                  f"Strength: {signal.signal_strength:.2f}, Confidence: {signal.confidence:.2f}")
        time.sleep(0.05)

    # Apply feedback to state
    print("\nApplying feedback to model state...")
    updated_state = model_state.copy()
    for signal in received_signals:
        updated_state = feedback.apply_feedback_to_state(updated_state, signal)

    # Show change
    state_change = np.abs(updated_state - model_state)
    print(f"States modified: {np.sum(state_change > 0.001)}")
    print(f"Maximum change: {np.max(state_change):.4f}")

    # Statistics
    print("\n--- Statistics ---")
    stats = feedback.get_statistics()
    print(f"Total interactions: {stats['total_interactions']}")
    print(f"Signals generated: {stats['feedback_signals_generated']}")
    print(f"Signal rate: {stats['signal_rate']:.2%}")
    print(f"Stabilization interventions: {stats['stabilization_interventions']}")

    # Recent intents
    print("\n--- Recent Intents ---")
    for intent_info in feedback.get_recent_intents(5):
        print(f"  {intent_info['intent']}: confidence={intent_info['confidence']:.2f}, "
              f"strength={intent_info['strength']:.2f}")

    print("\nDemonstration complete!")
    return feedback


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO)
    demonstrate_bidirectional_feedback()
