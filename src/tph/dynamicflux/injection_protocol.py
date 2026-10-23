#!/usr/bin/env python3
"""
4 Hz Injection Protocol Module
==============================

Implements metadata injection at 4 Hz synchronized to natural rhythms.
Organizational structure inspired by AlphaFold2's recycling mechanism
(Jumper et al., 2021) which iterates structure refinement at fixed intervals.

Key parallel:
- AlphaFold: 3 recycling iterations for structure refinement
- DynamicFlux: 4 Hz injection cycle for state synchronization

Design principles:
- 4 Hz target frequency (250ms period)
- Phase-locking to Schumann resonance (11.83 Hz base)
- Metadata integrity via checksums
- Timing-critical execution path
"""

import time
import threading
import hashlib
import numpy as np
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Callable, Any
from enum import Enum
import logging
import queue

logger = logging.getLogger(__name__)


class InjectionPriority(Enum):
    """Priority levels for injection payloads."""
    CRITICAL = 0    # Must inject immediately
    HIGH = 1        # Inject in next cycle
    NORMAL = 2      # Inject when convenient
    LOW = 3         # Inject if time permits


@dataclass
class InjectionPayload:
    """
    Metadata payload for injection into the 729-state mesh.

    Attributes:
        data: The metadata to inject (serializable)
        priority: Injection priority level
        target_states: Specific states to inject into (None = broadcast)
        checksum: Integrity checksum
        timestamp: Creation timestamp
        ttl: Time-to-live in seconds
    """
    data: Dict[str, Any]
    priority: InjectionPriority = InjectionPriority.NORMAL
    target_states: Optional[List[int]] = None
    checksum: str = ""
    timestamp: float = 0.0
    ttl: float = 1.0  # Default 1 second TTL

    def __post_init__(self):
        if not self.timestamp:
            self.timestamp = time.time()
        if not self.checksum:
            self.checksum = self._compute_checksum()

    def _compute_checksum(self) -> str:
        """Compute SHA-256 checksum of payload data."""
        data_str = str(sorted(self.data.items()))
        return hashlib.sha256(data_str.encode()).hexdigest()[:16]

    def verify_integrity(self) -> bool:
        """Verify payload integrity via checksum."""
        return self.checksum == self._compute_checksum()

    def is_expired(self) -> bool:
        """Check if payload has exceeded TTL."""
        return time.time() - self.timestamp > self.ttl


@dataclass
class InjectionTiming:
    """
    Timing configuration for injection protocol.

    Based on natural frequencies:
    - Schumann resonance: 11.83 Hz (base Earth frequency)
    - Target injection: 4 Hz (theta rhythm, Schumann / 3)
    """
    target_frequency: float = 4.0        # Hz
    schumann_base: float = 11.83         # Hz (Earth's natural frequency)
    phase_tolerance: float = 0.05        # Acceptable phase error (radians)
    max_latency_ms: float = 250.0        # Maximum acceptable latency

    @property
    def period_ms(self) -> float:
        """Get injection period in milliseconds."""
        return 1000.0 / self.target_frequency

    @property
    def phase_ratio(self) -> float:
        """Get ratio to Schumann resonance."""
        return self.schumann_base / self.target_frequency


class InjectionProtocol:
    """
    Manages 4 Hz metadata injection into 729-state mesh.

    Inspired by AlphaFold2's recycling mechanism:
    - AlphaFold: Fixed 3 iterations with state refinement
    - InjectionProtocol: Continuous 4 Hz injection with state synchronization

    Features:
    - Priority queue for payload scheduling
    - Phase-locking to Schumann resonance
    - Checksum verification for integrity
    - Performance monitoring
    """

    TOTAL_STATES = 729

    def __init__(
        self,
        timing: Optional[InjectionTiming] = None,
        on_inject: Optional[Callable[[InjectionPayload, np.ndarray], None]] = None
    ):
        """
        Initialize injection protocol.

        Args:
            timing: Timing configuration (default 4 Hz)
            on_inject: Callback when injection occurs
        """
        self.timing = timing or InjectionTiming()
        self.on_inject = on_inject

        # Injection queue (priority queue)
        self._queue: queue.PriorityQueue = queue.PriorityQueue()

        # State buffer (represents current mesh state)
        self.state_buffer = np.zeros(self.TOTAL_STATES)

        # Timing state
        self._last_injection_time = 0.0
        self._phase = 0.0
        self._running = False
        self._thread: Optional[threading.Thread] = None

        # Performance tracking
        self.injection_count = 0
        self.missed_cycles = 0
        self.total_latency_ms = 0.0
        self.integrity_failures = 0

        # Injection history
        self.history: List[Dict] = []

    def queue_injection(self, payload: InjectionPayload):
        """
        Queue payload for injection.

        Args:
            payload: Metadata payload to inject
        """
        # Priority queue uses (priority, timestamp, payload) tuple
        self._queue.put((
            payload.priority.value,
            payload.timestamp,
            payload
        ))
        logger.debug(f"Queued injection: priority={payload.priority.name}, checksum={payload.checksum}")

    def inject_immediate(self, data: Dict[str, Any], target_states: Optional[List[int]] = None):
        """
        Inject metadata immediately (bypasses queue).

        Args:
            data: Metadata to inject
            target_states: Specific states (None = broadcast)
        """
        payload = InjectionPayload(
            data=data,
            priority=InjectionPriority.CRITICAL,
            target_states=target_states
        )
        self._perform_injection(payload)

    def _perform_injection(self, payload: InjectionPayload) -> bool:
        """
        Perform single injection operation.

        Returns:
            True if injection succeeded
        """
        injection_start = time.time()

        # Verify integrity
        if not payload.verify_integrity():
            self.integrity_failures += 1
            logger.warning(f"Integrity check failed for payload {payload.checksum}")
            return False

        # Check expiration
        if payload.is_expired():
            logger.debug(f"Payload expired: {payload.checksum}")
            return False

        # Determine target states
        if payload.target_states:
            targets = [s for s in payload.target_states if 0 <= s < self.TOTAL_STATES]
        else:
            targets = list(range(self.TOTAL_STATES))

        # Apply injection to state buffer
        injection_value = self._encode_metadata(payload.data)

        for state_idx in targets:
            # Weighted injection: blend with existing state
            weight = payload.data.get("_weight", 0.1)
            self.state_buffer[state_idx] = (
                (1 - weight) * self.state_buffer[state_idx] +
                weight * injection_value
            )

        # Callback
        if self.on_inject:
            self.on_inject(payload, self.state_buffer.copy())

        # Record metrics
        latency_ms = (time.time() - injection_start) * 1000
        self.total_latency_ms += latency_ms
        self.injection_count += 1

        # Record history
        self.history.append({
            "timestamp": injection_start,
            "checksum": payload.checksum,
            "targets": len(targets),
            "latency_ms": latency_ms,
            "priority": payload.priority.name
        })

        # Keep history bounded
        if len(self.history) > 1000:
            self.history = self.history[-500:]

        logger.debug(f"Injection complete: {len(targets)} states, {latency_ms:.2f}ms")
        return True

    def _encode_metadata(self, data: Dict[str, Any]) -> float:
        """
        Encode metadata dictionary to scalar value for state buffer.

        Uses simple hash-based encoding. Override for custom encoding.
        """
        # Extract numeric values or hash strings
        values = []
        for key, val in data.items():
            if key.startswith("_"):
                continue  # Skip control keys
            if isinstance(val, (int, float)):
                values.append(float(val))
            elif isinstance(val, str):
                values.append(hash(val) % 1000 / 1000)
            elif isinstance(val, (list, tuple)):
                values.extend([float(v) for v in val if isinstance(v, (int, float))])

        if not values:
            return 0.0

        # Combine values (normalized)
        return float(np.tanh(np.mean(values)))

    def _compute_phase_correction(self) -> float:
        """
        Compute phase correction to lock to Schumann resonance.

        Returns:
            Phase correction in seconds
        """
        # Current time modulo Schumann period
        schumann_period = 1.0 / self.timing.schumann_base
        current_phase = (time.time() % schumann_period) / schumann_period * 2 * np.pi

        # Target phase for 4 Hz injection (every 3rd Schumann cycle)
        target_phase = 0.0  # Inject at phase 0

        # Phase difference
        phase_error = target_phase - current_phase
        if phase_error < -np.pi:
            phase_error += 2 * np.pi
        elif phase_error > np.pi:
            phase_error -= 2 * np.pi

        # Convert to time correction
        correction = phase_error / (2 * np.pi) * schumann_period

        return correction

    def start(self):
        """Start continuous injection loop."""
        if self._running:
            return

        self._running = True
        self._thread = threading.Thread(target=self._injection_loop, daemon=True)
        self._thread.start()
        logger.info(f"Injection protocol started: {self.timing.target_frequency} Hz")

    def stop(self):
        """Stop injection loop."""
        self._running = False
        if self._thread:
            self._thread.join(timeout=1.0)
        logger.info("Injection protocol stopped")

    def _injection_loop(self):
        """Main injection loop running at target frequency."""
        period_sec = self.timing.period_ms / 1000.0

        while self._running:
            cycle_start = time.time()

            # Process queued injections
            injections_this_cycle = 0
            while not self._queue.empty() and injections_this_cycle < 10:
                try:
                    _, _, payload = self._queue.get_nowait()
                    self._perform_injection(payload)
                    injections_this_cycle += 1
                except queue.Empty:
                    break

            # Calculate sleep time with phase correction
            elapsed = time.time() - cycle_start
            remaining = period_sec - elapsed

            # Apply phase correction (subtle adjustment)
            phase_correction = self._compute_phase_correction()
            remaining += phase_correction * 0.1  # Gradual correction

            if remaining > 0:
                time.sleep(remaining)
            else:
                self.missed_cycles += 1
                logger.warning(f"Missed injection cycle: {-remaining*1000:.2f}ms over")

            self._last_injection_time = time.time()

    def single_cycle(self):
        """
        Execute single injection cycle (for non-threaded use).

        Useful for integration with external timing systems.
        """
        while not self._queue.empty():
            try:
                _, _, payload = self._queue.get_nowait()
                self._perform_injection(payload)
            except queue.Empty:
                break

    def get_statistics(self) -> Dict:
        """Get injection protocol statistics."""
        avg_latency = (
            self.total_latency_ms / max(1, self.injection_count)
        )

        return {
            "injection_count": self.injection_count,
            "missed_cycles": self.missed_cycles,
            "integrity_failures": self.integrity_failures,
            "average_latency_ms": avg_latency,
            "target_frequency_hz": self.timing.target_frequency,
            "queue_size": self._queue.qsize(),
            "is_running": self._running,
            "total_history": len(self.history)
        }

    def get_state_snapshot(self) -> np.ndarray:
        """Get current state buffer snapshot."""
        return self.state_buffer.copy()

    def reset_state(self):
        """Reset state buffer to zeros."""
        self.state_buffer = np.zeros(self.TOTAL_STATES)


def demonstrate_injection_protocol():
    """Demonstrate 4 Hz injection protocol."""
    print("4 Hz Injection Protocol Demonstration")
    print("=" * 50)
    print(f"Target frequency: 4 Hz (250ms period)")
    print(f"Schumann base: 11.83 Hz")
    print()

    # Create protocol with callback
    injection_log = []

    def on_inject(payload, state):
        injection_log.append({
            "time": time.time(),
            "checksum": payload.checksum,
            "state_mean": np.mean(state)
        })

    protocol = InjectionProtocol(on_inject=on_inject)

    # Queue some test payloads
    print("Queueing test payloads...")

    payloads = [
        InjectionPayload(
            data={"type": "sync", "value": 1.0},
            priority=InjectionPriority.HIGH
        ),
        InjectionPayload(
            data={"type": "update", "values": [0.5, 0.3, 0.2]},
            priority=InjectionPriority.NORMAL,
            target_states=[0, 1, 2, 100, 200, 300]
        ),
        InjectionPayload(
            data={"type": "calibration", "factor": 0.95},
            priority=InjectionPriority.LOW
        ),
    ]

    for payload in payloads:
        protocol.queue_injection(payload)

    print(f"Queued {len(payloads)} payloads")

    # Run a few cycles
    print("\nRunning injection cycles...")
    for i in range(5):
        protocol.single_cycle()
        time.sleep(0.05)  # Small delay between cycles

    # Display results
    print(f"\nInjections performed: {len(injection_log)}")
    for entry in injection_log:
        print(f"  Checksum: {entry['checksum']}, State mean: {entry['state_mean']:.4f}")

    # Statistics
    print("\n--- Statistics ---")
    stats = protocol.get_statistics()
    print(f"Total injections: {stats['injection_count']}")
    print(f"Average latency: {stats['average_latency_ms']:.2f}ms")
    print(f"Integrity failures: {stats['integrity_failures']}")

    # Test integrity check
    print("\n--- Integrity Check Test ---")
    bad_payload = InjectionPayload(data={"test": 123})
    bad_payload.data["test"] = 456  # Modify after creation
    print(f"Modified payload passes integrity: {bad_payload.verify_integrity()}")

    print("\nDemonstration complete!")
    return protocol


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO)
    demonstrate_injection_protocol()
