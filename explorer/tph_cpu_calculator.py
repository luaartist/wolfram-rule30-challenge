#!/usr/bin/env python3
"""
TPH CPU Calculator - first-cut wild-math experiments (pure numpy, no torch)
===========================================================================
Uses the trained TPH 729-state weights from D:\\instances\\instance_000
(6 layers x [mixer 729->512, norm1, ff1 512->2048, ff2 2048->512, norm2,
gate 512->729], float32) as a CPU compute substrate and asks:

  A. Forensics   : are the weights trained or default-init?
  B. Dynamics    : iterate F: R^729 -> R^729 (all 6 layers); attractors/cycles?
  C. Rule 30     : does F compute the sideways (leftward) preimage operator
                   p = p' xor (q or r)  in Kleene balanced-ternary logic,
                   where the 729 basis states are the ternary 2x3 blocks
                   (6 trits, base-3 product index), matching
                   explorer/tph_ternary_rule30.py's 729-block census?
  D. Arithmetic  : does F's induced one-hot permutation do exact
                   balanced-ternary arithmetic (x -> -x, x+1, 2x, ...)?

Report: artifacts/tph_cpu_calculator_report.json
"""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np

# ----------------------------------------------------------------------------
# Paths and constants
# ----------------------------------------------------------------------------
WEIGHTS_ROOT = Path(r"D:\instances\instance_000")
OUT_JSON = Path(__file__).resolve().parent.parent / "artifacts" / "tph_cpu_calculator_report.json"

VACUUM_DIM = 729                   # 3^6
HIDDEN_DIM = 512
FF_DIM = 2048


def gelu(x: np.ndarray) -> np.ndarray:
    # tanh-approx GELU (matches nn.GELU default closely enough for probing)
    return 0.5 * x * (1.0 + np.tanh(np.sqrt(2.0 / np.pi) * (x + 0.044715 * x**3)))


def layer_norm(x: np.ndarray, w: np.ndarray, b: np.ndarray, eps: float = 1e-5) -> np.ndarray:
    mu = x.mean(axis=-1, keepdims=True)
    var = ((x - mu) ** 2).mean(axis=-1, keepdims=True)
    return (x - mu) / np.sqrt(var + eps) * w + b


# ----------------------------------------------------------------------------
# Loading
# ----------------------------------------------------------------------------
def load_layer(layer_dir: Path) -> dict:
    return {
        "mixer": (np.load(layer_dir / "mixer" / "weight.npy"),
                  np.load(layer_dir / "mixer" / "bias.npy")),
        "gate": (np.load(layer_dir / "gate" / "weight.npy"),
                 np.load(layer_dir / "gate" / "bias.npy")),
        "ff1": (np.load(layer_dir / "ff1" / "weight.npy"),
                np.load(layer_dir / "ff1" / "bias.npy")),
        "ff2": (np.load(layer_dir / "ff2" / "weight.npy"),
                np.load(layer_dir / "ff2" / "bias.npy")),
        "norm1": (np.load(layer_dir / "norm1" / "weight.npy"),
                  np.load(layer_dir / "norm1" / "bias.npy")),
        "norm2": (np.load(layer_dir / "norm2" / "weight.npy"),
                  np.load(layer_dir / "norm2" / "bias.npy")),
    }


def load_all_layers() -> list:
    layers = []
    for variant in sorted(WEIGHTS_ROOT.glob("variant_*")):
        cfg = json.loads((variant / "variant_config.json").read_text())
        for lname in cfg["layers"]:
            layers.append(load_layer(variant / "weights" / lname))
    return layers

# ----------------------------------------------------------------------------
# Forward pass (wiring inferred from weight shapes / naming)
# ----------------------------------------------------------------------------
def layer_forward(x: np.ndarray, L: dict, residual: bool = True) -> np.ndarray:
    """One TPH layer.  x: (..., 729) -> (..., 729).

    mixer: 729 -> 512   (project vacuum state into hidden)
    norm1, ff1 (512->2048), gelu, ff2 (2048->512), norm2 : hidden MLP
    gate : 512 -> 729   (project back to vacuum space)
    residual: out = x + gate(...)  (DynamicFlux-style Psi' = Psi + update)
    """
    Wm, bm = L["mixer"]
    Wg, bg = L["gate"]
    W1, b1 = L["ff1"]
    W2, b2 = L["ff2"]
    wn1, bn1 = L["norm1"]
    wn2, bn2 = L["norm2"]

    h = x @ Wm.T + bm
    h = layer_norm(h, wn1, bn1)
    m = gelu(h @ W1.T + b1) @ W2.T + b2
    h = layer_norm(h + m, wn2, bn2)
    y = h @ Wg.T + bg
    return x + y if residual else y


def stack_forward(x: np.ndarray, layers: list, residual: bool = True) -> np.ndarray:
    for L in layers:
        x = layer_forward(x, L, residual=residual)
    return x


# ----------------------------------------------------------------------------
# A. Forensics
# ----------------------------------------------------------------------------
def probe_forensics(layers: list) -> dict:
    rows = []
    for i, L in enumerate(layers):
        r = {"layer": i}
        for name in ("mixer", "gate", "ff1", "ff2"):
            W, b = L[name]
            r[name] = {
                "std": float(W.std()),
                "mean": float(W.mean()),
                "bias_std": float(b.std()),
                "fan_in": int(W.shape[1]),
                "init_std_if_default": float(1.0 / np.sqrt(W.shape[1])),
            }
        for name in ("norm1", "norm2"):
            w, b = L[name]
            r[name] = {
                "weight_mean": float(w.mean()),
                "weight_std": float(w.std()),
                "bias_mean": float(b.mean()),
            }
        rows.append(r)
    ln_drift = max(
        max(abs(r[n]["weight_mean"] - 1.0), abs(r[n]["bias_mean"]))
        for r in rows for n in ("norm1", "norm2")
    )
    lin_drift = min(
        abs(r[n]["std"] / r[n]["init_std_if_default"] - 1.0)
        for r in rows for n in ("mixer", "gate", "ff1", "ff2")
    )
    return {
        "layers": rows,
        "layernorm_max_drift_from_identity": ln_drift,
        "linear_min_relative_std_vs_default_init": lin_drift,
        "verdict_hint": "trained" if (ln_drift > 1e-3 or lin_drift > 0.05) else "looks_like_default_init",
    }


# ----------------------------------------------------------------------------
# B. Dynamics
# ----------------------------------------------------------------------------
def probe_dynamics(layers: list, steps: int = 96, n_starts: int = 4,
                   seed: int = 729) -> dict:
    rng = np.random.default_rng(seed)
    reports = []
    for wiring, residual in (("residual (DynamicFlux-like)", True),
                             ("pure (no residual)", False)):
        starts = {
            "uniform_1/729": np.full(VACUUM_DIM, 1.0 / VACUUM_DIM),
            "basis_0": np.eye(VACUUM_DIM)[0].copy(),
            "basis_364": np.eye(VACUUM_DIM)[364].copy(),
        }
        for i in range(n_starts):
            starts[f"random_{i}"] = rng.standard_normal(VACUUM_DIM) * 0.1
        for name, x0 in starts.items():
            x = x0.copy()
            traj = []
            diverged_at = None
            for t in range(steps):
                x = stack_forward(x, layers, residual=residual)
                traj.append(float(np.linalg.norm(x)))
                if not np.isfinite(traj[-1]) or traj[-1] > 1e6:
                    diverged_at = t
                    break
            reports.append({
                "wiring": wiring, "start": name,
                "norm_first": traj[0] if traj else None,
                "norm_last": traj[-1] if traj else None,
                "diverged_at_step": diverged_at,
                "argmax_last": int(np.argmax(x)) if np.isfinite(x).all() else None,
            })
    return {"dynamics_runs": reports}

# ----------------------------------------------------------------------------
# Ternary block machinery (index <-> 6-trit block), matching the explorer
# ----------------------------------------------------------------------------
def index_to_block(idx: int) -> tuple:
    block = []
    for _ in range(6):
        block.append((idx % 3) - 1)
        idx //= 3
    return tuple(reversed(block))


ALL_BLOCKS = [index_to_block(i) for i in range(VACUUM_DIM)]


def kleene_or(a: int, b: int) -> int:
    if a == 1 or b == 1:
        return 1
    if a == -1 and b == -1:
        return -1
    return 0


def kleene_xor(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return 1 if a != b else -1


# ----------------------------------------------------------------------------
# C. Rule 30 sideways-operator probe
# ----------------------------------------------------------------------------
def probe_rule30(layers: list, wiring_residual: bool = True) -> dict:
    """For every ternary 2x3 block (p,q,r,p',q',r') build the one-hot state
    with the p trit masked (uniform superposition of its 3 values), run the
    TPH stack, and read the p-marginal of the output.  Ground truth
    (sideways/leftward Rule 30):  p = p' xor (q | r)  in Kleene logic.

    Readout of trit position j from a general R^729 vector v:
        trit = sign( sum(v over states with d_j=+1) - sum(v over d_j=-1) )
    """
    pos_plus = [i for i in range(VACUUM_DIM) if ALL_BLOCKS[i][0] == 1]
    pos_minus = [i for i in range(VACUUM_DIM) if ALL_BLOCKS[i][0] == -1]

    by_prefix = {}
    for i, b in enumerate(ALL_BLOCKS):
        by_prefix.setdefault(b[1:], []).append(i)

    inputs, truths = [], []
    for prefix, idxs in by_prefix.items():
        q, r, pp, qq, rr = prefix
        truth = kleene_xor(pp, kleene_or(q, r))
        x = np.zeros(VACUUM_DIM)
        x[idxs] = 1.0 / 3.0
        inputs.append(x)
        truths.append(truth)

    X = np.stack(inputs)                       # (243, 729)
    Y = stack_forward(X, layers, residual=wiring_residual)

    score_plus = Y[:, pos_plus].sum(axis=1)
    score_minus = Y[:, pos_minus].sum(axis=1)
    diff = score_plus - score_minus
    pred = np.where(diff > 1e-9, 1, np.where(diff < -1e-9, -1, 0))

    truths = np.array(truths)
    exact = int((pred == truths).sum())
    det = truths != 0
    corr = int((pred[det] == truths[det]).sum())
# ----------------------------------------------------------------------------
    abst = int((pred[det] == 0).sum())
    wrong = int(det.sum()) - corr - abst

    return {
        "task": "mask p trit, predict p = p' xor (q|r) (Kleene)",
        "inputs": int(len(inputs)),
        "exact_matches": exact,
        "exact_rate": exact / len(inputs),
        "ground_truth_determined": int(det.sum()),
        "correct_when_determined": corr,
        "abstained_when_determined": abst,
        "wrong_when_determined": wrong,
        "accuracy_when_determined": corr / max(int(det.sum()), 1),
        "chance_baseline_determined": 1.0 / 3.0,
    }

# D. Arithmetic probe: induced permutation on one-hot states
# ----------------------------------------------------------------------------
def balanced_ternary_value(block) -> int:
    val = 0
    for t in block:
        val = val * 3 + t
    return val


def balanced_add(a: int, b: int, trits: int = 6) -> int:
    digits, carry = [], 0
    for _ in range(trits):
        da, db = a % 3, b % 3
        if da == 2:
            da = -1
        if db == 2:
            db = -1
        s = da + db + carry
        carry = 0
        while s > 1:
            s -= 3
            carry += 1
        while s < -1:
            s += 3
            carry -= 1
        digits.append(s)
        a //= 3
        b //= 3
    val = 0
    for d in reversed(digits):
        val = val * 3 + d
    return val


def probe_arithmetic(layers: list, wiring_residual: bool = True) -> dict:
    """Run F on every one-hot basis state; argmax decode -> induced map
    pi: {0..728} -> {0..728}.  In balanced-ternary numerals check whether pi
    equals x -> -x, x+1, x-1, 2x (mod 3^6)."""
    E = np.eye(VACUUM_DIM)
    Y = stack_forward(E, layers, residual=wiring_residual)
    pi = Y.argmax(axis=1)
    is_perm = len(set(pi.tolist())) == VACUUM_DIM

    xs = np.array([balanced_ternary_value(ALL_BLOCKS[i]) for i in range(VACUUM_DIM)])
    fx = np.array([balanced_ternary_value(ALL_BLOCKS[pi[i]]) for i in range(VACUUM_DIM)])

    tests = {
        "identity": xs,
        "negation": -xs,
        "x_plus_1": np.array([balanced_add(x, 1) for x in xs]),
        "x_minus_1": np.array([balanced_add(x, -1) for x in xs]),
        "x_times_2": np.array([balanced_add(x, x) for x in xs]),
    }
    agreement = {name: int((fx == exp).sum()) for name, exp in tests.items()}
    return {
        "induced_map_is_permutation": bool(is_perm),
        "fixed_points": int((pi == np.arange(VACUUM_DIM)).sum()),
        "agreement_counts_of_729": agreement,
        "best_match": max(agreement, key=agreement.get),
    }


# ----------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------
def main() -> None:
    t0 = time.perf_counter()
    layers = load_all_layers()
    print(f"Loaded {len(layers)} TPH layers from {WEIGHTS_ROOT}")

    forensics = probe_forensics(layers)
    print("\n=== A. FORENSICS ===")
    print(f"  LayerNorm drift from identity: {forensics['layernorm_max_drift_from_identity']:.6f}")
    print(f"  verdict hint: {forensics['verdict_hint']}")

    dynamics = probe_dynamics(layers)
    print("\n=== B. DYNAMICS (first 8 runs) ===")
    for r in dynamics["dynamics_runs"][:8]:
        print(f"  {r['wiring']:28s} {r['start']:16s} |x|: "
              f"{r['norm_first']} -> {r['norm_last']} diverged@{r['diverged_at_step']}")

    rule30 = probe_rule30(layers)
    print("\n=== C. RULE 30 SIDEWAYS-OPERATOR PROBE ===")
    for k, v in rule30.items():
        print(f"  {k}: {v}")

    arith = probe_arithmetic(layers)
    print("\n=== D. ARITHMETIC PROBE (induced one-hot map) ===")
    for k, v in arith.items():
        print(f"  {k}: {v}")

    report = {
        "engine": "TPH-CPU-Calculator",
        "weights_root": str(WEIGHTS_ROOT),
        "layers": len(layers),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000, 1),
        "forensics": forensics,
        "dynamics": dynamics,
        "rule30_sideways_probe": rule30,
        "arithmetic_probe": arith,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved report to {OUT_JSON}")


if __name__ == "__main__":
    main()
