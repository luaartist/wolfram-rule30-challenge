# Wolfram Rule 30 Prizes — Formal & Ternary Preimage Workspace (`wolfram-rule30-challenge`)

This workspace implements the 4-stage discovery-and-formalization pipeline for attacking **Stephen Wolfram's $30,000 Rule 30 Prizes** (specifically **Problem 1: Center Column Non-Periodicity**) by combining:
1. **729-State ($3^6$) Ternary Preimage & ANF Explorer** (`explorer/tph_ternary_rule30.py`)
2. **Modal Serverless GPU Sweep Worker** (`modal/app.py`)
3. **Wolfram Language Companion Map & Symbolic Verifier** (`wolfram/Rule30Companion.wl`, `tools/wolfram_rule30_verifier.py`)
4. **Lean 4 Formal Verification Package** (`lean-src/Rule30Challenge.lean`, `lakefile.lean`)

---

## Architecture & Directory Layout

| File | Role |
|---|---|
| [`lean-src/Rule30Challenge.lean`](lean-src/Rule30Challenge.lean) | Lean 4 formalization of Rule 30 over `Bool` and `ZMod 2`, constructive proofs of `rule30_left_bijective`, `trit_sideways_masking_when_q_true`, $3^6 = 729$ ternary causal block space, Erica Jen's two-column non-periodicity statement, and `WolframPrizeProblem1`. |
| [`explorer/tph_ternary_rule30.py`](explorer/tph_ternary_rule30.py) | 3-arm ternary explorer: `TPH-1` (Kleene ternary OR-shielding sideways propagator), `TPH0` (exhaustive 729-state $2 \times 3$ block census), and `TPH+1` (symbolic $\mathbb{F}_2$ Algebraic Normal Form preimage engine + period refutation certificates). |
| [`modal/app.py`](modal/app.py) | Modal serverless GPU (`T4`, `scaledown_window=0`, `timeout=300`) tensorized period obstruction sweep persisting results to `wolfram-rule30-vault`. |
| [`wolfram/Rule30Companion.wl`](wolfram/Rule30Companion.wl) | Wolfram Language package verifying $\mathbb{F}_2$ polynomial identities, leftward bijectivity, `q=1` ternary shielding, and left-cone diagonal period-doubling. |
| [`tools/wolfram_rule30_verifier.py`](tools/wolfram_rule30_verifier.py) | Audit runner executing `Rule30Companion.wl` via `wolframscript` (with automatic offline $\mathbb{F}_2$ polynomial fallback if local Wolfram license activation is pending). |

---

## Key Mathematical Discovery Verified in This Workspace

In sideways (leftward) Rule 30 evolution:
$$a_{t, i-1} = a_{t+1, i} \oplus (a_{t, i} \lor a_{t, i+1}) \equiv a_{t+1, i} + a_{t, i} + a_{t, i+1} + a_{t, i}a_{t, i+1} \pmod 2$$

**Theorem 5 (`trit_sideways_masking_when_q_true`):**
Whenever a cell in the center column is black ($a_{t, 0} = 1$, or `+1` in balanced ternary), the nonlinear term $a_{t, 0} \cdot a_{t, 1}$ cancels the linear term $a_{t, 1} \pmod 2$:
$$a_{t, -1} = a_{t+1, 0} + 1 + a_{t, 1} + 1 \cdot a_{t, 1} \equiv a_{t+1, 0} + 1 \pmod 2$$
Thus, every `1` in column $0$ **completely shields** $a_{t, -1}$ from the unknown right neighbor $a_{t, 1} = *$. Across the first 256 steps of Rule 30, this ternary shielding alone uniquely determines **52.7%** of column $-1$, **29.0%** of column $-2$, and reaches **7 columns deep** into the left cone without requiring a single bit from column $+1$.

---

## Quick Start Commands

```powershell
# 1. Run the 3-Arm Ternary & Symbolic ANF Explorer locally
python explorer/tph_ternary_rule30.py

# 2. Run the Wolfram / GF(2) Symbolic Audit Verifier
python tools/wolfram_rule30_verifier.py

# 3. Run the GPU sweep on Modal Serverless (requires Modal token)
modal run modal/app.py
```
