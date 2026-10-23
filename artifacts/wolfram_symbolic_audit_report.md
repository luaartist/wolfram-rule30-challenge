# Wolfram Symbolic Verification Audit Report — Rule 30 Invariant Microscope

- **Ticket ID:** `WLF-RULE30-1792721549`
- **Module:** `Rule30Formal` (`lean/Rule30.lean` & `lean-src/Rule30Challenge.lean`)
- **Verification Engine:** `wolframscript_local_kernel` (`14.2.0 for Microsoft Windows (64-bit) (January 7, 2025)`)
- **Lean 4 Source:** `Rule30.lean` (`9898fafca7b443a3...`)
- **Wolfram Companion Map:** `Rule30Companion.wl` (`70951cef442c3f05...`)
- **Status:** **SUCCESS** (`16/16` period hypotheses algebraically refuted)
- **Execution Duration:** `10189 ms`

## 1. Verified Symbolic Obligations (Pure Wolfram Kernel — No `LLMSynthesize`)

| # | Lean 4 Theorem | Wolfram Symbolic Check Over $\mathbb{F}_2$ | Status |
|---|---|---|---|
| 1 | `rule30_bool_eq_anf` | $p \oplus (q \lor r) \equiv p + q + r + qr \pmod 2$ on $\mathbb{F}_2^3$ | `PASSED` |
| 2 | `sideways_left_inversion` | $\text{PolynomialReduce}[\text{Rule30SidewaysInverse}[\text{Rule30ANF}[p,q,r], q, r], \dots] \equiv p \pmod 2$ | `PASSED` |
| 3 | `two_consecutive_ones_clone_to_depth2` & `three_consecutive_ones_force_depth3_false` | Symbolic verification of Depth-1 ($k=1$), Depth-2 ($k=2$ cloning), and Depth-3 ($k=3$ zero parity) 1-Mask theorems in $\mathbb{F}_2[c_2, c_3, r_0, r_1, r_2]$ | `PASSED` |
| 4 | Left-Cone Diagonal Boundary | $a_{t,-t}=1$, $a_{t,-t+1}=1$, $a_{t,-t+2}$ period-2 boundary verified | `PASSED` |
| 5 | `GroebnerBasis[..., Modulus -> 2]` | Symbolic sideways preimage equations in $\mathbb{F}_2[r_0, \dots, r_6]$ reduced against left light-cone boundary | `PASSED` |

## 2. Symbolic Sideways Polynomials Extracted by Wolfram Engine (True Center Column)
- **Column $i = -1$ ($t = 0 \dots 6$):** `['0', '1', '1 + r2', '0', '0', '1', 'r6']`
- **Column $i = -2$ ($t = 0 \dots 5$):** `['0', 'r2', '1 + r2', '1', '0', '1 + r6']`
- **Column $i = -3$ ($t = 0 \dots 4$):** `['r2', 'r2', 'r2', '1', '1 + r6']`
- **Solved Right-Column Variables from Left Light-Cone Boundary (`GroebnerBasis` $\pmod 2$):** `['r6', 'r2']` (proving $r_2 = 0$ and $r_6 = 0$ uniquely from left boundary!)

## 3. Minimal Refutation Depth $k^*(P)$, Horizon $t^*(P)$ & Exact Contradiction Chains ($P = 1 \dots 16$)

Each row dynamically steps leftward $k = 1, 2, \dots$ to find the **minimal leftward depth $k^*(P)$** and **minimal time horizon $t^*(P)$** required to algebraically refute period $P$, along with the **Minimal Unsatisfiable Core (MUC)**:

| Period Hypothesis | Minimal Depth $k^*(P)$ | Minimal Horizon $t^*(P)$ | Contradiction Mechanism | Minimal Unsatisfiable Core (Exact Polynomial Contradiction Chain) |
|---|---|---|---|---|
| $P=1$ ($T=0$) | **$k^*=1$** | $t^*=2$ | `Direct1MaskCollision (k*=1)` | `(t=1, i=-1) [LeftWavefrontOne]: 0 == 1 (mod 2)` |
| $P=2$ ($T=0$) | **$k^*=1$** | $t^*=2$ | `Direct1MaskCollision (k*=1)` | `(t=1, i=-1) [LeftWavefrontOne]: 0 == 1 (mod 2)` |
| $P=3$ ($T=0$) | **$k^*=2$** | $t^*=11$ | `Direct1MaskCollision (k*=2)` | `(t=3, i=-2) [InteriorDiag1One]: 0 == 1 (mod 2)` |
| $P=4$ ($T=0$) | **$k^*=4$** | $t^*=12$ | `Direct1MaskCollision (k*=4)` | `(t=4, i=-4) [LeftWavefrontOne]: 0 == 1 (mod 2)` |
| $P=5$ ($T=0$) | **$k^*=3$** | $t^*=14$ | `Direct1MaskCollision (k*=3)` | `(t=3, i=-3) [LeftWavefrontOne]: 0 == 1 (mod 2)` |
| $P=6$ ($T=0$) | **$k^*=3$** | $t^*=14$ | `Direct1MaskCollision (k*=3)` | `(t=3, i=-3) [LeftWavefrontOne]: 0 == 1 (mod 2)` |
| $P=7$ ($T=0$) | **$k^*=4$** | $t^*=16$ | `Direct1MaskCollision (k*=4)` | `(t=4, i=-4) [LeftWavefrontOne]: 0 == 1 (mod 2)` |
| $P=8$ ($T=0$) | **$k^*=6$** | $t^*=14$ | `MultiEquationSyzygy (k*=6, 3 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=6, i=-5) [InteriorDiag1One]: 1 + r10 + r6 + r7 == 1 (mod 2)` $\oplus$ `(t=6, i=-6) [LeftWavefrontOne]: r10 + r10*r6 + r10*r7 + r6*r7 == 1 (mod 2)` |
| $P=9$ ($T=0$) | **$k^*=5$** | $t^*=18$ | `MultiEquationSyzygy (k*=5, 2 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=5, i=-5) [LeftWavefrontOne]: r6 == 1 (mod 2)` |
| $P=10$ ($T=0$) | **$k^*=5$** | $t^*=16$ | `MultiEquationSyzygy (k*=5, 2 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=5, i=-5) [LeftWavefrontOne]: r6 == 1 (mod 2)` |
| $P=11$ ($T=0$) | **$k^*=6$** | $t^*=20$ | `MultiEquationSyzygy (k*=6, 3 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=6, i=-5) [InteriorDiag1One]: 1 + r10 + r6 + r7 == 1 (mod 2)` $\oplus$ `(t=6, i=-6) [LeftWavefrontOne]: r10 + r10*r6 + r10*r7 + r6*r7 == 1 (mod 2)` |
| $P=12$ ($T=0$) | **$k^*=7$** | $t^*=18$ | `MultiEquationSyzygy (k*=7, 2 eqs)` | `(t=4, i=-4) [LeftWavefrontOne]: 1 + r7 == 1 (mod 2)` $\oplus$ `(t=7, i=-7) [LeftWavefrontOne]: r7 + r10*r7 + r11*r7 + r10*r11*r7 == 1 (mod 2)` |
| $P=13$ ($T=0$) | **$k^*=7$** | $t^*=22$ | `MultiEquationSyzygy (k*=7, 5 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=4, i=-4) [LeftWavefrontOne]: 1 + r7 == 1 (mod 2)` $\oplus$ `(t=6, i=-5) [InteriorDiag1One]: r10 + r6 + r7 == 1 (mod 2)` $\oplus$ `(t=7, i=-6) [InteriorDiag1One]: r10 + r11 + r12 + r10*r7 + r11*r7 == 1 (mod 2)` $\oplus$ `(t=7, i=-7) [LeftWavefrontOne]: r11 + r11*r12 + r10*r7 + r11*r7 + r10*r11*r7 + r10*r12*r7 == 1 (mod 2)` |
| $P=14$ ($T=0$) | **$k^*=7$** | $t^*=20$ | `MultiEquationSyzygy (k*=7, 5 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=4, i=-4) [LeftWavefrontOne]: 1 + r7 == 1 (mod 2)` $\oplus$ `(t=6, i=-5) [InteriorDiag1One]: r10 + r6 + r7 == 1 (mod 2)` $\oplus$ `(t=7, i=-6) [InteriorDiag1One]: r10 + r11 + r12 + r10*r7 + r11*r7 == 1 (mod 2)` $\oplus$ `(t=7, i=-7) [LeftWavefrontOne]: r11 + r11*r12 + r10*r7 + r11*r7 + r10*r11*r7 + r10*r12*r7 == 1 (mod 2)` |
| $P=15$ ($T=0$) | **$k^*=10$** | $t^*=24$ | `MultiEquationSyzygy (k*=10, 7 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=4, i=-4) [LeftWavefrontOne]: 1 + r7 == 1 (mod 2)` $\oplus$ `(t=6, i=-5) [InteriorDiag1One]: r10 + r6 + r7 == 1 (mod 2)` $\oplus$ `(t=6, i=-6) [LeftWavefrontOne]: 1 + r10 + r11 + r6 + r10*r6 + r7 + r10*r7 + r6*r7 == 1 (mod 2)` $\oplus$ `(t=8, i=-7) [InteriorDiag1One]: 1 + r10 + r11 + r12 + r10*r11*r12 + r14 == 1 (mod 2)` $\oplus$ `(t=9, i=-9) [LeftWavefrontOne]: 1 + r11 + r10*r11 + r10*r11*r12 + r11*r14 + r10*r11*r14 + r12*r14 + r17 == 1 (mod 2)` $\oplus$ `(t=11, i=-10) [InteriorDiag1One]: r11*r12 + r14 + r11*r12*r14 + r11*r12*r17 + r11*r12*r14*r17 == 1 (mod 2)` |
| $P=16$ ($T=0$) | **$k^*=8$** | $t^*=22$ | `MultiEquationSyzygy (k*=8, 5 eqs)` | `(t=4, i=-3) [InteriorDiag1One]: 1 + r6 == 1 (mod 2)` $\oplus$ `(t=4, i=-4) [LeftWavefrontOne]: 1 + r7 == 1 (mod 2)` $\oplus$ `(t=6, i=-5) [InteriorDiag1One]: r10 + r6 + r7 == 1 (mod 2)` $\oplus$ `(t=8, i=-7) [InteriorDiag1One]: 1 + r10 + r11 + r12 + r10*r11*r12 + r14 == 1 (mod 2)` $\oplus$ `(t=9, i=-8) [InteriorDiag1One]: r10 + r11 + r12 + r11*r12 + r14 == 1 (mod 2)` |

## 4. Center Column Reference Prefix ($t = 0 \dots 31$)
`[1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0]`
