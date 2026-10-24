# Zone 4 Verdict - Sawtooth Conjecture & Kit Ether Alignment (2026-10-24)

## 1. The question (posed brutally)

Was the 15/16/17 survival plateau at w = 9..11 an absolute constant bound
(Possibility A: "jackpot", a width-independent decide theorem) or an artifact
of something (Possibility B)?

## 2. The answer: Possibility B, in its true form

The transducer is EXACT (calibrated 12/12 against brute force at w = 5,6,7),
so it is not array truncation. The plateau is the flat segment of a GROWING
sawtooth, analogous to const1's 6,8,8,10,10,12,12 (where Condrey proved
`T <= w + 2`).

Full sweep (T = 28):

| pattern | w=5..8 | w=9..11 | w=12,13 | w=14 | w=15 | C = T_surv - w (w=11..15) |
|---------|--------|---------|---------|------|------|---------------------------|
| const1  | 6,8,8,10 | 10,12,12 | 14,14 | 16 | 16 | 1, 2, 1, 2, 1 |
| p2_01   | 9,10,10,15 | 17,17,17 | 17,17 | 20 | 22 | 6, 5, 4, 6, 7 |
| p3_001  | 9,9,12,12 | 15,15,15 | 17,17 | 24 | 24 | 4, 5, 4, **10**, 9 |
| p4_0011 | 12,12,12,12 | 16,16,16 | 19,19 | 19 | 20 | 5, 7, 6, 5, 5 |

The p4 prediction from the period-7 crystal was exact at w = 12..14: survival = 19
with forced 1s at k = {5, 12, 19, 26} (spacing 7, matching the spatial-period-7
crystal x = 2 mod 7).

## 3. Empirical Conjecture (Not Yet a Proven Law): `T <= w + C(pattern)`

- **Status**: **Conjecture**, not yet a proven theorem.
- For `p3_001`, the offset `C = T_surv - w` jumped from `{4, 5, 4}` at `w = 11..13`
  to **`10`** at `w = 14` (`T_surv = 24`), so `w <= 15` data alone does not establish
  that `C` stays bounded for `001` (likely reflecting the largerspatial period `12`
  of the period-3 ether).
- More importantly, proving **any** finite survival bound for all finite-support
  widths `w` is logically equivalent to the open prize subproblems (`Q01` for `01`
  in `Ruliology.CellularAutomata.Rule30ZeroBoundary`). A linear bound `T <= w + C`
  is stronger than `Q01` itself and requires an inductive invariant over `w`, not a
  finite-window `decide +kernel` check.

## 4. Alignment with the Kit's Ethers (`Rule30Ether.lean` & `Rule30EtherThree.lean`)

1. **The 7 x 4 torus (`Rule30EtherTorusCheck.lean`) reproduces the kit's period-4 ether**:
   - In [`Rule30Ether.lean`](../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30Ether.lean),
     `etherTable` defines the exact spatial-period-7, temporal-period-4 crystal (`B1..B5 c c`):
     ```
     t=0: [1,0,0,0,0,0,0]
     t=1: [1,1,0,0,0,0,1]
     t=2: [0,0,1,0,0,1,1]
     t=3: [1,1,1,1,1,1,0]
     ```
   - Column 5 reads `[0,0,1,1]` (period 4, `0011`) and column 1 reads `[0,1,0,1]`
     (period 2, `01`). Having the sideways transducer independently reconstruct this
     7 x 4 torus confirms the transducer's exactness.
2. **The `001` crystal is already known in the kit (`Rule30EtherThree.lean`)**:
   - [`Rule30EtherThree.lean`](../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30EtherThree.lean)
     defines `ether3Table`, a **12 x 3 spacetime ether** (spatial period 12, temporal
     period 3, with glide symmetry `ether3 (j + 4) phi = ether3 j (phi + 1)`) whose columns
     host both `001` and `011`.
   - Furthermore, `Rule30EtherThreeNoWall.lean` proves (`no_wall_le_12`) that no attachment
     column of the 12 x 3 ether has a wall of width `<= 12`, and an exhaustive C search found
     none up to width `23`.
3. **Time-shift reduction (`Rule30TimeShiftReduction.lean` vs `Rule30ZeroBoundary.lean`)**:
   - `Rule30TimeShiftReduction.lean` generalizes the reduction from a transient `T` to a
     pure-periodic start at row `T` (of support width `W = w0 + T`) for arbitrary words `w`.
   - For `01`, this matches `Q01_iff_staged` and `no_eventual_period_two` in
     [`Rule30ZeroBoundary.lean`](../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean).
     It cleanly packages the transient into the initial support width `W`, leaving the
     unbounded-width problem (`forall W`) as the true mathematical barrier.

## 5. Formal certificates in `Rule30PrizeKit/`

- `Rule30PrizeKit/Rule30EtherTorusCheck.lean`: renamed from `Rule30Ether.lean` to avoid
  colliding with `Ruliology.CellularAutomata.Rule30Ether`. Certifies the 7 x 4 torus rule
  check (`decide +kernel`, 28 cells) and column readings.
- `Rule30PrizeKit/Rule30ChairLadder.lean`: formal verification of the K-Universal Chair
  Ladder (`K = 4, 6, 8, 10`), 2-adic child substitution, and qutrit (3-preimage) Corner-3
  non-recurrence.
- `Rule30PrizeKit/Rule30TimeShiftReduction.lean`: general `EventuallyWord w <-> Exists T, PureWord (cell T) w`
  reduction.

## 6. Active Inductive & Symbolic Attacks Beyond Finite-Width Search

1. **Symbolic Induction on `K` for the Chair Ladder (Wall A)**:
   Prove by induction on `m` (`K = 2m + 4`) that the 7-state Chair `chairMask (2m+4) m`
   is a fixed point of `image (2m+4) false`, removing the `|u| <= 6` ceiling.
2. **Forbidden-Word / Subshift Entropy Attack on `Q01` (`Rule30ZeroBoundary.lean`)**:
   Under an alternating center, the free bits `s_k = cell (T + 2k + 1) (-1)` satisfy
   `cell (T + 2k + 1) 1 = !s_k` (`p1_odd`), cannot be eventually periodic (`alternating_free_bits_clock`),
   and avoid `00` (`golden`) and `11111` (`col1_black_among_five`). Using width-`K` right-strip
   transfer operators to extract all forbidden words of `s_k` at higher widths tests how fast
   the topological entropy of the allowed free-bit subshift drops with `K`.

## Addendum: the kit's pre-existing sideways machinery (discovered same night)

Grep of Rule30PrizeKit/lean revealed the sideways story is PARTIALLY built:

- Rule30PeriodTwoSideways.lean: `Psi R` (the sideways reconstruction of the
  left half from the right half against the alternating center), `Psi_unique`,
  and the reduction `CQ01_iff_Psi : CQ01 <-> forall R, FinSupp R -> not FinSupp (Psi R)`
  - the period-2 question is ALREADY reduced in the kit to: the reconstructed
    left row is infinitely supported for every finitely supported R.
- Rule30ZeroBoundary.lean: `back` (backward transducer), `back_fin_iff`
  (line 427: when the preimage is finitely supported), and
  `Q01_iff_Theta : Q01 <-> forall f, not FinSupp (Theta f)` (line 762).
- Rule30ZeroBoundaryStripe.lean: a finitely supported row never evolves into
  a stripe-tailed one (the ...10101 stripe = the Condrey standing wave).

Connection to tonight's work: the Wolfram transducer reconstructLeftSeed is a
finite-window computation of Psi R; the sawtooth data (forced 1s at about
w + gap marching out with the width) is the empirical shape of
not FinSupp (Psi R). Rule30TimeShiftReduction.lean (new, compiles clean) adds
the missing piece for the FULL-LINE prize setting: transient T reduces to pure
start of width W = w0 + T, so the full problem reduces to the T = 0
pure-periodic bound at width W = T - the same shape the sideways files
establish on the left half.

## Next targets (updated)

1. The 001 ether: find the crystal hosting period 3 (p3 survival grows to
   24 at w = 14, 15, so SOME obstruction exists - likely a larger torus).
2. The T <= w + C(p) theorem: the forcing induction on the crystal, making
   the sawtooth law a theorem rather than data - connect to Psi R and
   CQ01_iff_Psi for the period-2 case.
3. Port the transducer itself to Lean for per-w decide certificates.
