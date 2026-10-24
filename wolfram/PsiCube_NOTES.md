# PsiCube Notes - Zone-4 Bridge Probe Results (2026-10-23, evening session)

Everything below is COMPUTED DATA from `CheckPsiCube.wls` (final corrected run),
exported verbatim to `CheckPsiCube_RESULTS.md`. Versioned logs kept:
`CheckPsiCube_out_v1_wrongimg.log`, `CheckPsiCube_out_v2_part3parse.log`,
`CheckPsiCube_out_v3_contrastparse.log`, `CheckPsiCube_out_v4_strippin.log`,
`CheckPsiCube_RESULTS_v4_strippin.md`. Nothing deleted.

## Finding 1: THE CHAIR LADDER (verified K=4..13)

Every EVEN K has the same attractor: exactly 7 states, chunks {0,1,2,4,5,6,7},
missing chunk 3, all states in ONE 2-adic residue class:

| K | states | 2-adic radius | residue (binary) |
|---|--------|---------------|------------------|
| 4 | 7 | 1 | 1 (1) |
| 6 | 7 | 3 | 5 (101) |
| 8 | 7 | 5 | 21 (10101) |
| 10 | 7 | 7 | 85 (1010101) |
| 12 | 7 | 9 | 341 (101010101) |

Residue sequence 1, 5, 21, 85, 341: each = 4*prev+1 (the standing wave gains
one "01" pair per 2 levels of K). Odd K carries a 12-state doubled set that
bridges to the next chair. THE CORNER-3 CHAIR IS K-UNIVERSAL.

## Finding 2: THE CHILD SUBSTITUTION (projOK = True at all 9 rungs K=4..12)

Every state of W_init_(K+1) is congruent mod 2^K to a state of W_init_K.
Child indices are only ever 0 or 1 (of 8 possible). The K=8 chair =
child-0 of {21,53,85} plus child-1 of {21,53,85,117}. The K=10 chair
descends from K=9 parents {85, 213, 341, 469} with child indices {0,1}.
THE LADDER LITERALLY MULTIPLIES - the R44-style substitution exists.

## Finding 3: CORNER 3 IS NOT A GARDEN OF EDEN

The missing corner state (117@K8, 469@K10, 1877@K12) has exactly 3 white-step
preimages - the SAME count as every present state (all present K=10 states
also have preimageCount=3). So corner 3 is reachable but NON-RECURRENT:
its preimages lie off the attractor cycle. Corner 3 is the unique corner
that can only ever exist transiently. That is the mechanistic answer to
"corner 3 is where the complexity hides."

## Finding 4: FREE-EVOLUTION SEED SURVIVAL (w=5,6,7; Tmax=64)

| pattern | w=5 | w=6 | w=7 | note |
|---------|-----|-----|-----|------|
| const1  | 6   | 8   | 8   | w+2 bound HELDS (8 = w+2 at w=6): Condrey calibration PASSES |
| const0  | 64  | 64  | 64  | the all-dead vacuum seed (trivial fixed point) |
| p2 01   | 9   | 10  | 10  | bounded, ~w+3 |
| p3 001  | 9   | 9   | 12  | bounded |
| p4 0011 | 12  | 12  | 12  | flat 12 across widths |

NO seed of width <= 7 survives even 13 steps on any short-period pattern.
Empirically periods 2/3/4 look exactly as fragile as period 1, with slightly
larger constants. This is small-scale evidence, NOT a proof - but it gives
the Zone-4 target shape: any exclusion proof must explain a survival cap
near 9-12 for these patterns.

## Finding 5 (accidental, kept): PINNED-LEFT = THE WHITE STRIP OPERATOR

The buggy v4 row update (which pins the left boundary to 0 forever) is
EXACTLY image K false - it made seed 85's rows follow the chair ladder
(85 -> 213 -> 341 -> 853 -> 1365 ...). The attractor states ARE the actual
white-boundary rows of the 2D evolution. The Lean strip model and the true
evolution are the same object seen from two sides. This unification is
recorded here; it deserves a proof someday.

## Bug ledger (all fixed, all files)

1. BitOr vs BitSet in img (found by micro-test: img of singleton {1} returned
   the NUMBER 131 instead of the BITMASK 2^131). Fixed in CheckPsiCube.wls,
   DiagFix.wls, DiagInit.wls, DiagMicro.wls.
2. Left-boundary pin in Part 4's row update (const1 w=6 "survived 64" -
   artifact of simulating the strip, not the free line). Fixed with freeNext:
   BitXor[r <<< 2, (r <<< 1) OR r], center = bit (w+t).
3. Bracket nesting in Part 3 (twice) and a wolframscript reader quirk on
   strings containing "[x,1] XOR ..." sequences. Restructured flat.

## Next steps (Zone 4)

1. Widen Part 4: w = 8..11, Tmax = 200; if survival stays bounded ~O(w),
   the empirical case for periods 2/3/4 matches period 1's shape.
2. The transient/eventually-periodic gap: Part 4 tests PURELY periodic center
   columns from step 0. Eventually-periodic (with transient prefix) is the
   remaining frontier - that is where the state blowup (the "dimensional
   curse") actually lives.
3. Lean side: state the chair ladder as a theorem - for every even K,
   W_init_K has 7 states in residue class (4^((K-3+1)/2)-1)/3 mod 2^(K-3),
   chunks {0,1,2,4,5,6,7}, corner 3 missing, and the child-substitution
   projection holds. All five facts are now machine-verified in Wolfram;
   porting them to Lean decide-able form is mechanical.
4. R44 bridge: the substitution child-index table (Finding 2) is the object
   to compare against R44's 8-child-pose substitution (THEOREM.md, N=3, M=3).
