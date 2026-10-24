# Zone 4 Verdict - Sawtooth, not Cap; the Ether is Real (2026-10-23, night session)

## The question (posed brutally)

Was the 15/16/17 survival plateau at w = 9..11 an absolute constant bound
(Possibility A: "jackpot", a width-independent decide theorem) or an artifact
of something (Possibility B)?

## The answer: Possibility B, in its true form

The transducer is EXACT (calibrated 12/12 against brute force at w = 5,6,7),
so it is not array truncation. The plateau is the flat segment of a GROWING
sawtooth, exactly analogous to const1's own 6,8,8,10,10,12,12 (which nobody
mistakes for a cap, since Condrey proved T <= w+2).

Full sweep (T = 28):

| pattern | w=5..8 | w=9..11 | w=12,13 | w=14 | w=15 |
|---------|--------|---------|---------|------|------|
| const1  | 6,8,8,10 | 10,12,12 | 14,14 | 16 | 16 |
| p2_01   | 9,10,10,15 | 17,17,17 | 17,17 | 20 | 22 |
| p3_001  | 9,9,12,12 | 15,15,15 | 17,17 | 24 | 24 |
| p4_0011 | 12,12,12,12 | 16,16,16 | 19,19 | 19 | 20 |

The p4 prediction from the crystal law was EXACT: at w=12..14 survival = 19
with forced 1s at k = {5, 12, 19, 26} - spacing exactly 7 - the pure
spatial-period-7 crystal x = 2 (mod 7).

## The true law

T <= w + C(pattern): Condrey's theorem shape generalized to periods 2, 3, 4.
Period 1 forces the period-2 spatial wave (max zero-gap 1); period 4 forces
the period-7 ether crystal (max zero-gap 6). A finite seed absorbs the
crystal's 1s inside [-w, -1] and dies at the first crystal 1 beyond -w.

## The ether crystal (machine-extracted and torus-verified)

With the crystal continued on the right (1s at 2 mod 7), the full spacetime
configuration closes as a 7 x 4 torus on which Rule 30 holds at every cell:

  t=0: [1,0,0,0,0,0,0]
  t=1: [1,1,0,0,0,0,1]
  t=2: [0,0,1,0,0,1,1]
  t=3: [1,1,1,1,1,1,0]

Column 5 reads [0,0,1,1] (period 4, 0011). Column 1 reads [0,1,0,1]
(period 2, 01). ONE ether hosts BOTH periods - as different columns.
Every column has temporal period 4, so this ether hosts NO period-3 column:
the obstruction for 001 is a different crystal. That is the sharpest open
target (and explains why p3's forced tails were messy).

## Formal certificates (both compile clean, file-redirected verification)

- Rule30PrizeKit/Rule30Ether.lean: the 7x4 torus rule check (decide+kernel,
  28 cells), the 0011 and 0101 column readings, and the full column census.
  This certifies that no bounded-window (time or space) method can exclude
  periods 2 or 4 for general initial conditions - only finite-seed
  hypotheses carry the exclusion.
- Rule30PrizeKit/Rule30ChairLadder.lean: re-verified clean (exit 0, no output).

## What was REFUTED tonight (kept for the record)

- "Survival saturates at absolute 15/16/17" - REFUTED at w = 14, 15
  (p2: 20, 22; p3: 24, 24; p4: 19, 20).
- The proposed "Sideways Zero-Gap Bound (<= 17) decide theorem" - NOT
  formalized because it is FALSE as an absolute claim. The zero-gap
  structure itself (max gap 6 for 0011) is real and lives inside the
  T <= w + C(p) law.

## Next targets

1. The 001 ether: find the crystal hosting period 3 (p3 survival grows to
   24 at w = 14, 15, so SOME obstruction exists - likely a larger torus).
2. The T <= w + C(p) theorem: the forcing induction on the crystal, making
   the sawtooth law a theorem rather than data.
3. Port the transducer itself to Lean for per-w decide certificates.
