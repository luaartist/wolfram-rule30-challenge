import Ruliology.CellularAutomata.Rule30StripCertificates

namespace Rule30ChairLadderMinimal

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30MaskedJen
open Ruliology.CellularAutomata.Rule30StripCertificates

/-!
# Minimal Self-Contained Formalization of `chair_fixed_all_m` and Its Single-Seed Consequences

This file provides a minimal, self-contained formalization of the all-width (`∀ m : Nat`,
`K = 2 * m + 4`) 7-state Chair theorem (`chair_fixed_all_m`) and separates the four distinct
dynamical properties required to connect right-strip bitmask theorems to the actual single-seed
Rule 30 center column (`Rule30Prize.Problem1`):

1. **Set Invariance (§2, Unconditional for all `m : Nat`):**
   - `chair_fixed_all_m`: `image (2 * m + 4) false (chairMask (2 * m + 4) m) = chairMask (2 * m + 4) m`.
   - `iterWhite_chairMask_all_m`: iterating `image (2 * m + 4) false` any number of steps `d : Nat`
     leaves `chairMask (2 * m + 4) m` invariant.
   - `colConst_chairMask_true_all_m`: bit `0` (`cell t (j + 1)`) is identically `true` across all
     7 states of `chairMask (2 * m + 4) m` (`colConst (2 * m + 4) (chairMask (2 * m + 4) m) true = true`).

2. **Attraction vs. Non-Global Attraction (§3):**
   - **Within the 8-state wave-residue slice `waveSliceMask (2 * m + 4) m` (Unconditional for all `m : Nat`):**
     `waveSlice_attracts_to_chair_all_m` proves that 1 white step maps all 8 octants (including the
     missing Corner-3 state `chairStateAt m 3`) onto the 7-state Chair:
     `image (2 * m + 4) false (waveSliceMask (2 * m + 4) m) = chairMask (2 * m + 4) m`.
   - **Failure of global attraction on `fullSet (2 * m + 4)` (Unconditional for all `m : Nat`):**
     `chair_not_global_attractor_on_fullSet_all_m` proves that the all-zero strip state `0` satisfies
     `stripStep (2 * m + 4) false false 0 = 0` and `(chairMask (2 * m + 4) m).testBit 0 = false`, so
     `image (2 * m + 4) false` never contracts `fullSet (2 * m + 4)` into `chairMask (2 * m + 4) m`.
   - **Punctured non-zero attraction on `eraseZero (fullSet K)` (`K = 4, 6, 8`):**
     Once state `0` is removed (`eraseZero (fullSet K)`), iterating `image K false` contracts all
     `2^K - 1` non-zero strip states onto `chairMask K m` (`eraseZero_attracts_to_chair_K4_K6_K8`).

3. **Actual Single-Seed Trajectory Persistence Along White Runs (§4, Unconditional for all `m : Nat`):**
   - `actual_strip_in_chair_of_waveSlice_white_run_all_m`: if at time `T` the actual single-seed strip
     `encRow T j (2 * m + 4)` to the right of column `j` lies in `waveSliceMask (2 * m + 4) m` and
     column `j` is white (`false`) on `[T, T + d]`, then for all `1 ≤ s ≤ d + 1`:
     (a) `encRow (T + s) j (2 * m + 4)` lies in `chairMask (2 * m + 4) m`,
     (b) `encRow (T + s) j (2 * m + 4) ≠ chairStateAt m 3`, and
     (c) `cell (T + s) (j + 1) = true`.

4. **Boundary / Masked-Jen Contradiction & Explicit Remaining Hypotheses (§5, Unconditional Reduction for all `m : Nat`):**
   - `not_eventuallyWord_of_white_phase_chair_trap_all_m`: for any `m : Nat` and any non-empty
     word `w : List Bool`, if `EventuallyWord w` holds and the actual single-seed right strip
     `encRow t 0 (2 * m + 4)` lies in `chairMask (2 * m + 4) m` at every white center step `t ≥ T'`,
     then `orCol 0 t = true` for all `t ≥ T'`, which contradicts `Rule30MaskedJen.orCol_not_eventuallyPeriodic`.
   - Explicit statement of the remaining hypotheses (`RemainingWhitePhaseChairTrapHypothesis`,
     `RemainingPuncturedNonZeroAttractionHypothesis`) that are **not** discharged by `chair_fixed_all_m` alone.
-/

/-! ## §1. Core Definitions -/

/-- The 2-adic standing-wave residue `r(m) = 1, 5, 21, 85, 341, ...` (`0101...01₂` of bit-length `2*m + 1`). -/
def waveResidue : Nat → Nat
  | 0 => 1
  | m + 1 => 4 * waveResidue m + 1

/-- The 7 inhabited Chair octants (missing Corner `3 = 011₂`). -/
def chairOctants : List Nat := [0, 1, 2, 4, 5, 6, 7]

/-- All 8 octants `0..7` of the wave-residue slice (including Corner `3`). -/
def waveSliceOctants : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Canonical state formula for octant `k` at level `m` (even strip width `K = 2 * m + 4`). -/
def chairStateAt (m k : Nat) : Nat :=
  k * 2 ^ (2 * m + 1) + waveResidue m

/-- The 7 Chair states at width `K = 2 * m + 4`. -/
def chairStates (K m : Nat) : List Nat :=
  chairOctants.map (fun k => k * (1 <<< (K - 3)) + waveResidue m)

/-- Bitmask of the 7 Chair states at width `K = 2 * m + 4`. -/
def chairMask (K m : Nat) : Nat :=
  (chairStates K m).foldl (fun acc s => acc ||| (1 <<< s)) 0

/-- The 8 wave-residue slice states (the 7 Chair states plus Corner 3) at width `K = 2 * m + 4`. -/
def waveSliceStates (K m : Nat) : List Nat :=
  waveSliceOctants.map (fun k => k * (1 <<< (K - 3)) + waveResidue m)

/-- Bitmask of the 8 wave-residue slice states at width `K = 2 * m + 4`. -/
def waveSliceMask (K m : Nat) : Nat :=
  (waveSliceStates K m).foldl (fun acc s => acc ||| (1 <<< s)) 0

/-- Appends the 2-bit alternating suffix `01₂` to the low end of `x`: `(x <<< 2) ||| 1 = 4 * x + 1`. -/
def pad01 (x : Nat) : Nat :=
  (x <<< 2) ||| 1

/-- Scale-invariant 3-bit octant transition map induced by `stripStep 4 false z` at base level `m = 0`. -/
def octantStep (k : Nat) (z : Bool) : Nat :=
  stripStep 4 false z (2 * k + 1) / 2

/-- Iterate the white transfer operator `image K false` `q` times on a bitmask `S`. -/
def iterWhite (K : Nat) : Nat → Nat → Nat
  | 0, S => S
  | q + 1, S => iterWhite K q (image K false S)

/-- Clear bit `0` of a bitmask `S`, leaving only non-zero strip states `1 ≤ r < 2^K`. -/
def eraseZero (S : Nat) : Nat := (S >>> 1) <<< 1

/-! ## §2. Property 1: Set Invariance (`chair_fixed_all_m`, `∀ m : Nat`) -/

theorem waveResidue_lt_pow (m : Nat) : waveResidue m < 2 ^ (2 * m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    unfold waveResidue
    have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.pow_add]
      omega
    omega

theorem chairStates_eq_map_chairStateAt (m : Nat) :
    chairStates (2 * m + 4) m = chairOctants.map (chairStateAt m) := by
  unfold chairStates chairStateAt
  have hshift : (1 <<< (2 * m + 4 - 3)) = 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 4 - 3 = 2 * m + 1 by omega, Nat.shiftLeft_eq, Nat.one_mul]
  simp [hshift]

theorem waveSliceStates_eq_map_chairStateAt (m : Nat) :
    waveSliceStates (2 * m + 4) m = waveSliceOctants.map (chairStateAt m) := by
  unfold waveSliceStates chairStateAt
  have hshift : (1 <<< (2 * m + 4 - 3)) = 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 4 - 3 = 2 * m + 1 by omega, Nat.shiftLeft_eq, Nat.one_mul]
  simp [hshift]

theorem testBit_pad01_zero (x : Nat) : (pad01 x).testBit 0 = true := by
  unfold pad01
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : (1 : Nat).testBit 0 = true := by decide
  rw [h1]
  simp

theorem testBit_pad01_one (x : Nat) : (pad01 x).testBit 1 = false := by
  unfold pad01
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : (1 : Nat).testBit 1 = false := by decide
  rw [h1]
  simp

theorem testBit_pad01_add_two (x i : Nat) : (pad01 x).testBit (i + 2) = x.testBit i := by
  unfold pad01
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : (1 : Nat).testBit (i + 2) = false := by
    rw [show (1 : Nat) = Bool.toNat true by rfl, testBit_toNat]
    simp
  rw [h1, Bool.or_false]
  simp

theorem four_mul_add_one_eq_pad01 (x : Nat) : 4 * x + 1 = pad01 x := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [testBit_pad01_zero, Nat.testBit_zero, decide_eq_true_eq]
    omega
  | succ i =>
    cases i with
    | zero =>
      rw [testBit_pad01_one, Nat.testBit_succ, Nat.testBit_zero, decide_eq_false_iff_not]
      omega
    | succ i =>
      rw [testBit_pad01_add_two, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (4 * x + 1) / 2 / 2 = x := by omega
      rw [hdiv]

theorem chairStateAt_succ_eq_pad01 (m k : Nat) :
    chairStateAt (m + 1) k = pad01 (chairStateAt m k) := by
  rw [← four_mul_add_one_eq_pad01]
  change k * 2 ^ (2 * (m + 1) + 1) + (4 * waveResidue m + 1) =
    4 * (k * 2 ^ (2 * m + 1) + waveResidue m) + 1
  have hp : k * 2 ^ (2 * (m + 1) + 1) = 4 * (k * 2 ^ (2 * m + 1)) := by
    rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, Nat.pow_add,
        show 2 ^ 2 = 4 by rfl, ← Nat.mul_assoc, Nat.mul_comm k 4, Nat.mul_assoc]
  rw [hp]
  omega

theorem chairStateAt_testBit_zero (m k : Nat) :
    (chairStateAt m k).testBit 0 = true := by
  induction m with
  | zero =>
    change (k * 2 + 1).testBit 0 = true
    rw [Nat.testBit_zero, decide_eq_true_eq]
    omega
  | succ m _ =>
    rw [chairStateAt_succ_eq_pad01, testBit_pad01_zero]

theorem chairStateAt_pos (m k : Nat) : 0 < chairStateAt m k := by
  have h0 := chairStateAt_testBit_zero m k
  by_cases h : chairStateAt m k = 0
  · rw [h, Nat.zero_testBit] at h0
    contradiction
  · omega

theorem chairStateAt_lt_pow (m k : Nat) (hk : k < 8) :
    chairStateAt m k < 2 ^ (2 * m + 4) := by
  unfold chairStateAt
  have hw := waveResidue_lt_pow m
  have hp : 2 ^ (2 * m + 4) = 8 * 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 4 = (2 * m + 1) + 3 by omega, Nat.pow_add]
    omega
  have hmul : k * 2 ^ (2 * m + 1) ≤ 7 * 2 ^ (2 * m + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Kleene Right-Wall Commutation Lemma (`stripStep_pad01`):**
    Whenever bit `0` of `r` is `true`, `pad01` commutes with `stripStep` under white left driving (`a = false`). -/
theorem stripStep_pad01 (K : Nat) (hK : 1 ≤ K) (z : Bool) (r : Nat) (hr : r.testBit 0 = true) :
    stripStep (K + 2) false z (pad01 r) = pad01 (stripStep K false z r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [testBit_pad01_zero]
    unfold stripStep
    rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, testBit_toNat, testBit_toNat]
    rw [testBit_pad01_zero]
    simp [show 0 < K + 2 by omega]
  | succ i =>
    cases i with
    | zero =>
      rw [testBit_pad01_one]
      unfold stripStep
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, testBit_toNat, testBit_toNat]
      have h2 : (pad01 r).testBit (1 + 1) = true := by
        rw [show 1 + 1 = 0 + 2 by rfl, testBit_pad01_add_two, hr]
      rw [testBit_pad01_zero, testBit_pad01_one, h2]
      simp [show 1 < K + 2 by omega, show ¬ (K + 1 ≤ 1) by omega]
    | succ k =>
      rw [testBit_pad01_add_two]
      unfold stripStep
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, testBit_toNat, testBit_toNat]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, testBit_toNat, testBit_toNat]
      have hlt : decide (k + 2 < K + 2) = decide (k < K) := by
        by_cases h : k < K <;> simp [h, show (k + 2 < K + 2) ↔ (k < K) by omega]
      have hleft : (decide (k + 2 ≥ 1) && (pad01 r).testBit (k + 2 - 1)) =
          (decide (k ≥ 1) && r.testBit (k - 1)) := by
        cases k with
        | zero =>
          simp [testBit_pad01_one]
        | succ k' =>
          have hsub : k' + 1 + 2 - 1 = k' + 2 := by omega
          rw [hsub, testBit_pad01_add_two]
          simp
      have hmid : (pad01 r).testBit (k + 2) = r.testBit k := testBit_pad01_add_two r k
      have hright : (pad01 r).testBit (1 + (k + 2)) = r.testBit (1 + k) := by
        rw [show 1 + (k + 2) = (1 + k) + 2 by omega, testBit_pad01_add_two]
      have h1 : decide (k + 2 ≥ K + 2 - 1) = decide (k ≥ K - 1) := by
        by_cases h : k ≥ K - 1
        · rw [decide_eq_true (by omega), decide_eq_true h]
        · rw [decide_eq_false (by omega), decide_eq_false h]
      have h2 : decide (k + 2 - (K + 2 - 1) = 0) = decide (k - (K - 1) = 0) := by
        by_cases h : k - (K - 1) = 0
        · rw [decide_eq_true (by omega), decide_eq_true h]
        · rw [decide_eq_false (by omega), decide_eq_false h]
      have hbound : (decide (k + 2 ≥ K + 2 - 1) && (decide (k + 2 - (K + 2 - 1) = 0) && z)) =
          (decide (k ≥ K - 1) && (decide (k - (K - 1) = 0) && z)) := by
        rw [h1, h2]
      rw [hlt, hleft, hmid, hright, hbound]
      simp only [Bool.and_false, Bool.or_false]

theorem stripStep_chairStateAt_zero (k : Nat) (hk : k < 8) (z : Bool) :
    stripStep 4 false z (chairStateAt 0 k) = chairStateAt 0 (octantStep k z) := by
  revert hk z
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro hk; omega

/-- **Universal Scale-Invariant Chair Step Theorem (`∀ m : Nat`)**:
    For every level `m : Nat`, every octant `k < 8`, and every right boundary bit `z : Bool`,
    `stripStep (2 * m + 4) false z (chairStateAt m k) = chairStateAt m (octantStep k z)`. -/
theorem stripStep_chairStateAt (m k : Nat) (hk : k < 8) (z : Bool) :
    stripStep (2 * m + 4) false z (chairStateAt m k) = chairStateAt m (octantStep k z) := by
  induction m with
  | zero => exact stripStep_chairStateAt_zero k hk z
  | succ m ih =>
    rw [show 2 * (m + 1) + 4 = (2 * m + 4) + 2 by omega,
        chairStateAt_succ_eq_pad01 m k,
        stripStep_pad01 (2 * m + 4) (by omega) z (chairStateAt m k) (chairStateAt_testBit_zero m k),
        ih, ← chairStateAt_succ_eq_pad01 m (octantStep k z)]

theorem lt_eight_of_mem_chairOctants (k : Nat) (hk : k ∈ chairOctants) : k < 8 := by
  revert k
  decide

theorem lt_eight_of_mem_waveSliceOctants (k : Nat) (hk : k ∈ waveSliceOctants) : k < 8 := by
  revert k
  decide

theorem octantStep_mem_chairOctants (k : Nat) (hk : k ∈ chairOctants) (z : Bool) :
    octantStep k z ∈ chairOctants ∧ octantStep k z < 8 := by
  revert k z
  decide

theorem octantStep_waveSlice_mem_chairOctants (k : Nat) (hk : k ∈ waveSliceOctants) (z : Bool) :
    octantStep k z ∈ chairOctants ∧ octantStep k z < 8 := by
  revert k z
  decide

theorem octantStep_surjective_on_chairOctants (k' : Nat) (hk' : k' ∈ chairOctants) :
    ∃ k ∈ chairOctants, ∃ z : Bool, octantStep k z = k' := by
  revert k'
  decide

theorem octantStep_surjective_from_waveSliceOctants (k' : Nat) (hk' : k' ∈ chairOctants) :
    ∃ k ∈ waveSliceOctants, ∃ z : Bool, octantStep k z = k' := by
  revert k'
  decide

private theorem foldl_or_shiftLeft_testBit (L : List Nat) (acc y : Nat) :
    (L.foldl (fun a s => a ||| (1 <<< s)) acc).testBit y =
      (acc.testBit y || L.any (fun s => decide (s = y))) := by
  induction L generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]

theorem testBit_chairMask_iff (K m y : Nat) :
    (chairMask K m).testBit y = true ↔ y ∈ chairStates K m := by
  unfold chairMask
  rw [foldl_or_shiftLeft_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨s, hs, heq⟩
    rw [decide_eq_true_eq] at heq
    subst heq
    exact hs
  · intro hy
    exact ⟨y, hy, decide_eq_true rfl⟩

theorem testBit_waveSliceMask_iff (K m y : Nat) :
    (waveSliceMask K m).testBit y = true ↔ y ∈ waveSliceStates K m := by
  unfold waveSliceMask
  rw [foldl_or_shiftLeft_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨s, hs, heq⟩
    rw [decide_eq_true_eq] at heq
    subst heq
    exact hs
  · intro hy
    exact ⟨y, hy, decide_eq_true rfl⟩

private theorem testBit_imageAux_iff (K : Nat) (a : Bool) (S : Nat) :
    ∀ n y : Nat,
      (imageAux K a S n).testBit y = true ↔
        ∃ r < n, S.testBit r = true ∧ (stripStep K a false r = y ∨ stripStep K a true r = y)
  | 0, y => by
    simp [imageAux]
  | n + 1, y => by
    rw [imageAux, Nat.testBit_or, Bool.or_eq_true_iff, testBit_imageAux_iff K a S n y]
    constructor
    · rintro (⟨r, hr, hS, hstep⟩ | htop)
      · exact ⟨r, by omega, hS, hstep⟩
      · cases hn : S.testBit n
        · simp [hn] at htop
        · simp only [hn, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft,
            Bool.or_eq_true_iff, decide_eq_true_eq] at htop
          exact ⟨n, by omega, hn, htop⟩
    · rintro ⟨r, hr, hS, hstep⟩
      by_cases hrn : r < n
      · exact Or.inl ⟨r, hrn, hS, hstep⟩
      · have heq : r = n := by omega
        subst heq
        right
        simp only [hS, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft,
          Bool.or_eq_true_iff, decide_eq_true_eq]
        exact hstep

/-- **Property 1A — Universal Chair Set Invariance (`chair_fixed_all_m`, `∀ m : Nat`)**:
    For every level `m : Nat` (even strip width `K = 2 * m + 4 ≥ 4`), the 7-state Chair bitmask
    `chairMask (2 * m + 4) m` is an exact fixed point of `image (2 * m + 4) false`. -/
theorem chair_fixed_all_m (m : Nat) :
    image (2 * m + 4) false (chairMask (2 * m + 4) m) = chairMask (2 * m + 4) m := by
  apply Nat.eq_of_testBit_eq
  intro y
  apply Bool.eq_iff_iff.mpr
  unfold image
  rw [testBit_imageAux_iff, testBit_chairMask_iff]
  constructor
  · rintro ⟨r, _, hSr, hstep⟩
    rw [testBit_chairMask_iff, chairStates_eq_map_chairStateAt m, List.mem_map] at hSr
    rcases hSr with ⟨k, hk, rfl⟩
    have hk8 : k < 8 := lt_eight_of_mem_chairOctants k hk
    rw [chairStates_eq_map_chairStateAt m, List.mem_map]
    rcases hstep with hfalse | htrue
    · rw [stripStep_chairStateAt m k hk8 false] at hfalse
      exact ⟨octantStep k false, (octantStep_mem_chairOctants k hk false).1, hfalse⟩
    · rw [stripStep_chairStateAt m k hk8 true] at htrue
      exact ⟨octantStep k true, (octantStep_mem_chairOctants k hk true).1, htrue⟩
  · intro hy
    rw [chairStates_eq_map_chairStateAt m, List.mem_map] at hy
    rcases hy with ⟨k', hk', rfl⟩
    obtain ⟨k, hk, z, hkz⟩ := octantStep_surjective_on_chairOctants k' hk'
    have hk8 : k < 8 := lt_eight_of_mem_chairOctants k hk
    refine ⟨chairStateAt m k, chairStateAt_lt_pow m k hk8, ?_, ?_⟩
    · rw [testBit_chairMask_iff, chairStates_eq_map_chairStateAt m, List.mem_map]
      exact ⟨k, hk, rfl⟩
    · cases z
      · left
        rw [stripStep_chairStateAt m k hk8 false, hkz]
      · right
        rw [stripStep_chairStateAt m k hk8 true, hkz]

/-- **Property 1B — Multi-Step White Run Invariance (`iterWhite_chairMask_all_m`, `∀ m d : Nat`)**:
    Iterating `image (2 * m + 4) false` any number of steps `d : Nat` leaves `chairMask (2 * m + 4) m` fixed. -/
theorem iterWhite_chairMask_all_m (m : Nat) : ∀ d : Nat,
    iterWhite (2 * m + 4) d (chairMask (2 * m + 4) m) = chairMask (2 * m + 4) m
  | 0 => rfl
  | d + 1 => by
    rw [iterWhite, chair_fixed_all_m m, iterWhite_chairMask_all_m m d]

/-- Every state `r` in `chairMask (2 * m + 4) m` has bit `0` (`cell t (j + 1)`) equal to `true`. -/
theorem testBit_zero_of_mem_chairMask_all_m (m r : Nat)
    (hr : (chairMask (2 * m + 4) m).testBit r = true) :
    r.testBit 0 = true := by
  rw [testBit_chairMask_iff, chairStates_eq_map_chairStateAt m, List.mem_map] at hr
  rcases hr with ⟨k, _, rfl⟩
  exact chairStateAt_testBit_zero m k

private theorem allBelow_true {p : Nat → Bool} (hp : ∀ i, p i = true) : ∀ n, allBelow p n = true
  | 0 => rfl
  | n + 1 => by rw [allBelow, allBelow_true hp n, hp n]; rfl

/-- **Property 1C — Universal Column-1 Constancy on the Chair (`colConst_chairMask_true_all_m`)**:
    For every `m : Nat`, `colConst (2 * m + 4) (chairMask (2 * m + 4) m) true = true`. -/
theorem colConst_chairMask_true_all_m (m : Nat) :
    colConst (2 * m + 4) (chairMask (2 * m + 4) m) true = true := by
  unfold colConst
  refine allBelow_true (fun s => ?_) (2 ^ (2 * m + 4))
  cases hs : (chairMask (2 * m + 4) m).testBit s
  · rfl
  · rw [testBit_zero_of_mem_chairMask_all_m m s hs]
    rfl

/-! ## §3. Property 2: Attraction vs. Non-Global Attraction -/

/-- **Property 2A — 1-Step Attraction on the 8-State Wave-Residue Slice (`waveSlice_attracts_to_chair_all_m`)**:
    For every `m : Nat`, applying 1 white step `image (2 * m + 4) false` to the full 8-state wave-residue
    slice `waveSliceMask (2 * m + 4) m` (which includes missing Corner 3) maps it onto the 7-state
    Chair `chairMask (2 * m + 4) m`. -/
theorem waveSlice_attracts_to_chair_all_m (m : Nat) :
    image (2 * m + 4) false (waveSliceMask (2 * m + 4) m) = chairMask (2 * m + 4) m := by
  apply Nat.eq_of_testBit_eq
  intro y
  apply Bool.eq_iff_iff.mpr
  unfold image
  rw [testBit_imageAux_iff, testBit_chairMask_iff]
  constructor
  · rintro ⟨r, _, hSr, hstep⟩
    rw [testBit_waveSliceMask_iff, waveSliceStates_eq_map_chairStateAt m, List.mem_map] at hSr
    rcases hSr with ⟨k, hk, rfl⟩
    have hk8 : k < 8 := lt_eight_of_mem_waveSliceOctants k hk
    rw [chairStates_eq_map_chairStateAt m, List.mem_map]
    rcases hstep with hfalse | htrue
    · rw [stripStep_chairStateAt m k hk8 false] at hfalse
      exact ⟨octantStep k false, (octantStep_waveSlice_mem_chairOctants k hk false).1, hfalse⟩
    · rw [stripStep_chairStateAt m k hk8 true] at htrue
      exact ⟨octantStep k true, (octantStep_waveSlice_mem_chairOctants k hk true).1, htrue⟩
  · intro hy
    rw [chairStates_eq_map_chairStateAt m, List.mem_map] at hy
    rcases hy with ⟨k', hk', rfl⟩
    obtain ⟨k, hk, z, hkz⟩ := octantStep_surjective_from_waveSliceOctants k' hk'
    have hk8 : k < 8 := lt_eight_of_mem_waveSliceOctants k hk
    refine ⟨chairStateAt m k, chairStateAt_lt_pow m k hk8, ?_, ?_⟩
    · rw [testBit_waveSliceMask_iff, waveSliceStates_eq_map_chairStateAt m, List.mem_map]
      exact ⟨k, hk, rfl⟩
    · cases z
      · left
        rw [stripStep_chairStateAt m k hk8 false, hkz]
      · right
        rw [stripStep_chairStateAt m k hk8 true, hkz]

/-- **Property 2B — Failure of Global Attraction on `fullSet (2 * m + 4)` (`chair_not_global_attractor_on_fullSet_all_m`)**:
    For every `m : Nat`, the all-zero vacuum strip `0 < 2 ^ (2 * m + 4)` satisfies:
    1. `(chairMask (2 * m + 4) m).testBit 0 = false` (`0` is not in the Chair),
    2. `stripStep (2 * m + 4) false false 0 = 0` (`0` is a fixed point under `(false, false)`),
    3. `(image (2 * m + 4) false (fullSet (2 * m + 4))).testBit 0 = true`, so
       `image (2 * m + 4) false (fullSet (2 * m + 4)) ≠ chairMask (2 * m + 4) m`. -/
theorem chair_not_global_attractor_on_fullSet_all_m (m : Nat) :
    (chairMask (2 * m + 4) m).testBit 0 = false ∧
    stripStep (2 * m + 4) false false 0 = 0 ∧
    (image (2 * m + 4) false (fullSet (2 * m + 4))).testBit 0 = true ∧
    image (2 * m + 4) false (fullSet (2 * m + 4)) ≠ chairMask (2 * m + 4) m := by
  have hnot0 : (chairMask (2 * m + 4) m).testBit 0 = false := by
    cases h : (chairMask (2 * m + 4) m).testBit 0
    · rfl
    · have hbit := testBit_zero_of_mem_chairMask_all_m m 0 h
      simp at hbit
  have hstep0 : stripStep (2 * m + 4) false false 0 = 0 := by
    unfold stripStep
    simp
  have himg0 : (image (2 * m + 4) false (fullSet (2 * m + 4))).testBit 0 = true := by
    unfold image
    rw [testBit_imageAux_iff]
    refine ⟨0, Nat.two_pow_pos (2 * m + 4), ?_, Or.inl hstep0⟩
    unfold fullSet
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.two_pow_pos (2 * m + 4))]
  refine ⟨hnot0, hstep0, himg0, ?_⟩
  intro heq
  rw [heq] at himg0
  rw [hnot0] at himg0
  contradiction

/-- **Property 2C — Punctured Non-Zero Attraction (`eraseZero_attracts_to_chair_K4_K6_K8`)**:
    Once the vacuum state `0` is removed via `eraseZero (fullSet K)` (leaving all `2^K - 1` non-zero
    strip states `1 ≤ r < 2^K`), iterating `image K false` contracts the entire non-zero state space
    onto `chairMask K m` at `K = 4, 6, 8`. -/
theorem eraseZero_attracts_to_chair_K4_K6_K8 :
    iterWhite 4 6 (eraseZero (fullSet 4)) = chairMask 4 0 ∧
    iterWhite 6 14 (eraseZero (fullSet 6)) = chairMask 6 1 ∧
    iterWhite 8 25 (eraseZero (fullSet 8)) = chairMask 8 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §4. Property 3: Actual Single-Seed Trajectory Persistence Along White Runs -/

/-- The strip encoding `Enc K t j r` uniquely determines `r < 2^K`. -/
theorem enc_unique {K t : Nat} {j : Int} {r₁ r₂ : Nat}
    (h1 : Enc K t j r₁) (h2 : Enc K t j r₂) : r₁ = r₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < K
  · rw [h1.2 k hk, h2.2 k hk]
  · have hge : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 hge)]

/-- Exact 1-step evolution of the actual single-seed right-strip integer `encRow t j K`. -/
theorem encRow_succ_eq_stripStep (K t : Nat) (j : Int) :
    encRow (t + 1) j K =
      stripStep K (cell t j) (cell t (j + 1 + K)) (encRow t j K) :=
  enc_unique (enc_encRow K (t + 1) j) (enc_step (enc_encRow K t j))

/-- Missing Corner 3 (`chairStateAt m 3`) is excluded from `chairMask (2 * m + 4) m` for every `m : Nat`. -/
theorem chairMask_testBit_corner3_false_all_m (m : Nat) :
    (chairMask (2 * m + 4) m).testBit (chairStateAt m 3) = false := by
  cases h : (chairMask (2 * m + 4) m).testBit (chairStateAt m 3)
  · rfl
  · rw [testBit_chairMask_iff, chairStates_eq_map_chairStateAt m, List.mem_map] at h
    rcases h with ⟨k, hk, heq⟩
    have hk3 : k = 3 := chairStateAt_injective m (lt_eight_of_mem_chairOctants k hk) (by omega) heq
    subst hk3
    simp [chairOctants] at hk

/-- If at time `t` on the actual single-seed trajectory `encRow t j (2 * m + 4)` lies in
    `chairMask (2 * m + 4) m` and `cell t j = false`, then at time `t + 1` the actual strip state
    `encRow (t + 1) j (2 * m + 4)` also lies in `chairMask (2 * m + 4) m`. -/
theorem actual_strip_step_in_chair_all_m (m t : Nat) (j : Int)
    (hmem : (chairMask (2 * m + 4) m).testBit (encRow t j (2 * m + 4)) = true)
    (hw : cell t j = false) :
    (chairMask (2 * m + 4) m).testBit (encRow (t + 1) j (2 * m + 4)) = true := by
  rw [← chair_fixed_all_m m]
  unfold image
  rw [testBit_imageAux_iff]
  refine ⟨encRow t j (2 * m + 4), (enc_encRow (2 * m + 4) t j).1, hmem, ?_⟩
  rw [encRow_succ_eq_stripStep (2 * m + 4) t j, hw]
  cases cell t (j + 1 + (2 * m + 4))
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If at time `t` on the actual single-seed trajectory `encRow t j (2 * m + 4)` lies in the
    8-state slice `waveSliceMask (2 * m + 4) m` and `cell t j = false`, then in 1 step at time `t + 1`
    the actual strip state enters `chairMask (2 * m + 4) m`. -/
theorem actual_strip_step_in_chair_of_waveSlice_all_m (m t : Nat) (j : Int)
    (hmem : (waveSliceMask (2 * m + 4) m).testBit (encRow t j (2 * m + 4)) = true)
    (hw : cell t j = false) :
    (chairMask (2 * m + 4) m).testBit (encRow (t + 1) j (2 * m + 4)) = true := by
  rw [← waveSlice_attracts_to_chair_all_m m]
  unfold image
  rw [testBit_imageAux_iff]
  refine ⟨encRow t j (2 * m + 4), (enc_encRow (2 * m + 4) t j).1, hmem, ?_⟩
  rw [encRow_succ_eq_stripStep (2 * m + 4) t j, hw]
  cases cell t (j + 1 + (2 * m + 4))
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Along any white run of column `j` (`∀ i < s, cell (T + i) j = false`), if the actual single-seed
    strip `encRow T j (2 * m + 4)` starts in `chairMask (2 * m + 4) m`, then it remains in
    `chairMask (2 * m + 4) m` at `T + s`. -/
theorem actual_strip_in_chair_white_run_all_m (m T : Nat) (j : Int)
    (h0 : (chairMask (2 * m + 4) m).testBit (encRow T j (2 * m + 4)) = true) :
    ∀ s : Nat, (∀ i < s, cell (T + i) j = false) →
      (chairMask (2 * m + 4) m).testBit (encRow (T + s) j (2 * m + 4)) = true
  | 0, _ => by simpa using h0
  | s + 1, hw => by
    have ih := actual_strip_in_chair_white_run_all_m m T j h0 s (fun i hi => hw i (by omega))
    rw [show T + (s + 1) = (T + s) + 1 by omega]
    exact actual_strip_step_in_chair_all_m m (T + s) j ih (hw s (by omega))

/-- **Property 3 — Actual Single-Seed Trajectory Entry & Persistence on White Runs
    (`actual_strip_in_chair_of_waveSlice_white_run_all_m`, `∀ m : Nat`)**:
    For every level `m : Nat` (strip width `K = 2 * m + 4`), if at step `T` the actual single-seed
    strip `encRow T j (2 * m + 4)` lies in the 8-state wave-residue slice `waveSliceMask (2 * m + 4) m`
    and column `j` is white for `d + 1` consecutive steps (`∀ i ≤ d, cell (T + i) j = false`),
    then for every `s` with `1 ≤ s ≤ d + 1`:
    1. `encRow (T + s) j (2 * m + 4)` lies in the 7-state Chair `chairMask (2 * m + 4) m`,
    2. `encRow (T + s) j (2 * m + 4) ≠ chairStateAt m 3` (Corner 3 is excluded), and
    3. `cell (T + s) (j + 1) = true` (the adjacent column `j + 1` is forced black). -/
theorem actual_strip_in_chair_of_waveSlice_white_run_all_m (m T d s : Nat) (j : Int)
    (hslice : (waveSliceMask (2 * m + 4) m).testBit (encRow T j (2 * m + 4)) = true)
    (hw : ∀ i ≤ d, cell (T + i) j = false)
    (hs1 : 1 ≤ s) (hsd : s ≤ d + 1) :
    (chairMask (2 * m + 4) m).testBit (encRow (T + s) j (2 * m + 4)) = true ∧
    encRow (T + s) j (2 * m + 4) ≠ chairStateAt m 3 ∧
    cell (T + s) (j + 1) = true := by
  have h1 : (chairMask (2 * m + 4) m).testBit (encRow (T + 1) j (2 * m + 4)) = true :=
    actual_strip_step_in_chair_of_waveSlice_all_m m T j hslice (by simpa using hw 0 (by omega))
  have hmem : (chairMask (2 * m + 4) m).testBit (encRow (T + s) j (2 * m + 4)) = true := by
    have hrun := actual_strip_in_chair_white_run_all_m m (T + 1) j h1 (s - 1) (fun i hi => by
      rw [show (T + 1) + i = T + (i + 1) by omega]
      exact hw (i + 1) (by omega))
    rwa [show (T + 1) + (s - 1) = T + s by omega] at hrun
  have hne : encRow (T + s) j (2 * m + 4) ≠ chairStateAt m 3 := by
    intro heq
    rw [heq, chairMask_testBit_corner3_false_all_m m] at hmem
    contradiction
  have hcell : cell (T + s) (j + 1) = true := by
    have hbit := testBit_zero_of_mem_chairMask_all_m m (encRow (T + s) j (2 * m + 4)) hmem
    have he := (enc_encRow (2 * m + 4) (T + s) j).2 0 (by omega)
    simp only [Nat.cast_zero, Int.add_zero] at he
    rwa [he]
  exact ⟨hmem, hne, hcell⟩

/-! ## §5. Property 4: Strongest Single-Seed Center Column Consequence, Boundary Contradiction,
    and Explicit Remaining Hypotheses -/

/-- Whenever `cell t 0 = false` implies that the actual single-seed right-strip `encRow t 0 (2 * m + 4)`
    lies in `chairMask (2 * m + 4) m`, the Masked-Jen column `orCol 0 t = cell t 0 || cell t 1`
    is forced to `true` at step `t`. -/
theorem orCol_eq_true_of_chair_at_white_all_m (m t : Nat)
    (hchair : cell t 0 = false → (chairMask (2 * m + 4) m).testBit (encRow t 0 (2 * m + 4)) = true) :
    orCol 0 t = true := by
  unfold orCol
  simp only [Int.zero_add]
  cases h0 : cell t 0
  · simp only [Bool.false_or]
    have hmem := hchair h0
    have hbit := testBit_zero_of_mem_chairMask_all_m m (encRow t 0 (2 * m + 4)) hmem
    have he := (enc_encRow (2 * m + 4) t 0).2 0 (by omega)
    simp only [Int.zero_add, Nat.cast_zero, Int.add_zero] at he
    rwa [he]
  · rfl

/-- **Explicit Remaining Hypothesis A (`RemainingWhitePhaseChairTrap`)**:
    For a level `m : Nat` and candidate center word `w : List Bool`, this hypothesis states that
    along the actual single-seed trajectory, there exists a time `T' : Nat` after which every
    white center step (`cell t 0 = false`) finds the right-strip `encRow t 0 (2 * m + 4)` inside
    `chairMask (2 * m + 4) m` (for instance, by entering `waveSliceMask (2 * m + 4) m` at the prior step). -/
def RemainingWhitePhaseChairTrap (m : Nat) : Prop :=
  ∃ T' : Nat, ∀ t : Nat, T' ≤ t →
    cell t 0 = false →
    (chairMask (2 * m + 4) m).testBit (encRow t 0 (2 * m + 4)) = true

/-- **Property 4A — Strongest Conditional Single-Seed Center Column Theorem (`not_eventuallyWord_of_white_phase_chair_trap_all_m`)**:
    For every level `m : Nat` (strip width `K = 2 * m + 4`) and every non-empty candidate word `w : List Bool`
    (`0 < w.length`), if `RemainingWhitePhaseChairTrap m` holds whenever `EventuallyWord w` holds,
    then `¬ EventuallyWord w` on the actual single-seed Rule 30 trajectory.

    **Proof mechanism**:
    1. By `orCol_eq_true_of_chair_at_white_all_m` (derived from `testBit_zero_of_mem_chairMask_all_m`),
       `RemainingWhitePhaseChairTrap m` forces `orCol 0 t = true` for all `t ≥ T'`.
    2. Hence `orCol 0` is eventually periodic with period `1` from `T'` onward.
    3. Together with `EventuallyWord w` (which makes `cell t 0` eventually periodic with period `w.length`),
       this directly contradicts `Rule30MaskedJen.orCol_not_eventuallyPeriodic` (proved from the single-seed
       boundary and Rule 30 bijectivity). -/
theorem not_eventuallyWord_of_white_phase_chair_trap_all_m (m : Nat) (w : List Bool)
    (hw : 0 < w.length)
    (hreach : EventuallyWord w → RemainingWhitePhaseChairTrap m) :
    ¬ EventuallyWord w := by
  intro hev
  obtain ⟨T', hT'⟩ := hreach hev
  rcases hev with ⟨T, hT⟩
  have hcper : ∀ t, T ≤ t → cell (t + w.length) 0 = cell t 0 := by
    intro t ht
    rw [hT t ht, hT (t + w.length) (by omega),
      show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]
  refine orCol_not_eventuallyPeriodic 0 ⟨T, w.length, hw, hcper⟩
    ⟨T', 1, by omega, fun t ht => ?_⟩
  rw [orCol_eq_true_of_chair_at_white_all_m m (t + 1) (hT' (t + 1) (by omega)),
      orCol_eq_true_of_chair_at_white_all_m m t (hT' t ht)]

/-- **Property 4B — Universal Discharge of the Zero-Split White-Invariance & Column-1 Constancy Obligations**:
    In the Dalí Cross Zero-Vacuum Split framework (`Rule30Submission.lean`), when the punctured
    white warmup `W_init` at even width `K = 2 * m + 4` equals `chairMask (2 * m + 4) m`, both:
    1. the white-step fixed-point obligation `(image (2 * m + 4) false W_init == W_init) = true`, and
    2. the white column-1 constancy obligation `colConst (2 * m + 4) W_init true = true`
    are unconditionally discharged for **every** `m : Nat`. -/
theorem chair_discharges_zeroSplit_white_invariance_all_m (m : Nat) :
    (image (2 * m + 4) false (chairMask (2 * m + 4) m) == chairMask (2 * m + 4) m) = true ∧
    colConst (2 * m + 4) (chairMask (2 * m + 4) m) true = true := by
  refine ⟨beq_iff_eq.mpr (chair_fixed_all_m m), colConst_chairMask_true_all_m m⟩

/-- **Explicit Remaining Hypothesis B (`RemainingPuncturedAttraction`)**:
    At general level `m : Nat` (width `K = 2 * m + 4`), while `waveSlice_attracts_to_chair_all_m`
    proves 1-step contraction from the 8-state slice `waveSliceMask (2 * m + 4) m` for all `m : Nat`
    and `eraseZero_attracts_to_chair_K4_K6_K8` proves contraction from the full punctured non-zero
    space `eraseZero (fullSet K)` at `K = 4, 6, 8` (and `Rule30Submission.lean` certifies `K = 10, 12`),
    the general all-`m` punctured warmup contraction from `eraseZero (fullSet (2 * m + 4))` is: -/
def RemainingPuncturedAttraction (m q0 : Nat) : Prop :=
  iterWhite (2 * m + 4) q0 (eraseZero (fullSet (2 * m + 4))) = chairMask (2 * m + 4) m

/-- **Explicit Remaining Hypothesis C (`RemainingPeriod2Reachability`)**:
    Under the alternating period-2 center hypothesis `∀ k : Nat, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false`,
    white steps (`cell (T + 2 * k + 1) 0 = false`) alternate with black steps (`cell (T + 2 * k) 0 = true`),
    so white-step invariance (`chair_fixed_all_m`) alone does not trap the trajectory across the intervening
    black steps. The remaining reachability obligation required to connect `chair_fixed_all_m` to all-onset
    period-2 exclusion at width `K = 2 * m + 4` is: -/
def RemainingPeriod2Reachability (m T : Nat) : Prop :=
  (∀ k : Nat, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) →
  ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
    (chairMask (2 * m + 4) m).testBit (encRow (T + 2 * k + 1) 0 (2 * m + 4)) = true

/-- **Corollary (`no_period2_from_T_of_RemainingPeriod2Reachability`)**:
    For any level `m : Nat` and onset `T : Nat`, if `RemainingPeriod2Reachability m T` holds, then
    the single-seed center column cannot have alternating period-2 behavior starting at `T`. -/
theorem no_period2_from_T_of_RemainingPeriod2Reachability (m T : Nat)
    (hreach : RemainingPeriod2Reachability m T) :
    ¬ (∀ k : Nat, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) := by
  intro hper2
  obtain ⟨k0, hk0⟩ := hreach hper2
  let w : List Bool := [true, false]
  have hev : EventuallyWord w := by
    refine ⟨T, fun t ht => ?_⟩
    have hdiv : t = T + 2 * ((t - T) / 2) + (t - T) % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one (t - T) with h0 | h1
    · rw [h0] at hdiv
      have ht' : t = T + 2 * ((t - T) / 2) := by omega
      rw [ht', (hper2 ((t - T) / 2)).1]
      simp [w, h0]
    · rw [h1] at hdiv
      have ht' : t = T + 2 * ((t - T) / 2) + 1 := by omega
      rw [ht', (hper2 ((t - T) / 2)).2]
      simp [w, h1]
  refine not_eventuallyWord_of_white_phase_chair_trap_all_m m w (by decide) (fun _ => ?_) hev
  refine ⟨T + 2 * k0, fun t ht hwhite => ?_⟩
  have hdiv : t = T + 2 * ((t - T) / 2) + (t - T) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one (t - T) with h0 | h1
  · exfalso
    have ht' : t = T + 2 * ((t - T) / 2) := by omega
    rw [ht', (hper2 ((t - T) / 2)).1] at hwhite
    contradiction
  · have ht' : t = T + 2 * ((t - T) / 2) + 1 := by omega
    rw [ht']
    exact hk0 ((t - T) / 2) (by omega)

end Rule30ChairLadderMinimal

/-! ## §6. Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'Rule30ChairLadderMinimal.chair_fixed_all_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadderMinimal.chair_fixed_all_m

/-- info: 'Rule30ChairLadderMinimal.waveSlice_attracts_to_chair_all_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadderMinimal.waveSlice_attracts_to_chair_all_m

/-- info: 'Rule30ChairLadderMinimal.chair_not_global_attractor_on_fullSet_all_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadderMinimal.chair_not_global_attractor_on_fullSet_all_m

/-- info: 'Rule30ChairLadderMinimal.actual_strip_in_chair_of_waveSlice_white_run_all_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadderMinimal.actual_strip_in_chair_of_waveSlice_white_run_all_m

/-- info: 'Rule30ChairLadderMinimal.not_eventuallyWord_of_white_phase_chair_trap_all_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadderMinimal.not_eventuallyWord_of_white_phase_chair_trap_all_m

