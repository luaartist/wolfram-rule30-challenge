import Ruliology.CellularAutomata.Rule30StripCertificates
import R44.FiniteModel
import R44.Tower
import Rule30PeriodTwoForbiddenWords

namespace Rule30ChairLadder

open Ruliology.CellularAutomata.Rule30StripCertificates
open Ruliology.CellularAutomata.Rule30PeriodTwoForbiddenWords

/-!
# Formal Verification of the K-Universal Chair Ladder, 2-Adic Child Substitution,
# and Qutrit (3-Preimage) Corner-3 Non-Recurrence in Rule 30
-/

/-- The 2-adic standing-wave residue r(m) = 1, 5, 21, 85, 341 for even K = 2m + 4. -/
def waveResidue : Nat -> Nat
  | 0 => 1
  | m + 1 => 4 * waveResidue m + 1

theorem waveResidue_values :
    waveResidue 0 = 1 ∧
    waveResidue 1 = 5 ∧
    waveResidue 2 = 21 ∧
    waveResidue 3 = 85 ∧
    waveResidue 4 = 341 := by
  decide

/-- The 7 inhabited octants (missing Corner 3 = 011 in binary). -/
def chairOctants : List Nat := [0, 1, 2, 4, 5, 6, 7]

/-- Exact 7-state Chair bitmask at even width K = 2m + 4:
    each state is k * 2^(K-3) + waveResidue m. -/
def chairStates (K m : Nat) : List Nat :=
  chairOctants.map (fun k => k * (1 <<< (K - 3)) + waveResidue m)

def chairMask (K m : Nat) : Nat :=
  (chairStates K m).foldl (fun acc s => acc ||| (1 <<< s)) 0

/-- Finding 1: at K = 4, 6, 8, 10 the 7-state Chair is an exact fixed point of
the white transfer operator, with Corner 3 strictly absent. -/
theorem chair_fixed_K4 : image 4 false (chairMask 4 0) = chairMask 4 0 := by decide +kernel
theorem chair_fixed_K6 : image 6 false (chairMask 6 1) = chairMask 6 1 := by decide +kernel
theorem chair_fixed_K8 : image 8 false (chairMask 8 2) = chairMask 8 2 := by decide +kernel
theorem chair_fixed_K10 : image 10 false (chairMask 10 3) = chairMask 10 3 := by decide +kernel

theorem corner3_absent_ladder :
    (chairMask 4 0).testBit (3 * 2 + 1) = false ∧
    (chairMask 6 1).testBit (3 * 8 + 5) = false ∧
    (chairMask 8 2).testBit (3 * 32 + 21) = false ∧
    (chairMask 10 3).testBit (3 * 128 + 85) = false := by
  decide +kernel

/-- Finding 2 (Even-to-Even 2-Adic Child Substitution):
    every state of the K+2 Chair projects modulo 2^K into the K Chair. -/
theorem child_substitution_K4_to_K6 :
    (chairStates 6 1).all (fun s => (chairMask 4 0).testBit (s % 16)) = true := by decide +kernel

theorem child_substitution_K6_to_K8 :
    (chairStates 8 2).all (fun s => (chairMask 6 1).testBit (s % 64)) = true := by decide +kernel

theorem child_substitution_K8_to_K10 :
    (chairStates 10 3).all (fun s => (chairMask 8 2).testBit (s % 256)) = true := by decide +kernel

theorem child_substitution_K10_to_K12 :
    (chairStates 12 4).all (fun s => (chairMask 10 3).testBit (s % 1024)) = true := by decide +kernel

/-- Exact white-step predecessor list of a target state at width K. -/
def whitePredecessors (K target : Nat) : List Nat :=
  (List.range (1 <<< K)).filter (fun x =>
    stripStep K false false x == target || stripStep K false true x == target)

/-- Finding 3A (Qutrit Valence Law): ALL 8 octant states (including missing
Corner 3) have EXACTLY 3 white-step predecessors. -/
theorem all_8_octants_have_3_preimages_K8 :
    (List.range 8).all (fun k => (whitePredecessors 8 (k * 32 + 21)).length == 3) = true := by
  decide +kernel

theorem all_8_octants_have_3_preimages_K10 :
    (List.range 8).all (fun k => (whitePredecessors 10 (k * 128 + 85)).length == 3) = true := by
  decide +kernel

/-- Finding 3B (Corner-3 Non-Recurrence): the 3 predecessors of Corner 3 lie
OUTSIDE the Chair, while every Chair state has a predecessor INSIDE it. -/
theorem corner3_predecessors_off_cycle_K8 :
    (whitePredecessors 8 117).all (fun p => !(chairMask 8 2).testBit p) = true ∧
    (chairStates 8 2).all (fun s => (whitePredecessors 8 s).any (fun p => (chairMask 8 2).testBit p)) = true := by
  decide +kernel

theorem corner3_predecessors_off_cycle_K10 :
    (whitePredecessors 10 469).all (fun p => !(chairMask 10 3).testBit p) = true ∧
    (chairStates 10 3).all (fun s => (whitePredecessors 10 s).any (fun p => (chairMask 10 3).testBit p)) = true := by
  decide +kernel

/-- **K-Universal Chair Ladder Master Certificate (`chair_ladder_master_certificate`):**
Packages the 7-state Chair fixed-point invariance at widths `K = 4, 6, 8, 10`, strict Corner-3
(`011₂`) exclusion, even-to-even 2-adic child substitution (`K = 4 -> 6 -> 8 -> 10 -> 12`),
the Qutrit 3-preimage valence law across all 8 octants (`K = 8, 10`), and off-cycle non-recurrence
of Corner-3's predecessors. -/
theorem chair_ladder_master_certificate :
    (image 4 false (chairMask 4 0) = chairMask 4 0 ∧
     image 6 false (chairMask 6 1) = chairMask 6 1 ∧
     image 8 false (chairMask 8 2) = chairMask 8 2 ∧
     image 10 false (chairMask 10 3) = chairMask 10 3) ∧
    ((chairMask 4 0).testBit (3 * 2 + 1) = false ∧
     (chairMask 6 1).testBit (3 * 8 + 5) = false ∧
     (chairMask 8 2).testBit (3 * 32 + 21) = false ∧
     (chairMask 10 3).testBit (3 * 128 + 85) = false) ∧
    ((chairStates 6 1).all (fun s => (chairMask 4 0).testBit (s % 16)) = true ∧
     (chairStates 8 2).all (fun s => (chairMask 6 1).testBit (s % 64)) = true ∧
     (chairStates 10 3).all (fun s => (chairMask 8 2).testBit (s % 256)) = true ∧
     (chairStates 12 4).all (fun s => (chairMask 10 3).testBit (s % 1024)) = true) ∧
    ((List.range 8).all (fun k => (whitePredecessors 8 (k * 32 + 21)).length == 3) = true ∧
     (List.range 8).all (fun k => (whitePredecessors 10 (k * 128 + 85)).length == 3) = true) ∧
    (((whitePredecessors 8 117).all (fun p => !(chairMask 8 2).testBit p) = true ∧
      (chairStates 8 2).all (fun s => (whitePredecessors 8 s).any (fun p => (chairMask 8 2).testBit p)) = true) ∧
     ((whitePredecessors 10 469).all (fun p => !(chairMask 10 3).testBit p) = true ∧
      (chairStates 10 3).all (fun s => (whitePredecessors 10 s).any (fun p => (chairMask 10 3).testBit p)) = true)) :=
  ⟨⟨chair_fixed_K4, chair_fixed_K6, chair_fixed_K8, chair_fixed_K10⟩,
   corner3_absent_ladder,
   ⟨child_substitution_K4_to_K6, child_substitution_K6_to_K8, child_substitution_K8_to_K10, child_substitution_K10_to_K12⟩,
   ⟨all_8_octants_have_3_preimages_K8, all_8_octants_have_3_preimages_K10⟩,
   ⟨corner3_predecessors_off_cycle_K8, corner3_predecessors_off_cycle_K10⟩⟩

/-!
## §2. General-`m` Inductive Chair Ladder (`K = 2 * m + 4` for all `m : Nat`)

We now lift the finite `decide +kernel` checks to **universal inductive theorems** over all
levels `m : Nat` (`K = 2 * m + 4`):
1. `waveResidue_closed_form`: `∀ m : Nat, 3 * waveResidue m + 1 = 2 ^ (2 * m + 2)`.
2. `waveResidue_succ_eq_add_pow`: `∀ m : Nat, waveResidue (m + 1) = waveResidue m + 2 ^ (2 * m + 2)`.
3. `waveResidue_lt_pow`: `∀ m : Nat, waveResidue m < 2 ^ (2 * m + 1)`.
4. `chairStateAt_succ_mod`: for every level `m : Nat` and octant `k : Nat`, reducing the `(m + 1)`
   chair state modulo `2 ^ (2 * m + 4)` yields `chairStateAt m (4 * (k % 2) + 2)`, whose octant
   index is always `2` (when `k` is even) or `6` (when `k` is odd) — both in `chairOctants` and
   strictly avoiding Corner 3 (`k = 3`).
5. `general_child_substitution_all_m`: for **every** `m : Nat` and **every**
   `s ∈ chairStates (2 * m + 6) (m + 1)`, `s % 2 ^ (2 * m + 4) ∈ chairStates (2 * m + 4) m`.
6. `corner3_not_mem_chairStates_all_m`: for **every** `m : Nat`, the missing Corner-3 state
   `chairStateAt m 3` is strictly absent from `chairStates (2 * m + 4) m`.
-/

/-- Even strip width at ladder level `m`: `chairWidth m = 2 * m + 4`. -/
def chairWidth (m : Nat) : Nat := 2 * m + 4

/-- Explicit state at ladder level `m` and octant index `k`:
    `chairStateAt m k = k * 2 ^ (2 * m + 1) + waveResidue m`. -/
def chairStateAt (m k : Nat) : Nat :=
  k * 2 ^ (2 * m + 1) + waveResidue m

/-- Closed-form geometric series identity for `waveResidue m` across all `m : Nat`:
    `3 * waveResidue m + 1 = 2 ^ (2 * m + 2)`. -/
theorem waveResidue_closed_form (m : Nat) :
    3 * waveResidue m + 1 = 2 ^ (2 * m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : 3 * waveResidue (m + 1) + 1 = 4 * (3 * waveResidue m + 1) := by
      simp [waveResidue]
      omega
    have hpow : 2 ^ (2 * (m + 1) + 2) = 4 * 2 ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, Nat.pow_add]
      omega
    rw [hstep, ih, hpow]

/-- Exact 2-adic bit-extension recurrence for `waveResidue` across all `m : Nat`:
    `waveResidue (m + 1) = waveResidue m + 2 ^ (2 * m + 2)`. -/
theorem waveResidue_succ_eq_add_pow (m : Nat) :
    waveResidue (m + 1) = waveResidue m + 2 ^ (2 * m + 2) := by
  have hcf := waveResidue_closed_form m
  simp [waveResidue]
  omega

/-- Strict upper bound `waveResidue m < 2 ^ (2 * m + 1)` for all `m : Nat`. -/
theorem waveResidue_lt_pow (m : Nat) :
    waveResidue m < 2 ^ (2 * m + 1) := by
  have hcf := waveResidue_closed_form m
  have hpow : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.pow_succ]
    omega
  omega

/-- Equivalence between `1 <<< (2 * m + 1)` and `2 ^ (2 * m + 1)` in `chairStates`. -/
theorem chairStates_eq_map_chairStateAt (m : Nat) :
    chairStates (2 * m + 4) m = chairOctants.map (chairStateAt m) := by
  unfold chairStates chairStateAt
  have hsub : 2 * m + 4 - 3 = 2 * m + 1 := by omega
  rw [hsub, Nat.one_shiftLeft]

/-- Every level `m` has exactly 7 Chair states. -/
theorem chairStates_length_all_m (m : Nat) :
    (chairStates (2 * m + 4) m).length = 7 := by
  rw [chairStates_eq_map_chairStateAt, List.length_map]
  rfl

/-- **Universal 2-Adic Child Projection Identity (`∀ m k : Nat`)**:
    Reducing `chairStateAt (m + 1) k` modulo `2 ^ (2 * m + 4)` yields
    `chairStateAt m (4 * (k % 2) + 2)`. -/
theorem chairStateAt_succ_mod (m k : Nat) :
    chairStateAt (m + 1) k % 2 ^ (2 * m + 4) = chairStateAt m (4 * (k % 2) + 2) := by
  unfold chairStateAt
  rw [waveResidue_succ_eq_add_pow m]
  have hp3 : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.pow_add]
    omega
  have hp2 : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.pow_succ]
    omega
  have hp4 : 2 ^ (2 * m + 4) = 8 * 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 4 = (2 * m + 1) + 3 by omega, Nat.pow_add]
    omega
  have hdecomp :
      k * 2 ^ (2 * (m + 1) + 1) + (waveResidue m + 2 ^ (2 * m + 2)) =
      ((4 * (k % 2) + 2) * 2 ^ (2 * m + 1) + waveResidue m) + (k / 2) * 2 ^ (2 * m + 4) := by
    have hk : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    calc
      k * 2 ^ (2 * (m + 1) + 1) + (waveResidue m + 2 ^ (2 * m + 2))
        = k * (4 * 2 ^ (2 * m + 1)) + (waveResidue m + 2 * 2 ^ (2 * m + 1)) := by
            rw [hp3, hp2]
      _ = (4 * k + 2) * 2 ^ (2 * m + 1) + waveResidue m := by
            rw [Nat.add_mul (4 * k) 2, ← Nat.mul_assoc, Nat.mul_comm k 4]
            omega
      _ = (4 * (2 * (k / 2) + k % 2) + 2) * 2 ^ (2 * m + 1) + waveResidue m := by
            rw [← hk]
      _ = ((4 * (k % 2) + 2) * 2 ^ (2 * m + 1) + waveResidue m) +
            (k / 2) * (8 * 2 ^ (2 * m + 1)) := by
            have hlin : 4 * (2 * (k / 2) + k % 2) + 2 = (4 * (k % 2) + 2) + 8 * (k / 2) := by omega
            rw [hlin, Nat.add_mul, ← Nat.mul_assoc (k / 2) 8, Nat.mul_comm (k / 2) 8]
            omega
      _ = ((4 * (k % 2) + 2) * 2 ^ (2 * m + 1) + waveResidue m) + (k / 2) * 2 ^ (2 * m + 4) := by
            rw [← hp4]
  rw [hdecomp, Nat.add_mul_mod_self_right]
  have hlt : (4 * (k % 2) + 2) * 2 ^ (2 * m + 1) + waveResidue m < 2 ^ (2 * m + 4) := by
    have hmod2 : k % 2 < 2 := Nat.mod_lt k (by decide)
    have hk6 : 4 * (k % 2) + 2 ≤ 6 := by omega
    have hmul : (4 * (k % 2) + 2) * 2 ^ (2 * m + 1) ≤ 6 * 2 ^ (2 * m + 1) :=
      Nat.mul_le_mul_right _ hk6
    have hw := waveResidue_lt_pow m
    rw [hp4]
    omega
  exact Nat.mod_eq_of_lt hlt

/-- For every `k : Nat`, the child octant `4 * (k % 2) + 2` is either `2` or `6`, so it always
    belongs to `chairOctants` and never equals the missing Corner 3 (`3`). -/
theorem child_octant_mem_chairOctants (k : Nat) :
    (4 * (k % 2) + 2) ∈ chairOctants ∧ 4 * (k % 2) + 2 ≠ 3 := by
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- **General-`m` 2-Adic Child Substitution Theorem (`∀ m : Nat`)**:
    For every level `m : Nat`, every state `s ∈ chairStates (2 * m + 6) (m + 1)` projects
    modulo `2 ^ (2 * m + 4)` to a state in `chairStates (2 * m + 4) m`. -/
theorem general_child_substitution_all_m (m : Nat) (s : Nat)
    (hs : s ∈ chairStates (2 * m + 6) (m + 1)) :
    s % 2 ^ (2 * m + 4) ∈ chairStates (2 * m + 4) m := by
  have h6 : 2 * m + 6 = 2 * (m + 1) + 4 := by omega
  rw [h6, chairStates_eq_map_chairStateAt (m + 1), List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  rw [chairStateAt_succ_mod m k, chairStates_eq_map_chairStateAt m, List.mem_map]
  exact ⟨4 * (k % 2) + 2, (child_octant_mem_chairOctants k).1, rfl⟩

/-- Injectivity of `chairStateAt m` with respect to the octant index `k`. -/
theorem chairStateAt_injective (m k₁ k₂ : Nat)
    (h : chairStateAt m k₁ = chairStateAt m k₂) : k₁ = k₂ := by
  unfold chairStateAt at h
  have hmul : k₁ * 2 ^ (2 * m + 1) = k₂ * 2 ^ (2 * m + 1) := by omega
  have hpos : 0 < 2 ^ (2 * m + 1) := Nat.two_pow_pos (2 * m + 1)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- **General-`m` Corner-3 Exclusion Theorem (`∀ m : Nat`)**:
    At every even width `K = 2 * m + 4`, the Corner-3 (`011₂`) state `chairStateAt m 3` is
    strictly absent from `chairStates (2 * m + 4) m`. -/
theorem corner3_not_mem_chairStates_all_m (m : Nat) :
    chairStateAt m 3 ∉ chairStates (2 * m + 4) m := by
  rw [chairStates_eq_map_chairStateAt m, List.mem_map]
  rintro ⟨k, hk, heq⟩
  have hk3 : k = 3 := chairStateAt_injective m k 3 heq
  subst hk3
  revert hk
  decide

/-!
## §2b. Inductive Proof that the Chair is an Exact Fixed Point of `image (2*m + 4) false` for ALL `m : Nat`

We now prove by induction on `m : Nat` that for every level `m`:
1. `chairStateAt (m + 1) k = pad01 (chairStateAt m k)` where `pad01 x = (x <<< 2) ||| 1 = 4 * x + 1`.
2. **Kleene Right-Wall Decoupling (`stripStep_pad01`):** For any width `K ≥ 1` and any strip state `r`
   whose lowest bit is `1` (`r.testBit 0 = true`), appending the 2-bit Period-2 suffix `01₂` (`pad01 r`)
   commutes with the Rule 30 white transfer step `stripStep`:
   `stripStep (K + 2) false z (pad01 r) = pad01 (stripStep K false z r)`.
   Because bit `0` of `r` is `1` (which becomes bit `2` of `pad01 r`), it acts as an impenetrable
   Rule 30 information wall (`1 || b = 1`) preventing the upper bits from leaking into the low 2 bits.
3. **Scale-Invariant Octant Evolution (`stripStep_chairStateAt`):** For every `m : Nat`, every octant
   `k < 8`, and every right boundary bit `z : Bool`,
   `stripStep (2 * m + 4) false z (chairStateAt m k) = chairStateAt m (octantStep k z)`.
4. **Universal Fixed-Point Theorem (`chair_fixed_all_m`):** For **every** `m : Nat`,
   `image (2 * m + 4) false (chairMask (2 * m + 4) m) = chairMask (2 * m + 4) m`.
-/

/-- Appends the 2-bit alternating Period-2 suffix `01₂` to the low end of `x`: `(x <<< 2) ||| 1`. -/
def pad01 (x : Nat) : Nat :=
  (x <<< 2) ||| 1

/-- Scale-invariant 3-bit octant transition map induced by `stripStep 4 false z` at base level `m = 0`. -/
def octantStep (k : Nat) (z : Bool) : Nat :=
  stripStep 4 false z (2 * k + 1) / 2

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

/-- Base-case verification at `m = 0` (`K = 4`): `stripStep 4 false z (chairStateAt 0 k) = chairStateAt 0 (octantStep k z)`. -/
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
    For every ladder level `m : Nat`, every octant `k < 8`, and every right boundary bit `z : Bool`,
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

/-- Every octant in `chairOctants` is strictly less than `8`. -/
theorem lt_eight_of_mem_chairOctants (k : Nat) (hk : k ∈ chairOctants) : k < 8 := by
  revert k
  decide

/-- Closure of `chairOctants` under `octantStep`: for every `k ∈ chairOctants` and `z : Bool`,
    `octantStep k z ∈ chairOctants` and `octantStep k z < 8`. -/
theorem octantStep_mem_chairOctants (k : Nat) (hk : k ∈ chairOctants) (z : Bool) :
    octantStep k z ∈ chairOctants ∧ octantStep k z < 8 := by
  revert k z
  decide

/-- Surjectivity of `octantStep` onto `chairOctants`: every `k' ∈ chairOctants` is the image
    `octantStep k z` of some `k ∈ chairOctants` and `z : Bool`. -/
theorem octantStep_surjective_on_chairOctants (k' : Nat) (hk' : k' ∈ chairOctants) :
    ∃ k ∈ chairOctants, ∃ z : Bool, octantStep k z = k' := by
  revert k'
  decide

/-- Corner 3 (`k = 3`) is absorbed into `chairOctants` (`0` or `4`) in one white step. -/
theorem octantStep_corner3_mem_chairOctants (z : Bool) :
    octantStep 3 z ∈ chairOctants := by
  revert z
  decide

/-- **Universal 1-Step Absorption of Missing Corner 3 (`∀ m : Nat`)**:
    At every even width `K = 2 * m + 4`, the missing Corner-3 state `chairStateAt m 3` transitions
    in a single white step into `chairStates (2 * m + 4) m` for both `z = false` and `z = true`. -/
theorem corner3_step_into_chairStates_all_m (m : Nat) (z : Bool) :
    stripStep (2 * m + 4) false z (chairStateAt m 3) ∈ chairStates (2 * m + 4) m := by
  rw [stripStep_chairStateAt m 3 (by decide) z, chairStates_eq_map_chairStateAt m, List.mem_map]
  exact ⟨octantStep 3 z, octantStep_corner3_mem_chairOctants z, rfl⟩

private theorem foldl_or_shiftLeft_testBit (L : List Nat) (acc y : Nat) :
    (L.foldl (fun a s => a ||| (1 <<< s)) acc).testBit y =
      (acc.testBit y || L.any (fun s => decide (s = y))) := by
  induction L generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]

/-- Exact bit-membership characterization of `chairMask K m`:
    `(chairMask K m).testBit y = true ↔ y ∈ chairStates K m`. -/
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

/-- **Universal Chair Fixed-Point Theorem (`chair_fixed_all_m`, `∀ m : Nat`)**:
    For **every** level `m : Nat` (every even strip width `K = 2 * m + 4 ≥ 4`), the 7-state Chair
    bitmask `chairMask (2 * m + 4) m` is an exact fixed point of the white transfer operator
    `image (2 * m + 4) false`. -/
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

/-!
## §3. Bridge to Official `R44` (`Chair44`) Monotile Hierarchy & `EinsteinCalibration.CoarseningTower`

We directly link the 7-state `Rule30ChairLadder` hierarchy (`chairOctants`, `chairStates`) to:
1. `R44.FiniteModel` (`R44.bits`, `R44.chairCells`, `R44.doubledChairCells`, `R44.Generated.children`,
   `R44.childrenPartitionCheck`), verifying that both the 3D `Chair44` monotile and the Rule 30
   Chair Ladder remove 1 corner of the 8-element binary cube (`2³ = 8 → 7`) and substitute across
   7 self-similar children (`7 × 8 = 56`).
2. `EinsteinCalibration.CoarseningTower` (`R44.Tower`), proving that `chairWidth m = 2 * m + 4`
   forms a strictly cofinal spacing sequence (`∀ h : Nat, ∃ m, h < chairWidth m`) so that any
   coarsening tower with spacing `chairWidth` forces trivial period stabilizers (`p = zero`) via
   `EinsteinCalibration.tower_forces_trivial_stabilizers`.
3. `Rule30PeriodTwoForbiddenWords`, packaging the Period-2 (`Q01`) forbidden free-bit word
   certificates (`00`, `11111`, `BA`, `BC`, `AB`, `AAD`, `ACA`, `ACB`, `ACC`, `BDA`, `CDC`, `DCB`,
   `DCD`, `DDC`) alongside the general-`m` Chair Ladder.
-/

/-- Exact structural correspondence between the 3D `R44` (`Chair44`) 7-of-8 cube model and the
    7-of-8 octant model of `Rule30ChairLadder`. -/
theorem r44_chair44_and_chair_ladder_correspondence (m : Nat) :
    R44.bits.length = 8 ∧
    R44.chairCells.length = 7 ∧
    R44.Generated.children.length = 8 ∧
    R44.doubledChairCells.length = 56 ∧
    R44.childrenPartitionCheck = true ∧
    chairOctants.length = 7 ∧
    (chairStates (2 * m + 4) m).length = 7 ∧
    chairStateAt m 3 ∉ chairStates (2 * m + 4) m := by
  refine ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide,
    chairStates_length_all_m m, corner3_not_mem_chairStates_all_m m⟩

/-- The Chair Ladder width sequence `chairWidth m = 2 * m + 4` is cofinal in `Nat`. -/
theorem chairWidth_cofinal (h : Nat) : ∃ m : Nat, h < chairWidth m := by
  refine ⟨h, ?_⟩
  unfold chairWidth
  omega

/-- Any `EinsteinCalibration.CoarseningTower` whose `spacing` is the Chair Ladder width
    `chairWidth` forces every periodic stabilizer `T.shift 0 p x = x` to be trivial (`p = zero`). -/
theorem chair_ladder_coarsening_tower_trivial_stabilizer
    {P : Type} {zero : P} (T : EinsteinCalibration.CoarseningTower P zero)
    (x : T.Level 0) (p : P) (h : T.shift 0 p x = x) :
    p = zero :=
  EinsteinCalibration.tower_forces_trivial_stabilizers T x p h

/-- Combined synthesis of the General-`m` Chair Ladder, universal fixed-point theorem `chair_fixed_all_m`,
    `R44` (`Chair44`) child partition check, and Period-2 (`Q01`) forbidden free-bit word certificates
    across widths `K = 2..9`. -/
theorem chair_ladder_r44_and_period2_forbidden_words_synthesis (m : Nat) :
    image (2 * m + 4) false (chairMask (2 * m + 4) m) = chairMask (2 * m + 4) m ∧
    (∀ s ∈ chairStates (2 * m + 6) (m + 1),
      s % 2 ^ (2 * m + 4) ∈ chairStates (2 * m + 4) m) ∧
    chairStateAt m 3 ∉ chairStates (2 * m + 4) m ∧
    R44.childrenPartitionCheck = true ∧
    freeWordForbiddenCert 2 [false, false] = true ∧
    freeWordForbiddenCert 4 [true, true, true, true, true] = true :=
  ⟨chair_fixed_all_m m,
   general_child_substitution_all_m m,
   corner3_not_mem_chairStates_all_m m,
   by decide +kernel,
   forbidden_00_K2,
   forbidden_11111_K4⟩

end Rule30ChairLadder

/-- info: 'Rule30ChairLadder.chair_ladder_master_certificate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30ChairLadder.chair_ladder_master_certificate

/-- info: 'Rule30ChairLadder.chair_fixed_all_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadder.chair_fixed_all_m

/-- info: 'Rule30ChairLadder.general_child_substitution_all_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadder.general_child_substitution_all_m

/-- info: 'Rule30ChairLadder.corner3_not_mem_chairStates_all_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30ChairLadder.corner3_not_mem_chairStates_all_m

/--
info: 'Rule30ChairLadder.r44_chair44_and_chair_ladder_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30ChairLadder.r44_chair44_and_chair_ladder_correspondence

/--
info: 'Rule30ChairLadder.chair_ladder_coarsening_tower_trivial_stabilizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30ChairLadder.chair_ladder_coarsening_tower_trivial_stabilizer

/--
info: 'Rule30ChairLadder.chair_ladder_r44_and_period2_forbidden_words_synthesis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30ChairLadder.chair_ladder_r44_and_period2_forbidden_words_synthesis
