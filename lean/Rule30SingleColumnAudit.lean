import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Jen

/-!
# Single-Column Periodicity Audit (Strict Lean 4 Kernel)

Directly examines Problem 1 without assuming `hPer1` (no adjacent-column assumption).
Focuses on Period 2 (`center (t+2) = center t`) where the center column alternates
between `true` (1-shielding active) and `false` (1-shielding dropped).
-/

namespace Ruliology.CellularAutomata
namespace Rule30SingleColumnAudit

open Rule30Jen
open Rule30Prize

/-- Center column definition alias. -/
def c (t : Nat) (x : Int) : Bool := cell t x

/-- The exact local Rule 30 step. -/
theorem step_eq (t : Nat) (x : Int) :
    c (t + 1) x = rule (c t (x - 1)) (c t x) (c t (x + 1)) := rfl

/-- Theorem 1 (Right Erasure under 1-Shielding):
    When the center bit is `true`, the next bit depends ONLY on the left neighbor `p`,
    and the right neighbor `r` is completely erased. -/
theorem shield_erases_right (p r : Bool) : rule p true r = !p := by
  cases p <;> cases r <;> rfl

/-- Theorem 2 (Left Bit Invertibility):
    For any `(p, q, r)`, the left bit `p` is uniquely recovered from `rule p q r`, `q`, and `r`. -/
theorem recover_left (p q r : Bool) :
    xor (rule p q r) (q || r) = p := by
  cases p <;> cases q <;> cases r <;> rfl

/-- Theorem 3 (1-Shield Left Bit Inversion):
    When `q = true`, recovering `p` requires NO knowledge of `r`!
    `p = !(rule p true r)` regardless of `r`. -/
theorem recover_left_shielded (p r : Bool) :
    (! (rule p true r)) = p := by
  cases p <;> cases r <;> rfl

/-- Period 2 center column hypothesis starting at transient `T`. -/
def CenterPeriodTwo (T : Nat) : Prop :=
  ∀ t, T ≤ t → center (t + 2) = center t

/-- On an alternating period-2 center column where `center t = true` and `center (t+1) = false`:
    At time `t`, the center cell is `true`, so column `-1` at time `t` is uniquely forced
    by `center (t+1) = false` without needing column `+1`:
    `cell t (-1) = !(cell (t+1) 0) = !false = true`. -/
theorem center_p2_step_true_forces_left_true
    (t : Nat) (hc_t : center t = true) (hc_next : center (t + 1) = false) :
    cell t (-1) = true := by
  have hstep : cell (t + 1) 0 = rule (cell t (-1)) (cell t 0) (cell t 1) := rfl
  have hc0 : cell t 0 = true := hc_t
  rw [hc0] at hstep
  have hcell : cell (t + 1) 0 = false := hc_next
  have hrec := recover_left_shielded (cell t (-1)) (cell t 1)
  rw [hstep.symm, hcell] at hrec
  exact hrec.symm

/-- Conversely, if `center t = true` and `center (t+1) = true`,
    then column `-1` at time `t` is forced to be `false`. -/
theorem center_step_true_to_true_forces_left_false
    (t : Nat) (hc_t : center t = true) (hc_next : center (t + 1) = true) :
    cell t (-1) = false := by
  have hstep : cell (t + 1) 0 = rule (cell t (-1)) (cell t 0) (cell t 1) := rfl
  have hc0 : cell t 0 = true := hc_t
  rw [hc0] at hstep
  have hcell : cell (t + 1) 0 = true := hc_next
  have hrec := recover_left_shielded (cell t (-1)) (cell t 1)
  rw [hstep.symm, hcell] at hrec
  exact hrec.symm

/-- Theorem 4 (Rule 30 on false center is pure XOR):
    When `q = false`, `rule p false r = xor p r`. -/
theorem rule_center_false_is_xor (p r : Bool) :
    rule p false r = xor p r := by
  cases p <;> cases r <;> rfl

/-- Theorem 5 (Rule 30 on two ones):
    `rule p true true = !p`. -/
theorem rule_p_true_true (p : Bool) :
    rule p true true = !p := by
  cases p <;> rfl

/-- Theorem 6 (Period-2 Alternating Cascade Step):
    If `center t = true` and `center (t+1) = false`, then:
    1. `cell t (-1) = true` (forced by 1-shielding).
    2. Column `-1` at time `t+1` is determined by column `-2` at time `t`:
       `cell (t+1) (-1) = !(cell t (-2))`.
    3. At time `t+1`, because `center (t+2) = true` and `center (t+1) = false`,
       column `-1` and column `+1` MUST differ:
       `xor (cell (t+1) (-1)) (cell (t+1) 1) = true`. -/
theorem center_p2_alternating_cascade
    (t : Nat)
    (hc_t : center t = true)
    (hc_t1 : center (t + 1) = false)
    (hc_t2 : center (t + 2) = true) :
    cell t (-1) = true ∧
    cell (t + 1) (-1) = !(cell t (-2)) ∧
    xor (cell (t + 1) (-1)) (cell (t + 1) 1) = true := by
  have hleft_t : cell t (-1) = true := center_p2_step_true_forces_left_true t hc_t hc_t1
  have hstep_m1 : cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) (cell t 0) := rfl
  have hc0 : cell t 0 = true := hc_t
  rw [hleft_t, hc0] at hstep_m1
  have hstep_m1_val : cell (t + 1) (-1) = !(cell t (-2)) := by
    rw [hstep_m1, rule_p_true_true]
  have hstep0_t1 : cell (t + 2) 0 = rule (cell (t + 1) (-1)) (cell (t + 1) 0) (cell (t + 1) 1) := rfl
  have hc0_t1 : cell (t + 1) 0 = false := hc_t1
  have hc0_t2 : cell (t + 2) 0 = true := hc_t2
  rw [hc0_t1] at hstep0_t1
  rw [rule_center_false_is_xor] at hstep0_t1
  rw [hc0_t2] at hstep0_t1
  exact ⟨hleft_t, hstep_m1_val, hstep0_t1.symm⟩

/-- Theorem 7 (Period-2 Column -1 Alternation Lemma):
    In any alternating Period-2 center column, Column -1 has `true` at every even step:
    `cell t (-1) = true` and `cell (t+2) (-1) = true`.
    Therefore, if Column -1 is also `false` at step `t+1`, then Column -1 exhibits
    the EXACT same alternating period-2 behavior `true, false, true`. -/
theorem center_p2_col_m1_even_steps_true
    (t : Nat)
    (hc_t : center t = true)
    (hc_t1 : center (t + 1) = false)
    (hc_t2 : center (t + 2) = true)
    (hc_t3 : center (t + 3) = false) :
    cell t (-1) = true ∧ cell (t + 2) (-1) = true := by
  have h1 := (center_p2_alternating_cascade t hc_t hc_t1 hc_t2).1
  have hstep : cell (t + 3) 0 = false := hc_t3
  have h2 : cell (t + 2) (-1) = true :=
    center_p2_step_true_forces_left_true (t + 2) hc_t2 hstep
  exact ⟨h1, h2⟩

/-- Theorem 8 (Erica Jen Adjacent Contradiction Hook):
    If Column -1 also becomes eventually periodic with period 2,
    then by `Rule30Jen.not_adjacent`, this immediately yields an absolute contradiction `False`! -/
theorem period2_both_adjacent_impossible
    (hPerM1 : EventuallyPeriodic (cell · (-1)))
    (hPer0 : EventuallyPeriodic (cell · 0)) :
    False := by
  have hNotAdj := not_adjacent (-1) hPerM1
  have hShift : (-1 : Int) + 1 = 0 := by omega
  rw [hShift] at hNotAdj
  exact hNotAdj hPer0

/-- Theorem 9 (Case B: Column -1 Cannot Be Eventually All Ones):
    In any scenario where Column -1 is eventually constant true,
    this directly contradicts `Rule30Prize.no_column_eventually_constant`! -/
theorem col_m1_eventually_all_ones_impossible
    (T : Nat) (hConst : ∀ t, T ≤ t → cell t (-1) = true) :
    False := by
  exact no_column_eventually_constant (-1) ⟨T, true, hConst⟩

/-- Theorem 10 (Case A: Column -1 Cannot Be Alternating Period 2 with Center Column Period 2):
    If Column -1 has period 2 and Center Column has period 2,
    they are adjacent periodic columns, which is impossible by Erica Jen's theorem! -/
theorem col_m1_and_center_both_period_two_impossible
    (T : Nat)
    (hP2_m1 : ∀ t, T ≤ t → cell (t + 2) (-1) = cell t (-1))
    (hP2_0 : ∀ t, T ≤ t → cell (t + 2) 0 = cell t 0) :
    False := by
  have hPerM1 : EventuallyPeriodic (cell · (-1)) := ⟨T, 2, by omega, hP2_m1⟩
  have hPer0 : EventuallyPeriodic (cell · 0) := ⟨T, 2, by omega, hP2_0⟩
  exact period2_both_adjacent_impossible hPerM1 hPer0

#print axioms shield_erases_right
#print axioms recover_left
#print axioms recover_left_shielded
#print axioms center_p2_step_true_forces_left_true
#print axioms center_step_true_to_true_forces_left_false
#print axioms rule_center_false_is_xor
#print axioms rule_p_true_true
#print axioms center_p2_alternating_cascade
#print axioms center_p2_col_m1_even_steps_true
#print axioms period2_both_adjacent_impossible
#print axioms col_m1_eventually_all_ones_impossible
#print axioms col_m1_and_center_both_period_two_impossible

end Rule30SingleColumnAudit
end Ruliology.CellularAutomata
