import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
import Rule30Equivalents.ShiftOrbit
import Rule30EtherTorusCheck
import Rule30TimeShiftReduction

/-!
# Ether Discrepancy Closure: Period 4 (0011) and Period 2 (01)

Formalizes the Discrepancy Field `d t x = xor (cell t x) (E t x)` relative to
the 7x4 spacetime Ether torus `E`, proves the Gated Transport Laws
(`d_gated_shield` and `d_gated_window`), and proves **Part A (Horizontal
Extinction)**: `d` cannot vanish on two adjacent columns from any time `T0`
onward because the left-cone vacuum of the finite seed (`cell = false` for
`x < -T0`) collides with the period-7 nonzero support of the Ether (`E`).
-/

namespace Rule30EtherDiscrepancy

open Ruliology.CellularAutomata.Rule30Jen

/-! ### 1. The 7x4 Ether Torus and Its Infinite Lifting -/

/-- The 7x4 ether torus indexed by `tm = t % 4` and `xm = (x % 7).toNat`. -/
def etherTorusNat (tm xm : Nat) : Bool :=
  match tm % 4, xm % 7 with
  | 0, 0 => true
  | 0, _ => false
  | 1, 0 => true
  | 1, 1 => true
  | 1, 6 => true
  | 1, _ => false
  | 2, 2 => true
  | 2, 5 => true
  | 2, 6 => true
  | 2, _ => false
  | _, 6 => false
  | _, _ => true

/-- The infinite periodic lifting `E t x` on `Nat x Int`. -/
def E (t : Nat) (x : Int) : Bool :=
  etherTorusNat (t % 4) (x % 7).toNat

/-- Rule 30 holds across all 4 x 7 = 28 cells of the torus with wraparound. -/
theorem etherTorusNat_step (tm xm : Nat) (ht : tm < 4) (hx : xm < 7) :
    etherTorusNat ((tm + 1) % 4) xm =
      rule (etherTorusNat tm ((xm + 6) % 7))
           (etherTorusNat tm xm)
           (etherTorusNat tm ((xm + 1) % 7)) := by
  rcases (by omega : tm = 0 ∨ tm = 1 ∨ tm = 2 ∨ tm = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : xm = 0 ∨ xm = 1 ∨ xm = 2 ∨ xm = 3 ∨ xm = 4 ∨ xm = 5 ∨ xm = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Column 5 reads the Period-4 `0011` word. -/
theorem ether_col5_0011 :
    [E 0 5, E 1 5, E 2 5, E 3 5] = [false, false, true, true] := by
  decide

/-- Column 1 reads the Period-2 `0101` word. -/
theorem ether_col1_0101 :
    [E 0 1, E 1 1, E 2 1, E 3 1] = [false, true, false, true] := by
  decide

/-- Every row `t` of the ether is nonzero on `0..6`. -/
theorem ether_row_nonzero (t : Nat) :
    (List.range 7).any (fun x => E t x) = true := by
  unfold E
  have ht : t % 4 < 4 := by omega
  generalize t % 4 = tm at ht
  rcases (by omega : tm = 0 ∨ tm = 1 ∨ tm = 2 ∨ tm = 3) with rfl | rfl | rfl | rfl <;> decide

/-- Across any 7 consecutive integer positions `x, x-1, ..., x-6`, at least one cell of `E t` is `true`. -/
theorem E_not_all_false_7 (t : Nat) (x : Int) :
    (E t x || E t (x - 1) || E t (x - 2) || E t (x - 3) ||
     E t (x - 4) || E t (x - 5) || E t (x - 6)) = true := by
  unfold E
  have ht : t % 4 < 4 := by omega
  have hx : (x % 7).toNat < 7 := by omega
  have h1 : ((x - 1) % 7).toNat = ((x % 7).toNat + 6) % 7 := by omega
  have h2 : ((x - 2) % 7).toNat = ((x % 7).toNat + 5) % 7 := by omega
  have h3 : ((x - 3) % 7).toNat = ((x % 7).toNat + 4) % 7 := by omega
  have h4 : ((x - 4) % 7).toNat = ((x % 7).toNat + 3) % 7 := by omega
  have h5 : ((x - 5) % 7).toNat = ((x % 7).toNat + 2) % 7 := by omega
  have h6 : ((x - 6) % 7).toNat = ((x % 7).toNat + 1) % 7 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  generalize t % 4 = tm at ht
  generalize (x % 7).toNat = xm at hx
  rcases (by omega : tm = 0 ∨ tm = 1 ∨ tm = 2 ∨ tm = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : xm = 0 ∨ xm = 1 ∨ xm = 2 ∨ xm = 3 ∨ xm = 4 ∨ xm = 5 ∨ xm = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The infinite periodic lifting `E` satisfies Rule 30 on `Nat x Int`. -/
theorem E_rule30 (t : Nat) (x : Int) :
    E (t + 1) x = rule (E t (x - 1)) (E t x) (E t (x + 1)) := by
  unfold E
  have ht : t % 4 < 4 := by omega
  have hx : (x % 7).toNat < 7 := by omega
  have htp : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  have hxm : ((x - 1) % 7).toNat = ((x % 7).toNat + 6) % 7 := by omega
  have hxp : ((x + 1) % 7).toNat = ((x % 7).toNat + 1) % 7 := by omega
  rw [htp, hxm, hxp]
  exact etherTorusNat_step (t % 4) (x % 7).toNat ht hx

/-! ### 2. The Discrepancy Field and Gated Transport Law -/

/-- The discrepancy between the actual single-cell evolution `cell` and the ether `E`. -/
def d (t : Nat) (x : Int) : Bool :=
  xor (cell t x) (E t x)

/-- Universal boolean identity coupling two Rule 30 triples via their discrepancy bits. -/
theorem xor_rule_discrepancy (p1 q1 r1 p2 q2 r2 : Bool) :
    xor p1 p2 = xor (xor (rule p1 q1 r1) (rule p2 q2 r2))
      (xor ((xor q2 (xor q1 q2)) || (xor r2 (xor r1 r2))) (q2 || r2)) := by
  cases p1 <;> cases q1 <;> cases r1 <;>
  cases p2 <;> cases q2 <;> cases r2 <;> rfl

/-- **Sideways Discrepancy Identity:** exact left-inversion law for `d t (x - 1)`. -/
theorem d_sideways (t : Nat) (x : Int) :
    d t (x - 1) = xor (d (t + 1) x)
      (xor ((xor (E t x) (d t x)) || (xor (E t (x + 1)) (d t (x + 1))))
           (E t x || E t (x + 1))) := by
  unfold d
  have hcell : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
  rw [hcell, E_rule30 t x]
  exact xor_rule_discrepancy (cell t (x - 1)) (cell t x) (cell t (x + 1))
    (E t (x - 1)) (E t x) (E t (x + 1))

/-- **Gated Transport (Shield Phase):** If the column matches the ether at `t` and `t + 1`
and the ether cell is black (`true`), the left discrepancy is unconditionally `false`. -/
theorem d_gated_shield (t : Nat) (x : Int)
    (hdx : d t x = false) (hdxp : d (t + 1) x = false) (hE : E t x = true) :
    d t (x - 1) = false := by
  rw [d_sideways t x, hdx, hdxp, hE]
  cases (E t (x + 1)) <;> cases (d t (x + 1)) <;> rfl

/-- **General Shield Cloning Law:** Whenever `d t x = false` and `E t x = true`
(without requiring `d (t + 1) x = false`), `d_sideways` reduces to `d t (x - 1) = d (t + 1) x`. -/
theorem d_shield_clone (t : Nat) (x : Int)
    (hdx : d t x = false) (hE : E t x = true) :
    d t (x - 1) = d (t + 1) x := by
  rw [d_sideways t x, hdx, hE]
  cases (E t (x + 1)) <;> cases (d t (x + 1)) <;> cases (d (t + 1) x) <;> rfl

/-- **Right-Neighbor Shield Cloning Law:** Whenever `d t (x + 1) = false` and `E t (x + 1) = true`,
`d_sideways` reduces to `d t (x - 1) = d (t + 1) x`. -/
theorem d_right_shield_clone (t : Nat) (x : Int)
    (hdx1 : d t (x + 1) = false) (hE1 : E t (x + 1) = true) :
    d t (x - 1) = d (t + 1) x := by
  rw [d_sideways t x, hdx1, hE1]
  cases (d (t + 1) x) <;> cases (E t x) <;> cases (d t x) <;> rfl

/-- **Gated Transport (Window Phase):** If the column matches the ether at `t` and `t + 1`
and the ether cell is white (`false`), the left discrepancy equals the right discrepancy. -/
theorem d_gated_window (t : Nat) (x : Int)
    (hdx : d t x = false) (hdxp : d (t + 1) x = false) (hE : E t x = false) :
    d t (x - 1) = d t (x + 1) := by
  rw [d_sideways t x, hdx, hdxp, hE]
  cases (E t (x + 1)) <;> cases (d t (x + 1)) <;> rfl

/-! ### 3. Part A: Horizontal Extinction and Boundary Contradiction -/

/-- If `d` vanishes at `(t, x)`, `(t + 1, x)`, and `(t, x + 1)`, it vanishes at `(t, x - 1)`. -/
theorem d_step_left (t : Nat) (x : Int)
    (hdx : d t x = false) (hdxp : d (t + 1) x = false) (hdx1 : d t (x + 1) = false) :
    d t (x - 1) = false := by
  cases hE : E t x
  · rw [d_gated_window t x hdx hdxp hE, hdx1]
  · exact d_gated_shield t x hdx hdxp hE

/-- By induction leftward, if two adjacent columns `x0` and `x0 + 1` have zero discrepancy
for all `t >= T0`, then `d` vanishes at every column `x0 - k` to their left for all `t >= T0`. -/
theorem d_zero_leftward (T0 : Nat) (x0 : Int)
    (hcols : ∀ t : Nat, T0 ≤ t → d t x0 = false ∧ d t (x0 + 1) = false) :
    ∀ (k : Nat) (t : Nat), T0 ≤ t →
      d t (x0 - (k : Int)) = false ∧ d t (x0 - (k : Int) + 1) = false
  | 0, t, ht => by
    have h := hcols t ht
    have h0 : x0 - ((0 : Nat) : Int) = x0 := by omega
    have h1 : x0 - ((0 : Nat) : Int) + 1 = x0 + 1 := by omega
    rw [h1, h0]
    exact h
  | k + 1, t, ht => by
    have ih_t := d_zero_leftward T0 x0 hcols k t ht
    have ih_tp := d_zero_leftward T0 x0 hcols k (t + 1) (by omega)
    have hleft := d_step_left t (x0 - (k : Int)) ih_t.1 ih_tp.1 ih_t.2
    have hshift1 : x0 - ((k + 1 : Nat) : Int) = x0 - (k : Int) - 1 := by omega
    have hshift2 : x0 - ((k + 1 : Nat) : Int) + 1 = x0 - (k : Int) := by omega
    rw [hshift2, hshift1]
    exact ⟨hleft, ih_t.1⟩

/-- Outside the left light cone (`x < -t`), `d t x = false` forces `E t x = false`. -/
theorem E_eq_false_of_d_false_outside_cone (t : Nat) (x : Int)
    (hcone : x < -(t : Int)) (hd : d t x = false) : E t x = false := by
  unfold d at hd
  rw [cell_eq_false_of_lt t x hcone] at hd
  revert hd
  cases E t x <;> decide

/-- **Part A (Horizontal Extinction Theorem):** The discrepancy field `d` can NEVER
vanish on two adjacent columns from any time `T0` onward, because horizontal extinction
propagates into the `x < -T0` vacuum and collides with `E_not_all_false_7`. -/
theorem part_A_no_two_ether_columns (T0 : Nat) (x0 : Int)
    (hcols : ∀ t : Nat, T0 ≤ t → d t x0 = false ∧ d t (x0 + 1) = false) : False := by
  let k : Nat := (x0 + (T0 : Int) + 1).toNat
  have hd : ∀ j : Nat, d T0 (x0 - (j : Int)) = false := by
    intro j
    exact (d_zero_leftward T0 x0 hcols j T0 (Nat.le_refl T0)).1
  have hE : ∀ j : Nat, E T0 (x0 - ((k + j : Nat) : Int)) = false := by
    intro j
    have hcone : x0 - ((k + j : Nat) : Int) < -(T0 : Int) := by omega
    exact E_eq_false_of_d_false_outside_cone T0 _ hcone (hd (k + j))
  have hcat := E_not_all_false_7 T0 (x0 - (k : Int))
  have h1 : x0 - (k : Int) - 1 = x0 - ((k + 1 : Nat) : Int) := by omega
  have h2 : x0 - (k : Int) - 2 = x0 - ((k + 2 : Nat) : Int) := by omega
  have h3 : x0 - (k : Int) - 3 = x0 - ((k + 3 : Nat) : Int) := by omega
  have h4 : x0 - (k : Int) - 4 = x0 - ((k + 4 : Nat) : Int) := by omega
  have h5 : x0 - (k : Int) - 5 = x0 - ((k + 5 : Nat) : Int) := by omega
  have h6 : x0 - (k : Int) - 6 = x0 - ((k + 6 : Nat) : Int) := by omega
  have hE0 : E T0 (x0 - (k : Int)) = false := hE 0
  rw [h1, h2, h3, h4, h5, h6,
    hE0, hE 1, hE 2, hE 3, hE 4, hE 5, hE 6] at hcat
  exact absurd hcat (by decide)

/-! ### 4. Part B: Single-Column Contraction Corollaries (Columns 5 and 1) -/

/-- Phase `4k` of Column 5 in the Ether is `false` (`0`). -/
theorem E_col5_mod0 (k : Nat) : E (4 * k) 5 = false := by
  unfold E
  have h : (4 * k) % 4 = 0 := by omega
  rw [h]
  rfl

/-- Phase `4k + 1` of Column 5 in the Ether is `false` (`0`). -/
theorem E_col5_mod1 (k : Nat) : E (4 * k + 1) 5 = false := by
  unfold E
  have h : (4 * k + 1) % 4 = 1 := by omega
  rw [h]
  rfl

/-- Phase `4k + 2` of Column 5 in the Ether is `true` (`1`). -/
theorem E_col5_mod2 (k : Nat) : E (4 * k + 2) 5 = true := by
  unfold E
  have h : (4 * k + 2) % 4 = 2 := by omega
  rw [h]
  rfl

/-- Phase `4k + 3` of Column 5 in the Ether is `true` (`1`). -/
theorem E_col5_mod3 (k : Nat) : E (4 * k + 3) 5 = true := by
  unfold E
  have h : (4 * k + 3) % 4 = 3 := by omega
  rw [h]
  rfl

/-- **Column 5 Shield Lock (`t = 4k + 2`):** If Column 5 matches the `0011` Ether from `T0` onward,
then `d (4k + 2) 4 = false` unconditionally. -/
theorem col5_shield_mod2 (T0 : Nat) (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (k : Nat) (hk : T0 ≤ 4 * k + 2) : d (4 * k + 2) 4 = false := by
  exact d_gated_shield (4 * k + 2) 5 (hcol5 (4 * k + 2) hk)
    (hcol5 (4 * k + 2 + 1) (by omega)) (E_col5_mod2 k)

/-- **Column 5 Shield Lock (`t = 4k + 3`):** If Column 5 matches the `0011` Ether from `T0` onward,
then `d (4k + 3) 4 = false` unconditionally. -/
theorem col5_shield_mod3 (T0 : Nat) (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (k : Nat) (hk : T0 ≤ 4 * k + 3) : d (4 * k + 3) 4 = false := by
  exact d_gated_shield (4 * k + 3) 5 (hcol5 (4 * k + 3) hk)
    (hcol5 (4 * k + 3 + 1) (by omega)) (E_col5_mod3 k)

/-- **Column 5 Two-Step Punch-Through to Column 3 (`t = 4k + 2`):**
Because `d (4k + 2) 4 = false` and `d (4k + 3) 4 = false` lock two consecutive steps on Column 4
while `d (4k + 2) 5 = false`, `d_step_left` punches straight through to Column 3:
`d (4k + 2) 3 = false`. -/
theorem col5_punch_col3_mod2 (T0 : Nat) (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (k : Nat) (hk : T0 ≤ 4 * k + 2) : d (4 * k + 2) 3 = false := by
  have hd4_2 : d (4 * k + 2) 4 = false := col5_shield_mod2 T0 hcol5 k hk
  have hd4_3 : d (4 * k + 2 + 1) 4 = false := col5_shield_mod3 T0 hcol5 k (by omega)
  have hd5_2 : d (4 * k + 2) (4 + 1) = false := hcol5 (4 * k + 2) hk
  exact d_step_left (4 * k + 2) 4 hd4_2 hd4_3 hd5_2

/-- **Column 5 Window Teleportation (`t = 4k`):** Column 6 teleports across Column 5 to Column 4. -/
theorem col5_window_mod0 (T0 : Nat) (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (k : Nat) (hk : T0 ≤ 4 * k) : d (4 * k) 4 = d (4 * k) 6 := by
  exact d_gated_window (4 * k) 5 (hcol5 (4 * k) hk)
    (hcol5 (4 * k + 1) (by omega)) (E_col5_mod0 k)

/-- **Column 5 Window Teleportation (`t = 4k + 1`):** Column 6 teleports across Column 5 to Column 4. -/
theorem col5_window_mod1 (T0 : Nat) (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (k : Nat) (hk : T0 ≤ 4 * k + 1) : d (4 * k + 1) 4 = d (4 * k + 1) 6 := by
  exact d_gated_window (4 * k + 1) 5 (hcol5 (4 * k + 1) hk)
    (hcol5 (4 * k + 1 + 1) (by omega)) (E_col5_mod1 k)

/-- Phase `4k + 3` of Column 4 in the Ether is `true` (`1`). -/
theorem E_col4_mod3 (k : Nat) : E (4 * k + 3) 4 = true := by
  unfold E
  have h : (4 * k + 3) % 4 = 3 := by omega
  rw [h]
  rfl

/-- **Column 5 Shield Cloning to Column 3 (`t = 4k + 3`):**
Since `d (4 * k + 3) 4 = false` (by `col5_shield_mod3`) and `E (4 * k + 3) 4 = true`,
`d_shield_clone` implies `d (4 * k + 3) 3 = d (4 * k + 4) 4`, which in turn equals
`d (4 * k + 4) 6` by `col5_window_mod0`. -/
theorem col5_clone_col3_mod3 (T0 : Nat) (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (k : Nat) (hk : T0 ≤ 4 * k + 3) :
    d (4 * k + 3) 3 = d (4 * k + 4) 4 ∧ d (4 * k + 3) 3 = d (4 * k + 4) 6 := by
  have hd4_3 : d (4 * k + 3) 4 = false := col5_shield_mod3 T0 hcol5 k hk
  have hclone : d (4 * k + 3) 3 = d (4 * k + 3 + 1) 4 :=
    d_shield_clone (4 * k + 3) 4 hd4_3 (E_col4_mod3 k)
  have hwin : d (4 * (k + 1)) 4 = d (4 * (k + 1)) 6 :=
    col5_window_mod0 T0 hcol5 (k + 1) (by omega)
  have ht : 4 * (k + 1) = 4 * k + 4 := by omega
  rw [ht] at hwin
  exact ⟨hclone, hclone.trans hwin⟩

/-- Even steps `2m` of Column 1 in the Ether are `false` (`0`). -/
theorem E_col1_even (m : Nat) : E (2 * m) 1 = false := by
  unfold E
  have h : (2 * m) % 4 = 0 ∨ (2 * m) % 4 = 2 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

/-- Odd steps `2m + 1` of Column 1 in the Ether are `true` (`1`). -/
theorem E_col1_odd (m : Nat) : E (2 * m + 1) 1 = true := by
  unfold E
  have h : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

/-- **Column 1 Odd-Step Shield Lock (`t = 2m + 1`):** If Column 1 matches the `0101` Ether from `T0` onward,
every odd time step on Column 0 has zero discrepancy (`d (2m + 1) 0 = false`). -/
theorem col1_shield_odd (T0 : Nat) (hcol1 : ∀ t : Nat, T0 ≤ t → d t 1 = false)
    (m : Nat) (hm : T0 ≤ 2 * m + 1) : d (2 * m + 1) 0 = false := by
  exact d_gated_shield (2 * m + 1) 1 (hcol1 (2 * m + 1) hm)
    (hcol1 (2 * m + 1 + 1) (by omega)) (E_col1_odd m)

/-- **Column 1 Even-Step Window Teleportation (`t = 2m`):** If Column 1 matches the `0101` Ether from `T0` onward,
every even time step teleports Column 2 across Column 1 to Column 0 (`d (2m) 0 = d (2m) 2`). -/
theorem col1_window_even (T0 : Nat) (hcol1 : ∀ t : Nat, T0 ≤ t → d t 1 = false)
    (m : Nat) (hm : T0 ≤ 2 * m) : d (2 * m) 0 = d (2 * m) 2 := by
  exact d_gated_window (2 * m) 1 (hcol1 (2 * m) hm)
    (hcol1 (2 * m + 1) (by omega)) (E_col1_even m)

/-! ### 5. The 7-Layer Bit-by-Bit Dynamic Flux (x = 5 -> 4 -> 3 -> 2 -> 1 -> 0 -> -1) -/

theorem E_col4_phases (k : Nat) :
    E (4 * k) 4 = false ∧ E (4 * k + 1) 4 = false ∧
    E (4 * k + 2) 4 = false ∧ E (4 * k + 3) 4 = true := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have hx : ((4 : Int) % 7).toNat = 4 := by decide
  rw [h0, h1, h2, h3, hx]
  decide

theorem E_col3_phases (k : Nat) :
    E (4 * k) 3 = false ∧ E (4 * k + 1) 3 = false ∧
    E (4 * k + 2) 3 = false ∧ E (4 * k + 3) 3 = true := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have hx : ((3 : Int) % 7).toNat = 3 := by decide
  rw [h0, h1, h2, h3, hx]
  decide

theorem E_col2_phases (k : Nat) :
    E (4 * k) 2 = false ∧ E (4 * k + 1) 2 = false ∧
    E (4 * k + 2) 2 = true ∧ E (4 * k + 3) 2 = true := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have hx : ((2 : Int) % 7).toNat = 2 := by decide
  rw [h0, h1, h2, h3, hx]
  decide

theorem E_col1_phases (k : Nat) :
    E (4 * k) 1 = false ∧ E (4 * k + 1) 1 = true ∧
    E (4 * k + 2) 1 = false ∧ E (4 * k + 3) 1 = true := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have hx : ((1 : Int) % 7).toNat = 1 := by decide
  rw [h0, h1, h2, h3, hx]
  decide

theorem E_col0_phases (k : Nat) :
    E (4 * k) 0 = true ∧ E (4 * k + 1) 0 = true ∧
    E (4 * k + 2) 0 = false ∧ E (4 * k + 3) 0 = true := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have hx : ((0 : Int) % 7).toNat = 0 := by decide
  rw [h0, h1, h2, h3, hx]
  decide

theorem E_col_neg1_phases (k : Nat) :
    E (4 * k) (-1) = false ∧ E (4 * k + 1) (-1) = true ∧
    E (4 * k + 2) (-1) = true ∧ E (4 * k + 3) (-1) = false := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have hx : ((-1 : Int) % 7).toNat = 6 := by decide
  rw [h0, h1, h2, h3, hx]
  decide

/-- Layer 3 (`x = 3`) 4-phase dynamic flux in terms of Layer 2 (`x = 4`). -/
theorem layer3_col3_flux (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k) 3 = xor (d (4 * k + 1) 4) (d (4 * k) 4) ∧
    d (4 * k + 1) 3 = d (4 * k + 1) 4 ∧
    d (4 * k + 2) 3 = false ∧
    d (4 * k + 3) 3 = d (4 * k + 4) 4 := by
  have hE4 := E_col4_phases k
  have hE5_0 : E (4 * k) 5 = false := E_col5_mod0 k
  have hE5_1 : E (4 * k + 1) 5 = false := E_col5_mod1 k
  have hE5_2 : E (4 * k + 2) 5 = true := E_col5_mod2 k
  have hE5_3 : E (4 * k + 3) 5 = true := E_col5_mod3 k
  have hd5_0 := hcol5 (4 * k) (by omega)
  have hd5_1 := hcol5 (4 * k + 1) (by omega)
  have hd5_2 := hcol5 (4 * k + 2) (by omega)
  have hd5_3 := hcol5 (4 * k + 3) (by omega)
  have hd5_4 := hcol5 (4 * k + 4) (by omega)
  have hd4_2 : d (4 * k + 2) 4 = false := d_gated_shield (4 * k + 2) 5 hd5_2 hd5_3 hE5_2
  have hd4_3 : d (4 * k + 3) 4 = false := d_gated_shield (4 * k + 3) 5 hd5_3 hd5_4 hE5_3
  have p0 : d (4 * k) 3 = xor (d (4 * k + 1) 4) (d (4 * k) 4) := by
    have hs := d_sideways (4 * k) 4
    rw [show (4 : Int) - 1 = 3 by decide, show (4 : Int) + 1 = 5 by decide] at hs
    rw [hs, hE4.1, hE5_0, hd5_0]
    cases (d (4 * k + 1) 4) <;> cases (d (4 * k) 4) <;> rfl
  have p1 : d (4 * k + 1) 3 = d (4 * k + 1) 4 := by
    have hs := d_sideways (4 * k + 1) 4
    rw [show (4 : Int) - 1 = 3 by decide, show (4 : Int) + 1 = 5 by decide] at hs
    rw [hs, hE4.2.1, hE5_1, hd5_1, hd4_2]
    cases (d (4 * k + 1) 4) <;> rfl
  have p2 : d (4 * k + 2) 3 = false := by
    have hs := d_step_left (4 * k + 2) 4 hd4_2 hd4_3 hd5_2
    rwa [show (4 : Int) - 1 = 3 by decide] at hs
  have p3 : d (4 * k + 3) 3 = d (4 * k + 4) 4 := by
    have hs := d_shield_clone (4 * k + 3) 4 hd4_3 hE4.2.2.2
    rwa [show (4 : Int) - 1 = 3 by decide] at hs
  exact ⟨p0, p1, p2, p3⟩

/-- Layer 4 (`x = 2`) 4-phase dynamic flux in terms of Layer 2 (`x = 4`).
With `a_k = d (4 * k) 4` and `b_k = d (4 * k + 1) 4`:
- `d (4 * k) 2 = (a_k && !b_k)`
- `d (4 * k + 1) 2 = b_k`
- `d (4 * k + 2) 2 = a_{k+1}`
- `d (4 * k + 3) 2 = xor b_{k+1} a_{k+1}` -/
theorem layer4_col2_flux (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k) 2 = (d (4 * k) 4 && !(d (4 * k + 1) 4)) ∧
    d (4 * k + 1) 2 = d (4 * k + 1) 4 ∧
    d (4 * k + 2) 2 = d (4 * k + 4) 4 ∧
    d (4 * k + 3) 2 = xor (d (4 * k + 5) 4) (d (4 * k + 4) 4) := by
  have hE4 := E_col4_phases k
  have hE3 := E_col3_phases k
  have hL3 := layer3_col3_flux T0 k hcol5 hk
  have hL3_next := layer3_col3_flux T0 (k + 1) hcol5 (by omega)
  have hd4_2 : d (4 * k + 2) 4 = false := col5_shield_mod2 T0 hcol5 k (by omega)
  have hd4_3 : d (4 * k + 3) 4 = false := col5_shield_mod3 T0 hcol5 k (by omega)
  have p0 : d (4 * k) 2 = (d (4 * k) 4 && !(d (4 * k + 1) 4)) := by
    have hs := d_sideways (4 * k) 3
    rw [show (3 : Int) - 1 = 2 by decide, show (3 : Int) + 1 = 4 by decide] at hs
    rw [hs, hE3.1, hE4.1, hL3.1, hL3.2.1]
    cases (d (4 * k) 4) <;> cases (d (4 * k + 1) 4) <;> rfl
  have p1 : d (4 * k + 1) 2 = d (4 * k + 1) 4 := by
    have hs := d_sideways (4 * k + 1) 3
    rw [show (3 : Int) - 1 = 2 by decide, show (3 : Int) + 1 = 4 by decide] at hs
    rw [hs, hE3.2.1, hE4.2.1, hL3.2.1, hL3.2.2.1]
    cases (d (4 * k + 1) 4) <;> rfl
  have p2 : d (4 * k + 2) 2 = d (4 * k + 4) 4 := by
    have hs := d_sideways (4 * k + 2) 3
    rw [show (3 : Int) - 1 = 2 by decide, show (3 : Int) + 1 = 4 by decide] at hs
    rw [hs, hE3.2.2.1, hE4.2.2.1, hL3.2.2.1, hL3.2.2.2, hd4_2]
    cases (d (4 * k + 4) 4) <;> rfl
  have p3 : d (4 * k + 3) 2 = xor (d (4 * k + 5) 4) (d (4 * k + 4) 4) := by
    have hs := d_right_shield_clone (4 * k + 3) 3
      (by rwa [show (3 : Int) + 1 = 4 by decide])
      (by rw [show (3 : Int) + 1 = 4 by decide]; exact hE4.2.2.2)
    rw [show (3 : Int) - 1 = 2 by decide] at hs
    have hnext0 := hL3_next.1
    rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
        show 4 * (k + 1) = 4 * k + 4 by omega] at hnext0
    exact hs.trans hnext0
  exact ⟨p0, p1, p2, p3⟩

/-- Layer 5 (`x = 1`) 4-phase dynamic flux in terms of Layer 2 (`x = 4`).
Demonstrates exact 4-phase re-linearization and quadratic self-annihilation at `x = 1`:
- `d (4 * k) 1 = a_k`
- `d (4 * k + 1) 1 = xor a_{k+1} b_k`
- `d (4 * k + 2) 1 = b_{k+1}`
- `d (4 * k + 3) 1 = false` (unconditionally!) -/
theorem layer5_col1_flux (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k) 1 = d (4 * k) 4 ∧
    d (4 * k + 1) 1 = xor (d (4 * k + 4) 4) (d (4 * k + 1) 4) ∧
    d (4 * k + 2) 1 = d (4 * k + 5) 4 ∧
    d (4 * k + 3) 1 = false := by
  have hE3 := E_col3_phases k
  have hE2 := E_col2_phases k
  have hL3 := layer3_col3_flux T0 k hcol5 hk
  have hL4 := layer4_col2_flux T0 k hcol5 hk
  have hL4_next := layer4_col2_flux T0 (k + 1) hcol5 (by omega)
  have p0 : d (4 * k) 1 = d (4 * k) 4 := by
    have hs := d_sideways (4 * k) 2
    rw [show (2 : Int) - 1 = 1 by decide, show (2 : Int) + 1 = 3 by decide] at hs
    rw [hs, hE2.1, hE3.1, hL4.1, hL4.2.1, hL3.1]
    cases (d (4 * k) 4) <;> cases (d (4 * k + 1) 4) <;> rfl
  have p1 : d (4 * k + 1) 1 = xor (d (4 * k + 4) 4) (d (4 * k + 1) 4) := by
    have hs := d_sideways (4 * k + 1) 2
    rw [show (2 : Int) - 1 = 1 by decide, show (2 : Int) + 1 = 3 by decide] at hs
    rw [hs, hE2.2.1, hE3.2.1, hL4.2.1, hL4.2.2.1, hL3.2.1]
    cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 1) 4) <;> rfl
  have p2 : d (4 * k + 2) 1 = d (4 * k + 5) 4 := by
    have hs := d_sideways (4 * k + 2) 2
    rw [show (2 : Int) - 1 = 1 by decide, show (2 : Int) + 1 = 3 by decide] at hs
    rw [hs, hE2.2.2.1, hE3.2.2.1, hL4.2.2.1, hL4.2.2.2, hL3.2.2.1]
    cases (d (4 * k + 5) 4) <;> cases (d (4 * k + 4) 4) <;> rfl
  have p3 : d (4 * k + 3) 1 = false := by
    have hs := d_sideways (4 * k + 3) 2
    rw [show (2 : Int) - 1 = 1 by decide, show (2 : Int) + 1 = 3 by decide] at hs
    have hnext0 := hL4_next.1
    rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
        show 4 * (k + 1) = 4 * k + 4 by omega] at hnext0
    rw [hs, hE2.2.2.2, hE3.2.2.2, hL4.2.2.2, hL3.2.2.2, hnext0]
    cases (d (4 * k + 5) 4) <;> cases (d (4 * k + 4) 4) <;> rfl
  exact ⟨p0, p1, p2, p3⟩

/-- Layer 6 (`x = 0`) 4-phase dynamic flux in terms of Layer 2 (`x = 4`).
Demonstrates Boolean absorption (`a || (a && !b) = a`), diagonal quadratic gate
propagation, and shield cloning at `(4 * k + 3, 1)`:
- `d (4 * k) 0 = xor (xor a_{k+1} b_k) a_k`
- `d (4 * k + 1) 0 = xor b_{k+1} (a_{k+1} && !b_k)`
- `d (4 * k + 2) 0 = (a_{k+1} && !b_{k+1})`
- `d (4 * k + 3) 0 = a_{k+1}` -/
theorem layer6_col0_flux (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k) 0 = xor (xor (d (4 * k + 4) 4) (d (4 * k + 1) 4)) (d (4 * k) 4) ∧
    d (4 * k + 1) 0 = xor (d (4 * k + 5) 4) (d (4 * k + 4) 4 && !(d (4 * k + 1) 4)) ∧
    d (4 * k + 2) 0 = (d (4 * k + 4) 4 && !(d (4 * k + 5) 4)) ∧
    d (4 * k + 3) 0 = d (4 * k + 4) 4 := by
  have hE2 := E_col2_phases k
  have hE1 := E_col1_phases k
  have hL4 := layer4_col2_flux T0 k hcol5 hk
  have hL5 := layer5_col1_flux T0 k hcol5 hk
  have hL5_next := layer5_col1_flux T0 (k + 1) hcol5 (by omega)
  have p0 : d (4 * k) 0 = xor (xor (d (4 * k + 4) 4) (d (4 * k + 1) 4)) (d (4 * k) 4) := by
    have hs := d_sideways (4 * k) 1
    rw [show (1 : Int) - 1 = 0 by decide, show (1 : Int) + 1 = 2 by decide] at hs
    rw [hs, hE1.1, hE2.1, hL5.1, hL5.2.1, hL4.1]
    cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 1) 4) <;> cases (d (4 * k) 4) <;> rfl
  have p1 : d (4 * k + 1) 0 = xor (d (4 * k + 5) 4) (d (4 * k + 4) 4 && !(d (4 * k + 1) 4)) := by
    have hs := d_sideways (4 * k + 1) 1
    rw [show (1 : Int) - 1 = 0 by decide, show (1 : Int) + 1 = 2 by decide] at hs
    rw [hs, hE1.2.1, hE2.2.1, hL5.2.1, hL5.2.2.1, hL4.2.1]
    cases (d (4 * k + 5) 4) <;> cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 1) 4) <;> rfl
  have p2 : d (4 * k + 2) 0 = (d (4 * k + 4) 4 && !(d (4 * k + 5) 4)) := by
    have hs := d_sideways (4 * k + 2) 1
    rw [show (1 : Int) - 1 = 0 by decide, show (1 : Int) + 1 = 2 by decide] at hs
    rw [hs, hE1.2.2.1, hE2.2.2.1, hL5.2.2.1, hL5.2.2.2, hL4.2.2.1]
    cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 5) 4) <;> rfl
  have p3 : d (4 * k + 3) 0 = d (4 * k + 4) 4 := by
    have hs := d_shield_clone (4 * k + 3) 1 hL5.2.2.2 hE1.2.2.2
    rw [show (1 : Int) - 1 = 0 by decide] at hs
    have hnext0 := hL5_next.1
    rw [show 4 * (k + 1) = 4 * k + 4 by omega] at hnext0
    exact hs.trans hnext0
  exact ⟨p0, p1, p2, p3⟩

/-- **45-Degree Diagonal Dalí Gate Shift (`dali_diagonal_gate_shift`):**
The quadratic AND-gate `a && !b` propagates diagonally at 45 degrees
(`(t, x) = (4 * (k + 1), 2) -> (4 * k + 2, 0)`, i.e. `Δt = -2, Δx = -2`)
from Column 2 to Column 0. -/
theorem dali_diagonal_gate_shift (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k + 2) 0 = d (4 * (k + 1)) 2 := by
  have hL6 := (layer6_col0_flux T0 k hcol5 hk).2.2.1
  have hL4_next := (layer4_col2_flux T0 (k + 1) hcol5 (by omega)).1
  rw [hL6, hL4_next, show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega]

/-- Layer 7 (`x = -1`, the 7th and final column `6 mod 7` of the `Z_7 × Z_4` torus period)
4-phase dynamic flux in terms of Layer 2 (`x = 4`).
With `a_k = d (4 * k) 4` and `b_k = d (4 * k + 1) 4`:
- `d (4 * k) (-1) = xor (xor b_{k+1} (a_{k+1} && !b_k)) (!a_k && xor a_{k+1} b_k)`
- `d (4 * k + 1) (-1) = (xor a_{k+1} b_{k+1} && b_k)`
- `d (4 * k + 2) (-1) = (!a_{k+1} && b_{k+1})` (the exact chiral mirror of Layer 6's `a_{k+1} && !b_{k+1}`!)
- `d (4 * k + 3) (-1) = d (4 * k + 4) 0` (via `d_right_shield_clone` at `(4 * k + 3, 0)`) -/
theorem layer7_col_neg1_flux (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k) (-1) = xor (xor (d (4 * k + 5) 4) (d (4 * k + 4) 4 && !(d (4 * k + 1) 4)))
      (!(d (4 * k) 4) && xor (d (4 * k + 4) 4) (d (4 * k + 1) 4)) ∧
    d (4 * k + 1) (-1) = (xor (d (4 * k + 4) 4) (d (4 * k + 5) 4) && d (4 * k + 1) 4) ∧
    d (4 * k + 2) (-1) = (!(d (4 * k + 4) 4) && d (4 * k + 5) 4) ∧
    d (4 * k + 3) (-1) = d (4 * k + 4) 0 := by
  have hE1 := E_col1_phases k
  have hE0 := E_col0_phases k
  have hL5 := layer5_col1_flux T0 k hcol5 hk
  have hL6 := layer6_col0_flux T0 k hcol5 hk
  have p0 : d (4 * k) (-1) = xor (xor (d (4 * k + 5) 4) (d (4 * k + 4) 4 && !(d (4 * k + 1) 4)))
      (!(d (4 * k) 4) && xor (d (4 * k + 4) 4) (d (4 * k + 1) 4)) := by
    have hs := d_sideways (4 * k) 0
    rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide] at hs
    rw [hs, hE0.1, hE1.1, hL6.1, hL6.2.1, hL5.1]
    cases (d (4 * k + 5) 4) <;> cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 1) 4) <;> cases (d (4 * k) 4) <;> rfl
  have p1 : d (4 * k + 1) (-1) = (xor (d (4 * k + 4) 4) (d (4 * k + 5) 4) && d (4 * k + 1) 4) := by
    have hs := d_sideways (4 * k + 1) 0
    rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide] at hs
    rw [hs, hE0.2.1, hE1.2.1, hL6.2.1, hL6.2.2.1, hL5.2.1]
    cases (d (4 * k + 5) 4) <;> cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 1) 4) <;> rfl
  have p2 : d (4 * k + 2) (-1) = (!(d (4 * k + 4) 4) && d (4 * k + 5) 4) := by
    have hs := d_sideways (4 * k + 2) 0
    rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide] at hs
    rw [hs, hE0.2.2.1, hE1.2.2.1, hL6.2.2.1, hL6.2.2.2, hL5.2.2.1]
    cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 5) 4) <;> rfl
  have p3 : d (4 * k + 3) (-1) = d (4 * k + 4) 0 := by
    have hs := d_right_shield_clone (4 * k + 3) 0
      (by rw [show (0 : Int) + 1 = 1 by decide]; exact hL5.2.2.2)
      (by rw [show (0 : Int) + 1 = 1 by decide]; exact hE1.2.2.2)
    rwa [show (0 : Int) - 1 = -1 by decide] at hs
  exact ⟨p0, p1, p2, p3⟩

/-- **Chiral Chair Gate Mutual Exclusion (`chiral_chair_gate_exclusion`):**
At phase `4 * k + 2`, the Left-Handed Protrusion/Recess gate on Layer 6 (`d (4 * k + 2) 0 = a_{k+1} && !b_{k+1}`)
and its Right-Handed enantiomorph on Layer 7 (`d (4 * k + 2) (-1) = !a_{k+1} && b_{k+1}`)
are mutually exclusive (`&& = false`). -/
theorem chiral_chair_gate_exclusion (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    (d (4 * k + 2) 0 && d (4 * k + 2) (-1)) = false := by
  have hL6 := (layer6_col0_flux T0 k hcol5 hk).2.2.1
  have hL7 := (layer7_col_neg1_flux T0 k hcol5 hk).2.2.1
  rw [hL6, hL7]
  cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 5) 4) <;> rfl

/-- **Chiral Chair Gate Linear Recombination (`chiral_chair_gate_xor_recombination`):**
XOR-ing the Left-Handed gate on Layer 6 (`x = 0`) with its Right-Handed mirror gate on Layer 7 (`x = -1`)
at phase `4 * k + 2` strips the quadratic nonlinearity completely and restores a pure linear XOR
of the underlying window bits `xor a_{k+1} b_{k+1}`. -/
theorem chiral_chair_gate_xor_recombination (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    xor (d (4 * k + 2) 0) (d (4 * k + 2) (-1)) = xor (d (4 * k + 4) 4) (d (4 * k + 5) 4) := by
  have hL6 := (layer6_col0_flux T0 k hcol5 hk).2.2.1
  have hL7 := (layer7_col_neg1_flux T0 k hcol5 hk).2.2.1
  rw [hL6, hL7]
  cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 5) 4) <;> rfl

/-- **Chiral Absorption into the Next Torus Period (`chiral_absorption_to_col_neg2`):**
Stepping into the next Period-4 column `x = -2 = 5 - 7` at phase `4 * k + 2`, the two chiral
chair gates on `x = -1` and `x = 0` absorb each other inside the Rule 30 spatial OR-gate
(`(!( !a && b )) || (a && !b) = !(!a && b)`), so `d (4 * k + 2) 0` drops out completely! -/
theorem chiral_absorption_to_col_neg2 (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k + 2) (-2) = xor (d (4 * k + 3) (-1)) (d (4 * k + 2) (-1)) := by
  have hs := d_sideways (4 * k + 2) (-1)
  rw [show (-1 : Int) - 1 = -2 by decide, show (-1 : Int) + 1 = 0 by decide] at hs
  have hEn1 := (E_col_neg1_phases k).2.2.1
  have hE0 := (E_col0_phases k).2.2.1
  have hL6 := (layer6_col0_flux T0 k hcol5 hk).2.2.1
  have hL7 := (layer7_col_neg1_flux T0 k hcol5 hk).2.2.1
  rw [hs, hEn1, hE0, hL6, hL7]
  cases (d (4 * k + 3) (-1)) <;> cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 5) 4) <;> rfl

/-- **Layer 8 Phase 0 (`col_neg2_phase_mod0`):**
At the torus seam `x = -2 = 5 - 7`, phase `4 * k` satisfies
`d (4 * k) (-2) = xor (d (4 * k + 1) (-1)) (!(d (4 * k) (-1)) && d (4 * k) 0)`. -/
theorem col_neg2_phase_mod0 (k : Nat) :
    d (4 * k) (-2) = xor (d (4 * k + 1) (-1)) (!(d (4 * k) (-1)) && d (4 * k) 0) := by
  have hs := d_sideways (4 * k) (-1)
  rw [show (-1 : Int) - 1 = -2 by decide, show (-1 : Int) + 1 = 0 by decide] at hs
  have hEn1 := (E_col_neg1_phases k).1
  have hE0 := (E_col0_phases k).1
  rw [hs, hEn1, hE0]
  cases (d (4 * k + 1) (-1)) <;> cases (d (4 * k) (-1)) <;> cases (d (4 * k) 0) <;> rfl

/-- **Layer 8 Cubic 1/8 Gate (`col_neg2_cubic_gate_mod1`):**
At the torus seam `x = -2 = 5 - 7` (one full 7-column period left of Column 5), phase `4 * k + 1`
evaluates to the exact 1/8 cubic conjunction `(!a_{k+1} && b_{k+1} && !b_k)` (complementary to
the 7/8 Chair octant ratio). -/
theorem col_neg2_cubic_gate_mod1 (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k + 1) (-2) = (!(d (4 * k + 4) 4) && d (4 * k + 5) 4 && !(d (4 * k + 1) 4)) := by
  have hs := d_sideways (4 * k + 1) (-1)
  rw [show (-1 : Int) - 1 = -2 by decide, show (-1 : Int) + 1 = 0 by decide] at hs
  have hEn1 := (E_col_neg1_phases k).2.1
  have hE0 := (E_col0_phases k).2.1
  have hL6 := (layer6_col0_flux T0 k hcol5 hk).2.1
  have hL7_1 := (layer7_col_neg1_flux T0 k hcol5 hk).2.1
  have hL7_2 := (layer7_col_neg1_flux T0 k hcol5 hk).2.2.1
  rw [hs, hEn1, hE0, hL6, hL7_1, hL7_2]
  cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 5) 4) <;> cases (d (4 * k + 1) 4) <;> rfl

/-- **Layer 8 Chiral Single-Bit Echo (`col_neg2_chiral_flip_mod2`):**
At the torus seam `x = -2 = 5 - 7`, phase `4 * k + 2` combines `d (4 * k + 3) (-1) = d (4 * k + 4) 0`
with the Right-Handed gate `d (4 * k + 2) (-1) = (!a_{k+1} && b_{k+1})` via `(a ^^ b) ^^ (!a && b) = (a && !b)`,
flipping the chiral gate back to Left-Handed XORed with `a_{k+2} = d (4 * k + 8) 4`. -/
theorem col_neg2_chiral_flip_mod2 (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k + 2) (-2) = xor (d (4 * k + 8) 4) (d (4 * k + 4) 4 && !(d (4 * k + 5) 4)) := by
  have habs := chiral_absorption_to_col_neg2 T0 k hcol5 hk
  have hL7_2 := (layer7_col_neg1_flux T0 k hcol5 hk).2.2.1
  have hL7_3 := (layer7_col_neg1_flux T0 k hcol5 hk).2.2.2
  have hL6_next := (layer6_col0_flux T0 (k + 1) hcol5 (by omega)).1
  rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
      show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at hL6_next
  rw [habs, hL7_3, hL6_next, hL7_2]
  cases (d (4 * k + 8) 4) <;> cases (d (4 * k + 4) 4) <;> cases (d (4 * k + 5) 4) <;> rfl

/-- **Layer 8 Phase 3 (`col_neg2_phase_mod3`):**
At the torus seam `x = -2 = 5 - 7`, phase `4 * k + 3` satisfies
`d (4 * k + 3) (-2) = xor (d (4 * k + 4) (-1)) (!(d (4 * k + 3) (-1)) && d (4 * k + 3) 0)`. -/
theorem col_neg2_phase_mod3 (k : Nat) :
    d (4 * k + 3) (-2) = xor (d (4 * k + 4) (-1)) (!(d (4 * k + 3) (-1)) && d (4 * k + 3) 0) := by
  have hs := d_sideways (4 * k + 3) (-1)
  rw [show (-1 : Int) - 1 = -2 by decide, show (-1 : Int) + 1 = 0 by decide,
      show (4 * k + 3) + 1 = 4 * k + 4 by omega] at hs
  have hEn1 := (E_col_neg1_phases k).2.2.2
  have hE0 := (E_col0_phases k).2.2.2
  rw [hs, hEn1, hE0]
  cases (d (4 * k + 4) (-1)) <;> cases (d (4 * k + 3) (-1)) <;> cases (d (4 * k + 3) 0) <;> rfl

/-- **Combined Torus Seam Theorem at Layer 8 (`layer8_col_neg2_seam`):**
Packages the cubic 1/8 gate at `4 * k + 1` and the chiral flip echo at `4 * k + 2` on `x = -2 = 5 - 7`. -/
theorem layer8_col_neg2_seam (T0 k : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k) :
    d (4 * k + 1) (-2) = (!(d (4 * k + 4) 4) && d (4 * k + 5) 4 && !(d (4 * k + 1) 4)) ∧
    d (4 * k + 2) (-2) = xor (d (4 * k + 8) 4) (d (4 * k + 4) 4 && !(d (4 * k + 5) 4)) :=
  ⟨col_neg2_cubic_gate_mod1 T0 k hcol5 hk, col_neg2_chiral_flip_mod2 T0 k hcol5 hk⟩

/-- **4-Phase Chiral Echo Zero Theorem at Layer 8 (`col_neg2_chiral_echo_zero`):**
If three consecutive blocks `k, k + 1, k + 2` on Column 4 take either the constant
Left-Handed Chair state `(c, !c) = (true, false)` or the constant Right-Handed Chair state
`(c, !c) = (false, true)`, then all 4 phases of the discrepancy field at Layer 8 (`x = -2 = 5 - 7`)
vanish identically (`d (4 * k + r) (-2) = false` for `r = 0, 1, 2, 3`), creating an exact
Period-7 Column-5 torus echo! -/
theorem col_neg2_chiral_echo_zero (T0 k : Nat) (c : Bool)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k)
    (ha0 : d (4 * k) 4 = c) (hb0 : d (4 * k + 1) 4 = !c)
    (ha1 : d (4 * k + 4) 4 = c) (hb1 : d (4 * k + 5) 4 = !c)
    (ha2 : d (4 * k + 8) 4 = c) (hb2 : d (4 * k + 9) 4 = !c) :
    d (4 * k) (-2) = false ∧
    d (4 * k + 1) (-2) = false ∧
    d (4 * k + 2) (-2) = false ∧
    d (4 * k + 3) (-2) = false := by
  have hL6 := layer6_col0_flux T0 k hcol5 hk
  have hL6_next := layer6_col0_flux T0 (k + 1) hcol5 (by omega)
  have hL7 := layer7_col_neg1_flux T0 k hcol5 hk
  have hL7_next := layer7_col_neg1_flux T0 (k + 1) hcol5 (by omega)
  have hL6_next0 := hL6_next.1
  have hL7_next0 := hL7_next.1
  rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
      show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at hL6_next0
  rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
      show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
      show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at hL7_next0
  have p0 : d (4 * k) (-2) = false := by
    rw [col_neg2_phase_mod0 k, hL7.2.1, hL7.1, hL6.1, ha0, hb0, ha1, hb1]
    cases c <;> rfl
  have p1 : d (4 * k + 1) (-2) = false := by
    rw [col_neg2_cubic_gate_mod1 T0 k hcol5 hk, hb0, ha1, hb1]
    cases c <;> rfl
  have p2 : d (4 * k + 2) (-2) = false := by
    rw [col_neg2_chiral_flip_mod2 T0 k hcol5 hk, ha1, hb1, ha2]
    cases c <;> rfl
  have p3 : d (4 * k + 3) (-2) = false := by
    rw [col_neg2_phase_mod3 k, hL7_next0, hL7.2.2.2, hL6_next0, hL6.2.2.2,
        ha1, hb1, ha2, hb2]
    cases c <;> rfl
  exact ⟨p0, p1, p2, p3⟩

/-- Ether phase profile at `x = -2 = 5 - 7` (`5 mod 7`), matching Column 5 (`0011`). -/
theorem E_col_neg2_phases (k : Nat) :
    E (4 * k) (-2) = false ∧ E (4 * k + 1) (-2) = false ∧
    E (4 * k + 2) (-2) = true ∧ E (4 * k + 3) (-2) = true := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have hx : ((-2 : Int) % 7).toNat = 5 := by decide
  rw [h0, h1, h2, h3, hx]
  decide

/-- **Layer 9 (`x = -3 = 4 - 7`) Exact Chiral Reproduction (`col_neg3_chiral_reproduction`):**
If four consecutive blocks `k, k + 1, k + 2, k + 3` on Column 4 take either the constant
Left-Handed Chair state `(c, !c) = (true, false)` or the constant Right-Handed Chair state
`(c, !c) = (false, true)`, then gated window and shield transport across the zero-discrepancy
seam `x = -2` reproduces the exact same 4-phase chiral state `(c, !c, false, false)` at
`x = -3 = 4 - 7` (one full 7-column torus period left of Column 4)! -/
theorem col_neg3_chiral_reproduction (T0 k : Nat) (c : Bool)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) (hk : T0 ≤ 4 * k)
    (ha0 : d (4 * k) 4 = c) (hb0 : d (4 * k + 1) 4 = !c)
    (ha1 : d (4 * k + 4) 4 = c) (hb1 : d (4 * k + 5) 4 = !c)
    (ha2 : d (4 * k + 8) 4 = c) (hb2 : d (4 * k + 9) 4 = !c)
    (ha3 : d (4 * k + 12) 4 = c) (hb3 : d (4 * k + 13) 4 = !c) :
    d (4 * k) (-3) = c ∧
    d (4 * k + 1) (-3) = !c ∧
    d (4 * k + 2) (-3) = false ∧
    d (4 * k + 3) (-3) = false := by
  have hE_n2 := E_col_neg2_phases k
  have hd_n2 := col_neg2_chiral_echo_zero T0 k c hcol5 hk ha0 hb0 ha1 hb1 ha2 hb2
  have hd_n2_next := col_neg2_chiral_echo_zero T0 (k + 1) c hcol5 (by omega)
    (by rw [show 4 * (k + 1) = 4 * k + 4 by omega]; exact ha1)
    (by rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega]; exact hb1)
    (by rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega]; exact ha2)
    (by rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega]; exact hb2)
    (by rw [show 4 * (k + 1) + 8 = 4 * k + 12 by omega]; exact ha3)
    (by rw [show 4 * (k + 1) + 9 = 4 * k + 13 by omega]; exact hb3)
  have hd_n2_next0 := hd_n2_next.1
  rw [show 4 * (k + 1) = (4 * k + 3) + 1 by omega] at hd_n2_next0
  have hL7 := layer7_col_neg1_flux T0 k hcol5 hk
  have p0 : d (4 * k) (-3) = c := by
    have hw0 := d_gated_window (4 * k) (-2) hd_n2.1 hd_n2.2.1 hE_n2.1
    rw [show (-2 : Int) - 1 = -3 by decide, show (-2 : Int) + 1 = -1 by decide] at hw0
    rw [hw0, hL7.1, ha0, hb0, ha1, hb1]
    cases c <;> rfl
  have p1 : d (4 * k + 1) (-3) = !c := by
    have hw1 := d_gated_window (4 * k + 1) (-2) hd_n2.2.1
      (by rw [show (4 * k + 1) + 1 = 4 * k + 2 by omega]; exact hd_n2.2.2.1) hE_n2.2.1
    rw [show (-2 : Int) - 1 = -3 by decide, show (-2 : Int) + 1 = -1 by decide] at hw1
    rw [hw1, hL7.2.1, hb0, ha1, hb1]
    cases c <;> rfl
  have p2 : d (4 * k + 2) (-3) = false := by
    have hs2 := d_gated_shield (4 * k + 2) (-2) hd_n2.2.2.1
      (by rw [show (4 * k + 2) + 1 = 4 * k + 3 by omega]; exact hd_n2.2.2.2) hE_n2.2.2.1
    rwa [show (-2 : Int) - 1 = -3 by decide] at hs2
  have p3 : d (4 * k + 3) (-3) = false := by
    have hs3 := d_gated_shield (4 * k + 3) (-2) hd_n2.2.2.2 hd_n2_next0 hE_n2.2.2.2
    rwa [show (-2 : Int) - 1 = -3 by decide] at hs3
  exact ⟨p0, p1, p2, p3⟩

/-- **Exact Vacuum Identity Outside the Left Light Cone (`d_eq_E_outside_cone`):**
For all `x < -t`, the single-cell evolution is in the vacuum (`cell t x = false`), so the
discrepancy `d t x` equals the Ether `E t x` identically. -/
theorem d_eq_E_outside_cone (t : Nat) (x : Int) (hcone : x < -(t : Int)) :
    d t x = E t x := by
  unfold d
  rw [cell_eq_false_of_lt t x hcone]
  cases (E t x) <;> rfl

/-- Every Period-7 translate `5 - 7 * m` of Column 5 has Ether value `true` at phase `4 * k + 2`. -/
theorem E_col5_shift_7m_mod2 (k m : Nat) :
    E (4 * k + 2) (5 - 7 * (m : Int)) = true := by
  unfold E
  have ht : (4 * k + 2) % 4 = 2 := by omega
  have hx : ((5 - 7 * (m : Int)) % 7).toNat = 5 := by omega
  rw [ht, hx]
  decide

/-- **Unconditional Light-Cone Exclusion of Period-7 Column-5 Torus Echoes (`no_periodic_col5_echo`):**
It is impossible for all Period-7 translates `x = 5 - 7 * m` of Column 5 to have zero Ether
discrepancy from any uniform time `T0` onward, because at `k = T0` and `m = 4 * T0 + 8`,
the column `5 - 7 * m` lies strictly outside the left light cone at time `t = 4 * k + 2`,
forcing `d (4 * k + 2) (5 - 7 * m) = E (4 * k + 2) (5 - 7 * m) = true`. -/
theorem no_periodic_col5_echo (T0 : Nat)
    (hecho : ∀ (m : Nat) (t : Nat), T0 ≤ t → d t (5 - 7 * (m : Int)) = false) :
    False := by
  let k := T0
  let m := 4 * T0 + 8
  have hcone : 5 - 7 * (m : Int) < -((4 * k + 2 : Nat) : Int) := by omega
  have hd_true : d (4 * k + 2) (5 - 7 * (m : Int)) = true := by
    rw [d_eq_E_outside_cone (4 * k + 2) (5 - 7 * (m : Int)) hcone]
    exact E_col5_shift_7m_mod2 k m
  have hd_false : d (4 * k + 2) (5 - 7 * (m : Int)) = false :=
    hecho m (4 * k + 2) (by omega)
  rw [hd_true] at hd_false
  exact Bool.noConfusion hd_false

/-- **Faded-Memory Reduction from Part B to Part A (`part_B_reduces_to_part_A_of_col4_zero`):**
If Column 5 has zero Ether discrepancy from `T0` onward (`d t 5 = false`), and the two free
window bits `a_k = d (4 * k) 4` and `b_k = d (4 * k + 1) 4` on Column 4 vanish from any block
`K0` onward, then Column 4 also has zero discrepancy from `T0 + 4 * K0 + 4` onward, so
`part_A_no_two_ether_columns` immediately triggers a contradiction. -/
theorem part_B_reduces_to_part_A_of_col4_zero (T0 K0 : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (ha : ∀ k : Nat, K0 ≤ k → d (4 * k) 4 = false)
    (hb : ∀ k : Nat, K0 ≤ k → d (4 * k + 1) 4 = false) :
    False := by
  let T1 := T0 + 4 * K0 + 4
  have hcol4 : ∀ t : Nat, T1 ≤ t → d t 4 = false := by
    intro t ht
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    have hkK0 : K0 ≤ k := by omega
    rcases hk_div with h0 | h1 | h2 | h3
    · rw [h0]
      exact ha k hkK0
    · rw [h1]
      exact hb k hkK0
    · rw [h2]
      exact col5_shield_mod2 T0 hcol5 k (by omega)
    · rw [h3]
      exact col5_shield_mod3 T0 hcol5 k (by omega)
  have hcol5' : ∀ t : Nat, T1 ≤ t → d t (4 + 1) = false := by
    intro t ht
    exact hcol5 t (by omega)
  exact part_A_no_two_ether_columns T1 4 (fun t ht => ⟨hcol4 t ht, hcol5' t ht⟩)

/-- Sideways Rule 30 inversion for a `(0, 1)` column pair: if `cell t x = false`,
`cell (t + 1) x = false`, and `cell t (x + 1) = true`, then `cell t (x - 1) = true`. -/
theorem cell_step_left_zero_one (t : Nat) (x : Int)
    (hc0 : cell t x = false) (hc0p : cell (t + 1) x = false) (hc1 : cell t (x + 1) = true) :
    cell t (x - 1) = true := by
  have hcell : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
  rw [hc0p, hc0, hc1] at hcell
  revert hcell
  cases cell t (x - 1) <;> decide

/-- Sideways Rule 30 inversion for a `(1, 0)` column pair: if `cell t x = true`,
`cell (t + 1) x = true`, and `cell t (x + 1) = false`, then `cell t (x - 1) = false`. -/
theorem cell_step_left_one_zero (t : Nat) (x : Int)
    (hc0 : cell t x = true) (hc0p : cell (t + 1) x = true) (hc1 : cell t (x + 1) = false) :
    cell t (x - 1) = false := by
  have hcell : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
  rw [hc0p, hc0, hc1] at hcell
  revert hcell
  cases cell t (x - 1) <;> decide

/-- By induction on `m`, a temporal Period-1 `(false, true)` stripe at `(x0, x0 + 1)`
repeats every 2 columns leftward for all `t ≥ T1`. -/
theorem zero_one_stripe_leftward (T1 : Nat) (x0 : Int)
    (hstripe : ∀ t : Nat, T1 ≤ t → cell t x0 = false ∧ cell t (x0 + 1) = true) :
    ∀ (m : Nat) (t : Nat), T1 ≤ t →
      cell t (x0 - 2 * (m : Int)) = false ∧ cell t (x0 - 2 * (m : Int) + 1) = true
  | 0, t, ht => by
    have h := hstripe t ht
    have h0 : x0 - 2 * ((0 : Nat) : Int) = x0 := by omega
    have h1 : x0 - 2 * ((0 : Nat) : Int) + 1 = x0 + 1 := by omega
    rw [h1, h0]
    exact h
  | m + 1, t, ht => by
    have ih_t := zero_one_stripe_leftward T1 x0 hstripe m t ht
    have ih_tp1 := zero_one_stripe_leftward T1 x0 hstripe m (t + 1) (by omega)
    have ih_tp2 := zero_one_stripe_leftward T1 x0 hstripe m (t + 2) (by omega)
    have hc_odd_t : cell t (x0 - 2 * (m : Int) - 1) = true :=
      cell_step_left_zero_one t (x0 - 2 * (m : Int)) ih_t.1 ih_tp1.1 ih_t.2
    have hc_odd_tp1 : cell (t + 1) (x0 - 2 * (m : Int) - 1) = true :=
      cell_step_left_zero_one (t + 1) (x0 - 2 * (m : Int)) ih_tp1.1 ih_tp2.1 ih_tp1.2
    have hc_even_t : cell t (x0 - 2 * (m : Int) - 1 - 1) = false := by
      have h0 : (x0 - 2 * (m : Int) - 1) + 1 = x0 - 2 * (m : Int) := by omega
      exact cell_step_left_one_zero t (x0 - 2 * (m : Int) - 1) hc_odd_t hc_odd_tp1
        (by rw [h0]; exact ih_t.1)
    have hs0 : x0 - 2 * ((m + 1 : Nat) : Int) = x0 - 2 * (m : Int) - 1 - 1 := by omega
    have hs1 : x0 - 2 * ((m + 1 : Nat) : Int) + 1 = x0 - 2 * (m : Int) - 1 := by omega
    rw [hs1, hs0]
    exact ⟨hc_even_t, hc_odd_t⟩

/-- No two adjacent columns `(x0, x0 + 1)` can form a permanent `(false, true)` stripe
from `T1` onward, because its Period-2 leftward propagation collides with the left-cone vacuum. -/
theorem no_zero_one_cell_stripe (T1 : Nat) (x0 : Int)
    (hstripe : ∀ t : Nat, T1 ≤ t → cell t x0 = false ∧ cell t (x0 + 1) = true) :
    False := by
  let m : Nat := (x0 + (T1 : Int) + 2).toNat
  have htrue : cell T1 (x0 - 2 * (m : Int) + 1) = true :=
    (zero_one_stripe_leftward T1 x0 hstripe m T1 (Nat.le_refl T1)).2
  have hcone : x0 - 2 * (m : Int) + 1 < -(T1 : Int) := by omega
  have hfalse : cell T1 (x0 - 2 * (m : Int) + 1) = false :=
    cell_eq_false_of_lt T1 (x0 - 2 * (m : Int) + 1) hcone
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Reconstructs `cell t x` from the discrepancy `d t x` and the Ether `E t x`. -/
theorem cell_of_d (t : Nat) (x : Int) : cell t x = xor (d t x) (E t x) := by
  unfold d
  cases (cell t x) <;> cases (E t x) <;> rfl

/-- **Unconditional Exclusion of the `(true, true)` Window State (`no_col4_all_ones_window`):**
If Column 5 has zero Ether discrepancy from `T0` onward (`d t 5 = false`), and the two free
window bits `a_k = d (4 * k) 4` and `b_k = d (4 * k + 1) 4` on Column 4 settle to `(true, true)`
from any block `K0` onward, then at Columns `x = 0` and `x = 1` we get `d t 0 = E t 0` and
`d t 1 = !(E t 1)`, which cancels the Period-4 Ether completely into a raw `(false, true)`
cell stripe (`cell t 0 = false ∧ cell t 1 = true`), contradicting `no_zero_one_cell_stripe`! -/
theorem no_col4_all_ones_window (T0 K0 : Nat)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (ha : ∀ k : Nat, K0 ≤ k → d (4 * k) 4 = true)
    (hb : ∀ k : Nat, K0 ≤ k → d (4 * k + 1) 4 = true) :
    False := by
  let T1 := T0 + 4 * K0 + 4
  have hstripe : ∀ t : Nat, T1 ≤ t → cell t 0 = false ∧ cell t (0 + 1) = true := by
    intro t ht
    rw [show (0 : Int) + 1 = 1 by decide]
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    have hkT0 : T0 ≤ 4 * k := by omega
    have hkK0 : K0 ≤ k := by omega
    have hkK1 : K0 ≤ k + 1 := by omega
    have ha0 : d (4 * k) 4 = true := ha k hkK0
    have hb0 : d (4 * k + 1) 4 = true := hb k hkK0
    have ha1 : d (4 * k + 4) 4 = true := by
      have h := ha (k + 1) hkK1
      rwa [show 4 * (k + 1) = 4 * k + 4 by omega] at h
    have hb1 : d (4 * k + 5) 4 = true := by
      have h := hb (k + 1) hkK1
      rwa [show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h
    have hE0 := E_col0_phases k
    have hE1 := E_col1_phases k
    have hL5 := layer5_col1_flux T0 k hcol5 hkT0
    have hL6 := layer6_col0_flux T0 k hcol5 hkT0
    rcases hk_div with h0 | h1 | h2 | h3
    · rw [h0, cell_of_d (4 * k) 0, cell_of_d (4 * k) 1,
          hL6.1, hL5.1, hE0.1, hE1.1, ha0, hb0, ha1]
      decide
    · rw [h1, cell_of_d (4 * k + 1) 0, cell_of_d (4 * k + 1) 1,
          hL6.2.1, hL5.2.1, hE0.2.1, hE1.2.1, hb0, ha1, hb1]
      decide
    · rw [h2, cell_of_d (4 * k + 2) 0, cell_of_d (4 * k + 2) 1,
          hL6.2.2.1, hL5.2.2.1, hE0.2.2.1, hE1.2.2.1, ha1, hb1]
      decide
    · rw [h3, cell_of_d (4 * k + 3) 0, cell_of_d (4 * k + 3) 1,
          hL6.2.2.2, hL5.2.2.2, hE0.2.2.2, hE1.2.2.2, ha1]
      decide
  exact no_zero_one_cell_stripe T1 0 hstripe

/-- Predicate asserting that column `x` has the 4-periodic discrepancy profile `(v0, v1, v2, v3)`
for all blocks `k ≥ K1`. -/
def Col4Phase (K1 : Nat) (x : Int) (v0 v1 v2 v3 : Bool) : Prop :=
  ∀ k : Nat, K1 ≤ k →
    d (4 * k) x = v0 ∧ d (4 * k + 1) x = v1 ∧
    d (4 * k + 2) x = v2 ∧ d (4 * k + 3) x = v3

/-- Evaluates `E` on the 4 phases of block `k` at any column `x` with `(x % 7).toNat = xm`. -/
theorem E_phases_of_mod7 (k : Nat) (x : Int) (xm : Nat) (hxm : (x % 7).toNat = xm) :
    E (4 * k) x = etherTorusNat 0 xm ∧
    E (4 * k + 1) x = etherTorusNat 1 xm ∧
    E (4 * k + 2) x = etherTorusNat 2 xm ∧
    E (4 * k + 3) x = etherTorusNat 3 xm := by
  unfold E
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  rw [h0, h1, h2, h3, hxm]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Universal 4-periodic sideways step from `(x, xR)` to `xL = x - 1` with zero block lag. -/
theorem col4Phase_step_left (K1 : Nat) (xL x xR : Int) (xm xmp1 : Nat)
    (hxL : x - 1 = xL) (hxR : x + 1 = xR)
    (hxm : (x % 7).toNat = xm) (hxmp1 : (xR % 7).toNat = xmp1)
    (q0 q1 q2 q3 p0 p1 p2 p3 r0 r1 r2 r3 : Bool)
    (hq : Col4Phase K1 x q0 q1 q2 q3)
    (hp : Col4Phase K1 xR p0 p1 p2 p3)
    (hr0 : xor q1 (xor ((xor (etherTorusNat 0 xm) q0) || (xor (etherTorusNat 0 xmp1) p0))
                       (etherTorusNat 0 xm || etherTorusNat 0 xmp1)) = r0)
    (hr1 : xor q2 (xor ((xor (etherTorusNat 1 xm) q1) || (xor (etherTorusNat 1 xmp1) p1))
                       (etherTorusNat 1 xm || etherTorusNat 1 xmp1)) = r1)
    (hr2 : xor q3 (xor ((xor (etherTorusNat 2 xm) q2) || (xor (etherTorusNat 2 xmp1) p2))
                       (etherTorusNat 2 xm || etherTorusNat 2 xmp1)) = r2)
    (hr3 : xor q0 (xor ((xor (etherTorusNat 3 xm) q3) || (xor (etherTorusNat 3 xmp1) p3))
                       (etherTorusNat 3 xm || etherTorusNat 3 xmp1)) = r3) :
    Col4Phase K1 xL r0 r1 r2 r3 := by
  intro k hk
  have hqk := hq k hk
  have hqkp1 := (hq (k + 1) (by omega)).1
  rw [show 4 * (k + 1) = (4 * k + 3) + 1 by omega] at hqkp1
  have hpk := hp k hk
  have hEx := E_phases_of_mod7 k x xm hxm
  have hExR := E_phases_of_mod7 k xR xmp1 hxmp1
  rw [← hxL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d_sideways (4 * k) x, hxR, hqk.1, hqk.2.1, hpk.1, hEx.1, hExR.1, hr0]
  · rw [d_sideways (4 * k + 1) x, hxR, show (4 * k + 1) + 1 = 4 * k + 2 by omega,
        hqk.2.1, hqk.2.2.1, hpk.2.1, hEx.2.1, hExR.2.1, hr1]
  · rw [d_sideways (4 * k + 2) x, hxR, show (4 * k + 2) + 1 = 4 * k + 3 by omega,
        hqk.2.2.1, hqk.2.2.2, hpk.2.2.1, hEx.2.2.1, hExR.2.2.1, hr2]
  · rw [d_sideways (4 * k + 3) x, hxR, hqk.2.2.2, hqkp1, hpk.2.2.2, hEx.2.2.2, hExR.2.2.2, hr3]

/-- **General 7-Column Chiral Torus Step (`chiral_step_7_columns`):**
At any column `x0` congruent to `5 mod 7`, if `x0` has zero discrepancy (`Col4Phase K1 x0 false false false false`)
and `x0 - 1` has the chiral profile `(c, !c, false, false)` from block `K1` onward, then stepping 7 columns
left across the torus reproduces zero discrepancy at `x0 - 7` and the exact same chiral profile
`(c, !c, false, false)` at `x0 - 8` with zero block lag (`K1` unchanged)! -/
theorem chiral_step_7_columns (K1 : Nat) (x0 : Int) (c : Bool)
    (hx0 : (x0 % 7).toNat = 5)
    (h0 : Col4Phase K1 x0 false false false false)
    (h1 : Col4Phase K1 (x0 - 1) c (!c) false false) :
    Col4Phase K1 (x0 - 7) false false false false ∧
    Col4Phase K1 (x0 - 8) c (!c) false false := by
  have h2 : Col4Phase K1 (x0 - 2) true (!c) false c :=
    col4Phase_step_left K1 (x0 - 2) (x0 - 1) x0 4 5 (by omega) (by omega) (by omega) hx0
      c (!c) false false false false false false true (!c) false c h1 h0
      (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl)
  have h3 : Col4Phase K1 (x0 - 3) c (!c) c true :=
    col4Phase_step_left K1 (x0 - 3) (x0 - 2) (x0 - 1) 3 4 (by omega) (by omega) (by omega) (by omega)
      true (!c) false c c (!c) false false c (!c) c true h2 h1
      (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl)
  have h4 : Col4Phase K1 (x0 - 4) c true (!c) false :=
    col4Phase_step_left K1 (x0 - 4) (x0 - 3) (x0 - 2) 2 3 (by omega) (by omega) (by omega) (by omega)
      c (!c) c true true (!c) false c c true (!c) false h3 h2
      (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl)
  have h5 : Col4Phase K1 (x0 - 5) (!c) true c c :=
    col4Phase_step_left K1 (x0 - 5) (x0 - 4) (x0 - 3) 1 2 (by omega) (by omega) (by omega) (by omega)
      c true (!c) false c (!c) c true (!c) true c c h4 h3
      (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl)
  have h6 : Col4Phase K1 (x0 - 6) c (!c) (!c) (!c) :=
    col4Phase_step_left K1 (x0 - 6) (x0 - 5) (x0 - 4) 0 1 (by omega) (by omega) (by omega) (by omega)
      (!c) true c c c true (!c) false c (!c) (!c) (!c) h5 h4
      (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl)
  have h7 : Col4Phase K1 (x0 - 7) false false false false :=
    col4Phase_step_left K1 (x0 - 7) (x0 - 6) (x0 - 5) 6 0 (by omega) (by omega) (by omega) (by omega)
      c (!c) (!c) (!c) (!c) true c c false false false false h6 h5
      (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl)
  have h8 : Col4Phase K1 (x0 - 8) c (!c) false false :=
    col4Phase_step_left K1 (x0 - 8) (x0 - 7) (x0 - 6) 5 6 (by omega) (by omega) (by omega) (by omega)
      false false false false c (!c) (!c) (!c) c (!c) false false h7 h6
      (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl) (by cases c <;> rfl)
  exact ⟨h7, h8⟩

/-- By induction on `m : Nat`, `chiral_step_7_columns` propagates the zero-discrepancy Column-5
echo `5 - 7 * m` and the chiral Column-4 profile `5 - 7 * m - 1` across all torus periods `m`. -/
theorem chiral_echo_7m (K1 : Nat) (c : Bool)
    (h0 : Col4Phase K1 5 false false false false)
    (h1 : Col4Phase K1 4 c (!c) false false) :
    ∀ m : Nat,
      Col4Phase K1 (5 - 7 * (m : Int)) false false false false ∧
      Col4Phase K1 (5 - 7 * (m : Int) - 1) c (!c) false false
  | 0 => by
    have hs0 : (5 : Int) - 7 * ((0 : Nat) : Int) = 5 := by omega
    have hs1 : (5 : Int) - 7 * ((0 : Nat) : Int) - 1 = 4 := by omega
    rw [hs1, hs0]
    exact ⟨h0, h1⟩
  | m + 1 => by
    have ih := chiral_echo_7m K1 c h0 h1 m
    have hstep := chiral_step_7_columns K1 (5 - 7 * (m : Int)) c (by omega) ih.1 ih.2
    have hs0 : (5 : Int) - 7 * ((m + 1 : Nat) : Int) = (5 - 7 * (m : Int)) - 7 := by omega
    have hs1 : (5 : Int) - 7 * ((m + 1 : Nat) : Int) - 1 = (5 - 7 * (m : Int)) - 8 := by omega
    rw [hs1, hs0]
    exact hstep

/-- **Unconditional Exclusion of Both Chiral Window States (`no_chiral_col4_window`):**
Neither the Left-Handed Chair window `(true, false)` (`c = true`) nor the Right-Handed Chair
window `(false, true)` (`c = false`) can persist on Column 4 from any block `K0` onward while
Column 5 has zero Ether discrepancy, because `chiral_echo_7m` generates a uniform Period-7
Column-5 echo `d t (5 - 7 * m) = false` that collides with `no_periodic_col5_echo`! -/
theorem no_chiral_col4_window (T0 K0 : Nat) (c : Bool)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (ha : ∀ k : Nat, K0 ≤ k → d (4 * k) 4 = c)
    (hb : ∀ k : Nat, K0 ≤ k → d (4 * k + 1) 4 = !c) :
    False := by
  let K1 := T0 + K0 + 1
  have h0 : Col4Phase K1 5 false false false false := by
    intro k hk
    exact ⟨hcol5 (4 * k) (by omega), hcol5 (4 * k + 1) (by omega),
           hcol5 (4 * k + 2) (by omega), hcol5 (4 * k + 3) (by omega)⟩
  have h1 : Col4Phase K1 4 c (!c) false false := by
    intro k hk
    exact ⟨ha k (by omega), hb k (by omega),
           col5_shield_mod2 T0 hcol5 k (by omega),
           col5_shield_mod3 T0 hcol5 k (by omega)⟩
  have hecho : ∀ (m : Nat) (t : Nat), 4 * K1 ≤ t → d t (5 - 7 * (m : Int)) = false := by
    intro m t ht
    have hm := (chiral_echo_7m K1 c h0 h1 m).1
    let k := t / 4
    have hk : K1 ≤ k := by omega
    have hmk := hm k hk
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    rcases hk_div with ht0 | ht1 | ht2 | ht3
    · rw [ht0]; exact hmk.1
    · rw [ht1]; exact hmk.2.1
    · rw [ht2]; exact hmk.2.2.1
    · rw [ht3]; exact hmk.2.2.2
  exact no_periodic_col5_echo (4 * K1) hecho

/-- **Master 4-State Window Exclusion Theorem (`no_constant_col4_window`):**
All 4 constant 2-bit window states `(a, b) ∈ Bool × Bool` on Column 4 are unconditionally
impossible when Column 5 matches the Period-4 Ether from `T0` onward:
- `(false, false)` is killed by `part_B_reduces_to_part_A_of_col4_zero` (Part A horizontal extinction),
- `(false, true)` is killed by `no_chiral_col4_window` with `c = false` (Right-Handed Period-7 echo),
- `(true, false)` is killed by `no_chiral_col4_window` with `c = true` (Left-Handed Period-7 echo),
- `(true, true)` is killed by `no_col4_all_ones_window` (Ether cancellation into a `(0, 1)` stripe). -/
theorem no_constant_col4_window (T0 K0 : Nat) (a b : Bool)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (ha : ∀ k : Nat, K0 ≤ k → d (4 * k) 4 = a)
    (hb : ∀ k : Nat, K0 ≤ k → d (4 * k + 1) 4 = b) :
    False := by
  cases a <;> cases b
  · exact part_B_reduces_to_part_A_of_col4_zero T0 K0 hcol5 ha hb
  · exact no_chiral_col4_window T0 K0 false hcol5 ha hb
  · exact no_chiral_col4_window T0 K0 true hcol5 ha hb
  · exact no_col4_all_ones_window T0 K0 hcol5 ha hb

/-- **Exact Left Inversion of Rule 30 (`cell_left_inversion`):**
Because `rule l c r = xor l (c || r)` is bijective in `l`, the left neighbor `cell t (x - 1)`
is uniquely determined by `cell (t + 1) x`, `cell t x`, and `cell t (x + 1)` with zero time lag. -/
theorem cell_left_inversion (t : Nat) (x : Int) :
    cell t (x - 1) = xor (cell (t + 1) x) (cell t x || cell t (x + 1)) := by
  have hcell : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
  rw [hcell]
  cases (cell t (x - 1)) <;> cases (cell t x) <;> cases (cell t (x + 1)) <;> rfl

/-- **Rightward Zero Step (`cell_right_zero_step`):**
If `cell t (x - 1) = false`, `cell t x = false`, and `cell (t + 1) x = false`, then
`false || cell t (x + 1) = false`, forcing `cell t (x + 1) = false` at the same time step `t`. -/
theorem cell_right_zero_step (t : Nat) (x : Int)
    (hm1 : cell t (x - 1) = false) (h0 : cell t x = false) (hp : cell (t + 1) x = false) :
    cell t (x + 1) = false := by
  have hcell : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
  rw [hp, hm1, h0] at hcell
  revert hcell
  cases cell t (x + 1) <;> decide

/-- **Column Periodicity Predicate (`ColPeriodic`):**
Column `x` is eventually periodic with period `P` starting at time `T1`
(`∀ t ≥ T1, cell (t + P) x = cell t x`). -/
def ColPeriodic (T1 P : Nat) (x : Int) : Prop :=
  ∀ t : Nat, T1 ≤ t → cell (t + P) x = cell t x

/-- **Zero-Lag Leftward Propagation of Periodicity (`colPeriodic_step_left`):**
If columns `x` and `x + 1` are both periodic with period `P` from `T1` onward, then by
`cell_left_inversion`, column `x - 1` is also periodic with period `P` from the exact same `T1` onward. -/
theorem colPeriodic_step_left (T1 P : Nat) (x : Int)
    (hx : ColPeriodic T1 P x) (hx1 : ColPeriodic T1 P (x + 1)) :
    ColPeriodic T1 P (x - 1) := by
  intro t ht
  rw [cell_left_inversion (t + P) x, cell_left_inversion t x,
      show (t + P) + 1 = (t + 1) + P by omega,
      hx (t + 1) (by omega), hx t ht, hx1 t ht]

/-- **Unbounded Leftward Periodicity Propagation (`colPeriodic_leftward`):**
Two adjacent periodic columns at `x0` and `x0 + 1` force every column `x0 - m` to the left
to be periodic with the same period `P` and the same onset time `T1`. -/
theorem colPeriodic_leftward (T1 P : Nat) (x0 : Int)
    (hp0 : ColPeriodic T1 P x0) (hp1 : ColPeriodic T1 P (x0 + 1)) :
    ∀ m : Nat, ColPeriodic T1 P (x0 - (m : Int)) ∧ ColPeriodic T1 P (x0 - (m : Int) + 1)
  | 0 => by
    rw [show x0 - ((0 : Nat) : Int) + 1 = x0 + 1 by omega,
        show x0 - ((0 : Nat) : Int) = x0 by omega]
    exact ⟨hp0, hp1⟩
  | m + 1 => by
    rcases colPeriodic_leftward T1 P x0 hp0 hp1 m with ⟨hm0, hm1⟩
    have hstep := colPeriodic_step_left T1 P (x0 - (m : Int)) hm0 hm1
    have hs1 : x0 - ((m + 1 : Nat) : Int) + 1 = x0 - (m : Int) := by omega
    have hs0 : x0 - ((m + 1 : Nat) : Int) = x0 - (m : Int) - 1 := by omega
    rw [hs1, hs0]
    exact ⟨hstep, hm0⟩

/-- Helper for `cell_eq_false_of_colPeriodic_outside_cone`: by strong induction on the offset `n`,
if column `x` is periodic with period `P > 0` from `T1` onward and lies strictly left of the
light cone at `t = T1 + P` (`x < -(T1 + P)`), then `cell (T1 + n) x = false` for all `n`. -/
theorem cell_eq_false_of_colPeriodic_offset (T1 P : Nat) (x : Int)
    (hP : 0 < P) (hper : ColPeriodic T1 P x)
    (hcone : x < -((T1 + P : Nat) : Int)) :
    ∀ n : Nat, cell (T1 + n) x = false
  | n => by
    by_cases hn : n < P
    · exact cell_eq_false_of_lt (T1 + n) x (by omega)
    · have hsub : T1 + n = (T1 + (n - P)) + P := by omega
      rw [hsub, hper (T1 + (n - P)) (by omega)]
      exact cell_eq_false_of_colPeriodic_offset T1 P x hP hper hcone (n - P)
termination_by n => n
decreasing_by omega

/-- **Vacuum Pinning Outside the Left Light Cone (`cell_eq_false_of_colPeriodic_outside_cone`):**
Any column `x < -(T1 + P)` that is periodic with period `P > 0` from `T1` onward is pinned
identically to `false` for all `t ≥ T1`, because its first full period `[T1, T1 + P - 1]` lies
strictly outside the left light cone `x < -t`. -/
theorem cell_eq_false_of_colPeriodic_outside_cone (T1 P : Nat) (x : Int)
    (hP : 0 < P) (hper : ColPeriodic T1 P x)
    (hcone : x < -((T1 + P : Nat) : Int)) :
    ∀ t : Nat, T1 ≤ t → cell t x = false := by
  intro t ht
  have hsplit : t = T1 + (t - T1) := by omega
  rw [hsplit]
  exact cell_eq_false_of_colPeriodic_offset T1 P x hP hper hcone (t - T1)

/-- **Zero-Lag Rightward Zero Propagation (`cell_zero_rightward`):**
Two adjacent identically-zero columns at `xStar` and `xStar + 1` (for all `t ≥ T1`) force
every column `xStar + n` to the right to be identically `false` for all `t ≥ T1` via `cell_right_zero_step`. -/
theorem cell_zero_rightward (T1 : Nat) (xStar : Int)
    (hz : ∀ t : Nat, T1 ≤ t → cell t xStar = false ∧ cell t (xStar + 1) = false) :
    ∀ (n : Nat) (t : Nat), T1 ≤ t →
      cell t (xStar + (n : Int)) = false ∧ cell t (xStar + (n : Int) + 1) = false
  | 0, t, ht => by
    rw [show xStar + ((0 : Nat) : Int) + 1 = xStar + 1 by omega,
        show xStar + ((0 : Nat) : Int) = xStar by omega]
    exact hz t ht
  | n + 1, t, ht => by
    have ih_t := cell_zero_rightward T1 xStar hz n t ht
    have ih_tp1 := cell_zero_rightward T1 xStar hz n (t + 1) (by omega)
    have hstep : cell t ((xStar + (n : Int) + 1) + 1) = false := by
      apply cell_right_zero_step t (xStar + (n : Int) + 1)
      · rw [show (xStar + (n : Int) + 1) - 1 = xStar + (n : Int) by omega]
        exact ih_t.1
      · exact ih_t.2
      · exact ih_tp1.2
    have hs1 : xStar + ((n + 1 : Nat) : Int) + 1 = (xStar + (n : Int) + 1) + 1 := by omega
    have hs0 : xStar + ((n + 1 : Nat) : Int) = xStar + (n : Int) + 1 := by omega
    rw [hs1, hs0]
    exact ⟨ih_t.2, hstep⟩

/-- **Universal Two-Column Periodicity Exclusion (`no_two_periodic_columns_with_nonzero`):**
No two adjacent columns `x0` and `x0 + 1` in Rule 30 can both be eventually periodic with
period `P > 0` from `T1` onward while taking at least one `true` value at `t_nz ≥ T1`:
1. Zero-lag leftward periodicity (`colPeriodic_leftward`) makes `xStar` and `xStar + 1`
   periodic with period `P` from `T1` onward at `xStar < -(T1 + P) - 1`.
2. Left-cone vacuum pinning (`cell_eq_false_of_colPeriodic_outside_cone`) forces both `xStar`
   and `xStar + 1` to be identically `false` for all `t ≥ T1`.
3. Zero-lag rightward zero propagation (`cell_zero_rightward`) forces `cell t (x0 + 1) = false`
   for all `t ≥ T1`, contradicting `cell t_nz (x0 + 1) = true`. -/
theorem no_two_periodic_columns_with_nonzero (T1 P : Nat) (x0 : Int)
    (hP : 0 < P)
    (hp0 : ColPeriodic T1 P x0) (hp1 : ColPeriodic T1 P (x0 + 1))
    (t_nz : Nat) (ht_nz : T1 ≤ t_nz) (hnz : cell t_nz (x0 + 1) = true) :
    False := by
  let m : Nat := (x0 + (T1 : Int) + (P : Int) + 2).toNat
  let xStar : Int := x0 - (m : Int)
  rcases colPeriodic_leftward T1 P x0 hp0 hp1 m with ⟨hper0, hper1⟩
  have hz : ∀ t : Nat, T1 ≤ t → cell t xStar = false ∧ cell t (xStar + 1) = false := by
    intro t ht
    refine ⟨?_, ?_⟩
    · exact cell_eq_false_of_colPeriodic_outside_cone T1 P xStar hP hper0 (by omega) t ht
    · exact cell_eq_false_of_colPeriodic_outside_cone T1 P (xStar + 1) hP hper1 (by omega) t ht
  have hright := (cell_zero_rightward T1 xStar hz m t_nz ht_nz).2
  have hx : xStar + (m : Int) + 1 = x0 + 1 := by omega
  rw [hx, hnz] at hright
  exact Bool.noConfusion hright

/-- The background Ether `E` is periodic in time with period `4 * M` for any `M : Nat`. -/
theorem E_periodic_4M (t M : Nat) (x : Int) :
    E (t + 4 * M) x = E t x := by
  unfold E
  rw [show (t + 4 * M) % 4 = t % 4 by omega]

/-- **Universal Exclusion of Arbitrary-Period Column 4 Window Streams (`no_periodic_col4_window`):**
If Column 5 matches the Period-4 `0011` Ether (`d t 5 = false` for `t ≥ T0`), then the
2-bit Dalí aperture window `(a_k, b_k) = (d (4 * k) 4, d (4 * k + 1) 4)` on Column 4 can
NEVER be eventually periodic with any period `M ≥ 1` (`a_{k + M} = a_k`, `b_{k + M} = b_k`).
This rules out all constant window states (`M = 1`) as well as all oscillating/cyclic window
streams (`M ≥ 2`) in a single universal light-cone reflection theorem. -/
theorem no_periodic_col4_window (T0 K0 M : Nat) (hM : 0 < M)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (ha : ∀ k : Nat, K0 ≤ k → d (4 * (k + M)) 4 = d (4 * k) 4)
    (hb : ∀ k : Nat, K0 ≤ k → d (4 * (k + M) + 1) 4 = d (4 * k + 1) 4) :
    False := by
  let T1 : Nat := T0 + 4 * K0 + 4
  have hp5 : ColPeriodic T1 (4 * M) (4 + 1) := by
    intro t ht
    rw [show (4 : Int) + 1 = 5 by omega, cell_of_d (t + 4 * M) 5, cell_of_d t 5,
        hcol5 (t + 4 * M) (by omega), hcol5 t (by omega), E_periodic_4M t M 5]
  have hp4 : ColPeriodic T1 (4 * M) 4 := by
    intro t ht
    let k := t / 4
    have hd4 : d (t + 4 * M) 4 = d t 4 := by
      have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
      rcases hk_div with ht0 | ht1 | ht2 | ht3
      · rw [ht0, show 4 * k + 4 * M = 4 * (k + M) by omega]
        exact ha k (by omega)
      · rw [ht1, show (4 * k + 1) + 4 * M = 4 * (k + M) + 1 by omega]
        exact hb k (by omega)
      · rw [ht2, show (4 * k + 2) + 4 * M = 4 * (k + M) + 2 by omega,
            col5_shield_mod2 T0 hcol5 (k + M) (by omega),
            col5_shield_mod2 T0 hcol5 k (by omega)]
      · rw [ht3, show (4 * k + 3) + 4 * M = 4 * (k + M) + 3 by omega,
            col5_shield_mod3 T0 hcol5 (k + M) (by omega),
            col5_shield_mod3 T0 hcol5 k (by omega)]
    rw [cell_of_d (t + 4 * M) 4, cell_of_d t 4, hd4, E_periodic_4M t M 4]
  have hnz : cell (4 * T1 + 2) (4 + 1) = true := by
    rw [show (4 : Int) + 1 = 5 by omega, cell_of_d (4 * T1 + 2) 5,
        hcol5 (4 * T1 + 2) (by omega), E_col5_mod2 T1]
    rfl
  exact no_two_periodic_columns_with_nonzero T1 (4 * M) 4 (by omega) hp4 hp5 (4 * T1 + 2) (by omega) hnz

/-- **Universal Exclusion of Arbitrary-Period Column 0 Window Streams (`no_periodic_col0_window`):**
If Column 1 matches the Period-2 `0101` Ether (`d t 1 = false` for `t ≥ T0`), then the
even-step window stream `u_m = d (2 * m) 0` on Column 0 (where odd steps `d (2 * m + 1) 0 = false`
are already killed by `col1_shield_odd`) can NEVER be eventually periodic with any period `M ≥ 1`
(`u_{m + M} = u_m` for all `m ≥ M0`). -/
theorem no_periodic_col0_window (T0 M0 M : Nat) (hM : 0 < M)
    (hcol1 : ∀ t : Nat, T0 ≤ t → d t 1 = false)
    (hu : ∀ m : Nat, M0 ≤ m → d (2 * (m + M)) 0 = d (2 * m) 0) :
    False := by
  let T1 : Nat := T0 + 2 * M0 + 4
  have hp1 : ColPeriodic T1 (4 * M) (0 + 1) := by
    intro t ht
    rw [show (0 : Int) + 1 = 1 by omega, cell_of_d (t + 4 * M) 1, cell_of_d t 1,
        hcol1 (t + 4 * M) (by omega), hcol1 t (by omega), E_periodic_4M t M 1]
  have hp0 : ColPeriodic T1 (4 * M) 0 := by
    intro t ht
    let m := t / 2
    have hd0 : d (t + 4 * M) 0 = d t 0 := by
      have hm_div : t = 2 * m ∨ t = 2 * m + 1 := by omega
      rcases hm_div with ht0 | ht1
      · rw [ht0, show 2 * m + 4 * M = 2 * ((m + M) + M) by omega,
            hu (m + M) (by omega), hu m (by omega)]
      · rw [ht1, show (2 * m + 1) + 4 * M = 2 * (m + 2 * M) + 1 by omega,
            col1_shield_odd T0 hcol1 (m + 2 * M) (by omega),
            col1_shield_odd T0 hcol1 m (by omega)]
    rw [cell_of_d (t + 4 * M) 0, cell_of_d t 0, hd0, E_periodic_4M t M 0]
  have hnz : cell (2 * T1 + 1) (0 + 1) = true := by
    rw [show (0 : Int) + 1 = 1 by omega, cell_of_d (2 * T1 + 1) 1,
        hcol1 (2 * T1 + 1) (by omega), E_col1_odd T1]
    rfl
  exact no_two_periodic_columns_with_nonzero T1 (4 * M) 0 (by omega) hp0 hp1 (2 * T1 + 1) (by omega) hnz

/-- Strictly to the right of the forward light cone (`t < p`), every cell is `false`. -/
theorem cell_eq_false_of_gt : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, h => by simp [cell]; omega
  | t + 1, p, h => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [cell_eq_false_of_gt t (p - 1) (by omega), cell_eq_false_of_gt t p (by omega),
        cell_eq_false_of_gt t (p + 1) (by omega)]
    rfl

/-- Every cell on the right light-cone diagonal (`p = t`) is `true`. -/
theorem cell_right_edge : ∀ t : Nat, cell t (t : Int) = true
  | 0 => rfl
  | t + 1 => by
    show rule (cell t (((t + 1 : Nat) : Int) - 1)) (cell t ((t + 1 : Nat) : Int))
      (cell t (((t + 1 : Nat) : Int) + 1)) = true
    rw [show ((t + 1 : Nat) : Int) - 1 = (t : Int) by omega, cell_right_edge t,
        cell_eq_false_of_gt t _ (by omega), cell_eq_false_of_gt t _ (by omega)]
    rfl

/-- **Right Light-Cone Vacuum & Diagonal Theorem (`cell_right_cone_and_diagonal`):**
For every time step `t`, the right light-cone diagonal cell is black (`cell t t = true`)
and every cell strictly to the right (`t < x`) is white (`cell t x = false`). -/
theorem cell_right_cone_and_diagonal (t : Nat) :
    cell t (t : Int) = true ∧ ∀ x : Int, (t : Int) < x → cell t x = false :=
  ⟨cell_right_edge t, fun x hx => cell_eq_false_of_gt t x hx⟩

/-- **No Two Adjacent All-Zero Columns (`no_two_adjacent_zero_columns`):**
No two adjacent columns `xStar` and `xStar + 1` in Rule 30 can both remain `false` for all `t ≥ T1`,
because zero-lag rightward propagation (`cell_zero_rightward`) forces `cell t t = false` at
`t = T1 + xStar.toNat`, contradicting `cell_right_cone_and_diagonal` (`cell t t = true`). -/
theorem no_two_adjacent_zero_columns (T1 : Nat) (xStar : Int)
    (hz : ∀ t : Nat, T1 ≤ t → cell t xStar = false ∧ cell t (xStar + 1) = false) :
    False := by
  let t : Nat := T1 + xStar.toNat
  let n : Nat := ((t : Int) - xStar).toNat
  have hzero := (cell_zero_rightward T1 xStar hz n t (by omega)).1
  have hx : xStar + (n : Int) = (t : Int) := by omega
  rw [hx, (cell_right_cone_and_diagonal t).1] at hzero
  exact Bool.noConfusion hzero

/-- If column `x` is periodic with period `P` from `T1` onward, it is also periodic with any
multiple `P * Q` from `T1` onward. -/
theorem colPeriodic_mul_right (T1 P : Nat) (x : Int) (h : ColPeriodic T1 P x) :
    ∀ Q : Nat, ColPeriodic T1 (P * Q) x
  | 0 => by
    intro t _
    rw [Nat.mul_zero, Nat.add_zero]
  | Q + 1 => by
    intro t ht
    have ih := colPeriodic_mul_right T1 P x h Q t ht
    rw [Nat.mul_succ, ← Nat.add_assoc,
        h (t + P * Q) (by omega), ih]

/-- **Universal Exclusion of Any Two Adjacent Periodic Columns (`no_two_periodic_columns_any_periods`):**
No two adjacent columns `x0` and `x0 + 1` in Rule 30 can be eventually periodic for ANY
periods `P0 > 0` and `P1 > 0` (even without assuming a non-zero cell or referencing the Ether):
1. Both columns share the common period `P = P0 * P1 > 0` from `T = max T0 T1` onward.
2. Zero-lag leftward periodicity (`colPeriodic_leftward`) and left-cone vacuum pinning
   (`cell_eq_false_of_colPeriodic_outside_cone`) pin `xStar` and `xStar + 1` to `false` for all `t ≥ T`.
3. Zero-lag rightward zero propagation hits the right light-cone diagonal (`no_two_adjacent_zero_columns`). -/
theorem no_two_periodic_columns_any_periods (T0 T1 P0 P1 : Nat) (x0 : Int)
    (hP0 : 0 < P0) (hP1 : 0 < P1)
    (hp0 : ColPeriodic T0 P0 x0) (hp1 : ColPeriodic T1 P1 (x0 + 1)) :
    False := by
  let T : Nat := max T0 T1
  let P : Nat := P0 * P1
  have hP : 0 < P := Nat.mul_pos hP0 hP1
  have hp0T : ColPeriodic T P x0 := by
    intro t ht
    exact colPeriodic_mul_right T0 P0 x0 hp0 P1 t (by omega)
  have hp1T : ColPeriodic T P (x0 + 1) := by
    intro t ht
    have hmul := colPeriodic_mul_right T1 P1 (x0 + 1) hp1 P0 t (by omega)
    rwa [show P1 * P0 = P by exact Nat.mul_comm P1 P0] at hmul
  let m : Nat := (x0 + (T : Int) + (P : Int) + 2).toNat
  let xStar : Int := x0 - (m : Int)
  rcases colPeriodic_leftward T P x0 hp0T hp1T m with ⟨hper0, hper1⟩
  have hz : ∀ t : Nat, T ≤ t → cell t xStar = false ∧ cell t (xStar + 1) = false := by
    intro t ht
    refine ⟨?_, ?_⟩
    · exact cell_eq_false_of_colPeriodic_outside_cone T P xStar hP hper0 (by omega) t ht
    · exact cell_eq_false_of_colPeriodic_outside_cone T P (xStar + 1) hP hper1 (by omega) t ht
  exact no_two_adjacent_zero_columns T xStar hz

/-- **Right-Hand Drive Exclusion at Column 6 (`no_periodic_col6_drive`):**
Because `col5_window_mod0` and `col5_window_mod1` teleport the right-hand drive bits
`(d (4 * k) 6, d (4 * k + 1) 6)` across Column 5 into the Column 4 aperture window,
if Column 5 matches the Period-4 `0011` Ether (`d t 5 = false` for `t ≥ T0`), the Column 6
drive stream at phases `0, 1 mod 4` can NEVER be periodic of any period `M > 0`. -/
theorem no_periodic_col6_drive (T0 K0 M : Nat) (hM : 0 < M)
    (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false)
    (ha6 : ∀ k : Nat, K0 ≤ k → d (4 * (k + M)) 6 = d (4 * k) 6)
    (hb6 : ∀ k : Nat, K0 ≤ k → d (4 * (k + M) + 1) 6 = d (4 * k + 1) 6) :
    False := by
  let K1 : Nat := K0 + T0
  have ha4 : ∀ k : Nat, K1 ≤ k → d (4 * (k + M)) 4 = d (4 * k) 4 := by
    intro k hk
    rw [col5_window_mod0 T0 hcol5 (k + M) (by omega),
        col5_window_mod0 T0 hcol5 k (by omega)]
    exact ha6 k (by omega)
  have hb4 : ∀ k : Nat, K1 ≤ k → d (4 * (k + M) + 1) 4 = d (4 * k + 1) 4 := by
    intro k hk
    rw [col5_window_mod1 T0 hcol5 (k + M) (by omega),
        col5_window_mod1 T0 hcol5 k (by omega)]
    exact hb6 k (by omega)
  exact no_periodic_col4_window T0 K1 M hM hcol5 ha4 hb4

/-- **Right-Hand Drive Exclusion at Column 2 (`no_periodic_col2_drive`):**
Because `col1_window_even` teleports the even-step drive bits `d (2 * m) 2` across Column 1
to Column 0, if Column 1 matches the Period-2 `0101` Ether (`d t 1 = false` for `t ≥ T0`),
the even-step drive stream `d (2 * m) 2` on Column 2 can NEVER be periodic of any period `M > 0`. -/
theorem no_periodic_col2_drive (T0 M0 M : Nat) (hM : 0 < M)
    (hcol1 : ∀ t : Nat, T0 ≤ t → d t 1 = false)
    (hu2 : ∀ m : Nat, M0 ≤ m → d (2 * (m + M)) 2 = d (2 * m) 2) :
    False := by
  let M1 : Nat := M0 + T0
  have hu0 : ∀ m : Nat, M1 ≤ m → d (2 * (m + M)) 0 = d (2 * m) 0 := by
    intro m hm
    rw [col1_window_even T0 hcol1 (m + M) (by omega),
        col1_window_even T0 hcol1 m (by omega)]
    exact hu2 m (by omega)
  exact no_periodic_col0_window T0 M1 M hM hcol1 hu0

/-- **100%-Shield Left Pinning (`cell_left_false_of_true_column`):**
If `cell t x0 = true` and `cell (t + 1) x0 = true`, then `cell t x0 || cell t (x0 + 1) = true`,
so `cell_left_inversion` forces `cell t (x0 - 1) = xor true true = false`. -/
theorem cell_left_false_of_true_column (t : Nat) (x0 : Int)
    (hc0 : cell t x0 = true) (hc1 : cell (t + 1) x0 = true) :
    cell t (x0 - 1) = false := by
  rw [cell_left_inversion t x0, hc0, hc1]
  cases (cell t (x0 + 1)) <;> rfl

/-- **Unconditional Exclusion of Every All-`true` Column (`no_eventually_true_column`):**
No column `x0` in Rule 30 can ever remain `true` from any time `T0` onward, because
`cell_left_false_of_true_column` pins `cell t (x0 - 1) = false` for all `t ≥ T0`, making
both `x0 - 1` and `x0` periodic with period `1`, which `no_two_periodic_columns_any_periods` refutes. -/
theorem no_eventually_true_column (T0 : Nat) (x0 : Int)
    (htrue : ∀ t : Nat, T0 ≤ t → cell t x0 = true) :
    False := by
  have hp_left : ColPeriodic T0 1 (x0 - 1) := by
    intro t ht
    rw [cell_left_false_of_true_column (t + 1) x0 (htrue (t + 1) (by omega)) (htrue (t + 1 + 1) (by omega)),
        cell_left_false_of_true_column t x0 (htrue t ht) (htrue (t + 1) (by omega))]
  have hp_right : ColPeriodic T0 1 ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega, htrue (t + 1) (by omega), htrue t ht]
  exact no_two_periodic_columns_any_periods T0 T0 1 1 (x0 - 1) (by decide) (by decide) hp_left hp_right

/-- **Unconditional Exclusion of Every Anti-Ether Column (`no_anti_ether_column`):**
No column `x0` in Rule 30 can ever lock to the inverted Ether `d t x0 = !(E t x0)` from any `T0`
onward, because `cell t x0 = xor (d t x0) (E t x0) = xor (!(E t x0)) (E t x0) = true` for all `t ≥ T0`,
which `no_eventually_true_column` refutes. -/
theorem no_anti_ether_column (T0 : Nat) (x0 : Int)
    (hanti : ∀ t : Nat, T0 ≤ t → d t x0 = !(E t x0)) :
    False := by
  have htrue : ∀ t : Nat, T0 ≤ t → cell t x0 = true := by
    intro t ht
    rw [cell_of_d t x0, hanti t ht]
    cases (E t x0) <;> rfl
  exact no_eventually_true_column T0 x0 htrue

/-- **Single-Step Shield Law (`cell_left_of_true`):**
Whenever `cell t x0 = true`, the OR-gate `cell t x0 || cell t (x0 + 1)` saturates to `true`,
blocking the right neighbor `cell t (x0 + 1)` and forcing `cell t (x0 - 1) = !(cell (t + 1) x0)`. -/
theorem cell_left_of_true (t : Nat) (x0 : Int)
    (hc : cell t x0 = true) :
    cell t (x0 - 1) = !(cell (t + 1) x0) := by
  rw [cell_left_inversion t x0, hc]
  cases (cell (t + 1) x0) <;> cases (cell t (x0 + 1)) <;> rfl

/-- **All-`false` Column Mirror Law (`cell_mirror_of_false_column`):**
Whenever `cell t x0 = false` and `cell (t + 1) x0 = false`, `cell_left_inversion` teleports
the right neighbor straight across `x0` to the left neighbor: `cell t (x0 - 1) = cell t (x0 + 1)`. -/
theorem cell_mirror_of_false_column (t : Nat) (x0 : Int)
    (hc0 : cell t x0 = false) (hc1 : cell (t + 1) x0 = false) :
    cell t (x0 - 1) = cell t (x0 + 1) := by
  rw [cell_left_inversion t x0, hc0, hc1]
  cases (cell t (x0 + 1)) <;> rfl

/-- **No All-`false` Column Adjacent to a Periodic Right Column (`no_false_column_with_periodic_right`):**
If column `x0` is eventually `false` (`∀ t ≥ T0, cell t x0 = false`), its right neighbor `x0 + 1`
can never be eventually periodic of any period `P > 0`. -/
theorem no_false_column_with_periodic_right (T0 T1 P : Nat) (x0 : Int) (hP : 0 < P)
    (hfalse : ∀ t : Nat, T0 ≤ t → cell t x0 = false)
    (hper : ColPeriodic T1 P (x0 + 1)) :
    False := by
  have hp0 : ColPeriodic T0 1 x0 := by
    intro t ht
    rw [hfalse (t + 1) (by omega), hfalse t ht]
  exact no_two_periodic_columns_any_periods T0 T1 1 P x0 (by decide) hP hp0 hper

/-- **Period-2 Cascade Layer 1 (`period2_col_minus1_odd` at `x0 - 1`):**
If column `x0` alternates `false, true` (`cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true`
for `m ≥ M0`), then every odd step on `x0 - 1` is pinned to `true`:
`cell (2 * m + 1) (x0 - 1) = true`. -/
theorem period2_col_minus1_odd (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m + 1) (x0 - 1) = true := by
  rw [cell_left_of_true (2 * m + 1) x0 (hper2 m hm).2,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      (hper2 (m + 1) (by omega)).1]
  rfl

/-- **Period-2 Cascade Layer 2 (`period2_col_minus2_phases` at `x0 - 2`):**
At `x0 - 2`, both even and odd time steps are exact negations of the even-step stream
`u_m = cell (2 * m) (x0 - 1)`:
- `cell (2 * m) (x0 - 2) = !(cell (2 * m) (x0 - 1))`
- `cell (2 * m + 1) (x0 - 2) = !(cell (2 * m + 2) (x0 - 1))` -/
theorem period2_col_minus2_phases (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 2) = !(cell (2 * m) (x0 - 1)) ∧
    cell (2 * m + 1) (x0 - 2) = !(cell (2 * m + 2) (x0 - 1)) := by
  refine ⟨?_, ?_⟩
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (2 * m) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        period2_col_minus1_odd M0 x0 hper2 m hm,
        (hper2 m hm).1]
    cases (cell (2 * m) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_of_true (2 * m + 1) (x0 - 1) (period2_col_minus1_odd M0 x0 hper2 m hm),
        show 2 * m + 1 + 1 = 2 * m + 2 by omega]

/-- **Period-2 Cascade Layer 3: Excluded-Middle Pair Doubling (`period2_col_minus3_pair_doubling` at `x0 - 3`):**
At `x0 - 3`, the Law of Excluded Middle (`!(cell (2 * m) (x0 - 1)) || cell (2 * m) (x0 - 1) = true`)
saturates the OR-gate at even steps, while `cell (2 * m + 1) (x0 - 1) = true` saturates the OR-gate
at odd steps, forcing every pair `(2 * m, 2 * m + 1)` on column `x0 - 3` to be identically doubled:
`cell (2 * m) (x0 - 3) = cell (2 * m + 2) (x0 - 1)` and `cell (2 * m + 1) (x0 - 3) = cell (2 * m + 2) (x0 - 1)`. -/
theorem period2_col_minus3_pair_doubling (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 3) = cell (2 * m + 2) (x0 - 1) ∧
    cell (2 * m + 1) (x0 - 3) = cell (2 * m + 2) (x0 - 1) := by
  rcases period2_col_minus2_phases M0 x0 hper2 m hm with ⟨hm2_0, hm2_1⟩
  rcases period2_col_minus2_phases M0 x0 hper2 (m + 1) (by omega) with ⟨hm2_2, _⟩
  refine ⟨?_, ?_⟩
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (2 * m) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        hm2_1, hm2_0]
    cases (cell (2 * m + 2) (x0 - 1)) <;> cases (cell (2 * m) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (2 * m + 1) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        hm2_2,
        show 2 * (m + 1) = 2 * m + 2 by omega,
        period2_col_minus1_odd M0 x0 hper2 m hm]
    cases (cell (2 * m + 2) (x0 - 1)) <;> cases (cell (2 * m + 1) (x0 - 2)) <;> rfl

/-- **Period-2 Cascade Layer 4 (`period2_col_minus4_phases` at `x0 - 4`):**
At `x0 - 4`, the second Excluded-Middle identity (`cell (2 * m + 2) (x0 - 1) || !(cell (2 * m + 2) (x0 - 1)) = true`)
fires at `(2 * m + 1, x0 - 3)`, while `(2 * m, x0 - 3)` acts as a NOR gate on two consecutive
even-step bits, yielding:
- `cell (2 * m) (x0 - 4) = (!(cell (2 * m + 2) (x0 - 1)) && !(cell (2 * m) (x0 - 1)))`
- `cell (2 * m + 1) (x0 - 4) = !(cell (2 * m + 4) (x0 - 1))` -/
theorem period2_col_minus4_phases (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 4) = (!(cell (2 * m + 2) (x0 - 1)) && !(cell (2 * m) (x0 - 1))) ∧
    cell (2 * m + 1) (x0 - 4) = !(cell (2 * m + 4) (x0 - 1)) := by
  rcases period2_col_minus2_phases M0 x0 hper2 m hm with ⟨hm2_0, hm2_1⟩
  rcases period2_col_minus3_pair_doubling M0 x0 hper2 m hm with ⟨hm3_0, hm3_1⟩
  rcases period2_col_minus3_pair_doubling M0 x0 hper2 (m + 1) (by omega) with ⟨hm3_2, _⟩
  refine ⟨?_, ?_⟩
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (2 * m) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        hm3_1, hm3_0, hm2_0]
    cases (cell (2 * m + 2) (x0 - 1)) <;> cases (cell (2 * m) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (2 * m + 1) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        hm3_2,
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
        hm3_1, hm2_1]
    cases (cell (2 * m + 4) (x0 - 1)) <;> cases (cell (2 * m + 2) (x0 - 1)) <;> rfl

/-- **Universal Period-2 Excluded-Middle Doubling Cascade (`period2_excluded_middle_cascade`):**
Combines all four layers (`x0 - 1`, `x0 - 2`, `x0 - 3`, `x0 - 4`) to the left of any
Period-2 (`0101...`) column `x0`. -/
theorem period2_excluded_middle_cascade (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m + 1) (x0 - 1) = true ∧
    (cell (2 * m) (x0 - 2) = !(cell (2 * m) (x0 - 1)) ∧
     cell (2 * m + 1) (x0 - 2) = !(cell (2 * m + 2) (x0 - 1))) ∧
    (cell (2 * m) (x0 - 3) = cell (2 * m + 2) (x0 - 1) ∧
     cell (2 * m + 1) (x0 - 3) = cell (2 * m + 2) (x0 - 1)) ∧
    (cell (2 * m) (x0 - 4) = (!(cell (2 * m + 2) (x0 - 1)) && !(cell (2 * m) (x0 - 1))) ∧
     cell (2 * m + 1) (x0 - 4) = !(cell (2 * m + 4) (x0 - 1))) :=
  ⟨period2_col_minus1_odd M0 x0 hper2 m hm,
   period2_col_minus2_phases M0 x0 hper2 m hm,
   period2_col_minus3_pair_doubling M0 x0 hper2 m hm,
   period2_col_minus4_phases M0 x0 hper2 m hm⟩

/-- **Period-2 Cascade Layer 5 (`period2_col_minus5_phases` at `x0 - 5`):**
At `x0 - 5`, Boolean absorption `((!u1 && !u0) || u1) = (!u0 || u1)` governs the even step `2 * m`,
while the quadratic self-annihilation identity `xor (A && !B) (A || B) = B` (with
`A = !(cell (2 * m + 4) (x0 - 1))` and `B = cell (2 * m + 2) (x0 - 1)`) annihilates `u_{m+2}`
at the odd step `2 * m + 1`, yielding:
- `cell (2 * m) (x0 - 5) = xor (cell (2 * m + 4) (x0 - 1)) (!(cell (2 * m + 2) (x0 - 1)) && cell (2 * m) (x0 - 1))`
- `cell (2 * m + 1) (x0 - 5) = cell (2 * m + 2) (x0 - 1)` -/
theorem period2_col_minus5_phases (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 5) =
      xor (cell (2 * m + 4) (x0 - 1)) (!(cell (2 * m + 2) (x0 - 1)) && cell (2 * m) (x0 - 1)) ∧
    cell (2 * m + 1) (x0 - 5) = cell (2 * m + 2) (x0 - 1) := by
  rcases period2_col_minus3_pair_doubling M0 x0 hper2 m hm with ⟨hm3_0, hm3_1⟩
  rcases period2_col_minus4_phases M0 x0 hper2 m hm with ⟨hm4_0, hm4_1⟩
  rcases period2_col_minus4_phases M0 x0 hper2 (m + 1) (by omega) with ⟨hm4_2, _⟩
  refine ⟨?_, ?_⟩
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (2 * m) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        hm4_1, hm4_0, hm3_0]
    cases (cell (2 * m + 4) (x0 - 1)) <;> cases (cell (2 * m + 2) (x0 - 1)) <;>
    cases (cell (2 * m) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (2 * m + 1) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        hm4_2,
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega,
        hm4_1, hm3_1]
    cases (cell (2 * m + 4) (x0 - 1)) <;> cases (cell (2 * m + 2) (x0 - 1)) <;> rfl

/-- **Cross-Column Synchronization (`period2_col_minus5_sync`):**
The odd-step phase on column `x0 - 5` is identically synchronized with the doubled pair on
column `x0 - 3` (`cell (2 * m + 1) (x0 - 5) = cell (2 * m + 1) (x0 - 3) = cell (2 * m) (x0 - 3)`). -/
theorem period2_col_minus5_sync (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m + 1) (x0 - 5) = cell (2 * m + 1) (x0 - 3) ∧
    cell (2 * m + 1) (x0 - 5) = cell (2 * m) (x0 - 3) := by
  rcases period2_col_minus3_pair_doubling M0 x0 hper2 m hm with ⟨hm3_0, hm3_1⟩
  rcases period2_col_minus5_phases M0 x0 hper2 m hm with ⟨_, hm5_1⟩
  exact ⟨hm5_1.trans hm3_1.symm, hm5_1.trans hm3_0.symm⟩

/-- **Period-2 Cascade Layer 6 (`period2_col_minus6_phases` at `x0 - 6`):**
At `x0 - 6`, the even step reduces to the NAND-OR gate `!(u2 && (u1 || u0))`, while the odd step
strips the quadratic gate via `xor (A && B) (A || B) = xor A B` into a pure 3-tap negated linear XOR:
- `cell (2 * m) (x0 - 6) = !(cell (2 * m + 4) (x0 - 1) && (cell (2 * m + 2) (x0 - 1) || cell (2 * m) (x0 - 1)))`
- `cell (2 * m + 1) (x0 - 6) = !(xor (xor (cell (2 * m + 6) (x0 - 1)) (cell (2 * m + 4) (x0 - 1))) (cell (2 * m + 2) (x0 - 1)))` -/
theorem period2_col_minus6_phases (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 6) =
      !(cell (2 * m + 4) (x0 - 1) && (cell (2 * m + 2) (x0 - 1) || cell (2 * m) (x0 - 1))) ∧
    cell (2 * m + 1) (x0 - 6) =
      !(xor (xor (cell (2 * m + 6) (x0 - 1)) (cell (2 * m + 4) (x0 - 1))) (cell (2 * m + 2) (x0 - 1))) := by
  rcases period2_col_minus4_phases M0 x0 hper2 m hm with ⟨hm4_0, hm4_1⟩
  rcases period2_col_minus5_phases M0 x0 hper2 m hm with ⟨hm5_0, hm5_1⟩
  rcases period2_col_minus5_phases M0 x0 hper2 (m + 1) (by omega) with ⟨hm5_2, _⟩
  refine ⟨?_, ?_⟩
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (2 * m) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        hm5_1, hm5_0, hm4_0]
    cases (cell (2 * m + 4) (x0 - 1)) <;> cases (cell (2 * m + 2) (x0 - 1)) <;>
    cases (cell (2 * m) (x0 - 1)) <;> rfl
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (2 * m + 1) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        hm5_2,
        show 2 * (m + 1) + 4 = 2 * m + 6 by omega,
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega,
        hm5_1, hm4_1]
    cases (cell (2 * m + 6) (x0 - 1)) <;> cases (cell (2 * m + 4) (x0 - 1)) <;>
    cases (cell (2 * m + 2) (x0 - 1)) <;> rfl

/-- **Period-2 Cascade Layer 7 (`period2_col_minus7_phases` at `x0 - 7`):**
At one full 7-column torus period left of `x0` (`x0 - 7`), `cell_left_inversion` at `x0 - 6`
reduces:
- the even step `2 * m` to the 3-tap linear parity `u_{m+3} ^^ u_{m+2} ^^ u_{m+1}` XORed with
  the 1/8 cubic `101` gate `u_{m+2} && !u_{m+1} && u_m`:
  `cell (2 * m) (x0 - 7) = xor (xor (xor (cell (2 * m + 6) (x0 - 1)) (cell (2 * m + 4) (x0 - 1))) (cell (2 * m + 2) (x0 - 1))) (cell (2 * m + 4) (x0 - 1) && !(cell (2 * m + 2) (x0 - 1)) && cell (2 * m) (x0 - 1))`
- the odd step `2 * m + 1` to the 5/8 Dalí protrusion/recess shield `u_{m+3} || (u_{m+2} && !u_{m+1})`:
  `cell (2 * m + 1) (x0 - 7) = (cell (2 * m + 6) (x0 - 1) || (cell (2 * m + 4) (x0 - 1) && !(cell (2 * m + 2) (x0 - 1))))` -/
theorem period2_col_minus7_phases (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 7) =
      xor (xor (xor (cell (2 * m + 6) (x0 - 1)) (cell (2 * m + 4) (x0 - 1))) (cell (2 * m + 2) (x0 - 1)))
          (cell (2 * m + 4) (x0 - 1) && !(cell (2 * m + 2) (x0 - 1)) && cell (2 * m) (x0 - 1)) ∧
    cell (2 * m + 1) (x0 - 7) =
      (cell (2 * m + 6) (x0 - 1) || (cell (2 * m + 4) (x0 - 1) && !(cell (2 * m + 2) (x0 - 1)))) := by
  rcases period2_col_minus5_phases M0 x0 hper2 m hm with ⟨hm5_0, hm5_1⟩
  rcases period2_col_minus6_phases M0 x0 hper2 m hm with ⟨hm6_0, hm6_1⟩
  rcases period2_col_minus6_phases M0 x0 hper2 (m + 1) (by omega) with ⟨hm6_2, _⟩
  refine ⟨?_, ?_⟩
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (2 * m) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        hm6_1, hm6_0, hm5_0]
    cases (cell (2 * m + 6) (x0 - 1)) <;> cases (cell (2 * m + 4) (x0 - 1)) <;>
    cases (cell (2 * m + 2) (x0 - 1)) <;> cases (cell (2 * m) (x0 - 1)) <;> rfl
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (2 * m + 1) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        hm6_2,
        show 2 * (m + 1) + 4 = 2 * m + 6 by omega,
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega,
        hm6_1, hm5_1]
    cases (cell (2 * m + 6) (x0 - 1)) <;> cases (cell (2 * m + 4) (x0 - 1)) <;>
    cases (cell (2 * m + 2) (x0 - 1)) <;> rfl

/-- **Spontaneous 7×4 Torus Emergence (`period2_col_minus7_torus_emergence`):**
For any `m ≥ M0` and any chirality bit `c : Bool`, if four consecutive even-step bits on `x0 - 1`
alternate (`(u_m, u_{m+1}, u_{m+2}, u_{m+3}) = (c, !c, c, !c)`), then:
1. Column `x0 - 3` forms the doubled Period-4 (`0011` / `1100`) block `(!c, !c, c, c)`:
   `cell (2 * m) (x0 - 3) = !c ∧ cell (2 * m + 1) (x0 - 3) = !c ∧ cell (2 * m + 2) (x0 - 3) = c ∧ cell (2 * m + 3) (x0 - 3) = c`
2. Column `x0 - 7` (one full 7-column torus period left of `x0`) annihilates the `101` cubic gate
   against the 3-tap linear parity (`c ^^ c = false`) and saturates the odd step (`!c || c = true`),
   reproducing the exact Period-2 (`0101`) phase profile of `x0`:
   `cell (2 * m) (x0 - 7) = false ∧ cell (2 * m + 1) (x0 - 7) = true`. -/
theorem period2_col_minus7_torus_emergence (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) (c : Bool)
    (hu0 : cell (2 * m) (x0 - 1) = c)
    (hu1 : cell (2 * m + 2) (x0 - 1) = !c)
    (hu2 : cell (2 * m + 4) (x0 - 1) = c)
    (hu3 : cell (2 * m + 6) (x0 - 1) = !c) :
    (cell (2 * m) (x0 - 3) = !c ∧
     cell (2 * m + 1) (x0 - 3) = !c ∧
     cell (2 * m + 2) (x0 - 3) = c ∧
     cell (2 * m + 3) (x0 - 3) = c) ∧
    (cell (2 * m) (x0 - 7) = false ∧
     cell (2 * m + 1) (x0 - 7) = true) := by
  rcases period2_col_minus3_pair_doubling M0 x0 hper2 m hm with ⟨hm3_0, hm3_1⟩
  rcases period2_col_minus3_pair_doubling M0 x0 hper2 (m + 1) (by omega) with ⟨hm3_2, hm3_3⟩
  rcases period2_col_minus7_phases M0 x0 hper2 m hm with ⟨hm7_0, hm7_1⟩
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega] at hm3_2
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at hm3_3
  refine ⟨⟨hm3_0.trans hu1, hm3_1.trans hu1, hm3_2.trans hu2, hm3_3.trans hu2⟩, ?_, ?_⟩
  · rw [hm7_0, hu0, hu1, hu2, hu3]
    cases c <;> rfl
  · rw [hm7_1, hu1, hu2, hu3]
    cases c <;> rfl

/-- **Universal Period-2 Window Exclusion (`no_periodic_universal_period2_window`):**
For ANY column `x0 : Int` (including the center column `x0 = 0`), if `x0` settles into the
Period-2 `0101...` alternation (`∀ m ≥ M0, cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true`),
then the even-step window stream `u_m = cell (2 * m) (x0 - 1)` on its left neighbor `x0 - 1`
can NEVER be eventually periodic with any period `M > 0`. -/
theorem no_periodic_universal_period2_window (M0 M1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (hu : ∀ m : Nat, M1 ≤ m → cell (2 * (m + M)) (x0 - 1) = cell (2 * m) (x0 - 1)) :
    False := by
  let T : Nat := 2 * (M0 + M1) + 2
  have hp_left : ColPeriodic T (2 * M) (x0 - 1) := by
    intro t ht
    let m := t / 2
    have hm_div : t = 2 * m ∨ t = 2 * m + 1 := by omega
    rcases hm_div with ht0 | ht1
    · rw [ht0, show 2 * m + 2 * M = 2 * (m + M) by omega]
      exact hu m (by omega)
    · rw [ht1, show (2 * m + 1) + 2 * M = 2 * (m + M) + 1 by omega,
          period2_col_minus1_odd M0 x0 hper2 (m + M) (by omega),
          period2_col_minus1_odd M0 x0 hper2 m (by omega)]
  have hp_right : ColPeriodic T 2 ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    let m := t / 2
    have hm_div : t = 2 * m ∨ t = 2 * m + 1 := by omega
    rcases hm_div with ht0 | ht1
    · rw [ht0, show 2 * m + 2 = 2 * (m + 1) by omega,
          (hper2 (m + 1) (by omega)).1, (hper2 m (by omega)).1]
    · rw [ht1, show (2 * m + 1) + 2 = 2 * (m + 1) + 1 by omega,
          (hper2 (m + 1) (by omega)).2, (hper2 m (by omega)).2]
  exact no_two_periodic_columns_any_periods T T (2 * M) 2 (x0 - 1) (by omega) (by decide) hp_left hp_right

/-- **Exact Right-to-Left Window Inversion (`period2_window_eq_not_right_drive`):**
For ANY column `x0 : Int` in the Period-2 `0101...` state (`∀ m ≥ M0, cell (2 * m) x0 = false ∧
cell (2 * m + 1) x0 = true`), the even-step window bit `u_m = cell (2 * m) (x0 - 1)` on its left
neighbor is the exact logical negation of the even-step drive bit `cell (2 * m) (x0 + 1)` on its
right neighbor. -/
theorem period2_window_eq_not_right_drive (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 1) = !(cell (2 * m) (x0 + 1)) := by
  rw [cell_left_inversion (2 * m) x0, (hper2 m hm).1, (hper2 m hm).2]
  cases (cell (2 * m) (x0 + 1)) <;> rfl

/-- **Universal Period-2 Right-Hand Drive Exclusion (`no_periodic_universal_period2_right_drive`):**
For ANY column `x0 : Int` in the Period-2 `0101...` state, the even-step drive stream
`v_m = cell (2 * m) (x0 + 1)` on its right neighbor `x0 + 1` can NEVER be eventually periodic
with any period `M > 0`. -/
theorem no_periodic_universal_period2_right_drive (M0 M1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (hv : ∀ m : Nat, M1 ≤ m → cell (2 * (m + M)) (x0 + 1) = cell (2 * m) (x0 + 1)) :
    False := by
  apply no_periodic_universal_period2_window M0 (M0 + M1) M x0 hM hper2
  intro m hm
  rw [period2_window_eq_not_right_drive M0 x0 hper2 (m + M) (by omega),
      period2_window_eq_not_right_drive M0 x0 hper2 m (by omega),
      hv m (by omega)]

/-- **Period-2 Cascade Layer 8 (`period2_col_minus8_window_reproduction` at `x0 - 8`):**
If 5 consecutive even-step bits on `x0 - 1` alternate (`(u_m, u_{m+1}, u_{m+2}, u_{m+3}, u_{m+4}) =
(c, !c, c, !c, c)`), then Column `x0 - 8` (one full 7-column torus period left of `x0 - 1`)
reproduces both the even window bit `c` and the odd shield bit `true` of Column `x0 - 1` with
zero phase shift:
`cell (2 * m) (x0 - 8) = c ∧ cell (2 * m + 1) (x0 - 8) = true`. -/
theorem period2_col_minus8_window_reproduction (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) (c : Bool)
    (hu0 : cell (2 * m) (x0 - 1) = c)
    (hu1 : cell (2 * m + 2) (x0 - 1) = !c)
    (hu2 : cell (2 * m + 4) (x0 - 1) = c)
    (hu3 : cell (2 * m + 6) (x0 - 1) = !c)
    (hu4 : cell (2 * m + 8) (x0 - 1) = c) :
    cell (2 * m) (x0 - 8) = c ∧
    cell (2 * m + 1) (x0 - 8) = true := by
  rcases period2_col_minus6_phases M0 x0 hper2 m hm with ⟨hm6_0, _⟩
  rcases period2_col_minus7_torus_emergence M0 x0 hper2 m hm c hu0 hu1 hu2 hu3 with
    ⟨_, hm7_0, hm7_1⟩
  have hu1' : cell (2 * (m + 1)) (x0 - 1) = !c := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]; exact hu1
  have hu2' : cell (2 * (m + 1) + 2) (x0 - 1) = !(!c) := by
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, Bool.not_not]; exact hu2
  have hu3' : cell (2 * (m + 1) + 4) (x0 - 1) = !c := by
    rw [show 2 * (m + 1) + 4 = 2 * m + 6 by omega]; exact hu3
  have hu4' : cell (2 * (m + 1) + 6) (x0 - 1) = !(!c) := by
    rw [show 2 * (m + 1) + 6 = 2 * m + 8 by omega, Bool.not_not]; exact hu4
  rcases period2_col_minus7_torus_emergence M0 x0 hper2 (m + 1) (by omega) (!c) hu1' hu2' hu3' hu4' with
    ⟨_, hm7_2, _⟩
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at hm7_2
  refine ⟨?_, ?_⟩
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (2 * m) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        hm7_1, hm7_0, hm6_0, hu0, hu1, hu2]
    cases c <;> rfl
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_of_true (2 * m + 1) (x0 - 7) hm7_1,
        hm7_2]
    rfl

/-- **Unconditional Exclusion of Constant Window Streams (`no_constant_universal_period2_window`):**
For ANY Period-2 (`0101...`) column `x0 : Int`, the even-step window stream `u_m = cell (2 * m) (x0 - 1)`
can NEVER settle to a constant bit `c : Bool`. -/
theorem no_constant_universal_period2_window (M0 M1 : Nat) (x0 : Int) (c : Bool)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (hu : ∀ m : Nat, M1 ≤ m → cell (2 * m) (x0 - 1) = c) :
    False := by
  apply no_periodic_universal_period2_window M0 M1 1 x0 (by decide) hper2
  intro m hm
  rw [hu (m + 1) (by omega), hu m hm]

/-- **Unconditional Exclusion of Alternating Window Streams (`no_alternating_universal_period2_window`):**
For ANY Period-2 (`0101...`) column `x0 : Int`, the even-step window stream `u_m = cell (2 * m) (x0 - 1)`
can NEVER settle to an alternating `(c, !c, c, !c, ...)` stream (`M = 2`), ruling out the
spontaneous `7 × 4` torus attractor globally by left light-cone collision. -/
theorem no_alternating_universal_period2_window (M0 M1 : Nat) (x0 : Int) (c : Bool)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (hu_even : ∀ k : Nat, M1 ≤ k → cell (4 * k) (x0 - 1) = c)
    (hu_odd : ∀ k : Nat, M1 ≤ k → cell (4 * k + 2) (x0 - 1) = !c) :
    False := by
  apply no_periodic_universal_period2_window M0 (2 * M1) 2 x0 (by decide) hper2
  intro m hm
  let k := m / 2
  have hm_div : m = 2 * k ∨ m = 2 * k + 1 := by omega
  rcases hm_div with hm0 | hm1
  · rw [hm0,
        show 2 * (2 * k + 2) = 4 * (k + 1) by omega,
        show 2 * (2 * k) = 4 * k by omega,
        hu_even (k + 1) (by omega),
        hu_even k (by omega)]
  · rw [hm1,
        show 2 * (2 * k + 1 + 2) = 4 * (k + 1) + 2 by omega,
        show 2 * (2 * k + 1) = 4 * k + 2 by omega,
        hu_odd (k + 1) (by omega),
        hu_odd k (by omega)]

/-- **Combined Exclusion of Constant & Alternating Window Streams (`no_constant_or_alternating_universal_period2_window`):**
Packages `no_constant_universal_period2_window` (`M = 1`) and `no_alternating_universal_period2_window` (`M = 2`)
for any Period-2 (`0101...`) column `x0 : Int`. -/
theorem no_constant_or_alternating_universal_period2_window (M0 M1 : Nat) (x0 : Int) (c : Bool)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true) :
    (¬ ∀ m : Nat, M1 ≤ m → cell (2 * m) (x0 - 1) = c) ∧
    (¬ ((∀ k : Nat, M1 ≤ k → cell (4 * k) (x0 - 1) = c) ∧
        (∀ k : Nat, M1 ≤ k → cell (4 * k + 2) (x0 - 1) = !c))) :=
  ⟨no_constant_universal_period2_window M0 M1 x0 c hper2,
   fun ⟨h_ev, h_od⟩ => no_alternating_universal_period2_window M0 M1 x0 c hper2 h_ev h_od⟩

/-! ### 5.8 Position-Independent Period-4 (`0011`) Cascade (`x0 -> x0 - 4`) & Window/Drive Exclusions -/

/-- **Universal Period-4 Cascade Layer 1 (`period4_col_minus1_phases` at `x0 - 1`):**
For ANY column `x0 : Int` (including the center column `x0 = 0`) that settles into the Period-4
`0011` pattern (`∀ k ≥ K0, cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true`), the left neighbor `x0 - 1` satisfies:
- `cell (4 * k) (x0 - 1) = cell (4 * k) (x0 + 1)` (mirror of `x0 + 1` at `4 * k`)
- `cell (4 * k + 1) (x0 - 1) = !(cell (4 * k + 1) (x0 + 1))` (inverted mirror of `x0 + 1` at `4 * k + 1`)
- `cell (4 * k + 2) (x0 - 1) = false` (unconditional shield at `4 * k + 2`)
- `cell (4 * k + 3) (x0 - 1) = true` (unconditional shield at `4 * k + 3`). -/
theorem period4_col_minus1_phases (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 1) = cell (4 * k) (x0 + 1) ∧
    cell (4 * k + 1) (x0 - 1) = !(cell (4 * k + 1) (x0 + 1)) ∧
    cell (4 * k + 2) (x0 - 1) = false ∧
    cell (4 * k + 3) (x0 - 1) = true := by
  rcases hper4 k hk with ⟨h0, h1, h2, h3⟩
  rcases hper4 (k + 1) (by omega) with ⟨h4, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cell_mirror_of_false_column (4 * k) x0 h0 h1
  · rw [cell_left_inversion (4 * k + 1) x0,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h2, h1]
    cases (cell (4 * k + 1) (x0 + 1)) <;> rfl
  · rw [cell_left_of_true (4 * k + 2) x0 h2,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h3]
    rfl
  · rw [cell_left_of_true (4 * k + 3) x0 h3,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega, h4]
    rfl

/-- **Universal Period-4 Cascade Layer 2 (`period4_col_minus2_phases` at `x0 - 2`):**
In terms of the 2-bit window stream `A_k = cell (4 * k) (x0 - 1)` and `B_k = cell (4 * k + 1) (x0 - 1)`,
Column `x0 - 2` is purely linear in `(A_k, B_k, A_{k+1})` with an unconditional `false` at `4 * k + 2`:
- `cell (4 * k) (x0 - 2) = xor (cell (4 * k + 1) (x0 - 1)) (cell (4 * k) (x0 - 1))`
- `cell (4 * k + 1) (x0 - 2) = cell (4 * k + 1) (x0 - 1)`
- `cell (4 * k + 2) (x0 - 2) = false`
- `cell (4 * k + 3) (x0 - 2) = !(cell (4 * k + 4) (x0 - 1))`. -/
theorem period4_col_minus2_phases (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 2) = xor (cell (4 * k + 1) (x0 - 1)) (cell (4 * k) (x0 - 1)) ∧
    cell (4 * k + 1) (x0 - 2) = cell (4 * k + 1) (x0 - 1) ∧
    cell (4 * k + 2) (x0 - 2) = false ∧
    cell (4 * k + 3) (x0 - 2) = !(cell (4 * k + 4) (x0 - 1)) := by
  rcases hper4 k hk with ⟨h0, h1, h2, h3⟩
  rcases period4_col_minus1_phases K0 x0 hper4 k hk with ⟨_, _, hm1_2, hm1_3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega, h0]
    cases (cell (4 * k + 1) (x0 - 1)) <;> cases (cell (4 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, hm1_2, h1]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, hm1_3, hm1_2, h2]
    rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, hm1_3, h3]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl

/-- **Universal Period-4 Cascade Layer 3 (`period4_col_minus3_phases` at `x0 - 3`):**
At `x0 - 3`, the phase `4 * k` forms the quadratic protrusion/recess gate `A_k && !B_k`, while
phases `4 * k + 1`, `4 * k + 2`, and `4 * k + 3` are affine in `(B_k, A_{k+1}, B_{k+1})`:
- `cell (4 * k) (x0 - 3) = (cell (4 * k) (x0 - 1) && !(cell (4 * k + 1) (x0 - 1)))`
- `cell (4 * k + 1) (x0 - 3) = cell (4 * k + 1) (x0 - 1)`
- `cell (4 * k + 2) (x0 - 3) = !(cell (4 * k + 4) (x0 - 1))`
- `cell (4 * k + 3) (x0 - 3) = !(xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 4) (x0 - 1)))`. -/
theorem period4_col_minus3_phases (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 3) = (cell (4 * k) (x0 - 1) && !(cell (4 * k + 1) (x0 - 1))) ∧
    cell (4 * k + 1) (x0 - 3) = cell (4 * k + 1) (x0 - 1) ∧
    cell (4 * k + 2) (x0 - 3) = !(cell (4 * k + 4) (x0 - 1)) ∧
    cell (4 * k + 3) (x0 - 3) = !(xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 4) (x0 - 1))) := by
  rcases period4_col_minus1_phases K0 x0 hper4 k hk with ⟨_, _, hm1_2, hm1_3⟩
  rcases period4_col_minus2_phases K0 x0 hper4 k hk with ⟨hm2_0, hm2_1, hm2_2, hm2_3⟩
  rcases period4_col_minus2_phases K0 x0 hper4 (k + 1) (by omega) with ⟨hm2_4, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        hm2_1, hm2_0]
    cases (cell (4 * k) (x0 - 1)) <;> cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, hm2_2, hm2_1]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, hm2_3, hm2_2, hm1_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
        hm2_4,
        show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
        show 4 * (k + 1) = 4 * k + 4 by omega,
        hm2_3, hm1_3]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl

/-- **Universal Period-4 Cascade Layer 4 (`period4_col_minus4_phases` at `x0 - 4`):**
At `x0 - 4`, every quadratic term from `x0 - 3` self-annihilates:
- At `4 * k`, `(A_k && !B_k) || (xor B_k A_k) = xor B_k A_k`, leaving `cell (4 * k) (x0 - 4) = A_k`.
- At `4 * k + 1`, `cell (4 * k + 1) (x0 - 4) = !(xor A_{k+1} B_k)`.
- At `4 * k + 2`, `cell (4 * k + 2) (x0 - 4) = B_{k+1}`.
- At `4 * k + 3`, `(!(xor B_{k+1} A_{k+1})) || !A_{k+1} = !(A_{k+1} && !B_{k+1})`, which XORs with
  `A_{k+1} && !B_{k+1}` to yield `cell (4 * k + 3) (x0 - 4) = true` UNCONDITIONALLY! -/
theorem period4_col_minus4_phases (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 4) = cell (4 * k) (x0 - 1) ∧
    cell (4 * k + 1) (x0 - 4) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 1) (x0 - 1))) ∧
    cell (4 * k + 2) (x0 - 4) = cell (4 * k + 5) (x0 - 1) ∧
    cell (4 * k + 3) (x0 - 4) = true := by
  rcases period4_col_minus2_phases K0 x0 hper4 k hk with ⟨hm2_0, hm2_1, hm2_2, hm2_3⟩
  rcases period4_col_minus3_phases K0 x0 hper4 k hk with ⟨hm3_0, hm3_1, hm3_2, hm3_3⟩
  rcases period4_col_minus3_phases K0 x0 hper4 (k + 1) (by omega) with ⟨hm3_4, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        hm3_1, hm3_0, hm2_0]
    cases (cell (4 * k) (x0 - 1)) <;> cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega,
        hm3_2, hm3_1, hm2_1]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega,
        hm3_3, hm3_2, hm2_2]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
        hm3_4,
        show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
        show 4 * (k + 1) = 4 * k + 4 by omega,
        hm3_3, hm2_3]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl

/-- **Universal Period-4 Window Exclusion (`no_periodic_universal_period4_window`):**
For ANY column `x0 : Int` (including `x0 = 0`) that settles into the Period-4 `0011` pattern,
its 2-bit left-neighbor window stream `(cell (4 * k) (x0 - 1), cell (4 * k + 1) (x0 - 1))`
can NEVER be eventually periodic with any period `M > 0`. -/
theorem no_periodic_universal_period4_window (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (ha : ∀ k : Nat, K1 ≤ k → cell (4 * (k + M)) (x0 - 1) = cell (4 * k) (x0 - 1))
    (hb : ∀ k : Nat, K1 ≤ k → cell (4 * (k + M) + 1) (x0 - 1) = cell (4 * k + 1) (x0 - 1)) :
    False := by
  let T : Nat := 4 * (K0 + K1) + 4
  have hp_left : ColPeriodic T (4 * M) (x0 - 1) := by
    intro t ht
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    rcases hk_div with ht0 | ht1 | ht2 | ht3
    · rw [ht0, show 4 * k + 4 * M = 4 * (k + M) by omega]
      exact ha k (by omega)
    · rw [ht1, show 4 * k + 1 + 4 * M = 4 * (k + M) + 1 by omega]
      exact hb k (by omega)
    · rw [ht2, show 4 * k + 2 + 4 * M = 4 * (k + M) + 2 by omega,
          (period4_col_minus1_phases K0 x0 hper4 (k + M) (by omega)).2.2.1,
          (period4_col_minus1_phases K0 x0 hper4 k (by omega)).2.2.1]
    · rw [ht3, show 4 * k + 3 + 4 * M = 4 * (k + M) + 3 by omega,
          (period4_col_minus1_phases K0 x0 hper4 (k + M) (by omega)).2.2.2,
          (period4_col_minus1_phases K0 x0 hper4 k (by omega)).2.2.2]
  have hp_right : ColPeriodic T 4 ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    rcases hk_div with ht0 | ht1 | ht2 | ht3
    · rw [ht0, show 4 * k + 4 = 4 * (k + 1) by omega,
          (hper4 (k + 1) (by omega)).1, (hper4 k (by omega)).1]
    · rw [ht1, show 4 * k + 1 + 4 = 4 * (k + 1) + 1 by omega,
          (hper4 (k + 1) (by omega)).2.1, (hper4 k (by omega)).2.1]
    · rw [ht2, show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by omega,
          (hper4 (k + 1) (by omega)).2.2.1, (hper4 k (by omega)).2.2.1]
    · rw [ht3, show 4 * k + 3 + 4 = 4 * (k + 1) + 3 by omega,
          (hper4 (k + 1) (by omega)).2.2.2, (hper4 k (by omega)).2.2.2]
  exact no_two_periodic_columns_any_periods T T (4 * M) 4 (x0 - 1) (by omega) (by decide) hp_left hp_right

/-- **Universal Period-4 Right-Hand Drive Exclusion (`no_periodic_universal_period4_right_drive`):**
For ANY column `x0 : Int` in the Period-4 `0011` state, the 2-bit right-neighbor drive stream
`(cell (4 * k) (x0 + 1), cell (4 * k + 1) (x0 + 1))` can NEVER be eventually periodic with any
period `M > 0`. -/
theorem no_periodic_universal_period4_right_drive (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (hva : ∀ k : Nat, K1 ≤ k → cell (4 * (k + M)) (x0 + 1) = cell (4 * k) (x0 + 1))
    (hvb : ∀ k : Nat, K1 ≤ k → cell (4 * (k + M) + 1) (x0 + 1) = cell (4 * k + 1) (x0 + 1)) :
    False := by
  apply no_periodic_universal_period4_window K0 (K0 + K1) M x0 hM hper4
  · intro k hk
    rw [(period4_col_minus1_phases K0 x0 hper4 (k + M) (by omega)).1,
        (period4_col_minus1_phases K0 x0 hper4 k (by omega)).1,
        hva k (by omega)]
  · intro k hk
    rw [(period4_col_minus1_phases K0 x0 hper4 (k + M) (by omega)).2.1,
        (period4_col_minus1_phases K0 x0 hper4 k (by omega)).2.1,
        hvb k (by omega)]

/-- **Universal Period-4 Cascade Layer 5 (`period4_col_minus5_phases` at `x0 - 5`):**
At `x0 - 5`, the protrusion/recess gate `A_{k+1} && !B_{k+1}` re-emerges at phase `4 * k + 2`
(shifted diagonally from `(4 * (k + 1), x0 - 3)`):
- `cell (4 * k) (x0 - 5) = !(xor (xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 1) (x0 - 1))) (cell (4 * k) (x0 - 1)))`
- `cell (4 * k + 1) (x0 - 5) = !(xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 1) (x0 - 1))))`
- `cell (4 * k + 2) (x0 - 5) = (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 5) (x0 - 1)))`
- `cell (4 * k + 3) (x0 - 5) = !(cell (4 * k + 4) (x0 - 1))`. -/
theorem period4_col_minus5_phases (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 5) =
      !(xor (xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 1) (x0 - 1))) (cell (4 * k) (x0 - 1))) ∧
    cell (4 * k + 1) (x0 - 5) =
      !(xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 1) (x0 - 1)))) ∧
    cell (4 * k + 2) (x0 - 5) =
      (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 5) (x0 - 1))) ∧
    cell (4 * k + 3) (x0 - 5) = !(cell (4 * k + 4) (x0 - 1)) := by
  rcases period4_col_minus3_phases K0 x0 hper4 k hk with ⟨hm3_0, hm3_1, hm3_2, hm3_3⟩
  rcases period4_col_minus4_phases K0 x0 hper4 k hk with ⟨hm4_0, hm4_1, hm4_2, hm4_3⟩
  rcases period4_col_minus4_phases K0 x0 hper4 (k + 1) (by omega) with ⟨hm4_4, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        hm4_1, hm4_0, hm3_0]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 1) (x0 - 1)) <;>
    cases (cell (4 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega,
        hm4_2, hm4_1, hm3_1]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;>
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega,
        hm4_3, hm4_2, hm3_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
        hm4_4,
        show 4 * (k + 1) = 4 * k + 4 by omega,
        hm4_3, hm3_3]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl

/-- **Position-Independent 45° Dalí Diagonal Shift (`universal_period4_dali_diagonal_shift`):**
For ANY Period-4 (`0011`) column `x0 : Int`, the protrusion/recess gate `A_{k+1} && !B_{k+1}`
at `(4 * (k + 1), x0 - 3)` shifts along the 45° spacetime diagonal `(-2t, -2x)` to `(4 * k + 2, x0 - 5)`. -/
theorem universal_period4_dali_diagonal_shift (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k + 2) (x0 - 5) = cell (4 * (k + 1)) (x0 - 3) := by
  have hm5 := (period4_col_minus5_phases K0 x0 hper4 k hk).2.2.1
  have hm3 := (period4_col_minus3_phases K0 x0 hper4 (k + 1) (by omega)).1
  rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at hm3
  exact hm5.trans hm3.symm

/-- **Universal Period-4 Cascade Layer 6 (`period4_col_minus6_phases` at `x0 - 6`):**
Because `period4_col_minus4_phases` proves `cell (4 * k + 3) (x0 - 4) = true` unconditionally,
stepping to Layer 6 (`x0 - 6`) makes the OR-gate at phase `4 * k + 3` evaluate to `true`
unconditionally (`cell (4 * k + 3) (x0 - 5) || true = true`), annihilating `cell (4 * k + 3) (x0 - 5)`
and producing a pure 3-tap linear parity `xor (xor A_{k+2} B_{k+1}) A_{k+1}` at `4 * k + 3`:
- `cell (4 * k) (x0 - 6) = xor (xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 1) (x0 - 1)))) (!(cell (4 * k) (x0 - 1)) && xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 1) (x0 - 1)))`
- `cell (4 * k + 1) (x0 - 6) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 5) (x0 - 1)) && cell (4 * k + 1) (x0 - 1))`
- `cell (4 * k + 2) (x0 - 6) = (cell (4 * k + 4) (x0 - 1) || !(cell (4 * k + 5) (x0 - 1)))`
- `cell (4 * k + 3) (x0 - 6) = xor (xor (cell (4 * k + 8) (x0 - 1)) (cell (4 * k + 5) (x0 - 1))) (cell (4 * k + 4) (x0 - 1))`. -/
theorem period4_col_minus6_phases (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 6) =
      xor (xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 1) (x0 - 1))))
          (!(cell (4 * k) (x0 - 1)) && xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 1) (x0 - 1))) ∧
    cell (4 * k + 1) (x0 - 6) =
      !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 5) (x0 - 1)) && cell (4 * k + 1) (x0 - 1)) ∧
    cell (4 * k + 2) (x0 - 6) =
      (cell (4 * k + 4) (x0 - 1) || !(cell (4 * k + 5) (x0 - 1))) ∧
    cell (4 * k + 3) (x0 - 6) =
      xor (xor (cell (4 * k + 8) (x0 - 1)) (cell (4 * k + 5) (x0 - 1))) (cell (4 * k + 4) (x0 - 1)) := by
  rcases period4_col_minus4_phases K0 x0 hper4 k hk with ⟨hm4_0, hm4_1, hm4_2, hm4_3⟩
  rcases period4_col_minus5_phases K0 x0 hper4 k hk with ⟨hm5_0, hm5_1, hm5_2, hm5_3⟩
  rcases period4_col_minus5_phases K0 x0 hper4 (k + 1) (by omega) with ⟨hm5_4, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        hm5_1, hm5_0, hm4_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;>
    cases (cell (4 * k + 1) (x0 - 1)) <;> cases (cell (4 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega,
        hm5_2, hm5_1, hm4_1]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;>
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega,
        hm5_3, hm5_2, hm4_2]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
        hm5_4,
        show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
        show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
        show 4 * (k + 1) = 4 * k + 4 by omega,
        hm5_3, hm4_3]
    cases (cell (4 * k + 8) (x0 - 1)) <;> cases (cell (4 * k + 5) (x0 - 1)) <;>
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl

/-- **Universal Period-4 Spontaneous 7×4 Torus Emergence (`period4_col_minus7_torus_emergence`):**
For ANY column `x0 : Int` in the Period-4 `0011` state, if three consecutive blocks `k, k + 1, k + 2`
on its left neighbor `x0 - 1` take either chiral Chair state `(A, B) = (c, !c)` for `c : Bool`, then
7 columns to the left at `x0 - 7`, the 4-step block `[4 * k .. 4 * k + 3]` spontaneously reproduces
the exact `0011` pattern `(false, false, true, true)` of `x0`! -/
theorem period4_col_minus7_torus_emergence (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) (c : Bool)
    (ha0 : cell (4 * k) (x0 - 1) = c) (hb0 : cell (4 * k + 1) (x0 - 1) = !c)
    (ha1 : cell (4 * k + 4) (x0 - 1) = c) (hb1 : cell (4 * k + 5) (x0 - 1) = !c)
    (ha2 : cell (4 * k + 8) (x0 - 1) = c) (hb2 : cell (4 * k + 9) (x0 - 1) = !c) :
    cell (4 * k) (x0 - 7) = false ∧
    cell (4 * k + 1) (x0 - 7) = false ∧
    cell (4 * k + 2) (x0 - 7) = true ∧
    cell (4 * k + 3) (x0 - 7) = true := by
  rcases period4_col_minus5_phases K0 x0 hper4 k hk with ⟨hm5_0, hm5_1, hm5_2, hm5_3⟩
  rcases period4_col_minus6_phases K0 x0 hper4 k hk with ⟨hm6_0, hm6_1, hm6_2, hm6_3⟩
  rcases period4_col_minus6_phases K0 x0 hper4 (k + 1) (by omega) with ⟨hm6_4, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        hm6_1, hm6_0, hm5_0, ha0, hb0, ha1, hb1]
    cases c <;> rfl
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega,
        hm6_2, hm6_1, hm5_1, hb0, ha1, hb1]
    cases c <;> rfl
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega,
        hm6_3, hm6_2, hm5_2, ha1, hb1, ha2]
    cases c <;> rfl
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
        hm6_4,
        show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
        show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
        show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
        show 4 * (k + 1) = 4 * k + 4 by omega,
        hm6_3, hm5_3, ha1, hb1, ha2, hb2]
    cases c <;> rfl

/-- **Universal Period-4 Layer 8 Chiral Window Reproduction (`period4_col_minus8_chiral_reproduction`):**
For ANY column `x0 : Int` in the Period-4 `0011` state, if four consecutive blocks `k, k + 1, k + 2, k + 3`
on its left neighbor `x0 - 1` take either chiral Chair state `(A, B) = (c, !c)` for `c : Bool`, then
Column `x0 - 8` (7 columns left of `x0 - 1`) reproduces the exact 4-phase chiral state `(c, !c, false, true)`
of `x0 - 1` at zero temporal lag! -/
theorem period4_col_minus8_chiral_reproduction (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) (c : Bool)
    (ha0 : cell (4 * k) (x0 - 1) = c) (hb0 : cell (4 * k + 1) (x0 - 1) = !c)
    (ha1 : cell (4 * k + 4) (x0 - 1) = c) (hb1 : cell (4 * k + 5) (x0 - 1) = !c)
    (ha2 : cell (4 * k + 8) (x0 - 1) = c) (hb2 : cell (4 * k + 9) (x0 - 1) = !c)
    (ha3 : cell (4 * k + 12) (x0 - 1) = c) (hb3 : cell (4 * k + 13) (x0 - 1) = !c) :
    cell (4 * k) (x0 - 8) = c ∧
    cell (4 * k + 1) (x0 - 8) = !c ∧
    cell (4 * k + 2) (x0 - 8) = false ∧
    cell (4 * k + 3) (x0 - 8) = true := by
  rcases period4_col_minus6_phases K0 x0 hper4 k hk with ⟨hm6_0, hm6_1, _, _⟩
  rcases period4_col_minus7_torus_emergence K0 x0 hper4 k hk c ha0 hb0 ha1 hb1 ha2 hb2 with
    ⟨hm7_0, hm7_1, hm7_2, hm7_3⟩
  have hm7_4 : cell (4 * (k + 1)) (x0 - 7) = false := by
    refine (period4_col_minus7_torus_emergence K0 x0 hper4 (k + 1) (by omega) c ?_ ?_ ?_ ?_ ?_ ?_).1
    · rw [show 4 * (k + 1) = 4 * k + 4 by omega]; exact ha1
    · rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega]; exact hb1
    · rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega]; exact ha2
    · rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega]; exact hb2
    · rw [show 4 * (k + 1) + 8 = 4 * k + 12 by omega]; exact ha3
    · rw [show 4 * (k + 1) + 9 = 4 * k + 13 by omega]; exact hb3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        hm7_1, hm7_0, hm6_0, ha0, hb0, ha1, hb1]
    cases c <;> rfl
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega,
        hm7_2, hm7_1, hm6_1, hb0, ha1, hb1]
    cases c <;> rfl
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_of_true (4 * k + 2) (x0 - 7) hm7_2,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, hm7_3]
    rfl
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_of_true (4 * k + 3) (x0 - 7) hm7_3,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega, hm7_4]
    rfl

/-! ### 5.9 Position-Independent Period-3 (`011` and `001`) Cascades & Exclusions -/

/-- **Universal Period-3 (`011`) Cascade Layer 1 (`period3_011_col_minus1_phases` at `x0 - 1`):**
For ANY column `x0 : Int` (including `x0 = 0`) that settles into the weight-2 Period-3 `011` pattern
(`∀ k ≥ K0, cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true`),
its left neighbor `x0 - 1` has a 2/3 unconditional shield `(false, true)` at `(3 * k + 1, 3 * k + 2)`
and a 1-bit inverted drive window at `3 * k`:
- `cell (3 * k) (x0 - 1) = !(cell (3 * k) (x0 + 1))`
- `cell (3 * k + 1) (x0 - 1) = false`
- `cell (3 * k + 2) (x0 - 1) = true`. -/
theorem period3_011_col_minus1_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 1) = !(cell (3 * k) (x0 + 1)) ∧
    cell (3 * k + 1) (x0 - 1) = false ∧
    cell (3 * k + 2) (x0 - 1) = true := by
  rcases hper3 k hk with ⟨h0, h1, h2⟩
  rcases hper3 (k + 1) (by omega) with ⟨h3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [cell_left_inversion (3 * k) x0, h1, h0]
    cases (cell (3 * k) (x0 + 1)) <;> rfl
  · rw [cell_left_of_true (3 * k + 1) x0 h1,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, h2]
    rfl
  · rw [cell_left_of_true (3 * k + 2) x0 h2,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega, h3]
    rfl

/-- **Universal Period-3 (`011`) Cascade Layer 2 (`period3_011_col_minus2_phases` at `x0 - 2`):**
In terms of the 1-bit window stream `w_k = cell (3 * k) (x0 - 1)`, Column `x0 - 2` satisfies:
- `cell (3 * k) (x0 - 2) = cell (3 * k) (x0 - 1)`
- `cell (3 * k + 1) (x0 - 2) = false`
- `cell (3 * k + 2) (x0 - 2) = !(cell (3 * k + 3) (x0 - 1))`. -/
theorem period3_011_col_minus2_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 2) = cell (3 * k) (x0 - 1) ∧
    cell (3 * k + 1) (x0 - 2) = false ∧
    cell (3 * k + 2) (x0 - 2) = !(cell (3 * k + 3) (x0 - 1)) := by
  rcases hper3 k hk with ⟨h0, h1, h2⟩
  rcases period3_011_col_minus1_phases K0 x0 hper3 k hk with ⟨_, hm1_1, hm1_2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega, hm1_1, h0]
    cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, hm1_2, hm1_1, h1]
    rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 3 * k + 2 + 1 = 3 * k + 3 by omega, hm1_2, h2]
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`011`) Cascade Layer 3 (`period3_011_col_minus3_phases` at `x0 - 3`):**
At `x0 - 3`, the phases `(3 * k + 1, 3 * k + 2)` double into `(!w_{k+1}, !w_{k+1})`:
- `cell (3 * k) (x0 - 3) = cell (3 * k) (x0 - 1)`
- `cell (3 * k + 1) (x0 - 3) = !(cell (3 * k + 3) (x0 - 1))`
- `cell (3 * k + 2) (x0 - 3) = !(cell (3 * k + 3) (x0 - 1))`. -/
theorem period3_011_col_minus3_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 3) = cell (3 * k) (x0 - 1) ∧
    cell (3 * k + 1) (x0 - 3) = !(cell (3 * k + 3) (x0 - 1)) ∧
    cell (3 * k + 2) (x0 - 3) = !(cell (3 * k + 3) (x0 - 1)) := by
  rcases period3_011_col_minus1_phases K0 x0 hper3 k hk with ⟨_, hm1_1, hm1_2⟩
  rcases period3_011_col_minus2_phases K0 x0 hper3 k hk with ⟨hm2_0, hm2_1, hm2_2⟩
  rcases period3_011_col_minus2_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm2_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega, hm2_1, hm2_0]
    cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, hm2_2, hm2_1, hm1_1]
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm2_3,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm2_2, hm1_2]
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`011`) Cascade Layer 4 (`period3_011_col_minus4_phases` at `x0 - 4`):**
At `x0 - 4 = (x0 - 1) - 3` (one 3-column period left of `x0 - 1`), the doubled pair `(!w_{k+1}, !w_{k+1})`
on `x0 - 3` causes BOTH `3 * k + 1` (`false`) and `3 * k + 2` (`true`) to re-lock unconditionally,
reproducing the exact `(false, true)` shield of `x0 - 1` while evolving the window bit by the
affine first-difference map `w'_k = xor (!w_{k+1}) w_k`:
- `cell (3 * k) (x0 - 4) = xor (!(cell (3 * k + 3) (x0 - 1))) (cell (3 * k) (x0 - 1))`
- `cell (3 * k + 1) (x0 - 4) = false`
- `cell (3 * k + 2) (x0 - 4) = true`. -/
theorem period3_011_col_minus4_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 4) = xor (!(cell (3 * k + 3) (x0 - 1))) (cell (3 * k) (x0 - 1)) ∧
    cell (3 * k + 1) (x0 - 4) = false ∧
    cell (3 * k + 2) (x0 - 4) = true := by
  rcases period3_011_col_minus2_phases K0 x0 hper3 k hk with ⟨hm2_0, hm2_1, hm2_2⟩
  rcases period3_011_col_minus3_phases K0 x0 hper3 k hk with ⟨hm3_0, hm3_1, hm3_2⟩
  rcases period3_011_col_minus3_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm3_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        hm3_1, hm3_0, hm2_0]
    cases (cell (3 * k + 3) (x0 - 1)) <;> cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm3_2, hm3_1, hm2_1]
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm3_3,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm3_2, hm2_2]
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`011`) Cascade Layer 5 (`period3_011_col_minus5_phases` at `x0 - 5`):**
At `x0 - 5`, the re-locked `(false, true)` shield at `x0 - 4` produces:
- `cell (3 * k) (x0 - 5) = (!(cell (3 * k + 3) (x0 - 1)) || cell (3 * k) (x0 - 1))`
- `cell (3 * k + 1) (x0 - 5) = cell (3 * k + 3) (x0 - 1)`
- `cell (3 * k + 2) (x0 - 5) = xor (cell (3 * k + 6) (x0 - 1)) (cell (3 * k + 3) (x0 - 1))`. -/
theorem period3_011_col_minus5_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 5) = (!(cell (3 * k + 3) (x0 - 1)) || cell (3 * k) (x0 - 1)) ∧
    cell (3 * k + 1) (x0 - 5) = cell (3 * k + 3) (x0 - 1) ∧
    cell (3 * k + 2) (x0 - 5) = xor (cell (3 * k + 6) (x0 - 1)) (cell (3 * k + 3) (x0 - 1)) := by
  rcases period3_011_col_minus3_phases K0 x0 hper3 k hk with ⟨hm3_0, hm3_1, hm3_2⟩
  rcases period3_011_col_minus4_phases K0 x0 hper3 k hk with ⟨hm4_0, hm4_1, hm4_2⟩
  rcases period3_011_col_minus4_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm4_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        hm4_1, hm4_0, hm3_0]
    cases (cell (3 * k + 3) (x0 - 1)) <;> cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm4_2, hm4_1, hm3_1]
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm4_3,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm4_2, hm3_2]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`011`) Cascade Layer 6 (`period3_011_col_minus6_phases` at `x0 - 6`):**
At `x0 - 6`, the window stream forms a 2-bit NAND gate at `3 * k`, a pure shift `w_{k+2}` at `3 * k + 1`,
and a protrusion/recess gate `w_{k+2} && !w_{k+1}` at `3 * k + 2`:
- `cell (3 * k) (x0 - 6) = !(cell (3 * k + 3) (x0 - 1) && cell (3 * k) (x0 - 1))`
- `cell (3 * k + 1) (x0 - 6) = cell (3 * k + 6) (x0 - 1)`
- `cell (3 * k + 2) (x0 - 6) = (cell (3 * k + 6) (x0 - 1) && !(cell (3 * k + 3) (x0 - 1)))`. -/
theorem period3_011_col_minus6_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 6) = !(cell (3 * k + 3) (x0 - 1) && cell (3 * k) (x0 - 1)) ∧
    cell (3 * k + 1) (x0 - 6) = cell (3 * k + 6) (x0 - 1) ∧
    cell (3 * k + 2) (x0 - 6) = (cell (3 * k + 6) (x0 - 1) && !(cell (3 * k + 3) (x0 - 1))) := by
  rcases period3_011_col_minus4_phases K0 x0 hper3 k hk with ⟨hm4_0, hm4_1, hm4_2⟩
  rcases period3_011_col_minus5_phases K0 x0 hper3 k hk with ⟨hm5_0, hm5_1, hm5_2⟩
  rcases period3_011_col_minus5_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm5_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        hm5_1, hm5_0, hm4_0]
    cases (cell (3 * k + 3) (x0 - 1)) <;> cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm5_2, hm5_1, hm4_1]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl
  · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm5_3,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm5_2, hm4_2]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`011`) Cascade Layer 7 (`period3_011_col_minus7_phases` at `x0 - 7`):**
At `x0 - 7`, the tautology `(!(w_{k+1} && w_k)) || (!w_{k+1} || w_k) = true` annihilates both
`w_{k+1}` and `w_k` at `3 * k`, while `xor (w_{k+2} && !w_{k+1}) (w_{k+2} || w_{k+1}) = w_{k+1}`
annihilates `w_{k+2}` at `3 * k + 1`:
- `cell (3 * k) (x0 - 7) = !(cell (3 * k + 6) (x0 - 1))`
- `cell (3 * k + 1) (x0 - 7) = cell (3 * k + 3) (x0 - 1)`
- `cell (3 * k + 2) (x0 - 7) = (!(cell (3 * k + 6) (x0 - 1)) && !(cell (3 * k + 3) (x0 - 1)))`. -/
theorem period3_011_col_minus7_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 7) = !(cell (3 * k + 6) (x0 - 1)) ∧
    cell (3 * k + 1) (x0 - 7) = cell (3 * k + 3) (x0 - 1) ∧
    cell (3 * k + 2) (x0 - 7) = (!(cell (3 * k + 6) (x0 - 1)) && !(cell (3 * k + 3) (x0 - 1))) := by
  rcases period3_011_col_minus5_phases K0 x0 hper3 k hk with ⟨hm5_0, hm5_1, hm5_2⟩
  rcases period3_011_col_minus6_phases K0 x0 hper3 k hk with ⟨hm6_0, hm6_1, hm6_2⟩
  rcases period3_011_col_minus6_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm6_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        hm6_1, hm6_0, hm5_0]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;>
    cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm6_2, hm6_1, hm5_1]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl
  · rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm6_3,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm6_2, hm5_2]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`011`) Cascade Layer 8 (`period3_011_col_minus8_phases` at `x0 - 8`):**
At `x0 - 8`, two exact Boolean cancellations fire simultaneously:
- At `3 * k + 1`, by De Morgan's Law `(!w_{k+2} && !w_{k+1}) = !(w_{k+1} || w_{k+2})`, which XORs
  with `w_{k+1} || w_{k+2}` to yield `cell (3 * k + 1) (x0 - 8) = true` UNCONDITIONALLY!
- At `3 * k + 2`, the OR-gate combines `(!w_{k+2} && !w_{k+1}) || (w_{k+2} && !w_{k+1}) = !w_{k+1}`,
  annihilating `w_{k+2}` completely and leaving the pure 2-tap linear parity `xor w_{k+3} w_{k+1}`:
- `cell (3 * k) (x0 - 8) = (!(cell (3 * k + 3) (x0 - 1)) || (cell (3 * k + 6) (x0 - 1) && cell (3 * k) (x0 - 1)))`
- `cell (3 * k + 1) (x0 - 8) = true`
- `cell (3 * k + 2) (x0 - 8) = xor (cell (3 * k + 9) (x0 - 1)) (cell (3 * k + 3) (x0 - 1))`. -/
theorem period3_011_col_minus8_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 8) =
      (!(cell (3 * k + 3) (x0 - 1)) || (cell (3 * k + 6) (x0 - 1) && cell (3 * k) (x0 - 1))) ∧
    cell (3 * k + 1) (x0 - 8) = true ∧
    cell (3 * k + 2) (x0 - 8) = xor (cell (3 * k + 9) (x0 - 1)) (cell (3 * k + 3) (x0 - 1)) := by
  rcases period3_011_col_minus6_phases K0 x0 hper3 k hk with ⟨hm6_0, hm6_1, hm6_2⟩
  rcases period3_011_col_minus7_phases K0 x0 hper3 k hk with ⟨hm7_0, hm7_1, hm7_2⟩
  rcases period3_011_col_minus7_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm7_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        hm7_1, hm7_0, hm6_0]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;>
    cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm7_2, hm7_1, hm6_1]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl
  · rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm7_3,
        show 3 * (k + 1) + 6 = 3 * k + 9 by omega,
        hm7_2, hm6_2]
    cases (cell (3 * k + 9) (x0 - 1)) <;> cases (cell (3 * k + 6) (x0 - 1)) <;>
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`011`) Cascade Layer 9 (`period3_011_col_minus9_phases` at `x0 - 9`):**
At `x0 - 9`, the unconditional `true` at `(3 * k + 1, x0 - 8)` produces three exact gates in the
window stream `w_k = cell (3 * k) (x0 - 1)`:
- At `3 * k`, the 1/8 cubic `110` gate `w_{k+2} && w_{k+1} && !w_k`
- At `3 * k + 1`, the inverted 2-tap parity `!(xor w_{k+3} w_{k+1})` (via `cell_left_of_true`)
- At `3 * k + 2`, the symmetric 3-bit Majority gate on `(w_{k+3}, w_{k+2}, w_{k+1})`:
  `(w_{k+3} && w_{k+2}) || (w_{k+1} && (w_{k+3} || w_{k+2}))`. -/
theorem period3_011_col_minus9_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 9) =
      (cell (3 * k + 6) (x0 - 1) && cell (3 * k + 3) (x0 - 1) && !(cell (3 * k) (x0 - 1))) ∧
    cell (3 * k + 1) (x0 - 9) =
      !(xor (cell (3 * k + 9) (x0 - 1)) (cell (3 * k + 3) (x0 - 1))) ∧
    cell (3 * k + 2) (x0 - 9) =
      ((cell (3 * k + 9) (x0 - 1) && cell (3 * k + 6) (x0 - 1)) ||
       (cell (3 * k + 3) (x0 - 1) && (cell (3 * k + 9) (x0 - 1) || cell (3 * k + 6) (x0 - 1)))) := by
  rcases period3_011_col_minus7_phases K0 x0 hper3 k hk with ⟨hm7_0, _, hm7_2⟩
  rcases period3_011_col_minus8_phases K0 x0 hper3 k hk with ⟨hm8_0, hm8_1, hm8_2⟩
  rcases period3_011_col_minus8_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm8_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 8),
        show (x0 - 8) + 1 = x0 - 7 by omega,
        hm8_1, hm8_0, hm7_0]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;>
    cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_of_true (3 * k + 1) (x0 - 8) hm8_1,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm8_2]
  · rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 8),
        show (x0 - 8) + 1 = x0 - 7 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm8_3,
        show 3 * (k + 1) + 6 = 3 * k + 9 by omega,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm8_2, hm7_2]
    cases (cell (3 * k + 9) (x0 - 1)) <;> cases (cell (3 * k + 6) (x0 - 1)) <;>
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Spontaneous 12×3 Period-3 Torus Emergence (`period3_011_12x3_torus_emergence` across `x0 -> x0 - 13`):**
For ANY column `x0 : Int` in the weight-2 Period-3 `011` state, if 5 consecutive window bits on `x0 - 1`
equal `c : Bool` (`hw0 .. hw4` at `3 * k, 3 * k + 3, 3 * k + 6, 3 * k + 9, 3 * k + 12`), then:
- **Column `x0 - 4` (Phase Shift +1):** `(true, false, true)` (`101`)
- **Column `x0 - 8` (Phase Shift +2):** `(true, true, false)` (`110`)
- **Column `x0 - 9`:** `(false, true, c)`
- **Column `x0 - 10`:** `(false, !c, c)`
- **Column `x0 - 11`:** `(!c, !c, c)`
- **Column `x0 - 12` (Full 12-Column Torus Return `4 × 3 = 12`):** `(false, true, true)` (`011`)
- **Column `x0 - 13` (Window Reproduction 12 Columns Left of `x0 - 1`):** `(c, false, true)`. -/
theorem period3_011_12x3_torus_emergence (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) (c : Bool)
    (hw0 : cell (3 * k) (x0 - 1) = c)
    (hw1 : cell (3 * k + 3) (x0 - 1) = c)
    (hw2 : cell (3 * k + 6) (x0 - 1) = c)
    (hw3 : cell (3 * k + 9) (x0 - 1) = c)
    (hw4 : cell (3 * k + 12) (x0 - 1) = c) :
    (cell (3 * k) (x0 - 4) = true ∧
     cell (3 * k + 1) (x0 - 4) = false ∧
     cell (3 * k + 2) (x0 - 4) = true) ∧
    (cell (3 * k) (x0 - 8) = true ∧
     cell (3 * k + 1) (x0 - 8) = true ∧
     cell (3 * k + 2) (x0 - 8) = false) ∧
    (cell (3 * k) (x0 - 9) = false ∧
     cell (3 * k + 1) (x0 - 9) = true ∧
     cell (3 * k + 2) (x0 - 9) = c) ∧
    (cell (3 * k) (x0 - 10) = false ∧
     cell (3 * k + 1) (x0 - 10) = !c ∧
     cell (3 * k + 2) (x0 - 10) = c) ∧
    (cell (3 * k) (x0 - 11) = !c ∧
     cell (3 * k + 1) (x0 - 11) = !c ∧
     cell (3 * k + 2) (x0 - 11) = c) ∧
    (cell (3 * k) (x0 - 12) = false ∧
     cell (3 * k + 1) (x0 - 12) = true ∧
     cell (3 * k + 2) (x0 - 12) = true) ∧
    (cell (3 * k) (x0 - 13) = c ∧
     cell (3 * k + 1) (x0 - 13) = false ∧
     cell (3 * k + 2) (x0 - 13) = true) := by
  rcases period3_011_col_minus4_phases K0 x0 hper3 k hk with ⟨hm4_0, hm4_1, hm4_2⟩
  rcases period3_011_col_minus8_phases K0 x0 hper3 k hk with ⟨hm8_0, hm8_1, hm8_2⟩
  rcases period3_011_col_minus8_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm8_3, _, hm8_5⟩
  rcases period3_011_col_minus9_phases K0 x0 hper3 k hk with ⟨hm9_0, hm9_1, hm9_2⟩
  rcases period3_011_col_minus9_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm9_3, hm9_4, hm9_5⟩
  rcases period3_011_col_minus9_phases K0 x0 hper3 (k + 2) (by omega) with ⟨hm9_6, _, _⟩
  have h4_0 : cell (3 * k) (x0 - 4) = true := by rw [hm4_0, hw1, hw0]; cases c <;> rfl
  have h8_0 : cell (3 * k) (x0 - 8) = true := by rw [hm8_0, hw1, hw2, hw0]; cases c <;> rfl
  have h8_1 : cell (3 * k + 1) (x0 - 8) = true := hm8_1
  have h8_2 : cell (3 * k + 2) (x0 - 8) = false := by rw [hm8_2, hw3, hw1]; cases c <;> rfl
  have h8_3 : cell (3 * k + 3) (x0 - 8) = true := by
    rw [show 3 * (k + 1) + 6 = 3 * k + 9 by omega,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega] at hm8_3
    rw [hm8_3, hw2, hw3, hw1]; cases c <;> rfl
  have h8_5 : cell (3 * k + 5) (x0 - 8) = false := by
    rw [show 3 * (k + 1) + 2 = 3 * k + 5 by omega,
        show 3 * (k + 1) + 9 = 3 * k + 12 by omega,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega] at hm8_5
    rw [hm8_5, hw4, hw2]; cases c <;> rfl
  have h9_0 : cell (3 * k) (x0 - 9) = false := by rw [hm9_0, hw2, hw1, hw0]; cases c <;> rfl
  have h9_1 : cell (3 * k + 1) (x0 - 9) = true := by rw [hm9_1, hw3, hw1]; cases c <;> rfl
  have h9_2 : cell (3 * k + 2) (x0 - 9) = c := by rw [hm9_2, hw3, hw2, hw1]; cases c <;> rfl
  have h9_3 : cell (3 * k + 3) (x0 - 9) = false := by
    rw [show 3 * (k + 1) + 6 = 3 * k + 9 by omega,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega] at hm9_3
    rw [hm9_3, hw3, hw2, hw1]; cases c <;> rfl
  have h9_4 : cell (3 * k + 4) (x0 - 9) = true := by
    rw [show 3 * (k + 1) + 1 = 3 * k + 4 by omega,
        show 3 * (k + 1) + 9 = 3 * k + 12 by omega,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega] at hm9_4
    rw [hm9_4, hw4, hw2]; cases c <;> rfl
  have h9_5 : cell (3 * k + 5) (x0 - 9) = c := by
    rw [show 3 * (k + 1) + 2 = 3 * k + 5 by omega,
        show 3 * (k + 1) + 9 = 3 * k + 12 by omega,
        show 3 * (k + 1) + 6 = 3 * k + 9 by omega,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega] at hm9_5
    rw [hm9_5, hw4, hw3, hw2]; cases c <;> rfl
  have h9_6 : cell (3 * k + 6) (x0 - 9) = false := by
    rw [show 3 * (k + 2) + 6 = 3 * k + 12 by omega,
        show 3 * (k + 2) + 3 = 3 * k + 9 by omega,
        show 3 * (k + 2) = 3 * k + 6 by omega] at hm9_6
    rw [hm9_6, hw4, hw3, hw2]; cases c <;> rfl
  have h10_0 : cell (3 * k) (x0 - 10) = false := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega, h9_1, h9_0, h8_0]
    rfl
  have h10_1 : cell (3 * k + 1) (x0 - 10) = !c := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_of_true (3 * k + 1) (x0 - 9) h9_1,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, h9_2]
  have h10_2 : cell (3 * k + 2) (x0 - 10) = c := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega,
        show 3 * k + 2 + 1 = 3 * k + 3 by omega, h9_3, h9_2, h8_2]
    cases c <;> rfl
  have h10_3 : cell (3 * k + 3) (x0 - 10) = false := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (3 * k + 3) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega,
        show 3 * k + 3 + 1 = 3 * k + 4 by omega, h9_4, h9_3, h8_3]
    rfl
  have h10_4 : cell (3 * k + 4) (x0 - 10) = !c := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_of_true (3 * k + 4) (x0 - 9) h9_4,
        show 3 * k + 4 + 1 = 3 * k + 5 by omega, h9_5]
  have h10_5 : cell (3 * k + 5) (x0 - 10) = c := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (3 * k + 5) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega,
        show 3 * k + 5 + 1 = 3 * k + 6 by omega, h9_6, h9_5, h8_5]
    cases c <;> rfl
  have h11_0 : cell (3 * k) (x0 - 11) = !c := by
    rw [show x0 - 11 = (x0 - 10) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 10),
        show (x0 - 10) + 1 = x0 - 9 by omega, h10_1, h10_0, h9_0]
    cases c <;> rfl
  have h11_1 : cell (3 * k + 1) (x0 - 11) = !c := by
    rw [show x0 - 11 = (x0 - 10) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 10),
        show (x0 - 10) + 1 = x0 - 9 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, h10_2, h10_1, h9_1]
    cases c <;> rfl
  have h11_2 : cell (3 * k + 2) (x0 - 11) = c := by
    rw [show x0 - 11 = (x0 - 10) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 10),
        show (x0 - 10) + 1 = x0 - 9 by omega,
        show 3 * k + 2 + 1 = 3 * k + 3 by omega, h10_3, h10_2, h9_2]
    cases c <;> rfl
  have h11_3 : cell (3 * k + 3) (x0 - 11) = !c := by
    rw [show x0 - 11 = (x0 - 10) - 1 by omega,
        cell_left_inversion (3 * k + 3) (x0 - 10),
        show (x0 - 10) + 1 = x0 - 9 by omega,
        show 3 * k + 3 + 1 = 3 * k + 4 by omega, h10_4, h10_3, h9_3]
    cases c <;> rfl
  have h11_4 : cell (3 * k + 4) (x0 - 11) = !c := by
    rw [show x0 - 11 = (x0 - 10) - 1 by omega,
        cell_left_inversion (3 * k + 4) (x0 - 10),
        show (x0 - 10) + 1 = x0 - 9 by omega,
        show 3 * k + 4 + 1 = 3 * k + 5 by omega, h10_5, h10_4, h9_4]
    cases c <;> rfl
  have h12_0 : cell (3 * k) (x0 - 12) = false := by
    rw [show x0 - 12 = (x0 - 11) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 11),
        show (x0 - 11) + 1 = x0 - 10 by omega, h11_1, h11_0, h10_0]
    cases c <;> rfl
  have h12_1 : cell (3 * k + 1) (x0 - 12) = true := by
    rw [show x0 - 12 = (x0 - 11) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 11),
        show (x0 - 11) + 1 = x0 - 10 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, h11_2, h11_1, h10_1]
    cases c <;> rfl
  have h12_2 : cell (3 * k + 2) (x0 - 12) = true := by
    rw [show x0 - 12 = (x0 - 11) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 11),
        show (x0 - 11) + 1 = x0 - 10 by omega,
        show 3 * k + 2 + 1 = 3 * k + 3 by omega, h11_3, h11_2, h10_2]
    cases c <;> rfl
  have h12_3 : cell (3 * k + 3) (x0 - 12) = false := by
    rw [show x0 - 12 = (x0 - 11) - 1 by omega,
        cell_left_inversion (3 * k + 3) (x0 - 11),
        show (x0 - 11) + 1 = x0 - 10 by omega,
        show 3 * k + 3 + 1 = 3 * k + 4 by omega, h11_4, h11_3, h10_3]
    cases c <;> rfl
  have h13_0 : cell (3 * k) (x0 - 13) = c := by
    rw [show x0 - 13 = (x0 - 12) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 12),
        show (x0 - 12) + 1 = x0 - 11 by omega, h12_1, h12_0, h11_0]
    cases c <;> rfl
  have h13_1 : cell (3 * k + 1) (x0 - 13) = false := by
    rw [show x0 - 13 = (x0 - 12) - 1 by omega,
        cell_left_of_true (3 * k + 1) (x0 - 12) h12_1,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, h12_2]
    rfl
  have h13_2 : cell (3 * k + 2) (x0 - 13) = true := by
    rw [show x0 - 13 = (x0 - 12) - 1 by omega,
        cell_left_of_true (3 * k + 2) (x0 - 12) h12_2,
        show 3 * k + 2 + 1 = 3 * k + 3 by omega, h12_3]
    rfl
  exact ⟨⟨h4_0, hm4_1, hm4_2⟩,
         ⟨h8_0, h8_1, h8_2⟩,
         ⟨h9_0, h9_1, h9_2⟩,
         ⟨h10_0, h10_1, h10_2⟩,
         ⟨h11_0, h11_1, h11_2⟩,
         ⟨h12_0, h12_1, h12_2⟩,
         ⟨h13_0, h13_1, h13_2⟩⟩

/-- **Universal Period-3 (`011`) Window Exclusion (`no_periodic_universal_period3_011_window`):**
For ANY column `x0 : Int` in the weight-2 Period-3 `011` state, the 1-bit window stream
`w_k = cell (3 * k) (x0 - 1)` on its left neighbor `x0 - 1` can NEVER be eventually periodic
with any period `M > 0`. -/
theorem no_periodic_universal_period3_011_window (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (hw : ∀ k : Nat, K1 ≤ k → cell (3 * (k + M)) (x0 - 1) = cell (3 * k) (x0 - 1)) :
    False := by
  let T : Nat := 3 * (K0 + K1) + 3
  have hp_left : ColPeriodic T (3 * M) (x0 - 1) := by
    intro t ht
    let k := t / 3
    have hk_div : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by omega
    rcases hk_div with ht0 | ht1 | ht2
    · rw [ht0, show 3 * k + 3 * M = 3 * (k + M) by omega]
      exact hw k (by omega)
    · rw [ht1, show 3 * k + 1 + 3 * M = 3 * (k + M) + 1 by omega,
          (period3_011_col_minus1_phases K0 x0 hper3 (k + M) (by omega)).2.1,
          (period3_011_col_minus1_phases K0 x0 hper3 k (by omega)).2.1]
    · rw [ht2, show 3 * k + 2 + 3 * M = 3 * (k + M) + 2 by omega,
          (period3_011_col_minus1_phases K0 x0 hper3 (k + M) (by omega)).2.2,
          (period3_011_col_minus1_phases K0 x0 hper3 k (by omega)).2.2]
  have hp_right : ColPeriodic T 3 ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    let k := t / 3
    have hk_div : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by omega
    rcases hk_div with ht0 | ht1 | ht2
    · rw [ht0, show 3 * k + 3 = 3 * (k + 1) by omega,
          (hper3 (k + 1) (by omega)).1, (hper3 k (by omega)).1]
    · rw [ht1, show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by omega,
          (hper3 (k + 1) (by omega)).2.1, (hper3 k (by omega)).2.1]
    · rw [ht2, show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega,
          (hper3 (k + 1) (by omega)).2.2, (hper3 k (by omega)).2.2]
  exact no_two_periodic_columns_any_periods T T (3 * M) 3 (x0 - 1) (by omega) (by decide) hp_left hp_right

/-- **Universal Period-3 (`011`) Right-Hand Drive Exclusion (`no_periodic_universal_period3_011_right_drive`):**
For ANY column `x0 : Int` in the weight-2 Period-3 `011` state, the 1-bit right-neighbor drive
stream `cell (3 * k) (x0 + 1)` can NEVER be eventually periodic with any period `M > 0`. -/
theorem no_periodic_universal_period3_011_right_drive (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (hv : ∀ k : Nat, K1 ≤ k → cell (3 * (k + M)) (x0 + 1) = cell (3 * k) (x0 + 1)) :
    False := by
  apply no_periodic_universal_period3_011_window K0 (K0 + K1) M x0 hM hper3
  intro k hk
  rw [(period3_011_col_minus1_phases K0 x0 hper3 (k + M) (by omega)).1,
      (period3_011_col_minus1_phases K0 x0 hper3 k (by omega)).1,
      hv k (by omega)]

/-- **Universal Period-3 (`001`) Cascade Layer 1 (`period3_001_col_minus1_phases` at `x0 - 1`):**
For ANY column `x0 : Int` (including `x0 = 0`) that settles into the weight-1 Period-3 `001` pattern
(`∀ k ≥ K0, cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true`),
its left neighbor `x0 - 1` has an unconditional shield `true` at `3 * k + 2` and a 2-bit drive window
at `(3 * k, 3 * k + 1)`:
- `cell (3 * k) (x0 - 1) = cell (3 * k) (x0 + 1)`
- `cell (3 * k + 1) (x0 - 1) = !(cell (3 * k + 1) (x0 + 1))`
- `cell (3 * k + 2) (x0 - 1) = true`. -/
theorem period3_001_col_minus1_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 1) = cell (3 * k) (x0 + 1) ∧
    cell (3 * k + 1) (x0 - 1) = !(cell (3 * k + 1) (x0 + 1)) ∧
    cell (3 * k + 2) (x0 - 1) = true := by
  rcases hper3 k hk with ⟨h0, h1, h2⟩
  rcases hper3 (k + 1) (by omega) with ⟨h3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · exact cell_mirror_of_false_column (3 * k) x0 h0 h1
  · rw [cell_left_inversion (3 * k + 1) x0,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, h2, h1]
    cases (cell (3 * k + 1) (x0 + 1)) <;> rfl
  · rw [cell_left_of_true (3 * k + 2) x0 h2,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega, h3]
    rfl

/-- **Universal Period-3 (`001`) Cascade Layer 2 (`period3_001_col_minus2_phases` at `x0 - 2`):**
In terms of the 2-bit window stream `p_k = cell (3 * k) (x0 - 1)` and `q_k = cell (3 * k + 1) (x0 - 1)`,
Column `x0 - 2` is purely affine in `(p_k, q_k, p_{k+1})`:
- `cell (3 * k) (x0 - 2) = xor (cell (3 * k + 1) (x0 - 1)) (cell (3 * k) (x0 - 1))`
- `cell (3 * k + 1) (x0 - 2) = !(cell (3 * k + 1) (x0 - 1))`
- `cell (3 * k + 2) (x0 - 2) = !(cell (3 * k + 3) (x0 - 1))`. -/
theorem period3_001_col_minus2_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 2) = xor (cell (3 * k + 1) (x0 - 1)) (cell (3 * k) (x0 - 1)) ∧
    cell (3 * k + 1) (x0 - 2) = !(cell (3 * k + 1) (x0 - 1)) ∧
    cell (3 * k + 2) (x0 - 2) = !(cell (3 * k + 3) (x0 - 1)) := by
  rcases hper3 k hk with ⟨h0, h1, h2⟩
  rcases period3_001_col_minus1_phases K0 x0 hper3 k hk with ⟨_, _, hm1_2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega, h0]
    cases (cell (3 * k + 1) (x0 - 1)) <;> cases (cell (3 * k) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, hm1_2, h1]
    cases (cell (3 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 3 * k + 2 + 1 = 3 * k + 3 by omega, hm1_2, h2]
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`001`) Cascade Layer 3 (`period3_001_col_minus3_phases` at `x0 - 3`):**
At `x0 - 3`, the Law of Excluded Middle (`!q_k || q_k = true`) annihilates `q_k` at `3 * k + 1`:
- `cell (3 * k) (x0 - 3) = !(cell (3 * k) (x0 - 1) && !(cell (3 * k + 1) (x0 - 1)))`
- `cell (3 * k + 1) (x0 - 3) = cell (3 * k + 3) (x0 - 1)`
- `cell (3 * k + 2) (x0 - 3) = !(xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 3) (x0 - 1)))`. -/
theorem period3_001_col_minus3_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 3) = !(cell (3 * k) (x0 - 1) && !(cell (3 * k + 1) (x0 - 1))) ∧
    cell (3 * k + 1) (x0 - 3) = cell (3 * k + 3) (x0 - 1) ∧
    cell (3 * k + 2) (x0 - 3) = !(xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 3) (x0 - 1))) := by
  rcases period3_001_col_minus1_phases K0 x0 hper3 k hk with ⟨_, _, hm1_2⟩
  rcases period3_001_col_minus2_phases K0 x0 hper3 k hk with ⟨hm2_0, hm2_1, hm2_2⟩
  rcases period3_001_col_minus2_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm2_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega, hm2_1, hm2_0]
    cases (cell (3 * k) (x0 - 1)) <;> cases (cell (3 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega, hm2_2, hm2_1]
    cases (cell (3 * k + 3) (x0 - 1)) <;> cases (cell (3 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm2_3,
        show 3 * (k + 1) + 1 = 3 * k + 4 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm2_2, hm1_2]
    cases (cell (3 * k + 4) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`001`) Cascade Layer 4 (`period3_001_col_minus4_phases` at `x0 - 4`):**
At `x0 - 4`, two exact Boolean self-annihilations fire simultaneously:
- At `3 * k`, `(!(p_k && !q_k)) || (xor q_k p_k) = true` annihilates BOTH `p_k` and `q_k`,
  leaving `cell (3 * k) (x0 - 4) = !p_{k+1}`.
- At `3 * k + 1`, `cell (3 * k + 1) (x0 - 4) = xor q_{k+1} (p_{k+1} || q_k)`.
- At `3 * k + 2`, `(!(xor q_{k+1} p_{k+1})) || !p_{k+1} = !(p_{k+1} && !q_{k+1})`, which XORs
  with `!(p_{k+1} && !q_{k+1})` to yield `cell (3 * k + 2) (x0 - 4) = false` UNCONDITIONALLY! -/
theorem period3_001_col_minus4_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 4) = !(cell (3 * k + 3) (x0 - 1)) ∧
    cell (3 * k + 1) (x0 - 4) =
      xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 3) (x0 - 1) || cell (3 * k + 1) (x0 - 1)) ∧
    cell (3 * k + 2) (x0 - 4) = false := by
  rcases period3_001_col_minus2_phases K0 x0 hper3 k hk with ⟨hm2_0, hm2_1, hm2_2⟩
  rcases period3_001_col_minus3_phases K0 x0 hper3 k hk with ⟨hm3_0, hm3_1, hm3_2⟩
  rcases period3_001_col_minus3_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm3_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        hm3_1, hm3_0, hm2_0]
    cases (cell (3 * k + 3) (x0 - 1)) <;> cases (cell (3 * k) (x0 - 1)) <;>
    cases (cell (3 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm3_2, hm3_1, hm2_1]
    cases (cell (3 * k + 4) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;>
    cases (cell (3 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm3_3,
        show 3 * (k + 1) + 1 = 3 * k + 4 by omega,
        show 3 * (k + 1) = 3 * k + 3 by omega,
        hm3_2, hm2_2]
    cases (cell (3 * k + 4) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`001`) Cascade Layer 5 (`period3_001_col_minus5_phases` at `x0 - 5`):**
Because `period3_001_col_minus4_phases` proves `cell (3 * k + 2) (x0 - 4) = false` unconditionally,
stepping to Layer 5 (`x0 - 5`) strips `cell (3 * k + 1) (x0 - 5)` down to a clean OR/XOR gate and
re-linearizes `cell (3 * k + 2) (x0 - 5)` into a pure 3-tap linear parity `xor p_{k+2} (xor q_{k+1} p_{k+1})`:
- `cell (3 * k) (x0 - 5) = xor (xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 3) (x0 - 1) || cell (3 * k + 1) (x0 - 1))) (!(cell (3 * k + 3) (x0 - 1)) || !(cell (3 * k) (x0 - 1) && !(cell (3 * k + 1) (x0 - 1))))`
- `cell (3 * k + 1) (x0 - 5) = (cell (3 * k + 3) (x0 - 1) || xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 1) (x0 - 1)))`
- `cell (3 * k + 2) (x0 - 5) = xor (cell (3 * k + 6) (x0 - 1)) (xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 3) (x0 - 1)))`. -/
theorem period3_001_col_minus5_phases (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 5) =
      xor (xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 3) (x0 - 1) || cell (3 * k + 1) (x0 - 1)))
          (!(cell (3 * k + 3) (x0 - 1)) || !(cell (3 * k) (x0 - 1) && !(cell (3 * k + 1) (x0 - 1)))) ∧
    cell (3 * k + 1) (x0 - 5) =
      (cell (3 * k + 3) (x0 - 1) || xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 1) (x0 - 1))) ∧
    cell (3 * k + 2) (x0 - 5) =
      xor (cell (3 * k + 6) (x0 - 1)) (xor (cell (3 * k + 4) (x0 - 1)) (cell (3 * k + 3) (x0 - 1))) := by
  rcases period3_001_col_minus3_phases K0 x0 hper3 k hk with ⟨hm3_0, hm3_1, hm3_2⟩
  rcases period3_001_col_minus4_phases K0 x0 hper3 k hk with ⟨hm4_0, hm4_1, hm4_2⟩
  rcases period3_001_col_minus4_phases K0 x0 hper3 (k + 1) (by omega) with ⟨hm4_3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (3 * k) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        hm4_1, hm4_0, hm3_0]
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (3 * k + 1) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        hm4_2, hm4_1, hm3_1]
    cases (cell (3 * k + 4) (x0 - 1)) <;> cases (cell (3 * k + 3) (x0 - 1)) <;>
    cases (cell (3 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (3 * k + 2) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        hm4_3,
        show 3 * (k + 1) + 3 = 3 * k + 6 by omega,
        hm4_2, hm3_2]
    cases (cell (3 * k + 6) (x0 - 1)) <;> cases (cell (3 * k + 4) (x0 - 1)) <;>
    cases (cell (3 * k + 3) (x0 - 1)) <;> rfl

/-- **Universal Period-3 (`001`) Window Exclusion (`no_periodic_universal_period3_001_window`):**
For ANY column `x0 : Int` in the weight-1 Period-3 `001` state, the 2-bit window stream
`(cell (3 * k) (x0 - 1), cell (3 * k + 1) (x0 - 1))` on its left neighbor `x0 - 1` can NEVER be
eventually periodic with any period `M > 0`. -/
theorem no_periodic_universal_period3_001_window (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (ha : ∀ k : Nat, K1 ≤ k → cell (3 * (k + M)) (x0 - 1) = cell (3 * k) (x0 - 1))
    (hb : ∀ k : Nat, K1 ≤ k → cell (3 * (k + M) + 1) (x0 - 1) = cell (3 * k + 1) (x0 - 1)) :
    False := by
  let T : Nat := 3 * (K0 + K1) + 3
  have hp_left : ColPeriodic T (3 * M) (x0 - 1) := by
    intro t ht
    let k := t / 3
    have hk_div : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by omega
    rcases hk_div with ht0 | ht1 | ht2
    · rw [ht0, show 3 * k + 3 * M = 3 * (k + M) by omega]
      exact ha k (by omega)
    · rw [ht1, show 3 * k + 1 + 3 * M = 3 * (k + M) + 1 by omega]
      exact hb k (by omega)
    · rw [ht2, show 3 * k + 2 + 3 * M = 3 * (k + M) + 2 by omega,
          (period3_001_col_minus1_phases K0 x0 hper3 (k + M) (by omega)).2.2,
          (period3_001_col_minus1_phases K0 x0 hper3 k (by omega)).2.2]
  have hp_right : ColPeriodic T 3 ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    let k := t / 3
    have hk_div : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by omega
    rcases hk_div with ht0 | ht1 | ht2
    · rw [ht0, show 3 * k + 3 = 3 * (k + 1) by omega,
          (hper3 (k + 1) (by omega)).1, (hper3 k (by omega)).1]
    · rw [ht1, show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by omega,
          (hper3 (k + 1) (by omega)).2.1, (hper3 k (by omega)).2.1]
    · rw [ht2, show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega,
          (hper3 (k + 1) (by omega)).2.2, (hper3 k (by omega)).2.2]
  exact no_two_periodic_columns_any_periods T T (3 * M) 3 (x0 - 1) (by omega) (by decide) hp_left hp_right

/-- **Universal Period-3 (`001`) Right-Hand Drive Exclusion (`no_periodic_universal_period3_001_right_drive`):**
For ANY column `x0 : Int` in the weight-1 Period-3 `001` state, the 2-bit right-neighbor drive
stream `(cell (3 * k) (x0 + 1), cell (3 * k + 1) (x0 + 1))` can NEVER be eventually periodic
with any period `M > 0`. -/
theorem no_periodic_universal_period3_001_right_drive (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (hva : ∀ k : Nat, K1 ≤ k → cell (3 * (k + M)) (x0 + 1) = cell (3 * k) (x0 + 1))
    (hvb : ∀ k : Nat, K1 ≤ k → cell (3 * (k + M) + 1) (x0 + 1) = cell (3 * k + 1) (x0 + 1)) :
    False := by
  apply no_periodic_universal_period3_001_window K0 (K0 + K1) M x0 hM hper3
  · intro k hk
    rw [(period3_001_col_minus1_phases K0 x0 hper3 (k + M) (by omega)).1,
        (period3_001_col_minus1_phases K0 x0 hper3 k (by omega)).1,
        hva k (by omega)]
  · intro k hk
    rw [(period3_001_col_minus1_phases K0 x0 hper3 (k + M) (by omega)).2.1,
        (period3_001_col_minus1_phases K0 x0 hper3 k (by omega)).2.1,
        hvb k (by omega)]

/-! ### 6. Theoretical Closure Interface: Single-Column Faded-Memory Contraction -/

/-- **Upgraded All-Period Faded-Memory Periodicity Hypothesis (`SingleColumnFadedMemoryPeriodicity`):**
Because `no_two_periodic_columns_any_periods` unconditionally rules out any two adjacent periodic
columns for arbitrary periods `(Q, P)`, the faded-memory contraction / finite-state reservoir
(`3^6 = 729` modes or `fluxTrajectory ≤ 50`) does not need to contract the left neighbor `x0 - 1`
all the way to zero discrepancy (`d = false`); it suffices that a periodic column `x0` of period
`P > 0` traps its left neighbor `x0 - 1` into ANY eventually periodic attractor of period `Q > 0`. -/
structure SingleColumnFadedMemoryPeriodicity : Prop where
  step_periodic :
    ∀ (T0 P : Nat) (x0 : Int),
      0 < P →
      ColPeriodic T0 P x0 →
      ∃ T1 Q : Nat, 0 < Q ∧ ColPeriodic T1 Q (x0 - 1)

/-- **All-Period Single-Column Closure (`all_periods_single_column_closure`):**
Under `SingleColumnFadedMemoryPeriodicity`, no column `x0` can ever become periodic of any
period `P > 0` from any time `T0` onward. -/
theorem all_periods_single_column_closure
    (h : SingleColumnFadedMemoryPeriodicity)
    (T0 P : Nat) (x0 : Int) (hP : 0 < P)
    (hcol : ColPeriodic T0 P x0) :
    False := by
  rcases h.step_periodic T0 P x0 hP hcol with ⟨T1, Q, hQ, hleft⟩
  have hright : ColPeriodic T0 P ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    exact hcol t ht
  exact no_two_periodic_columns_any_periods T1 T0 Q P (x0 - 1) hQ hP hleft hright

/-- **All-Period Center-Column Closure (`all_periods_center_column_closure`):**
Under `SingleColumnFadedMemoryPeriodicity`, the center column `x = 0` can never become
periodic with any period `P > 0` from any time `T0` onward (Problem 1 for all periods `P ≥ 1`). -/
theorem all_periods_center_column_closure
    (h : SingleColumnFadedMemoryPeriodicity)
    (T0 P : Nat) (hP : 0 < P)
    (hcenter : ColPeriodic T0 P 0) :
    False :=
  all_periods_single_column_closure h T0 P 0 hP hcenter

/-- **Direct Bridge to Official Wolfram `Problem1` (`problem1_of_faded_memory_periodicity`):**
Under `SingleColumnFadedMemoryPeriodicity`, the official Wolfram Rule 30 Prize `Problem1`
(`¬ EventuallyPeriodic center`) holds unconditionally across all periods `P ≥ 1`. -/
theorem problem1_of_faded_memory_periodicity
    (h : SingleColumnFadedMemoryPeriodicity) :
    Ruliology.CellularAutomata.Rule30Prize.Problem1 := by
  rintro ⟨T0, P, hP, hper⟩
  exact all_periods_center_column_closure h T0 P hP hper

/-- **Single-Column Faded-Memory Contraction Hypothesis (`SingleColumnFadedMemoryContraction`):**
Formalizes the theoretical bridge step: if a single column `x0` has zero Ether discrepancy
from `T0` onward (`∀ t ≥ T0, d t x0 = false`), the gated shield/window transfer operator
cannot sustain non-zero residual window bits against the left-cone vacuum wall `x < -t`,
so the adjacent column `x0 - 1` must also eventually stabilize to zero discrepancy
from some time `T1 ≥ T0` onward. -/
def SingleColumnFadedMemoryContraction : Prop :=
  ∀ (T0 : Nat) (x0 : Int),
    (∀ t : Nat, T0 ≤ t → d t x0 = false) →
    ∃ T1 : Nat, T0 ≤ T1 ∧ ∀ t : Nat, T1 ≤ t → d t (x0 - 1) = false

/-- Under `SingleColumnFadedMemoryContraction`, no single column `x0` can ever stabilize
to the Ether from any time `T0` onward. -/
theorem single_column_closure_of_contraction
    (hcontract : SingleColumnFadedMemoryContraction)
    (T0 : Nat) (x0 : Int)
    (hcol : ∀ t : Nat, T0 ≤ t → d t x0 = false) :
    False := by
  rcases hcontract T0 x0 hcol with ⟨T1, hT01, hcol_left⟩
  have hcol_right : ∀ t : Nat, T1 ≤ t → d t ((x0 - 1) + 1) = false := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    exact hcol t (by omega)
  exact part_A_no_two_ether_columns T1 (x0 - 1) (fun t ht => ⟨hcol_left t ht, hcol_right t ht⟩)

/-- **Period-4 (`0011`) Column 5 Closure under Faded-Memory Contraction:**
If `SingleColumnFadedMemoryContraction` holds, Column 5 can never stabilize to the
Period-4 `0011` Ether from any time `T0` onward. -/
theorem period4_col5_closure_of_contraction
    (hcontract : SingleColumnFadedMemoryContraction)
    (T0 : Nat) (hcol5 : ∀ t : Nat, T0 ≤ t → d t 5 = false) :
    False :=
  single_column_closure_of_contraction hcontract T0 5 hcol5

/-- **Period-2 (`0101`) Column 1 Closure under Faded-Memory Contraction:**
If `SingleColumnFadedMemoryContraction` holds, Column 1 can never stabilize to the
Period-2 `0101` Ether from any time `T0` onward. -/
theorem period2_col1_closure_of_contraction
    (hcontract : SingleColumnFadedMemoryContraction)
    (T0 : Nat) (hcol1 : ∀ t : Nat, T0 ≤ t → d t 1 = false) :
    False :=
  single_column_closure_of_contraction hcontract T0 1 hcol1

/-! ### 6.2 Unconditional Aperiodic Antithetic Dipoles & Light-Cone Pinning -/

/-- **Universal Period-2 (`0101`) Aperiodic Antithetic Dipoles (`period2_aperiodic_dipole`):**
Without any periodicity or pattern assumption on the window stream `u_m = cell (2 * m) (x0 - 1)`,
every block `m ≥ M0` forces two adjacent diagonal pairs of spacetime cells to be exact boolean
negations of each other (`cell (2 * m) (x0 - 3) = !(cell (2 * m + 1) (x0 - 2))` and
`cell (2 * m + 3) (x0 - 5) = !(cell (2 * m + 1) (x0 - 4))`). -/
theorem period2_aperiodic_dipole
    (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m) :
    cell (2 * m) (x0 - 3) = !(cell (2 * m + 1) (x0 - 2)) ∧
    cell (2 * m + 3) (x0 - 5) = !(cell (2 * m + 1) (x0 - 4)) := by
  refine ⟨?_, ?_⟩
  · have h3 := (period2_col_minus3_pair_doubling M0 x0 hper2 m hm).1
    have h2 := (period2_col_minus2_phases M0 x0 hper2 m hm).2
    rw [h3, h2]
    cases cell (2 * m + 2) (x0 - 1) <;> rfl
  · have h5 := (period2_col_minus5_phases M0 x0 hper2 (m + 1) (by omega)).2
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
        show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h5
    have h4 := (period2_col_minus4_phases M0 x0 hper2 m hm).2
    rw [h5, h4]
    cases cell (2 * m + 4) (x0 - 1) <;> rfl

/-- **Universal Period-4 (`0011`) Aperiodic Antithetic Dipole (`period4_aperiodic_dipole`):**
Without any periodicity or pattern assumption on the 2-bit window stream `(A_k, B_k)`, every block
`k ≥ K0` forces the adjacent diagonal pair `(4 * k + 3, x0 - 5)` and `(4 * k + 4, x0 - 4)` to be
exact boolean negations (`!A_{k+1}` vs `A_{k+1}`). -/
theorem period4_aperiodic_dipole
    (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k + 3) (x0 - 5) = !(cell (4 * k + 4) (x0 - 4)) := by
  have h5 := (period4_col_minus5_phases K0 x0 hper4 k hk).2.2.2
  have h4 := (period4_col_minus4_phases K0 x0 hper4 (k + 1) (by omega)).1
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h4
  rw [h5, h4]

/-- **Universal Period-3 (`011`) Aperiodic Antithetic Dipole (`period3_011_aperiodic_dipole`):**
Without any periodicity or pattern assumption on the window stream `w_k = cell (3 * k) (x0 - 1)`,
every block `k ≥ K0` forces the adjacent diagonal pair `(3 * k, x0 - 7)` and `(3 * k + 1, x0 - 6)`
to be exact boolean negations (`!w_{k+2}` vs `w_{k+2}`). -/
theorem period3_011_aperiodic_dipole
    (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 7) = !(cell (3 * k + 1) (x0 - 6)) := by
  have h7 := (period3_011_col_minus7_phases K0 x0 hper3 k hk).1
  have h6 := (period3_011_col_minus6_phases K0 x0 hper3 k hk).2.1
  rw [h7, h6]

/-- **Universal Period-3 (`001`) Aperiodic Antithetic Dipole (`period3_001_aperiodic_dipole`):**
Without any periodicity or pattern assumption on the 2-bit window stream `(p_k, q_k)`, every block
`k ≥ K0` forces the adjacent diagonal pair `(3 * k, x0 - 4)` and `(3 * k + 1, x0 - 3)` to be
exact boolean negations (`!p_{k+1}` vs `p_{k+1}`). -/
theorem period3_001_aperiodic_dipole
    (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (3 * k) (x0 - 4) = !(cell (3 * k + 1) (x0 - 3)) := by
  have h4 := (period3_001_col_minus4_phases K0 x0 hper3 k hk).1
  have h3 := (period3_001_col_minus3_phases K0 x0 hper3 k hk).2.1
  rw [h4, h3]

/-- **Unconditional Period-2 (`0101`) Light-Cone Extinction (`no_period2_outside_cone`):**
No column `x0 : Int` can enter the Period-2 `0101` regime at any block `m ≥ M0` where `(2 * m + 1, x0 - 1)`
lies outside the active light cone (`x0 - 1 < -(2 * m + 1)` or `2 * m + 1 < x0 - 1`), with zero
hypotheses on the window stream. -/
theorem no_period2_outside_cone
    (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m)
    (hcone : x0 - 1 < -((2 * m + 1 : Nat) : Int) ∨ ((2 * m + 1 : Nat) : Int) < x0 - 1) :
    False := by
  have htrue := period2_col_minus1_odd M0 x0 hper2 m hm
  rcases hcone with hlt | hgt
  · have hfalse := cell_eq_false_of_lt (2 * m + 1) (x0 - 1) hlt
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · have hfalse := cell_eq_false_of_gt (2 * m + 1) (x0 - 1) hgt
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- **Unconditional Period-4 (`0011`) Light-Cone Extinction (`no_period4_outside_cone`):**
No column `x0 : Int` can enter the Period-4 `0011` regime at any block `k ≥ K0` where `(4 * k + 3, x0 - 4)`
lies outside the active light cone (`x0 - 4 < -(4 * k + 3)` or `4 * k + 3 < x0 - 4`), with zero
hypotheses on the 2-bit window stream. -/
theorem no_period4_outside_cone
    (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k)
    (hcone : x0 - 4 < -((4 * k + 3 : Nat) : Int) ∨ ((4 * k + 3 : Nat) : Int) < x0 - 4) :
    False := by
  have htrue := (period4_col_minus4_phases K0 x0 hper4 k hk).2.2.2
  rcases hcone with hlt | hgt
  · have hfalse := cell_eq_false_of_lt (4 * k + 3) (x0 - 4) hlt
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · have hfalse := cell_eq_false_of_gt (4 * k + 3) (x0 - 4) hgt
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- **Unconditional Period-3 (`011`) Light-Cone Extinction (`no_period3_011_outside_cone`):**
No column `x0 : Int` can enter the weight-2 Period-3 `011` regime at any block `k ≥ K0` where
`(3 * k + 1, x0 - 8)` lies outside the active light cone (`x0 - 8 < -(3 * k + 1)` or
`3 * k + 1 < x0 - 8`), with zero hypotheses on the window stream. -/
theorem no_period3_011_outside_cone
    (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k)
    (hcone : x0 - 8 < -((3 * k + 1 : Nat) : Int) ∨ ((3 * k + 1 : Nat) : Int) < x0 - 8) :
    False := by
  have htrue := (period3_011_col_minus8_phases K0 x0 hper3 k hk).2.1
  rcases hcone with hlt | hgt
  · have hfalse := cell_eq_false_of_lt (3 * k + 1) (x0 - 8) hlt
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · have hfalse := cell_eq_false_of_gt (3 * k + 1) (x0 - 8) hgt
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- **Unconditional Period-3 (`001`) Dipole Light-Cone Extinction (`no_period3_001_dipole_outside_cone`):**
Even though Layer 4 of the weight-1 Period-3 `001` cascade locks `cell (3 * k + 2) (x0 - 4) = false`
(which matches the vacuum), the aperiodic antithetic dipole `cell (3 * k) (x0 - 4) = !(cell (3 * k + 1) (x0 - 3))`
cannot have both of its poles in the `false` vacuum outside the light cone (`x0 - 3 < -(3 * k + 1)`
or `3 * k + 1 < x0 - 4`), ruling out early onset with zero hypotheses on the 2-bit window stream. -/
theorem no_period3_001_dipole_outside_cone
    (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k)
    (hcone : x0 - 3 < -((3 * k + 1 : Nat) : Int) ∨ ((3 * k + 1 : Nat) : Int) < x0 - 4) :
    False := by
  have hdip := period3_001_aperiodic_dipole K0 x0 hper3 k hk
  rcases hcone with hlt | hgt
  · have hf4 := cell_eq_false_of_lt (3 * k) (x0 - 4) (by omega)
    have hf3 := cell_eq_false_of_lt (3 * k + 1) (x0 - 3) hlt
    rw [hf4, hf3] at hdip
    exact Bool.noConfusion hdip
  · have hf4 := cell_eq_false_of_gt (3 * k) (x0 - 4) (by omega)
    have hf3 := cell_eq_false_of_gt (3 * k + 1) (x0 - 3) (by omega)
    rw [hf4, hf3] at hdip
    exact Bool.noConfusion hdip

/-- **Vacuum Window Pinning for Period-3 (`001`) (`period3_001_vacuum_window_pinning`):**
Whenever `(3 * k, x0 - 4)` lies in the left vacuum (`x0 - 4 < -3 * k`), Layer 4 of the Period-3
`001` cascade (`cell (3 * k) (x0 - 4) = !(cell (3 * k + 3) (x0 - 1))`) unconditionally pins the
future window bit `p_{k+1} = cell (3 * k + 3) (x0 - 1)` to `true`. -/
theorem period3_001_vacuum_window_pinning
    (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = false ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k)
    (hvac : x0 - 4 < -((3 * k : Nat) : Int)) :
    cell (3 * k + 3) (x0 - 1) = true := by
  have h4 := (period3_001_col_minus4_phases K0 x0 hper3 k hk).1
  have hfalse := cell_eq_false_of_lt (3 * k) (x0 - 4) hvac
  rw [hfalse] at h4
  revert h4
  cases cell (3 * k + 3) (x0 - 1) <;> decide

/-- **Vacuum Window Pinning for Period-3 (`011`) (`period3_011_vacuum_window_pinning`):**
Whenever `(3 * k, x0 - 7)` lies in the left vacuum (`x0 - 7 < -3 * k`), Layer 7 of the Period-3
`011` cascade (`cell (3 * k) (x0 - 7) = !(cell (3 * k + 6) (x0 - 1))`) unconditionally pins the
future window bit `w_{k+2} = cell (3 * k + 6) (x0 - 1)` to `true`. -/
theorem period3_011_vacuum_window_pinning
    (K0 : Nat) (x0 : Int)
    (hper3 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) x0 = false ∧ cell (3 * k + 1) x0 = true ∧ cell (3 * k + 2) x0 = true)
    (k : Nat) (hk : K0 ≤ k)
    (hvac : x0 - 7 < -((3 * k : Nat) : Int)) :
    cell (3 * k + 6) (x0 - 1) = true := by
  have h7 := (period3_011_col_minus7_phases K0 x0 hper3 k hk).1
  have hfalse := cell_eq_false_of_lt (3 * k) (x0 - 7) hvac
  rw [hfalse] at h7
  revert h7
  cases cell (3 * k + 6) (x0 - 1) <;> decide

/-- **Vacuum Window Pinning for Period-4 (`0011`) (`period4_vacuum_window_pinning`):**
Whenever `(4 * k + 3, x0 - 5)` lies in the left vacuum (`x0 - 5 < -(4 * k + 3)`), Layer 5 of the
Period-4 `0011` cascade (`cell (4 * k + 3) (x0 - 5) = !(cell (4 * k + 4) (x0 - 1))`) unconditionally
pins the future window bit `A_{k+1} = cell (4 * k + 4) (x0 - 1)` to `true`. -/
theorem period4_vacuum_window_pinning
    (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k)
    (hvac : x0 - 5 < -((4 * k + 3 : Nat) : Int)) :
    cell (4 * k + 4) (x0 - 1) = true := by
  have h5 := (period4_col_minus5_phases K0 x0 hper4 k hk).2.2.2
  have hfalse := cell_eq_false_of_lt (4 * k + 3) (x0 - 5) hvac
  rw [hfalse] at h5
  revert h5
  cases cell (4 * k + 4) (x0 - 1) <;> decide

/-- **Vacuum Window Pinning for Period-2 (`0101`) (`period2_vacuum_window_pinning`):**
Whenever `(2 * m + 1, x0 - 4)` lies in the left vacuum (`x0 - 4 < -(2 * m + 1)`), Layer 4 of the
Period-2 `0101` cascade (`cell (2 * m + 1) (x0 - 4) = !(cell (2 * m + 4) (x0 - 1))`) unconditionally
pins the future window bit `u_{m+2} = cell (2 * m + 4) (x0 - 1)` to `true`. -/
theorem period2_vacuum_window_pinning
    (M0 : Nat) (x0 : Int)
    (hper2 : ∀ m : Nat, M0 ≤ m → cell (2 * m) x0 = false ∧ cell (2 * m + 1) x0 = true)
    (m : Nat) (hm : M0 ≤ m)
    (hvac : x0 - 4 < -((2 * m + 1 : Nat) : Int)) :
    cell (2 * m + 4) (x0 - 1) = true := by
  have h4 := (period2_col_minus4_phases M0 x0 hper2 m hm).2
  have hfalse := cell_eq_false_of_lt (2 * m + 1) (x0 - 4) hvac
  rw [hfalse] at h4
  revert h4
  cases cell (2 * m + 4) (x0 - 1) <;> decide

/-! ### 6.4 Right-Coupled Period-4 (`0011`) Skeleton Collapse (Layers 2 to 8) -/

/-- **Right-Coupled Period-4 (`0011`) Skeleton Collapse at Layers 2–5 (`period4_0011_skeleton_col_minus2_to_minus5_collapse`):**
When a Period-4 (`0011`) column at `x0` satisfies the right-half skeleton condition
`hB : ∀ k ≥ K0, cell (4 * k + 1) (x0 - 1) = false` (proved to hold eventually at `x0 = 0` by
`Rule30PeriodFourSkeleton.skeleton_0011_explicit`), every quadratic interaction between `A_k` and `B_k`
in Layers 2 through 5 vanishes, collapsing Columns `x0 - 2` through `x0 - 5` to pure 1-bit affine
functions of `A_k = cell (4 * k) (x0 - 1)`:
- **Layer 2 (`x0 - 2`):** `(A_k, false, false, !A_{k+1})`
- **Layer 3 (`x0 - 3`):** `(A_k, false, !A_{k+1}, !A_{k+1})`
- **Layer 4 (`x0 - 4`):** `(A_k, !A_{k+1}, false, true)`
- **Layer 5 (`x0 - 5`):** `(!(xor A_{k+1} A_k), !A_{k+1}, A_{k+1}, !A_{k+1})`. -/
theorem period4_0011_skeleton_col_minus2_to_minus5_collapse
    (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (hB : ∀ k : Nat, K0 ≤ k → cell (4 * k + 1) (x0 - 1) = false)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 2) = cell (4 * k) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 2) = false ∧
     cell (4 * k + 2) (x0 - 2) = false ∧
     cell (4 * k + 3) (x0 - 2) = !(cell (4 * k + 4) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 3) = cell (4 * k) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 3) = false ∧
     cell (4 * k + 2) (x0 - 3) = !(cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 3) (x0 - 3) = !(cell (4 * k + 4) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 4) = cell (4 * k) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 4) = !(cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 2) (x0 - 4) = false ∧
     cell (4 * k + 3) (x0 - 4) = true) ∧
    (cell (4 * k) (x0 - 5) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k) (x0 - 1))) ∧
     cell (4 * k + 1) (x0 - 5) = !(cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 2) (x0 - 5) = cell (4 * k + 4) (x0 - 1) ∧
     cell (4 * k + 3) (x0 - 5) = !(cell (4 * k + 4) (x0 - 1))) := by
  have hb0 : cell (4 * k + 1) (x0 - 1) = false := hB k hk
  have hb1 : cell (4 * k + 5) (x0 - 1) = false := by
    rw [show 4 * k + 5 = 4 * (k + 1) + 1 by omega]
    exact hB (k + 1) (by omega)
  rcases period4_col_minus2_phases K0 x0 hper4 k hk with ⟨h2_0, h2_1, h2_2, h2_3⟩
  rcases period4_col_minus3_phases K0 x0 hper4 k hk with ⟨h3_0, h3_1, h3_2, h3_3⟩
  rcases period4_col_minus4_phases K0 x0 hper4 k hk with ⟨h4_0, h4_1, h4_2, h4_3⟩
  rcases period4_col_minus5_phases K0 x0 hper4 k hk with ⟨h5_0, h5_1, h5_2, h5_3⟩
  rw [hb0] at h2_0 h2_1 h3_0 h3_1 h4_1 h5_0 h5_1
  rw [hb1] at h3_3 h4_2 h5_1 h5_2
  refine ⟨⟨?_, h2_1, h2_2, h2_3⟩, ⟨?_, h3_1, h3_2, ?_⟩, ⟨h4_0, ?_, h4_2, h4_3⟩, ⟨?_, ?_, ?_, h5_3⟩⟩
  · rw [h2_0]; cases (cell (4 * k) (x0 - 1)) <;> rfl
  · rw [h3_0]; cases (cell (4 * k) (x0 - 1)) <;> rfl
  · rw [h3_3]; cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  · rw [h4_1]; cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  · rw [h5_0]; cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k) (x0 - 1)) <;> rfl
  · rw [h5_1]; cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  · rw [h5_2]; cases (cell (4 * k + 4) (x0 - 1)) <;> rfl

/-- **Right-Coupled Period-4 (`0011`) Skeleton Collapse at Layers 6–7 (`period4_0011_skeleton_col_minus6_and_minus7_collapse`):**
Under `hper4` and the right-half skeleton condition `hB : ∀ k ≥ K0, cell (4 * k + 1) (x0 - 1) = false`,
Columns `x0 - 6` and `x0 - 7` acquire **two unconditional constant phases each** for ANY sequence
`A_k = cell (4 * k) (x0 - 1)` (without assuming the chiral Chair state on `A_k`):
- **Layer 6 (`x0 - 6`):** `(A_k && A_{k+1}, true, true, xor A_{k+1} A_{k+2})`
- **Layer 7 (`x0 - 7`):** `(xor A_k A_{k+1}, false, !(xor A_{k+1} A_{k+2}), true)`. -/
theorem period4_0011_skeleton_col_minus6_and_minus7_collapse
    (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (hB : ∀ k : Nat, K0 ≤ k → cell (4 * k + 1) (x0 - 1) = false)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 6) = (cell (4 * k) (x0 - 1) && cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 1) (x0 - 6) = true ∧
     cell (4 * k + 2) (x0 - 6) = true ∧
     cell (4 * k + 3) (x0 - 6) = xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 7) = xor (cell (4 * k) (x0 - 1)) (cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 1) (x0 - 7) = false ∧
     cell (4 * k + 2) (x0 - 7) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1))) ∧
     cell (4 * k + 3) (x0 - 7) = true) := by
  rcases period4_0011_skeleton_col_minus2_to_minus5_collapse K0 x0 hper4 hB k hk with
    ⟨_, _, ⟨h4_0, h4_1, h4_2, h4_3⟩, ⟨h5_0, h5_1, h5_2, h5_3⟩⟩
  rcases period4_0011_skeleton_col_minus2_to_minus5_collapse K0 x0 hper4 hB (k + 1) (by omega) with
    ⟨_, _, ⟨h4_4, h4_5, _, _⟩, ⟨h5_4, h5_5, _, _⟩⟩
  rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega] at h4_5 h5_4 h5_5
  rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h4_5 h5_5
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h4_4 h5_4
  have h6_0 : cell (4 * k) (x0 - 6) = (cell (4 * k) (x0 - 1) && cell (4 * k + 4) (x0 - 1)) := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega, h5_1, h5_0, h4_0]
    cases (cell (4 * k) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h6_1 : cell (4 * k + 1) (x0 - 6) = true := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h5_2, h5_1, h4_1]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h6_2 : cell (4 * k + 2) (x0 - 6) = true := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h5_3, h5_2, h4_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h6_3 : cell (4 * k + 3) (x0 - 6) = xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1)) := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h5_4, h5_3, h4_3]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  have h6_4 : cell (4 * k + 4) (x0 - 6) = (cell (4 * k + 4) (x0 - 1) && cell (4 * k + 8) (x0 - 1)) := by
    rw [show 4 * k + 4 = 4 * (k + 1) by omega,
        show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * (k + 1)) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
        show 4 * (k + 1) = 4 * k + 4 by omega, h5_5, h5_4, h4_4]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  have h7_0 : cell (4 * k) (x0 - 7) = xor (cell (4 * k) (x0 - 1)) (cell (4 * k + 4) (x0 - 1)) := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega, h6_1, h6_0, h5_0]
    cases (cell (4 * k) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h7_1 : cell (4 * k + 1) (x0 - 7) = false := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_of_true (4 * k + 1) (x0 - 6) h6_1,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h6_2]
    rfl
  have h7_2 : cell (4 * k + 2) (x0 - 7) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1))) := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_of_true (4 * k + 2) (x0 - 6) h6_2,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h6_3]
  have h7_3 : cell (4 * k + 3) (x0 - 7) = true := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h6_4, h6_3, h5_3]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  exact ⟨⟨h6_0, h6_1, h6_2, h6_3⟩, ⟨h7_0, h7_1, h7_2, h7_3⟩⟩

/-- **Right-Coupled Period-4 (`0011`) Layer 8 & Second Aperiodic Antithetic Dipole (`period4_0011_skeleton_col_minus8_and_second_dipole`):**
Under `hper4` and `hB : ∀ k ≥ K0, cell (4 * k + 1) (x0 - 1) = false`, Column `x0 - 8` collapses to
`(A_k || A_{k+1}, xor A_{k+1} A_{k+2}, false, !(xor A_{k+1} A_{k+2}))`, creating a **second aperiodic
antithetic dipole** at `(x0 - 8, x0 - 7)` on the differential parity `xor A_{k+1} A_{k+2}`:
`cell (4 * k + 2) (x0 - 7) = !(cell (4 * k + 1) (x0 - 8))` for every `k ≥ K0`! -/
theorem period4_0011_skeleton_col_minus8_and_second_dipole
    (K0 : Nat) (x0 : Int)
    (hper4 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (hB : ∀ k : Nat, K0 ≤ k → cell (4 * k + 1) (x0 - 1) = false)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 8) = (cell (4 * k) (x0 - 1) || cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 1) (x0 - 8) = xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1)) ∧
     cell (4 * k + 2) (x0 - 8) = false ∧
     cell (4 * k + 3) (x0 - 8) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1)))) ∧
    cell (4 * k + 2) (x0 - 7) = !(cell (4 * k + 1) (x0 - 8)) := by
  rcases period4_0011_skeleton_col_minus6_and_minus7_collapse K0 x0 hper4 hB k hk with
    ⟨⟨h6_0, h6_1, h6_2, h6_3⟩, ⟨h7_0, h7_1, h7_2, h7_3⟩⟩
  rcases period4_0011_skeleton_col_minus6_and_minus7_collapse K0 x0 hper4 hB (k + 1) (by omega) with
    ⟨_, ⟨h7_4, _, _, _⟩⟩
  rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at h7_4
  have h8_0 : cell (4 * k) (x0 - 8) = (cell (4 * k) (x0 - 1) || cell (4 * k + 4) (x0 - 1)) := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega, h7_1, h7_0, h6_0]
    cases (cell (4 * k) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h8_1 : cell (4 * k + 1) (x0 - 8) = xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1)) := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h7_2, h7_1, h6_1]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  have h8_2 : cell (4 * k + 2) (x0 - 8) = false := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h7_3, h7_2, h6_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  have h8_3 : cell (4 * k + 3) (x0 - 8) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k + 8) (x0 - 1))) := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_of_true (4 * k + 3) (x0 - 7) h7_3,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h7_4]
  have hdipole : cell (4 * k + 2) (x0 - 7) = !(cell (4 * k + 1) (x0 - 8)) := by
    rw [h7_2, h8_1]
  exact ⟨⟨h8_0, h8_1, h8_2, h8_3⟩, hdipole⟩

/-! ### 6.5 Period-4 (`0001` and `0111`) Right-Coupled Skeleton Cascades -/

/-- **Period-4 (`0001`) Layer 2 (`period4_0001_skeleton_col_minus2`):**
Under `hper4_0001` at `x0` and the right-coupled skeleton lock `hskel` on `x0 - 1`
(`cell (4 * k) (x0 - 1) = false`, `cell (4 * k + 2) (x0 - 1) = false`, `cell (4 * k + 3) (x0 - 1) = true`),
Column `x0 - 2` has the 1-bit profile `(b_k, b_k, true, true)` where `b_k = cell (4 * k + 1) (x0 - 1)`. -/
theorem period4_0001_skeleton_col_minus2
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 2) = cell (4 * k + 1) (x0 - 1) ∧
    cell (4 * k + 1) (x0 - 2) = cell (4 * k + 1) (x0 - 1) ∧
    cell (4 * k + 2) (x0 - 2) = true ∧
    cell (4 * k + 3) (x0 - 2) = true := by
  rcases hper4_0001 k hk with ⟨hc0, hc1, hc2, _⟩
  rcases hskel k hk with ⟨hs0, hs2, hs3⟩
  rcases hskel (k + 1) (by omega) with ⟨hs4, _, _⟩
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at hs4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega, hs0, hc0]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, hs2, hc1]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 1),
        show (x0 - 1) + 1 = x0 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, hs3, hs2, hc2]
    rfl
  · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
        cell_left_of_true (4 * k + 3) (x0 - 1) hs3,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, hs4]
    rfl

/-- **Period-4 (`0001`) Layer 3 (`period4_0001_skeleton_col_minus3`):**
Column `x0 - 3` has the profile `(false, !b_k, false, !b_{k+1})`. -/
theorem period4_0001_skeleton_col_minus3
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 3) = false ∧
    cell (4 * k + 1) (x0 - 3) = !(cell (4 * k + 1) (x0 - 1)) ∧
    cell (4 * k + 2) (x0 - 3) = false ∧
    cell (4 * k + 3) (x0 - 3) = !(cell (4 * k + 5) (x0 - 1)) := by
  rcases hskel k hk with ⟨hs0, _, _⟩
  rcases period4_0001_skeleton_col_minus2 K0 x0 hper4_0001 hskel k hk with ⟨h2_0, h2_1, h2_2, h2_3⟩
  rcases period4_0001_skeleton_col_minus2 K0 x0 hper4_0001 hskel (k + 1) (by omega) with ⟨h2_4, _, _, _⟩
  rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at h2_4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega, h2_1, h2_0, hs0]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 2),
        show (x0 - 2) + 1 = x0 - 1 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h2_2, h2_1]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_of_true (4 * k + 2) (x0 - 2) h2_2,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h2_3]
    rfl
  · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
        cell_left_of_true (4 * k + 3) (x0 - 2) h2_3,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h2_4]

/-- **Period-4 (`0001`) Layer 4 (`period4_0001_skeleton_col_minus4`):**
Column `x0 - 4` has three unconditional `true` phases: `(true, true, b_{k+1}, true)`. -/
theorem period4_0001_skeleton_col_minus4
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 4) = true ∧
    cell (4 * k + 1) (x0 - 4) = true ∧
    cell (4 * k + 2) (x0 - 4) = cell (4 * k + 5) (x0 - 1) ∧
    cell (4 * k + 3) (x0 - 4) = true := by
  rcases period4_0001_skeleton_col_minus2 K0 x0 hper4_0001 hskel k hk with ⟨h2_0, h2_1, h2_2, h2_3⟩
  rcases period4_0001_skeleton_col_minus3 K0 x0 hper4_0001 hskel k hk with ⟨h3_0, h3_1, h3_2, h3_3⟩
  rcases period4_0001_skeleton_col_minus3 K0 x0 hper4_0001 hskel (k + 1) (by omega) with ⟨h3_4, _, _, _⟩
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h3_4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega, h3_1, h3_0, h2_0]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h3_2, h3_1, h2_1]
    cases (cell (4 * k + 1) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h3_3, h3_2, h2_2]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  · rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h3_4, h3_3, h2_3]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl

/-- **Period-4 (`0001`) Layer 5 (`period4_0001_skeleton_col_minus5`):**
Column `x0 - 5` has the profile `(false, !b_{k+1}, !b_{k+1}, false)`. -/
theorem period4_0001_skeleton_col_minus5
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 5) = false ∧
    cell (4 * k + 1) (x0 - 5) = !(cell (4 * k + 5) (x0 - 1)) ∧
    cell (4 * k + 2) (x0 - 5) = !(cell (4 * k + 5) (x0 - 1)) ∧
    cell (4 * k + 3) (x0 - 5) = false := by
  rcases period4_0001_skeleton_col_minus3 K0 x0 hper4_0001 hskel k hk with ⟨_, _, h3_2, _⟩
  rcases period4_0001_skeleton_col_minus4 K0 x0 hper4_0001 hskel k hk with ⟨h4_0, h4_1, h4_2, h4_3⟩
  rcases period4_0001_skeleton_col_minus4 K0 x0 hper4_0001 hskel (k + 1) (by omega) with ⟨h4_4, _, _, _⟩
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h4_4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_of_true (4 * k) (x0 - 4) h4_0, h4_1]
    rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_of_true (4 * k + 1) (x0 - 4) h4_1,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h4_2]
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 4),
        show (x0 - 4) + 1 = x0 - 3 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h4_3, h4_2, h3_2]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
        cell_left_of_true (4 * k + 3) (x0 - 4) h4_3,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h4_4]
    rfl

/-- **Period-4 (`0001`) Right-Coupled Skeleton Cascade at Layers 2–5 (`period4_0001_skeleton_col_minus2_to_minus5`):**
Combined master theorem for Columns `x0 - 2` through `x0 - 5` of the `0001` cascade under `hskel`:
- **Layer 2 (`x0 - 2`):** `(b_k, b_k, true, true)`
- **Layer 3 (`x0 - 3`):** `(false, !b_k, false, !b_{k+1})`
- **Layer 4 (`x0 - 4`):** `(true, true, b_{k+1}, true)`
- **Layer 5 (`x0 - 5`):** `(false, !b_{k+1}, !b_{k+1}, false)`. -/
theorem period4_0001_skeleton_col_minus2_to_minus5
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 2) = cell (4 * k + 1) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 2) = cell (4 * k + 1) (x0 - 1) ∧
     cell (4 * k + 2) (x0 - 2) = true ∧
     cell (4 * k + 3) (x0 - 2) = true) ∧
    (cell (4 * k) (x0 - 3) = false ∧
     cell (4 * k + 1) (x0 - 3) = !(cell (4 * k + 1) (x0 - 1)) ∧
     cell (4 * k + 2) (x0 - 3) = false ∧
     cell (4 * k + 3) (x0 - 3) = !(cell (4 * k + 5) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 4) = true ∧
     cell (4 * k + 1) (x0 - 4) = true ∧
     cell (4 * k + 2) (x0 - 4) = cell (4 * k + 5) (x0 - 1) ∧
     cell (4 * k + 3) (x0 - 4) = true) ∧
    (cell (4 * k) (x0 - 5) = false ∧
     cell (4 * k + 1) (x0 - 5) = !(cell (4 * k + 5) (x0 - 1)) ∧
     cell (4 * k + 2) (x0 - 5) = !(cell (4 * k + 5) (x0 - 1)) ∧
     cell (4 * k + 3) (x0 - 5) = false) :=
  ⟨period4_0001_skeleton_col_minus2 K0 x0 hper4_0001 hskel k hk,
   period4_0001_skeleton_col_minus3 K0 x0 hper4_0001 hskel k hk,
   period4_0001_skeleton_col_minus4 K0 x0 hper4_0001 hskel k hk,
   period4_0001_skeleton_col_minus5 K0 x0 hper4_0001 hskel k hk⟩

/-- **Period-4 (`0001`) Layer 6 Time-Shifted Clone & Layer 7 Three-Phase Zero Collapse (`period4_0001_skeleton_col_minus6_clone_and_minus7_zero`):**
Under `hper4_0001` and `hskel`:
- **Layer 6 (`x0 - 6`):** `(b_{k+1}, b_{k+1}, true, true)` — an **exact 4-column time-shifted clone** of
  Column `x0 - 2` shifted by `+1` block (`cell (4 * k + r) (x0 - 6) = cell (4 * (k + 1) + r) (x0 - 2)` for `r ∈ {0, 1, 2, 3}`)!
- **Layer 7 (`x0 - 7`):** `(false, false, false, !b_{k+2})` — **three unconditional `false` phases** (`0, 1, 2`)! -/
theorem period4_0001_skeleton_col_minus6_clone_and_minus7_zero
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 6) = cell (4 * k + 5) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 6) = cell (4 * k + 5) (x0 - 1) ∧
     cell (4 * k + 2) (x0 - 6) = true ∧
     cell (4 * k + 3) (x0 - 6) = true) ∧
    (cell (4 * k) (x0 - 6) = cell (4 * (k + 1)) (x0 - 2) ∧
     cell (4 * k + 1) (x0 - 6) = cell (4 * (k + 1) + 1) (x0 - 2) ∧
     cell (4 * k + 2) (x0 - 6) = cell (4 * (k + 1) + 2) (x0 - 2) ∧
     cell (4 * k + 3) (x0 - 6) = cell (4 * (k + 1) + 3) (x0 - 2)) ∧
    (cell (4 * k) (x0 - 7) = false ∧
     cell (4 * k + 1) (x0 - 7) = false ∧
     cell (4 * k + 2) (x0 - 7) = false ∧
     cell (4 * k + 3) (x0 - 7) = !(cell (4 * k + 9) (x0 - 1))) := by
  rcases period4_0001_skeleton_col_minus4 K0 x0 hper4_0001 hskel k hk with ⟨h4_0, h4_1, h4_2, h4_3⟩
  rcases period4_0001_skeleton_col_minus5 K0 x0 hper4_0001 hskel k hk with ⟨h5_0, h5_1, h5_2, h5_3⟩
  rcases period4_0001_skeleton_col_minus4 K0 x0 hper4_0001 hskel (k + 1) (by omega) with ⟨h4_4, _, _, _⟩
  rcases period4_0001_skeleton_col_minus5 K0 x0 hper4_0001 hskel (k + 1) (by omega) with ⟨h5_4, h5_5, _, _⟩
  rcases period4_0001_skeleton_col_minus2 K0 x0 hper4_0001 hskel (k + 1) (by omega) with ⟨h2_4, h2_5, h2_6, h2_7⟩
  have h2_4' : cell (4 * (k + 1)) (x0 - 2) = cell (4 * k + 5) (x0 - 1) := by
    rw [h2_4, show 4 * (k + 1) + 1 = 4 * k + 5 by omega]
  have h2_5' : cell (4 * (k + 1) + 1) (x0 - 2) = cell (4 * k + 5) (x0 - 1) := by
    rw [h2_5, show 4 * (k + 1) + 1 = 4 * k + 5 by omega]
  rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
      show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h5_5
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h4_4 h5_4
  have h6_0 : cell (4 * k) (x0 - 6) = cell (4 * k + 5) (x0 - 1) := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega, h5_1, h5_0, h4_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h6_1 : cell (4 * k + 1) (x0 - 6) = cell (4 * k + 5) (x0 - 1) := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h5_2, h5_1, h4_1]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h6_2 : cell (4 * k + 2) (x0 - 6) = true := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h5_3, h5_2, h4_2]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h6_3 : cell (4 * k + 3) (x0 - 6) = true := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h5_4, h5_3, h4_3]
    rfl
  have h6_4 : cell (4 * k + 4) (x0 - 6) = cell (4 * k + 9) (x0 - 1) := by
    rw [show x0 - 6 = (x0 - 5) - 1 by omega,
        cell_left_inversion (4 * k + 4) (x0 - 5),
        show (x0 - 5) + 1 = x0 - 4 by omega,
        show 4 * k + 4 + 1 = 4 * k + 5 by omega, h5_5, h5_4, h4_4]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h7_0 : cell (4 * k) (x0 - 7) = false := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega, h6_1, h6_0, h5_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h7_1 : cell (4 * k + 1) (x0 - 7) = false := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h6_2, h6_1, h5_1]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h7_2 : cell (4 * k + 2) (x0 - 7) = false := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_of_true (4 * k + 2) (x0 - 6) h6_2,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h6_3]
    rfl
  have h7_3 : cell (4 * k + 3) (x0 - 7) = !(cell (4 * k + 9) (x0 - 1)) := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_of_true (4 * k + 3) (x0 - 6) h6_3,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h6_4]
  exact ⟨⟨h6_0, h6_1, h6_2, h6_3⟩,
         ⟨by rw [h6_0, h2_4'], by rw [h6_1, h2_5'], by rw [h6_2, h2_6], by rw [h6_3, h2_7]⟩,
         ⟨h7_0, h7_1, h7_2, h7_3⟩⟩

/-- **Period-4 (`0001`) Layers 8–10 & Golden-Ratio (`no11_0001`) Quadratic Annihilation (`period4_0001_skeleton_col_minus8_to_minus10_no11`):**
Under `hper4_0001` and `hskel`:
- **Layer 8 (`x0 - 8`):** `(b_{k+1}, b_{k+1}, b_{k+2}, true)`
- **Layer 9 (`x0 - 9`):** `(false, xor b_{k+1} b_{k+2}, !b_{k+2}, !b_{k+2})`
- **Layer 10 (`x0 - 10`):** Under the Golden-Ratio adjacent-ones exclusion
  `hno11 : (cell (4 * k + 5) (x0 - 1) && cell (4 * k + 9) (x0 - 1)) = false` (proved in `Rule30PeriodFourSkeleton.no11_0001`),
  the quadratic gate at `4 * k + 1` self-annihilates completely, yielding the pure 1-tap affine profile
  `(b_{k+2}, !b_{k+1}, b_{k+2}, true)`. -/
theorem period4_0001_skeleton_col_minus8_to_minus10_no11
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k)
    (hno11 : (cell (4 * k + 5) (x0 - 1) && cell (4 * k + 9) (x0 - 1)) = false) :
    (cell (4 * k) (x0 - 8) = cell (4 * k + 5) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 8) = cell (4 * k + 5) (x0 - 1) ∧
     cell (4 * k + 2) (x0 - 8) = cell (4 * k + 9) (x0 - 1) ∧
     cell (4 * k + 3) (x0 - 8) = true) ∧
    (cell (4 * k) (x0 - 9) = false ∧
     cell (4 * k + 1) (x0 - 9) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 9) (x0 - 1)) ∧
     cell (4 * k + 2) (x0 - 9) = !(cell (4 * k + 9) (x0 - 1)) ∧
     cell (4 * k + 3) (x0 - 9) = !(cell (4 * k + 9) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 10) = cell (4 * k + 9) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 10) = !(cell (4 * k + 5) (x0 - 1)) ∧
     cell (4 * k + 2) (x0 - 10) = cell (4 * k + 9) (x0 - 1) ∧
     cell (4 * k + 3) (x0 - 10) = true) := by
  rcases period4_0001_skeleton_col_minus6_clone_and_minus7_zero K0 x0 hper4_0001 hskel k hk with
    ⟨⟨h6_0, h6_1, h6_2, h6_3⟩, _, ⟨h7_0, h7_1, h7_2, h7_3⟩⟩
  rcases period4_0001_skeleton_col_minus6_clone_and_minus7_zero K0 x0 hper4_0001 hskel (k + 1) (by omega) with
    ⟨⟨h6_4, h6_5, _, _⟩, _, ⟨h7_4, h7_5, _, _⟩⟩
  rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega] at h6_4 h6_5
  rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h6_5 h7_5
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h6_4 h7_4
  have h8_0 : cell (4 * k) (x0 - 8) = cell (4 * k + 5) (x0 - 1) := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega, h7_1, h7_0, h6_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h8_1 : cell (4 * k + 1) (x0 - 8) = cell (4 * k + 5) (x0 - 1) := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h7_2, h7_1, h6_1]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h8_2 : cell (4 * k + 2) (x0 - 8) = cell (4 * k + 9) (x0 - 1) := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h7_3, h7_2, h6_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h8_3 : cell (4 * k + 3) (x0 - 8) = true := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h7_4, h7_3, h6_3]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h8_4 : cell (4 * k + 4) (x0 - 8) = cell (4 * k + 9) (x0 - 1) := by
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 4) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 4 + 1 = 4 * k + 5 by omega, h7_5, h7_4, h6_4]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h8_5 : cell (4 * k + 5) (x0 - 8) = cell (4 * k + 9) (x0 - 1) := by
    rcases period4_0001_skeleton_col_minus6_clone_and_minus7_zero K0 x0 hper4_0001 hskel (k + 1) (by omega) with
      ⟨_, _, ⟨_, _, h7_6, _⟩⟩
    rw [show 4 * (k + 1) + 2 = 4 * k + 6 by omega] at h7_6
    rw [show x0 - 8 = (x0 - 7) - 1 by omega,
        cell_left_inversion (4 * k + 5) (x0 - 7),
        show (x0 - 7) + 1 = x0 - 6 by omega,
        show 4 * k + 5 + 1 = 4 * k + 6 by omega, h7_6, h7_5, h6_5]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h9_0 : cell (4 * k) (x0 - 9) = false := by
    rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 8),
        show (x0 - 8) + 1 = x0 - 7 by omega, h8_1, h8_0, h7_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> rfl
  have h9_1 : cell (4 * k + 1) (x0 - 9) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 9) (x0 - 1)) := by
    rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 8),
        show (x0 - 8) + 1 = x0 - 7 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h8_2, h8_1, h7_1]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h9_2 : cell (4 * k + 2) (x0 - 9) = !(cell (4 * k + 9) (x0 - 1)) := by
    rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 8),
        show (x0 - 8) + 1 = x0 - 7 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h8_3, h8_2, h7_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h9_3 : cell (4 * k + 3) (x0 - 9) = !(cell (4 * k + 9) (x0 - 1)) := by
    rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_of_true (4 * k + 3) (x0 - 8) h8_3,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h8_4]
  have h9_4 : cell (4 * k + 4) (x0 - 9) = false := by
    rw [show x0 - 9 = (x0 - 8) - 1 by omega,
        cell_left_inversion (4 * k + 4) (x0 - 8),
        show (x0 - 8) + 1 = x0 - 7 by omega,
        show 4 * k + 4 + 1 = 4 * k + 5 by omega, h8_5, h8_4, h7_4]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h10_0 : cell (4 * k) (x0 - 10) = cell (4 * k + 9) (x0 - 1) := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega, h9_1, h9_0, h8_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h10_1 : cell (4 * k + 1) (x0 - 10) = !(cell (4 * k + 5) (x0 - 1)) := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h9_2, h9_1, h8_1]
    revert hno11
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> decide
  have h10_2 : cell (4 * k + 2) (x0 - 10) = cell (4 * k + 9) (x0 - 1) := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h9_3, h9_2, h8_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h10_3 : cell (4 * k + 3) (x0 - 10) = true := by
    rw [show x0 - 10 = (x0 - 9) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 9),
        show (x0 - 9) + 1 = x0 - 8 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h9_4, h9_3, h8_3]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  exact ⟨⟨h8_0, h8_1, h8_2, h8_3⟩, ⟨h9_0, h9_1, h9_2, h9_3⟩, ⟨h10_0, h10_1, h10_2, h10_3⟩⟩

/-- **Unconditional Period-4 (`0111`) Universal Cascade at Layers 1–4 (`period4_0111_col_minus1_to_minus4`):**
For ANY column `x0 : Int` in the weight-3 Period-4 `0111` state, the three `true` phases (`1, 2, 3`)
on `x0` unconditionally shield `x0 - 1` into `(a_k, false, false, true)` (with `a_k = cell (4 * k) (x0 - 1)`),
driving a pure 1-bit affine cascade through `x0 - 4`, where **three of the four phases collapse to `false`**:
- **Layer 1 (`x0 - 1`):** `(a_k, false, false, true)` (with `a_k = !(cell (4 * k) (x0 + 1))`)
- **Layer 2 (`x0 - 2`):** `(a_k, true, false, !a_{k+1})`
- **Layer 3 (`x0 - 3`):** `(!a_k, true, !a_{k+1}, !a_{k+1})`
- **Layer 4 (`x0 - 4`):** `(false, a_{k+1}, false, false)` (3 unconditional `false` phases!). -/
theorem period4_0111_col_minus1_to_minus4
    (K0 : Nat) (x0 : Int)
    (hper4_0111 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = true ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 1) = !(cell (4 * k) (x0 + 1)) ∧
     cell (4 * k + 1) (x0 - 1) = false ∧
     cell (4 * k + 2) (x0 - 1) = false ∧
     cell (4 * k + 3) (x0 - 1) = true) ∧
    (cell (4 * k) (x0 - 2) = cell (4 * k) (x0 - 1) ∧
     cell (4 * k + 1) (x0 - 2) = true ∧
     cell (4 * k + 2) (x0 - 2) = false ∧
     cell (4 * k + 3) (x0 - 2) = !(cell (4 * k + 4) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 3) = !(cell (4 * k) (x0 - 1)) ∧
     cell (4 * k + 1) (x0 - 3) = true ∧
     cell (4 * k + 2) (x0 - 3) = !(cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 3) (x0 - 3) = !(cell (4 * k + 4) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 4) = false ∧
     cell (4 * k + 1) (x0 - 4) = cell (4 * k + 4) (x0 - 1) ∧
     cell (4 * k + 2) (x0 - 4) = false ∧
     cell (4 * k + 3) (x0 - 4) = false) := by
  have hm1 : ∀ j : Nat, K0 ≤ j →
      cell (4 * j) (x0 - 1) = !(cell (4 * j) (x0 + 1)) ∧
      cell (4 * j + 1) (x0 - 1) = false ∧
      cell (4 * j + 2) (x0 - 1) = false ∧
      cell (4 * j + 3) (x0 - 1) = true := by
    intro j hj
    rcases hper4_0111 j hj with ⟨hc0, hc1, hc2, hc3⟩
    rcases hper4_0111 (j + 1) (by omega) with ⟨hc4, _, _, _⟩
    rw [show 4 * (j + 1) = 4 * j + 4 by omega] at hc4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cell_left_inversion (4 * j) x0, hc1, hc0]
      cases (cell (4 * j) (x0 + 1)) <;> rfl
    · rw [cell_left_of_true (4 * j + 1) x0 hc1,
          show 4 * j + 1 + 1 = 4 * j + 2 by omega, hc2]
      rfl
    · rw [cell_left_of_true (4 * j + 2) x0 hc2,
          show 4 * j + 2 + 1 = 4 * j + 3 by omega, hc3]
      rfl
    · rw [cell_left_of_true (4 * j + 3) x0 hc3,
          show 4 * j + 3 + 1 = 4 * j + 4 by omega, hc4]
      rfl
  have hm2 : ∀ j : Nat, K0 ≤ j →
      cell (4 * j) (x0 - 2) = cell (4 * j) (x0 - 1) ∧
      cell (4 * j + 1) (x0 - 2) = true ∧
      cell (4 * j + 2) (x0 - 2) = false ∧
      cell (4 * j + 3) (x0 - 2) = !(cell (4 * j + 4) (x0 - 1)) := by
    intro j hj
    rcases hper4_0111 j hj with ⟨hc0, hc1, hc2, _⟩
    rcases hm1 j hj with ⟨_, h1_1, h1_2, h1_3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
          cell_left_inversion (4 * j) (x0 - 1),
          show (x0 - 1) + 1 = x0 by omega, h1_1, hc0]
      cases (cell (4 * j) (x0 - 1)) <;> rfl
    · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
          cell_left_inversion (4 * j + 1) (x0 - 1),
          show (x0 - 1) + 1 = x0 by omega,
          show 4 * j + 1 + 1 = 4 * j + 2 by omega, h1_2, h1_1, hc1]
      rfl
    · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
          cell_left_inversion (4 * j + 2) (x0 - 1),
          show (x0 - 1) + 1 = x0 by omega,
          show 4 * j + 2 + 1 = 4 * j + 3 by omega, h1_3, h1_2, hc2]
      rfl
    · rw [show x0 - 2 = (x0 - 1) - 1 by omega,
          cell_left_of_true (4 * j + 3) (x0 - 1) h1_3,
          show 4 * j + 3 + 1 = 4 * j + 4 by omega]
  have hm3 : ∀ j : Nat, K0 ≤ j →
      cell (4 * j) (x0 - 3) = !(cell (4 * j) (x0 - 1)) ∧
      cell (4 * j + 1) (x0 - 3) = true ∧
      cell (4 * j + 2) (x0 - 3) = !(cell (4 * j + 4) (x0 - 1)) ∧
      cell (4 * j + 3) (x0 - 3) = !(cell (4 * j + 4) (x0 - 1)) := by
    intro j hj
    rcases hm1 j hj with ⟨_, h1_1, h1_2, h1_3⟩
    rcases hm2 j hj with ⟨h2_0, h2_1, h2_2, h2_3⟩
    rcases hm2 (j + 1) (by omega) with ⟨h2_4, _, _, _⟩
    rw [show 4 * (j + 1) = 4 * j + 4 by omega] at h2_4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
          cell_left_inversion (4 * j) (x0 - 2),
          show (x0 - 2) + 1 = x0 - 1 by omega, h2_1, h2_0]
      cases (cell (4 * j) (x0 - 1)) <;> rfl
    · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
          cell_left_of_true (4 * j + 1) (x0 - 2) h2_1,
          show 4 * j + 1 + 1 = 4 * j + 2 by omega, h2_2]
      rfl
    · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
          cell_left_inversion (4 * j + 2) (x0 - 2),
          show (x0 - 2) + 1 = x0 - 1 by omega,
          show 4 * j + 2 + 1 = 4 * j + 3 by omega, h2_3, h2_2, h1_2]
      cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
    · rw [show x0 - 3 = (x0 - 2) - 1 by omega,
          cell_left_inversion (4 * j + 3) (x0 - 2),
          show (x0 - 2) + 1 = x0 - 1 by omega,
          show 4 * j + 3 + 1 = 4 * j + 4 by omega, h2_4, h2_3, h1_3]
      cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
  rcases hm2 k hk with ⟨h2_0, h2_1, h2_2, h2_3⟩
  rcases hm3 k hk with ⟨h3_0, h3_1, h3_2, h3_3⟩
  rcases hm3 (k + 1) (by omega) with ⟨h3_4, _, _, _⟩
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h3_4
  have h4_0 : cell (4 * k) (x0 - 4) = false := by
    rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega, h3_1, h3_0, h2_0]
    cases (cell (4 * k) (x0 - 1)) <;> rfl
  have h4_1 : cell (4 * k + 1) (x0 - 4) = cell (4 * k + 4) (x0 - 1) := by
    rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_of_true (4 * k + 1) (x0 - 3) h3_1,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h3_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h4_2 : cell (4 * k + 2) (x0 - 4) = false := by
    rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h3_3, h3_2, h2_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h4_3 : cell (4 * k + 3) (x0 - 4) = false := by
    rw [show x0 - 4 = (x0 - 3) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 3),
        show (x0 - 3) + 1 = x0 - 2 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h3_4, h3_3, h2_3]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  exact ⟨hm1 k hk, ⟨h2_0, h2_1, h2_2, h2_3⟩, ⟨h3_0, h3_1, h3_2, h3_3⟩, ⟨h4_0, h4_1, h4_2, h4_3⟩⟩

/-! ### 6.6 Unconditional Period-4 (`0111`) Layers 5–7, Window Exclusions, `no11_0001` Left-Vacuum Clash & 16-Word Orbit Classification -/

/-- **Unconditional Period-4 (`0111`) Universal Cascade at Layers 5–7 (`period4_0111_col_minus5_to_minus7`):**
For ANY column `x0 : Int` in the weight-3 Period-4 `0111` state, stepping leftward from Layer 4
(`(false, a_{k+1}, false, false)`) through Layers 5, 6, and 7 yields:
- **Layer 5 (`x0 - 5`):** `(!(xor a_{k+1} a_k), true, !a_{k+1}, !a_{k+1})` (with unconditional `true` at `4 * k + 1`)
- **Layer 6 (`x0 - 6`):** `(xor a_{k+1} a_k, a_{k+1}, false, a_{k+2})` (where `!a_{k+1}` cancels out of `!(xor a_{k+2} a_{k+1})` at `4 * k + 3`, leaving `a_{k+2}` and unconditional `false` at `4 * k + 2`)
- **Layer 7 (`x0 - 7`):** `(!a_{k+1}, true, !(xor a_{k+2} a_{k+1}), !(a_{k+2} && !a_{k+1}))` (where `xor a_{k+1} a_k || !(xor a_{k+1} a_k) = true` annihilates `a_k` at `4 * k`). -/
theorem period4_0111_col_minus5_to_minus7
    (K0 : Nat) (x0 : Int)
    (hper4_0111 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = true ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 5) = !(xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k) (x0 - 1))) ∧
     cell (4 * k + 1) (x0 - 5) = true ∧
     cell (4 * k + 2) (x0 - 5) = !(cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 3) (x0 - 5) = !(cell (4 * k + 4) (x0 - 1))) ∧
    (cell (4 * k) (x0 - 6) = xor (cell (4 * k + 4) (x0 - 1)) (cell (4 * k) (x0 - 1)) ∧
     cell (4 * k + 1) (x0 - 6) = cell (4 * k + 4) (x0 - 1) ∧
     cell (4 * k + 2) (x0 - 6) = false ∧
     cell (4 * k + 3) (x0 - 6) = cell (4 * k + 8) (x0 - 1)) ∧
    (cell (4 * k) (x0 - 7) = !(cell (4 * k + 4) (x0 - 1)) ∧
     cell (4 * k + 1) (x0 - 7) = true ∧
     cell (4 * k + 2) (x0 - 7) = !(xor (cell (4 * k + 8) (x0 - 1)) (cell (4 * k + 4) (x0 - 1))) ∧
     cell (4 * k + 3) (x0 - 7) = !(cell (4 * k + 8) (x0 - 1) && !(cell (4 * k + 4) (x0 - 1)))) := by
  have hm5 : ∀ j : Nat, K0 ≤ j →
      cell (4 * j) (x0 - 5) = !(xor (cell (4 * j + 4) (x0 - 1)) (cell (4 * j) (x0 - 1))) ∧
      cell (4 * j + 1) (x0 - 5) = true ∧
      cell (4 * j + 2) (x0 - 5) = !(cell (4 * j + 4) (x0 - 1)) ∧
      cell (4 * j + 3) (x0 - 5) = !(cell (4 * j + 4) (x0 - 1)) := by
    intro j hj
    rcases period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 j hj with
      ⟨_, _, ⟨h3_0, h3_1, h3_2, h3_3⟩, ⟨h4_0, h4_1, h4_2, h4_3⟩⟩
    rcases period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 (j + 1) (by omega) with
      ⟨_, _, _, ⟨h4_4, _, _, _⟩⟩
    rw [show 4 * (j + 1) = 4 * j + 4 by omega] at h4_4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
          cell_left_inversion (4 * j) (x0 - 4),
          show (x0 - 4) + 1 = x0 - 3 by omega, h4_1, h4_0, h3_0]
      cases (cell (4 * j + 4) (x0 - 1)) <;> cases (cell (4 * j) (x0 - 1)) <;> rfl
    · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
          cell_left_inversion (4 * j + 1) (x0 - 4),
          show (x0 - 4) + 1 = x0 - 3 by omega,
          show 4 * j + 1 + 1 = 4 * j + 2 by omega, h4_2, h4_1, h3_1]
      cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
    · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
          cell_left_inversion (4 * j + 2) (x0 - 4),
          show (x0 - 4) + 1 = x0 - 3 by omega,
          show 4 * j + 2 + 1 = 4 * j + 3 by omega, h4_3, h4_2, h3_2]
      cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
    · rw [show x0 - 5 = (x0 - 4) - 1 by omega,
          cell_left_inversion (4 * j + 3) (x0 - 4),
          show (x0 - 4) + 1 = x0 - 3 by omega,
          show 4 * j + 3 + 1 = 4 * j + 4 by omega, h4_4, h4_3, h3_3]
      cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
  have hm6 : ∀ j : Nat, K0 ≤ j →
      cell (4 * j) (x0 - 6) = xor (cell (4 * j + 4) (x0 - 1)) (cell (4 * j) (x0 - 1)) ∧
      cell (4 * j + 1) (x0 - 6) = cell (4 * j + 4) (x0 - 1) ∧
      cell (4 * j + 2) (x0 - 6) = false ∧
      cell (4 * j + 3) (x0 - 6) = cell (4 * j + 8) (x0 - 1) := by
    intro j hj
    rcases (period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 j hj).2.2.2 with ⟨h4_0, _, h4_2, h4_3⟩
    rcases hm5 j hj with ⟨h5_0, h5_1, h5_2, h5_3⟩
    rcases hm5 (j + 1) (by omega) with ⟨h5_4, _, _, _⟩
    rw [show 4 * (j + 1) + 4 = 4 * j + 8 by omega,
        show 4 * (j + 1) = 4 * j + 4 by omega] at h5_4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
          cell_left_inversion (4 * j) (x0 - 5),
          show (x0 - 5) + 1 = x0 - 4 by omega, h5_1, h5_0, h4_0]
      cases (cell (4 * j + 4) (x0 - 1)) <;> cases (cell (4 * j) (x0 - 1)) <;> rfl
    · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
          cell_left_of_true (4 * j + 1) (x0 - 5) h5_1,
          show 4 * j + 1 + 1 = 4 * j + 2 by omega, h5_2]
      cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
    · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
          cell_left_inversion (4 * j + 2) (x0 - 5),
          show (x0 - 5) + 1 = x0 - 4 by omega,
          show 4 * j + 2 + 1 = 4 * j + 3 by omega, h5_3, h5_2, h4_2]
      cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
    · rw [show x0 - 6 = (x0 - 5) - 1 by omega,
          cell_left_inversion (4 * j + 3) (x0 - 5),
          show (x0 - 5) + 1 = x0 - 4 by omega,
          show 4 * j + 3 + 1 = 4 * j + 4 by omega, h5_4, h5_3, h4_3]
      cases (cell (4 * j + 8) (x0 - 1)) <;> cases (cell (4 * j + 4) (x0 - 1)) <;> rfl
  rcases hm5 k hk with ⟨h5_0, h5_1, h5_2, h5_3⟩
  rcases hm6 k hk with ⟨h6_0, h6_1, h6_2, h6_3⟩
  rcases hm6 (k + 1) (by omega) with ⟨h6_4, _, _, _⟩
  rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at h6_4
  have h7_0 : cell (4 * k) (x0 - 7) = !(cell (4 * k + 4) (x0 - 1)) := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega, h6_1, h6_0, h5_0]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k) (x0 - 1)) <;> rfl
  have h7_1 : cell (4 * k + 1) (x0 - 7) = true := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 1) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega, h6_2, h6_1, h5_1]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h7_2 : cell (4 * k + 2) (x0 - 7) =
      !(xor (cell (4 * k + 8) (x0 - 1)) (cell (4 * k + 4) (x0 - 1))) := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 2) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, h6_3, h6_2, h5_2]
    cases (cell (4 * k + 8) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h7_3 : cell (4 * k + 3) (x0 - 7) =
      !(cell (4 * k + 8) (x0 - 1) && !(cell (4 * k + 4) (x0 - 1))) := by
    rw [show x0 - 7 = (x0 - 6) - 1 by omega,
        cell_left_inversion (4 * k + 3) (x0 - 6),
        show (x0 - 6) + 1 = x0 - 5 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega, h6_4, h6_3, h5_3]
    cases (cell (4 * k + 8) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  exact ⟨⟨h5_0, h5_1, h5_2, h5_3⟩, ⟨h6_0, h6_1, h6_2, h6_3⟩, ⟨h7_0, h7_1, h7_2, h7_3⟩⟩

/-- **Unconditional Period-4 (`0111`) Aperiodic Antithetic Dipoles (`period4_0111_aperiodic_dipoles`):**
Without any periodicity or pattern assumption on the window stream `a_k = cell (4 * k) (x0 - 1)`,
every block `k ≥ K0` forces three unconditional antithetic dipoles across Layers 3–7:
1. Same-time horizontal dipole at `t = 4 * k`: `cell (4 * k) (x0 - 6) = !(cell (4 * k) (x0 - 5))` (`xor a_{k+1} a_k` vs `!(xor a_{k+1} a_k)`)
2. Diagonal dipole at `(x0 - 4, x0 - 3)`: `cell (4 * k + 1) (x0 - 4) = !(cell (4 * k + 2) (x0 - 3))` (`a_{k+1}` vs `!a_{k+1}`)
3. Diagonal dipole at `(x0 - 7, x0 - 6)`: `cell (4 * k) (x0 - 7) = !(cell (4 * k + 1) (x0 - 6))` (`!a_{k+1}` vs `a_{k+1}`). -/
theorem period4_0111_aperiodic_dipoles
    (K0 : Nat) (x0 : Int)
    (hper4_0111 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = true ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 6) = !(cell (4 * k) (x0 - 5)) ∧
    cell (4 * k + 1) (x0 - 4) = !(cell (4 * k + 2) (x0 - 3)) ∧
    cell (4 * k) (x0 - 7) = !(cell (4 * k + 1) (x0 - 6)) := by
  rcases period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 k hk with
    ⟨_, _, ⟨_, _, h3_2, _⟩, ⟨_, h4_1, _, _⟩⟩
  rcases period4_0111_col_minus5_to_minus7 K0 x0 hper4_0111 k hk with
    ⟨⟨h5_0, _, _, _⟩, ⟨h6_0, h6_1, _, _⟩, ⟨h7_0, _, _, _⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h6_0, h5_0]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k) (x0 - 1)) <;> rfl
  · rw [h4_1, h3_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  · rw [h7_0, h6_1]

/-- **Universal Period-4 (`0111`) Window Exclusion (`no_periodic_universal_period4_0111_window`):**
For ANY column `x0 : Int` in the weight-3 Period-4 `0111` state, the 1-bit window stream
`a_k = cell (4 * k) (x0 - 1)` on its left neighbor `x0 - 1` can NEVER be eventually periodic
with any period `M > 0`. -/
theorem no_periodic_universal_period4_0111_window
    (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper4_0111 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = true ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (ha : ∀ k : Nat, K1 ≤ k → cell (4 * (k + M)) (x0 - 1) = cell (4 * k) (x0 - 1)) :
    False := by
  let T : Nat := 4 * (K0 + K1) + 4
  have hp_left : ColPeriodic T (4 * M) (x0 - 1) := by
    intro t ht
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    rcases hk_div with ht0 | ht1 | ht2 | ht3
    · rw [ht0, show 4 * k + 4 * M = 4 * (k + M) by omega]
      exact ha k (by omega)
    · rw [ht1, show 4 * k + 1 + 4 * M = 4 * (k + M) + 1 by omega,
          (period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 (k + M) (by omega)).1.2.1,
          (period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 k (by omega)).1.2.1]
    · rw [ht2, show 4 * k + 2 + 4 * M = 4 * (k + M) + 2 by omega,
          (period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 (k + M) (by omega)).1.2.2.1,
          (period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 k (by omega)).1.2.2.1]
    · rw [ht3, show 4 * k + 3 + 4 * M = 4 * (k + M) + 3 by omega,
          (period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 (k + M) (by omega)).1.2.2.2,
          (period4_0111_col_minus1_to_minus4 K0 x0 hper4_0111 k (by omega)).1.2.2.2]
  have hp_right : ColPeriodic T 4 ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    rcases hk_div with ht0 | ht1 | ht2 | ht3
    · rw [ht0, show 4 * k + 4 = 4 * (k + 1) by omega,
          (hper4_0111 (k + 1) (by omega)).1, (hper4_0111 k (by omega)).1]
    · rw [ht1, show 4 * k + 1 + 4 = 4 * (k + 1) + 1 by omega,
          (hper4_0111 (k + 1) (by omega)).2.1, (hper4_0111 k (by omega)).2.1]
    · rw [ht2, show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by omega,
          (hper4_0111 (k + 1) (by omega)).2.2.1, (hper4_0111 k (by omega)).2.2.1]
    · rw [ht3, show 4 * k + 3 + 4 = 4 * (k + 1) + 3 by omega,
          (hper4_0111 (k + 1) (by omega)).2.2.2, (hper4_0111 k (by omega)).2.2.2]
  exact no_two_periodic_columns_any_periods T T (4 * M) 4 (x0 - 1) (by omega) (by decide) hp_left hp_right

/-- **Universal Period-4 (`0001`) Skeleton Window Exclusion (`no_periodic_universal_period4_0001_skeleton_window`):**
For ANY column `x0 : Int` in the weight-1 Period-4 `0001` state satisfying the right-half skeleton
lock `hskel` on `x0 - 1`, the remaining 1-bit window stream `b_k = cell (4 * k + 1) (x0 - 1)` can
NEVER be eventually periodic with any period `M > 0`. -/
theorem no_periodic_universal_period4_0001_skeleton_window
    (K0 K1 M : Nat) (x0 : Int) (hM : 0 < M)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧
      cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (hb : ∀ k : Nat, K1 ≤ k → cell (4 * (k + M) + 1) (x0 - 1) = cell (4 * k + 1) (x0 - 1)) :
    False := by
  let T : Nat := 4 * (K0 + K1) + 4
  have hp_left : ColPeriodic T (4 * M) (x0 - 1) := by
    intro t ht
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    rcases hk_div with ht0 | ht1 | ht2 | ht3
    · rw [ht0, show 4 * k + 4 * M = 4 * (k + M) by omega,
          (hskel (k + M) (by omega)).1, (hskel k (by omega)).1]
    · rw [ht1, show 4 * k + 1 + 4 * M = 4 * (k + M) + 1 by omega]
      exact hb k (by omega)
    · rw [ht2, show 4 * k + 2 + 4 * M = 4 * (k + M) + 2 by omega,
          (hskel (k + M) (by omega)).2.1, (hskel k (by omega)).2.1]
    · rw [ht3, show 4 * k + 3 + 4 * M = 4 * (k + M) + 3 by omega,
          (hskel (k + M) (by omega)).2.2, (hskel k (by omega)).2.2]
  have hp_right : ColPeriodic T 4 ((x0 - 1) + 1) := by
    intro t ht
    rw [show (x0 - 1) + 1 = x0 by omega]
    let k := t / 4
    have hk_div : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
    rcases hk_div with ht0 | ht1 | ht2 | ht3
    · rw [ht0, show 4 * k + 4 = 4 * (k + 1) by omega,
          (hper4_0001 (k + 1) (by omega)).1, (hper4_0001 k (by omega)).1]
    · rw [ht1, show 4 * k + 1 + 4 = 4 * (k + 1) + 1 by omega,
          (hper4_0001 (k + 1) (by omega)).2.1, (hper4_0001 k (by omega)).2.1]
    · rw [ht2, show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by omega,
          (hper4_0001 (k + 1) (by omega)).2.2.1, (hper4_0001 k (by omega)).2.2.1]
    · rw [ht3, show 4 * k + 3 + 4 = 4 * (k + 1) + 3 by omega,
          (hper4_0001 (k + 1) (by omega)).2.2.2, (hper4_0001 k (by omega)).2.2.2]
  exact no_two_periodic_columns_any_periods T T (4 * M) 4 (x0 - 1) (by omega) (by decide) hp_left hp_right

/-- **Period-4 (`0001`) Golden-Ratio `no11_0001` Left-Vacuum Clash (`period4_0001_no11_left_vacuum_clash`):**
Under `hper4_0001` and `hskel`, Layer 7 (`x0 - 7`) satisfies `cell (4 * j + 3) (x0 - 7) = !b_{j+2}`.
Whenever `(4 * k + 7, x0 - 7)` lies in the left vacuum (`x0 - 7 < -(4 * k + 7)`), both
`cell (4 * k + 3) (x0 - 7)` and `cell (4 * k + 7) (x0 - 7)` are `false`, forcing BOTH
`b_{k+2} = cell (4 * k + 9) (x0 - 1) = true` AND `b_{k+3} = cell (4 * k + 13) (x0 - 1) = true`,
which directly clashes with the Golden-Ratio constraint `b_{k+2} && b_{k+3} = false` (`no11_0001`)! -/
theorem period4_0001_no11_left_vacuum_clash
    (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧
      cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k)
    (hno11 : (cell (4 * k + 9) (x0 - 1) && cell (4 * k + 13) (x0 - 1)) = false)
    (hcone : x0 - 7 < -((4 * k + 7 : Nat) : Int)) :
    False := by
  rcases period4_0001_skeleton_col_minus6_clone_and_minus7_zero K0 x0 hper4_0001 hskel k hk with
    ⟨_, _, _, _, _, h7_3⟩
  rcases period4_0001_skeleton_col_minus6_clone_and_minus7_zero K0 x0 hper4_0001 hskel (k + 1) (by omega) with
    ⟨_, _, _, _, _, h7_7⟩
  rw [show 4 * (k + 1) + 9 = 4 * k + 13 by omega,
      show 4 * (k + 1) + 3 = 4 * k + 7 by omega] at h7_7
  have hf3 := cell_eq_false_of_lt (4 * k + 3) (x0 - 7) (by omega)
  have hf7 := cell_eq_false_of_lt (4 * k + 7) (x0 - 7) hcone
  rw [hf3] at h7_3
  rw [hf7] at h7_7
  revert h7_3 h7_7 hno11
  cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> decide

/-- **Exhaustive 16-State Period-4 Cyclic Orbit Classification (`period4_16_words_orbit_classification`):**
Every 4-bit temporal period-4 word `(w0, w1, w2, w3 : Bool)` belongs to one of the 6 canonical
cyclic-shift orbits:
1. Period-1 `0000` (`(false, false, false, false)`)
2. Period-1 `1111` (`(true, true, true, true)`)
3. Period-2 `0101` / `1010` (`(false, true, false, true)` or `(true, false, true, false)`)
4. Weight-3 `0111` orbit (`0111`, `1110`, `1101`, `1011`)
5. Weight-2 `0011` orbit (`0011`, `0110`, `1100`, `1001`)
6. Weight-1 `0001` orbit (`0001`, `0010`, `0100`, `1000`). -/
theorem period4_16_words_orbit_classification (w0 w1 w2 w3 : Bool) :
    (w0 = false ∧ w1 = false ∧ w2 = false ∧ w3 = false) ∨
    (w0 = true ∧ w1 = true ∧ w2 = true ∧ w3 = true) ∨
    ((w0 = false ∧ w1 = true ∧ w2 = false ∧ w3 = true) ∨
     (w0 = true ∧ w1 = false ∧ w2 = true ∧ w3 = false)) ∨
    ((w0 = false ∧ w1 = true ∧ w2 = true ∧ w3 = true) ∨
     (w0 = true ∧ w1 = true ∧ w2 = true ∧ w3 = false) ∨
     (w0 = true ∧ w1 = true ∧ w2 = false ∧ w3 = true) ∨
     (w0 = true ∧ w1 = false ∧ w2 = true ∧ w3 = true)) ∨
    ((w0 = false ∧ w1 = false ∧ w2 = true ∧ w3 = true) ∨
     (w0 = false ∧ w1 = true ∧ w2 = true ∧ w3 = false) ∨
     (w0 = true ∧ w1 = true ∧ w2 = false ∧ w3 = false) ∨
     (w0 = true ∧ w1 = false ∧ w2 = false ∧ w3 = true)) ∨
    ((w0 = false ∧ w1 = false ∧ w2 = false ∧ w3 = true) ∨
     (w0 = false ∧ w1 = false ∧ w2 = true ∧ w3 = false) ∨
     (w0 = false ∧ w1 = true ∧ w2 = false ∧ w3 = false) ∨
     (w0 = true ∧ w1 = false ∧ w2 = false ∧ w3 = false)) := by
  cases w0 <;> cases w1 <;> cases w2 <;> cases w3 <;> decide

/-! ### 6.7 Period-4 (`0001`) Layers 11–12 Unconditional `true` & Dipoles, `0111` Layer 8, and Period-2/3 Orbit Classifications -/

/-- **Period-4 (`0001`) Layers 11 & 12 Under `no11_0001` (`period4_0001_skeleton_col_minus11_and_minus12_no11`):**
Under `hper4_0001`, the right-coupled skeleton `hskel`, and the Golden-Ratio constraint `no11_0001`
at blocks `(k + 1, k + 2)` and `(k + 2, k + 3)` (`b_{k+1} && b_{k+2} = false` and `b_{k+2} && b_{k+3} = false`),
for every block `k ≥ K0`:
- **Layer 11 (`x0 - 11`):**
  `(!(xor b_{k+1} b_{k+2}), !b_{k+2}, false, !b_{k+3})`
  (where `cell (4 * k + 1) (x0 - 11) = xor b_{k+2} (!b_{k+1} || xor b_{k+1} b_{k+2}) = !b_{k+2}` and
  `cell (4 * k + 2) (x0 - 11) = false` unconditionally)
- **Layer 12 (`x0 - 12`):**
  `(xor b_{k+1} b_{k+2}, true, !(xor b_{k+2} b_{k+3}), xor b_{k+2} b_{k+3})`
  (where `cell (4 * k) (x0 - 12) = xor b_{k+1} b_{k+2}` under `b_{k+1} && b_{k+2} = false`, and
  `cell (4 * k + 1) (x0 - 12) = true` unconditionally via De Morgan's Law `!b_{k+2} || !b_{k+1} = !(b_{k+1} && b_{k+2}) = true`!). -/
theorem period4_0001_skeleton_col_minus11_and_minus12_no11 (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k)
    (hno11_1 : (cell (4 * k + 5) (x0 - 1) && cell (4 * k + 9) (x0 - 1)) = false)
    (hno11_2 : (cell (4 * k + 9) (x0 - 1) && cell (4 * k + 13) (x0 - 1)) = false) :
    -- Layer 11 (x0 - 11):
    cell (4 * k) (x0 - 11) = !(xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 9) (x0 - 1))) ∧
    cell (4 * k + 1) (x0 - 11) = !(cell (4 * k + 9) (x0 - 1)) ∧
    cell (4 * k + 2) (x0 - 11) = false ∧
    cell (4 * k + 3) (x0 - 11) = !(cell (4 * k + 13) (x0 - 1)) ∧
    -- Layer 12 (x0 - 12):
    cell (4 * k) (x0 - 12) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 9) (x0 - 1)) ∧
    cell (4 * k + 1) (x0 - 12) = true ∧
    cell (4 * k + 2) (x0 - 12) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1))) ∧
    cell (4 * k + 3) (x0 - 12) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
  rcases period4_0001_skeleton_col_minus8_to_minus10_no11 K0 x0 hper4_0001 hskel k hk hno11_1 with
    ⟨_, ⟨h9_0, h9_1, h9_2, h9_3⟩, ⟨h10_0, h10_1, h10_2, h10_3⟩⟩
  have hno11_2' : (cell (4 * (k + 1) + 5) (x0 - 1) && cell (4 * (k + 1) + 9) (x0 - 1)) = false := by
    rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
        show 4 * (k + 1) + 9 = 4 * k + 13 by omega]
    exact hno11_2
  rcases period4_0001_skeleton_col_minus8_to_minus10_no11 K0 x0 hper4_0001 hskel (k + 1) (by omega) hno11_2' with
    ⟨_, ⟨h9_4, _, _, _⟩, ⟨h10_4, h10_5, _, _⟩⟩
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h9_4
  rw [show 4 * (k + 1) + 9 = 4 * k + 13 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at h10_4
  rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
      show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h10_5
  have h11_0 : cell (4 * k) (x0 - 11) = !(xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 9) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k) (x0 - 10)
    rw [show x0 - 10 - 1 = x0 - 11 by omega, show x0 - 10 + 1 = x0 - 9 by omega] at hinv
    rw [hinv, h10_1, h10_0, h9_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h11_1 : cell (4 * k + 1) (x0 - 11) = !(cell (4 * k + 9) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 10)
    rw [show x0 - 10 - 1 = x0 - 11 by omega, show x0 - 10 + 1 = x0 - 9 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h10_2, h10_1, h9_1]
    revert hno11_1
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> decide
  have h11_2 : cell (4 * k + 2) (x0 - 11) = false := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 10)
    rw [show x0 - 10 - 1 = x0 - 11 by omega, show x0 - 10 + 1 = x0 - 9 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h10_3, h10_2, h9_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h11_3 : cell (4 * k + 3) (x0 - 11) = !(cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 10)
    rw [show x0 - 10 - 1 = x0 - 11 by omega, show x0 - 10 + 1 = x0 - 9 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h10_4, h10_3, h9_3]
    cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h11_4 : cell (4 * k + 4) (x0 - 11) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 4) (x0 - 10)
    rw [show x0 - 10 - 1 = x0 - 11 by omega, show x0 - 10 + 1 = x0 - 9 by omega,
        show 4 * k + 4 + 1 = 4 * k + 5 by omega] at hinv
    rw [hinv, h10_5, h10_4, h9_4]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h12_0 : cell (4 * k) (x0 - 12) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 9) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k) (x0 - 11)
    rw [show x0 - 11 - 1 = x0 - 12 by omega, show x0 - 11 + 1 = x0 - 10 by omega] at hinv
    rw [hinv, h11_1, h11_0, h10_0]
    revert hno11_1
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> decide
  have h12_1 : cell (4 * k + 1) (x0 - 12) = true := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 11)
    rw [show x0 - 11 - 1 = x0 - 12 by omega, show x0 - 11 + 1 = x0 - 10 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h11_2, h11_1, h10_1]
    revert hno11_1
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> decide
  have h12_2 : cell (4 * k + 2) (x0 - 12) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 11)
    rw [show x0 - 11 - 1 = x0 - 12 by omega, show x0 - 11 + 1 = x0 - 10 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h11_3, h11_2, h10_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h12_3 : cell (4 * k + 3) (x0 - 12) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 11)
    rw [show x0 - 11 - 1 = x0 - 12 by omega, show x0 - 11 + 1 = x0 - 10 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h11_4, h11_3, h10_3]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  exact ⟨h11_0, h11_1, h11_2, h11_3, h12_0, h12_1, h12_2, h12_3⟩

/-- **Period-4 (`0001`) Layer 12 Same-Column Vertical & Cross-Column Horizontal Dipoles (`period4_0001_col_minus12_vertical_dipole`):**
Under `hper4_0001`, `hskel`, and `no11_0001`, every block `k ≥ K0` exhibits:
1. A same-column vertical dipole on `x0 - 12`: `cell (4 * k + 2) (x0 - 12) = !(cell (4 * k + 3) (x0 - 12))`
2. A same-time horizontal dipole at `t = 4 * k` between `x0 - 12` and `x0 - 11`:
   `cell (4 * k) (x0 - 12) = !(cell (4 * k) (x0 - 11))`. -/
theorem period4_0001_col_minus12_vertical_dipole (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (k : Nat) (hk : K0 ≤ k)
    (hno11_1 : (cell (4 * k + 5) (x0 - 1) && cell (4 * k + 9) (x0 - 1)) = false)
    (hno11_2 : (cell (4 * k + 9) (x0 - 1) && cell (4 * k + 13) (x0 - 1)) = false) :
    cell (4 * k + 2) (x0 - 12) = !(cell (4 * k + 3) (x0 - 12)) ∧
    cell (4 * k) (x0 - 12) = !(cell (4 * k) (x0 - 11)) := by
  rcases period4_0001_skeleton_col_minus11_and_minus12_no11 K0 x0 hper4_0001 hskel k hk hno11_1 hno11_2 with
    ⟨h11_0, _, _, _, h12_0, _, h12_2, h12_3⟩
  refine ⟨by rw [h12_2, h12_3], ?_⟩
  rw [h12_0, h11_0]
  cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> rfl

/-- **Unconditional Period-4 (`0111`) Layer 8 & Cross-Column Sync (`period4_0111_col_minus8_and_sync`):**
Under `hper4_0111` (with ZERO extra skeleton assumptions), for every block `k ≥ K0`:
- **Layer 8 (`x0 - 8`):**
  `(a_{k+1} && a_k, xor a_{k+2} a_{k+1}, a_{k+1} && !a_{k+2}, a_{k+2})`
- **Cross-Column Synchronization:**
  `cell (4 * k + 3) (x0 - 8) = cell (4 * k + 3) (x0 - 6)` (both equal `a_{k+2} = cell (4 * k + 8) (x0 - 1)`). -/
theorem period4_0111_col_minus8_and_sync (K0 : Nat) (x0 : Int)
    (hper4_0111 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = true ∧
      cell (4 * k + 2) x0 = true ∧ cell (4 * k + 3) x0 = true)
    (k : Nat) (hk : K0 ≤ k) :
    cell (4 * k) (x0 - 8) = (cell (4 * k + 4) (x0 - 1) && cell (4 * k) (x0 - 1)) ∧
    cell (4 * k + 1) (x0 - 8) = xor (cell (4 * k + 8) (x0 - 1)) (cell (4 * k + 4) (x0 - 1)) ∧
    cell (4 * k + 2) (x0 - 8) = (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 8) (x0 - 1))) ∧
    cell (4 * k + 3) (x0 - 8) = cell (4 * k + 8) (x0 - 1) ∧
    cell (4 * k + 3) (x0 - 8) = cell (4 * k + 3) (x0 - 6) := by
  rcases period4_0111_col_minus5_to_minus7 K0 x0 hper4_0111 k hk with
    ⟨_, ⟨h6_0, h6_1, h6_2, h6_3⟩, ⟨h7_0, h7_1, h7_2, h7_3⟩⟩
  rcases period4_0111_col_minus5_to_minus7 K0 x0 hper4_0111 (k + 1) (by omega) with
    ⟨_, _, ⟨h7_4, _, _, _⟩⟩
  rw [show 4 * (k + 1) + 4 = 4 * k + 8 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at h7_4
  have h8_0 : cell (4 * k) (x0 - 8) = (cell (4 * k + 4) (x0 - 1) && cell (4 * k) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k) (x0 - 7)
    rw [show x0 - 7 - 1 = x0 - 8 by omega, show x0 - 7 + 1 = x0 - 6 by omega] at hinv
    rw [hinv, h7_1, h7_0, h6_0]
    cases (cell (4 * k) (x0 - 1)) <;> cases (cell (4 * k + 4) (x0 - 1)) <;> rfl
  have h8_1 : cell (4 * k + 1) (x0 - 8) = xor (cell (4 * k + 8) (x0 - 1)) (cell (4 * k + 4) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 7)
    rw [show x0 - 7 - 1 = x0 - 8 by omega, show x0 - 7 + 1 = x0 - 6 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h7_2, h7_1, h6_1]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  have h8_2 : cell (4 * k + 2) (x0 - 8) = (cell (4 * k + 4) (x0 - 1) && !(cell (4 * k + 8) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 7)
    rw [show x0 - 7 - 1 = x0 - 8 by omega, show x0 - 7 + 1 = x0 - 6 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h7_3, h7_2, h6_2]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  have h8_3 : cell (4 * k + 3) (x0 - 8) = cell (4 * k + 8) (x0 - 1) := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 7)
    rw [show x0 - 7 - 1 = x0 - 8 by omega, show x0 - 7 + 1 = x0 - 6 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h7_4, h7_3, h6_3]
    cases (cell (4 * k + 4) (x0 - 1)) <;> cases (cell (4 * k + 8) (x0 - 1)) <;> rfl
  exact ⟨h8_0, h8_1, h8_2, h8_3, by rw [h8_3, h6_3]⟩

/-- **Exhaustive 4-State Period-2 Cyclic Orbit Classification (`period2_4_words_orbit_classification`):**
Every 2-bit temporal period-2 word `(w0, w1 : Bool)` belongs to one of the 3 canonical cyclic-shift orbits:
1. Period-1 `00` (`(false, false)`)
2. Period-1 `11` (`(true, true)`)
3. Minimal Period-2 `01` / `10` (`(false, true)` or `(true, false)`). -/
theorem period2_4_words_orbit_classification (w0 w1 : Bool) :
    (w0 = false ∧ w1 = false) ∨
    (w0 = true ∧ w1 = true) ∨
    ((w0 = false ∧ w1 = true) ∨ (w0 = true ∧ w1 = false)) := by
  cases w0 <;> cases w1 <;> decide

/-- **Exhaustive 8-State Period-3 Cyclic Orbit Classification (`period3_8_words_orbit_classification`):**
Every 3-bit temporal period-3 word `(w0, w1, w2 : Bool)` belongs to one of the 4 canonical cyclic-shift orbits:
1. Period-1 `000` (`(false, false, false)`)
2. Period-1 `111` (`(true, true, true)`)
3. Weight-2 `011` orbit (`011`, `110`, `101`)
4. Weight-1 `001` orbit (`001`, `010`, `100`). -/
theorem period3_8_words_orbit_classification (w0 w1 w2 : Bool) :
    (w0 = false ∧ w1 = false ∧ w2 = false) ∨
    (w0 = true ∧ w1 = true ∧ w2 = true) ∨
    ((w0 = false ∧ w1 = true ∧ w2 = true) ∨
     (w0 = true ∧ w1 = true ∧ w2 = false) ∨
     (w0 = true ∧ w1 = false ∧ w2 = true)) ∨
    ((w0 = false ∧ w1 = false ∧ w2 = true) ∨
     (w0 = false ∧ w1 = true ∧ w2 = false) ∨
     (w0 = true ∧ w1 = false ∧ w2 = false)) := by
  cases w0 <;> cases w1 <;> cases w2 <;> decide

/-! ### 6.8 Period-4 (`0001`) Layers 13–17 Golden-Ratio Linearization, 4-Column Wire & 45° Photon Wave -/

/-- **Period-4 (`0001`) Layers 13 & 14 Under Uniform `no11_0001` (`period4_0001_skeleton_col_minus13_and_minus14_no11`):**
Under `hper4_0001`, `hskel`, and the uniform Golden-Ratio constraint
`hno11 : ∀ j : Nat, K0 ≤ j → (cell (4 * j + 5) (x0 - 1) && cell (4 * j + 9) (x0 - 1)) = false`,
for every block `k ≥ K0`:
- **Layer 13 (`x0 - 13`):**
  `(false, xor b_{k+2} b_{k+3}, true, !(xor b_{k+2} b_{k+3}))`
- **Layer 14 (`x0 - 14`):**
  `(xor b_{k+1} b_{k+3}, false, xor b_{k+2} b_{k+3}, true)`
  (where `b_{k+2}` cancels out at `4 * k` on `x0 - 14`, leaving the pure 2-step parity `xor b_{k+1} b_{k+3}`). -/
theorem period4_0001_skeleton_col_minus13_and_minus14_no11 (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (hno11 : ∀ j : Nat, K0 ≤ j →
      (cell (4 * j + 5) (x0 - 1) && cell (4 * j + 9) (x0 - 1)) = false)
    (k : Nat) (hk : K0 ≤ k) :
    -- Layer 13 (x0 - 13):
    cell (4 * k) (x0 - 13) = false ∧
    cell (4 * k + 1) (x0 - 13) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) ∧
    cell (4 * k + 2) (x0 - 13) = true ∧
    cell (4 * k + 3) (x0 - 13) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1))) ∧
    -- Layer 14 (x0 - 14):
    cell (4 * k) (x0 - 14) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) ∧
    cell (4 * k + 1) (x0 - 14) = false ∧
    cell (4 * k + 2) (x0 - 14) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) ∧
    cell (4 * k + 3) (x0 - 14) = true := by
  have hno11_0 : (cell (4 * k + 5) (x0 - 1) && cell (4 * k + 9) (x0 - 1)) = false := hno11 k hk
  have hno11_1 : (cell (4 * k + 9) (x0 - 1) && cell (4 * k + 13) (x0 - 1)) = false := by
    have h := hno11 (k + 1) (by omega)
    rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
        show 4 * (k + 1) + 9 = 4 * k + 13 by omega] at h
    exact h
  have hno11_1' : (cell (4 * (k + 1) + 5) (x0 - 1) && cell (4 * (k + 1) + 9) (x0 - 1)) = false :=
    hno11 (k + 1) (by omega)
  have hno11_2' : (cell (4 * (k + 1) + 9) (x0 - 1) && cell (4 * (k + 1) + 13) (x0 - 1)) = false := by
    have h := hno11 (k + 2) (by omega)
    rw [show 4 * (k + 2) + 5 = 4 * (k + 1) + 9 by omega,
        show 4 * (k + 2) + 9 = 4 * (k + 1) + 13 by omega] at h
    exact h
  rcases period4_0001_skeleton_col_minus11_and_minus12_no11 K0 x0 hper4_0001 hskel k hk hno11_0 hno11_1 with
    ⟨h11_0, h11_1, h11_2, h11_3, h12_0, h12_1, h12_2, h12_3⟩
  rcases period4_0001_skeleton_col_minus11_and_minus12_no11 K0 x0 hper4_0001 hskel (k + 1) (by omega) hno11_1' hno11_2' with
    ⟨h11_4, _, _, _, h12_4, h12_5, _, _⟩
  rw [show 4 * (k + 1) + 9 = 4 * k + 13 by omega,
      show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at h11_4 h12_4
  rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h12_5
  have h13_0 : cell (4 * k) (x0 - 13) = false := by
    have hinv := cell_left_inversion (4 * k) (x0 - 12)
    rw [show x0 - 12 - 1 = x0 - 13 by omega, show x0 - 12 + 1 = x0 - 11 by omega] at hinv
    rw [hinv, h12_1, h12_0, h11_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> rfl
  have h13_1 : cell (4 * k + 1) (x0 - 13) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 12)
    rw [show x0 - 12 - 1 = x0 - 13 by omega, show x0 - 12 + 1 = x0 - 11 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h12_2, h12_1, h11_1]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h13_2 : cell (4 * k + 2) (x0 - 13) = true := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 12)
    rw [show x0 - 12 - 1 = x0 - 13 by omega, show x0 - 12 + 1 = x0 - 11 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h12_3, h12_2, h11_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h13_3 : cell (4 * k + 3) (x0 - 13) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 12)
    rw [show x0 - 12 - 1 = x0 - 13 by omega, show x0 - 12 + 1 = x0 - 11 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h12_4, h12_3, h11_3]
    revert hno11_1
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> decide
  have h13_4 : cell (4 * k + 4) (x0 - 13) = false := by
    have hinv := cell_left_inversion (4 * k + 4) (x0 - 12)
    rw [show x0 - 12 - 1 = x0 - 13 by omega, show x0 - 12 + 1 = x0 - 11 by omega,
        show 4 * k + 4 + 1 = 4 * k + 5 by omega] at hinv
    rw [hinv, h12_5, h12_4, h11_4]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h14_0 : cell (4 * k) (x0 - 14) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k) (x0 - 13)
    rw [show x0 - 13 - 1 = x0 - 14 by omega, show x0 - 13 + 1 = x0 - 12 by omega] at hinv
    rw [hinv, h13_1, h13_0, h12_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h14_1 : cell (4 * k + 1) (x0 - 14) = false := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 13)
    rw [show x0 - 13 - 1 = x0 - 14 by omega, show x0 - 13 + 1 = x0 - 12 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h13_2, h13_1, h12_1]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h14_2 : cell (4 * k + 2) (x0 - 14) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 13)
    rw [show x0 - 13 - 1 = x0 - 14 by omega, show x0 - 13 + 1 = x0 - 12 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h13_3, h13_2, h12_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h14_3 : cell (4 * k + 3) (x0 - 14) = true := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 13)
    rw [show x0 - 13 - 1 = x0 - 14 by omega, show x0 - 13 + 1 = x0 - 12 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h13_4, h13_3, h12_3]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  exact ⟨h13_0, h13_1, h13_2, h13_3, h14_0, h14_1, h14_2, h14_3⟩

/-- **Period-4 (`0001`) Layers 15, 16, & 17 Under Uniform `no11_0001` (`period4_0001_skeleton_col_minus15_to_minus17_no11`):**
Under `hper4_0001`, `hskel`, and the uniform Golden-Ratio constraint `hno11`, for every block `k ≥ K0`:
- **Layer 15 (`x0 - 15`):**
  `(xor b_{k+1} b_{k+3}, false, false, !(xor b_{k+2} b_{k+4}))`
- **Layer 16 (`x0 - 16`):**
  `(xor b_{k+1} b_{k+3}, false, !(xor b_{k+3} b_{k+4}), !(xor b_{k+2} b_{k+4}))`
- **Layer 17 (`x0 - 17`):**
  `(xor b_{k+1} b_{k+3}, !(xor b_{k+3} b_{k+4}), xor b_{k+2} b_{k+3}, true)`. -/
theorem period4_0001_skeleton_col_minus15_to_minus17_no11 (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (hno11 : ∀ j : Nat, K0 ≤ j →
      (cell (4 * j + 5) (x0 - 1) && cell (4 * j + 9) (x0 - 1)) = false)
    (k : Nat) (hk : K0 ≤ k) :
    -- Layer 15 (x0 - 15):
    cell (4 * k) (x0 - 15) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) ∧
    cell (4 * k + 1) (x0 - 15) = false ∧
    cell (4 * k + 2) (x0 - 15) = false ∧
    cell (4 * k + 3) (x0 - 15) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) ∧
    -- Layer 16 (x0 - 16):
    cell (4 * k) (x0 - 16) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) ∧
    cell (4 * k + 1) (x0 - 16) = false ∧
    cell (4 * k + 2) (x0 - 16) = !(xor (cell (4 * k + 13) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) ∧
    cell (4 * k + 3) (x0 - 16) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) ∧
    -- Layer 17 (x0 - 17):
    cell (4 * k) (x0 - 17) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) ∧
    cell (4 * k + 1) (x0 - 17) = !(xor (cell (4 * k + 13) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) ∧
    cell (4 * k + 2) (x0 - 17) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) ∧
    cell (4 * k + 3) (x0 - 17) = true := by
  rcases period4_0001_skeleton_col_minus13_and_minus14_no11 K0 x0 hper4_0001 hskel hno11 k hk with
    ⟨h13_0, h13_1, h13_2, h13_3, h14_0, h14_1, h14_2, h14_3⟩
  rcases period4_0001_skeleton_col_minus13_and_minus14_no11 K0 x0 hper4_0001 hskel hno11 (k + 1) (by omega) with
    ⟨h13_4, h13_5, _, _, h14_4, h14_5, h14_6, _⟩
  rw [show 4 * (k + 1) = 4 * k + 4 by omega] at h13_4
  rw [show 4 * (k + 1) + 13 = 4 * k + 17 by omega,
      show 4 * (k + 1) + 9 = 4 * k + 13 by omega,
      show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h13_5
  rw [show 4 * (k + 1) + 13 = 4 * k + 17 by omega,
      show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
      show 4 * (k + 1) = 4 * k + 4 by omega] at h14_4
  rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega] at h14_5
  rw [show 4 * (k + 1) + 13 = 4 * k + 17 by omega,
      show 4 * (k + 1) + 9 = 4 * k + 13 by omega,
      show 4 * (k + 1) + 2 = 4 * k + 6 by omega] at h14_6
  have h15_0 : cell (4 * k) (x0 - 15) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k) (x0 - 14)
    rw [show x0 - 14 - 1 = x0 - 15 by omega, show x0 - 14 + 1 = x0 - 13 by omega] at hinv
    rw [hinv, h14_1, h14_0, h13_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h15_1 : cell (4 * k + 1) (x0 - 15) = false := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 14)
    rw [show x0 - 14 - 1 = x0 - 15 by omega, show x0 - 14 + 1 = x0 - 13 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h14_2, h14_1, h13_1]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h15_2 : cell (4 * k + 2) (x0 - 15) = false := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 14)
    rw [show x0 - 14 - 1 = x0 - 15 by omega, show x0 - 14 + 1 = x0 - 13 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h14_3, h14_2, h13_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h15_3 : cell (4 * k + 3) (x0 - 15) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 14)
    rw [show x0 - 14 - 1 = x0 - 15 by omega, show x0 - 14 + 1 = x0 - 13 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h14_4, h14_3, h13_3]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h15_4 : cell (4 * k + 4) (x0 - 15) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 17) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 4) (x0 - 14)
    rw [show x0 - 14 - 1 = x0 - 15 by omega, show x0 - 14 + 1 = x0 - 13 by omega,
        show 4 * k + 4 + 1 = 4 * k + 5 by omega] at hinv
    rw [hinv, h14_5, h14_4, h13_4]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h15_5 : cell (4 * k + 5) (x0 - 15) = false := by
    have hinv := cell_left_inversion (4 * k + 5) (x0 - 14)
    rw [show x0 - 14 - 1 = x0 - 15 by omega, show x0 - 14 + 1 = x0 - 13 by omega,
        show 4 * k + 5 + 1 = 4 * k + 6 by omega] at hinv
    rw [hinv, h14_6, h14_5, h13_5]
    cases (cell (4 * k + 13) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h16_0 : cell (4 * k) (x0 - 16) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k) (x0 - 15)
    rw [show x0 - 15 - 1 = x0 - 16 by omega, show x0 - 15 + 1 = x0 - 14 by omega] at hinv
    rw [hinv, h15_1, h15_0, h14_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h16_1 : cell (4 * k + 1) (x0 - 16) = false := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 15)
    rw [show x0 - 15 - 1 = x0 - 16 by omega, show x0 - 15 + 1 = x0 - 14 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h15_2, h15_1, h14_1]
    rfl
  have h16_2 : cell (4 * k + 2) (x0 - 16) = !(xor (cell (4 * k + 13) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 15)
    rw [show x0 - 15 - 1 = x0 - 16 by omega, show x0 - 15 + 1 = x0 - 14 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h15_3, h15_2, h14_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h16_3 : cell (4 * k + 3) (x0 - 16) = !(xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 15)
    rw [show x0 - 15 - 1 = x0 - 16 by omega, show x0 - 15 + 1 = x0 - 14 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h15_4, h15_3, h14_3]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h16_4 : cell (4 * k + 4) (x0 - 16) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 17) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 4) (x0 - 15)
    rw [show x0 - 15 - 1 = x0 - 16 by omega, show x0 - 15 + 1 = x0 - 14 by omega,
        show 4 * k + 4 + 1 = 4 * k + 5 by omega] at hinv
    rw [hinv, h15_5, h15_4, h14_4]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h17_0 : cell (4 * k) (x0 - 17) = xor (cell (4 * k + 5) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k) (x0 - 16)
    rw [show x0 - 16 - 1 = x0 - 17 by omega, show x0 - 16 + 1 = x0 - 15 by omega] at hinv
    rw [hinv, h16_1, h16_0, h15_0]
    cases (cell (4 * k + 5) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> rfl
  have h17_1 : cell (4 * k + 1) (x0 - 17) = !(xor (cell (4 * k + 13) (x0 - 1)) (cell (4 * k + 17) (x0 - 1))) := by
    have hinv := cell_left_inversion (4 * k + 1) (x0 - 16)
    rw [show x0 - 16 - 1 = x0 - 17 by omega, show x0 - 16 + 1 = x0 - 15 by omega,
        show 4 * k + 1 + 1 = 4 * k + 2 by omega] at hinv
    rw [hinv, h16_2, h16_1, h15_1]
    cases (cell (4 * k + 13) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h17_2 : cell (4 * k + 2) (x0 - 17) = xor (cell (4 * k + 9) (x0 - 1)) (cell (4 * k + 13) (x0 - 1)) := by
    have hinv := cell_left_inversion (4 * k + 2) (x0 - 16)
    rw [show x0 - 16 - 1 = x0 - 17 by omega, show x0 - 16 + 1 = x0 - 15 by omega,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega] at hinv
    rw [hinv, h16_3, h16_2, h15_2]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 13) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  have h17_3 : cell (4 * k + 3) (x0 - 17) = true := by
    have hinv := cell_left_inversion (4 * k + 3) (x0 - 16)
    rw [show x0 - 16 - 1 = x0 - 17 by omega, show x0 - 16 + 1 = x0 - 15 by omega,
        show 4 * k + 3 + 1 = 4 * k + 4 by omega] at hinv
    rw [hinv, h16_4, h16_3, h15_3]
    cases (cell (4 * k + 9) (x0 - 1)) <;> cases (cell (4 * k + 17) (x0 - 1)) <;> rfl
  exact ⟨h15_0, h15_1, h15_2, h15_3, h16_0, h16_1, h16_2, h16_3, h17_0, h17_1, h17_2, h17_3⟩

/-- **4-Column Horizontal Wire & 45° Photon Wave Corollary (`period4_0001_four_col_horizontal_wire_and_photon_wave`):**
Under `hper4_0001`, `hskel`, and the uniform Golden-Ratio constraint `hno11`, for every block `k ≥ K0`:
1. **4-Column Same-Time Horizontal Wire at `t = 4 * k`:**
   `cell (4 * k) (x0 - 17) = cell (4 * k) (x0 - 16) ∧ cell (4 * k) (x0 - 16) = cell (4 * k) (x0 - 15) ∧ cell (4 * k) (x0 - 15) = cell (4 * k) (x0 - 14)`
   (all 4 adjacent columns carry the exact same parity bit `xor b_{k+1} b_{k+3}` at time `4 * k`).
2. **45° Unconditional `true` Photon Wave & Layer 17 Lock:**
   `cell (4 * k + 1) (x0 - 12) = true ∧ cell (4 * k + 2) (x0 - 13) = true ∧ cell (4 * k + 3) (x0 - 14) = true ∧ cell (4 * k + 3) (x0 - 17) = true`. -/
theorem period4_0001_four_col_horizontal_wire_and_photon_wave (K0 : Nat) (x0 : Int)
    (hper4_0001 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) x0 = false ∧ cell (4 * k + 1) x0 = false ∧
      cell (4 * k + 2) x0 = false ∧ cell (4 * k + 3) x0 = true)
    (hskel : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) (x0 - 1) = false ∧ cell (4 * k + 2) (x0 - 1) = false ∧
      cell (4 * k + 3) (x0 - 1) = true)
    (hno11 : ∀ j : Nat, K0 ≤ j →
      (cell (4 * j + 5) (x0 - 1) && cell (4 * j + 9) (x0 - 1)) = false)
    (k : Nat) (hk : K0 ≤ k) :
    (cell (4 * k) (x0 - 17) = cell (4 * k) (x0 - 16) ∧
     cell (4 * k) (x0 - 16) = cell (4 * k) (x0 - 15) ∧
     cell (4 * k) (x0 - 15) = cell (4 * k) (x0 - 14)) ∧
    (cell (4 * k + 1) (x0 - 12) = true ∧
     cell (4 * k + 2) (x0 - 13) = true ∧
     cell (4 * k + 3) (x0 - 14) = true ∧
     cell (4 * k + 3) (x0 - 17) = true) := by
  have hno11_0 : (cell (4 * k + 5) (x0 - 1) && cell (4 * k + 9) (x0 - 1)) = false := hno11 k hk
  have hno11_1 : (cell (4 * k + 9) (x0 - 1) && cell (4 * k + 13) (x0 - 1)) = false := by
    have h := hno11 (k + 1) (by omega)
    rw [show 4 * (k + 1) + 5 = 4 * k + 9 by omega,
        show 4 * (k + 1) + 9 = 4 * k + 13 by omega] at h
    exact h
  rcases period4_0001_skeleton_col_minus11_and_minus12_no11 K0 x0 hper4_0001 hskel k hk hno11_0 hno11_1 with
    ⟨_, _, _, _, _, h12_1, _, _⟩
  rcases period4_0001_skeleton_col_minus13_and_minus14_no11 K0 x0 hper4_0001 hskel hno11 k hk with
    ⟨_, _, h13_2, _, h14_0, _, _, h14_3⟩
  rcases period4_0001_skeleton_col_minus15_to_minus17_no11 K0 x0 hper4_0001 hskel hno11 k hk with
    ⟨h15_0, _, _, _, h16_0, _, _, _, h17_0, _, _, h17_3⟩
  exact ⟨⟨by rw [h17_0, h16_0], by rw [h16_0, h15_0], by rw [h15_0, h14_0]⟩,
         ⟨h12_1, h13_2, h14_3, h17_3⟩⟩

-- ============================================================================
-- SECTION 7: MATHLIB MORSE–HEDLUND FACTOR COMPLEXITY, RESERVOIR FINITE-ORBIT
--            REDUCTIONS, AND UNCONDITIONAL CENTER-COLUMN SKELETON DISCHARGES
-- ============================================================================

/-- **Mathlib Morse–Hedlund Complexity Lower Bound for Aperiodic Window Sequences
(`aperiodic_window_morse_hedlund_complexity`):**
Any boolean sequence `w : Nat → Bool` that has no eventual period `M > 0` (`¬ ∃ K1 M : Nat, M > 0 ∧
∀ k : Nat, K1 ≤ k → w (k + M) = w k`) is not `EventuallyPeriodic`, and therefore by Mathlib's
Morse–Hedlund theorem (`Rule30Equivalents.ShiftOrbit`) has:
1. Factor complexity at least `n + 1` at every block length `n : Nat`
   (`n + 1 ≤ (Rule30Equivalents.ShiftOrbit.factors w n).ncard`),
2. Strictly increasing factor complexity (`(factors w n).ncard < (factors w (n + 1)).ncard`), and
3. An infinite forward shift orbit (`(Set.range (fun n : Nat => fun k => w (n + k))).Infinite`). -/
theorem aperiodic_window_morse_hedlund_complexity (w : Nat → Bool)
    (haper : ¬ ∃ (K1 M : Nat), M > 0 ∧ ∀ k : Nat, K1 ≤ k → w (k + M) = w k) :
    (∀ n : Nat, n + 1 ≤ (Rule30Equivalents.ShiftOrbit.factors w n).ncard) ∧
    (∀ n : Nat, (Rule30Equivalents.ShiftOrbit.factors w n).ncard <
      (Rule30Equivalents.ShiftOrbit.factors w (n + 1)).ncard) ∧
    (Set.range (fun n : Nat => fun k => w (n + k))).Infinite := by
  have hnot_ep : ¬ Rule30Equivalents.EventuallyPeriodic w := by
    rintro ⟨K1, M, hM, hper⟩
    exact haper ⟨K1, M, hM, hper⟩
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · by_contra hlt
    have hle : (Rule30Equivalents.ShiftOrbit.factors w n).ncard ≤ n := by omega
    exact hnot_ep ((Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le w).2 ⟨n, hle⟩)
  · by_contra hlt
    have hle : (Rule30Equivalents.ShiftOrbit.factors w (n + 1)).ncard ≤
        (Rule30Equivalents.ShiftOrbit.factors w n).ncard := by omega
    exact hnot_ep ((Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_succ_le w).2 ⟨n, hle⟩)
  · intro hfin
    exact hnot_ep ((Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_finite_shifts w).2 hfin)

/-- **Wolfram Problem 1 from Left-Neighbor Morse–Hedlund Factor Bound
(`problem1_of_left_neighbor_morse_hedlund_bound`):**
Combining Mathlib's Morse–Hedlund theorem (`eventuallyPeriodic_iff_exists_ncard_factors_le`) with
our universal two-column impossibility theorem (`no_two_periodic_columns_any_periods`), if a
periodic center column (`x = 0`) forces its left neighbor (`x = -1`) to have factor complexity
`p(n) ≤ n` at some word length `n : Nat` (for instance `n = 729` from the `3^6 = 729`-state
reservoir), then `Ruliology.CellularAutomata.Rule30Prize.Problem1` holds unconditionally. -/
theorem problem1_of_left_neighbor_morse_hedlund_bound
    (hmh : ∀ (T0 P : Nat), P > 0 → ColPeriodic T0 P 0 →
      ∃ n : Nat, (Rule30Equivalents.ShiftOrbit.factors (fun t => cell t (-1)) n).ncard ≤ n) :
    Ruliology.CellularAutomata.Rule30Prize.Problem1 := by
  rw [Rule30Equivalents.problem1_iff_not_eventuallyPeriodic]
  rintro ⟨T0, P, hP, hper0⟩
  have hcol0 : ColPeriodic T0 P 0 := fun t ht => hper0 t ht
  obtain ⟨n, hn⟩ := hmh T0 P hP hcol0
  have hep1 : Rule30Equivalents.EventuallyPeriodic (fun t => cell t (-1)) :=
    (Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le _).2 ⟨n, hn⟩
  obtain ⟨T1, Q, hQ, hper1⟩ := hep1
  have hcol1 : ColPeriodic T1 Q (-1) := fun t ht => hper1 t ht
  have h0_eq : (-1 : Int) + 1 = 0 := by omega
  rw [← h0_eq] at hcol0
  exact no_two_periodic_columns_any_periods T1 T0 Q P (-1) hQ hP hcol1 hcol0

/-- **Wolfram Problem 1 from Left-Neighbor Bounded Factor Complexity / 729-State Reservoir
(`problem1_of_left_neighbor_bounded_complexity`):**
If a periodic center column (`x = 0`) forces column `-1` to have bounded factor complexity
(`∃ C : Nat, ∀ n : Nat, (factors (fun t => cell t (-1)) n).ncard ≤ C`, such as `C = 729` from the
729-state faded-memory reservoir), then `Ruliology.CellularAutomata.Rule30Prize.Problem1` holds. -/
theorem problem1_of_left_neighbor_bounded_complexity
    (hbounded : ∀ (T0 P : Nat), P > 0 → ColPeriodic T0 P 0 →
      ∃ C : Nat, ∀ n : Nat, (Rule30Equivalents.ShiftOrbit.factors (fun t => cell t (-1)) n).ncard ≤ C) :
    Ruliology.CellularAutomata.Rule30Prize.Problem1 := by
  apply problem1_of_left_neighbor_morse_hedlund_bound
  intro T0 P hP hcol0
  obtain ⟨C, hC⟩ := hbounded T0 P hP hcol0
  exact ⟨C, hC C⟩

/-- **Wolfram Problem 1 from Left-Neighbor Finite Shift Orbit
(`problem1_of_left_neighbor_finite_shift_orbit`):**
If a periodic center column (`x = 0`) forces column `-1` to have a finite forward shift orbit
`(Set.range (fun n : Nat => fun t => cell (n + t) (-1))).Finite`, then `Ruliology.CellularAutomata.Rule30Prize.Problem1` holds. -/
theorem problem1_of_left_neighbor_finite_shift_orbit
    (hfin : ∀ (T0 P : Nat), P > 0 → ColPeriodic T0 P 0 →
      (Set.range (fun n : Nat => fun t => cell (n + t) (-1))).Finite) :
    Ruliology.CellularAutomata.Rule30Prize.Problem1 := by
  rw [Rule30Equivalents.problem1_iff_not_eventuallyPeriodic]
  rintro ⟨T0, P, hP, hper0⟩
  have hcol0 : ColPeriodic T0 P 0 := fun t ht => hper0 t ht
  have hep1 : Rule30Equivalents.EventuallyPeriodic (fun t => cell t (-1)) :=
    (Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_finite_shifts _).2 (hfin T0 P hP hcol0)
  obtain ⟨T1, Q, hQ, hper1⟩ := hep1
  have hcol1 : ColPeriodic T1 Q (-1) := fun t ht => hper1 t ht
  have h0_eq : (-1 : Int) + 1 = 0 := by omega
  rw [← h0_eq] at hcol0
  exact no_two_periodic_columns_any_periods T1 T0 Q P (-1) hQ hP hcol1 hcol0

/-- **Unconditional Discharge of `hskel` and `hno11` for Center Column `0001` via
`Rule30PeriodFourSkeleton` (`center_0001_unconditional_skeleton_and_no11`):**
If the center column `x = 0` is `0001`-periodic from block `K_init` onward
(`∀ k ≥ K_init, cell (4*k) 0 = false ∧ cell (4*k+1) 0 = false ∧ cell (4*k+2) 0 = false ∧ cell (4*k+3) 0 = true`),
then by the kernel-verified width-9 strip rank certificate `Rule30PeriodFourSkeleton.K0001`
(`skeleton_0001_explicit` and `no11_0001`), there exists a block threshold `K0 ≥ K_init` from which
BOTH the right-coupled skeleton lock `hskel` AND the Golden-Ratio adjacent-1s exclusion `hno11`
hold **unconditionally** on column `-1`! -/
theorem center_0001_unconditional_skeleton_and_no11 (K_init : Nat)
    (hper4_0001 : ∀ k : Nat, K_init ≤ k →
      cell (4 * k) 0 = false ∧ cell (4 * k + 1) 0 = false ∧
      cell (4 * k + 2) 0 = false ∧ cell (4 * k + 3) 0 = true) :
    ∃ K0 : Nat, K_init ≤ K0 ∧
      (∀ k : Nat, K0 ≤ k →
        cell (4 * k) (-1) = false ∧ cell (4 * k + 2) (-1) = false ∧ cell (4 * k + 3) (-1) = true) ∧
      (∀ j : Nat, K0 ≤ j →
        (cell (4 * j + 5) (-1) && cell (4 * j + 9) (-1)) = false) := by
  have hmod : ∀ t : Nat, 4 * K_init ≤ t → cell t 0 = decide ((t - 4 * K_init) % 4 = 3) := by
    intro t ht
    have hk := hper4_0001 (t / 4) (by omega)
    have hrem : (t - 4 * K_init) % 4 = 0 ∨ (t - 4 * K_init) % 4 = 1 ∨
        (t - 4 * K_init) % 4 = 2 ∨ (t - 4 * K_init) % 4 = 3 := by omega
    rcases hrem with h0 | h1 | h2 | h3
    · have ht0 : t = 4 * (t / 4) := by omega
      rw [h0, ht0, hk.1]; decide
    · have ht1 : t = 4 * (t / 4) + 1 := by omega
      rw [h1, ht1, hk.2.1]; decide
    · have ht2 : t = 4 * (t / 4) + 2 := by omega
      rw [h2, ht2, hk.2.2.1]; decide
    · have ht3 : t = 4 * (t / 4) + 3 := by omega
      rw [h3, ht3, hk.2.2.2]; decide
  have hwAt : ∀ t : Nat, 4 * K_init ≤ t →
      cell t 0 = Ruliology.CellularAutomata.Rule30PeriodFourSkeleton.K0001.wAt ((t - 4 * K_init) % 4) := by
    intro t ht
    rw [hmod t ht, Ruliology.CellularAutomata.Rule30PeriodFourSkeleton.wAt_0001 _ (Nat.mod_lt _ (by decide))]
  obtain ⟨T1, hT1, hskel_raw⟩ :=
    Ruliology.CellularAutomata.Rule30PeriodFourSkeleton.skeleton_0001_explicit (4 * K_init) hmod
  obtain ⟨T2, hT2, hno11_raw⟩ :=
    Ruliology.CellularAutomata.Rule30PeriodFourSkeleton.no11_0001 (4 * K_init) hwAt
  refine ⟨T1 + T2 + K_init, by omega, fun k hk => ?_, fun j hj => ?_⟩
  · have hs0 := (hskel_raw (4 * k) (by omega)).1 (by omega)
    have hs2 := (hskel_raw (4 * k + 2) (by omega)).2.2.1 (by omega)
    have hs3 := (hskel_raw (4 * k + 3) (by omega)).2.2.2 (by omega)
    exact ⟨hs0.2.2, hs2.2, hs3.2.2⟩
  · have hs5 := ((hskel_raw (4 * j + 5) (by omega)).2.1 (by omega)).2
    have hs9 := ((hskel_raw (4 * j + 9) (by omega)).2.1 (by omega)).2
    have hno := hno11_raw (4 * j + 5) (by omega) (by omega)
    have h9_eq : 4 * j + 5 + 4 = 4 * j + 9 := by omega
    rw [h9_eq] at hno
    rw [hs5, hs9]
    cases h5 : cell (4 * j + 5) 1
    · rfl
    · rw [hno h5]
      rfl

/-- **Unconditional 17-Layer Cascade, 4-Column Wire, Photon Wave, and Morse–Hedlund Complexity
for Center Column `0001` (`center_0001_unconditional_17_layer_and_morse_hedlund`):**
When the center column `x = 0` is `0001`-periodic from `K_init` onward, with **zero skeleton or
`no11` assumptions**, there exists `K0 ≥ K_init` such that:
1. For all `k ≥ K0`, the 4-column horizontal wire `cell (4*k) (-17) = cell (4*k) (-16) = cell (4*k) (-15) = cell (4*k) (-14)`
   and the 45° `true` photon wave across columns `-12..-14` (plus `-17`) hold unconditionally;
2. The phase-1 window sequence `fun k => cell (4 * k + 1) (-1)` has no eventual period `M > 0`;
3. For every block length `n : Nat`, `n + 1 ≤ (Rule30Equivalents.ShiftOrbit.factors (fun k => cell (4 * k + 1) (-1)) n).ncard`. -/
theorem center_0001_unconditional_17_layer_and_morse_hedlund (K_init : Nat)
    (hper4_0001 : ∀ k : Nat, K_init ≤ k →
      cell (4 * k) 0 = false ∧ cell (4 * k + 1) 0 = false ∧
      cell (4 * k + 2) 0 = false ∧ cell (4 * k + 3) 0 = true) :
    ∃ K0 : Nat, K_init ≤ K0 ∧
      (∀ k : Nat, K0 ≤ k →
        (cell (4 * k) (-17) = cell (4 * k) (-16) ∧
         cell (4 * k) (-16) = cell (4 * k) (-15) ∧
         cell (4 * k) (-15) = cell (4 * k) (-14)) ∧
        (cell (4 * k + 1) (-12) = true ∧
         cell (4 * k + 2) (-13) = true ∧
         cell (4 * k + 3) (-14) = true ∧
         cell (4 * k + 3) (-17) = true)) ∧
      (¬ ∃ (K1 M : Nat), M > 0 ∧ ∀ k : Nat, K1 ≤ k →
        cell (4 * (k + M) + 1) (-1) = cell (4 * k + 1) (-1)) ∧
      (∀ n : Nat, n + 1 ≤
        (Rule30Equivalents.ShiftOrbit.factors (fun k => cell (4 * k + 1) (-1)) n).ncard) := by
  obtain ⟨K0, hK0, hskel, hno11⟩ := center_0001_unconditional_skeleton_and_no11 K_init hper4_0001
  have hper_K0 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) 0 = false ∧ cell (4 * k + 1) 0 = false ∧
      cell (4 * k + 2) 0 = false ∧ cell (4 * k + 3) 0 = true :=
    fun k hk => hper4_0001 k (by omega)
  have hwire : ∀ k : Nat, K0 ≤ k →
      (cell (4 * k) (-17) = cell (4 * k) (-16) ∧
       cell (4 * k) (-16) = cell (4 * k) (-15) ∧
       cell (4 * k) (-15) = cell (4 * k) (-14)) ∧
      (cell (4 * k + 1) (-12) = true ∧
       cell (4 * k + 2) (-13) = true ∧
       cell (4 * k + 3) (-14) = true ∧
       cell (4 * k + 3) (-17) = true) := by
    intro k hk
    exact period4_0001_four_col_horizontal_wire_and_photon_wave K0 0 hper_K0 hskel hno11 k hk
  have haper : ¬ ∃ (K1 M : Nat), M > 0 ∧ ∀ k : Nat, K1 ≤ k →
      cell (4 * (k + M) + 1) (-1) = cell (4 * k + 1) (-1) := by
    rintro ⟨K1, M, hM, hper_w⟩
    exact no_periodic_universal_period4_0001_skeleton_window K0 K1 M 0 hM hper_K0 hskel hper_w
  have hmh := (aperiodic_window_morse_hedlund_complexity (fun k => cell (4 * k + 1) (-1)) haper).1
  exact ⟨K0, hK0, hwire, haper, hmh⟩

/-- **Unconditional Discharge of `hA` and Morse–Hedlund Complexity for Center Column `001` via
`Rule30EtherThreeSkeleton` (`center_001_unconditional_skeleton_and_morse_hedlund`):**
When the center column `x = 0` is `001`-periodic from `K_init` onward
(`∀ k ≥ K_init, cell (3*k) 0 = false ∧ cell (3*k+1) 0 = false ∧ cell (3*k+2) 0 = true`),
by the kernel-verified width-4 strip rank certificate `Rule30EtherThree.K001`
(`col_m1_001_skeleton`), there exists `K0 ≥ K_init` such that **without any skeleton assumption**:
1. For all `k ≥ K0`, `cell (3 * k) (-1) = false`, `cell (3 * k + 2) (-1) = true`, and the diagonal
   dipole `cell (3 * k) (-4) = !(cell (3 * k + 1) (-3))` holds unconditionally;
2. The phase-1 window sequence `fun k => cell (3 * k + 1) (-1)` has no eventual period `M > 0`;
3. For every block length `n : Nat`, `n + 1 ≤ (Rule30Equivalents.ShiftOrbit.factors (fun k => cell (3 * k + 1) (-1)) n).ncard`. -/
theorem center_001_unconditional_skeleton_and_morse_hedlund (K_init : Nat)
    (hper3_001 : ∀ k : Nat, K_init ≤ k →
      cell (3 * k) 0 = false ∧ cell (3 * k + 1) 0 = false ∧ cell (3 * k + 2) 0 = true) :
    ∃ K0 : Nat, K_init ≤ K0 ∧
      (∀ k : Nat, K0 ≤ k →
        cell (3 * k) (-1) = false ∧ cell (3 * k + 2) (-1) = true ∧
        cell (3 * k) (-4) = !(cell (3 * k + 1) (-3))) ∧
      (¬ ∃ (K1 M : Nat), M > 0 ∧ ∀ k : Nat, K1 ≤ k →
        cell (3 * (k + M) + 1) (-1) = cell (3 * k + 1) (-1)) ∧
      (∀ n : Nat, n + 1 ≤
        (Rule30Equivalents.ShiftOrbit.factors (fun k => cell (3 * k + 1) (-1)) n).ncard) := by
  have hw001 : ∀ t : Nat, 3 * K_init ≤ t →
      cell t 0 = Ruliology.CellularAutomata.Rule30EtherThree.wordAt3
        Ruliology.CellularAutomata.Rule30EtherThree.w001 (t - 3 * K_init) := by
    intro t ht
    rw [Ruliology.CellularAutomata.Rule30EtherThree.wordAt3_001]
    have hk := hper3_001 (t / 3) (by omega)
    have hrem : (t - 3 * K_init) % 3 = 0 ∨ (t - 3 * K_init) % 3 = 1 ∨
        (t - 3 * K_init) % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · have ht0 : t = 3 * (t / 3) := by omega
      rw [h0, ht0, hk.1]; decide
    · have ht1 : t = 3 * (t / 3) + 1 := by omega
      rw [h1, ht1, hk.2.1]; decide
    · have ht2 : t = 3 * (t / 3) + 2 := by omega
      rw [h2, ht2, hk.2.2]; decide
  obtain ⟨T1, hT1, hskel_raw⟩ :=
    Ruliology.CellularAutomata.Rule30EtherThree.col_m1_001_skeleton (3 * K_init) hw001
  let K0 := T1 + K_init
  have hK0 : K_init ≤ K0 := by omega
  have hper_K0 : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) 0 = false ∧ cell (3 * k + 1) 0 = false ∧ cell (3 * k + 2) 0 = true :=
    fun k hk => hper3_001 k (by omega)
  have hA : ∀ k : Nat, K0 ≤ k → cell (3 * k) (-1) = false := by
    intro k hk
    exact (hskel_raw (3 * k) (by omega)).1 (by omega)
  have hdip : ∀ k : Nat, K0 ≤ k →
      cell (3 * k) (-1) = false ∧ cell (3 * k + 2) (-1) = true ∧
      cell (3 * k) (-4) = !(cell (3 * k + 1) (-3)) := by
    intro k hk
    have h1 := (period3_001_col_minus1_phases K0 0 hper_K0 k hk).2.2
    have h4 := period3_001_aperiodic_dipole K0 0 hper_K0 k hk
    exact ⟨hA k hk, h1, h4⟩
  have haper : ¬ ∃ (K1 M : Nat), M > 0 ∧ ∀ k : Nat, K1 ≤ k →
      cell (3 * (k + M) + 1) (-1) = cell (3 * k + 1) (-1) := by
    rintro ⟨K1, M, hM, hper_w⟩
    have ha : ∀ k : Nat, K0 + K1 ≤ k → cell (3 * (k + M)) (-1) = cell (3 * k) (-1) := by
      intro k hk
      rw [hA (k + M) (by omega), hA k (by omega)]
    have hb : ∀ k : Nat, K0 + K1 ≤ k → cell (3 * (k + M) + 1) (-1) = cell (3 * k + 1) (-1) :=
      fun k hk => hper_w k (by omega)
    exact no_periodic_universal_period3_001_window K0 (K0 + K1) M 0 hM hper_K0 ha hb
  have hmh := (aperiodic_window_morse_hedlund_complexity (fun k => cell (3 * k + 1) (-1)) haper).1
  exact ⟨K0, hK0, hdip, haper, hmh⟩

/-- **Unconditional Discharge of `hB`, Dual Dipoles, and Morse–Hedlund Complexity for Center Column
`0011` via `Rule30PeriodFourSkeleton` (`center_0011_unconditional_skeleton_and_morse_hedlund`):**
When the center column `x = 0` is `0011`-periodic from `K_init` onward
(`∀ k ≥ K_init, cell (4*k) 0 = false ∧ cell (4*k+1) 0 = false ∧ cell (4*k+2) 0 = true ∧ cell (4*k+3) 0 = true`),
by the kernel-verified width-4 strip rank certificate `Rule30PeriodFourSkeleton.K0011`
(`skeleton_0011_explicit`), there exists `K0 ≥ K_init` such that **without any skeleton assumption**:
1. For all `k ≥ K0`, `cell (4 * k + 1) (-1) = false`, `cell (4 * k + 2) (-1) = false`,
   `cell (4 * k + 3) (-1) = true`, and both diagonal aperiodic dipoles
   `cell (4 * k + 3) (-5) = !(cell (4 * k + 4) (-4))` and
   `cell (4 * k + 2) (-7) = !(cell (4 * k + 1) (-8))` hold unconditionally;
2. The phase-0 window sequence `fun k => cell (4 * k) (-1)` has no eventual period `M > 0`;
3. For every block length `n : Nat`, `n + 1 ≤ (Rule30Equivalents.ShiftOrbit.factors (fun k => cell (4 * k) (-1)) n).ncard`. -/
theorem center_0011_unconditional_skeleton_and_morse_hedlund (K_init : Nat)
    (hper4_0011 : ∀ k : Nat, K_init ≤ k →
      cell (4 * k) 0 = false ∧ cell (4 * k + 1) 0 = false ∧
      cell (4 * k + 2) 0 = true ∧ cell (4 * k + 3) 0 = true) :
    ∃ K0 : Nat, K_init ≤ K0 ∧
      (∀ k : Nat, K0 ≤ k →
        cell (4 * k + 1) (-1) = false ∧ cell (4 * k + 2) (-1) = false ∧
        cell (4 * k + 3) (-1) = true ∧
        cell (4 * k + 3) (-5) = !(cell (4 * k + 4) (-4)) ∧
        cell (4 * k + 2) (-7) = !(cell (4 * k + 1) (-8))) ∧
      (¬ ∃ (K1 M : Nat), M > 0 ∧ ∀ k : Nat, K1 ≤ k →
        cell (4 * (k + M)) (-1) = cell (4 * k) (-1)) ∧
      (∀ n : Nat, n + 1 ≤
        (Rule30Equivalents.ShiftOrbit.factors (fun k => cell (4 * k) (-1)) n).ncard) := by
  have hmod : ∀ t : Nat, 4 * K_init ≤ t → cell t 0 = decide (2 ≤ (t - 4 * K_init) % 4) := by
    intro t ht
    have hk := hper4_0011 (t / 4) (by omega)
    have hrem : (t - 4 * K_init) % 4 = 0 ∨ (t - 4 * K_init) % 4 = 1 ∨
        (t - 4 * K_init) % 4 = 2 ∨ (t - 4 * K_init) % 4 = 3 := by omega
    rcases hrem with h0 | h1 | h2 | h3
    · have ht0 : t = 4 * (t / 4) := by omega
      rw [h0, ht0, hk.1]; decide
    · have ht1 : t = 4 * (t / 4) + 1 := by omega
      rw [h1, ht1, hk.2.1]; decide
    · have ht2 : t = 4 * (t / 4) + 2 := by omega
      rw [h2, ht2, hk.2.2.1]; decide
    · have ht3 : t = 4 * (t / 4) + 3 := by omega
      rw [h3, ht3, hk.2.2.2]; decide
  obtain ⟨T1, hT1, hskel_raw⟩ :=
    Ruliology.CellularAutomata.Rule30PeriodFourSkeleton.skeleton_0011_explicit (4 * K_init) hmod
  let K0 := T1 + K_init
  have hK0 : K_init ≤ K0 := by omega
  have hper_K0 : ∀ k : Nat, K0 ≤ k →
      cell (4 * k) 0 = false ∧ cell (4 * k + 1) 0 = false ∧
      cell (4 * k + 2) 0 = true ∧ cell (4 * k + 3) 0 = true :=
    fun k hk => hper4_0011 k (by omega)
  have hB : ∀ k : Nat, K0 ≤ k → cell (4 * k + 1) (-1) = false := by
    intro k hk
    exact ((hskel_raw (4 * k + 1) (by omega)).2.1 (by omega)).2
  have hdip : ∀ k : Nat, K0 ≤ k →
      cell (4 * k + 1) (-1) = false ∧ cell (4 * k + 2) (-1) = false ∧
      cell (4 * k + 3) (-1) = true ∧
      cell (4 * k + 3) (-5) = !(cell (4 * k + 4) (-4)) ∧
      cell (4 * k + 2) (-7) = !(cell (4 * k + 1) (-8)) := by
    intro k hk
    have hm1 := period4_col_minus1_phases K0 0 hper_K0 k hk
    have hd1 := period4_aperiodic_dipole K0 0 hper_K0 k hk
    have hd2 := (period4_0011_skeleton_col_minus8_and_second_dipole K0 0 hper_K0 hB k hk).2
    exact ⟨hB k hk, hm1.2.2.1, hm1.2.2.2, hd1, hd2⟩
  have haper : ¬ ∃ (K1 M : Nat), M > 0 ∧ ∀ k : Nat, K1 ≤ k →
      cell (4 * (k + M)) (-1) = cell (4 * k) (-1) := by
    rintro ⟨K1, M, hM, hper_w⟩
    have ha : ∀ k : Nat, K0 + K1 ≤ k → cell (4 * (k + M)) (-1) = cell (4 * k) (-1) :=
      fun k hk => hper_w k (by omega)
    have hb : ∀ k : Nat, K0 + K1 ≤ k → cell (4 * (k + M) + 1) (-1) = cell (4 * k + 1) (-1) := by
      intro k hk
      rw [hB (k + M) (by omega), hB k (by omega)]
    exact no_periodic_universal_period4_window K0 (K0 + K1) M 0 hM hper_K0 ha hb
  have hmh := (aperiodic_window_morse_hedlund_complexity (fun k => cell (4 * k) (-1)) haper).1
  exact ⟨K0, hK0, hdip, haper, hmh⟩

end Rule30EtherDiscrepancy

/-! ### 6.3 Kernel Axiom Audit (`#guard_msgs` / `#print axioms` Verification) -/

/-- info: 'Rule30EtherDiscrepancy.problem1_of_faded_memory_periodicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.problem1_of_faded_memory_periodicity

/-- info: 'Rule30EtherDiscrepancy.no_two_periodic_columns_any_periods' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.no_two_periodic_columns_any_periods

/-- info: 'Rule30EtherDiscrepancy.no_constant_col4_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.no_constant_col4_window

/-- info: 'Rule30EtherDiscrepancy.period2_col_minus7_torus_emergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period2_col_minus7_torus_emergence

/-- info: 'Rule30EtherDiscrepancy.period4_col_minus7_torus_emergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_col_minus7_torus_emergence

/-- info: 'Rule30EtherDiscrepancy.period3_011_12x3_torus_emergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period3_011_12x3_torus_emergence

/-- info: 'Rule30EtherDiscrepancy.period2_aperiodic_dipole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period2_aperiodic_dipole

/-- info: 'Rule30EtherDiscrepancy.period4_aperiodic_dipole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_aperiodic_dipole

/-- info: 'Rule30EtherDiscrepancy.period3_011_aperiodic_dipole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period3_011_aperiodic_dipole

/-- info: 'Rule30EtherDiscrepancy.period3_001_aperiodic_dipole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period3_001_aperiodic_dipole

/-- info: 'Rule30EtherDiscrepancy.period4_0011_skeleton_col_minus2_to_minus5_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0011_skeleton_col_minus2_to_minus5_collapse

/-- info: 'Rule30EtherDiscrepancy.period4_0011_skeleton_col_minus6_and_minus7_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0011_skeleton_col_minus6_and_minus7_collapse

/-- info: 'Rule30EtherDiscrepancy.period4_0011_skeleton_col_minus8_and_second_dipole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0011_skeleton_col_minus8_and_second_dipole

/-- info: 'Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus2_to_minus5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus2_to_minus5

/-- info: 'Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus6_clone_and_minus7_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus6_clone_and_minus7_zero

/-- info: 'Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus8_to_minus10_no11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus8_to_minus10_no11

/-- info: 'Rule30EtherDiscrepancy.period4_0111_col_minus1_to_minus4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0111_col_minus1_to_minus4

/-- info: 'Rule30EtherDiscrepancy.period4_0111_col_minus5_to_minus7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0111_col_minus5_to_minus7

/-- info: 'Rule30EtherDiscrepancy.period4_0111_aperiodic_dipoles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0111_aperiodic_dipoles

/-- info: 'Rule30EtherDiscrepancy.no_periodic_universal_period4_0111_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.no_periodic_universal_period4_0111_window

/-- info: 'Rule30EtherDiscrepancy.no_periodic_universal_period4_0001_skeleton_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.no_periodic_universal_period4_0001_skeleton_window

/-- info: 'Rule30EtherDiscrepancy.period4_0001_no11_left_vacuum_clash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_no11_left_vacuum_clash

/-- info: 'Rule30EtherDiscrepancy.period4_16_words_orbit_classification' does not depend on any axioms -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_16_words_orbit_classification

/-- info: 'Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus11_and_minus12_no11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus11_and_minus12_no11

/-- info: 'Rule30EtherDiscrepancy.period4_0001_col_minus12_vertical_dipole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_col_minus12_vertical_dipole

/-- info: 'Rule30EtherDiscrepancy.period4_0111_col_minus8_and_sync' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0111_col_minus8_and_sync

/-- info: 'Rule30EtherDiscrepancy.period2_4_words_orbit_classification' does not depend on any axioms -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period2_4_words_orbit_classification

/-- info: 'Rule30EtherDiscrepancy.period3_8_words_orbit_classification' does not depend on any axioms -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period3_8_words_orbit_classification

/-- info: 'Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus13_and_minus14_no11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus13_and_minus14_no11

/-- info: 'Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus15_to_minus17_no11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_skeleton_col_minus15_to_minus17_no11

/-- info: 'Rule30EtherDiscrepancy.period4_0001_four_col_horizontal_wire_and_photon_wave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.period4_0001_four_col_horizontal_wire_and_photon_wave

/--
info: 'Rule30EtherDiscrepancy.aperiodic_window_morse_hedlund_complexity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.aperiodic_window_morse_hedlund_complexity

/--
info: 'Rule30EtherDiscrepancy.problem1_of_left_neighbor_morse_hedlund_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.problem1_of_left_neighbor_morse_hedlund_bound

/--
info: 'Rule30EtherDiscrepancy.problem1_of_left_neighbor_bounded_complexity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.problem1_of_left_neighbor_bounded_complexity

/--
info: 'Rule30EtherDiscrepancy.problem1_of_left_neighbor_finite_shift_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.problem1_of_left_neighbor_finite_shift_orbit

/--
info: 'Rule30EtherDiscrepancy.center_0001_unconditional_skeleton_and_no11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.center_0001_unconditional_skeleton_and_no11

/--
info: 'Rule30EtherDiscrepancy.center_0001_unconditional_17_layer_and_morse_hedlund' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.center_0001_unconditional_17_layer_and_morse_hedlund

/--
info: 'Rule30EtherDiscrepancy.center_001_unconditional_skeleton_and_morse_hedlund' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.center_001_unconditional_skeleton_and_morse_hedlund

/--
info: 'Rule30EtherDiscrepancy.center_0011_unconditional_skeleton_and_morse_hedlund' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30EtherDiscrepancy.center_0011_unconditional_skeleton_and_morse_hedlund
