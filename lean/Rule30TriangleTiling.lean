import Ruliology.CellularAutomata.Rule30Prize
import Rule30

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

namespace Rule30TriangleTiling

theorem cell_neg1_eq (t : Nat) :
    cell t (-1) = bne (center (t + 1)) (center t || cell t 1) := by
  simpa [center] using cell_left t 0

theorem cell_neg2_eq (t : Nat) :
    cell t (-2) = bne (cell (t + 1) (-1)) (cell t (-1) || center t) := by
  simpa [center] using cell_left t (-1)

theorem cell_neg3_eq (t : Nat) :
    cell t (-3) = bne (cell (t + 1) (-2)) (cell t (-2) || cell t (-1)) := by
  simpa using cell_left t (-2)

theorem cell_neg4_eq (t : Nat) :
    cell t (-4) = bne (cell (t + 1) (-3)) (cell t (-3) || cell t (-2)) := by
  simpa using cell_left t (-3)

/-- Any 5-step alternating window `0, 1, 0, 1, 0` in the center column
    deterministically forces `cell t (-4) = false` at the top of the depth-4
    left triangle, regardless of all surrounding neighbor cells. -/
theorem col4_white_of_alt_window (t : Nat)
    (h0 : center t = false)
    (h1 : center (t + 1) = true)
    (h2 : center (t + 2) = false)
    (h3 : center (t + 3) = true)
    (h4 : center (t + 4) = false) :
    cell t (-4) = false := by
  have sl1_0 := cell_neg1_eq t
  have sl1_1 := cell_neg1_eq (t + 1)
  have sl1_2 := cell_neg1_eq (t + 2)
  have sl1_3 := cell_neg1_eq (t + 3)
  have sl2_0 := cell_neg2_eq t
  have sl2_1 := cell_neg2_eq (t + 1)
  have sl2_2 := cell_neg2_eq (t + 2)
  have sl3_0 := cell_neg3_eq t
  have sl3_1 := cell_neg3_eq (t + 1)
  have sl4_0 := cell_neg4_eq t
  have e1 : t + 1 + 1 = t + 2 := by omega
  have e2 : t + 2 + 1 = t + 3 := by omega
  have e3 : t + 3 + 1 = t + 4 := by omega
  rw [e1] at sl1_1 sl2_1 sl3_1
  rw [e2] at sl1_2 sl2_2
  rw [e3] at sl1_3
  unfold center at h0 h1 h2 h3 h4
  have hb1 : cell (t + 1) 1 = (cell t 1 || cell t 2) := by
    show rule (cell t (1 - 1)) (cell t 1) (cell t (1 + 1)) = _
    rw [show (1 : Int) - 1 = 0 by rfl, h0, show (1 : Int) + 1 = 2 by rfl]
    cases cell t 1 <;> cases cell t 2 <;> rfl
  have hb2 : cell (t + 2) 1 = !(cell (t + 1) 1 || cell (t + 1) 2) := by
    show rule (cell (t + 1) (1 - 1)) (cell (t + 1) 1) (cell (t + 1) (1 + 1)) = _
    rw [show (1 : Int) - 1 = 0 by rfl, h1, show (1 : Int) + 1 = 2 by rfl]
    cases cell (t + 1) 1 <;> cases cell (t + 1) 2 <;> rfl
  rw [sl4_0, sl3_0, sl3_1, sl2_0, sl2_1, sl2_2, sl1_0, sl1_1, sl1_2, sl1_3]
  unfold center
  rw [h0, h1, h2, h3, h4, hb2, hb1]
  cases cell t 1 <;> cases cell t 2 <;> cases cell (t + 1) 2 <;> cases cell (t + 3) 1 <;> rfl

/-- **Side-by-Side Triangle Tiling & Seam Cancellation for Triad Block B1 (`0011`, length 4)**:
    When a `B1 = 0011` block at `[t, t+3]` is stacked before another block starting at `t+4`
    (with `center (t+4) = 0, center (t+5) = 0`):
    - `center` on `[t, t+5]` is `0, 0, 1, 1, 0, 0`
    - `Col -1` on `[t, t+6]` is `x, 0, 0, 1, y, z, w`
    Then the full 4-step segment `Col -4` on `[t, t+3]` is `(x, !y, z, !w)`:
    1. `cell t (-4) = cell t (-1)` (`x`)
    2. `cell (t + 1) (-4) = !(cell (t + 4) (-1))` (`!y`, transported 3 steps up along `(t+4,-1) -> (t+1,-4)`)
    3. `cell (t + 2) (-4) = cell (t + 5) (-1)` (`z`, with `y` cancelling via `y ⊕ y = 0`!)
    4. `cell (t + 3) (-4) = !(cell (t + 6) (-1))` (`!w`, with both `y` and `z` cancelling at the seam!) -/
theorem triad_B1_side_by_side_triangle_tiling (t : Nat)
    (hc0 : center t = false)
    (hc1 : center (t + 1) = false)
    (hc2 : center (t + 2) = true)
    (hc3 : center (t + 3) = true)
    (hc4 : center (t + 4) = false)
    (hc5 : center (t + 5) = false)
    (hm1 : cell (t + 1) (-1) = false)
    (hm2 : cell (t + 2) (-1) = false)
    (hm3 : cell (t + 3) (-1) = true) :
    cell t (-4) = cell t (-1) ∧
    cell (t + 1) (-4) = !(cell (t + 4) (-1)) ∧
    cell (t + 2) (-4) = cell (t + 5) (-1) ∧
    cell (t + 3) (-4) = !(cell (t + 6) (-1)) := by
  have s2_0 := cell_neg2_eq t
  have s2_1 := cell_neg2_eq (t + 1)
  have s2_2 := cell_neg2_eq (t + 2)
  have s2_3 := cell_neg2_eq (t + 3)
  have s2_4 := cell_neg2_eq (t + 4)
  have s2_5 := cell_neg2_eq (t + 5)
  have s3_0 := cell_neg3_eq t
  have s3_1 := cell_neg3_eq (t + 1)
  have s3_2 := cell_neg3_eq (t + 2)
  have s3_3 := cell_neg3_eq (t + 3)
  have s3_4 := cell_neg3_eq (t + 4)
  have s4_0 := cell_neg4_eq t
  have s4_1 := cell_neg4_eq (t + 1)
  have s4_2 := cell_neg4_eq (t + 2)
  have s4_3 := cell_neg4_eq (t + 3)
  have e1 : t + 1 + 1 = t + 2 := by omega
  have e2 : t + 2 + 1 = t + 3 := by omega
  have e3 : t + 3 + 1 = t + 4 := by omega
  have e4 : t + 4 + 1 = t + 5 := by omega
  have e5 : t + 5 + 1 = t + 6 := by omega
  rw [e1] at s2_1 s3_1 s4_1
  rw [e2] at s2_2 s3_2 s4_2
  rw [e3] at s2_3 s3_3 s4_3
  rw [e4] at s2_4 s3_4
  rw [e5] at s2_5
  rw [s4_0, s4_1, s4_2, s4_3]
  rw [s3_0, s3_1, s3_2, s3_3, s3_4]
  rw [s2_0, s2_1, s2_2, s2_3, s2_4, s2_5]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hm1, hm2, hm3]
  generalize cell t (-1) = x
  generalize cell (t + 4) (-1) = y
  generalize cell (t + 5) (-1) = z
  generalize cell (t + 6) (-1) = w
  cases x <;> cases y <;> cases z <;> cases w <;> decide

/-- **Side-by-Side Triangle Tiling & Seam Cancellation for Triad Block B2 (`00011`, length 5)**:
    When a `B2 = 00011` block at `[t, t+4]` is stacked before another block starting at `t+5`
    (with `center (t+5) = 0, center (t+6) = 0`):
    - `center` on `[t, t+6]` is `0, 0, 0, 1, 1, 0, 0`
    - `Col -1` on `[t, t+7]` is `x, 1, 0, 0, 1, y, z, w`
    Then the full 5-step segment `Col -4` on `[t, t+4]` is `(x, 1, !y, z, !w)`:
    1. `cell t (-4) = cell t (-1)` (`x`)
    2. `cell (t + 1) (-4) = true` (deterministic `1` between the two triangles where `x` and `y` cancel!)
    3. `cell (t + 2) (-4) = !(cell (t + 5) (-1))` (`!y`, transported 3 steps up along `(t+5,-1) -> (t+2,-4)`)
    4. `cell (t + 3) (-4) = cell (t + 6) (-1)` (`z`, with `y` cancelling via `y ⊕ y = 0`!)
    5. `cell (t + 4) (-4) = !(cell (t + 7) (-1))` (`!w`, with both `y` and `z` cancelling at the seam!) -/
theorem triad_B2_side_by_side_triangle_tiling (t : Nat)
    (hc0 : center t = false)
    (hc1 : center (t + 1) = false)
    (hc2 : center (t + 2) = false)
    (hc3 : center (t + 3) = true)
    (hc4 : center (t + 4) = true)
    (hc5 : center (t + 5) = false)
    (hc6 : center (t + 6) = false)
    (hm1 : cell (t + 1) (-1) = true)
    (hm2 : cell (t + 2) (-1) = false)
    (hm3 : cell (t + 3) (-1) = false)
    (hm4 : cell (t + 4) (-1) = true) :
    cell t (-4) = cell t (-1) ∧
    cell (t + 1) (-4) = true ∧
    cell (t + 2) (-4) = !(cell (t + 5) (-1)) ∧
    cell (t + 3) (-4) = cell (t + 6) (-1) ∧
    cell (t + 4) (-4) = !(cell (t + 7) (-1)) := by
  have s2_0 := cell_neg2_eq t
  have s2_1 := cell_neg2_eq (t + 1)
  have s2_2 := cell_neg2_eq (t + 2)
  have s2_3 := cell_neg2_eq (t + 3)
  have s2_4 := cell_neg2_eq (t + 4)
  have s2_5 := cell_neg2_eq (t + 5)
  have s2_6 := cell_neg2_eq (t + 6)
  have s3_0 := cell_neg3_eq t
  have s3_1 := cell_neg3_eq (t + 1)
  have s3_2 := cell_neg3_eq (t + 2)
  have s3_3 := cell_neg3_eq (t + 3)
  have s3_4 := cell_neg3_eq (t + 4)
  have s3_5 := cell_neg3_eq (t + 5)
  have s4_0 := cell_neg4_eq t
  have s4_1 := cell_neg4_eq (t + 1)
  have s4_2 := cell_neg4_eq (t + 2)
  have s4_3 := cell_neg4_eq (t + 3)
  have s4_4 := cell_neg4_eq (t + 4)
  have e1 : t + 1 + 1 = t + 2 := by omega
  have e2 : t + 2 + 1 = t + 3 := by omega
  have e3 : t + 3 + 1 = t + 4 := by omega
  have e4 : t + 4 + 1 = t + 5 := by omega
  have e5 : t + 5 + 1 = t + 6 := by omega
  have e6 : t + 6 + 1 = t + 7 := by omega
  rw [e1] at s2_1 s3_1 s4_1
  rw [e2] at s2_2 s3_2 s4_2
  rw [e3] at s2_3 s3_3 s4_3
  rw [e4] at s2_4 s3_4 s4_4
  rw [e5] at s2_5 s3_5
  rw [e6] at s2_6
  rw [s4_0, s4_1, s4_2, s4_3, s4_4]
  rw [s3_0, s3_1, s3_2, s3_3, s3_4, s3_5]
  rw [s2_0, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hm1, hm2, hm3, hm4]
  generalize cell t (-1) = x
  generalize cell (t + 5) (-1) = y
  generalize cell (t + 6) (-1) = z
  generalize cell (t + 7) (-1) = w
  cases x <;> cases y <;> cases z <;> cases w <;> decide

/-- **Side-by-Side Triangle Tiling, Complete Top-Bit Absorption & Seam Cancellation for Triad Block B3 (`000011`, length 6)**:
    When a `B3 = 000011` block at `[t, t+5]` is stacked before another block starting at `t+6`
    (with `center (t+6) = 0, center (t+7) = 0`):
    - `center` on `[t, t+7]` is `0, 0, 0, 0, 1, 1, 0, 0`
    - `Col -1` on `[t, t+8]` is `x, 1, 1, 0, 0, 1, y, z, w`
    Then the full 6-step segment `Col -4` on `[t, t+5]` is `(1, 1, 1, !y, z, !w)`, where the top
    boundary bit `x = cell t (-1)` is completely absorbed (`1, 1, 1`):
    1. `cell t (-4) = true` (deterministic `1`: `x` is completely absorbed by the `11` pair in `Col -1`!)
    2. `cell (t + 1) (-4) = true` (deterministic `1`)
    3. `cell (t + 2) (-4) = true` (deterministic `1`)
    4. `cell (t + 3) (-4) = !(cell (t + 6) (-1))` (`!y`, transported 3 steps up along `(t+6,-1) -> (t+3,-4)`)
    5. `cell (t + 4) (-4) = cell (t + 7) (-1)` (`z`, with `y` cancelling via `y ⊕ y = 0`!)
    6. `cell (t + 5) (-4) = !(cell (t + 8) (-1))` (`!w`, with both `y` and `z` cancelling at the seam!) -/
theorem triad_B3_side_by_side_triangle_tiling (t : Nat)
    (hc0 : center t = false)
    (hc1 : center (t + 1) = false)
    (hc2 : center (t + 2) = false)
    (hc3 : center (t + 3) = false)
    (hc4 : center (t + 4) = true)
    (hc5 : center (t + 5) = true)
    (hc6 : center (t + 6) = false)
    (hc7 : center (t + 7) = false)
    (hm1 : cell (t + 1) (-1) = true)
    (hm2 : cell (t + 2) (-1) = true)
    (hm3 : cell (t + 3) (-1) = false)
    (hm4 : cell (t + 4) (-1) = false)
    (hm5 : cell (t + 5) (-1) = true) :
    cell t (-4) = true ∧
    cell (t + 1) (-4) = true ∧
    cell (t + 2) (-4) = true ∧
    cell (t + 3) (-4) = !(cell (t + 6) (-1)) ∧
    cell (t + 4) (-4) = cell (t + 7) (-1) ∧
    cell (t + 5) (-4) = !(cell (t + 8) (-1)) := by
  have s2_0 := cell_neg2_eq t
  have s2_1 := cell_neg2_eq (t + 1)
  have s2_2 := cell_neg2_eq (t + 2)
  have s2_3 := cell_neg2_eq (t + 3)
  have s2_4 := cell_neg2_eq (t + 4)
  have s2_5 := cell_neg2_eq (t + 5)
  have s2_6 := cell_neg2_eq (t + 6)
  have s2_7 := cell_neg2_eq (t + 7)
  have s3_0 := cell_neg3_eq t
  have s3_1 := cell_neg3_eq (t + 1)
  have s3_2 := cell_neg3_eq (t + 2)
  have s3_3 := cell_neg3_eq (t + 3)
  have s3_4 := cell_neg3_eq (t + 4)
  have s3_5 := cell_neg3_eq (t + 5)
  have s3_6 := cell_neg3_eq (t + 6)
  have s4_0 := cell_neg4_eq t
  have s4_1 := cell_neg4_eq (t + 1)
  have s4_2 := cell_neg4_eq (t + 2)
  have s4_3 := cell_neg4_eq (t + 3)
  have s4_4 := cell_neg4_eq (t + 4)
  have s4_5 := cell_neg4_eq (t + 5)
  have e1 : t + 1 + 1 = t + 2 := by omega
  have e2 : t + 2 + 1 = t + 3 := by omega
  have e3 : t + 3 + 1 = t + 4 := by omega
  have e4 : t + 4 + 1 = t + 5 := by omega
  have e5 : t + 5 + 1 = t + 6 := by omega
  have e6 : t + 6 + 1 = t + 7 := by omega
  have e7 : t + 7 + 1 = t + 8 := by omega
  rw [e1] at s2_1 s3_1 s4_1
  rw [e2] at s2_2 s3_2 s4_2
  rw [e3] at s2_3 s3_3 s4_3
  rw [e4] at s2_4 s3_4 s4_4
  rw [e5] at s2_5 s3_5 s4_5
  rw [e6] at s2_6 s3_6
  rw [e7] at s2_7
  rw [s4_0, s4_1, s4_2, s4_3, s4_4, s4_5]
  rw [s3_0, s3_1, s3_2, s3_3, s3_4, s3_5, s3_6]
  rw [s2_0, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hm1, hm2, hm3, hm4, hm5]
  generalize cell t (-1) = x
  generalize cell (t + 6) (-1) = y
  generalize cell (t + 7) (-1) = z
  generalize cell (t + 8) (-1) = w
  cases x <;> cases y <;> cases z <;> cases w <;> decide

end Rule30TriangleTiling
