import Mathlib.Data.Bool.Basic
import Rule30.Basic

/-!
# Leftward Determinacy (Sideways Evolution) of Rule 30

Because the Rule 30 update is linear (affine) in the left neighbor cell:
    a_{t+1, i} = a_{t, i-1} ⊕ (a_{t, i} ∨ a_{t, i+1})

The left neighbor is algebraically determined by:
    a_{t, i-1} = a_{t+1, i} ⊕ (a_{t, i} ∨ a_{t, i+1})

This is a fundamental theorem proved by Erica Jen (1990) and Wolfram:
Knowing any two adjacent vertical columns uniquely determines all columns to the left!
-/

namespace Rule30Formal

/-- Fundamental Inversion Theorem:
    The left neighbor `p` is uniquely reconstructed from the evolved value `rule30 p q r`
    and the rightward neighbors `q` and `r`. -/
theorem sideways_left_inversion (p q r : Cell) :
    xor (rule30 p q r) (q || r) = p := by
  unfold rule30
  cases p <;> cases q <;> cases r <;> rfl

/-- Corollary: Two identical column slices force identical left predecessors. -/
theorem leftward_uniqueness (p1 p2 q r : Cell)
    (h : rule30 p1 q r = rule30 p2 q r) : p1 = p2 := by
  have h1 := sideways_left_inversion p1 q r
  have h2 := sideways_left_inversion p2 q r
  rw [h] at h1
  rw [← h1, h2]

end Rule30Formal
