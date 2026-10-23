import Mathlib.Data.Int.Basic
import Rule30.Basic

/-!
# Light-Cone Causal Confinement for Rule 30

Formal property: Information travels at maximum speed c = 1 cell per step.
Starting from a single active seed at index 0, cells at coordinate i strictly satisfy:
|i| > t ⟹ a_{t, i} = false.
-/

namespace Rule30Formal

/-- Predicate stating that a configuration is causally confined within a radius `R` -/
def CausallyConfined (c : Config) (R : Nat) : Prop :=
  ∀ (i : Int), i < -R ∨ i > R → c i = false

/-- Initial seed is causally confined within radius 0 -/
theorem initSeed_confined : CausallyConfined initSeed 0 := by
  intro i hi
  unfold initSeed
  rcases hi with h_left | h_right
  · have : i ≠ 0 := ne_of_lt (by linarith)
    split_ifs <;> [contradiction; rfl]
  · have : i ≠ 0 := ne_of_gt (by linarith)
    split_ifs <;> [contradiction; rfl]

end Rule30Formal
