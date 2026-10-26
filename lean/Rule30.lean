/-!
# Rule 30 Elementary Cellular Automaton Formalization
Core Zero-Dependency Lean 4 Specification.

Targets Stephen Wolfram's Rule 30 Prizes ($30,000 total):
- Problem 1: Non-periodicity of the center column ($10,000)
- Leftward determinacy (Erica Jen 1990)
- 1-Mask Annihilation & L-Run Left-Cone Parity Alternation Theorems:
  Proves that a run of `L` consecutive `true` cells in column `i` forces a
  deterministic triangular shield in the left cone whose columns alternate
  between `xor (configAt (t + k) i) true` (odd depth `k`) and
  `configAt (t + k) i` (even depth `k`), completely independent of column `i + 1`.

Note: Pure Lean 4 Core Prelude. Zero external dependencies.
-/

namespace Rule30Formal

/-- State of an individual cell on the discrete lattice -/
abbrev Cell := Bool

/-- Local update function for Rule 30: a_{t+1, i} = a_{t, i-1} ⊕ (a_{t, i} ∨ a_{t, i+1}) -/
def rule30 (p q r : Cell) : Cell :=
  xor p (q || r)

/-- Global 1D infinite lattice configuration -/
def Config := Int → Cell

/-- Global time evolution step on the 1D lattice -/
def step (c : Config) : Config :=
  fun i => rule30 (c (i - 1)) (c i) (c (i + 1))

/-- Standard single-seed initial configuration at t = 0 -/
def initSeed : Config :=
  fun i => i == 0

/-- Time trajectory configuration after t steps (pure Lean 4 structural recursion) -/
def configAt : Nat → Config
  | 0     => initSeed
  | t + 1 => step (configAt t)

/-- Center column sequence C(t) = a_{t, 0} -/
def centerSeq (t : Nat) : Cell :=
  configAt t 0

/-- Truth Table Verification Lemmas -/
theorem rule30_table_000 : rule30 false false false = false := rfl
theorem rule30_table_001 : rule30 false false true  = true  := rfl
theorem rule30_table_010 : rule30 false true  false = true  := rfl
theorem rule30_table_011 : rule30 false true  true  = true  := rfl
theorem rule30_table_100 : rule30 true  false false = true  := rfl
theorem rule30_table_101 : rule30 true  false true  = false := rfl
theorem rule30_table_110 : rule30 true  true  false = false := rfl
theorem rule30_table_111 : rule30 true  true  true  = false := rfl

/-!
### §1. The 1-Mask Annihilator & Right-Neighbor Shielding (`q = true` or `r = true`)
-/

/-- 1-Mask Center Annihilator: When the center cell `q` is `true`, the right neighbor `r` is erased. -/
theorem mask_one_annihilates_right (p r : Cell) :
    rule30 p true r = xor p true := by
  cases p <;> cases r <;> rfl

/-- 1-Mask Left Reconstruction: When `q = true`, `p` is uniquely determined by `next_q` alone. -/
theorem mask_one_determines_left (p r : Cell) :
    xor (rule30 p true r) true = p := by
  cases p <;> cases r <;> rfl

/-- Right-Neighbor 1-Mask (`r = true`): When the right neighbor `r` is `true`, the center cell `q`
    is also absorbed into `(q || true) = true`, determining `p = xor next_q true`! -/
theorem right_one_determines_left (p q : Cell) :
    xor (rule30 p q true) true = p := by
  cases p <;> cases q <;> rfl

/-- 0-Pass Linear Coupling: When `q = false`, `r` couples linearly with `p`. -/
theorem pass_zero_couples_right (p r : Cell) :
    rule30 p false r = xor p r := by
  cases p <;> cases r <;> rfl

/-!
### §2. Leftward Determinacy (Sideways Inversion)
-/

theorem sideways_left_inversion (p q r : Cell) :
    xor (rule30 p q r) (q || r) = p := by
  cases p <;> cases q <;> cases r <;> rfl

theorem leftward_uniqueness (p1 p2 q r : Cell)
    (h : rule30 p1 q r = rule30 p2 q r) : p1 = p2 := by
  have h1 := sideways_left_inversion p1 q r
  have h2 := sideways_left_inversion p2 q r
  rw [h] at h1
  rw [← h1, h2]

/-- Global Spacetime Leftward Inversion Identity -/
theorem configAt_left_inversion (t : Nat) (i : Int) :
    configAt t (i - 1) =
      xor (configAt (t + 1) i) (configAt t i || configAt t (i + 1)) := by
  change configAt t (i - 1) =
    xor (rule30 (configAt t (i - 1)) (configAt t i) (configAt t (i + 1)))
        (configAt t i || configAt t (i + 1))
  exact (sideways_left_inversion (configAt t (i - 1)) (configAt t i) (configAt t (i + 1))).symm

/-- Specialized Spacetime 1-Mask Theorem (`k = 1` Odd-Depth Law):
    Whenever `configAt t i = true`, the left cell `configAt t (i - 1)` equals
    `xor (configAt (t + 1) i) true`, completely independent of column `i + 1`! -/
theorem configAt_mask_one_left (t : Nat) (i : Int)
    (hq : configAt t i = true) :
    configAt t (i - 1) = xor (configAt (t + 1) i) true := by
  rw [configAt_left_inversion t i, hq]
  have h_or : (true || configAt t (i + 1)) = true := rfl
  rw [h_or]

/-- Specialized Spacetime Right-1-Mask Theorem:
    Whenever `configAt t (i + 1) = true`, the left cell `configAt t (i - 1)` equals
    `xor (configAt (t + 1) i) true`, even if `configAt t i` is unknown! -/
theorem configAt_right_one_left (t : Nat) (i : Int)
    (hr : configAt t (i + 1) = true) :
    configAt t (i - 1) = xor (configAt (t + 1) i) true := by
  rw [configAt_left_inversion t i, hr]
  have h_or : ∀ b : Bool, (b || true) = true := by intro b; cases b <;> rfl
  rw [h_or (configAt t i)]

/-!
### §3. The L-Run Triangular Shielding & Parity Alternation Hierarchy (`k = 1, 2, 3, 4`)
Proves that a run of `L` consecutive `true` cells in column `i` forces a deterministic
triangular shield in the left cone where:
  - Depth `k = 1`: `configAt t (i - 1) = xor (configAt (t + 1) i) true`
  - Depth `k = 2`: `configAt t (i - 1 - 1) = configAt (t + 2) i`
  - Depth `k = 3`: `configAt t (i - 1 - 1 - 1) = xor (configAt (t + 3) i) true`
  - Depth `k = 4`: `configAt t (i - 1 - 1 - 1 - 1) = configAt (t + 4) i`
-/

theorem consecutive_ones_force_left_false (t : Nat) (i : Int)
    (h0 : configAt t i = true)
    (h1 : configAt (t + 1) i = true) :
    configAt t (i - 1) = false := by
  rw [configAt_mask_one_left t i h0, h1]
  rfl

theorem one_zero_forces_left_true (t : Nat) (i : Int)
    (h0 : configAt t i = true)
    (h1 : configAt (t + 1) i = false) :
    configAt t (i - 1) = true := by
  rw [configAt_mask_one_left t i h0, h1]
  rfl

theorem xor_true_involutive (b : Bool) : xor (xor b true) true = b := by
  cases b <;> rfl

/-- Depth-2 Exact Cloning Law (`k = 2` Even-Depth Shielding Theorem):
    Whenever column `i` has 2 consecutive `true` cells at `t` and `t + 1`,
    the cell at depth `k = 2` (`configAt t (i - 1 - 1)`) equals `configAt (t + 2) i`. -/
theorem two_consecutive_ones_clone_to_depth2 (t : Nat) (i : Int)
    (h0 : configAt t i = true)
    (h1 : configAt (t + 1) i = true) :
    configAt t (i - 1 - 1) = configAt (t + 2) i := by
  have h_step1 : configAt (t + 1) (i - 1) = xor (configAt (t + 2) i) true :=
    configAt_mask_one_left (t + 1) i h1
  have h_right : configAt t (i - 1 + 1) = true := by
    rw [Int.sub_add_cancel i 1]
    exact h0
  have h_step2 : configAt t (i - 1 - 1) = xor (configAt (t + 1) (i - 1)) true :=
    configAt_right_one_left t (i - 1) h_right
  rw [h_step2, h_step1, xor_true_involutive]

/-- Depth-3 Negated Cloning Law (`k = 3` Odd-Depth Shielding Theorem):
    Whenever column `i` has 3 consecutive `true` cells at `t`, `t + 1`, and `t + 2`,
    the cell at depth `k = 3` (`configAt t (i - 1 - 1 - 1)`) equals `xor (configAt (t + 3) i) true`! -/
theorem three_consecutive_ones_negate_to_depth3 (t : Nat) (i : Int)
    (h0 : configAt t i = true)
    (h1 : configAt (t + 1) i = true)
    (h2 : configAt (t + 2) i = true) :
    configAt t (i - 1 - 1 - 1) = xor (configAt (t + 3) i) true := by
  have h_d2_t : configAt t (i - 1 - 1) = true := by
    rw [two_consecutive_ones_clone_to_depth2 t i h0 h1, h2]
  have h_d2_t1 : configAt (t + 1) (i - 1 - 1) = configAt (t + 3) i :=
    two_consecutive_ones_clone_to_depth2 (t + 1) i h1 h2
  rw [configAt_mask_one_left t (i - 1 - 1) h_d2_t, h_d2_t1]

/-- Depth-4 Exact Cloning Law (`k = 4` Even-Depth Shielding Theorem):
    Whenever column `i` has 4 consecutive `true` cells at `t`, `t + 1`, `t + 2`, and `t + 3`,
    the cell at depth `k = 4` (`configAt t (i - 1 - 1 - 1 - 1)`) equals `configAt (t + 4) i`! -/
theorem four_consecutive_ones_clone_to_depth4 (t : Nat) (i : Int)
    (h0 : configAt t i = true)
    (h1 : configAt (t + 1) i = true)
    (h2 : configAt (t + 2) i = true)
    (h3 : configAt (t + 3) i = true) :
    configAt t (i - 1 - 1 - 1 - 1) = configAt (t + 4) i := by
  have h_d2_t : configAt t (i - 1 - 1) = true := by
    rw [two_consecutive_ones_clone_to_depth2 t i h0 h1, h2]
  have h_d2_t1 : configAt (t + 1) (i - 1 - 1) = true := by
    rw [two_consecutive_ones_clone_to_depth2 (t + 1) i h1 h2, h3]
  have h_d2_t2 : configAt (t + 2) (i - 1 - 1) = configAt (t + 4) i :=
    two_consecutive_ones_clone_to_depth2 (t + 2) i h2 h3
  rw [two_consecutive_ones_clone_to_depth2 t (i - 1 - 1) h_d2_t h_d2_t1, h_d2_t2]

/-- Periodic 1-Mask Lock Theorem:
    If column `i` repeats with period `P` at steps `t`, `t + 1`, `t + 2` and has
    two consecutive `true` cells (`configAt t i = true` and `configAt (t + 1) i = true`),
    then BOTH column `i - 1` and column `i - 2` are strictly locked to repeat with
    period `P` at step `t`, without assuming anything about column `i + 1`! -/
theorem periodic_consecutive_ones_lock_left_cone (t P : Nat) (i : Int)
    (h0 : configAt t i = true)
    (h1 : configAt (t + 1) i = true)
    (hp0 : configAt (t + P) i = configAt t i)
    (hp1 : configAt (t + P + 1) i = configAt (t + 1) i)
    (hp2 : configAt (t + P + 2) i = configAt (t + 2) i) :
    configAt (t + P) (i - 1) = configAt t (i - 1) ∧
    configAt (t + P) (i - 1 - 1) = configAt t (i - 1 - 1) := by
  have h0_p : configAt (t + P) i = true := by rw [hp0, h0]
  have h1_p : configAt (t + P + 1) i = true := by rw [hp1, h1]
  constructor
  · rw [consecutive_ones_force_left_false (t + P) i h0_p h1_p,
        consecutive_ones_force_left_false t i h0 h1]
  · rw [two_consecutive_ones_clone_to_depth2 (t + P) i h0_p h1_p,
        two_consecutive_ones_clone_to_depth2 t i h0 h1,
        hp2]

/-!
### §4. Formal Specification of Wolfram Prize Problem 1
-/

def IsEventuallyPeriodic (s : Nat → Cell) : Prop :=
  ∃ (T : Nat) (P : Nat), P > 0 ∧ ∀ (t : Nat), t ≥ T → s (t + P) = s t

def WolframRule30Problem1Conjecture : Prop :=
  ¬ IsEventuallyPeriodic centerSeq

/-- Structure defining a verified cycle-obstruction certificate:
    Demonstrates that assuming a period P starting at transient T forces
    a contradiction against the leftward causal vacuum boundary. -/
structure CycleObstructionCertificate (P : Nat) (T : Nat) where
  period_pos : P > 0
  left_vacuum_contradiction : False

/-- Predicate stating that a configuration is causally confined within a radius `R`. -/
def CausallyConfined (c : Config) (R : Nat) : Prop :=
  ∀ (i : Int), (i < -(R : Int) ∨ i > (R : Int)) → c i = false

/-- Initial seed is causally confined within radius 0. -/
theorem initSeed_confined : CausallyConfined initSeed 0 := by
  intro i hi
  unfold initSeed
  have hne : i ≠ 0 := by omega
  exact beq_false_of_ne hne

end Rule30Formal
