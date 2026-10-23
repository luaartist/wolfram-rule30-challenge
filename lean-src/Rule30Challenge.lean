/-!
# Wolfram Rule 30 Prize Formalization & 729-State Ternary Preimage Space
Pure Lean 4 Core Prelude (Zero External Dependencies).

## Core Verified Results in This Module
1. **Rule 30 Truth Table & Algebraic Normal Form (ANF) over GF(2)**:
   Exact equivalence between Boolean `xor p (q || r)` and `(p + q + r + q * r) % 2`.
2. **Leftward Bijectivity ("Sideways Evolution" Inversion Theorem)**:
   Knowing `(a_{t+1, i}, a_{t, i}, a_{t, i+1})` uniquely determines the left neighbor `a_{t, i-1}`.
   Proved constructively with zero axioms (`by decide`).
3. **1-Mask Annihilator (`q = +1`) & 0-Pass Linear Coupling (`q = -1`) Laws**:
   - When `q = posOne` (+1), `p` is completely shielded from unknown `r = zero` (*).
   - When `q = negOne` (-1), `r` is transmitted bijectively into `p = next_q ⊕ r`.
4. **Erica Jen Inductive Step Theorem (`jen_leftward_period_transfer`)**:
   Constructive proof that periodicity of adjacent columns `i` and `i + 1` transfers
   inductively to column `i - 1`.
-/

namespace WolframRule30

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Rule 30 Local Update Rule & Leftward Bijectivity (Sideways Evolution)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Elementary Cellular Automaton Rule 30 local update function:
    `p ⊕ (q ∨ r)` where `p = a_{t, i-1}`, `q = a_{t, i}`, `r = a_{t, i+1}`. -/
def rule30Cell (p q r : Bool) : Bool :=
  xor p (q || r)

/-- Sideways (leftward) inverse operator:
    Given the next state `next_q = a_{t+1, i}` and right states `q = a_{t, i}`, `r = a_{t, i+1}`,
    uniquely recovers the left neighbor `p = a_{t, i-1}`. -/
def rule30LeftInverse (next_q q r : Bool) : Bool :=
  xor next_q (q || r)

/-- Map Bool to `{0, 1}` in `Nat` for Algebraic Normal Form (ANF) polynomial verification mod 2. -/
def boolToGF2 (b : Bool) : Nat :=
  if b then 1 else 0

/-- Algebraic Normal Form (ANF) polynomial of Rule 30 over GF(2):
    `P(p, q, r) = (p + q + r + q * r) mod 2` -/
def rule30ANF (p q r : Nat) : Nat :=
  (p + q + r + q * r) % 2

/-- Theorem 1: The Boolean Rule 30 update is identically equal to its degree-2 ANF polynomial over GF(2). -/
theorem rule30_bool_eq_anf :
    ∀ (p q r : Bool),
      boolToGF2 (rule30Cell p q r) = rule30ANF (boolToGF2 p) (boolToGF2 q) (boolToGF2 r) := by
  decide

/-- Theorem 2 (Leftward Bijectivity / Sideways Determinism):
    Recovering `p` via `rule30LeftInverse` from `(rule30Cell p q r, q, r)` is an exact identity
    for all $2^3 = 8$ neighborhood states. -/
theorem rule30_left_bijective :
    ∀ (p q r : Bool), rule30LeftInverse (rule30Cell p q r) q r = p := by
  decide

/-- Theorem 3 (Right-to-Left Involution):
    Applying `rule30Cell` to the reconstructed left neighbor yields the target next state `next_q`. -/
theorem rule30_left_surjective :
    ∀ (next_q q r : Bool), rule30Cell (rule30LeftInverse next_q q r) q r = next_q := by
  decide

/-- Theorem 4 (Sideways Injectivity):
    Distinct left neighbors `p₁ ≠ p₂` always produce distinct center-next states given fixed `(q, r)`. -/
theorem rule30_sideways_injective :
    ∀ (p₁ p₂ q r : Bool), rule30Cell p₁ q r = rule30Cell p₂ q r → p₁ = p₂ := by
  decide

/-- Verify the 8 binary bits of Rule 30's Wolfram code sum to 30. -/
def wolframRuleNumber : Nat :=
  (if rule30Cell true  true  true  then 128 else 0) +
  (if rule30Cell true  true  false then 64  else 0) +
  (if rule30Cell true  false true  then 32  else 0) +
  (if rule30Cell true  false false then 16  else 0) +
  (if rule30Cell false true  true  then 8   else 0) +
  (if rule30Cell false true  false then 4   else 0) +
  (if rule30Cell false false true  then 2   else 0) +
  (if rule30Cell false false false then 1   else 0)

theorem wolfram_rule_number_eq_30 : wolframRuleNumber = 30 := by
  rfl

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. 729-State ($3^6$) Ternary Causal Block Space (TPH 3-Arm Geometry)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Ternary constraint values for preimage tree exploration:
    `negOne` (-1 = False/0), `zero` (0 = Unconstrained/*), `posOne` (+1 = True/1). -/
inductive Trit : Type
  | negOne : Trit
  | zero   : Trit
  | posOne : Trit
  deriving DecidableEq, Repr

/-- Kleene 3-valued OR gate on `Trit`:
    `posOne` (+1) dominates even when the other input is `zero` (unconstrained *). -/
def tritOr (a b : Trit) : Trit :=
  match a, b with
  | .posOne, _       => .posOne
  | _,       .posOne => .posOne
  | .negOne, .negOne => .negOne
  | _,       _       => .zero

/-- Kleene 3-valued XOR gate on `Trit`:
    Propagates known parity when both inputs are determined, otherwise `zero` (*). -/
def tritXor (a b : Trit) : Trit :=
  match a, b with
  | .negOne, .negOne => .negOne
  | .negOne, .posOne => .posOne
  | .posOne, .negOne => .posOne
  | .posOne, .posOne => .negOne
  | _,       _       => .zero

/-- Ternary sideways Rule 30 operator:
    Notice that when `q = posOne` (+1), `tritOr q r = posOne` regardless of whether `r = zero` (*)! -/
def tritRule30Sideways (next_q q r : Trit) : Trit :=
  tritXor next_q (tritOr q r)

/-- Theorem 5A (1-Mask Annihilator / Shielding Property of `q = +1`):
    Whenever the center cell `q` is True (`posOne`), the sideways preimage `p = a_{t, i-1}`
    is completely independent of the right neighbor `r = a_{t, i+1}`, even when `r` is unconstrained (`zero`)! -/
theorem trit_sideways_masking_when_q_true :
    ∀ (next_q r : Trit),
      tritRule30Sideways next_q .posOne r = tritXor next_q .posOne := by
  intro next_q r
  cases next_q <;> cases r <;> rfl

/-- Theorem 5B (0-Pass Linear Coupling Property of `q = -1`):
    Whenever the center cell `q` is False (`negOne`), the sideways preimage `p = a_{t, i-1}`
    equals `tritXor next_q r`, transmitting the right-column variable `r` into the left cone
    where it collides with the left light-cone zero boundary! -/
theorem trit_sideways_transmission_when_q_false :
    ∀ (next_q r : Trit),
      tritRule30Sideways next_q .negOne r = tritXor next_q r := by
  intro next_q r
  cases next_q <;> cases r <;> rfl

/-- Embedding of determined `Bool` states into `Trit`. -/
def boolToTrit (b : Bool) : Trit :=
  if b then .posOne else .negOne

/-- Theorem 6: `tritRule30Sideways` conservatively extends exact Boolean sideways evolution. -/
theorem trit_sideways_extends_bool :
    ∀ (next_q q r : Bool),
      tritRule30Sideways (boolToTrit next_q) (boolToTrit q) (boolToTrit r) =
        boolToTrit (rule30LeftInverse next_q q r) := by
  decide

/-- A $2 \times 3$ local spacetime causal neighborhood has 6 ternary cells, spanning $3^6 = 729$ states. -/
def ternaryNeighborhoodCardinality : Nat := 3 ^ 6

/-- Theorem 7: The $2 \times 3$ ternary causal neighborhood matches the 729-state TPH lattice cardinality. -/
theorem ternary_neighborhood_eq_729 :
    ternaryNeighborhoodCardinality = 729 := by
  rfl

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §3. Global Spacetime Evolution, Erica Jen Inductive Transfer & Prize Targets
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Initial configuration at `t = 0`: a single active (`true`) cell at `i = 0`. -/
def initialRow (i : Int) : Bool :=
  i == 0

/-- Global synchronous step of 1D Rule 30 across the integer lattice `ℤ`. -/
def stepRow (row : Int → Bool) (i : Int) : Bool :=
  rule30Cell (row (i - 1)) (row i) (row (i + 1))

/-- Spacetime configuration `a(t, i)` at time step `t : Nat` and spatial column `i : Int`. -/
def spacetime : Nat → Int → Bool
  | 0,     i => initialRow i
  | t + 1, i => stepRow (spacetime t) i

/-- The center column sequence `C(t) = a(t, 0)` targeted by the three $10,000 Rule 30 Prizes. -/
def centerColumn (t : Nat) : Bool :=
  spacetime t 0

/-- Theorem 8 (Global Leftward Bijectivity in Spacetime):
    At every spacetime coordinate `(t, i)`, the cell `a(t, i - 1)` is uniquely determined by
    `a(t + 1, i)`, `a(t, i)`, and `a(t, i + 1)`. -/
theorem spacetime_left_inversion (t : Nat) (i : Int) :
    spacetime t (i - 1) =
      rule30LeftInverse (spacetime (t + 1) i) (spacetime t i) (spacetime t (i + 1)) := by
  unfold spacetime stepRow
  exact (rule30_left_bijective (spacetime t (i - 1)) (spacetime t i) (spacetime t (i + 1))).symm

/-- Theorem 9 (Erica Jen Leftward Periodicity Transfer Lemma):
    If column `i` repeats at `t` and `t + 1` with period `P`, and column `i + 1` repeats at `t`
    with period `P`, then column `i - 1` is forced to repeat at `t` with period `P`. -/
theorem jen_leftward_period_transfer
    (t P : Nat) (i : Int)
    (h_col_i_t   : spacetime (t + P) i = spacetime t i)
    (h_col_i_t1  : spacetime (t + 1 + P) i = spacetime (t + 1) i)
    (h_col_ip1_t : spacetime (t + P) (i + 1) = spacetime t (i + 1)) :
    spacetime (t + P) (i - 1) = spacetime t (i - 1) := by
  rw [spacetime_left_inversion (t + P) i, spacetime_left_inversion t i]
  have h_shift : t + P + 1 = t + 1 + P := by omega
  rw [h_shift, h_col_i_t1, h_col_i_t, h_col_ip1_t]

/-- Predicate: A column `i : Int` is eventually periodic with transient `T` and period `P > 0`. -/
def ColumnEventuallyPeriodicWith (i : Int) (T P : Nat) : Prop :=
  P > 0 ∧ ∀ t : Nat, t ≥ T → spacetime (t + P) i = spacetime t i

/-- Theorem 10 (Inductive Two-Column Leftward Periodicity Propagation):
    If adjacent columns `i` and `i + 1` are both eventually periodic with common transient `T`
    and period `P`, then column `i - 1` is also eventually periodic with transient `T` and period `P`. -/
theorem adjacent_periodic_propagates_left
    (i : Int) (T P : Nat)
    (h_i   : ColumnEventuallyPeriodicWith i T P)
    (h_ip1 : ColumnEventuallyPeriodicWith (i + 1) T P) :
    ColumnEventuallyPeriodicWith (i - 1) T P := by
  refine ⟨h_i.1, ?_⟩
  intro t ht
  apply jen_leftward_period_transfer t P i
  · exact h_i.2 t ht
  · exact h_i.2 (t + 1) (by omega)
  · exact h_ip1.2 t ht

/-- Predicate: A column `i : Int` is eventually periodic for some transient `T` and period `P > 0`. -/
def ColumnEventuallyPeriodic (i : Int) : Prop :=
  ∃ T P : Nat, ColumnEventuallyPeriodicWith i T P

/-- Stepping-Stone Target (Erica Jen's Two-Column Non-Periodicity Theorem):
    No two adjacent columns `i` and `i + 1` can simultaneously be eventually periodic. -/
def JenAdjacentColumnsNonPeriodic (i : Int) : Prop :=
  ¬ (ColumnEventuallyPeriodic i ∧ ColumnEventuallyPeriodic (i + 1))

/-- Official Wolfram Rule 30 Prize Problem 1 ($10,000 Target Statement):
    The center column `i = 0` is never eventually periodic. -/
def WolframPrizeProblem1 : Prop :=
  ¬ ColumnEventuallyPeriodic 0

end WolframRule30
