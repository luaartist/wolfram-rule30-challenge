import Mathlib.Data.Bool.Basic
import Mathlib.Data.Int.Basic

/-!
# Rule 30 Elementary Cellular Automaton Formalization

Formal specification of Stephen Wolfram's Rule 30 1D cellular automaton.
Rule update: a_{t+1, i} = a_{t, i-1} ⊕ (a_{t, i} ∨ a_{t, i+1})
Initial condition: a_{0, 0} = 1, a_{0, i} = 0 for i ≠ 0.
-/

namespace Rule30Formal

/-- State of an individual cell on the discrete lattice -/
abbrev Cell := Bool

/-- Local update function for Rule 30.
    Corresponds to truth table 30 = 00011110 in binary:
    (1,1,1)->0, (1,1,0)->0, (1,0,1)->0, (1,0,0)->1,
    (0,1,1)->1, (0,1,0)->1, (0,0,1)->1, (0,0,0)->0. -/
def rule30 (p q r : Cell) : Cell :=
  xor p (q || r)

/-- Global 1D infinite lattice configuration -/
def Config := Int → Cell

/-- Global time evolution step on the 1D lattice -/
def step (c : Config) : Config :=
  fun i => rule30 (c (i - 1)) (c i) (c (i + 1))

/-- Standard single-seed initial configuration at t = 0 -/
def initSeed : Config :=
  fun i => if i = 0 then true else false

/-- Time trajectory configuration after t steps -/
def configAt (t : Nat) : Config :=
  (step^[t]) initSeed

/-- Center column sequence C(t) = a_{t, 0} -/
def centerSeq (t : Nat) : Cell :=
  configAt t 0

/-- Rule 30 truth table verification lemma -/
theorem rule30_table_000 : rule30 false false false = false := rfl
theorem rule30_table_001 : rule30 false false true = true := rfl
theorem rule30_table_010 : rule30 false true false = true := rfl
theorem rule30_table_011 : rule30 false true true = true := rfl
theorem rule30_table_100 : rule30 true false false = true := rfl
theorem rule30_table_101 : rule30 true false true = false := rfl
theorem rule30_table_110 : rule30 true true false = false := rfl
theorem rule30_table_111 : rule30 true true true = false := rfl

end Rule30Formal
