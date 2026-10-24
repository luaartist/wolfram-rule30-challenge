import Ruliology.CellularAutomata.Rule30Jen

/-!
# Ether Discrepancy Skeleton: Period 4 (0011) - WORK IN PROGRESS

STATUS: skeleton with 4 sorries (E_rule30, d_sideways, d_gated_shield,
d_gated_window). The decided theorems (torus rule check, column readings,
row nonzero) are kernel-verified. The remaining proofs are the ZMod
lifting lemma and the boolean algebra of the gated transport law.

## The ether (verified)

The 7x4 ether torus (rows t mod 4, columns x mod 7):

```
t=0: [1,0,0,0,0,0,0]
t=1: [1,1,0,0,0,0,1]
t=2: [0,0,1,0,0,1,1]
t=3: [1,1,1,1,1,1,0]
```

Column 5 reads [0,0,1,1] (the 0011 word); column 1 reads [0,1,0,1] (01).
The ether satisfies Rule 30 with wraparound on Z/4 x Z/7 (decided below).

## The discrepancy field

`d t x = xor (cell t x) (E t x)`. The Gated Transport Law: on columns
matching the ether at t and t+1,

- shield phase (E = true): `d t (x-1) = false` unconditionally
- window phase (E = false): `d t (x-1) = d t (x+1)` (pure transport)

## The two-part dichotomy (roadmap, not yet proved here)

- Part A (Horizontal Extinction): two adjacent zero-discrepancy columns
  force the whole left half-line to zero at row T0, contradicting the
  finite seed (white wall) vs the ether (nonzero, spatial period 7).
- Part B (Contraction): the coupled window/shield fiber forces any
  center-matching solution into Part A or a local contradiction.

NOTE on the d=0 trap: the identically-zero discrepancy IS a valid local
cycle (the ether itself). The exclusion comes from the BOUNDARY.
-/

namespace Rule30EtherDiscrepancy

open Ruliology.CellularAutomata.Rule30Jen

/-! ### The ether torus as a function -/

/-- The 7x4 ether torus: `etherTorus t x` for `t : ZMod 4`, `x : ZMod 7`. -/
def etherTorus (t : ZMod 4) (x : ZMod 7) : Bool :=
  match (t : Nat) % 4, (x : Nat) % 7 with
  | 0, 0 => true
  | 0, 1 => false
  | 0, 2 => false
  | 0, 3 => false
  | 0, 4 => false
  | 0, 5 => false
  | 0, 6 => false
  | 1, 0 => true
  | 1, 1 => true
  | 1, 2 => false
  | 1, 3 => false
  | 1, 4 => false
  | 1, 5 => false
  | 1, 6 => true
  | 2, 0 => false
  | 2, 1 => false
  | 2, 2 => true
  | 2, 3 => false
  | 2, 4 => false
  | 2, 5 => true
  | 2, 6 => true
  | 3, _ => match (x : Nat) % 7 with
    | 6 => false
    | _ => true

/-- The infinite periodic lifting: `E t x` for `t : Nat`, `x : Int`. -/
def E (t : Nat) (x : Int) : Bool :=
  etherTorus (t : ZMod 4) (x : ZMod 7)

/-! ### Rule 30 on the torus (by decide) -/

/-- The ether satisfies Rule 30 with wraparound on Z/4 x Z/7. -/
theorem etherTorus_rule30 : (List.range 4).all (fun t =>
    (List.range 7).all (fun x =>
      etherTorus ((t + 1 : ZMod 4)) ((x : ZMod 7)) =
        rule (etherTorus ((t : ZMod 4)) ((x : ZMod 7) - 1))
            (etherTorus ((t : ZMod 4)) ((x : ZMod 7)))
            (etherTorus ((t : ZMod 4)) ((x : ZMod 7) + 1)))) = true := by
  decide

/-- Column 5 reads the 0011 word. -/
theorem ether_col5_0011 :
    [E 0 5, E 1 5, E 2 5, E 3 5] = [false, false, true, true] := by
  decide

/-- Column 1 reads the 0101 word. -/
theorem ether_col1_0101 :
    [E 0 1, E 1 1, E 2 1, E 3 1] = [false, true, false, true] := by
  decide

/-- Every row of the ether is nonzero (has at least one black cell). -/
theorem ether_row_nonzero (t : Nat) :
    (List.range 7).any (fun x => E t x) = true := by
  decide

/-! ### The discrepancy field -/

/-- The discrepancy between the actual evolution and the ether. -/
def d (t : Nat) (x : Int) : Bool :=
  xor (cell t x) (E t x)

/-- The infinite periodic lifting `E` satisfies Rule 30 on Nat x Int,
because the torus does (wraparound mod 4 in time, mod 7 in space). -/
theorem E_rule30 (t : Nat) (x : Int) :
    E (t + 1) x = rule (E t (x - 1)) (E t x) (E t (x + 1)) := by
  unfold E
  have ht : (((t + 1 : Nat) : ZMod 4)) = ((t : ZMod 4) + 1) := by
    exact ZMod.natCast_add _ _ |>.symm ▸ rfl
  rw [show (((t + 1 : Nat) : ZMod 4)) = (t % 4 : ZMod 4) + 1 from by
    have h := ZMod.natCast_mod_cast 4 t
    omega]
  sorry

/-- The sideways discrepancy identity: both `cell` and `E` satisfy Rule 30,
so the discrepancy satisfies a derived inversion law. -/
theorem d_sideways (t : Nat) (x : Int) :
    d t (x - 1) = xor (d (t + 1) x)
      (xor (xor (cell t x || cell t (x + 1)) (E t x || E t (x + 1)))
        (xor (cell t x || cell t (x + 1)) (d t x || d t (x + 1)))) := by
  sorry

/-! ### The Gated Transport Law -/

/-- **Gated Transport (shield phase).** If the actual column matches the
ether at times t and t+1 AND the ether cell is black, the left
discrepancy is unconditionally zero. -/
theorem d_gated_shield (t : Nat) (x : Int)
    (hdx : d t x = false) (hdxp : d (t + 1) x = false) (hE : E t x = true) :
    d t (x - 1) = false := by
  unfold d at hdx hdxp
  rw [hdx, hdxp, xor_false, xor_false] at *
  sorry

/-- **Gated Transport (window phase).** If the actual column matches the
ether at times t and t+1 AND the ether cell is white, the left
discrepancy equals the right discrepancy (pure transport). -/
theorem d_gated_window (t : Nat) (x : Int)
    (hdx : d t x = false) (hdxp : d (t + 1) x = false) (hE : E t x = false) :
    d t (x - 1) = d t (x + 1) := by
  sorry

end Rule30EtherDiscrepancy