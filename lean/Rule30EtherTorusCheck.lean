namespace Rule30EtherTorusCheck

/-!
# The Rule 30 Ether Certificate (7 x 4 spacetime crystal)

Machine-extracted by the sideways transducer Psi_omega (wolfram/EtherTorus.wls,
EtherTorus2.wls, TestSidewaysZone4Sawtooth.wls, all calibrated 12/12 against
brute force). The block below, repeated with spatial period 7 and temporal
period 4, is a bi-infinite Rule 30 evolution (the rule check on the closed
torus lifts to every cell of Z^2 by periodicity).
Matches the period-4 ether in `Ruliology.CellularAutomata.Rule30Ether`.

Consequences:
- Column index 5 reads [0,0,1,1] : a period-4 (0011) center column.
- Column index 1 reads [0,1,0,1] : a period-2 (01) center column.
- Every column has temporal period 4, so this ether hosts NO period-3 column:
  the period-3 obstruction is the 12 x 3 ether in
  `Ruliology.CellularAutomata.Rule30EtherThree`.

This certificate proves that any exclusion method restricted to bounded
time or bounded space windows CANNOT kill center-column periods 2 or 4 for
general initial conditions. Only finite-seed hypotheses carry the exclusion. -/

def rule (p q r : Bool) : Bool := p.xor (q || r)

def ether : List (List Bool) :=
  [[true, false, false, false, false, false, false],
   [true, true, false, false, false, false, true],
   [false, false, true, false, false, true, true],
   [true, true, true, true, true, true, false]]

def cell (t x : Nat) : Bool := (ether.getD (t % 4) []).getD (x % 7) false

def colFun (x : Nat) : List Bool := [cell 0 x, cell 1 x, cell 2 x, cell 3 x]

/-- The rule holds at every cell of the closed 7 x 4 torus (28 cells). -/
theorem ether_torus_rule :
    (List.range 4).all (fun t =>
      (List.range 7).all (fun x =>
        cell (t + 1) x == rule (cell t ((x + 6) % 7)) (cell t x) (cell t ((x + 1) % 7)))) = true := by
  decide +kernel

/-- Column 5 (the extracted center) reads exactly the 0011 pattern. -/
theorem ether_col5_reads_0011 :
    colFun 5 = [false, false, true, true] := by decide

/-- Column 1 reads exactly the 01 pattern (period 2). -/
theorem ether_col1_reads_0101 :
    colFun 1 = [false, true, false, true] := by decide

/-- Full column census: every column has temporal period 4 (none has period 3). -/
theorem ether_all_columns :
    (List.range 7).map colFun =
      [[true, true, false, true],
       [false, true, false, true],
       [false, false, true, true],
       [false, false, false, true],
       [false, false, false, true],
       [false, false, true, true],
       [false, true, true, false]] := by decide

end Rule30EtherTorusCheck

/-- info: 'Rule30EtherTorusCheck.ether_torus_rule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30EtherTorusCheck.ether_torus_rule

/-- info: 'Rule30EtherTorusCheck.ether_col5_reads_0011' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30EtherTorusCheck.ether_col5_reads_0011

/-- info: 'Rule30EtherTorusCheck.ether_col1_reads_0101' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30EtherTorusCheck.ether_col1_reads_0101

/-- info: 'Rule30EtherTorusCheck.ether_all_columns' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30EtherTorusCheck.ether_all_columns
