import Ruliology.CellularAutomata.Rule30StripCertificates

namespace Rule30ChairLadder

open Ruliology.CellularAutomata.Rule30StripCertificates

/-!
# Formal Verification of the K-Universal Chair Ladder, 2-Adic Child Substitution,
# and Qutrit (3-Preimage) Corner-3 Non-Recurrence in Rule 30
-/

/-- The 2-adic standing-wave residue r(m) = 1, 5, 21, 85, 341 for even K = 2m + 4. -/
def waveResidue : Nat -> Nat
  | 0 => 1
  | m + 1 => 4 * waveResidue m + 1

theorem waveResidue_values :
    waveResidue 0 = 1 ∧
    waveResidue 1 = 5 ∧
    waveResidue 2 = 21 ∧
    waveResidue 3 = 85 ∧
    waveResidue 4 = 341 := by
  decide

/-- The 7 inhabited octants (missing Corner 3 = 011 in binary). -/
def chairOctants : List Nat := [0, 1, 2, 4, 5, 6, 7]

/-- Exact 7-state Chair bitmask at even width K = 2m + 4:
    each state is k * 2^(K-3) + waveResidue m. -/
def chairStates (K m : Nat) : List Nat :=
  chairOctants.map (fun k => k * (1 <<< (K - 3)) + waveResidue m)

def chairMask (K m : Nat) : Nat :=
  (chairStates K m).foldl (fun acc s => acc ||| (1 <<< s)) 0

/-- Finding 1: at K = 4, 6, 8, 10 the 7-state Chair is an exact fixed point of
the white transfer operator, with Corner 3 strictly absent. -/
theorem chair_fixed_K4 : image 4 false (chairMask 4 0) = chairMask 4 0 := by decide +kernel
theorem chair_fixed_K6 : image 6 false (chairMask 6 1) = chairMask 6 1 := by decide +kernel
theorem chair_fixed_K8 : image 8 false (chairMask 8 2) = chairMask 8 2 := by decide +kernel
theorem chair_fixed_K10 : image 10 false (chairMask 10 3) = chairMask 10 3 := by decide +kernel

theorem corner3_absent_ladder :
    (chairMask 4 0).testBit (3 * 2 + 1) = false ∧
    (chairMask 6 1).testBit (3 * 8 + 5) = false ∧
    (chairMask 8 2).testBit (3 * 32 + 21) = false ∧
    (chairMask 10 3).testBit (3 * 128 + 85) = false := by
  decide +kernel

/-- Finding 2 (Even-to-Even 2-Adic Child Substitution):
    every state of the K+2 Chair projects modulo 2^K into the K Chair. -/
theorem child_substitution_K4_to_K6 :
    (chairStates 6 1).all (fun s => (chairMask 4 0).testBit (s % 16)) = true := by decide +kernel

theorem child_substitution_K6_to_K8 :
    (chairStates 8 2).all (fun s => (chairMask 6 1).testBit (s % 64)) = true := by decide +kernel

theorem child_substitution_K8_to_K10 :
    (chairStates 10 3).all (fun s => (chairMask 8 2).testBit (s % 256)) = true := by decide +kernel

theorem child_substitution_K10_to_K12 :
    (chairStates 12 4).all (fun s => (chairMask 10 3).testBit (s % 1024)) = true := by decide +kernel

/-- Exact white-step predecessor list of a target state at width K. -/
def whitePredecessors (K target : Nat) : List Nat :=
  (List.range (1 <<< K)).filter (fun x =>
    stripStep K false false x == target || stripStep K false true x == target)

/-- Finding 3A (Qutrit Valence Law): ALL 8 octant states (including missing
Corner 3) have EXACTLY 3 white-step predecessors. -/
theorem all_8_octants_have_3_preimages_K8 :
    (List.range 8).all (fun k => (whitePredecessors 8 (k * 32 + 21)).length == 3) = true := by
  decide +kernel

theorem all_8_octants_have_3_preimages_K10 :
    (List.range 8).all (fun k => (whitePredecessors 10 (k * 128 + 85)).length == 3) = true := by
  decide +kernel

/-- Finding 3B (Corner-3 Non-Recurrence): the 3 predecessors of Corner 3 lie
OUTSIDE the Chair, while every Chair state has a predecessor INSIDE it. -/
theorem corner3_predecessors_off_cycle_K8 :
    (whitePredecessors 8 117).all (fun p => !(chairMask 8 2).testBit p) = true ∧
    (chairStates 8 2).all (fun s => (whitePredecessors 8 s).any (fun p => (chairMask 8 2).testBit p)) = true := by
  decide +kernel

theorem corner3_predecessors_off_cycle_K10 :
    (whitePredecessors 10 469).all (fun p => !(chairMask 10 3).testBit p) = true ∧
    (chairStates 10 3).all (fun s => (whitePredecessors 10 s).any (fun p => (chairMask 10 3).testBit p)) = true := by
  decide +kernel

/-- **K-Universal Chair Ladder Master Certificate (`chair_ladder_master_certificate`):**
Packages the 7-state Chair fixed-point invariance at widths `K = 4, 6, 8, 10`, strict Corner-3
(`011₂`) exclusion, even-to-even 2-adic child substitution (`K = 4 -> 6 -> 8 -> 10 -> 12`),
the Qutrit 3-preimage valence law across all 8 octants (`K = 8, 10`), and off-cycle non-recurrence
of Corner-3's predecessors. -/
theorem chair_ladder_master_certificate :
    (image 4 false (chairMask 4 0) = chairMask 4 0 ∧
     image 6 false (chairMask 6 1) = chairMask 6 1 ∧
     image 8 false (chairMask 8 2) = chairMask 8 2 ∧
     image 10 false (chairMask 10 3) = chairMask 10 3) ∧
    ((chairMask 4 0).testBit (3 * 2 + 1) = false ∧
     (chairMask 6 1).testBit (3 * 8 + 5) = false ∧
     (chairMask 8 2).testBit (3 * 32 + 21) = false ∧
     (chairMask 10 3).testBit (3 * 128 + 85) = false) ∧
    ((chairStates 6 1).all (fun s => (chairMask 4 0).testBit (s % 16)) = true ∧
     (chairStates 8 2).all (fun s => (chairMask 6 1).testBit (s % 64)) = true ∧
     (chairStates 10 3).all (fun s => (chairMask 8 2).testBit (s % 256)) = true ∧
     (chairStates 12 4).all (fun s => (chairMask 10 3).testBit (s % 1024)) = true) ∧
    ((List.range 8).all (fun k => (whitePredecessors 8 (k * 32 + 21)).length == 3) = true ∧
     (List.range 8).all (fun k => (whitePredecessors 10 (k * 128 + 85)).length == 3) = true) ∧
    (((whitePredecessors 8 117).all (fun p => !(chairMask 8 2).testBit p) = true ∧
      (chairStates 8 2).all (fun s => (whitePredecessors 8 s).any (fun p => (chairMask 8 2).testBit p)) = true) ∧
     ((whitePredecessors 10 469).all (fun p => !(chairMask 10 3).testBit p) = true ∧
      (chairStates 10 3).all (fun s => (whitePredecessors 10 s).any (fun p => (chairMask 10 3).testBit p)) = true)) :=
  ⟨⟨chair_fixed_K4, chair_fixed_K6, chair_fixed_K8, chair_fixed_K10⟩,
   corner3_absent_ladder,
   ⟨child_substitution_K4_to_K6, child_substitution_K6_to_K8, child_substitution_K8_to_K10, child_substitution_K10_to_K12⟩,
   ⟨all_8_octants_have_3_preimages_K8, all_8_octants_have_3_preimages_K10⟩,
   ⟨corner3_predecessors_off_cycle_K8, corner3_predecessors_off_cycle_K10⟩⟩

end Rule30ChairLadder

/-- info: 'Rule30ChairLadder.chair_ladder_master_certificate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30ChairLadder.chair_ladder_master_certificate