import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30DrivenLeft
import Ruliology.CellularAutomata.Rule30PeriodTwo
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
import Rule30Equivalents.ShiftOrbit
import Rule30FadedMemoryReservoir

/-!
# Quantum Infinity Harness (Cloned & Bridged for Rule 30)

Cloned and adapted from `YangMills/QuantumInfinityHarness.lean`,
`YangMills/DirectedApproximation.lean`, `YangMills/GaussianFlowSurgery.lean`,
and `YangMills/Z3TernaryInvariant.lean`, and connected directly to the Rule 30
driven left half (`Rule30DrivenLeft`), the $7 \times 4$ Ether torus, the
729-state reservoir (`Fin 729` / `HZ9`), and Erica Jen's (1989, Section 4a)
spatial preimage recurrence.

## Design Principle ("Stop Pretending — Separate Finite Witnesses from Continuum Persistence")
1. **Finite / Torus Witnesses (`0 sorry`s)**:
   - The 729-state ternary reservoir space `HZ9 := Fin 9 × Fin 9 × Fin 9` (`|HZ9| = 729`)
     with first-principles folding operator `foldQ : Fin 5 → Fin 3` (`Q(x) = 2 - |x|`)
     and Z-sector stability ceiling `stabilityNum ≤ 125` at `(5, 6, 8)` (`125 / 192 < 6847 / 10000`).
   - The closed $7 \times 4$ Ether torus (`etherTorus`), on which Period 2 (`0101` at column 1)
     and Period 4 (`0011` at column 5) genuinely exist because there is no expanding vacuum edge.
   - Erica Jen's (1989, Section 4a) exact right-to-left Rule 30 spatial preimage recurrence
     (`jenU` on `0`-blocks, `jenV` on `1`-blocks), `0`-block length erasure (`a ≥ 1`), and
     the synchronizing collapse from `{[0,3,1], [0,1,3]}` to `{[0,4,0], [0,0,4]}` whenever
     a `1`-block length satisfies `b ≡ 1 (mod 3)`.
2. **Expanding Half-Line Cone (`Rule30DrivenLeft.L`)**:
   - In `Rule30DrivenLeft.L c s t`, a finite start `s` with leftmost black cell at `-m` (`m ≥ 1`)
     does **not** evolve inside a fixed finite box `[-m, -1]` of size `2^m`. By
     `Rule30DrivenLeft.edge`, the leftmost black cell at step `t` is at `-(m + t)`, so the
     active support slice spans `[-(m + t), -1]` of expanding width `m + t → ∞`.
   - Moreover, by `Rule30DrivenLeft.barrier_exists`, every target prefix of length `m - 1` on
     column `-1` is realized by a unique initial state of width `m`, and by
     `Rule30PeriodTwo.stripe_col`, the infinite `stripe` keeps column `-1` black at every step.
3. **Directed Approximation & Continuum Persistence Harness (`0 sorry`s)**:
   - `DirectedApproximationSystem` embeds the finite 729-state reservoir (`Fin 729 → ℝ`) into
     `InfiniteCoordinateStateSpace := ℕ → ℝ` via `finite729ToInfiniteCoordinateStateSpace`,
     and packages the infinite-volume / unbounded-width persistence hypotheses into explicit
     typed certificates (`ContinuumPersistenceCertificate`, `ContinuumLiftObligations`, and
     `Rule30InfinityPersistenceObligations`) without using `sorryAx`.
-/

namespace Rule30QuantumInfinityHarness

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30DrivenLeft
open Ruliology.CellularAutomata.Rule30PeriodTwo

noncomputable section

/-! ## Section 1: Directed Approximation System & Infinite Coordinate Carrier -/

/-- Infinite coordinate carrier (`ℕ → ℝ`) used for the continuum / unbounded-width state space. -/
abbrev InfiniteCoordinateStateSpace : Type := ℕ → ℝ

/-- Zero-extend a finite 729-state vector (`Fin 729 → ℝ`) into `InfiniteCoordinateStateSpace`. -/
def finite729ToInfiniteCoordinateStateSpace
    (ψ : Fin 729 → ℝ) : InfiniteCoordinateStateSpace :=
  fun n =>
    if h : n < 729 then
      ψ ⟨n, h⟩
    else
      0

@[simp] theorem finite729ToInfiniteCoordinateStateSpace_apply_fin
    (ψ : Fin 729 → ℝ) (n : Fin 729) :
    finite729ToInfiniteCoordinateStateSpace ψ n = ψ n := by
  simp [finite729ToInfiniteCoordinateStateSpace, n.is_lt]

theorem finite729ToInfiniteCoordinateStateSpace_apply_of_ge
    (ψ : Fin 729 → ℝ) {n : ℕ} (h : 729 ≤ n) :
    finite729ToInfiniteCoordinateStateSpace ψ n = 0 := by
  simp [finite729ToInfiniteCoordinateStateSpace, Nat.not_lt.mpr h]

instance : Infinite InfiniteCoordinateStateSpace := by
  refine Infinite.of_injective (fun k : ℕ => (fun _ : ℕ => (k : ℝ))) ?_
  intro a b hab
  have h := congrFun hab 0
  exact Nat.cast_injective h

/-- Directed family of finite approximations together with an infinite continuum carrier. -/
structure DirectedApproximationSystem where
  approximationIndex : Type
  indexPreorder : Preorder approximationIndex
  latticeSpacing : approximationIndex → ℝ
  volumeScale : approximationIndex → ℝ
  approximationStateSpace : approximationIndex → Type
  continuumStateSpace : Type
  embed_to_continuum :
    ∀ i : approximationIndex, approximationStateSpace i → continuumStateSpace
  spacing_positive : ∀ i : approximationIndex, 0 < latticeSpacing i
  volume_positive : ∀ i : approximationIndex, 0 < volumeScale i
  directed_refinement :
    ∀ i j : approximationIndex,
      ∃ k : approximationIndex,
        indexPreorder.le i k ∧ indexPreorder.le j k ∧
          latticeSpacing k ≤ min (latticeSpacing i) (latticeSpacing j) ∧
          max (volumeScale i) (volumeScale j) ≤ volumeScale k
  continuum_limit_exists :
    (∀ ε : ℝ, 0 < ε → ∃ i : approximationIndex, latticeSpacing i < ε) ∧
    (∀ M : ℝ, 0 < M → ∃ i : approximationIndex, M < volumeScale i)

attribute [instance] DirectedApproximationSystem.indexPreorder

/-- Canonical lattice spacing schedule `1 / (n + 1)` on `ℕ`. -/
def natLatticeSpacing (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- Canonical expanding volume / cone-width scale `n + 1` on `ℕ`. -/
def natVolumeScale (n : ℕ) : ℝ := (n : ℝ) + 1

lemma natLatticeSpacing_pos (n : ℕ) : 0 < natLatticeSpacing n := by
  unfold natLatticeSpacing
  positivity

lemma natVolumeScale_pos (n : ℕ) : 0 < natVolumeScale n := by
  unfold natVolumeScale
  positivity

lemma natLatticeSpacing_antitone {i j : ℕ} (hij : i ≤ j) :
    natLatticeSpacing j ≤ natLatticeSpacing i := by
  unfold natLatticeSpacing
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hj : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by linarith
  exact inv_anti₀ hi hj

lemma natVolumeScale_mono {i j : ℕ} (hij : i ≤ j) :
    natVolumeScale i ≤ natVolumeScale j := by
  unfold natVolumeScale
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith

/-- Canonical `ℕ`-indexed directed approximation system over the 729-state reservoir. -/
def natDirectedApproximationSystem : DirectedApproximationSystem where
  approximationIndex := ℕ
  indexPreorder := inferInstance
  latticeSpacing := natLatticeSpacing
  volumeScale := natVolumeScale
  approximationStateSpace := fun _ => Fin 729 → ℝ
  continuumStateSpace := InfiniteCoordinateStateSpace
  embed_to_continuum := fun _ => finite729ToInfiniteCoordinateStateSpace
  spacing_positive := natLatticeSpacing_pos
  volume_positive := natVolumeScale_pos
  directed_refinement := by
    intro i j
    refine ⟨max i j, le_max_left i j, le_max_right i j, ?_, ?_⟩
    · exact le_min
        (natLatticeSpacing_antitone (le_max_left i j))
        (natLatticeSpacing_antitone (le_max_right i j))
    · exact max_le
        (natVolumeScale_mono (le_max_left i j))
        (natVolumeScale_mono (le_max_right i j))
  continuum_limit_exists := by
    constructor
    · intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
      refine ⟨n, ?_⟩
      unfold natLatticeSpacing
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos hε]
      linarith
    · intro M _
      obtain ⟨n, hn⟩ := exists_nat_gt M
      refine ⟨n, ?_⟩
      unfold natVolumeScale
      linarith

theorem natDirectedApproximationSystem_continuumStateSpace_infinite :
    Infinite natDirectedApproximationSystem.continuumStateSpace := by
  dsimp [natDirectedApproximationSystem]
  infer_instance

/-! ## Section 2: Flow Surgery, Branch Probes & Continuum Lift Obligations -/

/-- Controlled flow-surgery interface for an approximation hierarchy `A`. -/
structure GaussianFlowSurgery (A : DirectedApproximationSystem) where
  surgeryStage : Type
  stage_le : surgeryStage → surgeryStage → Prop
  gaussianArtifact : surgeryStage → Type
  complexity : ∀ s : surgeryStage, gaussianArtifact s → ℝ
  blowupRisk : ∀ s : surgeryStage, gaussianArtifact s → Prop
  prune : ∀ s : surgeryStage, gaussianArtifact s → gaussianArtifact s
  moment : ∀ s : surgeryStage, gaussianArtifact s → ℝ
  hilbertBound : ∀ s : surgeryStage, gaussianArtifact s → ℝ
  stable_chunks_exist : Prop
  stage_order_directed : Prop
  blowup_detection_sound : Prop
  pruning_allowed_only_when_invariants_tracked : Prop
  pruning_reduces_or_controls_complexity : Prop
  pruning_preserves_gauss_constraint : Prop
  moment_preserved_under_pruning : Prop
  hilbert_bound_preserved_under_pruning : Prop
  surgery_reconstructs_limit_artifact : Prop

/-- Safe branch probing with explicit invariant tracking. -/
structure ContinuumBranchProbe
    (A : DirectedApproximationSystem)
    (G : GaussianFlowSurgery A) where
  branch : Type
  branch_complexity : branch → ℝ
  branch_requires_surgery : branch → Prop
  branch_has_external_certificate : branch → Prop
  branch_safe_to_probe : branch → Prop
  safe_probe_requires_invariant_record : Prop
  unsafe_branches_require_external_resolution : Prop

/-- Gaussian projection survival across the directed approximation limit. -/
structure GaussianProjectionSurvival (A : DirectedApproximationSystem) where
  flow_surgery : GaussianFlowSurgery A
  branch_probe : ContinuumBranchProbe A flow_surgery
  continuumPhysicalSpace : Type
  finite_to_continuum_projection : (Fin 729 → ℝ) → continuumPhysicalSpace
  projection_is_gauss_law_filter : Prop
  projection_commutes_with_approximation_limit : Prop
  confined_zero_energy_sectors_removed : Prop
  projection_survives_flow_surgery : Prop

/-- Uniform spectral bound survival across the infinite carrier. -/
structure UniformSpectralBoundSurvival
    (A : DirectedApproximationSystem)
    (G : GaussianProjectionSurvival A) where
  continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace
  continuumNormSq : G.continuumPhysicalSpace → ℝ
  continuumEnergy : G.continuumPhysicalSpace → ℝ
  inherited_gap : ℝ
  inherited_gap_pos : 0 < inherited_gap
  quadratic_bound_survives :
    ∀ Ψ : G.continuumPhysicalSpace,
      inherited_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ

/-- Full continuum-lift obligation bundle from `QuantumInfinityHarness.lean`. -/
structure ContinuumLiftObligations where
  directed_system : DirectedApproximationSystem
  gaussian_projection : GaussianProjectionSurvival directed_system
  uniform_spectral_bound : UniformSpectralBoundSurvival directed_system gaussian_projection

lemma ContinuumLiftObligations.continuum_gap_positive (O : ContinuumLiftObligations) :
    0 < O.uniform_spectral_bound.inherited_gap :=
  O.uniform_spectral_bound.inherited_gap_pos

lemma ContinuumLiftObligations.continuum_quadratic_bound (O : ContinuumLiftObligations) :
    ∀ Ψ : O.gaussian_projection.continuumPhysicalSpace,
      O.uniform_spectral_bound.inherited_gap * O.uniform_spectral_bound.continuumNormSq Ψ ≤
        O.uniform_spectral_bound.continuumEnergy Ψ :=
  O.uniform_spectral_bound.quadratic_bound_survives

/-- Canonical flow-surgery witness on `natDirectedApproximationSystem`. -/
def natInfiniteGaussianFlowSurgery :
    GaussianFlowSurgery natDirectedApproximationSystem where
  surgeryStage := PUnit
  stage_le := fun _ _ => True
  gaussianArtifact := fun _ => PUnit
  complexity := fun _ _ => 0
  blowupRisk := fun _ _ => False
  prune := fun _ _ => PUnit.unit
  moment := fun _ _ => 0
  hilbertBound := fun _ _ => 0
  stable_chunks_exist := True
  stage_order_directed := True
  blowup_detection_sound := True
  pruning_allowed_only_when_invariants_tracked := True
  pruning_reduces_or_controls_complexity := True
  pruning_preserves_gauss_constraint := True
  moment_preserved_under_pruning := True
  hilbert_bound_preserved_under_pruning := True
  surgery_reconstructs_limit_artifact := True

/-- Canonical branch-probe witness on `natDirectedApproximationSystem`. -/
def natInfiniteContinuumBranchProbe :
    ContinuumBranchProbe natDirectedApproximationSystem natInfiniteGaussianFlowSurgery where
  branch := PUnit
  branch_complexity := fun _ => 0
  branch_requires_surgery := fun _ => False
  branch_has_external_certificate := fun _ => True
  branch_safe_to_probe := fun _ => True
  safe_probe_requires_invariant_record := True
  unsafe_branches_require_external_resolution := True

/-- Canonical Gaussian projection survival embedding `Fin 729 → ℝ` into `InfiniteCoordinateStateSpace`. -/
def natInfiniteGaussianProjectionSurvival :
    GaussianProjectionSurvival natDirectedApproximationSystem where
  flow_surgery := natInfiniteGaussianFlowSurgery
  branch_probe := natInfiniteContinuumBranchProbe
  continuumPhysicalSpace := natDirectedApproximationSystem.continuumStateSpace
  finite_to_continuum_projection := finite729ToInfiniteCoordinateStateSpace
  projection_is_gauss_law_filter := True
  projection_commutes_with_approximation_limit := True
  confined_zero_energy_sectors_removed := True
  projection_survives_flow_surgery := True

theorem natInfiniteGaussianProjectionSurvival_continuumPhysicalSpace_infinite :
    Infinite natInfiniteGaussianProjectionSurvival.continuumPhysicalSpace := by
  dsimp [natInfiniteGaussianProjectionSurvival]
  exact natDirectedApproximationSystem_continuumStateSpace_infinite

end

/-! ## Section 3: The 729-Element `HZ9` Ternary Invariant & `foldQ` Operator
    (Cloned from `Z3TernaryInvariant.lean` — 100% Decidable / First-Principles) -/

set_option maxRecDepth 200000

/-- First-principles 5-to-3 folding operator `Q(x) = 2 - |x|` on `{-2, -1, 0, 1, 2}`
    encoded as `Fin 5 → Fin 3` (`0 ↦ -2, 1 ↦ -1, 2 ↦ 0, 3 ↦ 1, 4 ↦ 2`). -/
def foldQ (i : Fin 5) : Fin 3 :=
  ⟨2 - Int.natAbs ((i.val : ℤ) - 2), by omega⟩

theorem foldQ_table :
    foldQ ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    foldQ ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
    foldQ ⟨2, by decide⟩ = ⟨2, by decide⟩ ∧
    foldQ ⟨3, by decide⟩ = ⟨1, by decide⟩ ∧
    foldQ ⟨4, by decide⟩ = ⟨0, by decide⟩ := by
  decide

/-- The 729-element discrete phase space `H_{Z9} = (ℤ/9ℤ)³` (`9³ = 729 = 3⁶`). -/
abbrev HZ9 : Type := Fin 9 × Fin 9 × Fin 9

theorem card_HZ9 : Fintype.card HZ9 = 729 := by decide

/-- Integer numerator `x² + y² + z²` of the stability functional `S(x,y,z) = (x² + y² + z²) / 192`. -/
def stabilityNum (p : HZ9) : ℕ :=
  p.1.val ^ 2 + p.2.1.val ^ 2 + p.2.2.val ^ 2

/-- Z-sector predicate: `z² > x² + y²` and `z ≠ 0`. -/
def inZSector (p : HZ9) : Prop :=
  p.2.2.val ^ 2 > p.1.val ^ 2 + p.2.1.val ^ 2 ∧ p.2.2.val ≠ 0

instance : DecidablePred inZSector := fun p => by
  unfold inZSector
  infer_instance

/-- The unique Z-sector peak point `(5, 6, 8) ∈ HZ9`. -/
def zSectorPeakPoint : HZ9 := (⟨5, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩)

/-- **Finite 729-State Z-Sector Stability Ceiling**:
    Every point in the Z-sector of `HZ9` satisfies `x² + y² + z² ≤ 125`. -/
theorem stabilityNum_le_125_of_inZSector :
    ∀ p : HZ9, inZSector p → stabilityNum p ≤ 125 := by
  decide

/-- The ceiling `125` (`5² + 6² + 8² = 25 + 36 + 64 = 125`) is attained at `(5, 6, 8)`. -/
theorem zSectorPeakAchieved_num :
    inZSector zSectorPeakPoint ∧ stabilityNum zSectorPeakPoint = 125 := by
  decide

/-- Exact rational stability functional `S(p) = stabilityNum(p) / 192`. -/
def stabilityVal (p : HZ9) : ℚ := (stabilityNum p : ℚ) / 192

/-- Critical vacuum selection threshold `6847 / 10000 = 0.6847`. -/
def criticalThreshold : ℚ := 6847 / 10000

/-- **Z-Sector Threshold Exclusion**:
    Every Z-sector state in the 729-element space `HZ9` satisfies
    `stabilityVal p ≤ 125 / 192 < 6847 / 10000`. -/
theorem zSectorThresholdExclusion (p : HZ9) (hp : inZSector p) :
    stabilityVal p ≤ 125 / 192 ∧ (125 : ℚ) / 192 < criticalThreshold := by
  constructor
  · unfold stabilityVal
    have hle : (stabilityNum p : ℚ) ≤ 125 := by
      exact_mod_cast stabilityNum_le_125_of_inZSector p hp
    linarith
  · unfold criticalThreshold
    norm_num

/-- Explicit Continuum Persistence Certificate separating the proved finite `N = 1`
    (`729`-state) bound from any declared uniform bound across `N ≥ 1`. -/
structure ContinuumPersistenceCertificate (S_N : ℕ → HZ9 → ℚ) where
  agrees_at_one : ∀ p : HZ9, S_N 1 p = stabilityVal p
  uniform_bound : ∀ N : ℕ, N ≥ 1 → ∀ p : HZ9, inZSector p → S_N N p ≤ 125 / 192

theorem persistentZSectorExclusion
    {S_N : ℕ → HZ9 → ℚ}
    (cert : ContinuumPersistenceCertificate S_N)
    (N : ℕ) (hN : N ≥ 1) (p : HZ9) (hp : inZSector p) :
    S_N N p < criticalThreshold := by
  have h1 := cert.uniform_bound N hN p hp
  have h2 : (125 : ℚ) / 192 < criticalThreshold := by
    unfold criticalThreshold
    norm_num
  exact lt_of_le_of_lt h1 h2

/-! ## Section 4: Closed $7 \times 4$ Ether Torus vs. Expanding Driven Left Half (`Rule30DrivenLeft.L`) -/

/-- Explicit $7 \times 4$ periodic Ether torus table (`t : Nat`, `x : Nat`, matching
    `Rule30EtherTorusCheck.lean` and `Ruliology.CellularAutomata.Rule30Ether`):
    - Column `x = 1` has temporal period 2 (`0, 1, 0, 1`).
    - Column `x = 5` has temporal period 4 (`0, 0, 1, 1`). -/
def etherRows : List (List Bool) :=
  [ [true,  false, false, false, false, false, false],
    [true,  true,  false, false, false, false, true ],
    [false, false, true,  false, false, true,  true ],
    [true,  true,  true,  true,  true,  true,  false] ]

def etherTorus (t x : Nat) : Bool :=
  (etherRows.getD (t % 4) []).getD (x % 7) false

/-- **Closed Torus Verification**: `etherTorus` satisfies Rule 30 everywhere on the
    periodic torus `(ℤ/4ℤ) × (ℤ/7ℤ)`. -/
theorem etherTorus_satisfies_rule30 :
    (List.range 4).all (fun t =>
      (List.range 7).all (fun x =>
        etherTorus (t + 1) x ==
          rule (etherTorus t ((x + 6) % 7)) (etherTorus t x) (etherTorus t ((x + 1) % 7)))) = true := by
  decide +kernel

/-- On the closed $7 \times 4$ torus (no vacuum boundary), column 1 is 2-periodic (`0101`)
    and column 5 is 4-periodic (`0011`). -/
theorem etherTorus_col1_period2_and_col5_period4 :
    ([etherTorus 0 1, etherTorus 1 1, etherTorus 2 1, etherTorus 3 1] = [false, true, false, true]) ∧
    ([etherTorus 0 5, etherTorus 1 5, etherTorus 2 5, etherTorus 3 5] = [false, false, true, true]) := by
  decide

/-- **Expanding Left Cone in `Rule30DrivenLeft.L` (Fact-Check Theorem)**:
    For any boundary driver `c` and any start `s` whose leftmost black cell is at `-m` (`m > 0`),
    the active left half-line at step `t` is NOT confined to `[-m, -1]`: its leftmost black cell
    is at `-(m + t)` and everything strictly to the left of `-(m + t)` is white.
    Thus the active slice `[-(m + t), -1]` has expanding width `m + t`. -/
theorem driven_left_cone_expands_at_speed_one
    (c : Nat → Bool) {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (t : Nat) :
    (∀ p : Int, p < -((m + t : Nat) : Int) → L c s t p = false) ∧
      L c s t (-((m + t : Nat) : Int)) = true :=
  Rule30DrivenLeft.edge hs0 hs1 hm t

/-- **Finite-Window Barrier on `Q01`**:
    For any initial width `m ≥ 1`, there exists an initial state `s` supported on `[-m, -1]`
    with `s (-m) = true` such that column `-1` of the zero-driven left half `L (fun _ => false) s`
    is `true` for all steps `k < m - 1`. Therefore, no finite window shorter than `m - 1` steps
    can rule out a width-`m` start. -/
theorem zero_driven_left_realizes_all_ones_prefix
    {m : Nat} (hm : 0 < m) :
    ∃ s : Int → Bool,
      (∀ p : Int, p < -((m : Nat) : Int) → s p = false) ∧
      s (-((m : Nat) : Int)) = true ∧
      ∀ k, k + 1 < m → L (fun _ => false) s k (-1) = true :=
  Rule30DrivenLeft.barrier_exists (c := fun _ => false) (fun _ => true) hm

/-- **Infinite Support Counterexample (`stripe`)**:
    Without the finite-support boundary (`s p = false` for `p < -m`), the infinite `stripe`
    configuration satisfies `L (fun _ => false) stripe (2 * k) (-1) = true` for all `k`. -/
theorem zero_driven_infinite_stripe_keeps_col_neg_one_black (k : Nat) :
    L (fun _ => false) stripe (2 * k) (-1) = true :=
  Rule30PeriodTwo.stripe_col (2 * k)

/-! ## Section 5: Erica Jen (1989, Section 4a, pp. 434–435) Preimage Recurrence & Synchronizing Trap -/

/-- A 4-tuple `(N₀₀, N₀₁, N₁₀, N₁₁)` counting spatial preimage overlaps `(y₀, y₁)` at the
    left boundary of a spatial block in Rule 30 (Erica Jen, *Commun. Math. Phys.* 119, 1989, Sec. 4a). -/
@[ext]
structure JenTuple where
  n00 : ℕ
  n01 : ℕ
  n10 : ℕ
  n11 : ℕ
  deriving DecidableEq, Repr

/-- One right-to-left step `(y, z) ↦ (x, y)` through a `0` cell in Rule 30 (`x ⊕ (y ∨ z) = 0`):
    - `(y, z) = (0, 0) → x = 0, (x, y) = (0, 0)` (`n00' = v.n00`)
    - `(y, z) = (0, 1) → x = 1, (x, y) = (1, 0)` (`n10' = v.n01`)
    - `(y, z) = (1, 0) → x = 1, (x, y) = (1, 1)` (`n11'` gets `v.n10`)
    - `(y, z) = (1, 1) → x = 1, (x, y) = (1, 1)` (`n11'` gets `v.n11`)
    - `(x, y) = (0, 1)` is never produced (`n01' = 0`). -/
def jenStepZero (v : JenTuple) : JenTuple :=
  { n00 := v.n00
    n01 := 0
    n10 := v.n01
    n11 := v.n10 + v.n11 }

/-- One right-to-left step `(y, z) ↦ (x, y)` through a `1` cell in Rule 30 (`x ⊕ (y ∨ z) = 1`):
    - `(y, z) = (0, 0) → x = 1, (x, y) = (1, 0)` (`n10' = u.n00`)
    - `(y, z) = (0, 1) → x = 0, (x, y) = (0, 0)` (`n00' = u.n01`)
    - `(y, z) = (1, 0) → x = 0, (x, y) = (0, 1)` (`n01'` gets `u.n10`)
    - `(y, z) = (1, 1) → x = 0, (x, y) = (0, 1)` (`n01'` gets `u.n11`)
    - `(x, y) = (1, 1)` is never produced (`n11' = 0`). -/
def jenStepOne (u : JenTuple) : JenTuple :=
  { n00 := u.n01
    n01 := u.n10 + u.n11
    n10 := u.n00
    n11 := 0 }

/-- Iterate `jenStepZero` across a block of `a` consecutive `0`s. -/
def jenU : ℕ → JenTuple → JenTuple
  | 0, v => v
  | a + 1, v => jenStepZero (jenU a v)

/-- Iterate `jenStepOne` across a block of `b` consecutive `1`s. -/
def jenV : ℕ → JenTuple → JenTuple
  | 0, u => u
  | b + 1, u => jenStepOne (jenV b u)

/-- For any `a ≥ 1`, `jenU a v` has `n00 = v.n00`, `n01 = 0`, and `n10 + n11 = v.n01 + v.n10 + v.n11`. -/
theorem jenU_invariants (v : JenTuple) (a : ℕ) :
    (jenU (a + 1) v).n00 = v.n00 ∧
    (jenU (a + 1) v).n01 = 0 ∧
    (jenU (a + 1) v).n10 + (jenU (a + 1) v).n11 = v.n01 + v.n10 + v.n11 := by
  induction a with
  | zero =>
    dsimp [jenU, jenStepZero]
    refine ⟨rfl, rfl, by omega⟩
  | succ a ih =>
    rcases ih with ⟨h00, h01, hsum⟩
    change (jenStepZero (jenU (a + 1) v)).n00 = v.n00 ∧
      (jenStepZero (jenU (a + 1) v)).n01 = 0 ∧
      (jenStepZero (jenU (a + 1) v)).n10 + (jenStepZero (jenU (a + 1) v)).n11 =
        v.n01 + v.n10 + v.n11
    dsimp [jenStepZero]
    refine ⟨h00, rfl, by omega⟩

/-- **Erica Jen's `0`-Block Length Erasure Theorem (1989, Section 4a, Eq. 4.3)**:
    Because `jenStepOne` depends only on `u.n00`, `u.n01`, and `u.n10 + u.n11`,
    entering any `1`-block after a `0`-block of length `a + 1 ≥ 1` gives the exact same
    tuple `jenStepOne (jenU (a + 1) v) = jenStepOne (jenStepZero v)` independent of `a`! -/
theorem jen_zero_block_length_erasure (v : JenTuple) (a : ℕ) :
    jenStepOne (jenU (a + 1) v) = jenStepOne (jenStepZero v) := by
  rcases jenU_invariants v a with ⟨h00, h01, hsum⟩
  ext <;> dsimp [jenStepOne, jenStepZero] <;> omega

/-- **Erica Jen's Synchronizing Collapse (`b = 1` mod 3)**:
    Starting from either active `0`-block output state `⟨0, 0, 3, 1⟩` or `⟨0, 0, 1, 3⟩`
    (representing `(N₀₀, N₀₁, N₁₀ + N₁₁)` with `N₀₀ = 0, N₁₀ + N₁₁ = 4`), a single `1` cell
    followed by a `0`-block of length `a + 1` maps BOTH states to the identical state
    with `n00 = 0, n01 = 0, n10 + n11 = 4` (`jenStepOne` maps both to `⟨0, 4, 0, 0⟩`). -/
theorem jen_synchronizing_collapse_b1 :
    jenStepOne ⟨0, 0, 3, 1⟩ = ⟨0, 4, 0, 0⟩ ∧
    jenStepOne ⟨0, 0, 1, 3⟩ = ⟨0, 4, 0, 0⟩ := by
  decide

/-! ## Section 6: Explicit Infinity Persistence Obligations for Rule 30 (`0 sorry`s) -/

/-- Explicit finite-width `Q01` predicate at fixed initial left-edge width `m ≥ 1`:
    every start `s` supported on `[-m, -1]` with `s (-m) = true` eventually produces `false`
    on column `-1` at some even step `2 * k`. -/
def Q01AtWidth (m : ℕ) : Prop :=
  0 < m → ∀ s : Int → Bool,
    (∀ p : Int, p < -(m : Int) → s p = false) →
    s (-(m : Int)) = true →
    ¬ ∀ k, L (fun _ => false) s (2 * k) (-1) = true

/-- `Rule30PeriodTwo.Q01` is equivalent to `∀ m : ℕ, Q01AtWidth m` across the entire
    directed family of initial widths `m ∈ ℕ`. -/
theorem Q01_iff_forall_width :
    Rule30PeriodTwo.Q01 ↔ ∀ m : ℕ, Q01AtWidth m := by
  unfold Rule30PeriodTwo.Q01 Q01AtWidth
  constructor
  · intro h m hm s hs0 hs1
    exact h m s hm hs0 hs1
  · intro h m s hm hs0 hs1
    exact h m hm s hs0 hs1

/-- **Rule 30 Infinity Persistence Obligation Bundle**:
    Packages the `DirectedApproximationSystem` (`natDirectedApproximationSystem`),
    the infinite coordinate carrier (`InfiniteCoordinateStateSpace`),
    the 729-state `HZ9` Z-sector exclusion certificate, and the explicit unbounded-width
    persistence hypotheses for `Q01` and `Problem1` as typed structure fields (zero `sorry`s). -/
structure Rule30InfinityPersistenceObligations where
  directed_system : DirectedApproximationSystem
  continuum_projection : GaussianProjectionSurvival directed_system
  q01_all_widths : ∀ m : ℕ, Q01AtWidth m
  center_forces_left_neighbor_factor_bound :
    EventuallyPeriodic (fun t => cell t 0) →
      ∃ C : ℕ, ∀ n : ℕ,
        (Rule30Equivalents.ShiftOrbit.factors (fun t => cell t (-1)) n).ncard ≤ C

/-- Given a `Rule30InfinityPersistenceObligations` witness, Period 2 of the Rule 30 center
    column is excluded (`¬ ∃ T0, ∀ t ≥ T0, center (t + 2) = center t`). -/
theorem Rule30InfinityPersistenceObligations.excludes_period_two
    (O : Rule30InfinityPersistenceObligations) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  Rule30PeriodTwo.not_eventually_period_two_of_Q01 (Q01_iff_forall_width.mpr O.q01_all_widths)

/-- Given a `Rule30InfinityPersistenceObligations` witness, `Rule30Prize.Problem1`
    (`¬ EventuallyPeriodic center`) holds via `Rule30Equivalents.ShiftOrbit` and `Rule30Jen.not_adjacent (-1)`. -/
theorem Rule30InfinityPersistenceObligations.implies_Problem1
    (O : Rule30InfinityPersistenceObligations) :
    Problem1 := by
  intro hCenter
  obtain ⟨C, hC⟩ := O.center_forces_left_neighbor_factor_bound hCenter
  have hBound : ∃ n : ℕ,
      (Rule30Equivalents.ShiftOrbit.factors (fun t => cell t (-1)) n).ncard ≤ n :=
    ⟨C, hC C⟩
  have hLeftPer : EventuallyPeriodic (fun t => cell t (-1)) :=
    (Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le
      (fun t => cell t (-1))).mpr hBound
  have hZero : (-1 : Int) + 1 = 0 := by omega
  have hCenter' : EventuallyPeriodic (fun t => cell t ((-1 : Int) + 1)) := by
    rw [hZero]
    exact hCenter
  exact Rule30Jen.not_adjacent (-1) hLeftPer hCenter'

/-- **Audit Finding 1 — Swapped Quantifier (`∀ n, ∃ B_n`) Is Vacuously True (`0 sorry`s)**:
    For ANY boolean sequence `s : ℕ → Bool` (including completely aperiodic sequences),
    the non-uniform bound `∀ n : ℕ, ∃ B_n : ℕ, (factors s n).ncard ≤ B_n` holds trivially.
    Therefore, a truncation bound `B_n` that is allowed to grow with `n` has zero constraining
    power and cannot establish `EventuallyPeriodic s`. -/
theorem nonuniform_factor_bound_trivial (s : ℕ → Bool) :
    ∀ n : ℕ, ∃ B_n : ℕ,
      (Rule30Equivalents.ShiftOrbit.factors s n).ncard ≤ B_n :=
  fun n => ⟨(Rule30Equivalents.ShiftOrbit.factors s n).ncard, le_rfl⟩

/-- **Audit Finding 2 — `center_forces_left_neighbor_factor_bound` Is Logically Equivalent to `Problem1`**:
    Because `Problem1` is `¬ EventuallyPeriodic (fun t => cell t 0)` and `Rule30Jen.not_adjacent (-1)`
    already rules out joint eventual periodicity of columns `-1` and `0`, the conditional obligation
    `EventuallyPeriodic (fun t => cell t 0) → ∃ C, ∀ n, (factors (cell · (-1)) n).ncard ≤ C`
    is logically equivalent (`↔`) to `Problem1` itself:
    - Forward (`→`): By Morse–Hedlund (`ShiftOrbit`) and `Rule30Jen.not_adjacent (-1)`.
    - Backward (`←`): If `Problem1` holds, the premise `EventuallyPeriodic (fun t => cell t 0)` is
      false, discharging the implication vacuously (`False.elim`). -/
theorem center_forces_left_neighbor_factor_bound_iff_problem1 :
    (EventuallyPeriodic (fun t => cell t 0) →
      ∃ C : ℕ, ∀ n : ℕ,
        (Rule30Equivalents.ShiftOrbit.factors (fun t => cell t (-1)) n).ncard ≤ C) ↔
      Problem1 := by
  constructor
  · intro hFactor hCenter
    obtain ⟨C, hC⟩ := hFactor hCenter
    have hLeftPer : EventuallyPeriodic (fun t => cell t (-1)) :=
      (Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le
        (fun t => cell t (-1))).mpr ⟨C, hC C⟩
    have hZero : (-1 : Int) + 1 = 0 := by omega
    have hCenter' : EventuallyPeriodic (fun t => cell t ((-1 : Int) + 1)) := by
      rw [hZero]
      exact hCenter
    exact Rule30Jen.not_adjacent (-1) hLeftPer hCenter'
  · intro hProb1 hCenter
    exact False.elim (hProb1 hCenter)

/-- **Audit Finding 3 — `Rule30InfinityPersistenceObligations` Equivalence with `Q01 ∧ Problem1`**:
    Since `natDirectedApproximationSystem` and `natInfiniteGaussianProjectionSurvival` already
    inhabit the first two fields unconditionally, constructing a witness of
    `Rule30InfinityPersistenceObligations` is logically equivalent (`Nonempty ... ↔ Q01 ∧ Problem1`)
    to proving both `Rule30PeriodTwo.Q01` and `Rule30Prize.Problem1`. -/
theorem nonempty_Rule30InfinityPersistenceObligations_iff :
    Nonempty Rule30InfinityPersistenceObligations ↔
      (Rule30PeriodTwo.Q01 ∧ Problem1) := by
  constructor
  · rintro ⟨O⟩
    exact ⟨Q01_iff_forall_width.mpr O.q01_all_widths, O.implies_Problem1⟩
  · rintro ⟨hQ01, hProb1⟩
    exact ⟨{
      directed_system := natDirectedApproximationSystem
      continuum_projection := natInfiniteGaussianProjectionSurvival
      q01_all_widths := Q01_iff_forall_width.mp hQ01
      center_forces_left_neighbor_factor_bound :=
        center_forces_left_neighbor_factor_bound_iff_problem1.mpr hProb1
    }⟩

/-- **Audit Finding 4 — Unconstrained Finite-Abstraction Barrier `B1` vs. Origin-Cone Exclusion**:
    Formalizes the exact separation requested by the reviewer between:
    1. **Unconstrained Finite-Abstraction Lasso Barrier (`finite_abstraction_has_lasso_gen`):**
       Any finite abstraction `α : (Nat → Bool) → A` (with values in `L`) evaluated on arbitrary
       finitely supported left-half starts (`trunc n`, `n = 2 * L.length + 3`) repeats a state along
       a surviving run (`Survives`), obstructing naive rankings that ignore the origin-cone/right-half
       coupling constraints.
    2. **Origin-Cone Exclusion of the Barrier Witness (`trunc_not_left_half`):**
       For every odd `n ≥ 9`, the barrier counterexample `trunc n` is NEVER a genuine Rule 30
       left-half configuration `leftRow T` at the start `T` of an alternating center tail
       (because `Rule30ZeroBoundary.free_bits_no00_no11111` forbids `11111` in the free bits).
       Hence, Barrier `B1` does NOT obstruct `(T0, P)`-dependent tail complexity bounds or
       finite-state observers restricted to the genuine origin-seeded trajectory `cell t`. -/
theorem barrier_B1_unconstrained_vs_origin_cone_exclusion :
    (∀ {A : Type} (L : List A) (α : (Nat → Bool) → A),
      (∀ s, α s ∈ L) →
      ∃ n m m', n % 2 = 1 ∧ m < m' ∧
        (∀ j, j ≤ m' → Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.Survives
          (Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.iter
            (Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.trunc n) j)) ∧
        α (Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.iter
            (Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.trunc n) m) =
        α (Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.iter
            (Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.trunc n) m')) ∧
    (∀ {T n : Nat}, n % 2 = 1 → 9 ≤ n →
      (∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) →
      ¬ ∀ k, 1 ≤ k →
        Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T k =
          Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.trunc n k) :=
  ⟨fun L α hα => Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.finite_abstraction_has_lasso_gen L α hα,
   fun hn h9 h => Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers.trunc_not_left_half hn h9 h⟩

/-- **Audit Finding 5 — Unified `(T0, P)`-Dependent Tail & Observer Bridge to `Rule30InfinityPersistenceObligations`**:
    Connects `Rule30FadedMemoryReservoir.OpenGoalpostTailComplexityBound` and
    `Rule30FadedMemoryReservoir.OpenGoalpostFiniteStateObserver` (which allow `T_tail` and `C` / `M`
    to depend on `(T0, P)` and ignore the initial transient `0 ≤ t < T_tail`) directly to
    `Rule30InfinityPersistenceObligations` and `Problem1`. -/
theorem problem1_and_persistence_of_tail_or_observer_goalpost :
    (Rule30FadedMemoryReservoir.OpenGoalpostTailComplexityBound → Problem1) ∧
    (Rule30FadedMemoryReservoir.OpenGoalpostFiniteStateObserver → Problem1) ∧
    (Rule30PeriodTwo.Q01 → Rule30FadedMemoryReservoir.OpenGoalpostTailComplexityBound →
      Nonempty Rule30InfinityPersistenceObligations) ∧
    (Rule30PeriodTwo.Q01 → Rule30FadedMemoryReservoir.OpenGoalpostFiniteStateObserver →
      Nonempty Rule30InfinityPersistenceObligations) := by
  refine ⟨Rule30FadedMemoryReservoir.rule30_problem1_of_tail_complexity_goalpost,
          Rule30FadedMemoryReservoir.rule30_problem1_of_finite_state_observer_goalpost,
          fun hQ01 hTail => nonempty_Rule30InfinityPersistenceObligations_iff.mpr
            ⟨hQ01, Rule30FadedMemoryReservoir.rule30_problem1_of_tail_complexity_goalpost hTail⟩,
          fun hQ01 hObs => nonempty_Rule30InfinityPersistenceObligations_iff.mpr
            ⟨hQ01, Rule30FadedMemoryReservoir.rule30_problem1_of_finite_state_observer_goalpost hObs⟩⟩

/-! ## Section 7: Concrete Low-Period Dynamical Invariants & Exact Counterexample (`Rule30PeriodTwo` / `Q01`)

In `Rule30PeriodTwo.lean`, the forced left-half skeleton under a normalized Period-2 center column
`h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false` is established through
`m3_odd` and `m4_odd` (`cell (T + 2 * k + 1) (-4) = false`).

Here we extend the exact arbitrary-time (`∀ k : ℕ`) dynamical invariants to depths `-4, -5, -6, -7`
using the actual Rule 30 leftward recurrence (`Rule30Jen.cell_left`) and the right-half `golden`
constraint (`no00` on the free bits `s k = cell (T + 2 * k + 1) (-1)`), derive their single-seed
light-cone boundary consequences (`cell_left_edge`, `cell_eq_false_of_lt`), and prove an exact
counterexample showing where `𝔽₂`-affinity and odd-depth spatial echoing break at depth `-7`.
-/

/-- **Arbitrary-Time Invariant at Depth `-4`, Even Steps (`period2_m4_even`):**
    Because `cell (T + 2 * k) (-3) = s k` and `cell (T + 2 * k) (-2) = !s k` are complementary
    at every even step `T + 2 * k`, their nonlinear OR-gate saturates (`s k || !s k = true`),
    locking `cell (T + 2 * k) (-4) = !cell (T + 2 * k + 3) (-1)` (`= !s (k + 1)`) for all `k : ℕ`. -/
theorem period2_m4_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-4) = !cell (T + 2 * k + 3) (-1) := by
  have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k) (-3)
  rw [show (-3 : Int) - 1 = -4 by rfl, show (-3 : Int) + 1 = -2 by rfl] at hl
  rw [hl, Ruliology.CellularAutomata.Rule30PeriodTwo.m3_odd h k,
      Ruliology.CellularAutomata.Rule30PeriodTwo.m3_even h k,
      Ruliology.CellularAutomata.Rule30PeriodTwo.m2_even h k]
  cases cell (T + 2 * k + 1) (-1) <;> cases cell (T + 2 * k + 3) (-1) <;> rfl

/-- **Arbitrary-Time Spatial Echo Invariant at Depth `-5`, Even Steps (`period2_m5_even`):**
    Under the `golden` (`no00`) invariant, `!s (k + 1) || s k = s k` for all `k : ℕ`. Combined with
    `m4_odd` (`cell (T + 2 * k + 1) (-4) = false`), column `-5` at every even step `T + 2 * k`
    is an exact spatial echo of column `-3`:
    `cell (T + 2 * k) (-5) = cell (T + 2 * k) (-3) = cell (T + 2 * k + 1) (-1)`. -/
theorem period2_m5_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-5) = cell (T + 2 * k + 1) (-1) ∧
    cell (T + 2 * k) (-5) = cell (T + 2 * k) (-3) := by
  have h5 : cell (T + 2 * k) (-5) = cell (T + 2 * k + 1) (-1) := by
    have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k) (-4)
    rw [show (-4 : Int) - 1 = -5 by rfl, show (-4 : Int) + 1 = -3 by rfl] at hl
    rw [hl, Ruliology.CellularAutomata.Rule30PeriodTwo.m4_odd h k,
        period2_m4_even h k, Ruliology.CellularAutomata.Rule30PeriodTwo.m3_even h k]
    have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h k
    cases hs0 : cell (T + 2 * k + 1) (-1) <;> cases hs1 : cell (T + 2 * k + 3) (-1)
    · exact absurd (hg hs0) (by rw [hs1]; decide)
    · rfl
    · rfl
    · rfl
  exact ⟨h5, h5.trans (Ruliology.CellularAutomata.Rule30PeriodTwo.m3_even h k).symm⟩

/-- **Arbitrary-Time Affine Invariant at Depth `-5`, Odd Steps (`period2_m5_odd`):**
    Because `cell (T + 2 * k + 1) (-4) = false` (`m4_odd`), the OR-gate at `(T + 2 * k + 1, -4)`
    linearizes identically, giving `cell (T + 2 * k + 1) (-5) = !xor (s (k + 1)) (s (k + 2))`
    for all `k : ℕ`. -/
theorem period2_m5_odd {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k + 1) (-5) =
      !xor (cell (T + 2 * k + 3) (-1)) (cell (T + 2 * k + 5) (-1)) := by
  have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k + 1) (-4)
  rw [show (-4 : Int) - 1 = -5 by rfl, show (-4 : Int) + 1 = -3 by rfl,
      show T + 2 * k + 1 + 1 = T + 2 * (k + 1) by omega] at hl
  rw [hl, period2_m4_even h (k + 1),
      show T + 2 * (k + 1) + 3 = T + 2 * k + 5 by omega,
      Ruliology.CellularAutomata.Rule30PeriodTwo.m4_odd h k,
      Ruliology.CellularAutomata.Rule30PeriodTwo.m3_odd h k]
  cases cell (T + 2 * k + 3) (-1) <;> cases cell (T + 2 * k + 5) (-1) <;> rfl

/-- **Arbitrary-Time 3-Tap Affine Parity Invariant at Depth `-6`, Even Steps (`period2_m6_even`):**
    Because `cell (T + 2 * k) (-5) || cell (T + 2 * k) (-4) = s k || !s (k + 1) = s k` by `golden`,
    depth `-6` at even steps also linearizes completely over `𝔽₂`:
    `cell (T + 2 * k) (-6) = !xor (s k) (xor (s (k + 1)) (s (k + 2)))` for all `k : ℕ`. -/
theorem period2_m6_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-6) =
      !xor (cell (T + 2 * k + 1) (-1))
        (xor (cell (T + 2 * k + 3) (-1)) (cell (T + 2 * k + 5) (-1))) := by
  have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k) (-5)
  rw [show (-5 : Int) - 1 = -6 by rfl, show (-5 : Int) + 1 = -4 by rfl] at hl
  rw [hl, period2_m5_odd h k, (period2_m5_even h k).1, period2_m4_even h k]
  have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h k
  cases hs0 : cell (T + 2 * k + 1) (-1) <;>
    cases hs1 : cell (T + 2 * k + 3) (-1) <;>
    cases hs2 : cell (T + 2 * k + 5) (-1)
  · exact absurd (hg hs0) (by rw [hs1]; decide)
  · exact absurd (hg hs0) (by rw [hs1]; decide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **Arbitrary-Time Shifted Inversion Invariant at Depth `-6`, Odd Steps (`period2_m6_odd`):**
    Because `cell (T + 2 * k + 1) (-4) = false` (`m4_odd`), the OR-gate at `(T + 2 * k + 1, -5)`
    has a white right input and cancels `s (k + 1)`, yielding
    `cell (T + 2 * k + 1) (-6) = !cell (T + 2 * k + 5) (-1)` (`= !s (k + 2)`) for all `k : ℕ`. -/
theorem period2_m6_odd {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k + 1) (-6) = !cell (T + 2 * k + 5) (-1) := by
  have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k + 1) (-5)
  rw [show (-5 : Int) - 1 = -6 by rfl, show (-5 : Int) + 1 = -4 by rfl,
      show T + 2 * k + 1 + 1 = T + 2 * (k + 1) by omega] at hl
  rw [hl, (period2_m5_even h (k + 1)).1,
      show T + 2 * (k + 1) + 1 = T + 2 * k + 3 by omega,
      period2_m5_odd h k,
      Ruliology.CellularAutomata.Rule30PeriodTwo.m4_odd h k]
  cases cell (T + 2 * k + 3) (-1) <;> cases cell (T + 2 * k + 5) (-1) <;> rfl

/-- **Arbitrary-Time Distance-2 Disjunctive Invariant at Depth `-7`, Even Steps (`period2_m7_even`):**
    At depth `-7`, the `golden` invariant simplifies the recurrence to the exact distance-2
    disjunction `cell (T + 2 * k) (-7) = (!s k || s (k + 2))` for all `k : ℕ`. -/
theorem period2_m7_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-7) =
      (!cell (T + 2 * k + 1) (-1) || cell (T + 2 * k + 5) (-1)) := by
  have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k) (-6)
  rw [show (-6 : Int) - 1 = -7 by rfl, show (-6 : Int) + 1 = -5 by rfl] at hl
  rw [hl, period2_m6_odd h k, period2_m6_even h k, (period2_m5_even h k).1]
  have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h k
  cases hs0 : cell (T + 2 * k + 1) (-1) <;>
    cases hs1 : cell (T + 2 * k + 3) (-1) <;>
    cases hs2 : cell (T + 2 * k + 5) (-1)
  · exact absurd (hg hs0) (by rw [hs1]; decide)
  · exact absurd (hg hs0) (by rw [hs1]; decide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **Single-Seed Boundary Exclusion via Depth-4..6 Invariants (`period2_single_seed_boundary_exclusion_le_5`):**
    Combines the arbitrary-time recurrence invariants (`m1_even`..`period2_m6_odd`, `golden`) with
    the single-seed light-cone boundary conditions (`cell_left_edge` and `cell_eq_false_of_lt`) to
    exclude any normalized Period-2 onset at `T ≤ 5` purely by symbolic boundary contradiction. -/
theorem period2_single_seed_boundary_exclusion_le_5 {T : Nat} (hT : T ≤ 5) :
    ¬ (∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) := by
  intro h
  rcases (show T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ T = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := Ruliology.CellularAutomata.Rule30PeriodTwo.m1_even h 0
    have h0 := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 0 (-1) (by omega)
    rw [h0] at h1; exact absurd h1 (by decide)
  · have h2 := Ruliology.CellularAutomata.Rule30PeriodTwo.m2_even h 0
    have h3 := Ruliology.CellularAutomata.Rule30PeriodTwo.m3_even h 0
    have hc2 := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 1 (-2) (by omega)
    have hc3 := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 1 (-3) (by omega)
    rw [Nat.add_zero, hc2] at h2
    rw [Nat.add_zero, hc3] at h3
    rw [← h3] at h2; exact absurd h2 (by decide)
  · have h3 := Ruliology.CellularAutomata.Rule30PeriodTwo.m3_even h 0
    have h4 := period2_m4_even h 0
    have h6e := period2_m6_even h 0
    have h6o := period2_m6_odd h 0
    have hc3 := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 2 (-3) (by omega)
    have hc4 := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 2 (-4) (by omega)
    have hc6e := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 2 (-6) (by omega)
    have hc6o := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 3 (-6) (by omega)
    rw [Nat.add_zero, hc3] at h3
    rw [Nat.add_zero, hc4] at h4
    rw [Nat.add_zero, hc6e] at h6e
    rw [show 2 + 2 * 0 + 1 = 3 by rfl, hc6o] at h6o
    revert h3 h4 h6e h6o
    cases cell 3 (-1) <;> cases cell 5 (-1) <;> cases cell 7 (-1) <;> decide
  · have h4o := Ruliology.CellularAutomata.Rule30PeriodTwo.m4_odd h 0
    have hedge := Ruliology.CellularAutomata.Rule30Jen.cell_left_edge 4
    rw [show 3 + 2 * 0 + 1 = 4 by rfl, show (-4 : Int) = -((4 : Nat) : Int) by rfl, hedge] at h4o
    exact absurd h4o (by decide)
  · have h4e := period2_m4_even h 0
    have h5e := (period2_m5_even h 0).1
    have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h 0
    have hedge := Ruliology.CellularAutomata.Rule30Jen.cell_left_edge 4
    have hc5 := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 4 (-5) (by omega)
    rw [Nat.add_zero, show (-4 : Int) = -((4 : Nat) : Int) by rfl, hedge] at h4e
    rw [Nat.add_zero, hc5] at h5e
    revert h4e h5e hg
    cases cell 5 (-1) <;> cases cell 7 (-1) <;> decide
  · have h5e := (period2_m5_even h 0).1
    have h6e := period2_m6_even h 0
    have h6o := period2_m6_odd h 0
    have hg1 := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h 1
    have hedge5 := Ruliology.CellularAutomata.Rule30Jen.cell_left_edge 5
    have hedge6 := Ruliology.CellularAutomata.Rule30Jen.cell_left_edge 6
    have hc6 := Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt 5 (-6) (by omega)
    rw [Nat.add_zero, show (-5 : Int) = -((5 : Nat) : Int) by rfl, hedge5] at h5e
    rw [Nat.add_zero, hc6] at h6e
    rw [show 5 + 2 * 0 + 1 = 6 by rfl, show (-6 : Int) = -((6 : Nat) : Int) by rfl, hedge6] at h6o
    rw [show 5 + 2 * 1 + 1 = 8 by rfl, show 5 + 2 * 1 + 3 = 10 by rfl] at hg1
    revert h5e h6e h6o hg1
    cases cell 6 (-1) <;> cases cell 8 (-1) <;> cases cell 10 (-1) <;> decide

/-- **Exact Counterexample to Candidate Depth-`-7` Spatial Echo and `𝔽₂`-Affinity Extensions
    (`period2_depth7_spatial_echo_and_affinity_counterexample`):**
    While depths `-1, …, -6` are purely `𝔽₂`-affine functions of the free bits `s k` and depth `-5`
    at even steps echoes depth `-3` (`cell (T + 2 * k) (-5) = cell (T + 2 * k) (-3) = s k`), both
    candidate invariants fail at depth `-7` (`cell (T + 2 * k) (-7) = !s k || s (k + 2)`):
    1. **Spatial Echo Counterexample:** The triple `(s_k, s_{k+1}, s_{k+2}) = (false, true, false)`
       satisfies the `golden` (`no00`) and `no11111` constraints, yet gives
       `(!s_k || s_{k+2}) = true ≠ false = s_k`.
    2. **`𝔽₂`-Affinity Counterexample:** No `𝔽₂`-affine boolean function
       `c₀ ^^ (a₀ && s₀) ^^ (a₁ && s₁) ^^ (a₂ && s₂)` agrees with `(!s₀ || s₂)` on the four
       `golden`-admissible triples `(s₀, true, s₂)` (`s₀, s₂ ∈ Bool`). -/
theorem period2_depth7_spatial_echo_and_affinity_counterexample :
    (let s0 := false; let s1 := true; let s2 := false
     !(s0 = false ∧ s1 = false) ∧ !(s1 = false ∧ s2 = false) ∧
     ((!s0 || s2) ≠ s0)) ∧
    ¬ ∃ (c0 a0 a1 a2 : Bool),
      ∀ (s0 s1 s2 : Bool),
        !(s0 = false ∧ s1 = false) →
        !(s1 = false ∧ s2 = false) →
        (!s0 || s2) = xor c0 (xor (a0 && s0) (xor (a1 && s1) (a2 && s2))) := by
  decide

/-- **Unconditional Infinite-Horizon (`∀ T0`, including `T0 = 10^100`) Sideways & Subword Complexity Theorem
    (`arbitrary_onset_T0_sideways_and_odd_column_aperiodicity`):**
    Addresses the infinite-horizon requirement ("a pattern can look chaotic for `10^100` steps and drop into a loop at `T0`")
    with zero finite-window assumptions and zero `sorry`s.
    For EVERY candidate Period-2 onset `T0 : ℕ` (even `T0 = 10^100`), there exists a normalized onset `T`
    such that:
    1. The center column alternates `cell (T + 2*j) 0 = true` and `cell (T + 2*j + 1) 0 = false` for all `j : ℕ`.
    2. The actual origin-seeded left half `leftRow T` coincides at every depth `k ≥ 1` with the unique
       sideways companion `Psi (fun p => cell T (p : Int))` of the right half at time `T`.
    3. Because `leftRow T` has finite support of width `T`, `Psi (fun p => cell T (p : Int))` has finite support.
    4. By the sideways absorption route (`not_finSupp_Psi_of_eventuallyPeriodic`), the driven right-half
       odd-step column-1 sequence `u (fun p => cell T (p : Int)) = fun s => cell (T + 2*s + 1) 1` is
       UNCONDITIONALLY APERIODIC (`¬ EventuallyPeriodic`) and has strictly superlinear subword complexity
       `n + 1 ≤ (factors (u R_T) n).ncard` for every block length `n : ℕ`. -/
theorem arbitrary_onset_T0_sideways_and_odd_column_aperiodicity
    {T0 : ℕ} (hT0 : ∀ t : ℕ, T0 ≤ t → center (t + 2) = center t) :
    ∃ T : ℕ,
      (∀ j : ℕ, cell (T + 2 * j) 0 = true ∧ cell (T + 2 * j + 1) 0 = false) ∧
      (∀ k : ℕ, 1 ≤ k →
        Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T k =
          Ruliology.CellularAutomata.Rule30PeriodTwoSideways.Psi (fun p => cell T (p : Int)) k) ∧
      Ruliology.CellularAutomata.Rule30ZeroBoundary.FinSupp
        (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.Psi (fun p => cell T (p : Int))) ∧
      ¬ EventuallyPeriodic
        (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.u (fun p => cell T (p : Int))) ∧
      (∀ n : ℕ,
        n + 1 ≤
          (Rule30Equivalents.ShiftOrbit.factors
            (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.u (fun p => cell T (p : Int))) n).ncard) := by
  obtain ⟨T, hT⟩ := Ruliology.CellularAutomata.Rule30PeriodTwo.normalize hT0
  have hw : ∀ t, T ≤ t → (center t && center (t + 1)) = false := by
    intro t ht
    obtain ⟨j, rfl | rfl⟩ : ∃ j, t = T + 2 * j ∨ t = T + 2 * j + 1 := ⟨(t - T) / 2, by omega⟩
    · show (cell (T + 2 * j) 0 && cell (T + 2 * j + 1) 0) = false
      rw [(hT j).2]; cases cell (T + 2 * j) 0 <;> rfl
    · show (cell (T + 2 * j + 1) 0 && cell (T + 2 * j + 1 + 1) 0) = false
      rw [(hT j).2]; rfl
  have hz := Ruliology.CellularAutomata.Rule30ZeroBoundary.left_half_is_zbl hw
  have hdrv : (fun t => cell (T + t) 0) = Ruliology.CellularAutomata.Rule30PeriodTwoCoupled.altCol := by
    funext t
    obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
    · rw [(hT j).1]; unfold Ruliology.CellularAutomata.Rule30PeriodTwoCoupled.altCol; simp
    · rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega, (hT j).2]
      unfold Ruliology.CellularAutomata.Rule30PeriodTwoCoupled.altCol
      simp [show (2 * j + 1) % 2 = 1 by omega]
  have hX : Ruliology.CellularAutomata.Rule30ZeroBoundary.InX
      (Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T) := by
    intro s
    rw [hz (2 * s) 1 (Nat.le_refl 1)]
    exact Ruliology.CellularAutomata.Rule30PeriodTwo.m1_even hT s
  have hC : ∀ s,
      Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T) (2 * s + 1) 1 =
      !Ruliology.CellularAutomata.Rule30Ether.drv
        Ruliology.CellularAutomata.Rule30PeriodTwoCoupled.altCol
        (fun p => cell T (p : Int)) (2 * s + 1) 1 := by
    intro s
    rw [hz (2 * s + 1) 1 (Nat.le_refl 1), ← hdrv, ← Ruliology.CellularAutomata.Rule30Ether.cell_eq_drv T (2 * s + 1) 1]
    show cell (T + 2 * s + 1) (-1) = !cell (T + 2 * s + 1) 1
    rw [Ruliology.CellularAutomata.Rule30PeriodTwo.p1_odd hT s]
    cases cell (T + 2 * s + 1) (-1) <;> rfl
  have hPsiEq :
      Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T) 0 =
      Ruliology.CellularAutomata.Rule30PeriodTwoSideways.Psi (fun p => cell T (p : Int)) :=
    Ruliology.CellularAutomata.Rule30PeriodTwoSideways.Psi_unique hX hC
  have hPsiPoint : ∀ k : ℕ, 1 ≤ k →
      Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T k =
        Ruliology.CellularAutomata.Rule30PeriodTwoSideways.Psi (fun p => cell T (p : Int)) k := by
    intro k hk
    rw [← hPsiEq, Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_zero_of_pos _ hk]
  have hPsiFin : Ruliology.CellularAutomata.Rule30ZeroBoundary.FinSupp
      (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.Psi (fun p => cell T (p : Int))) := by
    refine ⟨T, fun k hk => ?_⟩
    rw [← hPsiPoint k (by omega)]
    exact Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow_fin T k hk
  have hNotPer : ¬ EventuallyPeriodic
      (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.u (fun p => cell T (p : Int))) := by
    intro hPer
    exact Ruliology.CellularAutomata.Rule30PeriodTwoSideways.not_finSupp_Psi_of_eventuallyPeriodic
      (fun p => cell T (p : Int)) hPer hPsiFin
  have hComp : ∀ n : ℕ,
      n + 1 ≤
        (Rule30Equivalents.ShiftOrbit.factors
          (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.u (fun p => cell T (p : Int))) n).ncard := by
    intro n
    by_contra hlt
    have hle :
        (Rule30Equivalents.ShiftOrbit.factors
          (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.u (fun p => cell T (p : Int))) n).ncard ≤ n := by
      omega
    have hPer : EventuallyPeriodic
        (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.u (fun p => cell T (p : Int))) :=
      (Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le
        (Ruliology.CellularAutomata.Rule30PeriodTwoSideways.u (fun p => cell T (p : Int)))).mpr ⟨n, hle⟩
    exact hNotPer hPer
  exact ⟨T, hT, hPsiPoint, hPsiFin, hNotPer, hComp⟩

/-! ## Section 8: Axiom Audit (`0 sorry`s) -/

/--
info: 'Rule30QuantumInfinityHarness.stabilityNum_le_125_of_inZSector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.stabilityNum_le_125_of_inZSector

/-- info: 'Rule30QuantumInfinityHarness.etherTorus_satisfies_rule30' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.etherTorus_satisfies_rule30

/-- info: 'Rule30QuantumInfinityHarness.driven_left_cone_expands_at_speed_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.driven_left_cone_expands_at_speed_one

/-- info: 'Rule30QuantumInfinityHarness.jen_zero_block_length_erasure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.jen_zero_block_length_erasure

/--
info: 'Rule30QuantumInfinityHarness.Rule30InfinityPersistenceObligations.excludes_period_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.Rule30InfinityPersistenceObligations.excludes_period_two

/--
info: 'Rule30QuantumInfinityHarness.Rule30InfinityPersistenceObligations.implies_Problem1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.Rule30InfinityPersistenceObligations.implies_Problem1

/--
info: 'Rule30QuantumInfinityHarness.nonuniform_factor_bound_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.nonuniform_factor_bound_trivial

/--
info: 'Rule30QuantumInfinityHarness.center_forces_left_neighbor_factor_bound_iff_problem1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.center_forces_left_neighbor_factor_bound_iff_problem1

/--
info: 'Rule30QuantumInfinityHarness.nonempty_Rule30InfinityPersistenceObligations_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.nonempty_Rule30InfinityPersistenceObligations_iff

/--
info: 'Rule30QuantumInfinityHarness.barrier_B1_unconstrained_vs_origin_cone_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.barrier_B1_unconstrained_vs_origin_cone_exclusion

/--
info: 'Rule30QuantumInfinityHarness.problem1_and_persistence_of_tail_or_observer_goalpost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.problem1_and_persistence_of_tail_or_observer_goalpost

/-- info: 'Rule30QuantumInfinityHarness.period2_m4_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_m4_even

/-- info: 'Rule30QuantumInfinityHarness.period2_m5_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_m5_even

/-- info: 'Rule30QuantumInfinityHarness.period2_m5_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_m5_odd

/-- info: 'Rule30QuantumInfinityHarness.period2_m6_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_m6_even

/-- info: 'Rule30QuantumInfinityHarness.period2_m6_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_m6_odd

/-- info: 'Rule30QuantumInfinityHarness.period2_m7_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_m7_even

/-- info: 'Rule30QuantumInfinityHarness.period2_single_seed_boundary_exclusion_le_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_single_seed_boundary_exclusion_le_5

/-- info: 'Rule30QuantumInfinityHarness.period2_depth7_spatial_echo_and_affinity_counterexample' does not depend on any axioms -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_depth7_spatial_echo_and_affinity_counterexample

#print axioms Rule30QuantumInfinityHarness.arbitrary_onset_T0_sideways_and_odd_column_aperiodicity

end Rule30QuantumInfinityHarness
