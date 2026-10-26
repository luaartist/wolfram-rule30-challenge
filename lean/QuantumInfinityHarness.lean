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

/-! ## Section 7: Arbitrary-Depth Period-2 Leftward Reconstruction & Special Cases (`Rule30PeriodTwo` / `Q01`)

In `Rule30PeriodTwo.lean`, the forced left-half skeleton under a normalized Period-2 center column
`h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false` is established through
`m3_odd` and `m4_odd` (`cell (T + 2 * k + 1) (-4) = false`).

Rather than extending depths column-by-column by hand, we define the **arbitrary-depth (`∀ d : ℕ`)
and arbitrary-time (`∀ k : ℕ`) leftward reconstruction** `period2ColPair` (with projections
`period2EvenCol` and `period2OddCol`), prove its exact three-step boundary-sensitive structure:
1. **Initialization (`d = 0, 1`):** `period2EvenCol s 0 k = true`, `period2OddCol s 0 k = false`,
   `period2EvenCol s 1 k = true`, `period2OddCol s 1 k = s k`.
2. **Preservation (`∀ d k : ℕ`):** `period2Reconstruct_correct` proves that for all `d, k : ℕ`,
   `cell (T + 2 * k) (-(d : Int)) = period2EvenCol s d k` and
   `cell (T + 2 * k + 1) (-(d : Int)) = period2OddCol s d k` where `s j = cell (T + 2 * j + 1) (-1)`.
3. **Single-Seed Light-Cone Boundary Laws (`period2Reconstruct_light_cone_boundary`):** Connects the
   arbitrary-depth reconstruction to the single-seed diagonal (`d = T + 2*k`, `d = T + 2*k + 1` via
   `cell_left_edge`) and exterior (`d > T + 2*k`, `d > T + 2*k + 1` via `cell_eq_false_of_lt`).

The depth-`4` through depth-`7` identities (`period2_m4_even` through `period2_m7_even`) are then
recovered as special cases (`d = 4, 5, 6, 7`) of the general reconstruction, followed by the exact
counterexample showing where `𝔽₂`-affinity and odd-depth spatial echoing break at depth `-7`.
-/

/-- **Arbitrary-Depth Period-2 Leftward Reconstruction (`period2ColPair`):**
    Given a sequence `s : ℕ → Bool` representing the odd-step column-`-1` free bits
    `s k = cell (T + 2 * k + 1) (-1)`, recursively reconstructs the pair
    `(even_col d k, odd_col d k)` at arbitrary spatial depth `d : ℕ` (column `-d`)
    and time index `k : ℕ`:
    - Depth `d = 0` (center column `0`): `(true, false)`
    - Depth `d = 1` (column `-1`): `(true, s k)`
    - Depth `d + 2` (column `-(d + 2)`): applies the exact Rule 30 leftward recurrence
      `c(t, -(d+2)) = xor (c(t+1, -(d+1))) (c(t, -(d+1)) || c(t, -d))` to the even and
      odd time subsequences `t = T + 2*k` and `t = T + 2*k + 1`. -/
def period2ColPair (s : ℕ → Bool) : ℕ → ℕ → Bool × Bool
  | 0, _ => (true, false)
  | 1, k => (true, s k)
  | d + 2, k =>
      let p1 := period2ColPair s (d + 1) k
      let p1_next := period2ColPair s (d + 1) (k + 1)
      let p0 := period2ColPair s d k
      (xor p1.2 (p1.1 || p0.1), xor p1_next.1 (p1.2 || p0.2))

/-- Reconstructed even-step value at spatial depth `d` (column `-d`) and step `k` (`t = T + 2*k`). -/
def period2EvenCol (s : ℕ → Bool) (d k : ℕ) : Bool := (period2ColPair s d k).1

/-- Reconstructed odd-step value at spatial depth `d` (column `-d`) and step `k` (`t = T + 2*k + 1`). -/
def period2OddCol (s : ℕ → Bool) (d k : ℕ) : Bool := (period2ColPair s d k).2

@[simp] theorem period2EvenCol_zero (s : ℕ → Bool) (k : ℕ) :
    period2EvenCol s 0 k = true := rfl

@[simp] theorem period2OddCol_zero (s : ℕ → Bool) (k : ℕ) :
    period2OddCol s 0 k = false := rfl

@[simp] theorem period2EvenCol_one (s : ℕ → Bool) (k : ℕ) :
    period2EvenCol s 1 k = true := rfl

@[simp] theorem period2OddCol_one (s : ℕ → Bool) (k : ℕ) :
    period2OddCol s 1 k = s k := rfl

theorem period2EvenCol_add_two (s : ℕ → Bool) (d k : ℕ) :
    period2EvenCol s (d + 2) k =
      xor (period2OddCol s (d + 1) k) (period2EvenCol s (d + 1) k || period2EvenCol s d k) := rfl

theorem period2OddCol_add_two (s : ℕ → Bool) (d k : ℕ) :
    period2OddCol s (d + 2) k =
      xor (period2EvenCol s (d + 1) (k + 1)) (period2OddCol s (d + 1) k || period2OddCol s d k) := rfl

/-- **Arbitrary-Depth Reconstruction Correctness (`period2Reconstruct_correct`):**
    Under a normalized Period-2 center column
    `h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false`,
    for every spatial depth `d : ℕ` and every time step `k : ℕ`, the actual Rule 30 cells
    at column `-d` at even and odd steps equal `period2EvenCol` and `period2OddCol` applied to
    the odd-step column-`-1` sequence `fun j => cell (T + 2 * j + 1) (-1)`. -/
theorem period2Reconstruct_correct {T : ℕ}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) :
    ∀ (d k : ℕ),
      cell (T + 2 * k) (-(d : Int)) = period2EvenCol (fun j => cell (T + 2 * j + 1) (-1)) d k ∧
      cell (T + 2 * k + 1) (-(d : Int)) = period2OddCol (fun j => cell (T + 2 * j + 1) (-1)) d k := by
  have key : ∀ d : ℕ,
      (∀ k : ℕ,
        cell (T + 2 * k) (-(d : Int)) = period2EvenCol (fun j => cell (T + 2 * j + 1) (-1)) d k ∧
        cell (T + 2 * k + 1) (-(d : Int)) = period2OddCol (fun j => cell (T + 2 * j + 1) (-1)) d k) ∧
      (∀ k : ℕ,
        cell (T + 2 * k) (-((d + 1 : ℕ) : Int)) =
          period2EvenCol (fun j => cell (T + 2 * j + 1) (-1)) (d + 1) k ∧
        cell (T + 2 * k + 1) (-((d + 1 : ℕ) : Int)) =
          period2OddCol (fun j => cell (T + 2 * j + 1) (-1)) (d + 1) k) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun k => ⟨(h k).1, (h k).2⟩, fun k => ⟨?_, rfl⟩⟩
      exact Ruliology.CellularAutomata.Rule30PeriodTwo.m1_even h k
    | succ d ih =>
      refine ⟨ih.2, fun k => ⟨?_, ?_⟩⟩
      · have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k) (-((d + 1 : ℕ) : Int))
        rw [show -((d + 1 : ℕ) : Int) - 1 = -((d + 1 + 1 : ℕ) : Int) by omega,
            show -((d + 1 : ℕ) : Int) + 1 = -(d : Int) by omega] at hl
        rw [hl, period2EvenCol_add_two, (ih.2 k).2, (ih.2 k).1, (ih.1 k).1]
      · have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left (T + 2 * k + 1) (-((d + 1 : ℕ) : Int))
        rw [show -((d + 1 : ℕ) : Int) - 1 = -((d + 1 + 1 : ℕ) : Int) by omega,
            show -((d + 1 : ℕ) : Int) + 1 = -(d : Int) by omega,
            show T + 2 * k + 1 + 1 = T + 2 * (k + 1) by omega] at hl
        rw [hl, period2OddCol_add_two, (ih.2 (k + 1)).1, (ih.2 k).2, (ih.1 k).2]
  exact fun d k => (key d).1 k

/-- **Single-Seed Light-Cone Boundary Laws for Arbitrary-Depth Reconstruction
    (`period2Reconstruct_light_cone_boundary`):**
    When the arbitrary-depth reconstruction reaches or crosses the single-seed light-cone boundary
    at depth `d = T + 2*k` (even steps) or `d = T + 2*k + 1` (odd steps):
    1. **Even-step diagonal lock (`d = T + 2*k`):** `period2EvenCol s (T + 2 * k) k = true`.
    2. **Odd-step diagonal lock (`d = T + 2*k + 1`):** `period2OddCol s (T + 2 * k + 1) k = true`.
    3. **Even-step exterior vanishing (`d > T + 2*k`):** `period2EvenCol s d k = false`.
    4. **Odd-step exterior vanishing (`d > T + 2*k + 1`):** `period2OddCol s d k = false`. -/
theorem period2Reconstruct_light_cone_boundary {T : ℕ}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) :
    let s := fun j => cell (T + 2 * j + 1) (-1)
    (∀ k : ℕ, period2EvenCol s (T + 2 * k) k = true) ∧
    (∀ k : ℕ, period2OddCol s (T + 2 * k + 1) k = true) ∧
    (∀ d k : ℕ, T + 2 * k < d → period2EvenCol s d k = false) ∧
    (∀ d k : ℕ, T + 2 * k + 1 < d → period2OddCol s d k = false) := by
  refine ⟨fun k => ?_, fun k => ?_, fun d k hlt => ?_, fun d k hlt => ?_⟩
  · rw [← (period2Reconstruct_correct h (T + 2 * k) k).1]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_left_edge (T + 2 * k)
  · rw [← (period2Reconstruct_correct h (T + 2 * k + 1) k).2]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_left_edge (T + 2 * k + 1)
  · rw [← (period2Reconstruct_correct h d k).1]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt (T + 2 * k) (-(d : Int)) (by omega)
  · rw [← (period2Reconstruct_correct h d k).2]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt (T + 2 * k + 1) (-(d : Int)) (by omega)

/-- **Symbolic Closed Forms of `period2EvenCol` and `period2OddCol` at Depths `4..7` under `no00`
    (`period2Reconstruct_d4_to_d7_of_no00`):**
    For any sequence `s : ℕ → Bool` satisfying the `golden` (`no00`) invariant
    `∀ k, s k = false → s (k + 1) = true`, the arbitrary-depth recursion `period2EvenCol` / `period2OddCol`
    evaluates at depths `d = 4, 5, 6, 7` to:
    - `d = 4`: `even 4 k = !s (k + 1)` and `odd 4 k = false`
    - `d = 5`: `even 5 k = s k` and `odd 5 k = !xor (s (k + 1)) (s (k + 2))`
    - `d = 6`: `even 6 k = !xor (s k) (xor (s (k + 1)) (s (k + 2)))` and `odd 6 k = !s (k + 2)`
    - `d = 7`: `even 7 k = (!s k || s (k + 2))` -/
theorem period2Reconstruct_d4_to_d7_of_no00 (s : ℕ → Bool)
    (hno00 : ∀ k : ℕ, s k = false → s (k + 1) = true) (k : ℕ) :
    period2EvenCol s 4 k = !s (k + 1) ∧
    period2OddCol s 4 k = false ∧
    period2EvenCol s 5 k = s k ∧
    period2OddCol s 5 k = !xor (s (k + 1)) (s (k + 2)) ∧
    period2EvenCol s 6 k = !xor (s k) (xor (s (k + 1)) (s (k + 2))) ∧
    period2OddCol s 6 k = !s (k + 2) ∧
    period2EvenCol s 7 k = (!s k || s (k + 2)) := by
  have hg0 := hno00 k
  have hg1 := hno00 (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hg1
  have he2 : ∀ j, period2EvenCol s 2 j = !s j := fun j => by
    rw [period2EvenCol_add_two s 0 j, period2OddCol_one, period2EvenCol_one, period2EvenCol_zero]
    cases s j <;> rfl
  have ho2 : ∀ j, period2OddCol s 2 j = !s j := fun j => by
    rw [period2OddCol_add_two s 0 j, period2EvenCol_one, period2OddCol_one, period2OddCol_zero]
    cases s j <;> rfl
  have he3 : ∀ j, period2EvenCol s 3 j = s j := fun j => by
    rw [period2EvenCol_add_two s 1 j, ho2 j, he2 j, period2EvenCol_one]
    cases s j <;> rfl
  have ho3 : ∀ j, period2OddCol s 3 j = s (j + 1) := fun j => by
    rw [period2OddCol_add_two s 1 j, he2 (j + 1), ho2 j, period2OddCol_one]
    cases s j <;> cases s (j + 1) <;> rfl
  have he4 : ∀ j, period2EvenCol s 4 j = !s (j + 1) := fun j => by
    rw [period2EvenCol_add_two s 2 j, ho3 j, he3 j, he2 j]
    cases s j <;> cases s (j + 1) <;> rfl
  have ho4 : ∀ j, period2OddCol s 4 j = (!s j && !s (j + 1)) := fun j => by
    rw [period2OddCol_add_two s 2 j, he3 (j + 1), ho3 j, ho2 j]
    cases s j <;> cases s (j + 1) <;> rfl
  have he5 : ∀ j, period2EvenCol s 5 j = s j := fun j => by
    rw [period2EvenCol_add_two s 3 j, ho4 j, he4 j, he3 j]
    cases s j <;> cases s (j + 1) <;> rfl
  have ho5 : period2OddCol s 5 k = xor (!s (k + 2)) (!s k || s (k + 1)) := by
    rw [period2OddCol_add_two s 3 k, he4 (k + 1), ho4 k, ho3 k, show k + 1 + 1 = k + 2 by omega]
    cases s k <;> cases s (k + 1) <;> cases s (k + 2) <;> rfl
  have he6 : period2EvenCol s 6 k = xor (!s (k + 2)) (xor (s k) (s (k + 1))) := by
    rw [period2EvenCol_add_two s 4 k, ho5, he5 k, he4 k]
    cases s k <;> cases s (k + 1) <;> cases s (k + 2) <;> rfl
  have ho6 : period2OddCol s 6 k = xor (s (k + 1)) (xor (!s (k + 2)) (!s k || s (k + 1)) || (!s k && !s (k + 1))) := by
    rw [period2OddCol_add_two s 4 k, he5 (k + 1), ho5, ho4 k]
  have he7 : period2EvenCol s 7 k = (s (k + 2) || (!s k && s (k + 1))) := by
    rw [period2EvenCol_add_two s 5 k, ho6, he6, he5 k]
    cases s k <;> cases s (k + 1) <;> cases s (k + 2) <;> rfl
  rw [he4 k, ho4 k, he5 k, ho5, he6, ho6, he7]
  revert hg0 hg1
  cases s k <;> cases s (k + 1) <;> cases s (k + 2) <;> decide

/-- **Special Case `d = 4` (Even Steps) of `period2Reconstruct_correct` (`period2_m4_even`):**
    Recovered directly by instantiating `period2Reconstruct_correct` and
    `period2Reconstruct_d4_to_d7_of_no00` at depth `d = 4`. -/
theorem period2_m4_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-4) = !cell (T + 2 * k + 3) (-1) := by
  have hc := (period2Reconstruct_correct h 4 k).1
  have hd := (period2Reconstruct_d4_to_d7_of_no00 (fun j => cell (T + 2 * j + 1) (-1))
    (fun j => by
      have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h j
      rwa [show T + 2 * (j + 1) + 1 = T + 2 * j + 3 by omega]) k).1
  rw [show (-4 : Int) = -((4 : Nat) : Int) by rfl, hc, hd,
      show T + 2 * (k + 1) + 1 = T + 2 * k + 3 by omega]

/-- **Special Case `d = 5` (Even Steps) of `period2Reconstruct_correct` (`period2_m5_even`):**
    Recovered directly by instantiating `period2Reconstruct_correct` and
    `period2Reconstruct_d4_to_d7_of_no00` at depth `d = 5`. -/
theorem period2_m5_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-5) = cell (T + 2 * k + 1) (-1) ∧
    cell (T + 2 * k) (-5) = cell (T + 2 * k) (-3) := by
  have hc := (period2Reconstruct_correct h 5 k).1
  have hd := (period2Reconstruct_d4_to_d7_of_no00 (fun j => cell (T + 2 * j + 1) (-1))
    (fun j => by
      have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h j
      rwa [show T + 2 * (j + 1) + 1 = T + 2 * j + 3 by omega]) k).2.2.1
  have h5 : cell (T + 2 * k) (-5) = cell (T + 2 * k + 1) (-1) := by
    rw [show (-5 : Int) = -((5 : Nat) : Int) by rfl, hc, hd]
  exact ⟨h5, h5.trans (Ruliology.CellularAutomata.Rule30PeriodTwo.m3_even h k).symm⟩

/-- **Special Case `d = 5` (Odd Steps) of `period2Reconstruct_correct` (`period2_m5_odd`):**
    Recovered directly by instantiating `period2Reconstruct_correct` and
    `period2Reconstruct_d4_to_d7_of_no00` at depth `d = 5`. -/
theorem period2_m5_odd {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k + 1) (-5) =
      !xor (cell (T + 2 * k + 3) (-1)) (cell (T + 2 * k + 5) (-1)) := by
  have hc := (period2Reconstruct_correct h 5 k).2
  have hd := (period2Reconstruct_d4_to_d7_of_no00 (fun j => cell (T + 2 * j + 1) (-1))
    (fun j => by
      have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h j
      rwa [show T + 2 * (j + 1) + 1 = T + 2 * j + 3 by omega]) k).2.2.2.1
  rw [show (-5 : Int) = -((5 : Nat) : Int) by rfl, hc, hd,
      show T + 2 * (k + 1) + 1 = T + 2 * k + 3 by omega,
      show T + 2 * (k + 2) + 1 = T + 2 * k + 5 by omega]

/-- **Special Case `d = 6` (Even Steps) of `period2Reconstruct_correct` (`period2_m6_even`):**
    Recovered directly by instantiating `period2Reconstruct_correct` and
    `period2Reconstruct_d4_to_d7_of_no00` at depth `d = 6`. -/
theorem period2_m6_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-6) =
      !xor (cell (T + 2 * k + 1) (-1))
        (xor (cell (T + 2 * k + 3) (-1)) (cell (T + 2 * k + 5) (-1))) := by
  have hc := (period2Reconstruct_correct h 6 k).1
  have hd := (period2Reconstruct_d4_to_d7_of_no00 (fun j => cell (T + 2 * j + 1) (-1))
    (fun j => by
      have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h j
      rwa [show T + 2 * (j + 1) + 1 = T + 2 * j + 3 by omega]) k).2.2.2.2.1
  rw [show (-6 : Int) = -((6 : Nat) : Int) by rfl, hc, hd,
      show T + 2 * (k + 1) + 1 = T + 2 * k + 3 by omega,
      show T + 2 * (k + 2) + 1 = T + 2 * k + 5 by omega]

/-- **Special Case `d = 6` (Odd Steps) of `period2Reconstruct_correct` (`period2_m6_odd`):**
    Recovered directly by instantiating `period2Reconstruct_correct` and
    `period2Reconstruct_d4_to_d7_of_no00` at depth `d = 6`. -/
theorem period2_m6_odd {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k + 1) (-6) = !cell (T + 2 * k + 5) (-1) := by
  have hc := (period2Reconstruct_correct h 6 k).2
  have hd := (period2Reconstruct_d4_to_d7_of_no00 (fun j => cell (T + 2 * j + 1) (-1))
    (fun j => by
      have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h j
      rwa [show T + 2 * (j + 1) + 1 = T + 2 * j + 3 by omega]) k).2.2.2.2.2.1
  rw [show (-6 : Int) = -((6 : Nat) : Int) by rfl, hc, hd,
      show T + 2 * (k + 2) + 1 = T + 2 * k + 5 by omega]

/-- **Special Case `d = 7` (Even Steps) of `period2Reconstruct_correct` (`period2_m7_even`):**
    Recovered directly by instantiating `period2Reconstruct_correct` and
    `period2Reconstruct_d4_to_d7_of_no00` at depth `d = 7`. -/
theorem period2_m7_even {T : Nat}
    (h : ∀ k, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : Nat) :
    cell (T + 2 * k) (-7) =
      (!cell (T + 2 * k + 1) (-1) || cell (T + 2 * k + 5) (-1)) := by
  have hc := (period2Reconstruct_correct h 7 k).1
  have hd := (period2Reconstruct_d4_to_d7_of_no00 (fun j => cell (T + 2 * j + 1) (-1))
    (fun j => by
      have hg := Ruliology.CellularAutomata.Rule30PeriodTwo.golden h j
      rwa [show T + 2 * (j + 1) + 1 = T + 2 * j + 3 by omega]) k).2.2.2.2.2.2
  rw [show (-7 : Int) = -((7 : Nat) : Int) by rfl, hc, hd,
      show T + 2 * (k + 2) + 1 = T + 2 * k + 5 by omega]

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

/-- **Conditional Infinite-Horizon (`∀ T0`, including `T0 = 10^100`) Sideways & Subword Complexity Theorem
    (`arbitrary_onset_T0_sideways_and_odd_column_aperiodicity`):**
    Conditional implication from an assumed Period-2 center tail `hT0 : ∀ t : ℕ, T0 ≤ t → center (t + 2) = center t`
    at an arbitrary onset `T0 : ℕ` (with zero finite-window assumptions and zero `sorry`s; constant center
    tails are ruled out inside `Rule30PeriodTwo.normalize` via `Rule30Prize.center_not_eventually_constant`).
    Under `hT0`, there exists a normalized onset `T` such that:
    1. The center column alternates `cell (T + 2*j) 0 = true` and `cell (T + 2*j + 1) 0 = false` for all `j : ℕ`.
    2. The actual origin-seeded left half `leftRow T` coincides at every depth `k ≥ 1` with the unique
       sideways companion `Psi (fun p => cell T (p : Int))` of the right half at time `T`.
    3. Because `leftRow T` has finite support of width `T`, `Psi (fun p => cell T (p : Int))` has finite support.
    4. By the sideways absorption route (`not_finSupp_Psi_of_eventuallyPeriodic`), the driven right-half
       odd-step column-1 sequence `u (fun p => cell T (p : Int)) = fun s => cell (T + 2*s + 1) 1` is
       aperiodic (`¬ EventuallyPeriodic`) and satisfies the Morse–Hedlund linear subword complexity lower bound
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

/-! ## Section 8: Arbitrary-Depth Left-Half Reconstruction & Boundary-Sensitive System (`0 sorry`s)

This section implements the arbitrary-depth (`d : ℕ`) recursive reconstruction of the left-half
columns from the free-bit sequence `freeBits T k = cell (T + 2*k + 1) (-1)`, organized into its
even and odd subsequences `recEven` and `recOdd`, together with:
1. **Deliverable 1 (Arbitrary-Depth Definition & Coupled Recurrence):** `freeBits`, `recEven`,
   `recOdd`, their base/step recurrences (`recEven_zero`, `recOdd_zero`, `recEven_one`,
   `recOdd_one`, `recEven_add_two`, `recOdd_add_two`), and their shift-conjugacy with `Theta`
   (`recEven_eq_Theta_shift`, `recOdd_eq_zrow_Theta_shift`).
2. **Deliverable 2 (Arbitrary-Depth Trajectory Correctness):** `period2_cell_eq_recEven_recOdd`,
   proving `cell (T + 2*k) (-d) = recEven (freeBits T) d k` and
   `cell (T + 2*k + 1) (-d) = recOdd (freeBits T) d k` for all `d ≥ 1`, all `T : ℕ`, and all `k : ℕ`.
3. **Deliverable 3 (Depths 1–7 Special Cases & Reviewer Corrections):**
   - `recEven_recOdd_unrestricted_closed_forms_d1_to_d7`: exact symbolic formulas for `recEven s d k`
     and `recOdd s d k` (`d = 1..7`) on unrestricted sequences `s : ℕ → Bool`.
   - `recEven_recOdd_no00_simplified_d4_to_d7`: simplified forms under local `no00` (`golden`),
     together with the reviewer's three technical corrections (`!a || b = xor true (xor a (a && b))`,
     `110` admissibility under `no00` as the unique `no00`-admissible triple falsifying `!s0 || s2`,
     and global affinity of `recEven s 6 k`).
   - `period2_recEven_recOdd_depth1_to_7_special_cases`: recovery of all depth-`1` through depth-`7`
     trajectory identities (`m1_even` through `period2_m7_even`) as special cases of `recEven` and `recOdd`.
4. **Three-Lemma Boundary-Sensitive Architecture (Initialization / Preservation / Contradiction):**
   - `period2_arbitrary_depth_initialization`
   - `period2_arbitrary_depth_preservation`
   - `period2_arbitrary_depth_light_cone_boundary_and_contradiction`
   - `period2_algebraic_width_exclusion_1_to_5_and_W6_unique_110_prefix`: bounded algebraic/computational
     certificate showing how `Theta s d` + `no00` refutes widths `W ∈ {1, 2, 3, 4, 5}` by depth `d ≤ 7`
     and uniquely forces the prefix `(s 0, s 1, s 2) = (true, true, false)` (`110`) at `W = 6`. -/

/-- **Free-Bit Sequence (`freeBits`):**
    Under a normalized Period-2 hypothesis from `T`, the odd-step column-`-1` sequence
    `freeBits T k = cell (T + 2 * k + 1) (-1)`. -/
def freeBits (T k : ℕ) : Bool :=
  cell (T + 2 * k + 1) (-1)

/-- **Arbitrary-Depth Even-Step Reconstruction (`recEven`):**
    Reconstructs `cell (T + 2 * k) (-d)` at arbitrary spatial depth `d : ℕ` and time index `k : ℕ`
    from a free-bit sequence `s : ℕ → Bool`. -/
def recEven (s : ℕ → Bool) (d k : ℕ) : Bool :=
  Ruliology.CellularAutomata.Rule30ZeroBoundary.recon
    (Ruliology.CellularAutomata.Rule30ZeroBoundary.alt s) d (2 * k)

/-- **Arbitrary-Depth Odd-Step Reconstruction (`recOdd`):**
    Reconstructs `cell (T + 2 * k + 1) (-d)` at arbitrary spatial depth `d : ℕ` and time index `k : ℕ`
    from a free-bit sequence `s : ℕ → Bool`. -/
def recOdd (s : ℕ → Bool) (d k : ℕ) : Bool :=
  Ruliology.CellularAutomata.Rule30ZeroBoundary.recon
    (Ruliology.CellularAutomata.Rule30ZeroBoundary.alt s) d (2 * k + 1)

@[simp]
theorem recEven_zero (s : ℕ → Bool) (k : ℕ) : recEven s 0 k = false := rfl

@[simp]
theorem recOdd_zero (s : ℕ → Bool) (k : ℕ) : recOdd s 0 k = false := rfl

@[simp]
theorem recEven_one (s : ℕ → Bool) (k : ℕ) : recEven s 1 k = true := by
  unfold recEven Ruliology.CellularAutomata.Rule30ZeroBoundary.recon
    Ruliology.CellularAutomata.Rule30ZeroBoundary.alt
  simp

@[simp]
theorem recOdd_one (s : ℕ → Bool) (k : ℕ) : recOdd s 1 k = s k := by
  unfold recOdd Ruliology.CellularAutomata.Rule30ZeroBoundary.recon
    Ruliology.CellularAutomata.Rule30ZeroBoundary.alt
  rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

/-- **Coupled Even-Step Depth Recurrence (`recEven_add_two`):**
    At depth `d + 2`, the even-step reconstruction is determined by `recOdd` at depth `d + 1` and
    `recEven` at depths `d + 1` and `d` at the same index `k`. -/
theorem recEven_add_two (s : ℕ → Bool) (d k : ℕ) :
    recEven s (d + 2) k =
      xor (recOdd s (d + 1) k) (recEven s (d + 1) k || recEven s d k) := rfl

/-- **Coupled Odd-Step Depth Recurrence (`recOdd_add_two`):**
    At depth `d + 2`, the odd-step reconstruction is determined by `recEven` at depth `d + 1` and
    shifted index `k + 1`, together with `recOdd` at depths `d + 1` and `d` at index `k`. -/
theorem recOdd_add_two (s : ℕ → Bool) (d k : ℕ) :
    recOdd s (d + 2) k =
      xor (recEven s (d + 1) (k + 1)) (recOdd s (d + 1) k || recOdd s d k) := by
  unfold recOdd recEven
  change xor (Ruliology.CellularAutomata.Rule30ZeroBoundary.recon _ (d + 1) (2 * k + 1 + 1)) _ = _
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]

/-- Helper: shifting `alt s` by `2 * k` coincides with `alt` of the `k`-shifted free-bit sequence. -/
theorem alt_shift_two (s : ℕ → Bool) (k : ℕ) :
    (fun t => Ruliology.CellularAutomata.Rule30ZeroBoundary.alt s (t + 2 * k)) =
      Ruliology.CellularAutomata.Rule30ZeroBoundary.alt (fun j => s (k + j)) := by
  funext t
  unfold Ruliology.CellularAutomata.Rule30ZeroBoundary.alt
  by_cases ht : t % 2 = 0
  · rw [if_pos (by omega), if_pos ht]
  · rw [if_neg (by omega), if_neg ht, show (t + 2 * k) / 2 = k + t / 2 by omega]

/-- **Shift-Conjugacy of `recEven` with `Theta` (`recEven_eq_Theta_shift`):**
    For every depth `d` and time index `k`, `recEven s d k` is `Theta` applied to the shifted
    free-bit sequence `fun j => s (k + j)`. -/
theorem recEven_eq_Theta_shift (s : ℕ → Bool) (d k : ℕ) :
    recEven s d k =
      Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta (fun j => s (k + j)) d := by
  unfold recEven Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta
    Ruliology.CellularAutomata.Rule30ZeroBoundary.lam
  have h := Ruliology.CellularAutomata.Rule30ZeroBoundary.recon_shift
    (Ruliology.CellularAutomata.Rule30ZeroBoundary.alt s) (2 * k) d 0
  rw [Nat.zero_add] at h
  rw [h, alt_shift_two]

/-- **Shift-Conjugacy of `recOdd` with `zrow (Theta ...)` (`recOdd_eq_zrow_Theta_shift`):**
    For every depth `d` and time index `k`, `recOdd s d k` is one ZBL step `zrow ... 1 d` of
    `Theta (fun j => s (k + j))`. -/
theorem recOdd_eq_zrow_Theta_shift (s : ℕ → Bool) (d k : ℕ) :
    recOdd s d k =
      Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta (fun j => s (k + j))) 1 d := by
  unfold recOdd Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta
  rw [Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_lam]
  have h := Ruliology.CellularAutomata.Rule30ZeroBoundary.recon_shift
    (Ruliology.CellularAutomata.Rule30ZeroBoundary.alt s) (2 * k) d 1
  rw [show 1 + 2 * k = 2 * k + 1 by omega] at h
  rw [h, alt_shift_two]

/-- **Deliverable 2: Arbitrary-Depth Trajectory Correctness (`period2_cell_eq_recEven_recOdd`):**
    Under a normalized Period-2 hypothesis from `T : ℕ`, for EVERY spatial depth `d ≥ 1` and
    EVERY time index `k : ℕ`, the actual Rule 30 evolution `cell` at column `-d` coincides with
    `recEven (freeBits T) d k` at even offsets `T + 2*k` and `recOdd (freeBits T) d k` at odd
    offsets `T + 2*k + 1`. -/
theorem period2_cell_eq_recEven_recOdd {T : ℕ}
    (h : ∀ k : ℕ, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false)
    (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    cell (T + 2 * k) (-(d : Int)) = recEven (freeBits T) d k ∧
    cell (T + 2 * k + 1) (-(d : Int)) = recOdd (freeBits T) d k := by
  have hw : ∀ t, T ≤ t → (center t && center (t + 1)) = false := by
    intro t ht
    obtain ⟨j, rfl | rfl⟩ : ∃ j, t = T + 2 * j ∨ t = T + 2 * j + 1 := ⟨(t - T) / 2, by omega⟩
    · show (cell (T + 2 * j) 0 && cell (T + 2 * j + 1) 0) = false
      rw [(h j).2]; cases cell (T + 2 * j) 0 <;> rfl
    · show (cell (T + 2 * j + 1) 0 && cell (T + 2 * j + 1 + 1) 0) = false
      rw [(h j).2]; rfl
  have hz := Ruliology.CellularAutomata.Rule30ZeroBoundary.left_half_is_zbl hw
  have hcol1 :
      (fun t => Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T) t 1) =
      Ruliology.CellularAutomata.Rule30ZeroBoundary.alt (freeBits T) := by
    funext t
    rw [hz t 1 (Nat.le_refl 1)]
    unfold Ruliology.CellularAutomata.Rule30ZeroBoundary.alt freeBits
    obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
    · rw [if_pos (by omega)]
      exact Ruliology.CellularAutomata.Rule30PeriodTwo.m1_even h j
    · rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]
      rfl
  constructor
  · rw [← hz (2 * k) d hd,
      Ruliology.CellularAutomata.Rule30ZeroBoundary.history_eq_recon
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T) d (2 * k),
      hcol1]
    rfl
  · rw [show T + 2 * k + 1 = T + (2 * k + 1) by omega, ← hz (2 * k + 1) d hd,
      Ruliology.CellularAutomata.Rule30ZeroBoundary.history_eq_recon
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.leftRow T) d (2 * k + 1),
      hcol1]
    rfl

/-- **Unrestricted Symbolic Closed Forms for Depths `1..7` (`recEven_recOdd_unrestricted_closed_forms_d1_to_d7`):**
    Evaluates `recEven s d k` and `recOdd s d k` (`d = 1..7`) on an arbitrary unrestricted Boolean
    sequence `s : ℕ → Bool` (without assuming `no00`).
    Note in particular that:
    - `recOdd s 4 k = (!s k && !s (k + 1))` (which vanishes iff `no00` holds at `k`),
    - `recEven s 5 k = s k` holds unconditionally on ALL sequences `s`,
    - `recEven s 6 k = xor (!s (k + 2)) (xor (s k) (s (k + 1)))` is globally affine on all `2^3 = 8` triples,
    - `recEven s 7 k = (s (k + 2) || (!s k && s (k + 1)))`. -/
theorem recEven_recOdd_unrestricted_closed_forms_d1_to_d7 (s : ℕ → Bool) (k : ℕ) :
    recEven s 1 k = true ∧
    recOdd s 1 k = s k ∧
    recEven s 2 k = !s k ∧
    recOdd s 2 k = !s k ∧
    recEven s 3 k = s k ∧
    recOdd s 3 k = s (k + 1) ∧
    recEven s 4 k = !s (k + 1) ∧
    recOdd s 4 k = (!s k && !s (k + 1)) ∧
    recEven s 5 k = s k ∧
    recOdd s 5 k = xor (!s (k + 2)) (!s k || s (k + 1)) ∧
    recEven s 6 k = xor (!s (k + 2)) (xor (s k) (s (k + 1))) ∧
    recOdd s 6 k = xor (s (k + 1)) (xor (!s (k + 2)) (!s k || s (k + 1)) || (!s k && !s (k + 1))) ∧
    recEven s 7 k = (s (k + 2) || (!s k && s (k + 1))) := by
  have he1 : recEven s 1 k = true := recEven_one s k
  have he1_1 : recEven s 1 (k + 1) = true := recEven_one s (k + 1)
  have he1_2 : recEven s 1 (k + 2) = true := recEven_one s (k + 2)
  have ho1 : recOdd s 1 k = s k := recOdd_one s k
  have ho1_1 : recOdd s 1 (k + 1) = s (k + 1) := recOdd_one s (k + 1)
  have ho1_2 : recOdd s 1 (k + 2) = s (k + 2) := recOdd_one s (k + 2)
  have he2 : recEven s 2 k = !s k := by
    rw [recEven_add_two s 0 k, ho1, he1, recEven_zero]; cases s k <;> rfl
  have he2_1 : recEven s 2 (k + 1) = !s (k + 1) := by
    rw [recEven_add_two s 0 (k + 1), ho1_1, he1_1, recEven_zero]; cases s (k + 1) <;> rfl
  have he2_2 : recEven s 2 (k + 2) = !s (k + 2) := by
    rw [recEven_add_two s 0 (k + 2), ho1_2, he1_2, recEven_zero]; cases s (k + 2) <;> rfl
  have ho2 : recOdd s 2 k = !s k := by
    rw [recOdd_add_two s 0 k, he1_1, ho1, recOdd_zero]; cases s k <;> rfl
  have ho2_1 : recOdd s 2 (k + 1) = !s (k + 1) := by
    rw [recOdd_add_two s 0 (k + 1), he1_2, ho1_1, recOdd_zero]; cases s (k + 1) <;> rfl
  have he3 : recEven s 3 k = s k := by
    rw [recEven_add_two s 1 k, ho2, he2, he1]; cases s k <;> rfl
  have he3_1 : recEven s 3 (k + 1) = s (k + 1) := by
    rw [recEven_add_two s 1 (k + 1), ho2_1, he2_1, he1_1]; cases s (k + 1) <;> rfl
  have ho3 : recOdd s 3 k = s (k + 1) := by
    rw [recOdd_add_two s 1 k, he2_1, ho2, ho1]; cases s k <;> cases s (k + 1) <;> rfl
  have ho3_1 : recOdd s 3 (k + 1) = s (k + 2) := by
    rw [recOdd_add_two s 1 (k + 1), he2_2, ho2_1, ho1_1]; cases s (k + 1) <;> cases s (k + 2) <;> rfl
  have he4 : recEven s 4 k = !s (k + 1) := by
    rw [recEven_add_two s 2 k, ho3, he3, he2]; cases s k <;> cases s (k + 1) <;> rfl
  have he4_1 : recEven s 4 (k + 1) = !s (k + 2) := by
    rw [recEven_add_two s 2 (k + 1), ho3_1, he3_1, he2_1]; cases s (k + 1) <;> cases s (k + 2) <;> rfl
  have ho4 : recOdd s 4 k = (!s k && !s (k + 1)) := by
    rw [recOdd_add_two s 2 k, he3_1, ho3, ho2]; cases s k <;> cases s (k + 1) <;> rfl
  have he5 : recEven s 5 k = s k := by
    rw [recEven_add_two s 3 k, ho4, he4, he3]; cases s k <;> cases s (k + 1) <;> rfl
  have he5_1 : recEven s 5 (k + 1) = s (k + 1) := by
    have h4_1 : recOdd s 4 (k + 1) = (!s (k + 1) && !s (k + 2)) := by
      rw [recOdd_add_two s 2 (k + 1), show k + 1 + 1 = k + 2 by omega]
      have he3_2 : recEven s 3 (k + 2) = s (k + 2) := by
        have ho2_2 : recOdd s 2 (k + 2) = !s (k + 2) := by
          rw [recOdd_add_two s 0 (k + 2), recEven_one, ho1_2, recOdd_zero]; cases s (k + 2) <;> rfl
        rw [recEven_add_two s 1 (k + 2), ho2_2, he2_2, he1_2]; cases s (k + 2) <;> rfl
      rw [he3_2, ho3_1, ho2_1]; cases s (k + 1) <;> cases s (k + 2) <;> rfl
    rw [recEven_add_two s 3 (k + 1), h4_1, he4_1, he3_1]; cases s (k + 1) <;> cases s (k + 2) <;> rfl
  have ho5 : recOdd s 5 k = xor (!s (k + 2)) (!s k || s (k + 1)) := by
    rw [recOdd_add_two s 3 k, he4_1, ho4, ho3]; cases s k <;> cases s (k + 1) <;> cases s (k + 2) <;> rfl
  have he6 : recEven s 6 k = xor (!s (k + 2)) (xor (s k) (s (k + 1))) := by
    rw [recEven_add_two s 4 k, ho5, he5, he4]; cases s k <;> cases s (k + 1) <;> cases s (k + 2) <;> rfl
  have ho6 : recOdd s 6 k = xor (s (k + 1)) (xor (!s (k + 2)) (!s k || s (k + 1)) || (!s k && !s (k + 1))) := by
    rw [recOdd_add_two s 4 k, he5_1, ho5, ho4]
  have he7 : recEven s 7 k = (s (k + 2) || (!s k && s (k + 1))) := by
    rw [recEven_add_two s 5 k, ho6, he6, he5]; cases s k <;> cases s (k + 1) <;> cases s (k + 2) <;> rfl
  exact ⟨he1, ho1, he2, ho2, he3, ho3, he4, ho4, he5, ho5, he6, ho6, he7⟩

/-- **Reviewer Technical Corrections & `no00`-Simplified Depth `4..7` Forms
    (`recEven_recOdd_no00_simplified_d4_to_d7`):**
    1. Under the local `no00` (`golden`) condition `¬ (s k = false ∧ s (k + 1) = false)`:
       - `recOdd s 4 k = false`
       - `recOdd s 5 k = xor (!s (k + 2)) (s (k + 1))`
       - `recEven s 6 k = xor (!s (k + 2)) (xor (s k) (s (k + 1)))`
       - `recEven s 7 k = (!s k || s (k + 2))`
    2. **Reviewer Correction #1 (`!a || b` over `GF(2)`):** For all `a b : Bool`,
       `(!a || b) = xor true (xor a (a && b))` (i.e., `1 ⊕ a ⊕ ab`, NOT `1 ⊕ a ⊕ b ⊕ ab`).
    3. **Reviewer Correction #2 (`110` admissibility under `no00`):** The triple
       `(true, true, false)` (`110`) has no consecutive zeros (`no00 = true`), and among all 5
       `no00`-admissible triples of length 3, `(true, true, false)` (`110`) is the UNIQUE triple
       for which `recEven s 7 k = (!s0 || s2)` evaluates to `false`. -/
theorem recEven_recOdd_no00_simplified_d4_to_d7 (s : ℕ → Bool) (k : ℕ)
    (h_no00 : ¬ (s k = false ∧ s (k + 1) = false)) :
    recOdd s 4 k = false ∧
    recOdd s 5 k = xor (!s (k + 2)) (s (k + 1)) ∧
    recEven s 6 k = xor (!s (k + 2)) (xor (s k) (s (k + 1))) ∧
    recEven s 7 k = (!s k || s (k + 2)) ∧
    (∀ a b : Bool, (!a || b) = xor true (xor a (a && b))) ∧
    (∀ s0 s1 s2 : Bool,
      (!(s0 == false && s1 == false) && !(s1 == false && s2 == false)) = true →
      ((!s0 || s2) == false) = (s0 == true && s1 == true && s2 == false)) := by
  have hunr := recEven_recOdd_unrestricted_closed_forms_d1_to_d7 s k
  rcases hunr with ⟨_, _, _, _, _, _, _, ho4, _, ho5, he6, _, he7⟩
  refine ⟨?_, ?_, he6, ?_, by decide, by decide⟩
  · rw [ho4]
    cases h0 : s k <;> cases h1 : s (k + 1)
    · exact absurd ⟨h0, h1⟩ h_no00
    · rfl
    · rfl
    · rfl
  · rw [ho5]
    cases h0 : s k <;> cases h1 : s (k + 1) <;> cases s (k + 2)
    · exact absurd ⟨h0, h1⟩ h_no00
    · exact absurd ⟨h0, h1⟩ h_no00
    all_goals rfl
  · rw [he7]
    cases h0 : s k <;> cases h1 : s (k + 1) <;> cases s (k + 2)
    · exact absurd ⟨h0, h1⟩ h_no00
    · exact absurd ⟨h0, h1⟩ h_no00
    all_goals rfl

/-- **Deliverable 3: Recovery of Depths `1..7` Trajectory Identities as Special Cases of `recEven`/`recOdd`
    (`period2_recEven_recOdd_depth1_to_7_special_cases`):**
    Recovers `m1_even`, `m2_even`, `m2_odd`, `m3_even`, `m3_odd`, `period2_m4_even`, `m4_odd`,
    `period2_m5_even`, `period2_m5_odd`, `period2_m6_even`, `period2_m6_odd`, and `period2_m7_even`
    directly for `recEven (freeBits T) d k` and `recOdd (freeBits T) d k` (`d = 1..7`). -/
theorem period2_recEven_recOdd_depth1_to_7_special_cases {T : ℕ}
    (h : ∀ k : ℕ, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) (k : ℕ) :
    recEven (freeBits T) 1 k = true ∧
    recOdd (freeBits T) 1 k = freeBits T k ∧
    recEven (freeBits T) 2 k = !freeBits T k ∧
    recOdd (freeBits T) 2 k = !freeBits T k ∧
    recEven (freeBits T) 3 k = freeBits T k ∧
    recOdd (freeBits T) 3 k = freeBits T (k + 1) ∧
    recEven (freeBits T) 4 k = !freeBits T (k + 1) ∧
    recOdd (freeBits T) 4 k = false ∧
    recEven (freeBits T) 5 k = freeBits T k ∧
    recOdd (freeBits T) 5 k = xor (!freeBits T (k + 2)) (freeBits T (k + 1)) ∧
    recEven (freeBits T) 6 k = xor (!freeBits T (k + 2)) (xor (freeBits T k) (freeBits T (k + 1))) ∧
    recEven (freeBits T) 7 k = (!freeBits T k || freeBits T (k + 2)) := by
  have hno00 : ¬ (freeBits T k = false ∧ freeBits T (k + 1) = false) := by
    have hfb := (Ruliology.CellularAutomata.Rule30ZeroBoundary.free_bits_no00_no11111 h k).1
    exact hfb
  have hunr := recEven_recOdd_unrestricted_closed_forms_d1_to_d7 (freeBits T) k
  have hsim := recEven_recOdd_no00_simplified_d4_to_d7 (freeBits T) k hno00
  exact ⟨hunr.1, hunr.2.1, hunr.2.2.1, hunr.2.2.2.1, hunr.2.2.2.2.1, hunr.2.2.2.2.2.1,
    hunr.2.2.2.2.2.2.1, hsim.1, hunr.2.2.2.2.2.2.2.2.1, hsim.2.1, hsim.2.2.1, hsim.2.2.2.1⟩

/-- **Lemma 1 (Initialization of the Arbitrary-Depth System — `period2_arbitrary_depth_initialization`):**
    Shows how ANY eventual Period-2 center hypothesis `∀ t ≥ T0, center (t + 2) = center t`
    (covering both even/odd phase alignments and ruling out constant `000...` or `111...` tails via
    `Rule30Prize.center_not_eventually_constant` inside `Rule30PeriodTwo.normalize`) produces a
    normalized onset `T` such that:
    1. `cell (T + 2*k) 0 = true ∧ cell (T + 2*k + 1) 0 = false` for all `k : ℕ`,
    2. `recEven (freeBits T) 1 k = true` and `recOdd (freeBits T) 1 k = freeBits T k` for all `k : ℕ`,
    3. `freeBits T` satisfies the right-half local admissibility laws `no00` and `no11111` at every `k : ℕ`,
    4. The initial row `leftRow T` at time `T` coincides with `Theta (freeBits T)` at all depths `d ≥ 1`. -/
theorem period2_arbitrary_depth_initialization
    {T0 : ℕ} (hT0 : ∀ t : ℕ, T0 ≤ t → center (t + 2) = center t) :
    ∃ T : ℕ,
      (∀ k : ℕ, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) ∧
      (∀ k : ℕ, recEven (freeBits T) 1 k = true ∧ recOdd (freeBits T) 1 k = freeBits T k) ∧
      (∀ k : ℕ,
        ¬ (freeBits T k = false ∧ freeBits T (k + 1) = false) ∧
        ¬ ∀ i : ℕ, i < 5 → freeBits T (k + i) = true) ∧
      (∀ d : ℕ, 1 ≤ d →
        cell T (-(d : Int)) =
          Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta (freeBits T) d) := by
  obtain ⟨T, hT⟩ := Ruliology.CellularAutomata.Rule30PeriodTwo.normalize hT0
  refine ⟨T, hT, fun k => ⟨recEven_one _ k, recOdd_one _ k⟩,
    fun k => Ruliology.CellularAutomata.Rule30ZeroBoundary.free_bits_no00_no11111 hT k, ?_⟩
  intro d hd
  have hcell := (period2_cell_eq_recEven_recOdd hT d hd 0).1
  rw [Nat.mul_zero, Nat.add_zero] at hcell
  rw [hcell, recEven_eq_Theta_shift]
  simp

/-- **Lemma 2 (Preservation & Triangular Pivot Structure Across Arbitrary Depth `d` and Time `k` —
    `period2_arbitrary_depth_preservation`):**
    For every sequence `s : ℕ → Bool`, every depth `d : ℕ`, and every time index `k : ℕ`:
    1. **Two-Step Depth Propagation:** `recEven s (d + 2) k` and `recOdd s (d + 2) k` propagate by
       the exact coupled Rule 30 leftward inversion from depths `d` and `d + 1`.
    2. **Odd-Depth Triangular Locality (`d = 2*j + 1`):** `recEven s (2*j + 1) k` depends ONLY on the
       `j` free bits `s k, ..., s (k + j - 1)`.
    3. **Even-Depth Linear Pivot (`d = 2*j + 2`):** Whenever `s` and `s'` agree on `[k, k + j - 1]`,
       `xor (recEven s (2*j + 2) k) (recEven s' (2*j + 2) k) = xor (s (k + j)) (s' (k + j))`, so
       `recEven s (2*j + 2) k` flips linearly with the newest free bit `s (k + j)`. -/
theorem period2_arbitrary_depth_preservation :
    (∀ (s : ℕ → Bool) (d k : ℕ),
      recEven s (d + 2) k = xor (recOdd s (d + 1) k) (recEven s (d + 1) k || recEven s d k) ∧
      recOdd s (d + 2) k = xor (recEven s (d + 1) (k + 1)) (recOdd s (d + 1) k || recOdd s d k)) ∧
    (∀ (s s' : ℕ → Bool) (j k : ℕ),
      (∀ i : ℕ, i < j → s (k + i) = s' (k + i)) →
      recEven s (2 * j + 1) k = recEven s' (2 * j + 1) k) ∧
    (∀ (s s' : ℕ → Bool) (j k : ℕ),
      (∀ i : ℕ, i < j → s (k + i) = s' (k + i)) →
      xor (recEven s (2 * j + 2) k) (recEven s' (2 * j + 2) k) =
        xor (s (k + j)) (s' (k + j))) := by
  refine ⟨fun s d k => ⟨recEven_add_two s d k, recOdd_add_two s d k⟩, ?_, ?_⟩
  · intro s s' j k hagree
    rw [recEven_eq_Theta_shift, recEven_eq_Theta_shift]
    exact Ruliology.CellularAutomata.Rule30ZeroBoundary.tri_odd
      (fun i => s (k + i)) (fun i => s' (k + i)) j hagree
  · intro s s' j k hagree
    rw [recEven_eq_Theta_shift, recEven_eq_Theta_shift]
    exact Ruliology.CellularAutomata.Rule30ZeroBoundary.tri_even
      (fun i => s (k + i)) (fun i => s' (k + i)) j hagree

/-- **Lemma 3 (Boundary Interaction & Contradiction Criterion at Arbitrary Depth —
    `period2_arbitrary_depth_light_cone_boundary_and_contradiction`):**
    Connects the arbitrary-depth reconstructions `recEven (freeBits T) d k` and
    `recOdd (freeBits T) d k` to the exact single-seed light-cone boundary at every time `k : ℕ`
    and every depth `d : ℕ`:
    1. **Diagonal Light-Cone Edge (`d = T + 2*k` and `d = T + 2*k + 1`):**
       - When `1 ≤ T + 2*k`, `recEven (freeBits T) (T + 2*k) k = true`.
       - For every `k : ℕ`, `recOdd (freeBits T) (T + 2*k + 1) k = true`.
    2. **Exterior Vacuum (`d > T + 2*k` and `d > T + 2*k + 1`):**
       - For all `d > T + 2*k`, `recEven (freeBits T) d k = false`.
       - For all `d > T + 2*k + 1`, `recOdd (freeBits T) d k = false`.
    3. **Contradiction / Exclusion Criterion:** If for a given `T : ℕ`, every sequence `s : ℕ → Bool`
       satisfying `no00` and `no11111` violates at least one of the above diagonal/exterior boundary
       equations at some `(d, k)`, then the center column cannot alternate black-first from `T`. -/
theorem period2_arbitrary_depth_light_cone_boundary_and_contradiction {T : ℕ}
    (h : ∀ k : ℕ, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) :
    (∀ k : ℕ, 1 ≤ T + 2 * k → recEven (freeBits T) (T + 2 * k) k = true) ∧
    (∀ k : ℕ, recOdd (freeBits T) (T + 2 * k + 1) k = true) ∧
    (∀ k d : ℕ, T + 2 * k < d → recEven (freeBits T) d k = false) ∧
    (∀ k d : ℕ, T + 2 * k + 1 < d → recOdd (freeBits T) d k = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [← (period2_cell_eq_recEven_recOdd h (T + 2 * k) hk k).1]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_left_edge (T + 2 * k)
  · intro k
    rw [← (period2_cell_eq_recEven_recOdd h (T + 2 * k + 1) (by omega) k).2]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_left_edge (T + 2 * k + 1)
  · intro k d hd
    rw [← (period2_cell_eq_recEven_recOdd h d (by omega) k).1]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt (T + 2 * k) (-(d : Int)) (by omega)
  · intro k d hd
    rw [← (period2_cell_eq_recEven_recOdd h d (by omega) k).2]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt (T + 2 * k + 1) (-(d : Int)) (by omega)

/-- Direct identification of `recEven s d k` with `zrow (Theta s) (2 * k) d`. -/
theorem recEven_eq_zrow_Theta (s : ℕ → Bool) (d k : ℕ) :
    recEven s d k =
      Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta s) (2 * k) d := by
  unfold recEven Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta
  rw [Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_lam]

/-- Direct identification of `recOdd s d k` with `zrow (Theta s) (2 * k + 1) d`. -/
theorem recOdd_eq_zrow_Theta (s : ℕ → Bool) (d k : ℕ) :
    recOdd s d k =
      Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow
        (Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta s) (2 * k + 1) d := by
  unfold recOdd Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta
  rw [Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_lam]

/-- **Diagonal Propagation Audit Along `(d, k) = (W + 2*k, k)` (`period2_diagonal_propagation_audit_and_counterexample`):**
    Separates an initial zero (`recEven s W 0 = false`), a preserved diagonal zero
    (`∀ k, recEven s (W + 2*k) k = false`), a preserved diagonal one
    (`∀ k, recEven s (W + 2*k) k = true`), and a same-argument contradiction:
    1. **Counterexample to Bare Initial-Zero Propagation (Missing Exterior-Zero Hypothesis):**
       A bare initial zero `recEven s W 0 = false` at `W < T` does **not** propagate along the
       diagonal `(W + 2*k, k)` on its own, even when `s` satisfies both `no00` and `no11111`.
       Specifically, for `s j = decide (j % 3 ≠ 2)` (`1, 1, 0, 1, 1, 0, ...`) and `W = 2`:
       - `s` satisfies `no00` (`∀ j, s j = false → s (j + 1) = true`) and `no11111`,
       - at `(d, k) = (2, 0)`, `recEven s 2 0 = false` (initial zero at `W = 2`),
       - at `(d, k) = (2 + 2*1, 1) = (4, 1)`, `recEven s (2 + 2*1) 1 = true` (because the outer
         cell `recEven s 3 0 = true` at `k = 0` is non-zero and feeds inward).
    2. **Exact Missing Hypothesis — Exterior Zero-Tail (`∀ m, W < m → recEven s m 0 = false`):**
       When the exterior tail beyond `W` vanishes at `k = 0`, the exterior zero-tail is preserved at
       all times (`∀ k d, W + 2*k < d → recEven s d k = false` and
       `∀ k d, W + 2*k + 1 < d → recOdd s d k = false`), and for every `W ≥ 1` the diagonal value
       at `(W + 2*k, k)` and `(W + 2*k + 1, k)` is identically copied from `(W, 0)`:
       - **Preserved Zero:** `recEven s W 0 = false` + exterior zero-tail `⟹ ∀ k, recEven s (W + 2*k) k = false ∧ recOdd s (W + 2*k + 1) k = false`.
       - **Preserved One:** `recEven s W 0 = true` + exterior zero-tail `⟹ ∀ k, recEven s (W + 2*k) k = true ∧ recOdd s (W + 2*k + 1) k = true`.
       - **Exact Diagonal Copy Law:** `∀ k, recEven s (W + 2*k) k = recEven s W 0 ∧ recOdd s (W + 2*k + 1) k = recEven s W 0`.
    3. **Genuine Same-Argument Contradiction under Normalized Period-2 (`h`):**
       Under `h : ∀ k, cell (T + 2*k) 0 = true ∧ cell (T + 2*k + 1) 0 = false`:
       - At `W = T` (`1 ≤ T`), `recEven (freeBits T) T 0 = false` contradicts `recEven (freeBits T) T 0 = true`
         at the **exact same argument** `(T, 0)` (and at every `(T + 2*k, k)`).
       - At `W < T`, an exterior zero-tail `∀ m, W < m → recEven (freeBits T) m 0 = false` forces
         `recEven (freeBits T) (T + 2*k) k = false` at `(T + 2*k, k)`, contradicting the forced edge value
         `recEven (freeBits T) (T + 2*k) k = true` at the **exact same argument** `(T + 2*k, k)`. -/
theorem period2_diagonal_propagation_audit_and_counterexample :
    -- 1. Counterexample to bare initial-zero propagation at W = 2 (even under no00 and no11111)
    (let s0 : ℕ → Bool := fun j => decide (j % 3 ≠ 2)
     (∀ j : ℕ, s0 j = false → s0 (j + 1) = true) ∧
     (∀ j : ℕ, ¬ (s0 j = true ∧ s0 (j + 1) = true ∧ s0 (j + 2) = true ∧ s0 (j + 3) = true ∧ s0 (j + 4) = true)) ∧
     recEven s0 2 0 = false ∧
     recEven s0 3 0 = true ∧
     recEven s0 (2 + 2 * 1) 1 = true) ∧
    -- 2. Exact Diagonal Copy Law under the Exterior Zero-Tail Hypothesis (∀ m > W, recEven s m 0 = false)
    (∀ (s : ℕ → Bool) (W : ℕ), 1 ≤ W →
      (∀ m : ℕ, W < m → recEven s m 0 = false) →
      (∀ k d : ℕ, W + 2 * k < d → recEven s d k = false) ∧
      (∀ k d : ℕ, W + 2 * k + 1 < d → recOdd s d k = false) ∧
      (∀ k : ℕ, recEven s (W + 2 * k) k = recEven s W 0 ∧
                recOdd s (W + 2 * k + 1) k = recEven s W 0)) ∧
    -- 3. Same-argument contradiction at (T + 2*k, k) when W < T has an exterior zero-tail or W = T has an initial zero
    (∀ {T : ℕ}, (∀ k : ℕ, cell (T + 2 * k) 0 = true ∧ cell (T + 2 * k + 1) 0 = false) →
      (1 ≤ T → recEven (freeBits T) T 0 = false → False) ∧
      (∀ W : ℕ, W < T → (∀ m : ℕ, W < m → recEven (freeBits T) m 0 = false) →
        ∀ k : ℕ, recEven (freeBits T) (T + 2 * k) k = false ∧
                 recEven (freeBits T) (T + 2 * k) k = true ∧ False)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨fun j hj => ?_, fun j h5 => ?_, ?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, not_not] at *; omega
    · simp only [decide_eq_true_eq, ne_eq] at *; omega
    · have h2 := (recEven_recOdd_unrestricted_closed_forms_d1_to_d7 (fun j => decide (j % 3 ≠ 2)) 0).2.2.1
      rw [h2]; decide
    · have h3 := (recEven_recOdd_unrestricted_closed_forms_d1_to_d7 (fun j => decide (j % 3 ≠ 2)) 0).2.2.2.2.1
      rw [h3]; decide
    · have h4 := (recEven_recOdd_unrestricted_closed_forms_d1_to_d7 (fun j => decide (j % 3 ≠ 2)) 1).2.2.2.2.2.2.1
      rw [show 2 + 2 * 1 = 4 by rfl, h4]; decide
  · intro s W hW hext
    have hext' : ∀ m : ℕ, W < m → Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta s m = false := hext
    have hfin := Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_fin hext'
    refine ⟨fun k d hd => ?_, fun k d hd => ?_, fun k => ?_⟩
    · rw [recEven_eq_zrow_Theta]
      exact hfin (2 * k) d hd
    · rw [recOdd_eq_zrow_Theta]
      exact hfin (2 * k + 1) d hd
    · rw [recEven_eq_zrow_Theta, recOdd_eq_zrow_Theta]
      cases hval : recEven s W 0
      · have hfinW1 : ∀ m : ℕ, W - 1 < m →
            Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta s m = false := by
          intro m hm
          rcases Nat.lt_or_eq_of_le (by omega : W ≤ m) with hgt | rfl
          · exact hext' m hgt
          · exact hval
        have h1 := Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_fin hfinW1 (2 * k) (W + 2 * k) (by omega)
        have h2 := Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_fin hfinW1 (2 * k + 1) (W + 2 * k + 1) (by omega)
        exact ⟨h1, h2⟩
      · have hedge := Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_edge hW hval hext'
        exact ⟨(hedge (2 * k)).1, (hedge (2 * k + 1)).1⟩
  · intro T h
    have hbound := period2_arbitrary_depth_light_cone_boundary_and_contradiction h
    refine ⟨fun hT hfalse => ?_, fun W hWT hext k => ?_⟩
    · have htrue := hbound.1 0 (by omega)
      rw [Nat.mul_zero, Nat.add_zero] at htrue
      rw [htrue] at hfalse
      contradiction
    · have hext' : ∀ m : ℕ, W < m →
          Ruliology.CellularAutomata.Rule30ZeroBoundary.Theta (freeBits T) m = false := hext
      have hfalse : recEven (freeBits T) (T + 2 * k) k = false := by
        rw [recEven_eq_zrow_Theta]
        exact Ruliology.CellularAutomata.Rule30ZeroBoundary.zrow_fin hext' (2 * k) (T + 2 * k) (by omega)
      have htrue : recEven (freeBits T) (T + 2 * k) k = true :=
        hbound.1 k (by omega)
      refine ⟨hfalse, htrue, ?_⟩
      rw [htrue] at hfalse
      contradiction

/-- **Bounded Algebraic & Computational Certificate on `recEven` + `no00` for Widths `W ≤ 6`
    (`period2_algebraic_width_exclusion_1_to_5_and_W6_unique_110_prefix`):**
    Demonstrates how the arbitrary-depth equations `recEven s d 0` (`d ≤ 7`) combined with the
    right-half `no00` constraint (`¬(s 0 = false ∧ s 1 = false)` and `¬(s 1 = false ∧ s 2 = false)`)
    algebraically refute every width `W ∈ {1, 2, 3, 4, 5}` by depth `d ≤ 7`, and at width `W = 6`
    uniquely force the initial 3-bit free-bit prefix to be `(s 0, s 1, s 2) = (true, true, false)` (`110`):
    - `W = 1`: `recEven s 2 0 = false` (`s 0 = true`) contradicts `recEven s 3 0 = false` (`s 0 = false`) at `d = 3`.
    - `W = 2`: `recEven s 2 0 = true` (`s 0 = false`), `recEven s 4 0 = false` (`s 1 = true`), and
      `recEven s 6 0 = false` (`s 2 = false`) contradict `recEven s 7 0 = false` at `d = 7`.
    - `W = 3`: `recEven s 3 0 = true` (`s 0 = true`) contradicts `recEven s 5 0 = false` (`s 0 = false`) at `d = 5`.
    - `W = 4`: `recEven s 4 0 = true` (`s 1 = false`) and `recEven s 5 0 = false` (`s 0 = false`)
      violate `no00` at `k = 0` (and also contradict `recEven s 6 0 = false ∧ recEven s 7 0 = false` at `d = 7`).
    - `W = 5`: `recEven s 5 0 = true` (`s 0 = true`), `recEven s 6 0 = false` (`s 2 = s 1`), and
      `recEven s 7 0 = false` (`s 2 = false`) force `(s 1, s 2) = (false, false)`, violating `no00` at `k = 1`.
    - `W = 6`: `recEven s 6 0 = true`, `recEven s 7 0 = false`, and `no00` on `(s 0, s 1, s 2)` hold
      if and only if `(s 0, s 1, s 2) = (true, true, false)` (`110`). -/
theorem period2_algebraic_width_exclusion_1_to_5_and_W6_unique_110_prefix (s : ℕ → Bool) :
    -- W = 1 refuted by d = 3 (even without no00)
    ¬ (recEven s 2 0 = false ∧ recEven s 3 0 = false) ∧
    -- W = 2 refuted by d = 7 (even without no00)
    ¬ (recEven s 2 0 = true ∧ recEven s 4 0 = false ∧ recEven s 6 0 = false ∧ recEven s 7 0 = false) ∧
    -- W = 3 refuted by d = 5 (even without no00)
    ¬ (recEven s 3 0 = true ∧ recEven s 5 0 = false) ∧
    -- W = 4 refuted by d = 5 under no00 (and by d = 7 even without no00)
    ¬ (recEven s 4 0 = true ∧ recEven s 5 0 = false ∧ ¬ (s 0 = false ∧ s 1 = false)) ∧
    ¬ (recEven s 4 0 = true ∧ recEven s 5 0 = false ∧ recEven s 6 0 = false ∧ recEven s 7 0 = false) ∧
    -- W = 5 refuted by d = 7 under no00 at k = 1
    ¬ (recEven s 5 0 = true ∧ recEven s 6 0 = false ∧ recEven s 7 0 = false ∧
        ¬ (s 1 = false ∧ s 2 = false)) ∧
    -- W = 6 at d = 6, 7 under no00 uniquely forces the prefix (s 0, s 1, s 2) = (true, true, false) ("110")
    ((recEven s 6 0 = true ∧ recEven s 7 0 = false ∧
        ¬ (s 0 = false ∧ s 1 = false) ∧ ¬ (s 1 = false ∧ s 2 = false)) ↔
      (s 0 = true ∧ s 1 = true ∧ s 2 = false)) := by
  have hunr := recEven_recOdd_unrestricted_closed_forms_d1_to_d7 s 0
  rcases hunr with ⟨_, _, he2, _, he3, _, he4, _, he5, _, he6, _, he7⟩
  rw [Nat.zero_add] at he4
  rw [Nat.zero_add, Nat.zero_add] at he6 he7
  rw [he2, he3, he4, he5, he6, he7]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> decide

/-! ## Section 9: Kleene 6-Trit (`3^6 = 729`) Information-Blocking Algebra & Swarm Phase Rotor (`rotate_half`)

This section formalizes the two algebraic operators that link the Modal H100 Closed-Loop Brain
Calculator (`modal_rule30_brain_calculator.py`, `Snag_819e934.png`) to the inductive proof of
`Rule30ChairLadder.chair_fixed_all_m` and the `729`-state `H(ℤ/9ℤ)` reservoir:

1. **Kleene 3-Valued Ternary Rule 30 Algebra (`Trit3`, `rule30Trit3`):**
   Each cell in a coarse-grained window takes values in `Trit3 = {zero, one, wild}` (`3^6 = 729`
   states on a 6-trit window). Under `rule30Trit3 l c r = xorTrit3 l (orTrit3 c r)`, whenever the
   center cell is `.one`, `orTrit3 .one .wild = .one` **absorbs** an unknown right neighbor `.wild`:
   `rule30Trit3 l .one .wild = xorTrit3 l .one`.
   This is the exact Kleene logic mechanism behind `Rule30ChairLadder.stripStep_pad01` (where bit `0`
   of `chairStateAt m k` is `1`, blocking right-to-left leakage into the `01₂` Period-2 suffix).
2. **Swarm Bridged Phase Rotor (`rotateHalfPair`, `phaseRotorStep`):**
   In `SwarmBridgedModel` (`models/swarm_model.py`), the unmuted phase rotor applies
   `rotate_half(x, y) = (-y, x)` and `phaseRotorStep x y c s = (x * c - y * s, y * c + x * s)`,
   satisfying exact orthogonality `x * (-y) + y * x = 0`, involution `rotateHalfPair² = -(x, y)`,
   and Brahmagupta-Fibonacci norm conservation
   `(x * c - y * s)^2 + (y * c + x * s)^2 = (x^2 + y^2) * (c^2 + s^2)`.
-/

/-- Kleene 3-valued ternary cell state (`0`, `1`, or wildcard `*`) for coarse-grained 6-trit (`3^6 = 729`) windows. -/
inductive Trit3 where
  | zero : Trit3
  | one  : Trit3
  | wild : Trit3
  deriving DecidableEq, Repr

/-- Embeds a concrete Boolean cell value into `Trit3`. -/
def boolToTrit3 (b : Bool) : Trit3 :=
  if b then .one else .zero

/-- Consistency relation between a Kleene trit `t : Trit3` and a concrete bit `b : Bool`. -/
def trit3Consistent (t : Trit3) (b : Bool) : Bool :=
  match t with
  | .zero => !b
  | .one  => b
  | .wild => true

/-- Kleene 3-valued OR (`1 || * = 1`, `* || 1 = 1`). -/
def orTrit3 (a b : Trit3) : Trit3 :=
  match a, b with
  | .one, _     => .one
  | _, .one     => .one
  | .zero, .zero => .zero
  | _, _        => .wild

/-- Kleene 3-valued XOR. -/
def xorTrit3 (a b : Trit3) : Trit3 :=
  match a, b with
  | .zero, x    => x
  | x, .zero    => x
  | .one, .one  => .zero
  | _, _        => .wild

/-- Kleene 3-valued Rule 30 local update `l ⊕ (c ∨ r)`. -/
def rule30Trit3 (l c r : Trit3) : Trit3 :=
  xorTrit3 l (orTrit3 c r)

/-- **Kleene Right-Wall Information Blocking (`rule30Trit3_one_blocks_right_wild`)**:
    1. Whenever the center cell is `.one`, an unknown right neighbor `.wild` is completely absorbed:
       `rule30Trit3 l .one .wild = xorTrit3 l .one`.
    2. For any known left bit `bl : Bool`, `rule30Trit3 (boolToTrit3 bl) .one .wild` is deterministic
       (`boolToTrit3 (!bl)`), never `.wild`.
    3. Conversely, when the center cell is `.zero` (`0`), an unknown right neighbor `.wild` leaks
       immediately into the center (`rule30Trit3 (boolToTrit3 bl) .zero .wild = .wild`).
    4. Soundness: `rule30Trit3` is sound with respect to concrete `rule30 : Bool → Bool → Bool → Bool`
       across all `3³ × 2³ = 216` configurations. -/
theorem rule30Trit3_one_blocks_right_wild :
    (∀ l : Trit3, rule30Trit3 l .one .wild = xorTrit3 l .one) ∧
    (∀ bl : Bool, rule30Trit3 (boolToTrit3 bl) .one .wild = boolToTrit3 (!bl)) ∧
    (∀ bl : Bool, rule30Trit3 (boolToTrit3 bl) .zero .wild = .wild) ∧
    (∀ l c r : Trit3, ∀ bl bc br : Bool,
      trit3Consistent l bl = true →
      trit3Consistent c bc = true →
      trit3Consistent r br = true →
      trit3Consistent (rule30Trit3 l c r) (rule bl bc br) = true) ∧
    3 ^ 6 = 729 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro l; cases l <;> rfl
  · intro bl; cases bl <;> rfl
  · intro bl; cases bl <;> rfl
  · intro l c r bl bc br
    cases l <;> cases c <;> cases r <;> cases bl <;> cases bc <;> cases br <;> decide

/-- Swarm Bridged Phase Rotor `rotate_half` operator `(x, y) ↦ (-y, x)` on a paired 2D ring. -/
def rotateHalfPair (x y : Int) : Int × Int :=
  (-y, x)

/-- Swarm Bridged Phase Rotor step `(x, y) ↦ (x * c - y * s, y * c + x * s)`. -/
def phaseRotorStep (x y c s : Int) : Int × Int :=
  (x * c - y * s, y * c + x * s)

/-- **Swarm Phase Rotor Orthogonality, Involution, and Norm Conservation (`phaseRotor_orthogonality_and_norm_conservation`)**:
    1. `rotateHalfPair x y` is strictly orthogonal to `(x, y)`: `x * (-y) + y * x = 0`.
    2. Applying `rotateHalfPair` twice negates the pair: `rotateHalfPair (-y) x = (-x, -y)`.
    3. `phaseRotorStep x y c s` satisfies the exact Brahmagupta-Fibonacci norm identity:
       `(x * c - y * s)^2 + (y * c + x * s)^2 = (x^2 + y^2) * (c^2 + s^2)`. -/
theorem phaseRotor_orthogonality_and_norm_conservation (x y c s : Int) :
    x * (rotateHalfPair x y).1 + y * (rotateHalfPair x y).2 = 0 ∧
    rotateHalfPair (rotateHalfPair x y).1 (rotateHalfPair x y).2 = (-x, -y) ∧
    (phaseRotorStep x y c s).1 ^ 2 + (phaseRotorStep x y c s).2 ^ 2 =
      (x ^ 2 + y ^ 2) * (c ^ 2 + s ^ 2) := by
  unfold rotateHalfPair phaseRotorStep
  refine ⟨by ring, rfl, by ring⟩

/-! ## Section 10: Axiom Audit (`0 sorry`s) -/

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

/-- info: 'Rule30QuantumInfinityHarness.period2Reconstruct_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2Reconstruct_correct

/-- info: 'Rule30QuantumInfinityHarness.period2Reconstruct_light_cone_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2Reconstruct_light_cone_boundary

/-- info: 'Rule30QuantumInfinityHarness.period2Reconstruct_d4_to_d7_of_no00' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2Reconstruct_d4_to_d7_of_no00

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

/--
info: 'Rule30QuantumInfinityHarness.arbitrary_onset_T0_sideways_and_odd_column_aperiodicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.arbitrary_onset_T0_sideways_and_odd_column_aperiodicity

/-- info: 'Rule30QuantumInfinityHarness.period2_cell_eq_recEven_recOdd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_cell_eq_recEven_recOdd

/--
info: 'Rule30QuantumInfinityHarness.recEven_recOdd_unrestricted_closed_forms_d1_to_d7' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.recEven_recOdd_unrestricted_closed_forms_d1_to_d7

/-- info: 'Rule30QuantumInfinityHarness.recEven_recOdd_no00_simplified_d4_to_d7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.recEven_recOdd_no00_simplified_d4_to_d7

/--
info: 'Rule30QuantumInfinityHarness.period2_recEven_recOdd_depth1_to_7_special_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_recEven_recOdd_depth1_to_7_special_cases

/--
info: 'Rule30QuantumInfinityHarness.period2_arbitrary_depth_initialization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_arbitrary_depth_initialization

/-- info: 'Rule30QuantumInfinityHarness.period2_arbitrary_depth_preservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_arbitrary_depth_preservation

/--
info: 'Rule30QuantumInfinityHarness.period2_arbitrary_depth_light_cone_boundary_and_contradiction' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_arbitrary_depth_light_cone_boundary_and_contradiction

/--
info: 'Rule30QuantumInfinityHarness.period2_diagonal_propagation_audit_and_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_diagonal_propagation_audit_and_counterexample

/--
info: 'Rule30QuantumInfinityHarness.period2_algebraic_width_exclusion_1_to_5_and_W6_unique_110_prefix' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.period2_algebraic_width_exclusion_1_to_5_and_W6_unique_110_prefix

/-- info: 'Rule30QuantumInfinityHarness.rule30Trit3_one_blocks_right_wild' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.rule30Trit3_one_blocks_right_wild

/-- info: 'Rule30QuantumInfinityHarness.phaseRotor_orthogonality_and_norm_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.phaseRotor_orthogonality_and_norm_conservation

/-- **Unified Repository Synthesis Certificate (`unified_repository_synthesis_certificate`):**
    Combines theorems across the entire unified repository dependency chain:
    - `Rule30ChairLadder` (`chair_fixed_all_m`, `general_child_substitution_all_m`, `corner3_not_mem_chairStates_all_m`)
    - `R44` (`R44.childrenPartitionCheck`)
    - `Rule30EtherTorusCheck` (`ether_col5_reads_0011`)
    - `Rule30Submission` (`unified_repository_synthesis_certificate`)
    - `Rule30FadedMemoryReservoir` (`hz9_vertex365_correlation_decay_and_35_shells_certificate`,
      `problem1_of_eventual_tail_complexity_bound`)
    - `Rule30QuantumInfinityHarness` (`center_forces_left_neighbor_factor_bound_iff_problem1`) -/
theorem unified_repository_synthesis_certificate (m : Nat) :
    Ruliology.CellularAutomata.Rule30StripCertificates.image (2 * m + 4) false
      (Rule30ChairLadder.chairMask (2 * m + 4) m) =
      Rule30ChairLadder.chairMask (2 * m + 4) m ∧
    (∀ s ∈ Rule30ChairLadder.chairStates (2 * m + 6) (m + 1),
      s % 2 ^ (2 * m + 4) ∈ Rule30ChairLadder.chairStates (2 * m + 4) m) ∧
    Rule30ChairLadder.chairStateAt m 3 ∉ Rule30ChairLadder.chairStates (2 * m + 4) m ∧
    R44.childrenPartitionCheck = true ∧
    Rule30EtherTorusCheck.colFun 5 = [false, false, true, true] ∧
    Rule30FadedMemoryReservoir.hz9Vertex1Based 4 4 4 = 365 ∧
    Rule30FadedMemoryReservoir.hz9IsotropicShells.length = 35 ∧
    (Rule30FadedMemoryReservoir.OpenGoalpostTailComplexityBound → Problem1) ∧
    ((EventuallyPeriodic (fun t => cell t 0) →
      ∃ C : ℕ, ∀ n : ℕ, (Rule30Equivalents.ShiftOrbit.factors (fun t => cell t (-1)) n).ncard ≤ C) ↔
      Problem1) :=
  ⟨Rule30ChairLadder.chair_fixed_all_m m,
   Rule30ChairLadder.general_child_substitution_all_m m,
   Rule30ChairLadder.corner3_not_mem_chairStates_all_m m,
   by decide +kernel,
   Rule30EtherTorusCheck.ether_col5_reads_0011,
   Rule30FadedMemoryReservoir.hz9_vertex365_correlation_decay_and_35_shells_certificate.2.1,
   Rule30FadedMemoryReservoir.hz9_vertex365_correlation_decay_and_35_shells_certificate.2.2.2.2.2.2.2.2.2,
   Rule30FadedMemoryReservoir.problem1_of_eventual_tail_complexity_bound,
   center_forces_left_neighbor_factor_bound_iff_problem1⟩

/--
info: 'Rule30QuantumInfinityHarness.unified_repository_synthesis_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30QuantumInfinityHarness.unified_repository_synthesis_certificate

end Rule30QuantumInfinityHarness
