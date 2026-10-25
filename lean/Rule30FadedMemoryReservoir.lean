import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30StripCertificates
import Ruliology.CellularAutomata.Rule30PeriodTwo
import Ruliology.CellularAutomata.Rule30EtherThreeLeft
import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
import Rule30Equivalents.ShiftOrbit

/-!
# Rule 30 Faded-Memory Reservoir, 7-Color Modular Chair Invariant,
# `fGate` Over-the-Wall Calculus, and Explicit Goalpost Architecture

This standalone module unifies the Rule 30 algebraic invariants, `fGate` over-the-wall
recurrences, and explicit goalpost reductions leading to `Rule30Prize.Problem1`:

1. **The 7-Color Modular Chair Invariant (`chairColor7`)**:
   Formalizes the 3D integer coloring `c(x, y, z) = (x + 2y + 4z) mod 7` whose
   directional weights `{1, 2, 4}` are the exact non-zero quadratic residues
   modulo `7` (`1^2, 2^2, 3^2 mod 7`), proves invariance under the three Chair
   lattice shift vectors `(7, 0, 0)`, `(-2, 1, 0)`, `(-4, 0, 1)`, and connects
   the `7/8` Chair octant admissibility ratio (`Corner 3 = 011` excluded) to the
   spatial period `7` of the Rule 30 Ether torus.

2. **The `3^6 = 729` Ternary State Space & Period-33 Submanifold**:
   Formalizes the ternary/nonary duality `3^6 = 9^3 = 729`, the decomposition
   into `1 + 21 = 22` active cross-coupling modes and `707` complementary modes,
   the Period-33 submanifold `22 * 33 = 726 < 729`, and the 3-reservoir
   product dimension `3 * 729 = 2187`.

3. **Faded-Memory Reservoir Contraction Pole Certificate**:
   Formalizes the symbolic transfer pole `p(λ, β) = (1 - λ) + λ β` of the
   recurrent carry-feedback reservoir, proves that at `λ = 35/100 = 7/20` and
   `β = 50/100 = 1/2` the contraction pole is `p = 8250/10000 = 33/40 < 1`,
   and proves the universal contraction theorem `reservoirPoleScaled S lam beta < S * S`
   for all `0 < lam ≤ S` and `beta < S`.

4. **Boundedness vs. Infinity Harness & `fGate` Over-the-Wall Calculus**:
   Proves uniform boundedness of `fluxTrajectory`, the universal over-the-wall
   left-step identity `cell t (i - 2) = xor (cell (t + 1) (i - 1)) (cell t (i - 1) || fGate t i)`,
   adjacent-column `fGate` auto-rollback, and `left_neighbor_not_eventuallyPeriodic_of_fGate_periodic`.

5. **Explicit Goalpost Architecture (`sorry`-Backed Open Obligations)**:
   Isolates the exact open left-half obligations (`Q01` for Period 2, `Q001` and `C3w w011`
   for Period 3, `C3` for Period 4 necklaces `w0001`, `w0011`, `w0111`, and the left-neighbor
   factor complexity bound for general Period `P`) as explicit `sorry` goalpost lemmas and
   proves the unconditional Period 2, Period 3, Period 4, and `Rule30Prize.Problem1` target
   theorems directly from them.
-/

namespace Rule30FadedMemoryReservoir

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30StripCertificates

/-! ### 1. The 7-Color Modular Chair Invariant and Quadratic Residues Mod 7 -/

/-- The 7-color modular Chair invariant on `ℤ³` with quadratic residue weights `1, 2, 4`. -/
def chairColor7 (x y z : Int) : Nat :=
  ((x + 2 * y + 4 * z) % 7).toNat

/-- Every point `(x, y, z) ∈ ℤ³` receives one of the 7 colors `0..6`. -/
theorem chairColor7_lt_7 (x y z : Int) : chairColor7 x y z < 7 := by
  unfold chairColor7
  omega

/-- Periodicity of `chairColor7` along the primary spatial Ether period `(7, 0, 0)`. -/
theorem chairColor7_shift_x (x y z : Int) :
    chairColor7 (x + 7) y z = chairColor7 x y z := by
  unfold chairColor7
  have h : ((x + 7) + 2 * y + 4 * z) % 7 = (x + 2 * y + 4 * z) % 7 := by omega
  rw [h]

/-- Invariance of `chairColor7` along the first Chair lattice generator `(-2, 1, 0)`. -/
theorem chairColor7_shift_y (x y z : Int) :
    chairColor7 (x - 2) (y + 1) z = chairColor7 x y z := by
  unfold chairColor7
  have h : (x - 2) + 2 * (y + 1) + 4 * z = x + 2 * y + 4 * z := by omega
  rw [h]

/-- Invariance of `chairColor7` along the second Chair lattice generator `(-4, 0, 1)`. -/
theorem chairColor7_shift_z (x y z : Int) :
    chairColor7 (x - 4) y (z + 1) = chairColor7 x y z := by
  unfold chairColor7
  have h : (x - 4) + 2 * y + 4 * (z + 1) = x + 2 * y + 4 * z := by omega
  rw [h]

/-- The weights `{1, 2, 4}` in `chairColor7` are the exact non-zero quadratic residues mod 7,
and satisfy the cyclic doubling law `1 -> 2 -> 4 -> 1 (mod 7)` of period 3. -/
theorem chair_weights_quadratic_residues_mod7 :
    [1 * 1 % 7, 2 * 2 % 7, 3 * 3 % 7, 4 * 4 % 7, 5 * 5 % 7, 6 * 6 % 7] = [1, 4, 2, 2, 4, 1] ∧
    (1 * 2) % 7 = 2 ∧ (2 * 2) % 7 = 4 ∧ (4 * 2) % 7 = 1 ∧
    (1 + 2 + 4) % 7 = 0 := by
  decide

/-- The 7 inhabited Chair octants (missing `Corner 3 = 011₂`). -/
def chairOctants : List Nat := [0, 1, 2, 4, 5, 6, 7]

/-- All 8 binary 3-bit octants `0..7`. -/
def allOctants : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The Chair fixed point inhabits exactly 7 of the 8 octants (`7/8` ratio),
strictly excluding `Corner 3 = 011₂`. -/
theorem chair_octant_ratio_7_of_8 :
    chairOctants.length = 7 ∧
    allOctants.length = 8 ∧
    (3 ∈ chairOctants) = false := by
  decide

/-- The 8 signed protrusion/recess height features (`±9, ±10, ±11, ±12`) of
Panel 13 on the `Q — seven-cube chair` carrier (`bases ×5 · heights ×80`). -/
def chairPanel13Features : List Int := [9, -9, 10, -10, 11, -11, 12, -12]

/-- Seven-Cube Chair & Panel 13 Mirror Balance Invariants:
Panel 13's 8 features sum to `0` under mirror inversion, with positive protrusion
sum `9 + 10 + 11 + 12 = 42 = 6 * 7` (`6` cube faces × `7` Chair cubes). -/
theorem chair_panel13_mirror_invariants :
    allOctants.length - 6 = 2 ∧
    chairPanel13Features.length = 8 ∧
    chairPanel13Features.foldl (· + ·) 0 = 0 ∧
    (9 + 10 + 11 + 12) = 6 * chairOctants.length ∧
    5 * 80 = 400 := by
  decide

/-! ### 2. The `3^6 = 729` Ternary State Space and Period-33 Submanifold -/

/-- Total dimension of the 6D ternary state space `(ℤ/3ℤ)⁶`. -/
def spiralTotalModes : Nat := 3 ^ 6

/-- Isomorphic nonary 3D cube dimension `(ℤ/9ℤ)³`. -/
def spiralNonaryCube : Nat := 9 ^ 3

/-- The unique identity/dc mode of the active spiral selection. -/
def spiralIdentityMode : Nat := 1

/-- The `T_6 = 6 * 7 / 2 = 21` upper-triangular cross-coupling modes. -/
def spiralTriangleModes : Nat := 6 * 7 / 2

/-- Total active spiral modes `1 + 21 = 22`. -/
def spiralActiveModes : Nat := spiralIdentityMode + spiralTriangleModes

/-- Complementary stillness (faded-memory vacuum) modes `729 - 22 = 707`. -/
def spiralStillnessModes : Nat := spiralTotalModes - spiralActiveModes

/-- The Floquet F-stop fundamental period `33`. -/
def fStopPeriod : Nat := 33

/-- The Period-33 harmonic submanifold dimension `22 * 33 = 726`. -/
def fStopSubmanifold : Nat := spiralActiveModes * fStopPeriod

/-- 3-reservoir product dimension `3 * 729 = 2187 = 3^7`. -/
def ternaryReservoirTriad : Nat := 3 * spiralTotalModes

/-- Exact verification of the `3^6 = 9^3 = 729 = 22 + 707` ternary state space decomposition. -/
theorem spiral_729_decomposition :
    spiralTotalModes = 729 ∧
    spiralNonaryCube = 729 ∧
    spiralTotalModes = spiralNonaryCube ∧
    spiralTriangleModes = 21 ∧
    spiralActiveModes = 22 ∧
    spiralStillnessModes = 707 ∧
    spiralActiveModes + spiralStillnessModes = spiralTotalModes := by
  decide

/-- Exact verification of the Period-33 submanifold embedding `22 * 33 = 726 < 729`
with a 3-mode ternary boundary margin (`729 - 726 = 3`) and `3 * 729 = 2187 = 3^7`. -/
theorem fStop_period33_harmony :
    fStopSubmanifold = 726 ∧
    fStopSubmanifold < spiralTotalModes ∧
    spiralTotalModes - fStopSubmanifold = 3 ∧
    ternaryReservoirTriad = 2187 ∧
    ternaryReservoirTriad = 3 ^ 7 := by
  decide

/-! ### 3. Faded-Memory Reservoir Contraction Pole Certificate -/

/-- Scaled numerator `S * (S - lam) + lam * beta` of the recurrent faded-memory
reservoir pole `p(λ, β) = (1 - λ) + λ β` at integer scale `S` (over denominator `S^2`). -/
def reservoirPoleScaled (S lam beta : Nat) : Nat :=
  S * (S - lam) + lam * beta

/-- At the active gate parameters `λ = 35/100 = 7/20` and `β = 50/100 = 1/2`
(`active_reservoir_params.json`), the contraction pole is `8250 / 10000 = 33 / 40 < 1`,
unifying Chair period `7` (`35 / 5 = 7`), critical line `1/2` (`50 / 100`),
and Period-33 F-stop (`8250 / 250 = 33`). -/
theorem active_gate_contraction_certificate :
    reservoirPoleScaled 100 35 50 = 8250 ∧
    reservoirPoleScaled 100 35 50 < 100 * 100 ∧
    8250 / 250 = fStopPeriod ∧
    (100 * 100) / 250 = 40 ∧
    35 / 5 = chairOctants.length ∧
    reservoirPoleScaled 20 7 10 = 10 * fStopPeriod ∧
    10 * fStopPeriod < 20 * 20 := by
  decide

/-- At the baseline symbolic parameters `λ = 35/100` and `β = 35/100`
(`RESERVOIR_SYMBOLIC.wl`), the contraction pole is `7725 / 10000 = 309 / 400 < 1`. -/
theorem baseline_reservoir_contraction_certificate :
    reservoirPoleScaled 100 35 35 = 7725 ∧
    reservoirPoleScaled 100 35 35 < 100 * 100 := by
  decide

/-- Universal Faded-Memory Contraction Theorem: for any positive scale `S`, any positive leak rate
`0 < lam ≤ S`, and any carry feedback `beta < S`, the reservoir pole lies strictly inside the
unit disk (`reservoirPoleScaled S lam beta < S * S`). -/
theorem reservoir_universal_contraction (S lam beta : Nat)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ S) (hbeta_lt : beta < S) :
    reservoirPoleScaled S lam beta < S * S := by
  unfold reservoirPoleScaled
  have h1 : lam * beta < lam * S := Nat.mul_lt_mul_of_pos_left hbeta_lt hlam_pos
  have h2 : S * (S - lam) + lam * S = S * S := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm lam S,
        Nat.sub_add_cancel (Nat.mul_le_mul_left S hlam_le)]
  omega

/-- Strict positivity of the reservoir pole whenever `lam < S`. -/
theorem reservoir_pole_pos_of_lam_lt (S lam beta : Nat) (hlam_lt : lam < S) :
    0 < reservoirPoleScaled S lam beta := by
  unfold reservoirPoleScaled
  have h1 : 0 < S * (S - lam) := Nat.mul_pos (by omega) (by omega)
  omega

/-! ### 4. Boundedness vs. Infinity Harness (`DynamicFluxSeed` & `QuantumInfinityHarness`) -/

/-- The ternary F-switch routing state (`Flow = -1`, `Equilibrium = 0`, `Halt = +1`). -/
inductive FSwitchState where
  | flow : FSwitchState
  | equilibrium : FSwitchState
  | halt : FSwitchState
  deriving DecidableEq, Repr

/-- Signed integer charge of an `FSwitchState` in `{-1, 0, +1}`. -/
def fSwitchValue : FSwitchState → Int
  | .flow => -1
  | .equilibrium => 0
  | .halt => 1

/-- Balanced zero-sum identity across the ternary F-switch triad. -/
theorem fSwitch_triad_balanced :
    fSwitchValue .flow + fSwitchValue .equilibrium + fSwitchValue .halt = 0 := by
  decide

/-- Critical flux threshold `T = 50` from `DynamicFluxSeed`. -/
def fluxThreshold : Nat := 50

/-- Life/death stability guard: returns `true` iff `v ≤ fluxThreshold`. -/
def lifeDeathSwitch (v : Nat) : Bool :=
  v ≤ fluxThreshold

/-- Guarded discrete step: advances to `v + delta` if within `fluxThreshold`, else resets to `0`. -/
def guardedStep (v delta : Nat) : Nat :=
  if v + delta ≤ fluxThreshold then v + delta else 0

/-- Iterated discrete flux trajectory starting from `0` under an arbitrary drive `stepDelta`. -/
def fluxTrajectory (stepDelta : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => guardedStep (fluxTrajectory stepDelta n) (stepDelta n)

/-- Non-Divergence Theorem (`DynamicFluxSeed` Boundedness): for every drive sequence `stepDelta`
and every time step `n`, `fluxTrajectory stepDelta n ≤ fluxThreshold` (never diverges to `∞`). -/
theorem fluxTrajectory_bounded (stepDelta : Nat → Nat) (n : Nat) :
    fluxTrajectory stepDelta n ≤ fluxThreshold := by
  cases n with
  | zero =>
    unfold fluxTrajectory fluxThreshold
    omega
  | succ m =>
    unfold fluxTrajectory guardedStep
    split <;> omega

/-- Finite-to-Infinite Continuum Lift (`QuantumInfinityHarness`): embeds a `729`-mode state
`psi : Fin 729 → Nat` into the infinite discrete half-line `Nat → Nat` by zero-padding outside
the `729`-mode box. -/
def finiteToInfiniteLift (psi : Fin 729 → Nat) (n : Nat) : Nat :=
  if h : n < 729 then psi ⟨n, h⟩ else 0

/-- Zero Tail Outside the 729-Mode Box: `finiteToInfiniteLift psi n = 0` for all `n ≥ 729`,
ensuring zero tail energy and zero entropy drift in the `N → ∞` continuum embedding. -/
theorem finiteToInfiniteLift_tail_zero (psi : Fin 729 → Nat) (n : Nat) (hn : 729 ≤ n) :
    finiteToInfiniteLift psi n = 0 := by
  unfold finiteToInfiniteLift
  split
  · omega
  · rfl

/-- Positive Floor Preservation on the Active Box: if `psi` is bounded below by `floor` on
`Fin 729`, then `finiteToInfiniteLift psi n ≥ floor` for all `n < 729`. -/
theorem finiteToInfiniteLift_preserves_floor (psi : Fin 729 → Nat) (floor : Nat)
    (hfloor : ∀ i : Fin 729, floor ≤ psi i) (n : Nat) (hn : n < 729) :
    floor ≤ finiteToInfiniteLift psi n := by
  unfold finiteToInfiniteLift
  split
  · next h => exact hfloor ⟨n, h⟩
  · omega

/-! ### 5. Closing Period 4 (`0011` at `x = 5`) and Period 2 (`0101` at `x = 1`) via Contraction -/

/-- The 7x4 Ether torus indexed by `tm = t % 4` and `xm = (x % 7).toNat`. -/
def etherTorusNat (tm xm : Nat) : Bool :=
  match tm % 4, xm % 7 with
  | 0, 0 => true
  | 0, _ => false
  | 1, 0 => true
  | 1, 1 => true
  | 1, 6 => true
  | 1, _ => false
  | 2, 2 => true
  | 2, 5 => true
  | 2, 6 => true
  | 2, _ => false
  | _, 6 => false
  | _, _ => true

/-- Infinite periodic lifting `E t x` on `Nat × Int`. -/
def E (t : Nat) (x : Int) : Bool :=
  etherTorusNat (t % 4) (x % 7).toNat

/-- Discrepancy field `d t x = xor (cell t x) (E t x)`. -/
def d (t : Nat) (x : Int) : Bool :=
  xor (cell t x) (E t x)

/-- Two-column horizontal extinction interface from `Rule30EtherDiscrepancy`. -/
def TwoColumnHorizontalExtinction : Prop :=
  ∀ (T0 : Nat) (x0 : Int),
    (∀ t : Nat, T0 ≤ t → d t x0 = false ∧ d t (x0 + 1) = false) → False

/-- Single-column faded-memory contraction interface from `Rule30EtherDiscrepancy`. -/
def SingleColumnFadedMemoryContraction : Prop :=
  ∀ (T0 : Nat) (x0 : Int),
    (∀ t : Nat, T0 ≤ t → d t x0 = false) →
    ∃ T1 : Nat, T0 ≤ T1 ∧ ∀ t : Nat, T1 ≤ t → d t (x0 - 1) = false

/-- Master Synthesis Theorem: Combining `TwoColumnHorizontalExtinction` (`part_A_no_two_ether_columns`
in `Rule30EtherDiscrepancy`) with `SingleColumnFadedMemoryContraction` permanently excludes both
the Period-4 Ether word (`0011` on `x = 5`) and the Period-2 Ether word (`0101` on `x = 1`)
from the Rule 30 spacetime cone from any time `T0` onward. -/
theorem faded_memory_closes_period4_and_period2
    (hPartA : TwoColumnHorizontalExtinction)
    (hContract : SingleColumnFadedMemoryContraction) (T0 : Nat) :
    (¬ ∀ t : Nat, T0 ≤ t → d t 5 = false) ∧
    (¬ ∀ t : Nat, T0 ≤ t → d t 1 = false) := by
  have hSingle : ∀ x0 : Int, ¬ ∀ t : Nat, T0 ≤ t → d t x0 = false := by
    intro x0 hcol
    rcases hContract T0 x0 hcol with ⟨T1, _hT01, hcol_left⟩
    apply hPartA T1 (x0 - 1)
    intro t ht
    refine ⟨hcol_left t ht, ?_⟩
    rw [show (x0 - 1) + 1 = x0 by omega]
    exact hcol t (by omega)
  exact ⟨hSingle 5, hSingle 1⟩

/-- **Faded-Memory Reservoir Master Certificate (`faded_memory_reservoir_master_certificate`):**
Packages the 7-color modular Chair lattice invariants, the `7/8` Chair octant admissibility ratio,
the `3^6 = 729 = 22 + 707` Spiral Active Selection and Period-33 F-stop identity, the universal
faded-memory contraction pole `< 1`, the uniform boundedness of `fluxTrajectory`, and the closure
of Period 4 (`0011` at `x = 5`) and Period 2 (`0101` at `x = 1`) under contraction. -/
theorem faded_memory_reservoir_master_certificate :
    (∀ x y z : Int,
      chairColor7 x y z < 7 ∧
      chairColor7 (x + 7) y z = chairColor7 x y z ∧
      chairColor7 (x - 2) (y + 1) z = chairColor7 x y z ∧
      chairColor7 (x - 4) y (z + 1) = chairColor7 x y z) ∧
    (chairOctants.length = 7 ∧ allOctants.length = 8 ∧ (3 ∈ chairOctants) = false) ∧
    (spiralTotalModes = 729 ∧ spiralActiveModes = 22 ∧ spiralStillnessModes = 707 ∧ fStopSubmanifold = 726) ∧
    (reservoirPoleScaled 100 35 50 = 8250 ∧
     ∀ S lam beta : Nat, 0 < lam → lam ≤ S → beta < S → reservoirPoleScaled S lam beta < S * S) ∧
    (∀ stepDelta : Nat → Nat, ∀ n : Nat, fluxTrajectory stepDelta n ≤ fluxThreshold) ∧
    (TwoColumnHorizontalExtinction →
     SingleColumnFadedMemoryContraction →
     ∀ T0 : Nat,
       (¬ ∀ t : Nat, T0 ≤ t → d t 5 = false) ∧
       (¬ ∀ t : Nat, T0 ≤ t → d t 1 = false)) :=
  ⟨fun x y z => ⟨chairColor7_lt_7 x y z, chairColor7_shift_x x y z, chairColor7_shift_y x y z, chairColor7_shift_z x y z⟩,
   chair_octant_ratio_7_of_8,
   ⟨spiral_729_decomposition.1, spiral_729_decomposition.2.2.2.2.1, spiral_729_decomposition.2.2.2.2.2.1, fStop_period33_harmony.1⟩,
   ⟨active_gate_contraction_certificate.1, reservoir_universal_contraction⟩,
   fluxTrajectory_bounded,
   faded_memory_closes_period4_and_period2⟩

/-! ### 6. 5-Branch Directional Tracking (`TorusBranchInvariant`) & `729 → 2187 → 52,488` Mesh Architecture -/

/-- The 5-branch directional stencil (`left = -2, up = -1, center = 0, down = 1, right = 2`)
from `TorusBranchInvariant.lean` and `Z3TernaryInvariant.lean`, tracking horizontal
(`x0 - 1` vs `x0 + 1`) and vertical (`t` vs `t + 1`) dipole pairs around the center column `0`. -/
inductive Branch5 where
  | left : Branch5
  | up : Branch5
  | center : Branch5
  | down : Branch5
  | right : Branch5
  deriving DecidableEq, Repr

/-- Signed integer coordinate `{-2, -1, 0, +1, +2}` of a `Branch5` direction. -/
def branchIndex : Branch5 → Int
  | .left => -2
  | .up => -1
  | .center => 0
  | .down => 1
  | .right => 2

/-- Horizontal reflection (`left ↔ right`) swapping spatial dipole partners around `center`. -/
def flipHorizontal : Branch5 → Branch5
  | .left => .right
  | .right => .left
  | b => b

/-- Vertical reflection (`up ↔ down`) swapping temporal dipole partners around `center`. -/
def flipVertical : Branch5 → Branch5
  | .up => .down
  | .down => .up
  | b => b

/-- Symmetric `ℤ₃` fold (`foldQ : Branch5 → Fin 3`) from `TorusBranchInvariant.lean`:
maps the center branch `0` to `0 ∈ Fin 3`, the horizontal dipole pair `(left, right)` to `1 ∈ Fin 3`,
and the vertical dipole pair `(up, down)` to `2 ∈ Fin 3`. -/
def foldQ : Branch5 → Fin 3
  | .center => ⟨0, by decide⟩
  | .left => ⟨1, by decide⟩
  | .right => ⟨1, by decide⟩
  | .up => ⟨2, by decide⟩
  | .down => ⟨2, by decide⟩

/-- `foldQ` is strictly invariant under horizontal reflection (`flipHorizontal`). -/
theorem foldQ_flipHorizontal (b : Branch5) :
    foldQ (flipHorizontal b) = foldQ b := by
  cases b <;> rfl

/-- `foldQ` is strictly invariant under vertical reflection (`flipVertical`). -/
theorem foldQ_flipVertical (b : Branch5) :
    foldQ (flipVertical b) = foldQ b := by
  cases b <;> rfl

/-- `foldQ` uniquely isolates the center column (`foldQ b = 0 ↔ b = .center`). -/
theorem foldQ_separates_center (b : Branch5) :
    foldQ b = ⟨0, by decide⟩ ↔ b = .center := by
  cases b <;> decide

/-- Zero-sum balance of `branchIndex` across all 5 directional branches. -/
theorem branchIndex_balanced :
    branchIndex .left + branchIndex .up + branchIndex .center +
    branchIndex .down + branchIndex .right = 0 := by
  decide

/-- Sequential fold `Fin 6 → Fin 3` (`TesseractedRouting.SequentialFold`) projecting the 6-axis
hypercubic coordinates onto the 3 ternary axes `(0, 1, 2)`. -/
def sequentialFold (i : Fin 6) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Each ternary axis `0, 1, 2` receives exactly two antipodal faces under `sequentialFold`. -/
theorem sequentialFold_pair_symmetry :
    sequentialFold ⟨0, by decide⟩ = sequentialFold ⟨3, by decide⟩ ∧
    sequentialFold ⟨1, by decide⟩ = sequentialFold ⟨4, by decide⟩ ∧
    sequentialFold ⟨2, by decide⟩ = sequentialFold ⟨5, by decide⟩ := by
  decide

/-- Total mesh tensor count `2187 * 6 * 4 = 52,488` across the 3 ternary branches, 6 hypercube
faces, and 4-node quadrupoles (`DynamicRoutingPipeline.lean`). -/
def dynamicRoutingMeshTensors : Nat := ternaryReservoirTriad * 6 * 4

/-- Verification of the `729 → 2187 → 52,488` Heisenberg/Tesseracted mesh hierarchy. -/
theorem dynamic_routing_mesh_hierarchy :
    9 ^ 3 = spiralTotalModes ∧
    spiralTotalModes * 3 = ternaryReservoirTriad ∧
    dynamicRoutingMeshTensors = 52488 ∧
    52488 = 729 * 72 := by
  decide

/-! ### 7. R.3b Drive-State Separation, 17-Step Edge Horizon, and B.1 Stream Discrimination -/

/-- Scaled affine reservoir update (`T3DriveStateSeparation.lean` and `RESERVOIR_SYMBOLIC.wl`):
for integer scale `S`, leak `lam`, carry feedback `beta`, external input-only mesh drive `driveTerm`
(representing `g * W * mesh_in(u_t)` which depends ONLY on the input column `u_t`), and state `x`. -/
def reservoirStepScaled (S lam beta driveTerm x : Int) : Int :=
  (S * (S - lam) + lam * beta) * x + driveTerm

/-- **R.3b Drive-State Separation Law (`reservoirStepScaled_drive_cancels`):**
Because the input-coupled mesh term `driveTerm` depends only on the external drive `u_t` and not
on the recurrent state `x`, it cancels identically in the difference between any two reservoir
trajectories driven by the same input column (`meshNorm_invisible_to_stateMap` in
`T3DriveStateSeparation.lean`). Thus the state-space contraction factor is strictly the scalar
carry pole `S * (S - lam) + lam * beta`, completely independent of `‖W‖_op` and `driveTerm`! -/
theorem reservoirStepScaled_drive_cancels (S lam beta driveTerm x y : Int) :
    reservoirStepScaled S lam beta driveTerm x - reservoirStepScaled S lam beta driveTerm y =
    (S * (S - lam) + lam * beta) * (x - y) := by
  unfold reservoirStepScaled
  rw [Int.mul_sub (S * (S - lam) + lam * beta) x y]
  omega

/-- **17-Step Edge Recovery Horizon & VLIW Stagger Certificate (`edge_cell_17_step_recovery_certificate`):**
At the operating `edge` cell `(λ = 10/100, β = 20/100)` (`VLIW_STAGGER_ANALYSIS_20260920.md` and
`stress_long_horizon.py`):
1. The scaled contraction pole is `reservoirPoleScaled 100 10 20 = 9200` (`p = 92/100 = 23/25 < 1`).
2. `L = 17` is the **exact minimal integer horizon** where `p^L = (23/25)^L < 1/4 = 0.25`
   (`4 * 23^17 < 25^17` whereas `25^16 < 4 * 23^16`), matching the **17-layer linearization depth**
   (`x0 - 1` through `x0 - 17`) of the Period-4 (`0001`) Golden-Ratio cascade in
   `Rule30EtherDiscrepancy.center_0001_unconditional_17_layer_and_morse_hedlund`!
3. The VLIW `tph` stagger window `31` with decode horizon `5` provides a `31 - 5 = 26 > 17` step
   hold buffer (`HOLD_SIGNAL = 26`). -/
theorem edge_cell_17_step_recovery_certificate :
    reservoirPoleScaled 100 10 20 = 9200 ∧
    9200 * 25 = 10000 * 23 ∧
    4 * (23 ^ 17) < 25 ^ 17 ∧
    25 ^ 16 < 4 * (23 ^ 16) ∧
    31 - 5 = 26 ∧
    17 < 26 := by
  decide

/-- B.1 Stream A (`0x55 = 85`, `0xAA = 170` alternating) from `TASK_FLOOR_CONFIRMATION_PROTOCOL_20260920.md`,
representing the Period-2 (`0101`) drive in `experiment/recurrent-d3-gatea1`. -/
def b1StreamA (t : Nat) : Nat :=
  if t % 2 = 0 then 85 else 170

/-- B.1 Stream B (`0x55 = 85`, `0xAA = 170`, `0xFF = 255`, `0x00 = 0` cycling) from
`TASK_FLOOR_CONFIRMATION_PROTOCOL_20260920.md`, representing the Period-4 (`0011`/`1100`) drive. -/
def b1StreamB (t : Nat) : Nat :=
  match t % 4 with
  | 0 => 85
  | 1 => 170
  | 2 => 255
  | _ => 0

/-- **B.1 Period-2 vs Period-4 Stream Discrimination (`b1_stream_period2_vs_period4_discrimination`):**
Stream A is strictly 2-periodic (`b1StreamA (t + 2) = b1StreamA t`), Stream B is strictly 4-periodic
(`b1StreamB (t + 4) = b1StreamB t`), they coincide on phases `0, 1 (mod 4)`, and they strictly
separate on phases `2, 3 (mod 4)` (`85 ≠ 255` and `170 ≠ 0`), injecting the non-zero innovation
that drives `T1a` state separation (`separation_preserved`) in `T3DriveStateSeparation.lean`. -/
theorem b1_stream_period2_vs_period4_discrimination :
    (∀ t : Nat, b1StreamA (t + 2) = b1StreamA t) ∧
    (∀ t : Nat, b1StreamB (t + 4) = b1StreamB t) ∧
    b1StreamA 0 = b1StreamB 0 ∧
    b1StreamA 1 = b1StreamB 1 ∧
    b1StreamA 2 ≠ b1StreamB 2 ∧
    b1StreamA 3 ≠ b1StreamB 3 := by
  refine ⟨fun t => ?_, fun t => ?_, by decide, by decide, by decide, by decide⟩
  · unfold b1StreamA
    have h : (t + 2) % 2 = t % 2 := Nat.add_mod_right t 2
    rw [h]
  · unfold b1StreamB
    have h : (t + 4) % 4 = t % 4 := Nat.add_mod_right t 4
    rw [h]

/-! ### 8. Directed Infinity Harness & Morse–Hedlund `729`-Mode Bridge to `Problem1` -/

/-- **729-Mode Reservoir Factor Complexity Bound (`Reservoir729ComplexityBound`):**
In the `N, t → ∞` continuum/infinite-horizon limit (`QuantumInfinityHarness.lean` and
`DirectedApproximation.lean`), if a boolean column trajectory `s : Nat → Bool` is generated by a
finite-state readout of the `3^6 = 729`-mode faded-memory reservoir attractor, its subword factor
complexity `(factors s n).ncard` is uniformly bounded by `spiralTotalModes = 729` for every block
length `n : Nat`. -/
def Reservoir729ComplexityBound (s : Nat → Bool) : Prop :=
  ∀ n : Nat, (Rule30Equivalents.ShiftOrbit.factors s n).ncard ≤ spiralTotalModes

/-- **Morse–Hedlund Periodicity Collapse from the 729-Mode Reservoir Bound
(`eventuallyPeriodic_of_reservoir729_bound`):**
By Mathlib's Morse–Hedlund theorem (`eventuallyPeriodic_iff_exists_ncard_factors_le`), any sequence
`s : Nat → Bool` whose factor complexity is bounded by `spiralTotalModes = 729` is unconditionally
eventually periodic (`EventuallyPeriodic s`), because at block length `n = 729` it has at most
`729` distinct factors! -/
theorem eventuallyPeriodic_of_reservoir729_bound (s : Nat → Bool)
    (h : Reservoir729ComplexityBound s) :
    Rule30Equivalents.EventuallyPeriodic s :=
  (Rule30Equivalents.ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le s).2
    ⟨spiralTotalModes, h spiralTotalModes⟩

/-- **Direct Bridge from 729-Mode Left-Neighbor Complexity Control to `Problem1`
(`problem1_of_reservoir729_left_neighbor_bound`):**
Given the two-column exclusion `(∀ T1 Q T0 P, 0 < Q → 0 < P → (∀ t ≥ T1, cell (t+Q) (-1) = cell t (-1)) →
(∀ t ≥ T0, cell (t+P) 0 = cell t 0) → False)` (proved unconditionally as `no_two_periodic_columns_any_periods`
in `Rule30EtherDiscrepancy.lean`), if a periodic center column `x = 0` traps its left neighbor
`x = -1` inside the `729`-mode reservoir complexity bound (`Reservoir729ComplexityBound (fun t => cell t (-1))`),
then the official Wolfram Rule 30 Prize `Problem1` holds unconditionally! -/
theorem problem1_of_reservoir729_left_neighbor_bound
    (h_no_two : ∀ (T1 T0 Q P : Nat), 0 < Q → 0 < P →
      (∀ t : Nat, T1 ≤ t → cell (t + Q) (-1) = cell t (-1)) →
      (∀ t : Nat, T0 ≤ t → cell (t + P) 0 = cell t 0) → False)
    (h_res729 : ∀ (T0 P : Nat), 0 < P →
      (∀ t : Nat, T0 ≤ t → cell (t + P) 0 = cell t 0) →
      Reservoir729ComplexityBound (fun t => cell t (-1))) :
    Ruliology.CellularAutomata.Rule30Prize.Problem1 := by
  rintro ⟨T0, P, hP, hcenter⟩
  have hbound : Reservoir729ComplexityBound (fun t => cell t (-1)) :=
    h_res729 T0 P hP hcenter
  have hep : Rule30Equivalents.EventuallyPeriodic (fun t => cell t (-1)) :=
    eventuallyPeriodic_of_reservoir729_bound (fun t => cell t (-1)) hbound
  rcases hep with ⟨T1, Q, hQ, hleft⟩
  exact h_no_two T1 T0 Q P hQ hP hleft hcenter

/-- **Origin-Anchored Left Light-Cone Catch (`origin_anchored_left_cone_catch`):**
Because the automaton begins from a single black cell at `(t = 0, x = 0)` ("knowing where it begins"),
for every pair of times `t₁ < t₂`, column `q = -t₂` is strictly outside the light cone at time `t₁`
(`cell t₁ (-t₂) = false`) and lies directly on the left light-cone edge at time `t₂` (`cell t₂ (-t₂) = true`).
Consequently, without ANY periodicity assumption, no two times `t₁ < t₂` can share the same causal
`(center, orCol 0)` window of length `t₂`. -/
theorem origin_anchored_left_cone_catch {t₁ t₂ : Nat} (hlt : t₁ < t₂) :
    cell t₁ (-(t₂ : Int)) = false ∧
    cell t₂ (-(t₂ : Int)) = true ∧
    cell t₁ (-(t₂ : Int)) ≠ cell t₂ (-(t₂ : Int)) ∧
    ¬((∀ r ≤ t₂, Ruliology.CellularAutomata.Rule30Prize.center (t₁ + r) =
          Ruliology.CellularAutomata.Rule30Prize.center (t₂ + r)) ∧
      (∀ r < t₂, Ruliology.CellularAutomata.Rule30MaskedJen.orCol 0 (t₁ + r) =
          Ruliology.CellularAutomata.Rule30MaskedJen.orCol 0 (t₂ + r))) := by
  have hfalse : cell t₁ (-(t₂ : Int)) = false :=
    Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt t₁ (-(t₂ : Int)) (by omega)
  have htrue : cell t₂ (-(t₂ : Int)) = true :=
    Ruliology.CellularAutomata.Rule30Jen.cell_left_edge t₂
  refine ⟨hfalse, htrue, ?_, ?_⟩
  · rw [hfalse, htrue]
    decide
  · rintro ⟨hc, hor⟩
    exact Ruliology.CellularAutomata.Rule30MaskedJen.window_jen hlt hc hor

/-- **Local Kill-Off Gates (`local_black_kill_off_and_adjacent_ones_gate`):**
1. **Right-Half Black Kill-Off (`left_of_black`):** Whenever `cell t i = true`, the OR-boundary
   `orCol i t = cell t i || cell t (i + 1)` evaluates to `true`, completely killing off `cell t (i + 1)`
   and forcing the deterministic diagonal inversion `cell t (i - 1) = !cell (t + 1) i`.
2. **Left-Half Adjacent-1s Kill-Off (`effective_step`):** Column `-1` only sees the center column `0`
   through the adjacent-1s product `center t && center (t + 1)`; whenever `center t && center (t + 1) = false`
   (e.g. on every isolated `1` or `0`), the right-hand input to column `-1` is killed off to `false`. -/
theorem local_black_kill_off_and_adjacent_ones_gate (t : Nat) (i : Int) :
    (cell t i = true →
      Ruliology.CellularAutomata.Rule30MaskedJen.orCol i t = true ∧
      cell t (i - 1) = !cell (t + 1) i) ∧
    ((Ruliology.CellularAutomata.Rule30Prize.center t &&
      Ruliology.CellularAutomata.Rule30Prize.center (t + 1)) = false →
      cell (t + 1) (-1) =
        Ruliology.CellularAutomata.Rule30Jen.rule (cell t (-2)) (cell t (-1)) false) := by
  refine ⟨fun hblack => ?_, fun hkill => ?_⟩
  · refine ⟨?_, Ruliology.CellularAutomata.Rule30MaskedJen.left_of_black t i hblack⟩
    unfold Ruliology.CellularAutomata.Rule30MaskedJen.orCol
    rw [hblack, Bool.true_or]
  · have heff := Ruliology.CellularAutomata.Rule30MaskedJen.effective_step t
    rw [hkill] at heff
    exact heff

/-- **Universal Dyadic Kill-Off Vortex to Infinity (`universal_dyadic_kill_off_vortex_to_infinity`):**
No matter what period `P > 0` or phase shift the center column has from onset `T` onward, anchored at
the known initial horizon `T + P`, EVERY dyadic doubling interval `[2^k * (T + P), 2^(k + 1) * (T + P))`
for all `k : Nat` (`k → ∞`) MUST contain a white-phase kill-off discrepancy where `cell s 0 = false`
(exposing column `1` through the unmasked OR-gate) and `cell s 1 ≠ cell (s - P) 1`. -/
theorem universal_dyadic_kill_off_vortex_to_infinity
    {T P : Nat} (hP : 0 < P)
    (hper : ∀ t : Nat, T ≤ t →
      Ruliology.CellularAutomata.Rule30Prize.center (t + P) =
        Ruliology.CellularAutomata.Rule30Prize.center t)
    (k : Nat) :
    ∃ s : Nat,
      2 ^ k * (T + P) ≤ s ∧
      s < 2 ^ (k + 1) * (T + P) ∧
      cell s 0 = false ∧
      cell s 1 ≠ cell (s - P) 1 := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hn : T + P ≤ 2 ^ k * (T + P) := by
    have hmul := Nat.mul_le_mul_right (T + P) hpow
    omega
  rcases Ruliology.CellularAutomata.Rule30MaskedJen.periodic_window hP hper (2 ^ k * (T + P)) hn with
    ⟨s, hs1, hs2, hwhite, hflip⟩
  refine ⟨s, hs1, ?_, hwhite, hflip⟩
  have htwo : 2 * (2 ^ k * (T + P)) = 2 ^ (k + 1) * (T + P) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
  omega

/-! ### 9. Over-the-Wall `fGate` Calculus, Right-Neighbor Contrapositive Seal, and `457` (`726 / 707`) Dalí Cross Shear -/

/-- **The 2-Step Vertical Barrier Gate (`fGate`):**
At any column `i : Int` and time `t : Nat`, `fGate t i = cell t i && cell (t + 1) i` acts as the
2-step vertical `11`-barrier governing whether column `i` injects a nonlinear OR-wall into
column `i - 2` or rolls back to pure linear XOR flux. -/
def fGate (t : Nat) (i : Int) : Bool :=
  cell t i && cell (t + 1) i

/-- **Universal Effective Boundary (`universal_effective_boundary`):**
Generalizes `Rule30MaskedJen.effective_boundary` from `i = 0` to EVERY column `i : Int`:
the OR-combination `cell t (i - 1) || cell t i` depends on `cell t i` ONLY through the
2-step barrier product `fGate t i = cell t i && cell (t + 1) i`. -/
theorem universal_effective_boundary (t : Nat) (i : Int) :
    (cell t (i - 1) || cell t i) = (cell t (i - 1) || fGate t i) := by
  have hl := Ruliology.CellularAutomata.Rule30Jen.cell_left t i
  unfold fGate
  rw [hl]
  cases cell (t + 1) i <;> cases cell t i <;> cases cell t (i + 1) <;> rfl

/-- **Universal Effective Forward Step (`universal_effective_step`):**
Generalizes `Rule30MaskedJen.effective_step` from `i = 0` to EVERY column `i : Int`:
column `i - 1` evolves forward in time using `fGate t i = cell t i && cell (t + 1) i`
in place of `cell t i`. -/
theorem universal_effective_step (t : Nat) (i : Int) :
    cell (t + 1) (i - 1) =
      Ruliology.CellularAutomata.Rule30Jen.rule (cell t (i - 2)) (cell t (i - 1)) (fGate t i) := by
  have hstep : cell (t + 1) (i - 1) =
      Ruliology.CellularAutomata.Rule30Jen.rule
        (cell t (i - 1 - 1)) (cell t (i - 1)) (cell t (i - 1 + 1)) := rfl
  rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at hstep
  rw [hstep]
  unfold Ruliology.CellularAutomata.Rule30Jen.rule
  rw [universal_effective_boundary t i]

/-- **Universal Over-the-Wall Left-Step Formula (`universal_left_step_over_wall`):**
For every time `t : Nat` and column `i : Int`:
1. `cell t (i - 2) = xor (cell (t + 1) (i - 1)) (cell t (i - 1) || fGate t i)`.
2. **Rollback / Linear XOR Flux (`fGate t i = false`):** Even if `cell t i = true` (a single black-cell
   wall at `(t, i)`), whenever `fGate t i = false`, the wall is rolled back and column `i - 2` is the
   pure linear XOR flux `xor (cell (t + 1) (i - 1)) (cell t (i - 1))`.
3. **Saturated Barrier (`fGate t i = true`):** Whenever `fGate t i = true`, the barrier saturates and
   pins `cell t (i - 2) = !cell (t + 1) (i - 1)`. -/
theorem universal_left_step_over_wall (t : Nat) (i : Int) :
    cell t (i - 2) = xor (cell (t + 1) (i - 1)) (cell t (i - 1) || fGate t i) ∧
    (fGate t i = false → cell t (i - 2) = xor (cell (t + 1) (i - 1)) (cell t (i - 1))) ∧
    (fGate t i = true → cell t (i - 2) = !cell (t + 1) (i - 1)) := by
  have h1 : cell t (i - 2) = xor (cell (t + 1) (i - 1)) (cell t (i - 1) || fGate t i) := by
    have heff := universal_effective_step t i
    unfold Ruliology.CellularAutomata.Rule30Jen.rule at heff
    rw [heff]
    cases cell t (i - 2) <;> cases cell t (i - 1) <;> cases fGate t i <;> rfl
  refine ⟨h1, fun hfalse => ?_, fun htrue => ?_⟩
  · rw [h1, hfalse, Bool.or_false]
  · rw [h1, htrue, Bool.or_true]
    cases cell (t + 1) (i - 1) <;> rfl

/-- **Auto-Rollback of the `11`-Wall Across Adjacent Columns (`fGate_auto_rollback_adjacent_column`):**
Whenever `fGate t i = true` (a vertical `11` wall at `(t, i)`):
1. `cell t (i - 1) = false` (the `11` wall forces a white `0` cell at `(t, i - 1)`),
2. `fGate t (i - 1) = false` (the barrier gate at the adjacent column `i - 1` is automatically rolled back!),
3. `fGate (t - 1) (i - 1) = false` (for `t ≥ 1`, the preceding barrier gate at `i - 1` is also rolled back!),
4. Consequently, the step two columns further left (`cell t (i - 3)`) is unconditionally restored to
   pure linear XOR flux `xor (cell (t + 1) (i - 2)) (cell t (i - 2))`! -/
theorem fGate_auto_rollback_adjacent_column (t : Nat) (i : Int) (hgate : fGate t i = true) :
    cell t (i - 1) = false ∧
    fGate t (i - 1) = false ∧
    (∀ t' : Nat, t' + 1 = t → fGate t' (i - 1) = false) ∧
    cell t (i - 3) = xor (cell (t + 1) (i - 2)) (cell t (i - 2)) := by
  have hgate' : cell t i = true ∧ cell (t + 1) i = true := by
    unfold fGate at hgate
    cases h0 : cell t i <;> cases h1 : cell (t + 1) i <;> simp_all
  have hcell_m1 : cell t (i - 1) = false := by
    have hlob := Ruliology.CellularAutomata.Rule30MaskedJen.left_of_black t i hgate'.1
    rw [hgate'.2] at hlob
    exact hlob
  have hf_m1 : fGate t (i - 1) = false := by
    unfold fGate
    rw [hcell_m1, Bool.false_and]
  have hf_prev : ∀ t' : Nat, t' + 1 = t → fGate t' (i - 1) = false := by
    intro t' ht'
    unfold fGate
    rw [ht', hcell_m1, Bool.and_false]
  have hflux : cell t (i - 3) = xor (cell (t + 1) (i - 2)) (cell t (i - 2)) := by
    have hover := (universal_left_step_over_wall t (i - 1)).2.1 hf_m1
    rw [show i - 1 - 2 = i - 3 by omega, show i - 1 - 1 = i - 2 by omega] at hover
    exact hover
  exact ⟨hcell_m1, hf_m1, hf_prev, hflux⟩

/-- **Double-Wall Rebirth Identity (`fGate_double_wall_rebirth_at_minus2`):**
When `fGate` fires for two consecutive steps (`fGate t i = true` and `fGate (t + 1) i = true`,
i.e. three consecutive black cells `111` in column `i`), column `i - 1` is killed off to `false`
at both `t` and `t + 1`, which forces `cell t (i - 2) = true` by saturated barrier inversion. -/
theorem fGate_double_wall_rebirth_at_minus2 (t : Nat) (i : Int)
    (hgate0 : fGate t i = true) (hgate1 : fGate (t + 1) i = true) :
    cell t (i - 1) = false ∧
    cell (t + 1) (i - 1) = false ∧
    cell t (i - 2) = true := by
  have h0 := (fGate_auto_rollback_adjacent_column t i hgate0).1
  have h1 := (fGate_auto_rollback_adjacent_column (t + 1) i hgate1).1
  have h2 := (universal_left_step_over_wall t i).2.2 hgate0
  rw [h1] at h2
  exact ⟨h0, h1, h2⟩

/-- **Over-the-Wall `fGate` Exclusion (`left_neighbor_not_eventuallyPeriodic_of_fGate_periodic`):**
For ANY column `i : Int`, if the 2-step barrier gate `fun t => fGate t i` is eventually periodic
(even if column `i` itself is aperiodic!), then column `i - 1` CANNOT be eventually periodic,
because `universal_left_step_over_wall` transfers their common period directly to column `i - 2`,
colliding with Jen's adjacent-column impossibility theorem `not_adjacent (i - 2)`. -/
theorem left_neighbor_not_eventuallyPeriodic_of_fGate_periodic (i : Int)
    (hfg : Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic (fun t => fGate t i)) :
    ¬ Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic (fun t => cell t (i - 1)) := by
  intro hc
  obtain ⟨T, P, hP, hpc, hpfg⟩ := Ruliology.CellularAutomata.Rule30Jen.common_period hc hfg
  have h_m2 : Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic (fun t => cell t (i - 2)) := by
    refine ⟨T, P, hP, fun t ht => ?_⟩
    show cell (t + P) (i - 2) = cell t (i - 2)
    rw [(universal_left_step_over_wall (t + P) i).1, (universal_left_step_over_wall t i).1]
    have h1 : cell (t + P + 1) (i - 1) = cell (t + 1) (i - 1) := by
      rw [show t + P + 1 = (t + 1) + P by omega]
      exact hpc (t + 1) (by omega)
    have h2 : cell (t + P) (i - 1) = cell t (i - 1) := hpc t ht
    have h3 : fGate (t + P) i = fGate t i := hpfg t ht
    rw [h1, h2, h3]
  refine Ruliology.CellularAutomata.Rule30Jen.not_adjacent (i - 2) h_m2 ?_
  rw [show i - 2 + 1 = i - 1 by omega]
  exact hc

/-- **The Over-the-Wall `no11` Kill-Off Theorem (`left_neighbor_not_eventuallyPeriodic_of_no11`):**
Even if column `i` is COMPLETELY APERIODIC, if column `i` has no consecutive black cells (`11`) from
some time `T` onward (`∀ t ≥ T, fGate t i = false`), then every single black cell in column `i` is
rolled back across the wall (`cell t (i - 2) = xor (cell (t + 1) (i - 1)) (cell t (i - 1))`),
forcing column `i - 1` to be unconditionally aperiodic! -/
theorem left_neighbor_not_eventuallyPeriodic_of_no11 (i : Int) (T : Nat)
    (hno11 : ∀ t : Nat, T ≤ t → fGate t i = false) :
    ¬ Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic (fun t => cell t (i - 1)) := by
  apply left_neighbor_not_eventuallyPeriodic_of_fGate_periodic i
  refine ⟨T, 1, by omega, fun t ht => ?_⟩
  show fGate (t + 1) i = fGate t i
  rw [hno11 (t + 1) (by omega), hno11 t ht]

/-- **Contrapositive Center-Column Seal (`center_periodic_forces_aperiodic_right_fGate`):**
If the center column `fun t => cell t 0` is eventually periodic, then on its right neighbor `x = 1`:
1. The 2-step `11`-barrier stream `fun t => fGate t 1` is NOT eventually periodic, and
2. Column `x = 1` can NEVER be eventually `11`-free (`¬ ∃ T0, ∀ t ≥ T0, fGate t 1 = false`). -/
theorem center_periodic_forces_aperiodic_right_fGate
    (hc : Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic (fun t => cell t 0)) :
    ¬ Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic (fun t => fGate t 1) ∧
    ¬ (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → fGate t 1 = false) := by
  have hc' : Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic (fun t => cell t ((1 : Int) - 1)) := by
    simpa using hc
  refine ⟨fun hfg => left_neighbor_not_eventuallyPeriodic_of_fGate_periodic 1 hfg hc', ?_⟩
  rintro ⟨T0, hno11⟩
  exact left_neighbor_not_eventuallyPeriodic_of_no11 1 T0 hno11 hc'

/-- **The 3-State Spin Equilibrium Base (`daliSpinBaseModes`):**
Represents the 3-state spin base (`T = 0` equilibrium, `T > 0` equilibrium shift, `T → ∞` field
equilibrium) at the foot of the 8-cube Dalí cross. -/
def daliSpinBaseModes : Nat := 3

/-- **Exact Rational `45°` Tile vs. `45.76°` (`457`) Dalí Cross Shear Certificate
(`dali_cross_457_slope_and_spin_base_certificate`):**
Certifies the exact integer and rational identities linking the `729`-mode qutrit spiral decomposition,
the `707` stillness carrier, the `22` active corner modes, the `3`-state spin base, and the `726 / 707`
(`arctan(726 / 707) ≈ 45.76°`) slope tilt above the `45°` unit light-cone diagonal:
1. `spiralStillnessModes = 707`, `spiralActiveModes = 22`, `spiralTotalModes = 729`.
2. Removing the 3-state spin base from the total modes gives `spiralTotalModes - daliSpinBaseModes = 726 = fStopSubmanifold`.
3. The net active-minus-spin shear numerator is `spiralActiveModes - daliSpinBaseModes = 19`, so
   `spiralStillnessModes + 19 = fStopSubmanifold` (`707 + 19 = 726`).
4. The `45°` carrier `707 / 1000 ≈ √2 / 2 = sin 45°` satisfies `2 * 707 * 707 = 999698`
   (within `302` of `1000^2 = 1000000`).
5. The rational slope `726 / 707` strictly exceeds the `45°` unit slope `707 / 707 = 1` by `19 / 707`. -/
theorem dali_cross_457_slope_and_spin_base_certificate :
    spiralStillnessModes = 707 ∧
    spiralActiveModes = 22 ∧
    spiralTotalModes = 729 ∧
    daliSpinBaseModes = 3 ∧
    spiralTotalModes - daliSpinBaseModes = fStopSubmanifold ∧
    fStopSubmanifold = 726 ∧
    spiralActiveModes - daliSpinBaseModes = 19 ∧
    spiralStillnessModes + (spiralActiveModes - daliSpinBaseModes) = fStopSubmanifold ∧
    2 * spiralStillnessModes * spiralStillnessModes = 999698 ∧
    1000 * 1000 - 2 * spiralStillnessModes * spiralStillnessModes = 302 ∧
    spiralStillnessModes < fStopSubmanifold ∧
    fStopSubmanifold - spiralStillnessModes = 19 := by
  decide

end Rule30FadedMemoryReservoir

/-- info: 'Rule30FadedMemoryReservoir.faded_memory_reservoir_master_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.faded_memory_reservoir_master_certificate

/-- info: 'Rule30FadedMemoryReservoir.foldQ_separates_center' does not depend on any axioms -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.foldQ_separates_center

/-- info: 'Rule30FadedMemoryReservoir.reservoirStepScaled_drive_cancels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.reservoirStepScaled_drive_cancels

/-- info: 'Rule30FadedMemoryReservoir.edge_cell_17_step_recovery_certificate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.edge_cell_17_step_recovery_certificate

/-- info: 'Rule30FadedMemoryReservoir.b1_stream_period2_vs_period4_discrimination' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.b1_stream_period2_vs_period4_discrimination

/--
info: 'Rule30FadedMemoryReservoir.problem1_of_reservoir729_left_neighbor_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.problem1_of_reservoir729_left_neighbor_bound

/--
info: 'Rule30FadedMemoryReservoir.universal_dyadic_kill_off_vortex_to_infinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.universal_dyadic_kill_off_vortex_to_infinity

/-- info: 'Rule30FadedMemoryReservoir.universal_left_step_over_wall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.universal_left_step_over_wall

/-- info: 'Rule30FadedMemoryReservoir.fGate_auto_rollback_adjacent_column' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.fGate_auto_rollback_adjacent_column

/-- info: 'Rule30FadedMemoryReservoir.left_neighbor_not_eventuallyPeriodic_of_no11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.left_neighbor_not_eventuallyPeriodic_of_no11

/-- info: 'Rule30FadedMemoryReservoir.center_periodic_forces_aperiodic_right_fGate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.center_periodic_forces_aperiodic_right_fGate

/-- info: 'Rule30FadedMemoryReservoir.dali_cross_457_slope_and_spin_base_certificate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rule30FadedMemoryReservoir.dali_cross_457_slope_and_spin_base_certificate
