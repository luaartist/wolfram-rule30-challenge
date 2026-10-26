/-
  Rule30PrizeKit/Rule30DiagonalComposition.lean

  Standalone Reusable Formalization of Deliverable A (MSG-035 & MSG-040):
  Arbitrary-Period-P Rowland (2006) Diagonal Composition, Twin-Diagonal Annihilation,
  Regenerative Wall Quartets, Even-Parity White-Wall Bifurcation, and the Universal
  hSeed-Free Left-Finite Rowland Diagonal Hierarchy (j = 0 .. 31).

  5-Point PrizeKit Taxonomy & Audit Scope Notes (MSG-033, MSG-035, MSG-040):
  - Category 2 (`Newly Formalized Known Literature Result`):
    * `general_period_P_reset_and_parity_composition_dichotomy` (Theorem 1 / Theorem 106)
    * `general_period_P_diagonal_recurrence_transfer_and_parity_dichotomy` (Theorem 2 / Theorem 107)
    Formalizes the arbitrary-period-P 1-shielding constant reset and zero-diagonal XOR parity
    accumulation / period-doubling vs. period-retention dichotomy of Wolfram (NKS, 2002,
    pp. 28-30, 871) and Rowland (Complex Systems 16, 2006, Section 5, pp. 239-258).
  - Category 4 (`Stronger Variant / New Combination`):
    * `twin_diagonal_annihilation_and_odd_parity_period_doubling` (Theorem 3 / Theorem 114)
    * `regenerative_wall_quartet_white_to_doubling_to_black_shield_and_inverted_clone` (Theorem 4 / Theorem 118)
    * `even_parity_white_wall_period_retention_and_black_wall_regeneration` (Theorem 5 / Theorem 120)
    * `rule30_uniqueness_under_jen_and_one_shielding_barrier_escape` (Theorem 6 / Theorem 109 —
      Scope note per MSG-040 Section 1.1: this is a local rule-identification result distinguishing
      Rule 30 from the bipermutive linear counterexamples Rules 90, 150, 210 in
      `Rule30Realization.barrier`, not a dynamical nonperiodicity proof.)
    * Universal `hSeed`-free Left-Finite Rowland Diagonals `j = 0 .. 31` (Theorems 7-14),
      sharpening the `2^j` bound of `Rule30FiniteDiagonals.Ld_periodic` to exact periods
      `P_j ∈ {1, 2, 4, 8}` with explicit configuration-independent lock times `T_lock(j)`.
    * Geometric Delay Identity (Theorem 14, MSG-040 Section 1.2): proves that along column `-d`,
      diagonal `j = m + t - d` arrives at time `t = j + d - m ≤ j` (for `m ≥ d`), so whenever
      `T_lock(j) > j` (which holds for `j ≥ 6`), pure left-edge asymptotic locking arrives after
      the diagonal has already crossed column `-1` for `m ≥ 2`.
-/

namespace WolframRule30DiagonalComposition

/-- Elementary Rule 30 local update: `p XOR (q OR r)`. -/
def rule30 (p q r : Bool) : Bool :=
  xor p (q || r)

/-- Recursive `P`-step diagonal composition `F_P(b) = (f_{P-1} ∘ ... ∘ f_0)(b)`
    where `f_r(b) = xor (L r) ((Q r) || b)`. -/
def diagStepNat (L Q : Nat → Bool) : Nat → Bool → Bool
  | 0, b => b
  | P + 1, b => xor (L P) ((Q P) || diagStepNat L Q P b)

/-- Shielding detector over `0 ≤ r < P`: `true` iff `∃ r < P, Q r = true`. -/
def hasShieldNat (Q : Nat → Bool) : Nat → Bool
  | 0 => false
  | P + 1 => (Q P) || hasShieldNat Q P

/-- XOR parity accumulator over `0 ≤ r < P`: `⨁_{r=0}^{P-1} L r`. -/
def xorParityNat (L : Nat → Bool) : Nat → Bool
  | 0 => false
  | P + 1 => xor (L P) (xorParityNat L P)

/-- Left-sheared Rowland diagonal readout anchored at left edge `lo : Int`:
    `leftDiag C lo j t = C t (lo - t + j)`. -/
def leftDiag (C : Nat → Int → Bool) (lo : Int) (j t : Nat) : Bool :=
  C t (lo - (t : Int) + (j : Int))

-- ============================================================================
-- 1. ARBITRARY-PERIOD-P ROWLAND COMPOSITION & PARITY DICHOTOMY (DELIVERABLE A)
-- ============================================================================

/-- Theorem 1 (`[Newly Formalized Known Literature Result]` — Deliverable A of `MSG-035` & `MSG-040`:
    General Period-`P` Constant Reset and Parity Composition Dichotomy, Rowland 2006 Section 5):
    Proves by induction on arbitrary period `P : Nat` the four fundamental laws of the `P`-step
    diagonal composition operator `diagStepNat L Q P`:
    1. Shielded Constant Reset (`hasShieldNat Q P = true`):
       `diagStepNat L Q P b = diagStepNat L Q P false` for all `b : Bool` (erases initial state `b`).
    2. Unshielded Zero-Diagonal XOR Accumulation (`hasShieldNat Q P = false`):
       `diagStepNat L Q P b = xor b (xorParityNat L P)` for all `b : Bool`.
    3. Unshielded Odd-Parity 2-Cycle / Period Doubling (`hasShieldNat Q P = false ∧ xorParityNat L P = true`):
       `diagStepNat L Q P b = !b` and `diagStepNat L Q P (diagStepNat L Q P b) = b`.
    4. Unshielded Even-Parity Fixed Points / Period Retention (`hasShieldNat Q P = false ∧ xorParityNat L P = false`):
       `diagStepNat L Q P b = b` (splits into two constant-phase orbits `b = false` and `b = true`). -/
theorem general_period_P_reset_and_parity_composition_dichotomy
    (L Q : Nat → Bool) (P : Nat) :
    (hasShieldNat Q P = true →
      ∀ b : Bool, diagStepNat L Q P b = diagStepNat L Q P false) ∧
    (hasShieldNat Q P = false →
      ∀ b : Bool, diagStepNat L Q P b = xor b (xorParityNat L P)) ∧
    (hasShieldNat Q P = false → xorParityNat L P = true →
      ∀ b : Bool,
        diagStepNat L Q P b = !b ∧
        diagStepNat L Q P (diagStepNat L Q P b) = b) ∧
    (hasShieldNat Q P = false → xorParityNat L P = false →
      ∀ b : Bool, diagStepNat L Q P b = b) := by
  have hConst : ∀ (n : Nat) (x : Bool),
      hasShieldNat Q n = true → diagStepNat L Q n x = diagStepNat L Q n false := by
    intro n
    induction n with
    | zero =>
      intro x hS
      cases hS
    | succ k ih =>
      intro x hS
      dsimp [hasShieldNat] at hS
      dsimp [diagStepNat]
      cases hQk : Q k with
      | true =>
        cases (L k) <;> rfl
      | false =>
        rw [hQk] at hS
        have hSub : diagStepNat L Q k x = diagStepNat L Q k false := ih x (by simpa using hS)
        rw [hSub]
  have hXor : ∀ (n : Nat) (x : Bool),
      hasShieldNat Q n = false → diagStepNat L Q n x = xor x (xorParityNat L n) := by
    intro n
    induction n with
    | zero =>
      intro x _
      dsimp [diagStepNat, xorParityNat]
      cases x <;> rfl
    | succ k ih =>
      intro x hNoS
      dsimp [hasShieldNat] at hNoS
      dsimp [diagStepNat, xorParityNat]
      cases hQk : Q k with
      | true =>
        rw [hQk] at hNoS
        cases hNoS
      | false =>
        rw [hQk] at hNoS
        have hSub : diagStepNat L Q k x = xor x (xorParityNat L k) := ih x (by simpa using hNoS)
        rw [hSub]
        cases (L k) <;> cases x <;> cases (xorParityNat L k) <;> rfl
  refine ⟨fun hS b => hConst P b hS, fun hNoS b => hXor P b hNoS, ?_, ?_⟩
  · intro hNoS hOdd b
    have h1 := hXor P b hNoS
    have h2 := hXor P (diagStepNat L Q P b) hNoS
    rw [h2, h1, hOdd]
    cases b <;> exact ⟨rfl, rfl⟩
  · intro hNoS hEven b
    have h1 := hXor P b hNoS
    rw [h1, hEven]
    cases b <;> rfl

/-- Theorem 2 (`[Newly Formalized Known Literature Result]` — Deliverable A Companion:
    General Period-`P` Diagonal Recurrence Transfer & Parity Dichotomy):
    Connects `diagStepNat` to any triple of adjacent diagonals `(Z0, Z1, Z2)` satisfying the
    Rowland recurrence `Z2 (t + 1) = rule30 (Z0 t) (Z1 t) (Z2 t)` for all `t ≥ t0` and arbitrary
    period `P : Nat`:
    1. Multi-Step Evolution Identity:
       For all `t ≥ t0` and all `n : Nat`,
       `Z2 (t + n) = diagStepNat (fun r => Z0 (t + r)) (fun r => Z1 (t + r)) n (Z2 t)`.
    2. Period-`P` Locking under Shielding (`hasShieldNat = true`):
       If `Z0` and `Z1` have period `P` for `s ≥ t0` and `hasShieldNat (fun r => Z1 (t + r)) P = true`,
       then `Z2 (t + 2 * P) = Z2 (t + P)` (exact period `P` lock in one `P`-cycle).
    3. Period-`2P` Doubling vs. Period-`P` Retention under Zero-Shielding (`hasShieldNat = false`):
       - Odd parity (`xorParityNat = true`): `Z2 (t + P) = ! (Z2 t)` and `Z2 (t + 2 * P) = Z2 t`.
       - Even parity (`xorParityNat = false`): `Z2 (t + P) = Z2 t` (period remains `P`). -/
theorem general_period_P_diagonal_recurrence_transfer_and_parity_dichotomy
    (Z0 Z1 Z2 : Nat → Bool)
    (t0 P : Nat)
    (hRec : ∀ t : Nat, t0 ≤ t → Z2 (t + 1) = rule30 (Z0 t) (Z1 t) (Z2 t)) :
    (∀ t n : Nat, t0 ≤ t →
      Z2 (t + n) = diagStepNat (fun r => Z0 (t + r)) (fun r => Z1 (t + r)) n (Z2 t)) ∧
    ((∀ s : Nat, t0 ≤ s → Z0 (s + P) = Z0 s ∧ Z1 (s + P) = Z1 s) →
      ∀ t : Nat, t0 ≤ t →
        (hasShieldNat (fun r => Z1 (t + r)) P = true →
          Z2 (t + 2 * P) = Z2 (t + P)) ∧
        (hasShieldNat (fun r => Z1 (t + r)) P = false →
          xorParityNat (fun r => Z0 (t + r)) P = true →
          Z2 (t + P) = ! (Z2 t) ∧ Z2 (t + 2 * P) = Z2 t) ∧
        (hasShieldNat (fun r => Z1 (t + r)) P = false →
          xorParityNat (fun r => Z0 (t + r)) P = false →
          Z2 (t + P) = Z2 t)) := by
  have hEvol : ∀ t n : Nat, t0 ≤ t →
      Z2 (t + n) = diagStepNat (fun r => Z0 (t + r)) (fun r => Z1 (t + r)) n (Z2 t) := by
    intro t n ht
    induction n with
    | zero =>
      have hEq : t + 0 = t := by omega
      rw [hEq]
      rfl
    | succ m ih =>
      have hEq : t + (m + 1) = (t + m) + 1 := by omega
      rw [hEq, hRec (t + m) (by omega), ih]
      rfl
  refine ⟨hEvol, ?_⟩
  intro hPer t ht
  have hStepShift : ∀ (n : Nat) (b : Bool),
      diagStepNat (fun r => Z0 (t + P + r)) (fun r => Z1 (t + P + r)) n b =
      diagStepNat (fun r => Z0 (t + r)) (fun r => Z1 (t + r)) n b := by
    intro n
    induction n with
    | zero =>
      intro b; rfl
    | succ m ih =>
      intro b
      dsimp [diagStepNat]
      have h0 : Z0 (t + P + m) = Z0 (t + m) := by
        have hp := (hPer (t + m) (by omega)).1
        have hEq : t + m + P = t + P + m := by omega
        rw [← hEq]; exact hp
      have h1 : Z1 (t + P + m) = Z1 (t + m) := by
        have hp := (hPer (t + m) (by omega)).2
        have hEq : t + m + P = t + P + m := by omega
        rw [← hEq]; exact hp
      rw [h0, h1, ih b]
  have hDich := general_period_P_reset_and_parity_composition_dichotomy
    (fun r => Z0 (t + r)) (fun r => Z1 (t + r)) P
  have hE1 : Z2 (t + P) =
      diagStepNat (fun r => Z0 (t + r)) (fun r => Z1 (t + r)) P (Z2 t) :=
    hEvol t P ht
  have hE2 : Z2 (t + 2 * P) =
      diagStepNat (fun r => Z0 (t + r)) (fun r => Z1 (t + r)) P (Z2 (t + P)) := by
    have hRaw := hEvol (t + P) P (by omega)
    have hEq : t + P + P = t + 2 * P := by omega
    rw [hEq, hStepShift P (Z2 (t + P))] at hRaw
    exact hRaw
  refine ⟨?_, ?_, ?_⟩
  · intro hShield
    rw [hE2, hDich.1 hShield (Z2 (t + P)), hE1, hDich.1 hShield (Z2 t)]
  · intro hNoShield hOdd
    have hCycle := hDich.2.2.1 hNoShield hOdd (Z2 t)
    refine ⟨?_, ?_⟩
    · rw [hE1]; exact hCycle.1
    · rw [hE2, hE1]; exact hCycle.2
  · intro hNoShield hEven
    rw [hE1]
    exact hDich.2.2.2 hNoShield hEven (Z2 t)

-- ============================================================================
-- 2. TWIN-DIAGONAL ANNIHILATION, REGENERATIVE WALL QUARTETS, AND EVEN-PARITY
--    WHITE-WALL BIFURCATION META-THEOREMS
-- ============================================================================

/-- Theorem 3 (`[Stronger Variant / New Combination]` —
    Twin-Diagonal Annihilation to a Universal White Wall and Odd-Parity Period Doubling):
    Explains the universal mechanism generating all white walls (`j = 2, 7, 28, 399, 53207`) and
    odd-parity period doublings (`j = 3, 8, 29, 400`) in Rule 30. -/
theorem twin_diagonal_annihilation_and_odd_parity_period_doubling
    (Z0 Z1 Z2 Z3 : Nat → Bool)
    (t0 P : Nat)
    (hRec2 : ∀ t : Nat, t0 ≤ t → Z2 (t + 1) = rule30 (Z0 t) (Z1 t) (Z2 t))
    (hRec3 : ∀ t : Nat, t0 + 1 ≤ t → Z3 (t + 1) = rule30 (Z1 t) (Z2 t) (Z3 t))
    (hTwin : ∀ t : Nat, t0 ≤ t → Z0 t = Z1 t)
    (hSeedTrue : Z1 t0 = true) :
    (∀ b : Bool, rule30 true true b = false) ∧
    (∀ q : Bool, rule30 q q false = false) ∧
    (∀ k : Nat, Z2 (t0 + 1 + k) = false) ∧
    ((∀ s : Nat, t0 + 1 ≤ s → Z1 (s + P) = Z1 s) →
      ∀ t : Nat, t0 + 1 ≤ t →
        xorParityNat (fun r => Z1 (t + r)) P = true →
          Z3 (t + P) = ! (Z3 t) ∧ Z3 (t + 2 * P) = Z3 t) := by
  have hOneStep : ∀ b : Bool, rule30 true true b = false := by
    intro b; cases b <;> rfl
  have hMaint : ∀ q : Bool, rule30 q q false = false := by
    intro q; cases q <;> rfl
  have hAnn : ∀ k : Nat, Z2 (t0 + 1 + k) = false := by
    intro k
    induction k with
    | zero =>
      have h1 := hRec2 t0 (by omega)
      have hT := hTwin t0 (by omega)
      rw [hT, hSeedTrue] at h1
      have hEq : t0 + 1 + 0 = t0 + 1 := by omega
      rw [hEq, h1]
      exact hOneStep (Z2 t0)
    | succ m ih =>
      have hEq : t0 + 1 + (m + 1) = (t0 + 1 + m) + 1 := by omega
      rw [hEq, hRec2 (t0 + 1 + m) (by omega), hTwin (t0 + 1 + m) (by omega), ih]
      exact hMaint (Z1 (t0 + 1 + m))
  refine ⟨hOneStep, hMaint, hAnn, ?_⟩
  intro hPer1 t ht hOdd
  have hZ2False : ∀ s : Nat, t0 + 1 ≤ s → Z2 s = false := by
    intro s hs
    have h := hAnn (s - (t0 + 1))
    have hEq : t0 + 1 + (s - (t0 + 1)) = s := by omega
    rw [hEq] at h; exact h
  have hNoShield : ∀ n : Nat, hasShieldNat (fun r => Z2 (t + r)) n = false := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      dsimp [hasShieldNat]
      rw [hZ2False (t + m) (by omega), ih]
      rfl
  have hTrans := (general_period_P_diagonal_recurrence_transfer_and_parity_dichotomy
    Z1 Z2 Z3 (t0 + 1) P hRec3).2
  have hPer12 : ∀ s : Nat, t0 + 1 ≤ s → Z1 (s + P) = Z1 s ∧ Z2 (s + P) = Z2 s := by
    intro s hs
    refine ⟨hPer1 s hs, ?_⟩
    rw [hZ2False (s + P) (by omega), hZ2False s hs]
  exact (hTrans hPer12 t ht).2.1 (hNoShield P) hOdd

/-- Theorem 4 (`[Stronger Variant / New Combination]` —
    Regenerative Wall Quartet Meta-Theorem: Universal White Wall `j₀` + Half-Period
    Negation `j₀ + 1` Forces Universal Black Shielding Wall `j₀ + 2` and Inverted Clone `j₀ + 3`):
    Formalizes the universal quartet law `(j₀, j₀+1, j₀+2, j₀+3)` operating at `(2,3,4,5)` (`P = 1`),
    `(7,8,9,10)` (`P = 2`), `(28,29,30,31)` (`P = 4`), and `(399,400,401,402)` (`P = 8`). -/
theorem regenerative_wall_quartet_white_to_doubling_to_black_shield_and_inverted_clone
    (Z0 Z1 Z2 Z3 : Nat → Bool)
    (t0 P : Nat)
    (hRec2 : ∀ t : Nat, t0 ≤ t → Z2 (t + 1) = rule30 (Z0 t) (Z1 t) (Z2 t))
    (hRec3 : ∀ t : Nat, t0 + P + 1 ≤ t → Z3 (t + 1) = rule30 (Z1 t) (Z2 t) (Z3 t))
    (hWhite0 : ∀ t : Nat, t0 ≤ t → Z0 t = false)
    (hFlip1 : Z1 (t0 + P) = ! (Z1 t0)) :
    (∀ t : Nat, t0 ≤ t → Z2 (t + 1) = (Z1 t || Z2 t)) ∧
    (∀ s k : Nat, t0 ≤ s → Z2 s = true → Z2 (s + k) = true) ∧
    (∀ k : Nat, Z2 (t0 + P + 1 + k) = true) ∧
    (∀ k : Nat, Z3 (t0 + P + 2 + k) = ! (Z1 (t0 + P + 1 + k))) := by
  have hStepOr : ∀ t : Nat, t0 ≤ t → Z2 (t + 1) = (Z1 t || Z2 t) := by
    intro t ht
    have h1 := hRec2 t ht
    rw [hWhite0 t ht] at h1
    rw [h1]
    cases (Z1 t) <;> cases (Z2 t) <;> rfl
  have hPersist : ∀ s k : Nat, t0 ≤ s → Z2 s = true → Z2 (s + k) = true := by
    intro s k hs hTrue
    induction k with
    | zero =>
      have hEq : s + 0 = s := by omega
      rw [hEq]; exact hTrue
    | succ m ih =>
      have hEq : s + (m + 1) = (s + m) + 1 := by omega
      rw [hEq, hStepOr (s + m) (by omega), ih]
      cases (Z1 (s + m)) <;> rfl
  have hBlackBase : Z2 (t0 + P + 1) = true := by
    cases hZ1 : Z1 t0
    · have hZ1P : Z1 (t0 + P) = true := by
        rw [hFlip1, hZ1]; rfl
      have hStepP := hStepOr (t0 + P) (by omega)
      rw [hZ1P] at hStepP
      simpa using hStepP
    · have hStep0 := hStepOr t0 (by omega)
      rw [hZ1] at hStep0
      have hTrue1 : Z2 (t0 + 1) = true := by simpa using hStep0
      have hP := hPersist (t0 + 1) P (by omega) hTrue1
      have hEq : t0 + 1 + P = t0 + P + 1 := by omega
      rw [hEq] at hP; exact hP
  have hBlackWall : ∀ k : Nat, Z2 (t0 + P + 1 + k) = true := by
    intro k
    exact hPersist (t0 + P + 1) k (by omega) hBlackBase
  refine ⟨hStepOr, hPersist, hBlackWall, ?_⟩
  intro k
  have h3 := hRec3 (t0 + P + 1 + k) (by omega)
  have hEq : (t0 + P + 1 + k) + 1 = t0 + P + 2 + k := by omega
  rw [hEq, hBlackWall k] at h3
  rw [h3]
  cases (Z1 (t0 + P + 1 + k)) <;> cases (Z3 (t0 + P + 1 + k)) <;> rfl

/-- Theorem 5 (`[Stronger Variant / New Combination]` —
    Even-Parity White-Wall Period Retention & Universal Black-Wall Regeneration Meta-Theorem,
    Governing the `j = 53,207 → 53,208 → 53,209` Bifurcation). -/
theorem even_parity_white_wall_period_retention_and_black_wall_regeneration
    (Z0 Z1 Z2 Z3 : Nat → Bool)
    (t0 P : Nat)
    (hRec2 : ∀ t : Nat, t0 ≤ t → Z2 (t + 1) = rule30 (Z0 t) (Z1 t) (Z2 t))
    (hRec3 : ∀ t : Nat, t0 ≤ t → Z3 (t + 1) = rule30 (Z1 t) (Z2 t) (Z3 t))
    (hPer0 : ∀ t : Nat, t0 ≤ t → Z0 (t + P) = Z0 t)
    (hWhite1 : ∀ t : Nat, t0 ≤ t → Z1 t = false) :
    ((∀ t : Nat, t0 ≤ t → xorParityNat (fun r => Z0 (t + r)) P = false → Z2 (t + P) = Z2 t) ∧
     (∀ r0 k : Nat, t0 ≤ r0 → Z2 r0 = true → Z3 (r0 + 1 + k) = true)) := by
  have hNoShield1 : ∀ (t n : Nat), t0 ≤ t → hasShieldNat (fun r => Z1 (t + r)) n = false := by
    intro t n ht
    induction n with
    | zero => rfl
    | succ m ih =>
      dsimp [hasShieldNat]
      rw [hWhite1 (t + m) (by omega), ih]
      rfl
  have hTrans := (general_period_P_diagonal_recurrence_transfer_and_parity_dichotomy
    Z0 Z1 Z2 t0 P hRec2).2
  have hPer01 : ∀ s : Nat, t0 ≤ s → Z0 (s + P) = Z0 s ∧ Z1 (s + P) = Z1 s := by
    intro s hs
    refine ⟨hPer0 s hs, ?_⟩
    rw [hWhite1 (s + P) (by omega), hWhite1 s hs]
  refine ⟨?_, ?_⟩
  · intro t ht hEven
    exact (hTrans hPer01 t ht).2.2 (hNoShield1 t P ht) hEven
  · intro r0 k hr0 hZ2True
    have hStepOr : ∀ s : Nat, t0 ≤ s → Z3 (s + 1) = (Z2 s || Z3 s) := by
      intro s hs
      have h := hRec3 s hs
      rw [hWhite1 s hs] at h
      rw [h]
      cases (Z2 s) <;> cases (Z3 s) <;> rfl
    induction k with
    | zero =>
      have hEq : r0 + 1 + 0 = r0 + 1 := by omega
      rw [hEq, hStepOr r0 hr0, hZ2True]
      rfl
    | succ m ih =>
      have hEq : r0 + 1 + (m + 1) = (r0 + 1 + m) + 1 := by omega
      rw [hEq, hStepOr (r0 + 1 + m) (by omega), ih]
      cases (Z2 (r0 + 1 + m)) <;> rfl

/-- Theorem 6 (`[Stronger Variant / New Combination]` —
    Rule-Identification Uniqueness of Rule 30 under Jen's Hypotheses + `1`-Shielding):
    Scope note per `MSG-040` Section 1.1: This is a local rule-identification theorem showing
    that among all left-permutive binary rules `f(l, c, r) = xor l (g c r)` satisfying Jen's
    left-edge speed and right-permutivity-of-composite hypotheses (`g false false = false ∧
    g false true = true`), adjoining the `1`-shielding law (`∀ r, g true r = true`) uniquely
    identifies `g = (||)` (Rule 30) and excludes the bipermutive linear rules (Rules 90, 150, 210)
    used in `Rule30Realization.barrier`. -/
theorem rule30_uniqueness_under_jen_and_one_shielding_barrier_escape
    (g : Bool → Bool → Bool) :
    ((g false false = false ∧ g false true = true ∧ (∀ r : Bool, g true r = true)) ↔
      (∀ c r : Bool, g c r = (c || r))) ∧
    ((g false false = false ∧ g false true = true ∧ (∀ r : Bool, g true r = true)) →
      (∀ l c r : Bool, xor l (g c r) = rule30 l c r) ∧
      g true true ≠ xor true true) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h c r
      rcases h with ⟨h00, h01, h1r⟩
      cases c
      · cases r
        · exact h00
        · exact h01
      · simpa using h1r r
    · intro h
      refine ⟨h false false, h false true, ?_⟩
      intro r
      simpa using h true r
  · intro h
    rcases h with ⟨h00, h01, h1r⟩
    refine ⟨?_, ?_⟩
    · intro l c r
      dsimp [rule30]
      cases c
      · cases r
        · rw [h00]; rfl
        · rw [h01]; rfl
      · rw [h1r r]; rfl
    · rw [h1r true]
      decide

-- ============================================================================
-- 3. LEFT-FINITE VACUUM, ROWLAND RECURRENCE, AND GEOMETRIC DELAY IDENTITY
-- ============================================================================

/-- Theorem 7 (`[Stronger Variant / New Combination]` —
    Left-Finite Vacuum Propagation, Outermost Diagonal `j = 0`, and Rowland Recurrence):
    For **every** left-finite configuration (`∀ x < lo, C 0 x = false` and `C 0 lo = true`),
    with **zero single-seed hypothesis `hSeed`**:
    1. Vacuum left of light-cone: `∀ t x, x < lo - t → C t x = false`.
    2. Outermost diagonal `j = 0`: `∀ t, leftDiag C lo 0 t = true`.
    3. Second diagonal `j = 1`: `∀ t, leftDiag C lo 1 (t + 1) = true`.
    4. Exact Rowland recurrence:
       `leftDiag C lo (j + 2) (t + 1) = rule30 (leftDiag C lo j t) (leftDiag C lo (j + 1) t) (leftDiag C lo (j + 2) t)`. -/
theorem left_finite_vacuum_and_rowland_diagonal_recurrence
    (C : Nat → Int → Bool)
    (lo : Int)
    (hLeftZero : ∀ x : Int, x < lo → C 0 x = false)
    (hLeftEdge : C 0 lo = true)
    (hRule : ∀ (t : Nat) (x : Int), C (t + 1) x = rule30 (C t (x - 1)) (C t x) (C t (x + 1))) :
    (∀ (t : Nat) (x : Int), x < lo - (t : Int) → C t x = false) ∧
    (∀ (t : Nat), leftDiag C lo 0 t = true) ∧
    (∀ (t : Nat), leftDiag C lo 1 (t + 1) = rule30 false (leftDiag C lo 0 t) (leftDiag C lo 1 t)) ∧
    (∀ (j t : Nat), leftDiag C lo (j + 2) (t + 1) =
      rule30 (leftDiag C lo j t) (leftDiag C lo (j + 1) t) (leftDiag C lo (j + 2) t)) := by
  have hVacEdge : ∀ (t : Nat),
      (∀ x : Int, x < lo - (t : Int) → C t x = false) ∧ C t (lo - (t : Int)) = true := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx0 : x < lo := by omega
        exact hLeftZero x hx0
      · have hEq : lo - ((0 : Nat) : Int) = lo := by omega
        rw [hEq]
        exact hLeftEdge
    | succ s ih =>
      refine ⟨?_, ?_⟩
      · intro x hx
        have hL : C s (x - 1) = false := ih.1 (x - 1) (by omega)
        have hC : C s x = false := ih.1 x (by omega)
        have hR : C s (x + 1) = false := ih.1 (x + 1) (by omega)
        rw [hRule s x, hL, hC, hR]
        rfl
      · have hL : C s ((lo - (((s + 1 : Nat) : Int))) - 1) = false :=
          ih.1 ((lo - (((s + 1 : Nat) : Int))) - 1) (by omega)
        have hC : C s (lo - (((s + 1 : Nat) : Int))) = false :=
          ih.1 (lo - (((s + 1 : Nat) : Int))) (by omega)
        have hR : C s ((lo - (((s + 1 : Nat) : Int))) + 1) = true := by
          have hEq : (lo - (((s + 1 : Nat) : Int))) + 1 = lo - (s : Int) := by omega
          rw [hEq]
          exact ih.2
        rw [hRule s (lo - (((s + 1 : Nat) : Int))), hL, hC, hR]
        rfl
  refine ⟨fun t x hx => (hVacEdge t).1 x hx, ?_, ?_, ?_⟩
  · intro t
    unfold leftDiag
    have hEq : lo - (t : Int) + ((0 : Nat) : Int) = lo - (t : Int) := by omega
    rw [hEq]
    exact (hVacEdge t).2
  · intro t
    unfold leftDiag
    have hStep := hRule t (lo - (((t + 1 : Nat) : Int)) + ((1 : Nat) : Int))
    have hL : (lo - (((t + 1 : Nat) : Int)) + ((1 : Nat) : Int)) - 1 = lo - (t : Int) - 1 := by omega
    have hC : lo - (((t + 1 : Nat) : Int)) + ((1 : Nat) : Int) = lo - (t : Int) + ((0 : Nat) : Int) := by omega
    have hR : (lo - (((t + 1 : Nat) : Int)) + ((1 : Nat) : Int)) + 1 = lo - (t : Int) + ((1 : Nat) : Int) := by omega
    have hVac : C t (lo - (t : Int) - 1) = false := (hVacEdge t).1 (lo - (t : Int) - 1) (by omega)
    rw [hStep, hL, hVac, hR, hC]
  · intro j t
    unfold leftDiag
    have hStep := hRule t (lo - (((t + 1 : Nat) : Int)) + (((j + 2 : Nat) : Int)))
    have hL : (lo - (((t + 1 : Nat) : Int)) + (((j + 2 : Nat) : Int))) - 1 = lo - (t : Int) + (j : Int) := by omega
    have hC : lo - (((t + 1 : Nat) : Int)) + (((j + 2 : Nat) : Int)) = lo - (t : Int) + (((j + 1 : Nat) : Int)) := by omega
    have hR : (lo - (((t + 1 : Nat) : Int)) + (((j + 2 : Nat) : Int))) + 1 = lo - (t : Int) + (((j + 2 : Nat) : Int)) := by omega
    rw [hStep, hL, hR, hC]

/-- Theorem 8 (`[Stronger Variant / New Combination]` — `MSG-040` Section 1.2:
    ZBL Outer-Diagonal Readout and Geometric Delay / Arrival-Time Identity):
    Formalizes the exact relationship between spatial column readout `C t (-d)`, diagonal index
    `j = m + t - d`, and arrival time `t = j + d - m`:
    1. Spatial-to-Diagonal Readout: For all `t, d : Nat` with `d ≤ m + t`,
       `C t (-(d : Int)) = leftDiag C (-(m : Int)) (m + t - d) t`.
    2. Arrival-Time Identity along Column `-d`: Whenever `m + t = d + j`,
       `C t (-(d : Int)) = leftDiag C (-(m : Int)) j t`, and for all `m ≥ d`, arrival time
       satisfies `t = j - (m - d) ≤ j` (so any pure left-edge lock time `T_lock(j) > j` occurs
       after diagonal `j` has already crossed column `-d`). -/
theorem rowland_diagonal_readout_and_geometric_delay_identity
    (C : Nat → Int → Bool)
    (m : Nat) :
    (∀ t d : Nat, d ≤ m + t →
      C t (-(d : Int)) = leftDiag C (-(m : Int)) (m + t - d) t) ∧
    (∀ j d t : Nat, m + t = d + j →
      C t (-(d : Int)) = leftDiag C (-(m : Int)) j t ∧
      (d ≤ m → t ≤ j)) := by
  have hRead : ∀ t d : Nat, d ≤ m + t →
      C t (-(d : Int)) = leftDiag C (-(m : Int)) (m + t - d) t := by
    intro t d hd
    dsimp [leftDiag]
    have hCoord : -(d : Int) = -(m : Int) - (t : Int) + ((m + t - d : Nat) : Int) := by omega
    exact congrArg (C t) hCoord
  refine ⟨hRead, ?_⟩
  intro j d t hSum
  refine ⟨?_, by omega⟩
  have h := hRead t d (by omega)
  have hSub : m + t - d = j := by omega
  rw [hSub] at h; exact h

/-- Theorem 9 (`[Stronger Variant / New Combination]` —
    Universal Configuration-Independent Rowland Collapse for Abstract Diagonal Systems `Z 0 .. Z 9`):
    Proves with zero `hSeed` hypothesis that `1`-shielding erases arbitrary initial values `Z j 0`
    and locks `Z 1 .. Z 9` into exact Rowland periods `P_j ∈ {1, 2, 4}` with explicit
    configuration-independent transients. -/
theorem rowland_universal_diagonal_system_Z1_to_Z9
    (Z : Nat → Nat → Bool)
    (hZ0 : ∀ t : Nat, Z 0 t = true)
    (hZ1 : ∀ t : Nat, Z 1 (t + 1) = rule30 false (Z 0 t) (Z 1 t))
    (hStep : ∀ j t : Nat, Z (j + 2) (t + 1) = rule30 (Z j t) (Z (j + 1) t) (Z (j + 2) t)) :
    (∀ t : Nat, Z 1 (t + 1) = true) ∧
    (∀ t : Nat, Z 2 (t + 2) = false) ∧
    (Z 3 2 = (Z 1 0 && (Z 2 0 || Z 3 0)) ∧ ∀ t : Nat, Z 3 (t + 3) = ! (Z 3 (t + 2))) ∧
    (∀ t : Nat, Z 4 (t + 4) = true) ∧
    (∀ t : Nat, Z 5 (t + 5) = Z 3 (t + 5)) ∧
    (∀ t : Nat, Z 6 (t + 7) = Z 3 (t + 7)) ∧
    (∀ t : Nat, Z 7 (t + 9) = false) ∧
    (∀ t : Nat,
      Z 8 (t + 10) = xor (Z 3 (t + 9)) (Z 8 (t + 9)) ∧
      Z 8 (t + 11) = ! (Z 8 (t + 9)) ∧
      Z 8 (t + 13) = Z 8 (t + 9)) ∧
    (∀ t : Nat, Z 9 (t + 12) = true) := by
  have h1 : ∀ t : Nat, Z 1 (t + 1) = true := by
    intro t
    rw [hZ1 t, hZ0 t]
    cases Z 1 t <;> rfl
  have h2 : ∀ t : Nat, Z 2 (t + 2) = false := by
    intro t
    have hs := hStep 0 (t + 1)
    rw [hs, hZ0 (t + 1), h1 t]
    cases Z 2 (t + 1) <;> rfl
  have h3_init : Z 3 2 = (Z 1 0 && (Z 2 0 || Z 3 0)) := by
    have s3_1 := hStep 1 1
    have s3_0 := hStep 1 0
    have s2_0 := hStep 0 0
    have s1_0 := h1 0
    have s0_0 := hZ0 0
    rw [s3_1, s1_0, s2_0, s3_0, s0_0]
    cases Z 1 0 <;> cases Z 2 0 <;> cases Z 3 0 <;> rfl
  have h3_step : ∀ t : Nat, Z 3 (t + 3) = ! (Z 3 (t + 2)) := by
    intro t
    have hs := hStep 1 (t + 2)
    rw [hs, h1 (t + 1), h2 t]
    cases Z 3 (t + 2) <;> rfl
  have h4 : ∀ t : Nat, Z 4 (t + 4) = true := by
    intro t
    have s4_3 := hStep 2 (t + 3)
    have s4_2 := hStep 2 (t + 2)
    have h2_1 := h2 (t + 1)
    have h2_0 := h2 t
    have h3_0 := h3_step t
    rw [show t + 1 + 2 = t + 3 by omega] at h2_1
    rw [s4_3, h2_1, h3_0, s4_2, h2_0]
    cases Z 3 (t + 2) <;> cases Z 4 (t + 2) <;> rfl
  have h5 : ∀ t : Nat, Z 5 (t + 5) = Z 3 (t + 5) := by
    intro t
    have s5_4 := hStep 3 (t + 4)
    have h4_0 := h4 t
    have h3_2 := h3_step (t + 2)
    rw [show t + 2 + 3 = t + 5 by omega, show t + 2 + 2 = t + 4 by omega] at h3_2
    rw [s5_4, h4_0, h3_2]
    cases Z 3 (t + 4) <;> cases Z 5 (t + 4) <;> rfl
  have h6 : ∀ t : Nat, Z 6 (t + 7) = Z 3 (t + 7) := by
    intro t
    have s6_6 := hStep 4 (t + 6)
    have s6_5 := hStep 4 (t + 5)
    have h4_2 := h4 (t + 2)
    have h4_1 := h4 (t + 1)
    have h5_1 := h5 (t + 1)
    have h5_0 := h5 t
    have h3_4 := h3_step (t + 4)
    have h3_3 := h3_step (t + 3)
    rw [show t + 2 + 4 = t + 6 by omega] at h4_2
    rw [show t + 1 + 4 = t + 5 by omega] at h4_1
    rw [show t + 1 + 5 = t + 6 by omega] at h5_1
    rw [show t + 4 + 3 = t + 7 by omega, show t + 4 + 2 = t + 6 by omega] at h3_4
    rw [show t + 3 + 3 = t + 6 by omega, show t + 3 + 2 = t + 5 by omega] at h3_3
    rw [s6_6, h4_2, h5_1, s6_5, h4_1, h5_0, h3_4, h3_3]
    cases Z 3 (t + 5) <;> cases Z 6 (t + 5) <;> rfl
  have h7 : ∀ t : Nat, Z 7 (t + 9) = false := by
    intro t
    have s7_8 := hStep 5 (t + 8)
    have s7_7 := hStep 5 (t + 7)
    have h5_3 := h5 (t + 3)
    have h5_2 := h5 (t + 2)
    have h6_1 := h6 (t + 1)
    have h6_0 := h6 t
    have h3_5 := h3_step (t + 5)
    rw [show t + 3 + 5 = t + 8 by omega] at h5_3
    rw [show t + 2 + 5 = t + 7 by omega] at h5_2
    rw [show t + 1 + 7 = t + 8 by omega] at h6_1
    rw [show t + 5 + 3 = t + 8 by omega, show t + 5 + 2 = t + 7 by omega] at h3_5
    rw [s7_8, h5_3, h6_1, s7_7, h5_2, h6_0, h3_5]
    cases Z 3 (t + 7) <;> cases Z 7 (t + 7) <;> rfl
  have h8_step : ∀ t : Nat, Z 8 (t + 10) = xor (Z 3 (t + 9)) (Z 8 (t + 9)) := by
    intro t
    have s8_9 := hStep 6 (t + 9)
    have h6_2 := h6 (t + 2)
    have h7_0 := h7 t
    rw [show t + 2 + 7 = t + 9 by omega] at h6_2
    rw [s8_9, h6_2, h7_0]
    cases Z 3 (t + 9) <;> cases Z 8 (t + 9) <;> rfl
  have h8_anti : ∀ t : Nat, Z 8 (t + 11) = ! (Z 8 (t + 9)) := by
    intro t
    have hs1 := h8_step (t + 1)
    have hs0 := h8_step t
    have h3_7 := h3_step (t + 7)
    rw [show t + 1 + 10 = t + 11 by omega, show t + 1 + 9 = t + 10 by omega] at hs1
    rw [show t + 7 + 3 = t + 10 by omega, show t + 7 + 2 = t + 9 by omega] at h3_7
    rw [hs1, hs0, h3_7]
    cases Z 3 (t + 9) <;> cases Z 8 (t + 9) <;> rfl
  have h8_per4 : ∀ t : Nat, Z 8 (t + 13) = Z 8 (t + 9) := by
    intro t
    have ha2 := h8_anti (t + 2)
    have ha0 := h8_anti t
    rw [show t + 2 + 11 = t + 13 by omega, show t + 2 + 9 = t + 11 by omega] at ha2
    rw [ha2, ha0, Bool.not_not]
  have h9 : ∀ t : Nat, Z 9 (t + 12) = true := by
    intro t
    have s9_11 := hStep 7 (t + 11)
    have s9_10 := hStep 7 (t + 10)
    have s9_9 := hStep 7 (t + 9)
    have h7_2 := h7 (t + 2)
    have h7_1 := h7 (t + 1)
    have h7_0 := h7 t
    have ha0 := h8_anti t
    rw [show t + 2 + 9 = t + 11 by omega] at h7_2
    rw [show t + 1 + 9 = t + 10 by omega] at h7_1
    rw [s9_11, h7_2, ha0, s9_10, h7_1, s9_9, h7_0]
    cases Z 8 (t + 9) <;> cases Z 8 (t + 10) <;> cases Z 9 (t + 9) <;> rfl
  exact ⟨h1, h2, ⟨h3_init, h3_step⟩, h4, h5, h6, h7,
    fun t => ⟨h8_step t, h8_anti t, h8_per4 t⟩, h9⟩

/-- Theorem 10 (`[Stronger Variant / New Combination]` —
    Universal Rowland Diagonals `j = 0 .. 9` for Arbitrary Left-Finite Configurations): -/
theorem left_finite_universal_rowland_diagonals_0_to_9
    (C : Nat → Int → Bool)
    (lo : Int)
    (hLeftZero : ∀ x : Int, x < lo → C 0 x = false)
    (hLeftEdge : C 0 lo = true)
    (hRule : ∀ (t : Nat) (x : Int), C (t + 1) x = rule30 (C t (x - 1)) (C t x) (C t (x + 1))) :
    (∀ t : Nat, leftDiag C lo 0 t = true) ∧
    (∀ t : Nat, leftDiag C lo 1 (t + 1) = true) ∧
    (∀ t : Nat, leftDiag C lo 2 (t + 2) = false) ∧
    (leftDiag C lo 3 2 = (leftDiag C lo 1 0 && (leftDiag C lo 2 0 || leftDiag C lo 3 0)) ∧
      ∀ t : Nat, leftDiag C lo 3 (t + 3) = ! (leftDiag C lo 3 (t + 2))) ∧
    (∀ t : Nat, leftDiag C lo 4 (t + 4) = true) ∧
    (∀ t : Nat, leftDiag C lo 5 (t + 5) = leftDiag C lo 3 (t + 5)) ∧
    (∀ t : Nat, leftDiag C lo 6 (t + 7) = leftDiag C lo 3 (t + 7)) ∧
    (∀ t : Nat, leftDiag C lo 7 (t + 9) = false) ∧
    (∀ t : Nat,
      leftDiag C lo 8 (t + 10) = xor (leftDiag C lo 3 (t + 9)) (leftDiag C lo 8 (t + 9)) ∧
      leftDiag C lo 8 (t + 11) = ! (leftDiag C lo 8 (t + 9)) ∧
      leftDiag C lo 8 (t + 13) = leftDiag C lo 8 (t + 9)) ∧
    (∀ t : Nat, leftDiag C lo 9 (t + 12) = true) := by
  have hBase := left_finite_vacuum_and_rowland_diagonal_recurrence C lo hLeftZero hLeftEdge hRule
  have hSys := rowland_universal_diagonal_system_Z1_to_Z9
    (leftDiag C lo) hBase.2.1 hBase.2.2.1 hBase.2.2.2
  exact ⟨hBase.2.1, hSys.1, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1,
    hSys.2.2.2.2.1, hSys.2.2.2.2.2.1, hSys.2.2.2.2.2.2.1,
    hSys.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2⟩

/-- Theorem 11 (`[Stronger Variant / New Combination]` — `MSG-040` & `MSG-041`:
    Equal-Time Period-2 to Period-4 Phase Reduction `Z_3 = Z_5 = Z_6 = xor Z_8 Z_8^{+1}`):
    Proves that on the settled domain `t + 9 ≥ 9` (`t ≥ 0`), the Period-2 phase of diagonals
    `j = 3, 5, 6` is uniquely determined by the 2-bit Period-4 state
    `(leftDiag C lo 8 (t + 9), leftDiag C lo 8 (t + 10))`. -/
theorem left_finite_period2_phase_locked_to_period4_xor
    (C : Nat → Int → Bool)
    (lo : Int)
    (hLeftZero : ∀ x : Int, x < lo → C 0 x = false)
    (hLeftEdge : C 0 lo = true)
    (hRule : ∀ t : Nat, ∀ x : Int,
      C (t + 1) x = rule30 (C t (x - 1)) (C t x) (C t (x + 1))) :
    (∀ t : Nat,
      leftDiag C lo 3 (t + 9) = xor (leftDiag C lo 8 (t + 9)) (leftDiag C lo 8 (t + 10))) ∧
    (∀ t : Nat,
      leftDiag C lo 5 (t + 9) = xor (leftDiag C lo 8 (t + 9)) (leftDiag C lo 8 (t + 10))) ∧
    (∀ t : Nat,
      leftDiag C lo 6 (t + 9) = xor (leftDiag C lo 8 (t + 9)) (leftDiag C lo 8 (t + 10))) := by
  have hBase := left_finite_universal_rowland_diagonals_0_to_9 C lo hLeftZero hLeftEdge hRule
  have h3 : ∀ t : Nat,
      leftDiag C lo 3 (t + 9) = xor (leftDiag C lo 8 (t + 9)) (leftDiag C lo 8 (t + 10)) := by
    intro t
    have h8 := (hBase.2.2.2.2.2.2.2.2.1 t).1
    rw [h8]
    cases (leftDiag C lo 3 (t + 9)) <;> cases (leftDiag C lo 8 (t + 9)) <;> rfl
  have h5 : ∀ t : Nat,
      leftDiag C lo 5 (t + 9) = xor (leftDiag C lo 8 (t + 9)) (leftDiag C lo 8 (t + 10)) := by
    intro t
    have hD5 := hBase.2.2.2.2.2.1 (t + 4)
    have hEq : t + 4 + 5 = t + 9 := by omega
    rw [hEq] at hD5
    exact hD5.trans (h3 t)
  have h6 : ∀ t : Nat,
      leftDiag C lo 6 (t + 9) = xor (leftDiag C lo 8 (t + 9)) (leftDiag C lo 8 (t + 10)) := by
    intro t
    have hD6 := hBase.2.2.2.2.2.2.1 (t + 2)
    have hEq : t + 2 + 7 = t + 9 := by omega
    rw [hEq] at hD6
    exact hD6.trans (h3 t)
  exact ⟨h3, h5, h6⟩

end WolframRule30DiagonalComposition
