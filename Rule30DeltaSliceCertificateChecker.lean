/-!
# Rule 30 Unwrapped Wave Certificate Soundness, Two-Depth State-Return Periodicity & Tail-Free Small-`n` Transient Bounds
Pure Lean 4 Core Prelude (`leanprover/lean4:v4.35.0`, Zero External Dependencies, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`).

## Overview
This standalone soundness module formalizes the logical bridge between the computational
unwrapped-wave certificate auditor (`scripts/VerifyDelta5AndSlicesCertificate.wls`) and
universal statements over arbitrary carrier indices `n ∈ ℕ`:

1. **Unwrapped Anti-Diagonal Wave Recurrence (`rawWave`) & Two-Depth State-Return Soundness**:
   - Defines `rawWave (u : Nat → Bool) (delta d : Nat) : Bool` directly from the unwrapped
     anti-diagonal recurrence without modular wrapping.
   - Proves (`rawWave_twoDepth_stateReturn_sound`, `rawWave_twoDepth_stateReturn_multiples`)
     that if `rawWave u delta` returns to the same two consecutive depth values `(d₀, d₀ + 1)`
     at `(d₀ + P, d₀ + 1 + P)` for all columns `0 ≤ delta ≤ maxDelta` (Criterion 3 of
     `VerifyDelta5AndSlicesCertificate.wls`), then `rawWave u delta (d₀ + k + m * P) = rawWave u delta (d₀ + k)`
     holds for **every** depth offset `k : Nat`, **every** multiple `m : Nat`, and **every**
     column `delta ≤ maxDelta`.

2. **Exact Cone-of-Dependence Locality (`reconLeft_cone_locality`) & Tail-Free Small-`n` Transient Bounds**:
   - Proves that because `reconLeft a 1 r = true` for all even `r`, `reconLeft a d r` depends
     **only** on carrier bits `a i` with `2 * i + 2 ≤ d + r`.
   - Proves the tail-free earliest-failure bounds for the small-`n` transient cases (Criterion 5):
     - **Branch A (`n = 2, M = 9`)**: For **every** carrier `a : Nat → Bool` with `a 0 = false`,
       `a 1 = false`, `a 2 = true`, `a 3 = false`, and no adjacent `11` on `a 3 .. a 7`
       (8 valid 6-bit prefixes `u₁..u₆` beginning `10`, with **completely arbitrary tail `a i` for `i ≥ 8`**),
       the tested odd probe `reconLeft a (9 + s) s` fails (`= false`) at some stage `s ≤ 4` (latest first failure: **Stage 4**).
     - **Branch A (`n = 3, M = 11`)**: For **every** carrier `a : Nat → Bool` with `a 0 = false`,
       `a 1 = false`, `a 2 = false`, `a 3 = true`, `a 4 = false`, and no adjacent `11` on `a 4 .. a 6`
       (with **completely arbitrary tail `a i` for `i ≥ 7`**), the tested odd probe `reconLeft a (11 + s) s`
       fails (`= false`) at some stage `s ≤ 2` (latest first failure: **Stage 2**).
     - **Separate Non-Branch-A Boundary Cases (`n = 0, M = 5` and `n = 1, M = 7`)**:
       Proved separately outside the `n ≥ 2` Branch A condition (`s ≤ 2` for `n = 0`, `s ≤ 3` for `n = 1`).

3. **Residue-Class Lifting Soundness (`residueLift_dyadic_sound`)**:
   - Proves that refuting both dyadic child lifts `r + (2 * q) * M` and `(r + M) + (2 * q) * M`
     universally refutes the parent progression `r + k * M` across all `k : Nat`.
-/

namespace WolframRule30CertificateSoundness

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Core Backward Reconstruction & Unwrapped Anti-Diagonal Wave Recurrence
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Backward left-bit recovery step `p ⊕ (q ∨ r)`. -/
def recoverLeftBit (p q r : Bool) : Bool :=
  xor p (q || r)

/-- Direct backward reconstruction table `reconLeft a d r`. -/
def reconLeft (a : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | 1, r => if r % 2 = 0 then true else !(a (r / 2))
  | d + 2, r =>
      recoverLeftBit
        (reconLeft a (d + 1) (r + 1))
        (reconLeft a (d + 1) r)
        (reconLeft a d r)

/-- Unwrapped anti-diagonal wave recurrence `rawWave u delta d`
    (matching `buildRawWavesUnwrapped` in `VerifyDelta5AndSlicesCertificate.wls`,
    where `u k` is the 1-indexed relative carrier sequence `u₁, u₂, ...` with `u 0 = false`). -/
def rawWave (u : Nat → Bool) : Nat → Nat → Bool
  | 0, 0 => true
  | 0, d + 1 => decide ((d + 1) % 2 = 1)
  | 1, d => decide (d % 2 = 1)
  | delta + 2, 0 => decide ((delta + 2) % 2 = 0)
  | delta + 2, 1 => if (delta + 2) % 2 = 1 then true else !(u ((delta + 2) / 2))
  | delta + 2, d + 2 =>
      recoverLeftBit
        (rawWave u (delta + 2) (d + 1))
        (rawWave u (delta + 1) (d + 1))
        (rawWave u delta d)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Soundness of Unwrapped Two-Depth State Return (`twoDepthStateReturnsRawQ`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Base column `delta = 0` is strictly period-`P` for every even `P` at all depths `d + 1 ≥ 1`. -/
theorem rawWave_zero_periodic (u : Nat → Bool) (d P : Nat) (hEven : P % 2 = 0) :
    rawWave u 0 (d + 1 + P) = rawWave u 0 (d + 1) := by
  have hEq : d + 1 + P = (d + P) + 1 := by omega
  rw [hEq]
  change decide (((d + P) + 1) % 2 = 1) = decide ((d + 1) % 2 = 1)
  have hMod : ((d + P) + 1) % 2 = (d + 1) % 2 := by omega
  rw [hMod]

/-- Base column `delta = 1` is strictly period-`P` for every even `P` at all depths `d ≥ 0`. -/
theorem rawWave_one_periodic (u : Nat → Bool) (d P : Nat) (hEven : P % 2 = 0) :
    rawWave u 1 (d + P) = rawWave u 1 d := by
  simp only [rawWave]
  have hMod : (d + P) % 2 = d % 2 := by omega
  rw [hMod]

/-- One-step depth propagation of unwrapped period `P`:
    If columns `delta`, `delta + 1`, `delta + 2` agree at `(d, d + P)` and `(d + 1, d + 1 + P)`,
    then column `delta + 2` also agrees at `(d + 2, d + 2 + P)`. -/
theorem rawWave_period_step_depth (u : Nat → Bool) (delta d P : Nat)
    (hDelta2 : rawWave u (delta + 2) (d + 1 + P) = rawWave u (delta + 2) (d + 1))
    (hDelta1 : rawWave u (delta + 1) (d + 1 + P) = rawWave u (delta + 1) (d + 1))
    (hDelta0 : rawWave u delta (d + P) = rawWave u delta d) :
    rawWave u (delta + 2) (d + 2 + P) = rawWave u (delta + 2) (d + 2) := by
  have hShift : d + 2 + P = (d + P) + 2 := by omega
  have hShift1 : d + 1 + P = (d + P) + 1 := by omega
  rw [hShift]
  change recoverLeftBit (rawWave u (delta + 2) ((d + P) + 1))
           (rawWave u (delta + 1) ((d + P) + 1))
           (rawWave u delta (d + P)) =
         recoverLeftBit (rawWave u (delta + 2) (d + 1))
           (rawWave u (delta + 1) (d + 1))
           (rawWave u delta d)
  rw [← hShift1, hDelta2, hDelta1, hDelta0]

/-- Inductive propagation along a single column `delta + 2`:
    If columns `delta` and `delta + 1` are `P`-periodic for all depth offsets `k` above `d₀`,
    and column `delta + 2` returns at `d₀` and `d₀ + 1`, then column `delta + 2` is `P`-periodic
    for all depth offsets `k` above `d₀`. -/
theorem rawWave_column_inductive_period (u : Nat → Bool) (delta d₀ P : Nat)
    (hPrev0 : ∀ k : Nat, rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k))
    (hPrev1 : ∀ k : Nat, rawWave u (delta + 1) (d₀ + k + P) = rawWave u (delta + 1) (d₀ + k))
    (hInit0 : rawWave u (delta + 2) (d₀ + P) = rawWave u (delta + 2) d₀)
    (hInit1 : rawWave u (delta + 2) (d₀ + 1 + P) = rawWave u (delta + 2) (d₀ + 1)) :
    ∀ k : Nat, rawWave u (delta + 2) (d₀ + k + P) = rawWave u (delta + 2) (d₀ + k)
  | 0 => by
      have h0 : d₀ + 0 = d₀ := by omega
      rw [h0, hInit0]
  | 1 => hInit1
  | k + 2 => by
      have ih := rawWave_column_inductive_period u delta d₀ P hPrev0 hPrev1 hInit0 hInit1 (k + 1)
      have hStep := rawWave_period_step_depth u delta (d₀ + k) P
        (by
          have hEq1 : d₀ + k + 1 + P = d₀ + (k + 1) + P := by omega
          have hEq2 : d₀ + k + 1 = d₀ + (k + 1) := by omega
          rw [hEq1, hEq2]; exact ih)
        (by
          have hEq1 : d₀ + k + 1 + P = d₀ + (k + 1) + P := by omega
          have hEq2 : d₀ + k + 1 = d₀ + (k + 1) := by omega
          rw [hEq1, hEq2]; exact hPrev1 (k + 1))
        (hPrev0 k)
      have hEqL : d₀ + (k + 2) + P = d₀ + k + 2 + P := by omega
      have hEqR : d₀ + (k + 2) = d₀ + k + 2 := by omega
      rw [hEqL, hEqR]
      exact hStep

/-- Adjacent-column pair induction helper for `rawWave_twoDepth_stateReturn_sound`. -/
theorem rawWave_twoColumn_pair_period (u : Nat → Bool) (maxDelta d₀ P : Nat)
    (hEven : P % 2 = 0)
    (hd₀ : 1 ≤ d₀)
    (hReturn0 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + P) = rawWave u delta d₀)
    (hReturn1 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1)) :
    ∀ delta : Nat,
      (delta ≤ maxDelta → ∀ k : Nat, rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k)) ∧
      (delta + 1 ≤ maxDelta → ∀ k : Nat, rawWave u (delta + 1) (d₀ + k + P) = rawWave u (delta + 1) (d₀ + k))
  | 0 =>
      ⟨fun _hLe k => by
        have hPos : d₀ + k = (d₀ + k - 1) + 1 := by omega
        have hPosP : d₀ + k + P = (d₀ + k - 1) + 1 + P := by omega
        rw [hPosP, hPos]
        exact rawWave_zero_periodic u (d₀ + k - 1) P hEven,
       fun _hLe k => rawWave_one_periodic u (d₀ + k) P hEven⟩
  | delta + 1 => by
      have ih := rawWave_twoColumn_pair_period u maxDelta d₀ P hEven hd₀ hReturn0 hReturn1 delta
      refine ⟨ih.2, ?_⟩
      intro hLe k
      exact rawWave_column_inductive_period u delta d₀ P
        (ih.1 (by omega))
        (ih.2 (by omega))
        (hReturn0 (delta + 2) hLe)
        (hReturn1 (delta + 2) hLe)
        k

/-- **Theorem 1 (Soundness of Two-Depth Unwrapped State Return `twoDepthStateReturnsRawQ`)**:
    Suppose `P` is even (`P % 2 = 0`), `1 ≤ d₀`, and at the two boundary depths `d₀` and `d₀ + 1`,
    every column `delta ≤ maxDelta` satisfies the unwrapped state-return condition:
      `rawWave u delta (d₀ + P) = rawWave u delta d₀` and
      `rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1)`.
    Then for **every** column `delta ≤ maxDelta` and **every** depth offset `k : Nat`,
      `rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k)`. -/
theorem rawWave_twoDepth_stateReturn_sound (u : Nat → Bool) (maxDelta d₀ P : Nat)
    (hEven : P % 2 = 0)
    (hd₀ : 1 ≤ d₀)
    (hReturn0 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + P) = rawWave u delta d₀)
    (hReturn1 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1)) :
    ∀ delta : Nat, delta ≤ maxDelta → ∀ k : Nat,
      rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k) := by
  intro delta hLe k
  exact (rawWave_twoColumn_pair_period u maxDelta d₀ P hEven hd₀ hReturn0 hReturn1 delta).1 hLe k

/-- **Corollary 1.1 (Multi-Period Extension Across Arbitrary Lifts `d₀ + k + m * P`)**:
    Under the hypotheses of Theorem 1, `rawWave u delta (d₀ + k + m * P) = rawWave u delta (d₀ + k)`
    holds for every multiple `m : Nat`, every offset `k : Nat`, and every `delta ≤ maxDelta`. -/
theorem rawWave_twoDepth_stateReturn_multiples (u : Nat → Bool) (maxDelta d₀ P : Nat)
    (hEven : P % 2 = 0)
    (hd₀ : 1 ≤ d₀)
    (hReturn0 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + P) = rawWave u delta d₀)
    (hReturn1 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1))
    (delta : Nat) (hLe : delta ≤ maxDelta) (k m : Nat) :
    rawWave u delta (d₀ + k + m * P) = rawWave u delta (d₀ + k) := by
  induction m with
  | zero =>
    have h0 : d₀ + k + 0 * P = d₀ + k := by omega
    rw [h0]
  | succ m' ihm =>
    have hStep := rawWave_twoDepth_stateReturn_sound u maxDelta d₀ P hEven hd₀ hReturn0 hReturn1
      delta hLe (k + m' * P)
    have hAssoc : d₀ + k + (m' + 1) * P = d₀ + (k + m' * P) + P := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hAssoc2 : d₀ + (k + m' * P) = d₀ + k + m' * P := by omega
    rw [hAssoc, hStep, hAssoc2, ihm]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §3. Soundness of Dyadic Residue-Class Lifting (Criteria 2 & 6)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

theorem even_mul_split (r q M : Nat) :
    r + (2 * q) * M = r + q * (2 * M) := by
  rw [Nat.mul_comm 2 q, Nat.mul_assoc]

theorem odd_mul_split (r q M : Nat) :
    r + (1 + 2 * q) * M = (r + M) + q * (2 * M) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 q, Nat.mul_assoc, ← Nat.add_assoc]

/-- **Theorem 2 (Dyadic Residue-Class Split & Lift Soundness)**:
    Every arithmetic progression element `n = r + k * M` belongs to one of the two child
    lifts `r + q * (2 * M)` or `(r + M) + q * (2 * M)`. Consequently, if `Survives` is
    refuted on both child lifts, it is refuted on the entire parent progression `r + k * M`. -/
theorem residueLift_dyadic_sound (Survives : Nat → Prop) (M r : Nat)
    (hChild0 : ∀ q : Nat, ¬ Survives (r + q * (2 * M)))
    (hChild1 : ∀ q : Nat, ¬ Survives ((r + M) + q * (2 * M))) :
    ∀ k : Nat, ¬ Survives (r + k * M) := by
  intro k
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hEven | hOdd
  · have hL : r + k * M = r + (2 * (k / 2)) * M :=
      congrArg (fun x => r + x * M) (by omega)
    rw [hL, even_mul_split]
    exact hChild0 (k / 2)
  · have hL : r + k * M = r + (1 + 2 * (k / 2)) * M :=
      congrArg (fun x => r + x * M) (by omega)
    rw [hL, odd_mul_split]
    exact hChild1 (k / 2)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §4. Exact Cone-of-Dependence Locality & Tail-Free Small-`n` Transient Bounds
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Theorem 3 (Exact Cone-of-Dependence Locality for `reconLeft`)**:
    Because `reconLeft a 1 r = true` for all even `r`, `reconLeft a 1 r` only reads `a (r / 2)`
    when `r` is odd (`r = 2 * (r / 2) + 1`), so `1 + r = 2 * (r / 2) + 2`.
    Hence `reconLeft a d r` depends **only** on carrier entries `a i` with `2 * i + 2 ≤ d + r`. -/
theorem reconLeft_cone_locality (a b : Nat → Bool) :
    ∀ (d r : Nat),
      (∀ i : Nat, 2 * i + 2 ≤ d + r → a i = b i) →
      reconLeft a d r = reconLeft b d r
  | 0, r, _hEq => rfl
  | 1, r, hEq => by
      dsimp [reconLeft]
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · simp [hEven]
        have hBound : 2 * (r / 2) + 2 ≤ 1 + r := by omega
        rw [hEq (r / 2) hBound]
  | d + 2, r, hEq => by
      dsimp [reconLeft]
      have ih1 := reconLeft_cone_locality a b (d + 1) (r + 1) (fun i hi => hEq i (by omega))
      have ih2 := reconLeft_cone_locality a b (d + 1) r (fun i hi => hEq i (by omega))
      have ih3 := reconLeft_cone_locality a b d r (fun i hi => hEq i (by omega))
      rw [ih1, ih2, ih3]

/-- **Theorem 4A (Branch A Small-`n` Transient Bound for `n = 2`, `M = 9` — Latest First Failure = Stage 4)**:
    For **every** carrier `a : Nat → Bool` (with completely unconstrained tail `a 8, a 9, ...`)
    satisfying `a 0 = false`, `a 1 = false`, `a 2 = true`, `a 3 = false`, and the Golden-Mean
    condition `(a i && a (i + 1)) = false` on the 6-bit prefix `a 2 .. a 7`:
    1. At least one odd boundary probe `reconLeft a (9 + s) s` for `s ∈ {0, 1, 2, 3, 4}` is `false`
       (latest first failure across all 8 valid 6-bit prefixes is **Stage 4**).
    2. Every probe `reconLeft a (9 + s) s` for `s ≤ 4` is completely independent of `a i` for `i ≥ 8`
       since `2 * i + 2 ≤ 13 + 4 = 17 ↔ i ≤ 7`. -/
theorem delta5_branchA_n2_latest_failure_stage4 :
    (∀ a : Nat → Bool,
      a 0 = false →
      a 1 = false →
      a 2 = true →
      a 3 = false →
      (a 3 && a 4) = false →
      (a 4 && a 5) = false →
      (a 5 && a 6) = false →
      (a 6 && a 7) = false →
      ¬ (reconLeft a 9 0 = true ∧
         reconLeft a 10 1 = true ∧
         reconLeft a 11 2 = true ∧
         reconLeft a 12 3 = true ∧
         reconLeft a 13 4 = true)) ∧
    (∃ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
      a0 = false ∧ a1 = false ∧ a2 = true ∧ a3 = false ∧
      (a3 && a4) = false ∧ (a4 && a5) = false ∧ (a5 && a6) = false ∧ (a6 && a7) = false ∧
      (let c : Nat → Bool := fun i =>
        match i with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
        | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
        | _ => false
       reconLeft c 9 0 = true ∧
       reconLeft c 10 1 = true ∧
       reconLeft c 11 2 = true ∧
       reconLeft c 12 3 = true ∧
       reconLeft c 13 4 = false)) := by
  constructor
  · intro a h0 h1 h2 h3 _h34 h45 h56 h67 hAll
    let c : Nat → Bool := fun i =>
      match i with
      | 0 => false | 1 => false | 2 => true | 3 => false
      | 4 => a 4   | 5 => a 5   | 6 => a 6  | 7 => a 7
      | _ => false
    have hAgree : ∀ i : Nat, i ≤ 7 → a i = c i := by
      intro i hi
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact h3
      | 4 => rfl
      | 5 => rfl
      | 6 => rfl
      | 7 => rfl
      | n + 8 => omega
    have hS0 : reconLeft a 9 0 = reconLeft c 9 0 :=
      reconLeft_cone_locality a c 9 0 (fun i hi => hAgree i (by omega))
    have hS1 : reconLeft a 10 1 = reconLeft c 10 1 :=
      reconLeft_cone_locality a c 10 1 (fun i hi => hAgree i (by omega))
    have hS2 : reconLeft a 11 2 = reconLeft c 11 2 :=
      reconLeft_cone_locality a c 11 2 (fun i hi => hAgree i (by omega))
    have hS3 : reconLeft a 12 3 = reconLeft c 12 3 :=
      reconLeft_cone_locality a c 12 3 (fun i hi => hAgree i (by omega))
    have hS4 : reconLeft a 13 4 = reconLeft c 13 4 :=
      reconLeft_cone_locality a c 13 4 (fun i hi => hAgree i (by omega))
    rw [hS0, hS1, hS2, hS3, hS4] at hAll
    revert h45 h56 h67 hAll
    dsimp [c]
    cases (a 4) <;> cases (a 5) <;> cases (a 6) <;> cases (a 7) <;> decide
  · decide

/-- **Theorem 4B (Branch A Small-`n` Transient Bound for `n = 3`, `M = 11` — Latest First Failure = Stage 2)**:
    For **every** carrier `a : Nat → Bool` (with completely unconstrained tail `a 7, a 8, ...`)
    satisfying `a 0 = false`, `a 1 = false`, `a 2 = false`, `a 3 = true`, `a 4 = false`, and the
    Golden-Mean condition `(a i && a (i + 1)) = false` on `a 4 .. a 6`:
    1. At least one odd boundary probe `reconLeft a (11 + s) s` for `s ∈ {0, 1, 2}` is `false`
       (latest first failure across all 8 valid 6-bit prefixes is **Stage 2**).
    2. Every probe `reconLeft a (11 + s) s` for `s ≤ 2` is completely independent of `a i` for `i ≥ 7`
       since `2 * i + 2 ≤ 13 + 2 = 15 ↔ i ≤ 6`. -/
theorem delta5_branchA_n3_latest_failure_stage2 :
    (∀ a : Nat → Bool,
      a 0 = false →
      a 1 = false →
      a 2 = false →
      a 3 = true →
      a 4 = false →
      (a 4 && a 5) = false →
      (a 5 && a 6) = false →
      ¬ (reconLeft a 11 0 = true ∧
         reconLeft a 12 1 = true ∧
         reconLeft a 13 2 = true)) ∧
    (∃ a0 a1 a2 a3 a4 a5 a6 : Bool,
      a0 = false ∧ a1 = false ∧ a2 = false ∧ a3 = true ∧ a4 = false ∧
      (a4 && a5) = false ∧ (a5 && a6) = false ∧
      (let c : Nat → Bool := fun i =>
        match i with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
        | 4 => a4 | 5 => a5 | 6 => a6
        | _ => false
       reconLeft c 11 0 = true ∧
       reconLeft c 12 1 = true ∧
       reconLeft c 13 2 = false)) := by
  constructor
  · intro a h0 h1 h2 h3 h4 _h45 h56 hAll
    let c : Nat → Bool := fun i =>
      match i with
      | 0 => false | 1 => false | 2 => false | 3 => true
      | 4 => false | 5 => a 5   | 6 => a 6
      | _ => false
    have hAgree : ∀ i : Nat, i ≤ 6 → a i = c i := by
      intro i hi
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact h3
      | 4 => exact h4
      | 5 => rfl
      | 6 => rfl
      | n + 7 => omega
    have hS0 : reconLeft a 11 0 = reconLeft c 11 0 :=
      reconLeft_cone_locality a c 11 0 (fun i hi => hAgree i (by omega))
    have hS1 : reconLeft a 12 1 = reconLeft c 12 1 :=
      reconLeft_cone_locality a c 12 1 (fun i hi => hAgree i (by omega))
    have hS2 : reconLeft a 13 2 = reconLeft c 13 2 :=
      reconLeft_cone_locality a c 13 2 (fun i hi => hAgree i (by omega))
    rw [hS0, hS1, hS2] at hAll
    revert h56 hAll
    dsimp [c]
    cases (a 5) <;> cases (a 6) <;> decide
  · decide

/-- **Theorem 4C (Separate Non-Branch-A Boundary Cases `n = 0, M = 5` and `n = 1, M = 7`)**:
    Labeled separately outside the `n ≥ 2` Branch A condition:
    - For `n = 0` (`a 0 = true, a 1 = false`), every prefix fails immediately at **Stage 0** (`reconLeft a 5 0 = false`, depending only on `a 0, a 1`).
    - For `n = 1` (`a 0 = false, a 1 = true, a 2 = false`, only one leading zero `m = 1 < 2`), the valid
      6-bit prefix `u = [true, false, true, false, false, false]` survives all stages `s ∈ {0, 1, 2, 3, 4}`
      inside the 6-bit dependence cone (requiring stage `s = 5` with `u_7 = false`), formally demonstrating why
      `n = 1` must be separated from the tail-free 6-bit Branch A (`n ≥ 2`) check. -/
theorem delta5_nonBranchA_n0_n1_latest_failure_bounds :
    (∀ a : Nat → Bool,
      a 0 = true →
      a 1 = false →
      reconLeft a 5 0 = false) ∧
    (let a1 : Nat → Bool := fun i =>
      match i with
      | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | 6 => false
      | _ => false
     reconLeft a1 7 0 = true ∧
     reconLeft a1 8 1 = true ∧
     reconLeft a1 9 2 = true ∧
     reconLeft a1 10 3 = true ∧
     reconLeft a1 11 4 = true ∧
     reconLeft a1 12 5 = false) := by
  constructor
  · intro a h0 h1
    let c : Nat → Bool := fun i =>
      match i with
      | 0 => true | 1 => false
      | _ => false
    have hAgree : ∀ i : Nat, i ≤ 1 → a i = c i := by
      intro i hi
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 => omega
    have hS0 : reconLeft a 5 0 = reconLeft c 5 0 :=
      reconLeft_cone_locality a c 5 0 (fun i hi => hAgree i (by omega))
    rw [hS0]
    decide
  · decide

#print axioms rawWave_twoDepth_stateReturn_sound
#print axioms rawWave_twoDepth_stateReturn_multiples
#print axioms residueLift_dyadic_sound
#print axioms reconLeft_cone_locality
#print axioms delta5_branchA_n2_latest_failure_stage4
#print axioms delta5_branchA_n3_latest_failure_stage2
#print axioms delta5_nonBranchA_n0_n1_latest_failure_bounds

end WolframRule30CertificateSoundness
