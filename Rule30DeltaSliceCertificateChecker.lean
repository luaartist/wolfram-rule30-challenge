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

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §5. Reusable Certificate-Checking Theorem (Branch Coverage + Witnesses + Leaves)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Executable check that column `delta` returns to its exact two-depth unwrapped state
    between `d0` and `d0 + P`. -/
def checkTwoDepthReturnCol (u : Nat → Bool) (delta d0 P : Nat) : Bool :=
  (rawWave u delta (d0 + P) == rawWave u delta d0) &&
  (rawWave u delta (d0 + 1 + P) == rawWave u delta (d0 + 1))

/-- Executable check that all columns `0 ≤ delta ≤ deltaMax` return to their exact
    two-depth unwrapped state between `d0` and `d0 + P`. -/
def checkTwoDepthReturnAll (u : Nat → Bool) (d0 P : Nat) : Nat → Bool
  | 0 => checkTwoDepthReturnCol u 0 d0 P
  | deltaMax + 1 =>
      checkTwoDepthReturnAll u d0 P deltaMax &&
      checkTwoDepthReturnCol u (deltaMax + 1) d0 P

/-- Soundness of `checkTwoDepthReturnCol`. -/
theorem checkTwoDepthReturnCol_sound (u : Nat → Bool) (delta d0 P : Nat)
    (h : checkTwoDepthReturnCol u delta d0 P = true) :
    rawWave u delta (d0 + P) = rawWave u delta d0 ∧
    rawWave u delta (d0 + 1 + P) = rawWave u delta (d0 + 1) := by
  unfold checkTwoDepthReturnCol at h
  revert h
  cases rawWave u delta (d0 + P) <;>
  cases rawWave u delta d0 <;>
  cases rawWave u delta (d0 + 1 + P) <;>
  cases rawWave u delta (d0 + 1) <;>
  decide

/-- Soundness of `checkTwoDepthReturnAll`: if the boolean checker returns `true`,
    every column `delta ≤ deltaMax` satisfies the unwrapped two-depth state return hypotheses. -/
theorem checkTwoDepthReturnAll_sound (u : Nat → Bool) (d0 P : Nat) :
    ∀ (deltaMax delta : Nat),
      checkTwoDepthReturnAll u d0 P deltaMax = true →
      delta ≤ deltaMax →
      rawWave u delta (d0 + P) = rawWave u delta d0 ∧
      rawWave u delta (d0 + 1 + P) = rawWave u delta (d0 + 1)
  | 0, delta, hAll, hLe => by
      have hZero : delta = 0 := by omega
      subst hZero
      exact checkTwoDepthReturnCol_sound u 0 d0 P hAll
  | deltaMax + 1, delta, hAll, hLe => by
      unfold checkTwoDepthReturnAll at hAll
      have hSplit :
          checkTwoDepthReturnAll u d0 P deltaMax = true ∧
          checkTwoDepthReturnCol u (deltaMax + 1) d0 P = true := by
        revert hAll
        cases checkTwoDepthReturnAll u d0 P deltaMax <;>
        cases checkTwoDepthReturnCol u (deltaMax + 1) d0 P <;>
        decide
      rcases (by omega : delta ≤ deltaMax ∨ delta = deltaMax + 1) with hLt | hEq
      · exact checkTwoDepthReturnAll_sound u d0 P deltaMax delta hSplit.1 hLt
      · subst hEq
        exact checkTwoDepthReturnCol_sound u (deltaMax + 1) d0 P hSplit.2

theorem bool_and4_eq_true (a b c d : Bool) (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bool_eq_false_of_beq (b : Bool) (h : (b == false) = true) : b = false := by
  revert h
  cases b <;> decide

/-- Executable terminal probe-contradiction witness checker:
    checks that `P` is even, `deltaProbe ≤ deltaMax`, all columns `0..deltaMax` satisfy
    the unwrapped two-depth state return at `(d0, P)`, and the probe evaluates to `false` at `d0`. -/
def checkTerminalProbeWitness (u : Nat → Bool) (deltaMax deltaProbe d0 P : Nat) : Bool :=
  (P % 2 == 0) &&
  (deltaProbe <= deltaMax) &&
  checkTwoDepthReturnAll u d0 P deltaMax &&
  (rawWave u deltaProbe d0 == false)

/-- **Theorem 5A (Soundness of Terminal Probe-Contradiction & State-Return Witness)**:
    If `checkTerminalProbeWitness u deltaMax deltaProbe d0 P = true` (with `1 ≤ d0`),
    then for every period multiple `m : Nat`, `rawWave u deltaProbe (d0 + m * P) = false`,
    so the required survival probe `rawWave u deltaProbe (d0 + m * P) = true` is impossible. -/
theorem checkTerminalProbeWitness_sound (u : Nat → Bool) (deltaMax deltaProbe d0 P : Nat)
    (hd0 : 1 ≤ d0)
    (hWit : checkTerminalProbeWitness u deltaMax deltaProbe d0 P = true) :
    ∀ m : Nat, ¬ (rawWave u deltaProbe (d0 + m * P) = true) := by
  unfold checkTerminalProbeWitness at hWit
  have h1 := bool_and4_eq_true
    (P % 2 == 0)
    (deltaProbe <= deltaMax)
    (checkTwoDepthReturnAll u d0 P deltaMax)
    (rawWave u deltaProbe d0 == false)
    hWit
  have hEven : P % 2 = 0 := of_decide_eq_true h1.1
  have hProbeLe : deltaProbe ≤ deltaMax := of_decide_eq_true h1.2.1
  have hRet := checkTwoDepthReturnAll_sound u d0 P deltaMax
  have hInitFalse : rawWave u deltaProbe d0 = false :=
    bool_eq_false_of_beq (rawWave u deltaProbe d0) h1.2.2.2
  intro m hTrue
  have hMult := rawWave_twoDepth_stateReturn_multiples u deltaMax d0 P hEven hd0
    (fun delta hLe => (hRet delta h1.2.2.1 hLe).1)
    (fun delta hLe => (hRet delta h1.2.2.1 hLe).2)
    deltaProbe hProbeLe 0 m
  have hAdd : d0 + 0 + m * P = d0 + m * P := by omega
  have hAdd0 : d0 + 0 = d0 := by omega
  rw [hAdd, hAdd0] at hMult
  rw [hMult, hInitFalse] at hTrue
  contradiction

/-- Terminal elimination reason in a residue-class slice certificate. -/
inductive TerminalReason where
  | oddProbe
  | gmCollision
  deriving DecidableEq, Repr

/-- Inductive residue-class branching certificate tree supporting:
    - `leaf`: terminal elimination at `(stage, modulus, residue)` with `TerminalReason`,
    - `step1`: factor-1 stage advancement (`modulus` unchanged),
    - `split2`: factor-2 dyadic split into `r mod 2M` and `(r + M) mod 2M`,
    - `split4`: factor-4 dyadic split into `r + j*M mod 4M` for `j ∈ {0, 1, 2, 3}`. -/
inductive CertTree where
  | leaf (stage : Nat) (modulus : Nat) (residue : Nat) (reason : TerminalReason)
  | step1 (stage : Nat) (modulus : Nat) (residue : Nat) (child : CertTree)
  | split2 (stage : Nat) (modulus : Nat) (residue : Nat) (child0 child1 : CertTree)
  | split4 (stage : Nat) (modulus : Nat) (residue : Nat) (c0 c1 c2 c3 : CertTree)
  deriving DecidableEq, Repr

/-- Total number of rows/nodes recorded in a `CertTree`. -/
def treeNodeCount : CertTree → Nat
  | .leaf _ _ _ _ => 1
  | .step1 _ _ _ c => 1 + treeNodeCount c
  | .split2 _ _ _ c0 c1 => 1 + treeNodeCount c0 + treeNodeCount c1
  | .split4 _ _ _ c0 c1 c2 c3 =>
      1 + treeNodeCount c0 + treeNodeCount c1 + treeNodeCount c2 + treeNodeCount c3

/-- Executable boolean validator for a `CertTree` rooted at `(expectedM, expectedR)`. -/
def checkCertTree (leafOk : Nat → Nat → Nat → TerminalReason → Bool) :
    CertTree → Nat → Nat → Bool
  | .leaf s M r reason, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) && leafOk s M r reason
  | .step1 _ M r c, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) && checkCertTree leafOk c M r
  | .split2 _ M r c0 c1, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) &&
      checkCertTree leafOk c0 (2 * M) r &&
      checkCertTree leafOk c1 (2 * M) (r + M)
  | .split4 _ M r c0 c1 c2 c3, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) &&
      checkCertTree leafOk c0 (4 * M) r &&
      checkCertTree leafOk c1 (4 * M) (r + M) &&
      checkCertTree leafOk c2 (4 * M) (r + 2 * M) &&
      checkCertTree leafOk c3 (4 * M) (r + 3 * M)

/-- Executable validator for a complete initial mod-8 certificate forest `t0 .. t7`. -/
def checkMod8Forest (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree) : Bool :=
  checkCertTree leafOk t0 8 0 &&
  checkCertTree leafOk t1 8 1 &&
  checkCertTree leafOk t2 8 2 &&
  checkCertTree leafOk t3 8 3 &&
  checkCertTree leafOk t4 8 4 &&
  checkCertTree leafOk t5 8 5 &&
  checkCertTree leafOk t6 8 6 &&
  checkCertTree leafOk t7 8 7

/-- Factor-4 residue split soundness derived directly by composing `residueLift_dyadic_sound`. -/
theorem residueLift_quad_sound (Survives : Nat → Prop) (M r : Nat)
    (h0 : ∀ q : Nat, ¬ Survives (r + q * (4 * M)))
    (h1 : ∀ q : Nat, ¬ Survives ((r + M) + q * (4 * M)))
    (h2 : ∀ q : Nat, ¬ Survives ((r + 2 * M) + q * (4 * M)))
    (h3 : ∀ q : Nat, ¬ Survives ((r + 3 * M) + q * (4 * M))) :
    ∀ k : Nat, ¬ Survives (r + k * M) := by
  have hMul4 : 2 * (2 * M) = 4 * M := by omega
  have hEven : ∀ q : Nat, ¬ Survives (r + q * (2 * M)) := by
    apply residueLift_dyadic_sound Survives (2 * M) r
    · intro q; rw [hMul4]; exact h0 q
    · intro q; rw [hMul4]; exact h2 q
  have hOdd : ∀ q : Nat, ¬ Survives ((r + M) + q * (2 * M)) := by
    apply residueLift_dyadic_sound Survives (2 * M) (r + M)
    · intro q; rw [hMul4]; exact h1 q
    · intro q
      have hAdd3 : (r + M) + 2 * M = r + 3 * M := by omega
      rw [hMul4, hAdd3]
      exact h3 q
  exact residueLift_dyadic_sound Survives M r hEven hOdd

/-- **Theorem 5B (Soundness of `checkCertTree`)**:
    If `checkCertTree leafOk t expectedM expectedR = true` and every accepted leaf refutes
    all elements in its arithmetic progression, then no candidate in `expectedR + k * expectedM` survives. -/
theorem checkCertTree_sound (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ (t : CertTree) (expectedM expectedR : Nat),
      checkCertTree leafOk t expectedM expectedR = true →
      ∀ k : Nat, ¬ Survives (expectedR + k * expectedM)
  | .leaf s M r reason, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    leafOk s M r reason = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;> cases leafOk s M r reason <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      exact hLeafSound s M r reason hSplit.2.2
  | .step1 s M r c, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    checkCertTree leafOk c M r = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;> cases checkCertTree leafOk c M r <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      exact checkCertTree_sound Survives leafOk hLeafSound c M r hSplit.2.2
  | .split2 s M r c0 c1, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    checkCertTree leafOk c0 (2 * M) r = true ∧
                    checkCertTree leafOk c1 (2 * M) (r + M) = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;>
        cases checkCertTree leafOk c0 (2 * M) r <;>
        cases checkCertTree leafOk c1 (2 * M) (r + M) <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      have ih0 := checkCertTree_sound Survives leafOk hLeafSound c0 (2 * M) r hSplit.2.2.1
      have ih1 := checkCertTree_sound Survives leafOk hLeafSound c1 (2 * M) (r + M) hSplit.2.2.2
      exact residueLift_dyadic_sound Survives M r ih0 ih1
  | .split4 s M r c0 c1 c2 c3, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    checkCertTree leafOk c0 (4 * M) r = true ∧
                    checkCertTree leafOk c1 (4 * M) (r + M) = true ∧
                    checkCertTree leafOk c2 (4 * M) (r + 2 * M) = true ∧
                    checkCertTree leafOk c3 (4 * M) (r + 3 * M) = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;>
        cases checkCertTree leafOk c0 (4 * M) r <;>
        cases checkCertTree leafOk c1 (4 * M) (r + M) <;>
        cases checkCertTree leafOk c2 (4 * M) (r + 2 * M) <;>
        cases checkCertTree leafOk c3 (4 * M) (r + 3 * M) <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      have ih0 := checkCertTree_sound Survives leafOk hLeafSound c0 (4 * M) r hSplit.2.2.1
      have ih1 := checkCertTree_sound Survives leafOk hLeafSound c1 (4 * M) (r + M) hSplit.2.2.2.1
      have ih2 := checkCertTree_sound Survives leafOk hLeafSound c2 (4 * M) (r + 2 * M) hSplit.2.2.2.2.1
      have ih3 := checkCertTree_sound Survives leafOk hLeafSound c3 (4 * M) (r + 3 * M) hSplit.2.2.2.2.2
      exact residueLift_quad_sound Survives M r ih0 ih1 ih2 ih3

/-- **Theorem 5C (Reusable Slice Certificate-Checking Theorem)**:
    If a slice certificate forest `(t0 .. t7)` has complete branching coverage (`checkMod8Forest = true`)
    and every terminal leaf has a sound contradiction (`hLeafSound`), then **no candidate in the slice survives**. -/
theorem reusable_slice_certificate_sound (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree)
    (hForest : checkMod8Forest leafOk t0 t1 t2 t3 t4 t5 t6 t7 = true)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n := by
  unfold checkMod8Forest at hForest
  have hSplit :
      checkCertTree leafOk t0 8 0 = true ∧
      checkCertTree leafOk t1 8 1 = true ∧
      checkCertTree leafOk t2 8 2 = true ∧
      checkCertTree leafOk t3 8 3 = true ∧
      checkCertTree leafOk t4 8 4 = true ∧
      checkCertTree leafOk t5 8 5 = true ∧
      checkCertTree leafOk t6 8 6 = true ∧
      checkCertTree leafOk t7 8 7 = true := by
    revert hForest
    cases checkCertTree leafOk t0 8 0 <;>
    cases checkCertTree leafOk t1 8 1 <;>
    cases checkCertTree leafOk t2 8 2 <;>
    cases checkCertTree leafOk t3 8 3 <;>
    cases checkCertTree leafOk t4 8 4 <;>
    cases checkCertTree leafOk t5 8 5 <;>
    cases checkCertTree leafOk t6 8 6 <;>
    cases checkCertTree leafOk t7 8 7 <;> decide
  have c0 := checkCertTree_sound Survives leafOk hLeafSound t0 8 0 hSplit.1
  have c1 := checkCertTree_sound Survives leafOk hLeafSound t1 8 1 hSplit.2.1
  have c2 := checkCertTree_sound Survives leafOk hLeafSound t2 8 2 hSplit.2.2.1
  have c3 := checkCertTree_sound Survives leafOk hLeafSound t3 8 3 hSplit.2.2.2.1
  have c4 := checkCertTree_sound Survives leafOk hLeafSound t4 8 4 hSplit.2.2.2.2.1
  have c5 := checkCertTree_sound Survives leafOk hLeafSound t5 8 5 hSplit.2.2.2.2.2.1
  have c6 := checkCertTree_sound Survives leafOk hLeafSound t6 8 6 hSplit.2.2.2.2.2.2.1
  have c7 := checkCertTree_sound Survives leafOk hLeafSound t7 8 7 hSplit.2.2.2.2.2.2.2
  intro n
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
                     n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with
    r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7
  · have hEq : n = 0 + (n / 8) * 8 := by omega
    rw [hEq]; exact c0 (n / 8)
  · have hEq : n = 1 + (n / 8) * 8 := by omega
    rw [hEq]; exact c1 (n / 8)
  · have hEq : n = 2 + (n / 8) * 8 := by omega
    rw [hEq]; exact c2 (n / 8)
  · have hEq : n = 3 + (n / 8) * 8 := by omega
    rw [hEq]; exact c3 (n / 8)
  · have hEq : n = 4 + (n / 8) * 8 := by omega
    rw [hEq]; exact c4 (n / 8)
  · have hEq : n = 5 + (n / 8) * 8 := by omega
    rw [hEq]; exact c5 (n / 8)
  · have hEq : n = 6 + (n / 8) * 8 := by omega
    rw [hEq]; exact c6 (n / 8)
  · have hEq : n = 7 + (n / 8) * 8 := by omega
    rw [hEq]; exact c7 (n / 8)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §6. Concrete Kernel Check of the 116-Row `Δ = 5` Certificate Tree
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- The 59 terminal leaves of the exported 116-row `Δ = 5` certificate (`delta5_stage0_to_13_full_tree_wl.csv`). -/
def delta5TerminalLeafOk (stage M r : Nat) (reason : TerminalReason) : Bool :=
  match stage, M, r, reason with
  | 0, 8, 0, .oddProbe => true
  | 0, 8, 4, .oddProbe => true
  | 1, 16, 1, .oddProbe => true
  | 1, 16, 14, .oddProbe => true
  | 1, 16, 15, .oddProbe => true
  | 1, 16, 10, .oddProbe => true
  | 1, 16, 3, .gmCollision => true
  | 1, 16, 11, .oddProbe => true
  | 1, 16, 13, .oddProbe => true
  | 2, 32, 9, .oddProbe => true
  | 2, 32, 22, .oddProbe => true
  | 2, 32, 23, .oddProbe => true
  | 2, 32, 18, .oddProbe => true
  | 2, 32, 5, .oddProbe => true
  | 4, 128, 25, .oddProbe => true
  | 4, 128, 102, .oddProbe => true
  | 4, 128, 57, .oddProbe => true
  | 4, 128, 121, .gmCollision => true
  | 4, 128, 6, .oddProbe => true
  | 4, 128, 71, .oddProbe => true
  | 4, 128, 39, .gmCollision => true
  | 4, 128, 103, .oddProbe => true
  | 4, 128, 2, .oddProbe => true
  | 4, 128, 53, .oddProbe => true
  | 4, 128, 117, .gmCollision => true
  | 4, 128, 98, .oddProbe => true
  | 4, 128, 21, .oddProbe => true
  | 5, 256, 89, .oddProbe => true
  | 5, 256, 38, .gmCollision => true
  | 5, 256, 166, .oddProbe => true
  | 5, 256, 70, .oddProbe => true
  | 5, 256, 66, .oddProbe => true
  | 5, 256, 34, .gmCollision => true
  | 5, 256, 162, .oddProbe => true
  | 5, 256, 85, .oddProbe => true
  | 6, 512, 217, .oddProbe => true
  | 6, 512, 473, .oddProbe => true
  | 6, 512, 194, .gmCollision => true
  | 6, 512, 213, .oddProbe => true
  | 6, 512, 469, .oddProbe => true
  | 7, 1024, 710, .oddProbe => true
  | 7, 1024, 454, .oddProbe => true
  | 7, 512, 263, .oddProbe => true
  | 7, 512, 135, .oddProbe => true
  | 7, 512, 391, .gmCollision => true
  | 7, 1024, 450, .oddProbe => true
  | 8, 1024, 966, .gmCollision => true
  | 8, 1024, 519, .oddProbe => true
  | 8, 1024, 962, .gmCollision => true
  | 9, 4096, 198, .oddProbe => true
  | 9, 4096, 2246, .oddProbe => true
  | 9, 4096, 3270, .gmCollision => true
  | 9, 2048, 7, .gmCollision => true
  | 11, 8192, 1222, .oddProbe => true
  | 11, 4096, 3079, .gmCollision => true
  | 12, 8192, 5318, .oddProbe => true
  | 12, 8192, 5127, .oddProbe => true
  | 13, 16384, 1031, .oddProbe => true
  | 13, 16384, 9223, .oddProbe => true
  | _, _, _, _ => false

def delta5Tree0 : CertTree := .leaf 0 8 0 .oddProbe

def delta5Tree1 : CertTree :=
  .split2 0 8 1
    (.leaf 1 16 1 .oddProbe)
    (.split2 1 16 9
      (.leaf 2 32 9 .oddProbe)
      (.split2 2 32 25
        (.split2 3 64 25
          (.leaf 4 128 25 .oddProbe)
          (.split2 4 128 89
            (.leaf 5 256 89 .oddProbe)
            (.split2 5 256 217
              (.leaf 6 512 217 .oddProbe)
              (.leaf 6 512 473 .oddProbe))))
        (.split2 3 64 57
          (.leaf 4 128 57 .oddProbe)
          (.leaf 4 128 121 .gmCollision))))

def delta5Tree2 : CertTree :=
  .split2 0 8 2
    (.split2 1 16 2
      (.split2 2 32 2
        (.split2 3 64 2
          (.leaf 4 128 2 .oddProbe)
          (.split2 4 128 66
            (.leaf 5 256 66 .oddProbe)
            (.split2 5 256 194
              (.leaf 6 512 194 .gmCollision)
              (.split2 6 512 450
                (.leaf 7 1024 450 .oddProbe)
                (.step1 7 1024 962
                  (.leaf 8 1024 962 .gmCollision))))))
        (.split2 3 64 34
          (.split2 4 128 34
            (.leaf 5 256 34 .gmCollision)
            (.leaf 5 256 162 .oddProbe))
          (.leaf 4 128 98 .oddProbe)))
      (.leaf 2 32 18 .oddProbe))
    (.leaf 1 16 10 .oddProbe)

def delta5Tree3 : CertTree :=
  .split2 0 8 3
    (.leaf 1 16 3 .gmCollision)
    (.leaf 1 16 11 .oddProbe)

def delta5Tree4 : CertTree := .leaf 0 8 4 .oddProbe

def delta5Tree5 : CertTree :=
  .split2 0 8 5
    (.split2 1 16 5
      (.leaf 2 32 5 .oddProbe)
      (.split2 2 32 21
        (.split2 3 64 21
          (.leaf 4 128 21 .oddProbe)
          (.split2 4 128 85
            (.leaf 5 256 85 .oddProbe)
            (.split2 5 256 213
              (.leaf 6 512 213 .oddProbe)
              (.leaf 6 512 469 .oddProbe))))
        (.split2 3 64 53
          (.leaf 4 128 53 .oddProbe)
          (.leaf 4 128 117 .gmCollision))))
    (.leaf 1 16 13 .oddProbe)

def delta5Tree6 : CertTree :=
  .split2 0 8 6
    (.split2 1 16 6
      (.split2 2 32 6
        (.split2 3 64 6
          (.leaf 4 128 6 .oddProbe)
          (.split2 4 128 70
            (.leaf 5 256 70 .oddProbe)
            (.split2 5 256 198
              (.split2 6 512 198
                (.step1 7 1024 198
                  (.split4 8 1024 198
                    (.leaf 9 4096 198 .oddProbe)
                    (.split2 9 4096 1222
                      (.step1 10 8192 1222
                        (.leaf 11 8192 1222 .oddProbe))
                      (.step1 10 8192 5318
                        (.step1 11 8192 5318
                          (.leaf 12 8192 5318 .oddProbe))))
                    (.leaf 9 4096 2246 .oddProbe)
                    (.leaf 9 4096 3270 .gmCollision)))
                (.leaf 7 1024 710 .oddProbe))
              (.split2 6 512 454
                (.leaf 7 1024 454 .oddProbe)
                (.step1 7 1024 966
                  (.leaf 8 1024 966 .gmCollision))))))
        (.split2 3 64 38
          (.split2 4 128 38
            (.leaf 5 256 38 .gmCollision)
            (.leaf 5 256 166 .oddProbe))
          (.leaf 4 128 102 .oddProbe)))
      (.leaf 2 32 22 .oddProbe))
    (.leaf 1 16 14 .oddProbe)

def delta5Tree7 : CertTree :=
  .split2 0 8 7
    (.split2 1 16 7
      (.split2 2 32 7
        (.split2 3 64 7
          (.step1 4 128 7
            (.split2 5 128 7
              (.split2 6 256 7
                (.split2 7 512 7
                  (.split2 8 1024 7
                    (.leaf 9 2048 7 .gmCollision)
                    (.step1 9 2048 1031
                      (.split2 10 2048 1031
                        (.split2 11 4096 1031
                          (.split2 12 8192 1031
                            (.leaf 13 16384 1031 .oddProbe)
                            (.leaf 13 16384 9223 .oddProbe))
                          (.leaf 12 8192 5127 .oddProbe))
                        (.leaf 11 4096 3079 .gmCollision))))
                  (.leaf 8 1024 519 .oddProbe))
                (.leaf 7 512 263 .oddProbe))
              (.split2 6 256 135
                (.leaf 7 512 135 .oddProbe)
                (.leaf 7 512 391 .gmCollision))))
          (.leaf 4 128 71 .oddProbe))
        (.split2 3 64 39
          (.leaf 4 128 39 .gmCollision)
          (.leaf 4 128 103 .oddProbe)))
      (.leaf 2 32 23 .oddProbe))
    (.leaf 1 16 15 .oddProbe)

/-- Exact verification that the 8 certificate trees contain all 116 rows of the exported `Δ = 5` certificate. -/
theorem delta5_forest_node_count_eq_116 :
    treeNodeCount delta5Tree0 + treeNodeCount delta5Tree1 +
    treeNodeCount delta5Tree2 + treeNodeCount delta5Tree3 +
    treeNodeCount delta5Tree4 + treeNodeCount delta5Tree5 +
    treeNodeCount delta5Tree6 + treeNodeCount delta5Tree7 = 116 := rfl

/-- Kernel verification (`decide`) that the 116-row `Δ = 5` certificate forest has complete branching coverage
    from `0..7 mod 8` down to Stage 13 (`mod 16384`) and every terminal leaf is in `delta5TerminalLeafOk`. -/
theorem delta5_forest_valid :
    checkMod8Forest delta5TerminalLeafOk
      delta5Tree0 delta5Tree1 delta5Tree2 delta5Tree3
      delta5Tree4 delta5Tree5 delta5Tree6 delta5Tree7 = true := by
  decide

/-- **Theorem 6 (End-to-End 116-Row `Δ = 5` Certificate Closure via Reusable Checker)**:
    Instantiating `reusable_slice_certificate_sound` with `delta5_forest_valid` proves that if every
    terminal leaf `(s, M, r, reason)` in `delta5TerminalLeafOk` refutes its progression `r + q * M`,
    then **no candidate `n : Nat` in slice `Δ = 5` survives**. -/
theorem delta5_full_116row_certificate_closure (Survives : Nat → Prop)
    (hLeafSound : ∀ s M r reason,
      delta5TerminalLeafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n :=
  reusable_slice_certificate_sound Survives delta5TerminalLeafOk
    delta5Tree0 delta5Tree1 delta5Tree2 delta5Tree3
    delta5Tree4 delta5Tree5 delta5Tree6 delta5Tree7
    delta5_forest_valid hLeafSound

#print axioms rawWave_twoDepth_stateReturn_sound
#print axioms rawWave_twoDepth_stateReturn_multiples
#print axioms residueLift_dyadic_sound
#print axioms reconLeft_cone_locality
#print axioms delta5_branchA_n2_latest_failure_stage4
#print axioms delta5_branchA_n3_latest_failure_stage2
#print axioms delta5_nonBranchA_n0_n1_latest_failure_bounds
#print axioms checkTerminalProbeWitness_sound
#print axioms reusable_slice_certificate_sound
#print axioms delta5_forest_node_count_eq_116
#print axioms delta5_forest_valid
#print axioms delta5_full_116row_certificate_closure

end WolframRule30CertificateSoundness
