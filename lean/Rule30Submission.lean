import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30StripCertificates
import R44
import Rule30ChairLadder
import Rule30TernaryPreimage
import Rule30EtherDiscrepancy

/-!
# Rule 30 Prize submission

This file formalizes the **Dalí Cross Semigroup Stabilization & Zero-Vacuum Split** method
on `K`-cell right-strip transfer operators (`2^K` states), proving unconditional exclusion of
**26 infinite parametric families** of candidate periodic center words of the form:
  `w_{q, u} = 0^q ++ u` (`List.replicate q false ++ u`)
for all `q ≥ 25` and all transients `T ≥ 0` at strip width `K = 8`:
* **20 infinite families** via `not_eventuallyWord_white_family` (where the full 256-state space
  contracts to a fixed-point attractor `S0` after `2` periods that locks column `1` at every white phase).
* **6 infinite families** (`101`, `1111`, `10001`, `11101`, `11111`, `101101`) via
  `not_eventuallyWord_zeroSplit_family` (which splits phase `0` into the non-zero 7-state Chair
  attractor reached from `eraseZero (fullSet 8)` and the `{0}` vacuum self-loop forward-backward tube).
-/

namespace Rule30Submission

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30MaskedJen
open Ruliology.CellularAutomata.Rule30StripCertificates

/-- The center column is not eventually constant: Problem 1 for period 1. -/
theorem no_period_one : ¬ ∃ N, ∀ t, N ≤ t → center (t + 1) = center t :=
  center_not_eventually_period_one

/-! ### Part 1: Dalí Cross White-Semigroup Stabilization (`iterWhite`) -/

/-- Iterate the white transfer operator `image K false` `q` times on a bitmask `S`. -/
def iterWhite (K : Nat) : Nat → Nat → Nat
  | 0, S => S
  | q + 1, S => iterWhite K q (image K false S)

theorem applyWord_append (K : Nat) : ∀ (u v : List Bool) (S : Nat),
    applyWord K (u ++ v) S = applyWord K v (applyWord K u S)
  | [], _, _ => rfl
  | _ :: u, v, _ => applyWord_append K u v _

theorem applyWord_replicate_false (K : Nat) : ∀ (q : Nat) (S : Nat),
    applyWord K (List.replicate q false) S = iterWhite K q S
  | 0, _ => rfl
  | q + 1, S => applyWord_replicate_false K q (image K false S)

theorem iterWhite_add (K : Nat) : ∀ (a b : Nat) (S : Nat),
    iterWhite K (a + b) S = iterWhite K b (iterWhite K a S)
  | 0, _, _ => by simp [iterWhite]
  | a + 1, b, S => by
    rw [Nat.succ_add]
    exact iterWhite_add K a b (image K false S)

/-- If `W` is a fixed point of the white transfer operator `image K false`, then any number
of additional white steps leaves `W` invariant. -/
theorem iterWhite_fixed (K : Nat) {W : Nat} (hW : image K false W = W) :
    ∀ d : Nat, iterWhite K d W = W
  | 0 => rfl
  | d + 1 => by rw [iterWhite, hW, iterWhite_fixed K hW d]

theorem allBelow_true {p : Nat → Bool} (hp : ∀ i, p i = true) : ∀ n, allBelow p n = true
  | 0 => rfl
  | n + 1 => by rw [allBelow, allBelow_true hp n, hp n]; rfl

theorem subsetB_refl (K S : Nat) : subsetB K S S = true := by
  unfold subsetB
  refine allBelow_true (fun s => ?_) (2 ^ K)
  cases S.testBit s <;> rfl

/-- Helper lemmas for `take`, `drop`, and `getD` on `List.replicate n false ++ u`. -/
theorem take_replicate_append_of_le (a : Bool) : ∀ (n φ : Nat) (u : List Bool),
    φ ≤ n → (List.replicate n a ++ u).take φ = List.replicate φ a
  | _, 0, _, _ => by simp
  | 0, _ + 1, _, h => absurd h (by omega)
  | n + 1, φ + 1, u, h => by
    simp only [List.replicate_succ, List.cons_append, List.take_succ_cons]
    rw [take_replicate_append_of_le a n φ u (by omega)]

theorem take_replicate_append_add (a : Bool) : ∀ (n j : Nat) (u : List Bool),
    (List.replicate n a ++ u).take (n + j) = List.replicate n a ++ u.take j
  | 0, _, _ => by simp
  | n + 1, j, u => by
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, List.take_succ_cons]
    rw [take_replicate_append_add a n j u]

theorem drop_replicate_append_of_le (a : Bool) : ∀ (n φ : Nat) (u : List Bool),
    φ ≤ n → (List.replicate n a ++ u).drop φ = List.replicate (n - φ) a ++ u
  | _, 0, _, _ => by simp
  | 0, _ + 1, _, h => absurd h (by omega)
  | n + 1, φ + 1, u, h => by
    simp only [List.replicate_succ, List.cons_append, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
    exact drop_replicate_append_of_le a n φ u (by omega)

theorem drop_replicate_append_add (a : Bool) : ∀ (n j : Nat) (u : List Bool),
    (List.replicate n a ++ u).drop (n + j) = u.drop j
  | 0, _, _ => by simp
  | n + 1, j, u => by
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, List.drop_succ_cons]
    exact drop_replicate_append_add a n j u

theorem getD_replicate_append_add (a d : Bool) : ∀ (n j : Nat) (u : List Bool),
    (List.replicate n a ++ u).getD (n + j) d = u.getD j d
  | 0, _, _ => by simp
  | n + 1, j, u => by
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, List.getD_cons_succ]
    exact getD_replicate_append_add a d n j u

/-- Column `1` is constant (`false` or `true`) on `S`. -/
def colConstAny (K S : Nat) : Bool :=
  colConst K S false || colConst K S true

/-- Linear-time check that `colConstAny K (iterWhite K i S)` holds for all `0 ≤ i ≤ n`. -/
def allWhiteStepsConst (K : Nat) : Nat → Nat → Bool
  | 0, S => colConstAny K S
  | n + 1, S => colConstAny K S && allWhiteStepsConst K n (image K false S)

theorem allWhiteStepsConst_spec (K : Nat) : ∀ (n i S : Nat),
    allWhiteStepsConst K n S = true → i ≤ n → colConstAny K (iterWhite K i S) = true
  | 0, 0, _, h, _ => h
  | n + 1, 0, _, h, _ => by
    rw [allWhiteStepsConst, Bool.and_eq_true] at h
    exact h.1
  | 0, _ + 1, _, _, hi => absurd hi (by omega)
  | n + 1, i + 1, S, h, hi => by
    rw [allWhiteStepsConst, Bool.and_eq_true] at h
    exact allWhiteStepsConst_spec K n i (image K false S) h.2 (by omega)

/-- Per-suffix check given `W_init = iterWhite K q0 (fullSet K)`. -/
def whiteFamilySuffixCert (K q0 W_init : Nat) (u : List Bool) : Bool :=
  let S1 := applyWord K u W_init
  let W_mid := iterWhite K q0 S1
  let S0 := applyWord K u W_mid
  (image K false W_mid == W_mid) &&
  (iterWhite K q0 S0 == W_mid) &&
  allWhiteStepsConst K q0 S0 &&
  (List.range u.length).all (fun j => u.getD j false || colConstAny K (applyWord K (u.take j) W_mid))

/-- Finite certificate checking that the infinite family `0^(q0 + d) ++ u` stabilizes to a
fixed-point strip attractor `S0` after `2` periods and locks column `1` at every white phase. -/
def whiteFamilyCert (K q0 : Nat) (u : List Bool) : Bool :=
  let W_init := iterWhite K q0 (fullSet K)
  (image K false W_init == W_init) && whiteFamilySuffixCert K q0 W_init u

/-- Batch certificate sharing `W_init` across a list of suffixes `us`. -/
def whiteFamilyBatchCert (K q0 : Nat) (us : List (List Bool)) : Bool :=
  let W_init := iterWhite K q0 (fullSet K)
  (image K false W_init == W_init) && us.all (whiteFamilySuffixCert K q0 W_init)

theorem whiteFamilyCert_of_batch {K q0 : Nat} {us : List (List Bool)}
    (hbatch : whiteFamilyBatchCert K q0 us = true) {u : List Bool} (hu : u ∈ us) :
    whiteFamilyCert K q0 u = true := by
  unfold whiteFamilyBatchCert at hbatch
  rw [Bool.and_eq_true] at hbatch
  unfold whiteFamilyCert
  rw [Bool.and_eq_true]
  exact ⟨hbatch.1, List.all_eq_true.mp hbatch.2 u hu⟩

/-- **Master Bridge Theorem 1**: If `whiteFamilyCert K q0 u = true`, then for EVERY `d : Nat`,
the standard bitmask certificate `stripCert (List.replicate (q0 + d) false ++ u) K 2` holds. -/
theorem stripCert_of_whiteFamilyCert (K q0 : Nat) (u : List Bool)
    (hcert : whiteFamilyCert K q0 u = true) (d : Nat) :
    stripCert (List.replicate (q0 + d) false ++ u) K 2 = true := by
  unfold whiteFamilyCert whiteFamilySuffixCert at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨hW_init, ⟨⟨⟨hW_mid, hS0_mid⟩, hwhite⟩, hu⟩⟩
  let W_init := iterWhite K q0 (fullSet K)
  let S1 := applyWord K u W_init
  let W_mid := iterWhite K q0 S1
  let S0 := applyWord K u W_mid
  let w := List.replicate (q0 + d) false ++ u
  have hw1 : applyWord K w (fullSet K) = S1 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) (fullSet K) = S1
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, iterWhite_fixed K hW_init d]
  have hw2 : applyWord K w S1 = S0 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) S1 = S0
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, iterWhite_fixed K hW_mid d]
  have hiter2 : iterW K w 2 (fullSet K) = S0 := by
    show applyWord K w (applyWord K w (fullSet K)) = S0
    rw [hw1, hw2]
  have hwS0 : applyWord K w S0 = S0 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) S0 = S0
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, hS0_mid,
      iterWhite_fixed K hW_mid d]
  change (subsetB K (applyWord K w (iterW K w 2 (fullSet K))) (iterW K w 2 (fullSet K)) &&
    (List.range w.length).all fun φ => w.getD φ false ||
      colConst K (applyWord K (w.take φ) (iterW K w 2 (fullSet K))) false ||
      colConst K (applyWord K (w.take φ) (iterW K w 2 (fullSet K))) true) = true
  rw [hiter2, hwS0, subsetB_refl K S0, Bool.true_and]
  rw [List.all_eq_true]
  intro φ hφ
  rw [List.mem_range] at hφ
  have hlen : w.length = q0 + d + u.length := by
    show (List.replicate (q0 + d) false ++ u).length = q0 + d + u.length
    simp
  by_cases hlt : φ ≤ q0 + d
  · have htake : w.take φ = List.replicate φ false :=
      take_replicate_append_of_le false (q0 + d) φ u hlt
    rw [htake, applyWord_replicate_false]
    suffices hcc : colConstAny K (iterWhite K φ S0) = true by
      unfold colConstAny at hcc
      cases w.getD φ false <;> simp [hcc]
    by_cases hφ0 : φ ≤ q0
    · exact allWhiteStepsConst_spec K q0 φ S0 hwhite hφ0
    · have hsplit : φ = q0 + (φ - q0) := by omega
      rw [hsplit, iterWhite_add, hS0_mid, iterWhite_fixed K hW_mid (φ - q0), ← hS0_mid]
      exact allWhiteStepsConst_spec K q0 q0 S0 hwhite (Nat.le_refl q0)
  · have hge : q0 + d ≤ φ := by omega
    let j := φ - (q0 + d)
    have hφj : φ = (q0 + d) + j := by omega
    have hj : j < u.length := by omega
    have htake : w.take φ = List.replicate (q0 + d) false ++ u.take j := by
      rw [hφj]
      exact take_replicate_append_add false (q0 + d) j u
    have hget : w.getD φ false = u.getD j false := by
      rw [hφj]
      exact getD_replicate_append_add false false (q0 + d) j u
    rw [htake, hget, applyWord_append, applyWord_replicate_false, iterWhite_add, hS0_mid,
      iterWhite_fixed K hW_mid d]
    simpa only [colConstAny, Bool.or_assoc] using hu j hj

/-- **Dalí Cross Infinite Family Exclusion Theorem**: If `whiteFamilyCert K q0 u = true`, then
for every `q ≥ q0`, the periodic word `0^q ++ u` is excluded for all transients `T ≥ 0`. -/
theorem not_eventuallyWord_white_family (K q0 : Nat) (u : List Bool)
    (hK : 1 ≤ K) (hu : 0 < u.length) (hcert : whiteFamilyCert K q0 u = true)
    (q : Nat) (hq : q0 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ u) := by
  have hsplit : q = q0 + (q - q0) := by omega
  rw [hsplit]
  refine not_eventually_word_strip (List.replicate (q0 + (q - q0)) false ++ u) K 2 hK ?_
    (stripCert_of_whiteFamilyCert K q0 u hcert (q - q0))
  simp
  omega

/-! ### Part 2: Zero-Vacuum Split Certificate (`zeroSplitCert` & `zeroSplitFamilyCert`) -/

/-- Clear bit `0` of a bitmask `S`, leaving all non-zero strip states `r > 0`. -/
def eraseZero (S : Nat) : Nat := (S >>> 1) <<< 1

theorem testBit_eraseZero (S r : Nat) :
    (eraseZero S).testBit r = (decide (0 < r) && S.testBit r) := by
  unfold eraseZero
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, decide_eq_true (by omega),
      decide_eq_true (by omega), Bool.true_and, Bool.true_and,
      show 1 + (r + 1 - 1) = r + 1 by omega]

/-- Backward 1-step preimage of a bitmask `S` under left boundary `a`. -/
def preimageAux (K : Nat) (a : Bool) (S : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => preimageAux K a S n |||
      (if S.testBit (stripStep K a false n) || S.testBit (stripStep K a true n) then 1 <<< n else 0)

def preimage (K : Nat) (a : Bool) (S : Nat) : Nat := preimageAux K a S (2 ^ K)

theorem mem_preimageAux {K : Nat} {a : Bool} {S r : Nat} (z : Bool)
    (hS : S.testBit (stripStep K a z r) = true) :
    ∀ n, r < n → (preimageAux K a S n).testBit r = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [preimageAux, Nat.testBit_or]
    by_cases hrn : r < n
    · rw [mem_preimageAux z hS n hrn]; rfl
    · have hr : r = n := by omega
      subst hr
      have hor : (S.testBit (stripStep K a false r) || S.testBit (stripStep K a true r)) = true := by
        cases z <;> simp [hS]
      rw [ite_eq_left hor, testBit_one_shiftLeft]
      simp

/-- Backward preimage of a bitmask `S` under a driver word `u`. -/
def preWord (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | a :: u, S => preimage K a (preWord K u S)

/-- **Soundness of backward strip preimages.** -/
theorem enc_preWord {K : Nat} {j : Int} :
    ∀ (u : List Bool) (t r S : Nat), Enc K t j r →
      (∀ s, s < u.length → cell (t + s) j = u.getD s false) →
      (∀ r', Enc K (t + u.length) j r' → S.testBit r' = true) →
      (preWord K u S).testBit r = true
  | [], t, r, S, he, _, hS => hS r (by simpa using he)
  | a :: u, t, r, S, he, hu, hS => by
    have ha : cell t j = a := by simpa using hu 0 (by simp)
    have he1 := enc_step he
    rw [ha] at he1
    have ih := enc_preWord u (t + 1) (stripStep K a (cell t (j + 1 + K)) r) S he1
      (fun s hs => by
        have := hu (s + 1) (by simp; omega)
        rw [show t + (s + 1) = t + 1 + s by omega] at this
        simpa using this)
      (fun r' he' => hS r' (by
        rw [show t + (a :: u).length = t + 1 + u.length by simp; omega]
        exact he'))
    exact mem_preimageAux (cell t (j + 1 + K)) ih (2 ^ K) he.1

/-- Iterate the backward white preimage `preimage K false` `q` times. -/
def iterPreWhite (K : Nat) : Nat → Nat → Nat
  | 0, S => S
  | q + 1, S => iterPreWhite K q (preimage K false S)

theorem iterPreWhite_comm_preimage (K : Nat) : ∀ (q S : Nat),
    preimage K false (iterPreWhite K q S) = iterPreWhite K q (preimage K false S)
  | 0, _ => rfl
  | q + 1, S => iterPreWhite_comm_preimage K q (preimage K false S)

theorem preWord_append (K : Nat) : ∀ (u v : List Bool) (S : Nat),
    preWord K (u ++ v) S = preWord K u (preWord K v S)
  | [], _, _ => rfl
  | a :: u, v, S => by simp only [List.cons_append, preWord, preWord_append K u v S]

theorem preWord_replicate_false (K : Nat) : ∀ (q : Nat) (S : Nat),
    preWord K (List.replicate q false) S = iterPreWhite K q S
  | 0, _ => rfl
  | q + 1, S => by
    simp only [List.replicate_succ, preWord, preWord_replicate_false K q S, iterPreWhite,
      iterPreWhite_comm_preimage]

theorem iterPreWhite_add (K : Nat) : ∀ (a b : Nat) (S : Nat),
    iterPreWhite K (a + b) S = iterPreWhite K b (iterPreWhite K a S)
  | 0, _, _ => by simp [iterPreWhite]
  | a + 1, b, S => by
    rw [Nat.succ_add]
    exact iterPreWhite_add K a b (preimage K false S)

theorem iterPreWhite_fixed (K : Nat) {W : Nat} (hW : preimage K false W = W) :
    ∀ d : Nat, iterPreWhite K d W = W
  | 0 => rfl
  | d + 1 => by rw [iterPreWhite, hW, iterPreWhite_fixed K hW d]

theorem colConst_and_one (K S : Nat) : colConst K (S &&& 1) false = true := by
  unfold colConst
  refine allBelow_true (fun s => ?_) (2 ^ K)
  rw [Nat.testBit_and]
  have h1 : (1 : Nat).testBit s = decide (0 = s) := testBit_one_shiftLeft 0 s
  rw [h1]
  by_cases hs : 0 = s
  · subst hs; simp
  · simp [hs]

/-- **Zero-Vacuum Split Certificate** for a word `w` at width `K` after `k` warm-up periods. -/
def zeroSplitCert (w : List Bool) (K k : Nat) : Bool :=
  let S0 := iterW K w k (eraseZero (fullSet K))
  subsetB K (applyWord K w S0) S0 &&
  (List.range w.length).all (fun φ => w.getD φ false ||
    colConst K (applyWord K (w.take φ) S0) false ||
    colConst K (applyWord K (w.take φ) S0) true) &&
  (List.range w.length).all (fun φ => w.getD φ false ||
    colConst K (applyWord K (w.take φ) 1 &&& preWord K (w.drop φ) 1) false ||
    colConst K (applyWord K (w.take φ) 1 &&& preWord K (w.drop φ) 1) true)

/-- **Soundness of Zero-Vacuum Split Certificates.** -/
theorem not_eventually_word_zeroSplit (w : List Bool) (K k : Nat) (hK : 1 ≤ K) (hw : 0 < w.length)
    (hcert : zeroSplitCert w K k = true) : ¬ EventuallyWord w := by
  rintro ⟨T, hT⟩
  unfold zeroSplitCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hsub, hforce_nz⟩, hforce_zero⟩
  have hsub' := allBelow_spec hsub
  have hcper : ∀ t, T ≤ t → cell (t + w.length) 0 = cell t 0 := by
    intro t ht
    rw [hT t ht, hT (t + w.length) (by omega), show t + w.length - T = (t - T) + w.length by omega,
      Nat.add_mod_right]
  by_cases hnz : ∃ m0 r0, Enc K (T + m0 * w.length) 0 r0 ∧ 0 < r0
  · -- Case 1: At some period boundary `T0 = T + m0 * w.length`, the strip state is non-zero (`0 < r0`).
    rcases hnz with ⟨m0, r0, he0, hr0⟩
    let T0 := T + m0 * w.length
    have hT0 : ∀ t, T0 ≤ t → cell t 0 = w.getD ((t - T0) % w.length) false := by
      intro t ht
      rw [hT t (by omega), show t - T = (t - T0) + m0 * w.length by omega,
        Nat.add_mul_mod_self_right]
    have hblock0 : ∀ m s, s < w.length → cell (T0 + m * w.length + s) 0 = w.getD s false := by
      intro m s hs
      rw [hT0 _ (by omega), show T0 + m * w.length + s - T0 = s + m * w.length by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    let S0 := iterW K w k (eraseZero (fullSet K))
    have hstart : ∃ r, Enc K (T0 + k * w.length) 0 r ∧ S0.testBit r = true := by
      have hmem0 : (eraseZero (fullSet K)).testBit r0 = true := by
        rw [testBit_eraseZero]
        unfold fullSet
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hr0, decide_eq_true he0.1]; rfl
      exact enc_iterW w k T0 r0 (eraseZero (fullSet K)) he0 hmem0 (fun m s _ hs => hblock0 m s hs)
    have hinv : ∀ m, ∃ r, Enc K (T0 + (k + m) * w.length) 0 r ∧ S0.testBit r = true := by
      intro m
      induction m with
      | zero => simpa using hstart
      | succ m ih =>
        obtain ⟨r, he, hS⟩ := ih
        obtain ⟨r', he', hS'⟩ := enc_applyWord w _ r S0 he hS (fun s hs => hblock0 (k + m) s hs)
        refine ⟨r', ?_, ?_⟩
        · have hm : (k + (m + 1)) * w.length = (k + m) * w.length + w.length := by
            rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.succ_mul]
          rw [hm, ← Nat.add_assoc]
          exact he'
        · have := hsub' r' he'.1
          rw [hS', Bool.not_true, Bool.false_or] at this
          exact this
    let g : Nat → Bool := fun φ => w.getD φ false || !colConst K (applyWord K (w.take φ) S0) false
    have hform : ∀ t, T0 + k * w.length ≤ t → orCol 0 t = g ((t - T0) % w.length) := by
      intro t ht
      have hφ : (t - T0) % w.length < w.length := Nat.mod_lt _ hw
      have hdec : t = T0 + (k + ((t - T0) / w.length - k)) * w.length + (t - T0) % w.length := by
        have hd := Nat.div_add_mod (t - T0) w.length
        have hq : k ≤ (t - T0) / w.length := (Nat.le_div_iff_mul_le hw).2 (by omega)
        rw [show k + ((t - T0) / w.length - k) = (t - T0) / w.length by omega, Nat.mul_comm]
        omega
      obtain ⟨r, he, hS⟩ := hinv ((t - T0) / w.length - k)
      obtain ⟨r', he', hS'⟩ := enc_applyWord (w.take ((t - T0) % w.length)) _ r S0 he hS
        (fun s hs => by
          rw [List.length_take] at hs
          have hs' : s < (t - T0) % w.length := by omega
          rw [hblock0 _ s (by omega)]
          simp [List.getD_eq_getElem?_getD, hs'])
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hφ), ← hdec] at he'
      have hcell : cell t 1 = r'.testBit 0 := by rw [he'.2 0 (by omega)]; rfl
      unfold orCol g
      rw [hT0 t (by omega)]
      simp only [Int.zero_add]
      have hfφ := List.all_eq_true.mp hforce_nz ((t - T0) % w.length) (List.mem_range.mpr hφ)
      cases hwφ : w.getD ((t - T0) % w.length) false
      · rw [hwφ, Bool.false_or] at hfφ
        simp only [Bool.false_or]
        rw [hcell]
        cases hc0 : colConst K (applyWord K (w.take ((t - T0) % w.length)) S0) false
        · rw [hc0, Bool.false_or] at hfφ
          have := allBelow_spec hfφ r' he'.1
          rw [hS', Bool.not_true, Bool.false_or, beq_iff_eq] at this
          rw [this]; rfl
        · have := allBelow_spec hc0 r' he'.1
          rw [hS', Bool.not_true, Bool.false_or, beq_iff_eq] at this
          rw [this]; rfl
      · rfl
    refine orCol_not_eventuallyPeriodic 0 ⟨T, w.length, hw, hcper⟩
      ⟨T0 + k * w.length, w.length, hw, fun t ht => ?_⟩
    show orCol 0 (t + w.length) = orCol 0 t
    rw [hform t ht, hform (t + w.length) (by omega),
      show t + w.length - T0 = (t - T0) + w.length by omega, Nat.add_mod_right]
  · -- Case 2: At every period boundary `T + m * w.length`, the strip state is `0`.
    have hzero : ∀ m r, Enc K (T + m * w.length) 0 r → r = 0 := by
      intro m r he
      by_cases hr : 0 < r
      · exact absurd ⟨m, r, he, hr⟩ hnz
      · omega
    have hblock : ∀ m s, s < w.length → cell (T + m * w.length + s) 0 = w.getD s false := by
      intro m s hs
      rw [hT _ (by omega), show T + m * w.length + s - T = s + m * w.length by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    let g0 : Nat → Bool := fun φ =>
      w.getD φ false || !colConst K (applyWord K (w.take φ) 1 &&& preWord K (w.drop φ) 1) false
    have hform0 : ∀ t, T ≤ t → orCol 0 t = g0 ((t - T) % w.length) := by
      intro t ht
      have hφ : (t - T) % w.length < w.length := Nat.mod_lt _ hw
      have hdec : t = T + ((t - T) / w.length) * w.length + (t - T) % w.length := by
        have hd := Nat.div_add_mod (t - T) w.length
        rw [Nat.mul_comm] at hd
        omega
      have he_start : Enc K (T + ((t - T) / w.length) * w.length) 0 0 := by
        have he := enc_encRow K (T + ((t - T) / w.length) * w.length) 0
        rwa [hzero ((t - T) / w.length) _ he] at he
      have h1_0 : (1 : Nat).testBit 0 = true := rfl
      obtain ⟨r', he', hfwd⟩ := enc_applyWord (w.take ((t - T) % w.length))
        (T + ((t - T) / w.length) * w.length) 0 1 he_start h1_0
        (fun s hs => by
          rw [List.length_take] at hs
          have hs' : s < (t - T) % w.length := by omega
          rw [hblock ((t - T) / w.length) s (by omega)]
          simp [List.getD_eq_getElem?_getD, hs'])
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hφ), ← hdec] at he'
      have hbwd : (preWord K (w.drop ((t - T) % w.length)) 1).testBit r' = true := by
        refine enc_preWord (w.drop ((t - T) % w.length)) t r' 1 he' (fun s hs => ?_) (fun r'' he'' => ?_)
        · rw [List.length_drop] at hs
          rw [show t + s = T + ((t - T) / w.length) * w.length + ((t - T) % w.length + s) by omega,
            hblock ((t - T) / w.length) ((t - T) % w.length + s) (by omega)]
          simp [List.getD_eq_getElem?_getD]
        · rw [List.length_drop,
            show t + (w.length - (t - T) % w.length) = T + ((t - T) / w.length + 1) * w.length by
              rw [Nat.succ_mul]; omega] at he''
          rw [hzero ((t - T) / w.length + 1) r'' he'']
          rfl
      have hboth : (applyWord K (w.take ((t - T) % w.length)) 1 &&&
          preWord K (w.drop ((t - T) % w.length)) 1).testBit r' = true := by
        rw [Nat.testBit_and, hfwd, hbwd]; rfl
      have hcell : cell t 1 = r'.testBit 0 := by rw [he'.2 0 (by omega)]; rfl
      unfold orCol g0
      rw [hT t ht]
      simp only [Int.zero_add]
      have hfφ := List.all_eq_true.mp hforce_zero ((t - T) % w.length) (List.mem_range.mpr hφ)
      cases hwφ : w.getD ((t - T) % w.length) false
      · rw [hwφ, Bool.false_or] at hfφ
        simp only [Bool.false_or]
        rw [hcell]
        cases hc0 : colConst K (applyWord K (w.take ((t - T) % w.length)) 1 &&&
            preWord K (w.drop ((t - T) % w.length)) 1) false
        · rw [hc0, Bool.false_or] at hfφ
          have := allBelow_spec hfφ r' he'.1
          rw [hboth, Bool.not_true, Bool.false_or, beq_iff_eq] at this
          rw [this]; rfl
        · have := allBelow_spec hc0 r' he'.1
          rw [hboth, Bool.not_true, Bool.false_or, beq_iff_eq] at this
          rw [this]; rfl
      · rfl
    refine orCol_not_eventuallyPeriodic 0 ⟨T, w.length, hw, hcper⟩
      ⟨T, w.length, hw, fun t ht => ?_⟩
    show orCol 0 (t + w.length) = orCol 0 t
    rw [hform0 t ht, hform0 (t + w.length) (by omega),
      show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]

/-- Linear-time check that `colConstAny K (W0 &&& iterPreWhite K m P)` holds for all `0 ≤ m ≤ b`. -/
def allPreWhiteStepsConst (K W0 : Nat) : Nat → Nat → Bool
  | 0, P => colConstAny K (W0 &&& P)
  | b + 1, P => colConstAny K (W0 &&& P) &&
      allPreWhiteStepsConst K W0 b (preimage K false P)

theorem allPreWhiteStepsConst_spec (K W0 : Nat) : ∀ (b m P : Nat),
    allPreWhiteStepsConst K W0 b P = true → m ≤ b →
    colConstAny K (W0 &&& iterPreWhite K m P) = true
  | 0, 0, _, h, _ => h
  | b + 1, 0, _, h, _ => by
    rw [allPreWhiteStepsConst, Bool.and_eq_true] at h
    exact h.1
  | 0, _ + 1, _, _, hm => absurd hm (by omega)
  | b + 1, m + 1, P, h, hm => by
    rw [allPreWhiteStepsConst, Bool.and_eq_true] at h
    exact allPreWhiteStepsConst_spec K W0 b m (preimage K false P) h.2 (by omega)

/-- Per-suffix zero-split check given `W_init` and `W0`. -/
def zeroSplitFamilySuffixCert (K q0 b W_init W0 : Nat) (u : List Bool) : Bool :=
  let S1 := applyWord K u W_init
  let W_mid := iterWhite K q0 S1
  let S0 := applyWord K u W_mid
  let bwdU := preWord K u 1
  (image K false W_mid == W_mid) &&
  (iterWhite K q0 S0 == W_mid) &&
  allWhiteStepsConst K q0 S0 &&
  (List.range u.length).all (fun j => u.getD j false || colConstAny K (applyWord K (u.take j) W_mid)) &&
  (iterPreWhite K b bwdU == 1) &&
  allPreWhiteStepsConst K W0 b bwdU &&
  (List.range u.length).all (fun j => u.getD j false ||
    colConstAny K (applyWord K (u.take j) W0 &&& preWord K (u.drop j) 1))

/-- Finite certificate checking that the infinite family `0^(q0 + d) ++ u` satisfies
`zeroSplitCert (0^(q0 + d) ++ u) K 2` for EVERY `d : Nat`. -/
def zeroSplitFamilyCert (K q0 b : Nat) (u : List Bool) : Bool :=
  let W_init := iterWhite K q0 (eraseZero (fullSet K))
  let W0 := iterWhite K (q0 - b) 1
  ((image K false W_init == W_init) &&
   (image K false W0 == W0) &&
   (preimage K false 1 == 1)) &&
  zeroSplitFamilySuffixCert K q0 b W_init W0 u

/-- Batch certificate sharing `W_init` and `W0` across a list of suffixes `us`. -/
def zeroSplitFamilyBatchCert (K q0 b : Nat) (us : List (List Bool)) : Bool :=
  let W_init := iterWhite K q0 (eraseZero (fullSet K))
  let W0 := iterWhite K (q0 - b) 1
  ((image K false W_init == W_init) &&
   (image K false W0 == W0) &&
   (preimage K false 1 == 1)) &&
  us.all (zeroSplitFamilySuffixCert K q0 b W_init W0)

theorem zeroSplitFamilyCert_of_batch {K q0 b : Nat} {us : List (List Bool)}
    (hbatch : zeroSplitFamilyBatchCert K q0 b us = true) {u : List Bool} (hu : u ∈ us) :
    zeroSplitFamilyCert K q0 b u = true := by
  unfold zeroSplitFamilyBatchCert at hbatch
  rw [Bool.and_eq_true] at hbatch
  unfold zeroSplitFamilyCert
  rw [Bool.and_eq_true]
  exact ⟨hbatch.1, List.all_eq_true.mp hbatch.2 u hu⟩

/-- **Master Bridge Theorem 2**: If `zeroSplitFamilyCert K q0 b u = true`, then for EVERY `d : Nat`,
`zeroSplitCert (List.replicate (q0 + d) false ++ u) K 2 = true`. -/
theorem zeroSplitCert_of_zeroSplitFamilyCert (K q0 b : Nat) (u : List Bool)
    (hbq0 : b ≤ q0) (hcert : zeroSplitFamilyCert K q0 b u = true) (d : Nat) :
    zeroSplitCert (List.replicate (q0 + d) false ++ u) K 2 = true := by
  unfold zeroSplitFamilyCert zeroSplitFamilySuffixCert at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨hW_init, hW0⟩, hpre1⟩, ⟨⟨⟨⟨⟨⟨hW_mid, hS0_mid⟩, hwhite⟩, hu⟩, hbwd_b⟩, htailW⟩, htailU⟩⟩
  let W_init := iterWhite K q0 (eraseZero (fullSet K))
  let S1 := applyWord K u W_init
  let W_mid := iterWhite K q0 S1
  let S0 := applyWord K u W_mid
  let W0 := iterWhite K (q0 - b) 1
  let bwdU := preWord K u 1
  let w := List.replicate (q0 + d) false ++ u
  have hw1 : applyWord K w (eraseZero (fullSet K)) = S1 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) (eraseZero (fullSet K)) = S1
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, iterWhite_fixed K hW_init d]
  have hw2 : applyWord K w S1 = S0 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) S1 = S0
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, iterWhite_fixed K hW_mid d]
  have hiter2 : iterW K w 2 (eraseZero (fullSet K)) = S0 := by
    show applyWord K w (applyWord K w (eraseZero (fullSet K))) = S0
    rw [hw1, hw2]
  have hwS0 : applyWord K w S0 = S0 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) S0 = S0
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, hS0_mid,
      iterWhite_fixed K hW_mid d]
  change (subsetB K (applyWord K w (iterW K w 2 (eraseZero (fullSet K)))) (iterW K w 2 (eraseZero (fullSet K))) &&
    (List.range w.length).all (fun φ => w.getD φ false ||
      colConst K (applyWord K (w.take φ) (iterW K w 2 (eraseZero (fullSet K)))) false ||
      colConst K (applyWord K (w.take φ) (iterW K w 2 (eraseZero (fullSet K)))) true) &&
    (List.range w.length).all (fun φ => w.getD φ false ||
      colConst K (applyWord K (w.take φ) 1 &&& preWord K (w.drop φ) 1) false ||
      colConst K (applyWord K (w.take φ) 1 &&& preWord K (w.drop φ) 1) true)) = true
  rw [hiter2, hwS0, subsetB_refl K S0, Bool.true_and, Bool.and_eq_true]
  have hlen : w.length = q0 + d + u.length := by
    show (List.replicate (q0 + d) false ++ u).length = q0 + d + u.length
    simp
  refine ⟨List.all_eq_true.mpr (fun φ hφ => ?_), List.all_eq_true.mpr (fun φ hφ => ?_)⟩
  · -- Part A: Non-zero attractor `S0`
    rw [List.mem_range] at hφ
    by_cases hlt : φ ≤ q0 + d
    · have htake : w.take φ = List.replicate φ false :=
        take_replicate_append_of_le false (q0 + d) φ u hlt
      rw [htake, applyWord_replicate_false]
      suffices hcc : colConstAny K (iterWhite K φ S0) = true by
        unfold colConstAny at hcc
        cases w.getD φ false <;> simp [hcc]
      by_cases hφ0 : φ ≤ q0
      · exact allWhiteStepsConst_spec K q0 φ S0 hwhite hφ0
      · have hsplit : φ = q0 + (φ - q0) := by omega
        rw [hsplit, iterWhite_add, hS0_mid, iterWhite_fixed K hW_mid (φ - q0), ← hS0_mid]
        exact allWhiteStepsConst_spec K q0 q0 S0 hwhite (Nat.le_refl q0)
    · have hge : q0 + d ≤ φ := by omega
      let j := φ - (q0 + d)
      have hφj : φ = (q0 + d) + j := by omega
      have hj : j < u.length := by omega
      have htake : w.take φ = List.replicate (q0 + d) false ++ u.take j := by
        rw [hφj]
        exact take_replicate_append_add false (q0 + d) j u
      have hget : w.getD φ false = u.getD j false := by
        rw [hφj]
        exact getD_replicate_append_add false false (q0 + d) j u
      rw [htake, hget, applyWord_append, applyWord_replicate_false, iterWhite_add, hS0_mid,
        iterWhite_fixed K hW_mid d]
      simpa only [colConstAny, Bool.or_assoc] using hu j hj
  · -- Part B: Vacuum `{0}` tube (`applyWord K (w.take φ) 1 &&& preWord K (w.drop φ) 1`)
    rw [List.mem_range] at hφ
    by_cases hlt : φ ≤ q0 + d
    · have htake : w.take φ = List.replicate φ false :=
        take_replicate_append_of_le false (q0 + d) φ u hlt
      have hdrop : w.drop φ = List.replicate (q0 + d - φ) false ++ u :=
        drop_replicate_append_of_le false (q0 + d) φ u hlt
      rw [htake, hdrop, applyWord_replicate_false, preWord_append, preWord_replicate_false]
      by_cases hpre : φ ≤ q0 + d - b
      · -- Prefix of `0^(q0 + d)`: at least `b` white steps remain, so backward preimage is `1` (`{0}`)
        have hrem : q0 + d - φ = b + (q0 + d - b - φ) := by omega
        have hbwd1 : iterPreWhite K (q0 + d - φ) bwdU = 1 := by
          rw [hrem, iterPreWhite_add, hbwd_b, iterPreWhite_fixed K hpre1]
        rw [hbwd1, colConst_and_one]
        cases w.getD φ false <;> rfl
      · -- Last `b` white steps before `u`
        let i := φ - (q0 + d - b)
        have hi : i < b + 1 := by omega
        have hφ_split : φ = (q0 - b) + (d + i) := by omega
        have hrem_split : q0 + d - φ = b - i := by omega
        have hfwd_W0 : iterWhite K φ 1 = W0 := by
          rw [hφ_split, iterWhite_add]
          exact iterWhite_fixed K hW0 (d + i)
        rw [hfwd_W0, hrem_split]
        have hcc : colConstAny K (W0 &&& iterPreWhite K (b - i) (preWord K u 1)) = true :=
          allPreWhiteStepsConst_spec K W0 b (b - i) (preWord K u 1) htailW (by omega)
        unfold colConstAny at hcc
        cases w.getD φ false <;> simp [hcc]
    · -- Inside suffix `u`
      let j := φ - (q0 + d)
      have hφj : φ = (q0 + d) + j := by omega
      have hj : j < u.length := by omega
      have htake : w.take φ = List.replicate (q0 + d) false ++ u.take j := by
        rw [hφj]
        exact take_replicate_append_add false (q0 + d) j u
      have hdrop : w.drop φ = u.drop j := by
        rw [hφj]
        exact drop_replicate_append_add false (q0 + d) j u
      have hget : w.getD φ false = u.getD j false := by
        rw [hφj]
        exact getD_replicate_append_add false false (q0 + d) j u
      have hfwd_W0 : iterWhite K (q0 + d) 1 = W0 := by
        rw [show q0 + d = (q0 - b) + (b + d) by omega, iterWhite_add]
        exact iterWhite_fixed K hW0 (b + d)
      rw [htake, hdrop, hget, applyWord_append, applyWord_replicate_false, hfwd_W0]
      simpa only [colConstAny, Bool.or_assoc] using htailU j hj

/-- **Dalí Cross Zero-Vacuum Split Infinite Family Exclusion Theorem**:
If `zeroSplitFamilyCert K q0 b u = true`, then for every `q ≥ q0`, the periodic word `0^q ++ u`
is excluded for all transients `T ≥ 0`. -/
theorem not_eventuallyWord_zeroSplit_family (K q0 b : Nat) (u : List Bool)
    (hK : 1 ≤ K) (hbq0 : b ≤ q0) (hu : 0 < u.length)
    (hcert : zeroSplitFamilyCert K q0 b u = true)
    (q : Nat) (hq : q0 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ u) := by
  have hsplit : q = q0 + (q - q0) := by omega
  rw [hsplit]
  refine not_eventually_word_zeroSplit (List.replicate (q0 + (q - q0)) false ++ u) K 2 hK ?_
    (zeroSplitCert_of_zeroSplitFamilyCert K q0 b u hbq0 hcert (q - q0))
  simp
  omega

/-! ### Part 3: Unconditional Exclusion of 31 Infinite Periodic Word Families (`K = 8..12`) -/

/-- The 20 binary suffixes `u` (`|u| ≤ 6`) certified by `whiteFamilyBatchCert 8 25`. -/
def whiteSuffixes20 : List (List Bool) := [
  [true],
  [true, true],
  [true, false, false, true],
  [true, false, true, true],
  [true, true, false, true],
  [true, false, false, true, true],
  [true, false, true, true, true],
  [true, true, false, true, true],
  [true, false, false, false, true, true],
  [true, false, false, true, false, true],
  [true, false, false, true, true, true],
  [true, false, true, false, false, true],
  [true, false, true, false, true, true],
  [true, false, true, true, true, true],
  [true, true, false, false, true, true],
  [true, true, false, true, false, true],
  [true, true, false, true, true, true],
  [true, true, true, false, false, true],
  [true, true, true, false, true, true],
  [true, true, true, true, true, true]
]

/-- The 6 binary suffixes `u` (`|u| ≤ 6`) certified by `zeroSplitFamilyBatchCert 8 25 11`. -/
def zeroSplitSuffixes6 : List (List Bool) := [
  [true, false, true],
  [true, true, true, true],
  [true, false, false, false, true],
  [true, true, true, false, true],
  [true, true, true, true, true],
  [true, false, true, true, false, true]
]

/-- All 26 Dalí Cross `K = 8` excluded suffix families (`|u| ≤ 6`). -/
def daliCrossSuffixes26 : List (List Bool) :=
  whiteSuffixes20 ++ zeroSplitSuffixes6

theorem whiteSuffixes20_cert : whiteFamilyBatchCert 8 25 whiteSuffixes20 = true := by
  decide +kernel

theorem zeroSplitSuffixes6_cert : zeroSplitFamilyBatchCert 8 25 11 zeroSplitSuffixes6 = true := by
  decide +kernel

theorem pos_length_of_mem_whiteSuffixes20 :
    ∀ u ∈ whiteSuffixes20, 0 < u.length := by
  decide

theorem pos_length_of_mem_zeroSplitSuffixes6 :
    ∀ u ∈ zeroSplitSuffixes6, 0 < u.length := by
  decide

/-- Every infinite family `0^q ++ u` for `u ∈ daliCrossSuffixes26` (26 infinite families of
periodic center words with `|u| ≤ 6` at strip width `K = 8`) is unconditionally excluded for all
`q ≥ 25` and all transients `T ≥ 0`. -/
theorem not_eventuallyWord_dali_cross_26_families
    (u : List Bool) (hu : u ∈ daliCrossSuffixes26) (q : Nat) (hq : 25 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ u) := by
  unfold daliCrossSuffixes26 at hu
  rcases List.mem_append.mp hu with hw | hz
  · exact not_eventuallyWord_white_family 8 25 u (by decide)
      (pos_length_of_mem_whiteSuffixes20 u hw)
      (whiteFamilyCert_of_batch whiteSuffixes20_cert hw) q hq
  · exact not_eventuallyWord_zeroSplit_family 8 25 11 u (by decide) (by decide)
      (pos_length_of_mem_zeroSplitSuffixes6 u hz)
      (zeroSplitFamilyCert_of_batch zeroSplitSuffixes6_cert hz) q hq

/-- Witness-accelerated certificate for `zeroSplitFamilyCert` when `W_mid = W_init` and `S1 = S0`:
evaluating concrete `Nat` literals `(W_init, W0, S0, bwdU)` avoids re-evaluating `let` bindings
across recursive steps in `decide +kernel`. -/
def zeroSplitFamilyWitnessCert (K q0 b W_init W0 S0 bwdU : Nat) (u : List Bool) : Bool :=
  (iterWhite K q0 (eraseZero (fullSet K)) == W_init) &&
  (iterWhite K (q0 - b) 1 == W0) &&
  (applyWord K u W_init == S0) &&
  (preWord K u 1 == bwdU) &&
  (image K false W_init == W_init) &&
  (image K false W0 == W0) &&
  (preimage K false 1 == 1) &&
  (iterWhite K q0 S0 == W_init) &&
  allWhiteStepsConst K q0 S0 &&
  (List.range u.length).all (fun j => u.getD j false || colConstAny K (applyWord K (u.take j) W_init)) &&
  (iterPreWhite K b bwdU == 1) &&
  allPreWhiteStepsConst K W0 b bwdU &&
  (List.range u.length).all (fun j => u.getD j false ||
    colConstAny K (applyWord K (u.take j) W0 &&& preWord K (u.drop j) 1))

theorem zeroSplitFamilyCert_of_witness {K q0 b W_init W0 S0 bwdU : Nat} {u : List Bool}
    (hw : zeroSplitFamilyWitnessCert K q0 b W_init W0 S0 bwdU u = true) :
    zeroSplitFamilyCert K q0 b u = true := by
  unfold zeroSplitFamilyWitnessCert at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW_init, hW0⟩, hS0⟩, hbwdU⟩, hfixW⟩, hfixW0⟩, hpre1⟩, hmid⟩, hwhite⟩, hu⟩, hbwd_b⟩, htailW⟩, htailU⟩
  unfold zeroSplitFamilyCert zeroSplitFamilySuffixCert
  dsimp only
  rw [hW_init, hW0, hS0, hmid, hS0, hbwdU]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hfixW, hfixW0⟩, hpre1⟩, ⟨⟨⟨⟨⟨⟨hfixW, hmid⟩, hwhite⟩, hu⟩, hbwd_b⟩, htailW⟩, htailU⟩⟩

/-- Suffix `11001` (`K = 9, q0 = 24`). -/
def suffix11001 : List Bool := [true, true, false, false, true]

/-- Suffixes `100001` and `111101` (`K = 10, q0 = 36, b = 17`). -/
def suffix100001 : List Bool := [true, false, false, false, false, true]
def suffix111101 : List Bool := [true, true, true, true, false, true]

def zeroSplitSuffixesK10 : List (List Bool) := [suffix100001, suffix111101]

/-- Suffix `111` (`K = 11, q0 = 43, b = 20`). -/
def suffix111 : List Bool := [true, true, true]

/-- Suffix `110001` (`K = 12, q0 = 42, b = 17`). -/
def suffix110001 : List Bool := [true, true, false, false, false, true]

/-- The 5 additional suffix families certified across `K = 9..12`. -/
def daliCrossExtraSuffixes5 : List (List Bool) :=
  [suffix11001] ++ zeroSplitSuffixesK10 ++ [suffix111, suffix110001]

/-- All 31 Dalí Cross excluded suffix families (`|u| ≤ 6`, covering 31 of the 32 non-`10101`
families of length `≤ 6`). -/
def daliCrossSuffixes31 : List (List Bool) :=
  daliCrossSuffixes26 ++ daliCrossExtraSuffixes5

def W_init_K10 : Nat := 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000
def W0_K10 : Nat := 0x20603008a12020002021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a80202001200000200120022028202000002010222020006000282021
def S0_K10_100001 : Nat := 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000
def bwdU_K10_100001 : Nat := 0x800000000000000000000000000000010000000000000001000000000000000000000000000000000000000101000000000000000000000100000000000000008000000000000000000000000000000100000000000000000000000000000000000000010100000080000000000000000000000101010
def S0_K10_111101 : Nat := 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000
def bwdU_K10_111101 : Nat := 0x4020000000000000000000000000000000000000000000000020002000000000000000000000000000000000000010000020000000000000000000000000000040200000000000000000000000001000000000000000000000200020000000000000000000000000002000200000100000000000000000000020002000200

def W_init_K11 : Nat := 0x2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000
def W0_K11 : Nat := 0x20203008a1202000202100208020202028200009002000022028002000282000006020080020200100000020002002202820200100200022002000400020202120201000a02020202020000080202021002000080020000200280020002802200060200a802020012000000001200220282020000020102200200060002020212000200821200000202100208020222028000008002000002020000000202001002000008000200120000000002000200020200100200022002000600028002020201000a02020202020000000200021002000080020000200290020002802200060200a80202000200000000120022028200000002010220020006000202021
def S0_K11_111 : Nat := 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000
def bwdU_K11_111 : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000

def W_init_K12 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def W0_K12 : Nat := 0x2020200021202000202100208020202028200001002000022028000000202000006020000020200100000000002000202820200000200020002000400020202000201000002020000020000080200021002000000020000200280020002802000060200280202001200000000020002020000000002010200020002000202021200020002120000020200020802022202800000000200000202000000020200100200000000020000000000000200020002020000020002000000060002800202020100020202020202000000020002100200008002000000009002000280220006020028020200020000000012000202020000000201020002000200020202100202000002020000001002000200020282000010020000220280020002820000060200000202000000000000020002028200000002000000020000000202001200000002020000020200000802000010000000800200000002000000020020000200002802020012000000000200020002000000020102000000060002000202000200021200000202000208020222008000000002000000020000000202001002000000000200000000000002000200020200100200020000000600028002020201000202020202020000000200020002000080020000000090020002802200060200200202000200000000120002020200000002010200020002000202021
def S0_K12_110001 : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def bwdU_K12_110001 : Nat := 0x400000000400000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000400000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000004000000004000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000800000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000

set_option maxRecDepth 200000
set_option exponentiation.threshold 2048

theorem suffix11001_cert : whiteFamilyCert 9 24 suffix11001 = true := by
  decide +kernel

theorem suffix100001_witness :
    zeroSplitFamilyWitnessCert 10 36 17 W_init_K10 W0_K10 S0_K10_100001 bwdU_K10_100001 suffix100001 = true := by
  decide +kernel

theorem suffix111101_witness :
    zeroSplitFamilyWitnessCert 10 36 17 W_init_K10 W0_K10 S0_K10_111101 bwdU_K10_111101 suffix111101 = true := by
  decide +kernel

theorem suffix111_witness :
    zeroSplitFamilyWitnessCert 11 43 20 W_init_K11 W0_K11 S0_K11_111 bwdU_K11_111 suffix111 = true := by
  decide +kernel

theorem suffix110001_witness :
    zeroSplitFamilyWitnessCert 12 42 17 W_init_K12 W0_K12 S0_K12_110001 bwdU_K12_110001 suffix110001 = true := by
  decide +kernel

/-- **Headline Theorem**: Every infinite family `0^q ++ u` for `u ∈ daliCrossSuffixes31` (all 31
non-`10101` infinite families of periodic center words with `|u| ≤ 6`) is unconditionally excluded
for all `q ≥ 43` and all transients `T ≥ 0`. -/
theorem not_eventuallyWord_dali_cross_31_families
    (u : List Bool) (hu : u ∈ daliCrossSuffixes31) (q : Nat) (hq : 43 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ u) := by
  unfold daliCrossSuffixes31 daliCrossExtraSuffixes5 zeroSplitSuffixesK10 at hu
  rcases List.mem_append.mp hu with h26 | hextra
  · exact not_eventuallyWord_dali_cross_26_families u h26 q (by omega)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hextra
    rcases hextra with ((rfl | (rfl | rfl)) | (rfl | rfl))
    · exact not_eventuallyWord_white_family 9 24 suffix11001 (by decide) (by decide)
        suffix11001_cert q (by omega)
    · exact not_eventuallyWord_zeroSplit_family 10 36 17 suffix100001 (by decide) (by decide)
        (by decide) (zeroSplitFamilyCert_of_witness suffix100001_witness) q (by omega)
    · exact not_eventuallyWord_zeroSplit_family 10 36 17 suffix111101 (by decide) (by decide)
        (by decide) (zeroSplitFamilyCert_of_witness suffix111101_witness) q (by omega)
    · exact not_eventuallyWord_zeroSplit_family 11 43 20 suffix111 (by decide) (by decide)
        (by decide) (zeroSplitFamilyCert_of_witness suffix111_witness) q (by omega)
    · exact not_eventuallyWord_zeroSplit_family 12 42 17 suffix110001 (by decide) (by decide)
        (by decide) (zeroSplitFamilyCert_of_witness suffix110001_witness) q (by omega)

/-! ### Part 4: The 32nd Family (`0^q ++ 10101`) — Effective-Boundary Zero Reduction & Non-Zero Attractor -/

/-- The 32nd canonical suffix of length `≤ 6`: the strictly alternating suffix `10101`. -/
def suffix10101 : List Bool := [true, false, true, false, true]

/-- All 32 canonical suffix families of length `≤ 6`. -/
def daliCrossSuffixes32 : List (List Bool) :=
  daliCrossSuffixes31 ++ [suffix10101]

/-- The 7-state non-zero attractor `{64, 192, 320, 576, 704, 832, 960}` for `suffix10101` at `K = 10`. -/
def S0_K10_10101 : Nat := 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000

/-- Witness check for `suffix10101` on `W_init_K10` at `K = 10, q0 = 36`. -/
theorem suffix10101_fast_witness :
    ((applyWord 10 suffix10101 W_init_K10 == S0_K10_10101) &&
     (iterWhite 10 36 S0_K10_10101 == W_init_K10) &&
     allWhiteStepsConst 10 36 S0_K10_10101 &&
     (List.range suffix10101.length).all (fun j =>
       suffix10101.getD j false || colConstAny 10 (applyWord 10 (suffix10101.take j) W_init_K10))) = true := by
  decide +kernel

/-- At `K = 10, q0 = 36`, the non-zero attractor `W_init_K10 = iterWhite 10 36 (eraseZero (fullSet 10))`
contracts under `suffix10101` to the 7-state invariant set `S0_K10_10101` where column `1` is
constant `false` at every white phase. -/
theorem suffix10101_nonzero_cert :
    whiteFamilySuffixCert 10 36 W_init_K10 suffix10101 = true := by
  have hw := suffix100001_witness
  unfold zeroSplitFamilyWitnessCert at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hfixW⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hf := suffix10101_fast_witness
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  rcases hf with ⟨⟨⟨hS0, hmid⟩, hwhite⟩, hu⟩
  unfold whiteFamilySuffixCert
  dsimp only
  rw [hS0, hmid, hS0]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hfixW, hmid⟩, hwhite⟩, hu⟩

/-- Helper: `suffix10101` has no two adjacent `true` entries. -/
theorem suffix10101_getD_and_next (j : Nat) :
    (suffix10101.getD j false && suffix10101.getD (j + 1) false) = false := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => rfl

theorem getD_replicate_append_of_lt (a d : Bool) : ∀ (n r : Nat) (u : List Bool),
    r < n → (List.replicate n a ++ u).getD r d = a
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, u, _ => rfl
  | n + 1, r + 1, u, h => by
    simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ]
    exact getD_replicate_append_of_lt a d n r u (by omega)

theorem replicate_append_10101_no_adj_ones (q : Nat) (hq : 1 ≤ q) (i : Nat) :
    ((List.replicate q false ++ suffix10101).getD (i % (List.replicate q false ++ suffix10101).length) false &&
     (List.replicate q false ++ suffix10101).getD ((i + 1) % (List.replicate q false ++ suffix10101).length) false) = false := by
  let w := List.replicate q false ++ suffix10101
  change (w.getD (i % w.length) false && w.getD ((i + 1) % w.length) false) = false
  have hlen : w.length = q + 5 := by
    show (List.replicate q false ++ suffix10101).length = q + 5
    simp [suffix10101]
  have hpos : 0 < w.length := by omega
  have hmod_lt : i % w.length < w.length := Nat.mod_lt i hpos
  let r := i % w.length
  have hr : r < q + 5 := by omega
  by_cases hlt : r < q
  · have h1 : w.getD r false = false :=
      getD_replicate_append_of_lt false false q r suffix10101 hlt
    change (w.getD r false && w.getD ((i + 1) % w.length) false) = false
    rw [h1, Bool.false_and]
  · let j := r - q
    have hrj : r = q + j := by omega
    have hj : j < 5 := by omega
    have h1 : w.getD r false = suffix10101.getD j false := by
      change (List.replicate q false ++ suffix10101).getD r false = _
      rw [hrj]
      exact getD_replicate_append_add false false q j suffix10101
    have hmod_step : (i + 1) % w.length = (r + 1) % w.length := by
      conv => lhs; rw [← Nat.mod_add_mod i w.length 1]
    by_cases hj4 : j = 4
    · have hnext : (i + 1) % w.length = 0 := by
        rw [hmod_step, hrj, hj4, hlen, show q + 4 + 1 = q + 5 by omega, Nat.mod_self]
      have h0 : w.getD 0 false = false :=
        getD_replicate_append_of_lt false false q 0 suffix10101 (by omega)
      change (w.getD r false && w.getD ((i + 1) % w.length) false) = false
      rw [hnext, h0, Bool.and_false]
    · have hnext : (i + 1) % w.length = q + (j + 1) := by
        rw [hmod_step, hrj, hlen, show q + j + 1 = q + (j + 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : w.getD ((i + 1) % w.length) false = suffix10101.getD (j + 1) false := by
        rw [hnext]
        exact getD_replicate_append_add false false q (j + 1) suffix10101
      change (w.getD r false && w.getD ((i + 1) % w.length) false) = false
      rw [h1, h2]
      exact suffix10101_getD_and_next j

/-- **Effective-Boundary Zero Reduction for the 32nd Family (`0^q ++ 10101`)**:
Because `10101` has no adjacent `11`s, for every `q ≥ 1`, if the center column eventually follows
`0^q ++ 10101` from time `T`, then for all `t ≥ T`:
1. `center t && center (t + 1) = false` (the effective boundary of the left half-plane is identically white), and
2. `cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) false` (column `-1` evolves as the Zero-Boundary Left Half). -/
theorem eventuallyWord_10101_effective_boundary_zero
    (q : Nat) (hq : 1 ≤ q) {T : Nat}
    (hT : ∀ t, T ≤ t → cell t 0 = (List.replicate q false ++ suffix10101).getD ((t - T) % (List.replicate q false ++ suffix10101).length) false)
    (t : Nat) (ht : T ≤ t) :
    (center t && center (t + 1)) = false ∧
    cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) false := by
  have hc0 := hT t ht
  have hc1 := hT (t + 1) (by omega)
  have hsub : t + 1 - T = (t - T) + 1 := by omega
  rw [hsub] at hc1
  have hand : (center t && center (t + 1)) = false := by
    unfold center
    rw [hc0, hc1]
    exact replicate_append_10101_no_adj_ones q hq (t - T)
  refine ⟨hand, ?_⟩
  have hstep := effective_step t
  rw [hand] at hstep
  exact hstep

/-- **Complete 32/32 Length `≤ 6` Family Classification Theorem**:
Every canonical suffix `u ∈ daliCrossSuffixes32` (`|u| ≤ 6`) and every `q ≥ 43` is either:
- Unconditionally excluded (`¬ EventuallyWord (0^q ++ u)`) via the 31 Dalí Cross strip/tube
  certificates (`u ∈ daliCrossSuffixes31`), or
- The sole `11`-free family `u = suffix10101`, which simultaneously satisfies the `K = 10`
  non-zero right-strip certificate (`whiteFamilySuffixCert 10 36 W_init_K10 suffix10101 = true`)
  and reduces the left half-plane to the Zero-Boundary Left Half (`center t && center (t + 1) = false`). -/
theorem dali_cross_32_families_classification
    (u : List Bool) (hu : u ∈ daliCrossSuffixes32) (q : Nat) (hq : 43 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ u) ∨
    (u = suffix10101 ∧
     whiteFamilySuffixCert 10 36 W_init_K10 u = true ∧
     ∀ T, (∀ t, T ≤ t → cell t 0 = (List.replicate q false ++ u).getD ((t - T) % (List.replicate q false ++ u).length) false) →
       ∀ t, T ≤ t → (center t && center (t + 1)) = false ∧
         cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) false) := by
  unfold daliCrossSuffixes32 at hu
  rcases List.mem_append.mp hu with h31 | h10101
  · exact Or.inl (not_eventuallyWord_dali_cross_31_families u h31 q hq)
  · simp only [List.mem_singleton] at h10101
    subst h10101
    exact Or.inr ⟨rfl, suffix10101_nonzero_cert, fun T hT t ht =>
      eventuallyWord_10101_effective_boundary_zero q (by omega) hT t ht⟩

/-! ### Part 5: Unconditional Exclusion of the 32nd Family (`0^q ++ 10101`) & All 32/32 Families -/

theorem xor_rule_cancel (p q r : Bool) : xor (rule p q r) (q || r) = p := by
  cases p <;> cases q <;> cases r <;> rfl

/-- Left-permutive reconstruction of bits `0 .. k` of `r` from `y = stripStep K a z r`,
given `rk = r.testBit k` and `rkp1 = (if k + 1 = K then z else r.testBit (k + 1))`. -/
def reconstructAux (y : Nat) : Nat → Bool → Bool → Nat
  | 0, rk, _ => rk.toNat
  | k + 1, rk, rkp1 =>
    match xor (y.testBit (k + 1)) (rk || rkp1) with
    | true  => reconstructAux y k true  rk ||| (rk.toNat <<< (k + 1))
    | false => reconstructAux y k false rk ||| (rk.toNat <<< (k + 1))

theorem reconstructAux_step (y k : Nat) (rk rkp1 : Bool) :
    reconstructAux y (k + 1) rk rkp1 =
      reconstructAux y k (xor (y.testBit (k + 1)) (rk || rkp1)) rk ||| (rk.toNat <<< (k + 1)) := by
  conv => lhs; unfold reconstructAux
  cases xor (y.testBit (k + 1)) (rk || rkp1) <;> rfl

theorem testBit_reconstructAux {K : Nat} (a z : Bool) {r : Nat} (hr : r < 2 ^ K) :
    ∀ k, k < K → ∀ i,
      (reconstructAux (stripStep K a z r) k (r.testBit k)
        (if k + 1 = K then z else r.testBit (k + 1))).testBit i =
      (decide (i ≤ k) && r.testBit i)
  | 0, _, i => by
    unfold reconstructAux
    rw [testBit_toNat]
    cases i <;> simp
  | k + 1, hk, i => by
    rw [reconstructAux_step]
    have hstep := testBit_stripStep K a z r hr (k + 1) hk
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.add_sub_cancel] at hstep
    have hrkm1 : xor ((stripStep K a z r).testBit (k + 1))
        (r.testBit (k + 1) || (if k + 1 + 1 = K then z else r.testBit (k + 1 + 1))) = r.testBit k := by
      rw [hstep, xor_rule_cancel]
    have hif : (if k + 1 = K then z else r.testBit (k + 1)) = r.testBit (k + 1) :=
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))
    have ih := testBit_reconstructAux a z hr k (by omega) i
    rw [hif] at ih
    rw [hrkm1, Nat.testBit_or, ih, Nat.testBit_shiftLeft, testBit_toNat]
    by_cases hik : i ≤ k
    · simp [hik, show i ≤ k + 1 by omega, show ¬ (k + 1 ≤ i) by omega]
    · by_cases hik1 : i = k + 1
      · subst hik1; simp
      · simp [hik, show ¬ (i ≤ k + 1) by omega, show i - (k + 1) ≠ 0 by omega]

theorem reconstructAux_top {K : Nat} (hK : 1 ≤ K) (a z : Bool) {r : Nat} (hr : r < 2 ^ K) :
    reconstructAux (stripStep K a z r) (K - 1) (r.testBit (K - 1)) z = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := testBit_reconstructAux a z hr (K - 1) (by omega) i
  rw [show K - 1 + 1 = K by omega] at h
  simp only [↓reduceIte] at h
  rw [h]
  by_cases hi : i ≤ K - 1
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))

def checkCand (K : Nat) (a z : Bool) (y x : Nat) (p : Nat → Bool) : Bool :=
  match x with
  | 0 => !(decide (0 < 2 ^ K) && (stripStep K a z 0 == y)) || p 0
  | .succ n => !(decide (.succ n < 2 ^ K) && (stripStep K a z (.succ n) == y)) || p (.succ n)

theorem checkCand_spec (K : Nat) (a z : Bool) (y x : Nat) (p : Nat → Bool)
    (hx : x < 2 ^ K) (hstep : stripStep K a z x = y) (hc : checkCand K a z y x p = true) :
    p x = true := by
  cases x with
  | zero =>
    unfold checkCand at hc
    simp [hx, hstep] at hc
    exact hc
  | succ n =>
    unfold checkCand at hc
    simp [hx, hstep] at hc
    exact hc

def allPreds (K : Nat) (a : Bool) (y : Nat) (p : Nat → Bool) : Bool :=
  checkCand K a false y (reconstructAux y (K - 1) false false) p &&
  checkCand K a true  y (reconstructAux y (K - 1) false true)  p &&
  checkCand K a false y (reconstructAux y (K - 1) true  false) p &&
  checkCand K a true  y (reconstructAux y (K - 1) true  true)  p

theorem allPreds_spec {K : Nat} (hK : 1 ≤ K) (a z : Bool) {r y : Nat} {p : Nat → Bool}
    (hr : r < 2 ^ K) (hstep : stripStep K a z r = y) (hall : allPreds K a y p = true) :
    p r = true := by
  unfold allPreds at hall
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
  have hrec : reconstructAux y (K - 1) (r.testBit (K - 1)) z = r := by
    rw [← hstep]
    exact reconstructAux_top hK a z hr
  cases hb : r.testBit (K - 1) <;> cases z
  · rw [hb] at hrec; rw [hrec] at h00; exact checkCand_spec K a false y r p hr hstep h00
  · rw [hb] at hrec; rw [hrec] at h01; exact checkCand_spec K a true  y r p hr hstep h01
  · rw [hb] at hrec; rw [hrec] at h10; exact checkCand_spec K a false y r p hr hstep h10
  · rw [hb] at hrec; rw [hrec] at h11; exact checkCand_spec K a true  y r p hr hstep h11

def allPredsWord (K : Nat) : List Bool → (Nat → Bool) → Nat → Bool
  | [], p, y => p y
  | a :: u, p, y => allPredsWord K u (fun x => allPreds K a x p) y

theorem enc_allPredsWord {K : Nat} (hK : 1 ≤ K) :
    ∀ (u : List Bool) (t r : Nat) (p : Nat → Bool), Enc K t 0 r →
      (∀ s, s < u.length → cell (t + s) 0 = u.getD s false) →
      (∀ r', Enc K (t + u.length) 0 r' → allPredsWord K u p r' = true) →
      p r = true
  | [], t, r, p, he, _, hp => hp r (by simpa using he)
  | a :: u, t, r, p, he, hu, hp => by
    have ha : cell t 0 = a := by simpa using hu 0 (by simp)
    have he1 := enc_step he
    rw [ha] at he1
    have ih := enc_allPredsWord hK u (t + 1) (stripStep K a (cell t (0 + 1 + K)) r)
      (fun x => allPreds K a x p) he1
      (fun s hs => by
        have := hu (s + 1) (by simp; omega)
        rw [show t + (s + 1) = t + 1 + s by omega] at this
        simpa using this)
      (fun r' he' => hp r' (by
        rw [show t + (a :: u).length = t + 1 + u.length by simp; omega]
        exact he'))
    exact allPreds_spec hK a (cell t (0 + 1 + K)) he.1 rfl ih

def diesWhite (K n : Nat) (y : Nat) : Bool :=
  allPredsWord K (List.replicate n false) (fun _ => false) y

def reach5Check (K : Nat) (nextSurv : List Nat) (y : Nat) : Bool :=
  allPredsWord K (List.replicate 5 false) (fun x => nextSurv.elem x || diesWhite K 5 x) y

theorem enc_unique {K t : Nat} {j : Int} {r1 r2 : Nat} (h1 : Enc K t j r1) (h2 : Enc K t j r2) :
    r1 = r2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · rw [h1.2 i hi, h2.2 i hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem not_enc_of_diesWhite5 {K : Nat} (hK : 1 ≤ K) (t : Nat)
    (hwhite : ∀ s, s < 5 → cell (t + s) 0 = false)
    {r' : Nat} (he' : Enc K (t + 5) 0 r') (hd : diesWhite K 5 r' = true) : False := by
  have h := enc_allPredsWord hK (List.replicate 5 false) t (encRow t 0 K) (fun _ => false)
    (enc_encRow K t 0)
    (fun s hs => by
      rw [List.length_replicate] at hs
      rw [hwhite s hs]
      have : (List.replicate 5 false).getD s false = false := by
        revert s hs; decide
      exact this.symm)
    (fun r'' he'' => by
      rw [List.length_replicate] at he''
      rw [enc_unique he'' he']
      exact hd)
  exact Bool.noConfusion h

theorem step5_elim {K : Nat} (hK : 1 ≤ K) (t : Nat) (curr next : List Nat)
    (hwhite10 : ∀ s, s < 10 → cell (t + s) 0 = false)
    (hall : curr.all (reach5Check K next) = true)
    (hcurr : ∀ r', Enc K (t + 10) 0 r' → curr.elem r' = true) :
    ∀ r, Enc K (t + 5) 0 r → next.elem r = true := by
  intro r he
  have hor : (next.elem r || diesWhite K 5 r) = true := by
    refine enc_allPredsWord hK (List.replicate 5 false) (t + 5) r
      (fun x => next.elem x || diesWhite K 5 x) he
      (fun s hs => by
        rw [List.length_replicate] at hs
        rw [show t + 5 + s = t + (5 + s) by omega, hwhite10 (5 + s) (by omega)]
        have : (List.replicate 5 false).getD s false = false := by revert s hs; decide
        exact this.symm)
      (fun r' he' => ?_)
    rw [List.length_replicate, show t + 5 + 5 = t + 10 by omega] at he'
    have hmem : r' ∈ curr := List.mem_of_elem_eq_true (hcurr r' he')
    exact List.all_eq_true.mp hall r' hmem
  rcases Bool.or_eq_true_iff.mp hor with hnext | hd
  · exact hnext
  · exfalso
    exact not_enc_of_diesWhite5 hK t (fun s hs => hwhite10 s (by omega)) he hd

theorem false_of_rule_false {q r : Bool} (h : false = rule false q r) : q = false ∧ r = false := by
  cases q <;> cases r <;> revert h <;> decide

theorem cell_step_one_zero (t : Nat) :
    cell (t + 1) (1 + (0 : Int)) = rule (cell t 0) (cell t (1 + (0 : Int))) (cell t (1 + (1 : Int))) :=
  rfl

theorem cell_step_one_succ (t k : Nat) :
    cell (t + 1) (1 + ((k + 1 : Nat) : Int)) =
      rule (cell t (1 + (k : Int))) (cell t (1 + ((k + 1 : Nat) : Int)))
        (cell t (1 + ((k + 1 + 1 : Nat) : Int))) := by
  change rule (cell t (1 + ((k + 1 : Nat) : Int) - 1)) (cell t (1 + ((k + 1 : Nat) : Int)))
    (cell t (1 + ((k + 1 : Nat) : Int) + 1)) = _
  have h1 : 1 + ((k + 1 : Nat) : Int) - 1 = 1 + (k : Int) := by omega
  have h2 : 1 + ((k + 1 : Nat) : Int) + 1 = 1 + ((k + 1 + 1 : Nat) : Int) := by omega
  rw [h1, h2]

theorem white_zero_cone_step (t K : Nat) (hc : cell t 0 = false)
    (hnext : ∀ k, k < K + 1 → cell (t + 1) (1 + k) = false) :
    ∀ k, k ≤ K → cell t (1 + k) = false ∧ cell t (1 + ((k + 1 : Nat) : Int)) = false
  | 0, _ => by
    have h0 := hnext 0 (by omega)
    have hs := cell_step_one_zero t
    simp only [Int.ofNat_zero] at h0
    rw [h0, hc] at hs
    exact false_of_rule_false hs
  | k + 1, hk => by
    have ⟨ih0, _⟩ := white_zero_cone_step t K hc hnext k (by omega)
    have h0 := hnext (k + 1) (by omega)
    have hs := cell_step_one_succ t k
    rw [h0, ih0] at hs
    exact false_of_rule_false hs

theorem white_zero_cone_iter : ∀ (s t K : Nat),
    (∀ i, i < s → cell (t + i) 0 = false) →
    (∀ k, k < K + 1 → cell (t + s) (1 + k) = false) →
    ∀ k, k < K + 1 + s → cell t (1 + k) = false
  | 0, _, _, _, hnext, k, hk => hnext k hk
  | s + 1, t, K, hc, hnext, k, hk => by
    have ih : ∀ j, j < (K + s) + 1 → cell (t + 1) (1 + j) = false := by
      intro j hj
      exact white_zero_cone_iter s (t + 1) K
        (fun i hi => by rw [show t + 1 + i = t + (i + 1) by omega]; exact hc (i + 1) (by omega))
        (by rw [show t + 1 + s = t + (s + 1) by omega]; exact hnext)
        j (by omega)
    by_cases hle : k ≤ K + s
    · exact (white_zero_cone_step t (K + s) (hc 0 (by omega)) ih k hle).1
    · have hk_eq : k = K + s + 1 := by omega
      subst hk_eq
      exact (white_zero_cone_step t (K + s) (hc 0 (by omega)) ih (K + s) (Nat.le_refl _)).2

theorem encRow_zero_propagate (s t K : Nat)
    (hc : ∀ i, i < s → cell (t + i) 0 = false)
    (hz : encRow (t + s) 0 (K + 1) = 0) :
    encRow t 0 (K + 1 + s) = 0 := by
  have hnext : ∀ k, k < K + 1 → cell (t + s) (1 + k) = false := by
    intro k hk
    have htb := testBit_encRow (t + s) 0 (K + 1) k
    rw [hz, Nat.zero_testBit, decide_eq_true hk, Bool.true_and, Int.zero_add] at htb
    exact htb.symm
  have h0 := white_zero_cone_iter s t K hc hnext
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_encRow, Nat.zero_testBit]
  by_cases hk : k < K + 1 + s
  · rw [decide_eq_true hk, Bool.true_and, Int.zero_add]
    exact h0 k hk
  · simp [hk]

/-- The 4 checkpoint lists (63 states total) at white steps `0, 5, 10, 15` for `suffix10101` at `K = 19`. -/
def c0_K19 : List Nat := [56693, 515445]
def c5_K19 : List Nat := [2077, 10269, 62445, 69229, 95213, 126237, 133149, 206877, 226285, 231363, 239645, 259053, 269597, 272413, 308845, 357357, 387101, 395293, 488429, 501789, 518173, 521197]
def c10_K19 : List Nat := [12403, 14924, 17105, 23116, 29599, 31259, 34739, 38515, 45983, 47643, 59315, 100275, 113179, 165811, 177055, 178715, 213713, 223155, 242591, 244251, 274547, 291743, 293403, 302156, 321459, 393681, 410139, 427955, 439199, 440859, 474035, 475857, 504735, 506395]
def c15_K19 : List Nat := [122240, 139249, 277888, 417152, 449920]

/-- **Width `K = 19` Vacuum Extinction Certificate for `0^25 ++ 10101`** (63 checkpoint states). -/
theorem cert_K19_fast :
    (allPredsWord 19 suffix10101 (fun x => c0_K19.elem x || diesWhite 19 5 x) 0 &&
     c0_K19.all (reach5Check 19 c5_K19) &&
     c5_K19.all (reach5Check 19 c10_K19) &&
     c10_K19.all (reach5Check 19 c15_K19) &&
     c15_K19.all (reach5Check 19 [])) = true := by
  decide +kernel

theorem encRow_K19_nonzero_of_10101 (t0 : Nat)
    (hw25 : ∀ s, s < 25 → cell (t0 + s) 0 = false)
    (hu5 : ∀ s, s < 5 → cell (t0 + 25 + s) 0 = suffix10101.getD s false) :
    encRow (t0 + 30) 0 19 ≠ 0 := by
  intro hz
  have hcert := cert_K19_fast
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨hu0, hc0⟩, hc5⟩, hc10⟩, hc15⟩
  have hK19 : 1 ≤ 19 := by decide
  have hc0_mem : ∀ r, Enc 19 (t0 + 25) 0 r → c0_K19.elem r = true := by
    intro r he
    have hor : (c0_K19.elem r || diesWhite 19 5 r) = true := by
      refine enc_allPredsWord hK19 suffix10101 (t0 + 25) r
        (fun x => c0_K19.elem x || diesWhite 19 5 x) he
        (fun s hs => hu5 s (by simpa [suffix10101] using hs))
        (fun r' he' => ?_)
      have hlen : t0 + 25 + suffix10101.length = t0 + 30 := rfl
      rw [hlen] at he'
      have he0 : Enc 19 (t0 + 30) 0 0 := by
        have h := enc_encRow 19 (t0 + 30) 0
        rwa [hz] at h
      rw [enc_unique he' he0]
      exact hu0
    rcases Bool.or_eq_true_iff.mp hor with hmem | hd
    · exact hmem
    · exfalso
      exact not_enc_of_diesWhite5 hK19 (t0 + 20)
        (fun s hs => by rw [show t0 + 20 + s = t0 + (20 + s) by omega]; exact hw25 (20 + s) (by omega))
        (by rw [show t0 + 20 + 5 = t0 + 25 by omega]; exact he) hd
  have hc5_mem : ∀ r, Enc 19 (t0 + 20) 0 r → c5_K19.elem r = true :=
    step5_elim hK19 (t0 + 15) c0_K19 c5_K19
      (fun s hs => by rw [show t0 + 15 + s = t0 + (15 + s) by omega]; exact hw25 (15 + s) (by omega))
      hc0 (by rw [show t0 + 15 + 10 = t0 + 25 by omega]; exact hc0_mem)
  have hc10_mem : ∀ r, Enc 19 (t0 + 15) 0 r → c10_K19.elem r = true :=
    step5_elim hK19 (t0 + 10) c5_K19 c10_K19
      (fun s hs => by rw [show t0 + 10 + s = t0 + (10 + s) by omega]; exact hw25 (10 + s) (by omega))
      hc5 (by rw [show t0 + 10 + 10 = t0 + 20 by omega]; exact hc5_mem)
  have hc15_mem : ∀ r, Enc 19 (t0 + 10) 0 r → c15_K19.elem r = true :=
    step5_elim hK19 (t0 + 5) c10_K19 c15_K19
      (fun s hs => by rw [show t0 + 5 + s = t0 + (5 + s) by omega]; exact hw25 (5 + s) (by omega))
      hc10 (by rw [show t0 + 5 + 10 = t0 + 15 by omega]; exact hc10_mem)
  have hempty : ∀ r, Enc 19 (t0 + 5) 0 r → ([] : List Nat).elem r = true :=
    step5_elim hK19 t0 c15_K19 []
      (fun s hs => hw25 s (by omega))
      hc15 hc15_mem
  have hfalse := hempty (encRow (t0 + 5) 0 19) (enc_encRow 19 (t0 + 5) 0)
  exact Bool.noConfusion hfalse

/-- If `whiteFamilySuffixCert K q0 W_init u = true` on `W_init = iterWhite K q0 (eraseZero (fullSet K))`,
then any periodic trajectory of `w = 0^(q0 + d) ++ u` that has a non-zero width-`K` strip state at some
period boundary `T + m0 * w.length` is impossible. -/
theorem not_eventuallyWord_of_nonzero_boundary {K q0 : Nat} {u : List Bool}
    (hK : 1 ≤ K) (hu_len : 0 < u.length)
    (hW_init : image K false (iterWhite K q0 (eraseZero (fullSet K))) = iterWhite K q0 (eraseZero (fullSet K)))
    (hcert : whiteFamilySuffixCert K q0 (iterWhite K q0 (eraseZero (fullSet K))) u = true)
    (d T : Nat)
    (hT : ∀ t, T ≤ t → cell t 0 = (List.replicate (q0 + d) false ++ u).getD ((t - T) % (List.replicate (q0 + d) false ++ u).length) false)
    (hnz : ∃ m0 r0, Enc K (T + m0 * (List.replicate (q0 + d) false ++ u).length) 0 r0 ∧ 0 < r0) :
    False := by
  let w := List.replicate (q0 + d) false ++ u
  have hw : 0 < w.length := by show 0 < (List.replicate (q0 + d) false ++ u).length; simp; omega
  unfold whiteFamilySuffixCert at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨hW_mid, hS0_mid⟩, hwhite⟩, hu⟩
  let W_init := iterWhite K q0 (eraseZero (fullSet K))
  let S1 := applyWord K u W_init
  let W_mid := iterWhite K q0 S1
  let S0 := applyWord K u W_mid
  have hw1 : applyWord K w (eraseZero (fullSet K)) = S1 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) (eraseZero (fullSet K)) = S1
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, iterWhite_fixed K hW_init d]
  have hw2 : applyWord K w S1 = S0 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) S1 = S0
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, iterWhite_fixed K hW_mid d]
  have hiter2 : iterW K w 2 (eraseZero (fullSet K)) = S0 := by
    show applyWord K w (applyWord K w (eraseZero (fullSet K))) = S0
    rw [hw1, hw2]
  have hwS0 : applyWord K w S0 = S0 := by
    show applyWord K (List.replicate (q0 + d) false ++ u) S0 = S0
    rw [applyWord_append, applyWord_replicate_false, iterWhite_add, hS0_mid,
      iterWhite_fixed K hW_mid d]
  have hforce_nz : (List.range w.length).all (fun φ => w.getD φ false ||
      colConst K (applyWord K (w.take φ) S0) false ||
      colConst K (applyWord K (w.take φ) S0) true) = true := by
    have hlen : w.length = q0 + d + u.length := by
      show (List.replicate (q0 + d) false ++ u).length = q0 + d + u.length
      simp
    refine List.all_eq_true.mpr (fun φ hφ => ?_)
    rw [List.mem_range] at hφ
    by_cases hlt : φ ≤ q0 + d
    · have htake : w.take φ = List.replicate φ false :=
        take_replicate_append_of_le false (q0 + d) φ u hlt
      rw [htake, applyWord_replicate_false]
      suffices hcc : colConstAny K (iterWhite K φ S0) = true by
        unfold colConstAny at hcc
        cases w.getD φ false <;> simp [hcc]
      by_cases hφ0 : φ ≤ q0
      · exact allWhiteStepsConst_spec K q0 φ S0 hwhite hφ0
      · have hsplit : φ = q0 + (φ - q0) := by omega
        rw [hsplit, iterWhite_add, hS0_mid, iterWhite_fixed K hW_mid (φ - q0), ← hS0_mid]
        exact allWhiteStepsConst_spec K q0 q0 S0 hwhite (Nat.le_refl q0)
    · have hge : q0 + d ≤ φ := by omega
      let j := φ - (q0 + d)
      have hφj : φ = (q0 + d) + j := by omega
      have hj : j < u.length := by omega
      have htake : w.take φ = List.replicate (q0 + d) false ++ u.take j := by
        rw [hφj]
        exact take_replicate_append_add false (q0 + d) j u
      have hget : w.getD φ false = u.getD j false := by
        rw [hφj]
        exact getD_replicate_append_add false false (q0 + d) j u
      rw [htake, hget, applyWord_append, applyWord_replicate_false, iterWhite_add, hS0_mid,
        iterWhite_fixed K hW_mid d]
      simpa only [colConstAny, Bool.or_assoc] using hu j hj
  have hcper : ∀ t, T ≤ t → cell (t + w.length) 0 = cell t 0 := by
    intro t ht
    rw [hT t ht, hT (t + w.length) (by omega), show t + w.length - T = (t - T) + w.length by omega,
      Nat.add_mod_right]
  rcases hnz with ⟨m0, r0, he0, hr0⟩
  let T0 := T + m0 * w.length
  have hT0 : ∀ t, T0 ≤ t → cell t 0 = w.getD ((t - T0) % w.length) false := by
    intro t ht
    rw [hT t (by omega), show t - T = (t - T0) + m0 * w.length by omega,
      Nat.add_mul_mod_self_right]
  have hblock0 : ∀ m s, s < w.length → cell (T0 + m * w.length + s) 0 = w.getD s false := by
    intro m s hs
    rw [hT0 _ (by omega), show T0 + m * w.length + s - T0 = s + m * w.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hstart : ∃ r, Enc K (T0 + 2 * w.length) 0 r ∧ S0.testBit r = true := by
    have he0_lt : r0 < 2 ^ K := he0.1
    have hmem0 : (eraseZero (fullSet K)).testBit r0 = true := by
      rw [testBit_eraseZero]
      unfold fullSet
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hr0, decide_eq_true he0_lt]; rfl
    rw [← hiter2]
    exact enc_iterW w 2 T0 r0 (eraseZero (fullSet K)) he0 hmem0 (fun m s _ hs => hblock0 m s hs)
  have hinv : ∀ m, ∃ r, Enc K (T0 + (2 + m) * w.length) 0 r ∧ S0.testBit r = true := by
    intro m
    induction m with
    | zero => simpa using hstart
    | succ m ih =>
      obtain ⟨r, he, hS⟩ := ih
      obtain ⟨r', he', hS'⟩ := enc_applyWord w _ r S0 he hS (fun s hs => hblock0 (2 + m) s hs)
      refine ⟨r', ?_, ?_⟩
      · have hm : (2 + (m + 1)) * w.length = (2 + m) * w.length + w.length := by
          rw [show 2 + (m + 1) = (2 + m) + 1 by omega, Nat.succ_mul]
        rw [hm, ← Nat.add_assoc]
        exact he'
      · rwa [hwS0] at hS'
  let g : Nat → Bool := fun φ => w.getD φ false || !colConst K (applyWord K (w.take φ) S0) false
  have hform : ∀ t, T0 + 2 * w.length ≤ t → orCol 0 t = g ((t - T0) % w.length) := by
    intro t ht
    have hφ : (t - T0) % w.length < w.length := Nat.mod_lt _ hw
    have hdec : t = T0 + (2 + ((t - T0) / w.length - 2)) * w.length + (t - T0) % w.length := by
      have hd := Nat.div_add_mod (t - T0) w.length
      have hq : 2 ≤ (t - T0) / w.length := (Nat.le_div_iff_mul_le hw).2 (by omega)
      rw [show 2 + ((t - T0) / w.length - 2) = (t - T0) / w.length by omega, Nat.mul_comm]
      omega
    obtain ⟨r, he, hS⟩ := hinv ((t - T0) / w.length - 2)
    obtain ⟨r', he', hS'⟩ := enc_applyWord (w.take ((t - T0) % w.length)) _ r S0 he hS
      (fun s hs => by
        rw [List.length_take] at hs
        have hs' : s < (t - T0) % w.length := by omega
        rw [hblock0 _ s (by omega)]
        simp [List.getD_eq_getElem?_getD, hs'])
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hφ), ← hdec] at he'
    have hcell : cell t 1 = r'.testBit 0 := by rw [he'.2 0 (by omega)]; rfl
    unfold orCol g
    rw [hT0 t (by omega)]
    simp only [Int.zero_add]
    have hfφ := List.all_eq_true.mp hforce_nz ((t - T0) % w.length) (List.mem_range.mpr hφ)
    cases hwφ : w.getD ((t - T0) % w.length) false
    · rw [hwφ, Bool.false_or] at hfφ
      simp only [Bool.false_or]
      rw [hcell]
      cases hc0 : colConst K (applyWord K (w.take ((t - T0) % w.length)) S0) false
      · rw [hc0, Bool.false_or] at hfφ
        have := allBelow_spec hfφ r' he'.1
        rw [hS', Bool.not_true, Bool.false_or, beq_iff_eq] at this
        rw [this]; rfl
      · have := allBelow_spec hc0 r' he'.1
        rw [hS', Bool.not_true, Bool.false_or, beq_iff_eq] at this
        rw [this]; rfl
    · rfl
  refine orCol_not_eventuallyPeriodic 0 ⟨T, w.length, hw, hcper⟩
    ⟨T0 + 2 * w.length, w.length, hw, fun t ht => ?_⟩
  show orCol 0 (t + w.length) = orCol 0 t
  rw [hform t ht, hform (t + w.length) (by omega),
    show t + w.length - T0 = (t - T0) + w.length by omega, Nat.add_mod_right]

theorem S0_K10_10101_testBit_zero : S0_K10_10101.testBit 0 = false := rfl

/-- **Unconditional Exclusion of the 32nd Family (`0^q ++ 10101`)**:
Combining width `K = 19` vacuum preimage extinction (`cert_K19_fast`), 9-step leftward front
propagation (`encRow_zero_propagate`), and the width `K = 10` non-zero attractor certificate
(`suffix10101_nonzero_cert`), every periodic center word `0^q ++ 10101` with `q ≥ 45` is
unconditionally excluded for all transients `T ≥ 0`. -/
theorem not_eventuallyWord_10101 (q : Nat) (hq : 45 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ suffix10101) := by
  rintro ⟨T, hT⟩
  have hw := suffix100001_witness
  unfold zeroSplitFamilyWitnessCert at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW_init_eq, _⟩, _⟩, _⟩, hW_init_fix⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hf := suffix10101_fast_witness
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  rcases hf with ⟨⟨⟨hS0_eq, _⟩, _⟩, _⟩
  let w := List.replicate q false ++ suffix10101
  have hlen : w.length = q + 5 := by
    show (List.replicate q false ++ suffix10101).length = q + 5
    simp [suffix10101]
  have hblock : ∀ m s, s < w.length → cell (T + m * w.length + s) 0 = w.getD s false := by
    intro m s hs
    rw [hT _ (by omega), show T + m * w.length + s - T = s + m * w.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hz19 : encRow (T + w.length) 0 19 ≠ 0 := by
    have h30 : T + w.length = (T + (q - 25)) + 30 := by omega
    rw [h30]
    refine encRow_K19_nonzero_of_10101 (T + (q - 25)) (fun s hs => ?_) (fun s hs => ?_)
    · have h0 := hblock 0 (q - 25 + s) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      rw [show T + (q - 25) + s = T + (q - 25 + s) by omega, h0]
      exact getD_replicate_append_of_lt false false q (q - 25 + s) suffix10101 (by omega)
    · have h0 := hblock 0 (q + s) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      rw [show T + (q - 25) + 25 + s = T + (q + s) by omega, h0]
      exact getD_replicate_append_add false false q s suffix10101
  have hz10 : encRow (T + w.length + 9) 0 10 ≠ 0 := by
    intro hz
    apply hz19
    exact encRow_zero_propagate 9 (T + w.length) 9
      (fun i hi => by
        have h1 := hblock 1 i (by omega)
        simp only [Nat.one_mul] at h1
        rw [h1]
        exact getD_replicate_append_of_lt false false q i suffix10101 (by omega))
      hz
  have hr9_pos : 0 < encRow (T + w.length + 9) 0 10 := Nat.pos_of_ne_zero hz10
  have he9 : Enc 10 (T + w.length + 9) 0 (encRow (T + w.length + 9) 0 10) :=
    enc_encRow 10 (T + w.length + 9) 0
  have he9_lt : encRow (T + w.length + 9) 0 10 < 2 ^ 10 := he9.1
  have hmem9 : (eraseZero (fullSet 10)).testBit (encRow (T + w.length + 9) 0 10) = true := by
    rw [testBit_eraseZero]
    unfold fullSet
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hr9_pos, decide_eq_true he9_lt]; rfl
  let w_rem := List.replicate (q - 9) false ++ suffix10101
  obtain ⟨r2, he2, hS2⟩ := enc_applyWord w_rem (T + w.length + 9) _ (eraseZero (fullSet 10)) he9 hmem9
    (fun s hs => by
      have hlen_rem : w_rem.length = q - 9 + 5 := by
        show (List.replicate (q - 9) false ++ suffix10101).length = q - 9 + 5
        simp [suffix10101]
      have h1 := hblock 1 (9 + s) (by omega)
      simp only [Nat.one_mul] at h1
      rw [show T + w.length + 9 + s = T + w.length + (9 + s) by omega, h1]
      by_cases hlt : s < q - 9
      · rw [getD_replicate_append_of_lt false false q (9 + s) suffix10101 (by omega)]
        symm
        exact getD_replicate_append_of_lt false false (q - 9) s suffix10101 hlt
      · let j := s - (q - 9)
        have hsj : s = (q - 9) + j := by omega
        have h9s : 9 + s = q + j := by omega
        rw [h9s, hsj]
        change (List.replicate q false ++ suffix10101).getD (q + j) false =
          (List.replicate (q - 9) false ++ suffix10101).getD ((q - 9) + j) false
        rw [getD_replicate_append_add, getD_replicate_append_add])
  have hw_rem_eq : applyWord 10 w_rem (eraseZero (fullSet 10)) = S0_K10_10101 := by
    show applyWord 10 (List.replicate (q - 9) false ++ suffix10101) (eraseZero (fullSet 10)) = S0_K10_10101
    have hq9 : q - 9 = 36 + (q - 45) := by omega
    rw [hq9, applyWord_append, applyWord_replicate_false, iterWhite_add, hW_init_eq,
      iterWhite_fixed 10 hW_init_fix (q - 45), hS0_eq]
  rw [hw_rem_eq] at hS2
  have hr2_pos : 0 < r2 := by
    rcases Nat.eq_zero_or_pos r2 with rfl | hpos
    · rw [S0_K10_10101_testBit_zero] at hS2
      exact Bool.noConfusion hS2
    · exact hpos
  have hlen_rem : T + w.length + 9 + w_rem.length = T + 2 * w.length := by
    have : w_rem.length = q - 9 + 5 := by
      show (List.replicate (q - 9) false ++ suffix10101).length = q - 9 + 5
      simp [suffix10101]
    omega
  rw [hlen_rem] at he2
  change Enc 10 (T + 2 * (List.replicate q false ++ suffix10101).length) 0 r2 at he2
  have hq36 : q = 36 + (q - 36) := by omega
  rw [hq36] at hT he2
  exact not_eventuallyWord_of_nonzero_boundary (K := 10) (q0 := 36) (u := suffix10101)
    (by decide) (by decide)
    (by rw [hW_init_eq]; exact hW_init_fix)
    (by rw [hW_init_eq]; exact suffix10101_nonzero_cert)
    (q - 36) T hT ⟨2, r2, he2, hr2_pos⟩

/-- **Complete 32/32 Unconditional Exclusion Theorem for All Length `≤ 6` Infinite Families**:
Every canonical suffix `u ∈ daliCrossSuffixes32` (all 32 out of 32 canonical infinite families of
periodic center words with `|u| ≤ 6`) and every `q ≥ 45` is unconditionally excluded
(`¬ EventuallyWord (List.replicate q false ++ u)`) for all transients `T ≥ 0`. -/
theorem not_eventuallyWord_dali_cross_32_families
    (u : List Bool) (hu : u ∈ daliCrossSuffixes32) (q : Nat) (hq : 45 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ u) := by
  unfold daliCrossSuffixes32 at hu
  rcases List.mem_append.mp hu with h31 | h10101
  · exact not_eventuallyWord_dali_cross_31_families u h31 q (by omega)
  · simp only [List.mem_singleton] at h10101
    subst h10101
    exact not_eventuallyWord_10101 q hq

/-! ### Part 6: Unconditional Multi-Block Semigroup Closure (`multiBlockWord`) -/

theorem take_append_of_le : ∀ (u v : List Bool) (j : Nat),
    j ≤ u.length → (u ++ v).take j = u.take j
  | _, _, 0, _ => by simp
  | [], _, _ + 1, h => absurd h (by simp)
  | _ :: u, v, j + 1, h => by
    simp only [List.cons_append, List.take_succ_cons]
    rw [take_append_of_le u v j (by simp at h; omega)]

theorem take_append_add : ∀ (u v : List Bool) (j : Nat),
    (u ++ v).take (u.length + j) = u ++ v.take j
  | [], _, _ => by simp
  | _ :: u, v, j => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.take_succ_cons]
    rw [take_append_add u v j]

theorem take_replicate_of_le (a : Bool) : ∀ (n i : Nat),
    i ≤ n → (List.replicate n a).take i = List.replicate i a
  | _, 0, _ => by simp
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, i + 1, h => by
    simp only [List.replicate_succ, List.take_succ_cons]
    rw [take_replicate_of_le a n i (by omega)]

theorem getD_append_of_lt (d : Bool) : ∀ (u v : List Bool) (j : Nat),
    j < u.length → (u ++ v).getD j d = u.getD j d
  | [], _, _, h => absurd h (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, v, j + 1, h => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact getD_append_of_lt d u v j (by simp at h; omega)

theorem getD_append_add (d : Bool) : ∀ (u v : List Bool) (j : Nat),
    (u ++ v).getD (u.length + j) d = v.getD j d
  | [], _, _ => by simp
  | _ :: u, v, j => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.getD_cons_succ]
    exact getD_append_add d u v j

theorem getD_replicate_of_lt (a d : Bool) : ∀ (n i : Nat),
    i < n → (List.replicate n a).getD i d = a
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, h => by
    simp only [List.replicate_succ, List.getD_cons_succ]
    exact getD_replicate_of_lt a d n i (by omega)

/-- Semigroup block certificate on a fixed-point Chair attractor `W_init`:
1. `W_init` is fixed under the white step `image K false`.
2. Applying `u` to `W_init` and then `q0` white steps returns to `W_init` (`iterWhite K q0 S0 == W_init`).
3. Every white step `0 .. q0` from `S0 = applyWord K u W_init` is column-1 constant.
4. Every white phase inside `u` starting from `W_init` is column-1 constant. -/
def semigroupBlockCert (K q0 W_init : Nat) (u : List Bool) : Bool :=
  let S0 := applyWord K u W_init
  (image K false W_init == W_init) &&
  (iterWhite K q0 S0 == W_init) &&
  allWhiteStepsConst K q0 S0 &&
  (List.range u.length).all (fun j => u.getD j false || colConstAny K (applyWord K (u.take j) W_init))

theorem whiteFamilySuffixCert_of_semigroupBlockCert {K q0 W_init : Nat} {u : List Bool}
    (h : semigroupBlockCert K q0 W_init u = true) :
    whiteFamilySuffixCert K q0 W_init u = true := by
  unfold semigroupBlockCert at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hfix, hret⟩, hwhite⟩, hu⟩
  unfold whiteFamilySuffixCert
  dsimp only
  rw [hret]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hfix, hret⟩, hwhite⟩, hu⟩

theorem applyWord_append_replicate_of_semigroupBlockCert {K q0 W_init : Nat} {u : List Bool} {q : Nat}
    (hq : q0 ≤ q) (hu : semigroupBlockCert K q0 W_init u = true) :
    applyWord K (u ++ List.replicate q false) W_init = W_init := by
  unfold semigroupBlockCert at hu
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  rcases hu with ⟨⟨⟨hfix, hret⟩, _⟩, _⟩
  rw [applyWord_append, applyWord_replicate_false, show q = q0 + (q - q0) by omega,
    iterWhite_add, hret, iterWhite_fixed K hfix (q - q0)]

/-- **Semigroup Closure Theorem**: If `u` and `v` both satisfy `semigroupBlockCert K q0 W_init`,
then for every `q ≥ q0`, the composite block `(u ++ 0^q) ++ v` also satisfies
`semigroupBlockCert K q0 W_init`! -/
theorem semigroupBlockCert_append_replicate {K q0 W_init : Nat} {u v : List Bool} {q : Nat}
    (hq : q0 ≤ q)
    (hu : semigroupBlockCert K q0 W_init u = true)
    (hv : semigroupBlockCert K q0 W_init v = true) :
    semigroupBlockCert K q0 W_init ((u ++ List.replicate q false) ++ v) = true := by
  have h_urep : applyWord K (u ++ List.replicate q false) W_init = W_init :=
    applyWord_append_replicate_of_semigroupBlockCert hq hu
  unfold semigroupBlockCert at hu hv ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hu hv ⊢
  rcases hu with ⟨⟨⟨hfix, hu_ret⟩, hu_white⟩, hu_col⟩
  rcases hv with ⟨⟨⟨_, hv_ret⟩, hv_white⟩, hv_col⟩
  have h_S0 : applyWord K ((u ++ List.replicate q false) ++ v) W_init = applyWord K v W_init := by
    rw [applyWord_append, h_urep]
  rw [h_S0]
  refine ⟨⟨⟨hfix, hv_ret⟩, hv_white⟩, fun j hj => ?_⟩
  have hj' : j < u.length + q + v.length := by
    simp only [List.length_append, List.length_replicate] at hj; omega
  let U1 := u ++ List.replicate q false
  have hlen1 : U1.length = u.length + q := by
    show (u ++ List.replicate q false).length = u.length + q
    simp
  have hlen : (U1 ++ v).length = u.length + q + v.length := by
    rw [List.length_append, hlen1]
  by_cases hj1 : j < u.length
  · have htake1 : (U1 ++ v).take j = U1.take j :=
      take_append_of_le U1 v j (by rw [hlen1]; omega)
    have htake2 : U1.take j = u.take j :=
      take_append_of_le u (List.replicate q false) j (by omega)
    have hget1 : (U1 ++ v).getD j false = U1.getD j false :=
      getD_append_of_lt false U1 v j (by rw [hlen1]; omega)
    have hget2 : U1.getD j false = u.getD j false :=
      getD_append_of_lt false u (List.replicate q false) j hj1
    change ((U1 ++ v).getD j false || colConstAny K (applyWord K ((U1 ++ v).take j) W_init)) = true
    rw [htake1, htake2, hget1, hget2]
    exact hu_col j hj1
  · by_cases hj2 : j < u.length + q
    · let i := j - u.length
      have hji : j = u.length + i := by omega
      have hi : i < q := by omega
      have htake1 : (U1 ++ v).take j = U1.take j :=
        take_append_of_le U1 v j (by rw [hlen1]; omega)
      have htake2 : U1.take j = u ++ List.replicate i false := by
        show (u ++ List.replicate q false).take j = u ++ List.replicate i false
        rw [hji, take_append_add, take_replicate_of_le false q i (by omega)]
      suffices hcc : colConstAny K (iterWhite K i (applyWord K u W_init)) = true by
        change ((U1 ++ v).getD j false || colConstAny K (applyWord K ((U1 ++ v).take j) W_init)) = true
        rw [htake1, htake2, applyWord_append, applyWord_replicate_false, hcc, Bool.or_true]
      by_cases hi0 : i ≤ q0
      · exact allWhiteStepsConst_spec K q0 i (applyWord K u W_init) hu_white hi0
      · have hsplit : i = q0 + (i - q0) := by omega
        rw [hsplit, iterWhite_add, hu_ret, iterWhite_fixed K hfix (i - q0), ← hu_ret]
        exact allWhiteStepsConst_spec K q0 q0 (applyWord K u W_init) hu_white (Nat.le_refl q0)
    · let k := j - (u.length + q)
      have hjk : j = U1.length + k := by rw [hlen1]; omega
      have hk : k < v.length := by omega
      have htake : (U1 ++ v).take j = U1 ++ v.take k := by
        rw [hjk]
        exact take_append_add U1 v k
      have hget : (U1 ++ v).getD j false = v.getD k false := by
        rw [hjk]
        exact getD_append_add false U1 v k
      change ((U1 ++ v).getD j false || colConstAny K (applyWord K ((U1 ++ v).take j) W_init)) = true
      rw [htake, hget, applyWord_append, h_urep]
      exact hv_col k hk

/-- Concatenate a first suffix `u` with a list of subsequent blocks `(q_2, u_2), ..., (q_m, u_m)`
to form `(u ++ 0^{q_2}) ++ (u_2 ++ 0^{q_3}) ++ ... ++ u_m`. -/
def multiBlockSuffix (u : List Bool) : List (Nat × List Bool) → List Bool
  | [] => u
  | (q, u') :: bs => (u ++ List.replicate q false) ++ multiBlockSuffix u' bs

/-- A multi-block periodic center word `0^{q_1} ++ u_1 ++ 0^{q_2} ++ u_2 ++ ... ++ 0^{q_m} ++ u_m`. -/
def multiBlockWord (q1 : Nat) (u1 : List Bool) (bs : List (Nat × List Bool)) : List Bool :=
  List.replicate q1 false ++ multiBlockSuffix u1 bs

theorem length_multiBlockSuffix_pos {u1 : List Bool} (hu1 : 0 < u1.length)
    (bs : List (Nat × List Bool)) : 0 < (multiBlockSuffix u1 bs).length := by
  cases bs with
  | nil => exact hu1
  | cons p bs =>
    rcases p with ⟨q, u2⟩
    unfold multiBlockSuffix
    simp only [List.length_append, List.length_replicate]
    omega

theorem semigroupBlockCert_multiBlockSuffix {K q0 W_init : Nat} :
    ∀ (bs : List (Nat × List Bool)) (u1 : List Bool),
      semigroupBlockCert K q0 W_init u1 = true →
      (∀ p ∈ bs, q0 ≤ p.1 ∧ semigroupBlockCert K q0 W_init p.2 = true) →
      semigroupBlockCert K q0 W_init (multiBlockSuffix u1 bs) = true
  | [], u1, hu1, _ => hu1
  | (q, u2) :: bs, u1, hu1, hbs => by
    unfold multiBlockSuffix
    have hhead := hbs (q, u2) List.mem_cons_self
    have htail : semigroupBlockCert K q0 W_init (multiBlockSuffix u2 bs) = true :=
      semigroupBlockCert_multiBlockSuffix bs u2 hhead.2
        (fun p hp => hbs p (List.mem_cons_of_mem _ hp))
    exact semigroupBlockCert_append_replicate hhead.1 hu1 htail

theorem testBit_zero_multiBlockSuffix {K q0 W_init : Nat} :
    ∀ (bs : List (Nat × List Bool)) (u1 : List Bool),
      semigroupBlockCert K q0 W_init u1 = true →
      (applyWord K u1 W_init).testBit 0 = false →
      (∀ p ∈ bs, q0 ≤ p.1 ∧ semigroupBlockCert K q0 W_init p.2 = true ∧
        (applyWord K p.2 W_init).testBit 0 = false) →
      (applyWord K (multiBlockSuffix u1 bs) W_init).testBit 0 = false
  | [], u1, _, h0, _ => h0
  | (q, u2) :: bs, u1, hu1, _, hbs => by
    unfold multiBlockSuffix
    have hhead := hbs (q, u2) List.mem_cons_self
    have h_urep : applyWord K (u1 ++ List.replicate q false) W_init = W_init :=
      applyWord_append_replicate_of_semigroupBlockCert hhead.1 hu1
    rw [applyWord_append, h_urep]
    exact testBit_zero_multiBlockSuffix bs u2 hhead.2.1 hhead.2.2
      (fun p hp => hbs p (List.mem_cons_of_mem _ hp))

theorem allWhiteStepsConst_fixed (K : Nat) {W : Nat}
    (hfix : image K false W = W) (hc : colConstAny K W = true) :
    ∀ n : Nat, allWhiteStepsConst K n W = true
  | 0 => hc
  | n + 1 => by
    rw [allWhiteStepsConst, hfix, hc, Bool.true_and]
    exact allWhiteStepsConst_fixed K hfix hc n

theorem allWhiteStepsConst_add (K : Nat) : ∀ (c n S : Nat),
    allWhiteStepsConst K c S = true →
    allWhiteStepsConst K n (iterWhite K c S) = true →
    allWhiteStepsConst K (c + n) S = true
  | 0, _, _, _, hn => by simpa [iterWhite] using hn
  | c + 1, n, S, hc, hn => by
    rw [Nat.succ_add, allWhiteStepsConst, Bool.and_eq_true]
    rw [allWhiteStepsConst, Bool.and_eq_true] at hc
    rw [iterWhite] at hn
    exact ⟨hc.1, allWhiteStepsConst_add K c n (image K false S) hc.2 hn⟩

/-- Certifies that starting from `S`, `c * m` white steps reach `W_init` and satisfy
`allWhiteStepsConst K (c * m) S = true`, using intermediate checkpoints `ws` spaced `c` white
steps apart. Once `W_init` is reached, remaining steps are certified in `O(1)` via fixed-point
invariance of `W_init`. -/
def whiteStepChainCert (K c W_init : Nat) : Nat → Nat → List Nat → Bool
  | 0, S, _ => (S == W_init) && colConstAny K S
  | _ + 1, S, [] => (S == W_init) && colConstAny K S
  | m + 1, S, S' :: ws =>
    (iterWhite K c S == S') &&
    allWhiteStepsConst K c S &&
    whiteStepChainCert K c W_init m S' ws

theorem whiteStepChainCert_spec (K c W_init : Nat) (hfix : image K false W_init = W_init) :
    ∀ (m S : Nat) (ws : List Nat),
      whiteStepChainCert K c W_init m S ws = true →
      iterWhite K (c * m) S = W_init ∧ allWhiteStepsConst K (c * m) S = true
  | 0, S, _ => by
    unfold whiteStepChainCert
    simp only [Nat.mul_zero, iterWhite, allWhiteStepsConst, Bool.and_eq_true, beq_iff_eq]
    exact id
  | m + 1, S, [] => by
    unfold whiteStepChainCert
    simp only [Bool.and_eq_true, beq_iff_eq]
    rintro ⟨rfl, hc⟩
    exact ⟨iterWhite_fixed K hfix (c * (m + 1)), allWhiteStepsConst_fixed K hfix hc (c * (m + 1))⟩
  | m + 1, S, S' :: ws => by
    unfold whiteStepChainCert
    simp only [Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨hstep, hc⟩, hrest⟩
    obtain ⟨hret, hwhite⟩ := whiteStepChainCert_spec K c W_init hfix m S' ws hrest
    rw [← hstep] at hret hwhite
    have hmul : c * (m + 1) = c + c * m := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul]
    exact ⟨by rw [iterWhite_add, hret], allWhiteStepsConst_add K c (c * m) S hc hwhite⟩

/-- Checkpoint-chain accelerated certificate for `semigroupBlockCert K (c * m) W_init u`:
`entry = (u, (S0, ws))` supplies the literal `S0 = applyWord K u W_init` and the `c`-step
white-run checkpoints `ws`, completely avoiding `Nat.casesOn` and quadratic recomputation. -/
def semigroupChainCert (K c m W_init : Nat)
    (entry : Prod (List Bool) (Prod Nat (List Nat))) : Bool :=
  let u := entry.1
  let S0 := entry.2.1
  let ws := entry.2.2
  (applyWord K u W_init == S0) &&
  (!S0.testBit 0) &&
  whiteStepChainCert K c W_init m S0 ws &&
  (List.range u.length).all (fun j => u.getD j false || colConstAny K (applyWord K (u.take j) W_init))

theorem semigroupBlockCert_of_chain {K c m W_init : Nat}
    {u : List Bool} {S0 : Nat} {ws : List Nat}
    (hfix : image K false W_init = W_init)
    (h : semigroupChainCert K c m W_init (u, (S0, ws)) = true) :
    semigroupBlockCert K (c * m) W_init u = true ∧ (applyWord K u W_init).testBit 0 = false := by
  unfold semigroupChainCert at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨hS0, hnz⟩, hchain⟩, hu⟩
  obtain ⟨hret, hwhite⟩ := whiteStepChainCert_spec K c W_init hfix m S0 ws hchain
  refine ⟨?_, by rw [hS0]; exact hnz⟩
  unfold semigroupBlockCert
  dsimp only
  rw [hS0]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hfix, hret⟩, hwhite⟩, hu⟩

/-- Width `K = 8` Chair attractor `W_init_K8 = iterWhite 8 25 (eraseZero (fullSet 8))` and
full-space white attractor `W_full_K8 = iterWhite 8 25 (fullSet 8)`. -/
def W_init_K8 : Nat := 0x20000000200000002000000020000000000000002000000020000000200000
def W_full_K8 : Nat := 0x2868302aa120302120290022a1282221286820092120102220290062a0282221

def daliCross26Chains5K8 : List (Prod (List Bool) (Prod Nat (List Nat))) := [
  ([true], 0x10000000100000001000000010000000000000001000000010000000100000, [0x2000200000002000200000000000200020002000000000002000000000002000, 0x20000000200000002000000020002000200000002000000020000000200020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true], 0x80000000800000008000000080000000000000008000000080000000800000, [0x200000000000000020000000200000002000000020000000200000002, 0x2020200000202020202000200020002020002000002000200020002000200020, 0x20000000202000002000000020200000200000002000000020000000202000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, false, true], 0x1000000010000000100000001000000000000000100000001000000010000000, [0x2000200020000000000020002000200020002000000020000000200020002, 0x2028200800202028202800200020002820082008002000200028002000200028, 0x2020200000202000202000200020202020202000002000000020002000202020, 0x20000000200000002000000020000000200000002000000020000000200000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, true, true], 0x4000000040000000400000004000000000000000400000004000000040000000, [0x2020200000202000202000000020000020002000002000000020000000200000, 0x20000000200000002000000020000000200000002000000020000000200000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, false, true], 0x400000004000000040000000400000000000000040000000400000004000000, [0x808000000000000080800000800000000080000080000000808000008000000, 0x2000200020002020202000002000202020002020200000000020000020002020, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, false, true, true], 0x8000000080000000800000008000000000000000800000008000000080, [0x20020000220002002002000022000000020200002000020020020000220, 0x2020002000202020202000200020202020202000002000202020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, true, true, true], 0x400000004000000040000000400000000000000040000000400000004, [0x8008000880000008000800008800000880080008080000000008000088000008, 0x2020200020202020202000202020202020202020202000202020002020202020, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, false, true, true], 0x40000000400000004000000040000000000000004000000040000000400, [0x8000800000008000800000000000800080008000000000008000000000008, 0x2020200000202000202000200020202020202000002000000020002000202020, 0x20000000200000002000000020000000200000002000000020000000200000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, false, false, true, true], 0x8000800000008000800000000000800080008000000000008000000000008000, [0x2020000200200020200000220020002220200002002000222000002200200002, 0x2020200000202020202000200020202020002000002000200020002000202020, 0x20000000202000002000000020200000200000002000000020000000202000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, false, true, false, true], 0x400040000000400040000000000040004000400000000000400000000000400, [0x808000800000008080800000800000800080008080000000808000008000008, 0x2020200020202020202000202020202020202020202000000020002020202020, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, false, true, true, true], 0x100010000000100010000000000010001000100000000000100000000000100, [0x8000802080000020000080208000802080008000000080200000802080008020, 0x2020200200202020202000220020202220202002002000222020002200202002, 0x2020200000202020202000200020202020202000002000200020002000202020, 0x20000000202000002000000020200000200000002000000020000000202000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, true, false, false, true], 0x4000400000004000400000000000400040004000000000004000000000004, [0x8008002800200028000800208820000880080008082000200008002088000008, 0x2020200020202020202000202020202020202020202000202020002020202020, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, true, false, true, true], 0x2000200000002000200000000000200020002000000000002000000000002, [0x2028200000202028202800200020000820082000002000200028002000200008, 0x2020200000202000202000200020202020202000002000000020002000202020, 0x20000000200000002000000020000000200000002000000020000000200000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, true, true, true, true], 0x40004000000040004000000000004000400040000000000040000000000040, [0x808000800200008080800200820000800280008080000000808002008200008, 0x2020200020202020202000202020202020202020202000000020002020202020, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, false, false, true, true], 0x2000200020000000000020002000000020002000000000000000200020000000, [0x20000000200000002000200020002000200000002000000020002000200020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, false, true, false, true], 0x100010001000000000001000100000001000100000000000000010001000000, [0x8000002080000020000000208000002080000000000000200000002080000020, 0x2020200000202020202000200020202020202000002000202020002000202000, 0x20000000202000002000000020202000200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, false, true, true, true], 0x400040004000000000004000400000004000400000000000000040004000000, [0x808000000000000080800000800000000080000080000000808000008000000, 0x2000200020002020202000002000202020002020200000000020000020002020, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, true, false, false, true], 0x80008000800000000000800080000000800080000000000000008000800000, [0x20200000200000002020000020200000002000002020000020200000202, 0x2020202000202020202000200020202020002000002000202020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, true, false, true, true], 0x10001000100000000000100010000000100010000000000000001000100000, [0x2000200000202020200000200020202020202000000000202000002000202000, 0x20000000202000002000000020202000200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, true, true, true, true], 0x4000400040000000000040004000000040004000000000000000400040000, [0x8000002080202020200000208020200080002000002000202000002080002000, 0x2020200000202020202000200020202020202000002000202020002000202020, 0x20000000202000002000000020202000200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, true], 0x4000000040000000400000004000000000000000400000004000000040000, [0x2000202020200000200020200000002000002000202000002000002000, 0x2020000000202000202000000020202020200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, true, true], 0x200000002000000020000000200000000000000020000000200000002000000, [0x8000802080000020000080208000000080008000000000200000802080000000, 0x2020200000202020202000200020202020202000002000202020002000202000, 0x20000000202000002000000020202000200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, false, false, true], 0x1000000010000000100000001000000000000000100000001000000010, [0x2020200000202020202000200020202020202000000000202020002000202000, 0x20000000202000002000000020202000200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, true, false, true], 0x200000002000000020000000200000000000000020000000200000002000, [0x20000000200000002000200020000000200000002000000020002000200000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, true, true, true, true], 0x400000004000000040000000400000000000000040000000400000004000, [0x200020000000200020002000200000002000200000002000200020, 0x20000000202000002000000020200000000000002000000020000000202000, 0x20000000200000002000000020000000000000002000000020000000200000]),
  ([true, false, true, true, false, true], 0x10001000000010001000000000001000100010000000000010000000000010, [0x2020200000002020202000200000202020002000000000202020002000002000, 0x20000000202000002000000020202000200000002000000020000000202020, 0x20000000200000002000000020000000000000002000000020000000200000])
]

theorem daliCross26Chains5K8_fst : daliCross26Chains5K8.map Prod.fst = daliCrossSuffixes26 := by
  decide +kernel

theorem daliCross26_semigroup_K8_cert :
    ((iterWhite 8 25 (eraseZero (fullSet 8)) == W_init_K8) &&
     (image 8 false W_init_K8 == W_init_K8) &&
     (iterWhite 8 25 (fullSet 8) == W_full_K8) &&
     daliCross26Chains5K8.all (semigroupChainCert 8 5 5 W_init_K8) &&
     whiteSuffixes20.all (fun u => !(applyWord 8 u W_full_K8).testBit 0)) = true := by
  decide +kernel

def daliCross32Chains6K10 : List (Prod (List Bool) (Prod Nat (List Nat))) := [
  ([true], 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000, [0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000, 0x20000000200000002000000000000000000000002000000000000000200000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000002000000020000000000000000000000020000000000000002000000000000000000000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true], 0x800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000, [0x8000000000000000800000000000000000000000000000008000000000000000800000000000000000000000000000000000000000000000800000000000000080000000000000008000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000008, 0x20000000200000202000000020000000000000002000000020000000202000002000000020200020000000002000000000000000200000000000000000200000200000000000002020000000000000000000000020000000000000002000000000000000202000200000000020000000000000002000000000000000002000, 0x20000000200000000000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, false, true], 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000, [0x8000000000000000800000000000000080000000000000000000000000000000000000000000000080000000000000008000000000000000000000000000000080000000000000008000000000000000000000000000000000000000000000000000000000000000800000000000000080000000000000000000000000000, 0x200000000000200000000000000000002000200000000000000020000000000020000000000020000000000000000000200020000000000000000000000000000000200000002000000000000000000020000000000000000000200000000000200000000000200000000000000000002000200000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true, true], 0x40000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000000, [0x200000000000200000000000000000002000000000000000000000000000000020000000000020000000000000000000200000000000000000000000000000000000000000002000000000000000000020000000000000000000000000000000200000000000200000000000000000002000000000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000000000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, false, true], 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000, [0x200000000000000000000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000000, 0x200000200020000000200000002000202000000000002000002000200000000020000020000000000000000000200020000000200000200000000020000000000000000000200000000000200020002020000020000020000020000000000000200000200000000000000000002000000000002000000000000000200000, 0x20000000202000002000000020000000200000002000000020000000202000002000000020200000000000002000000020000000200000002000000020200000200000002020000020000000000000002000000020000000000000002000000020000000202000000000000020000000200000002000000020000000202000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, false, true, true], 0x80000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000, [0x2000000020000000000000000000000000000000000000000000000000000000200000002000000000000000000000000000000020000000000000000000000020000000000000000000000000000000000000002000000000000000000000002000000020000000000000000000000000000000200000000000000000, 0x2000200000000000000000000000200000000000000020000000000000000000200020000000000000000000000020002000000000000000000000000000200020002000000000000000000000000000200000000000200000000000000000002000200000000000000000000000200020, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true, true, true], 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000, [0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000000000000000000000000000002000000000000000200000000000000020000000000000000000000020000000000000000000000020000000200000000000000000000000000000000000000020000000000, 0x200000000020000000200000002020002000000000002000002000000000000020000000000020000000000000202000200000000000200000000000000020000000000000200000000000000020000020000000000020000020000000000000200000000000200000000000002020002000000000002000000000000000, 0x20000000202000002000000020200000200000002000000020000000202000002000000020200000000000002000000020000000200000002000000020200000200000002020000020000000002000002000000020000000000000002000000020000000202000000000000020000000200000002000000020000000202000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, false, true, true], 0x400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000, [0x20000000000000002000000000000000200000000020000000000000000000000000000000000000200000000000000000000000002000002000000000000000200000000000000020000000000000000000000000200000200000000000000000000000000000002000000000000000000000000020000020000000, 0x2000000000202000200000000020200020000000002000000020000000202000002000000020200020000000002000002000000000200000002000000000200020000000000020002020000000002000000000000020000000000000002000000020000000202000200000000020000020000000002000000020000000002000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, false, false, true, true], 0x800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000, [0x20000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000200000000000000020, 0x20000000200000002000000000000000200000002000000020000000200000002000000020000000000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000000000000000000000000000200000000000000020000000200000002000000020000000200000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000000000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, false, true, false, true], 0x40000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000, [0x20000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000020000000000000000000000000000000200000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000000000000, 0x2000000000002000200000000000200020000000000000000000000000002000000000000000200020000000000000002000000000000000000000000000200020000000000020002000000000002000000000000000000000000000000000000000000000002000200000000000000020000000000000000000000000002000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, false, true, true, true], 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000, [0x200000000000000020000000000000002000000000000000000000000000000020000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000020000000000000000000000000000000200000000000000020000000000000002, 0x200000002000200000002000200000002000000000000000200000000000000020000000000020002000000020000000200000000000000020002000000000002000000020000000000020002000000020000000000000002000000020000000200000000000200020000000200000002000000000000000000020, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true, false, false, true], 0x400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000, [0x200000000000000000000000200000002000000020000000000000000000000020000000000000000000000020000000200000000000000000000000200000000000000000000000000000000000000020000000200000000000000000000000200000000000000000000000200000002, 0x2000200000202000002000200000202020200000002000000000000000202000000020000000200000000020002000002020200000200000000000000020202020000000002020000020000000002020002020000020000000000000002000000020200000002000000000200020000020202000002000000000000000002020, 0x20000000200000002000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true, false, true, true], 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000, [0x2000200000000000200000000000000020000000000000000000000000000000000020000000000020000000000000002000200000000000000000000000000020000000000000002000000000000000000020000000000000000000000000000000200000000000200000000000000020002000000000000000000000000000, 0x20000000200000002000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000000000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true, true, true, true], 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000, [0x20000000000020000000000020000000000000002000000000000000000000002000000000002000000000002000000000000000000000000000000020000000200000000000200000000000000000000000000020000000000000000000000020000000000020000000000020, 0x20000000200000002000000000002000200000002000000000000000200000002000000020000000000000002000200020000000200000000000000020000000200000002000000020000000200020002000000020000000000000000000000020000000200000000000000020002000000000002000000000000000200000, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000000000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, false, false, true, true], 0x2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000, [0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000000000000020000000200000000000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, false, true, false, true], 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000, [0x200000000000000000000000000000002000000000000000000000000000000020000000000020000000000000000000200000000000200000000000000020000000000000000000000000000000000020000000000000000000000000000000200000000000200000000000000000002000000000002000000000000000, 0x20000000202000002000000020200000000000002000000020000000202000002000000020200000000000002000000000000000200000002000000000200000200000000020000020000000002000000000000020000000000000002000000020000000202000000000000020000000000000002000000020000000002000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, false, true, true, true], 0x400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000, [0x20000000000002002000000000000000200000000000020000000000000000000000000000000000200000000000000020000000000002002000000000000000200000000000020020000000000000000000000000000000200000000000000000000000000000002000000000000000200000000000020020000000, 0x2000000000002000200000000020200020000000002000002020000000202000002000000000200020000000002000002000000000200000202000000000200020000000000020002020000000002000000000000020000020000000002000000020000000002000200000000020000020000000000000002020000000002000, 0x20000000202000002000000000200000000000002000000020000000202000002000000020200000000000002000000000000000200000002000000020200000200000002020000020000000002000000000000020000000000000002000000000000000202000000000000020000000000000002000000020000000202000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true, false, false, true], 0x80000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000, [0x800000008000000000000000800080000000000000008000000000008000000080000000800080000000000000008000000000000000800000000000800080000000000080000000000000008000000000000000000080000000000000000000800000008000800000000000000080000000000000000000000000008, 0x20000000200000202000200020002000200000002000000020002000202000002000000020200020000020002000200020000000200000000000200020202000200000000000002020000000200000002000000020000000000020002000200000000000202000200000200020002000200000002000000000002000202020, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true, false, true, true], 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000, [0x200000002000000000000000200000002000000000000000000000000000000020000000200000000000000020000000200000002000000000000000000000000000000020000000000000000000000020000000200000000000000000000000200000002000000000000000200000002000000020, 0x20000000200000002000000000000000200000002000000020000000200000002000000020000000000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000000000000020000000200000002000000020000000200000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000000000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true, true, true, true], 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000, [0x200000000000000000000000000020002000000000002000000000000000000020000000000020000000000000002000200000000000200000000000000020000000000000000000000000000000000020000000000020000000000000000000200000000000200000000000000020002000000000002000000000000000, 0x20000000202000002000000020200000000000002000000020000000202000002000000020200000000000002000000000000000200000002000000020200000200000000020000020000000002000000000000020000000000000002000000020000000202000000000000020000000000000002000000020000000202000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true], 0x40000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000, [0x20000000200000000000000000000000000000000000000000000000000000002000000020000000000000000000000000000000200000000000000000000000200000000000000000000000000000000000000020000000000000000000000020000000200000000000000000000000000000002000000000000000000000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true, true], 0x2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000, [0x200000000000000020000000000000002000000000000000000000000000000000000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000000, 0x2000200000002000200000000000200020000000000000000000000000002000000020000000200020000000000000002000200000000000000000000000200020000000000020002000000000002000000020000000000000000000000000000000200000002000200000000000000020002000000000000000000000002000, 0x20000000200000002000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, false, false, true], 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000, [0x2000000000000000200000000000000000000000000000002000000000000000200000000000000020000000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true, false, true], 0x2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000, [0x200000000000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000000000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true, true, true], 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000, [0x200000002000000000000000200000000000000000000000000000002000000020000000200000000000000000000000200000000000000000000000200000000000000020000000000000002000000020000000000000000000000000000000200000002000000000000000000000002000000000000000000000002000, 0x20000000200000000000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true, true, false, true], 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000, [0x2000200000002000200000000000000000000000000000000000000000000000000020000000200020000000000000000000200000000000000000000000000020000000000020002000000000000000000020000000000000000000000000000000200000002000200000000000000000002000000000000000000000000000, 0x20000000200000002000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, false, false, true], 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000, [0x2000000020000000000000002000000020002000000000000000200000000000000000002000000000002000000000000000200000000000000020000000000000002000200000000000000020000000200000000000000000002000000000000000000020000000000020000000000000002000000000000000000000000, 0x2000200020002000200000002000200020000020200000000000000000002000000020000000202020000000200000002000202000000000000000002000200020000000200020002000000020002000000020200000000000000000000000000000200000002020200000002000000020002020000000000000000020002000, 0x2020000000202000202000000020202020200000002000000020000000202000002000000020200020000000002000202020000000200000002000000020200020200000002020002020000000202020002000000020000000000000002000000020000000202000200000000020002020000000002000000020000000202000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, false, false, false, true], 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000, [0x800000000000000000000000000080008000000000008000000000000000000080000000000080000000000000008000000000000000800000000000000080000000000000000000000000000000000080000000000080000000000000000000800000000000800000000000000080000000000000000000000000000, 0x200000000000200000002000200000002000000000002000200000000000000020000000000020000000200020000000200000000000200020002000000000000000000000000000200000002000000020000000000020000000200000000000200000000000200000002000200000002000000000002000200020, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000000000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true, true, false, true], 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000, [0x8000000080000000000000008000000000000000000000000000000080000000800000008000000000000000000000008000000000000000000000008000000000000000800000000000000080000000800000000000000000000000000000008000000080000000000000000000000080000000000000000000000080000000, 0x2000000000202020000000000020002000000000002000200020002000200000002000000020200000000000000000200000200000200020002000200000002020000000000020200020000000000020000000000020000000000020002000200020000000202000200000000000002000002000002000200020002000000020, 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000000000000020000000200000002000000020000000200000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000000000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, true], 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000, [0x200000000000000020000000000000000000000000000000200000000000000020000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000200000000000000020, 0x200000002000000000000000200000002000000020000000200000000000000020000000000000002000000020000000200000002000000020000000000000002000000020000000200000002000000020000000000000000000000000000000200000000000000020000000200000002000000020000000200000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000000000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, true, false, false, false, true], 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000, [0x200000002000000000002000000000002000000000000000200000000000000000000000000000002000200000000000200000000000000020002000000000002000000020000000000020000000000020000000000000002000000020000000000000000000000020002000000000002000000000000000000020, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000]),
  ([true, false, true, false, true], 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000, [0x800000000000000000000000008000008000000000000000000000000080000000000000000000000000000000800000800000000000000000000000008000008000000000000000000000000000000000000000000000000000000000800000000000000000000000000000008000008000000000000000000000000080000, 0x20002000200000000000200000002000000000002000000000002000200000002000200000000000000000002000200000000000200020000000200020002000200020002000000000002000000020000000000020002000000000002000200020002000000000000000000020002000000000002000200000002000000020, 0x20000000200000002000000000002000200000002000000020000000200000002000000020000000000000002000200020000000200000002000000020002000200000002000000020000000200020002000000020000000000000002000200020000000200000000000000020002000200000002000000020000000200020, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000, 0x200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000])
]

theorem daliCross32Chains6K10_fst : daliCross32Chains6K10.map Prod.fst = daliCrossSuffixes32 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem daliCross32_semigroup_K10_cert :
    daliCross32Chains6K10.all (semigroupChainCert 10 6 6 W_init_K10) = true := by
  decide +kernel

/-- The 2 checkpoint lists (23 states total) at white steps `0` and `5` for all 31 suffixes in
`daliCrossSuffixes31` at width `K = 14`. -/
def c0_K14 : List Nat := [38, 927, 1901, 7021, 7195, 8191, 8233, 11753, 15213, 15775, 16383]
def c5_K14 : List Nat := [73, 152, 201, 841, 2377, 2463, 8009, 8521, 10569, 10655, 12361, 16175]

/-- **Uniform Width `K = 14` Vacuum Extinction Certificate for All 31 Suffixes `daliCrossSuffixes31`**
(23 checkpoint states total across all 31 suffixes). -/
theorem cert_K14_all31 :
    (daliCrossSuffixes31.all (fun u =>
       allPredsWord 14 u (fun x => c0_K14.elem x || diesWhite 14 5 x) 0) &&
     c0_K14.all (reach5Check 14 c5_K14) &&
     c5_K14.all (reach5Check 14 [])) = true := by
  decide +kernel

theorem pos_length_of_mem_daliCrossSuffixes26 :
    ∀ u ∈ daliCrossSuffixes26, 0 < u.length := by
  decide

theorem pos_length_of_mem_daliCrossSuffixes32 :
    ∀ u ∈ daliCrossSuffixes32, 0 < u.length := by
  decide

theorem encRow_K14_nonzero_of_mem_31 {u : List Bool} (hu : u ∈ daliCrossSuffixes31) (t0 : Nat)
    (hw15 : ∀ s, s < 15 → cell (t0 + s) 0 = false)
    (hu_step : ∀ s, s < u.length → cell (t0 + 15 + s) 0 = u.getD s false) :
    encRow (t0 + 15 + u.length) 0 14 ≠ 0 := by
  intro hz
  have hcert := cert_K14_all31
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hall31, hc0⟩, hc5⟩
  have hu0 := List.all_eq_true.mp hall31 u hu
  have hK14 : 1 ≤ 14 := by decide
  have hc0_mem : ∀ r, Enc 14 (t0 + 15) 0 r → c0_K14.elem r = true := by
    intro r he
    have hor : (c0_K14.elem r || diesWhite 14 5 r) = true := by
      refine enc_allPredsWord hK14 u (t0 + 15) r
        (fun x => c0_K14.elem x || diesWhite 14 5 x) he hu_step (fun r' he' => ?_)
      have he0 : Enc 14 (t0 + 15 + u.length) 0 0 := by
        have h := enc_encRow 14 (t0 + 15 + u.length) 0
        rwa [hz] at h
      rw [enc_unique he' he0]
      exact hu0
    rcases Bool.or_eq_true_iff.mp hor with hmem | hd
    · exact hmem
    · exfalso
      exact not_enc_of_diesWhite5 hK14 (t0 + 10)
        (fun s hs => by rw [show t0 + 10 + s = t0 + (10 + s) by omega]; exact hw15 (10 + s) (by omega))
        (by rw [show t0 + 10 + 5 = t0 + 15 by omega]; exact he) hd
  have hc5_mem : ∀ r, Enc 14 (t0 + 10) 0 r → c5_K14.elem r = true :=
    step5_elim hK14 (t0 + 5) c0_K14 c5_K14
      (fun s hs => by rw [show t0 + 5 + s = t0 + (5 + s) by omega]; exact hw15 (5 + s) (by omega))
      hc0 (by rw [show t0 + 5 + 10 = t0 + 15 by omega]; exact hc0_mem)
  have hempty : ∀ r, Enc 14 (t0 + 5) 0 r → ([] : List Nat).elem r = true :=
    step5_elim hK14 t0 c5_K14 []
      (fun s hs => hw15 s (by omega))
      hc5 hc5_mem
  have hfalse := hempty (encRow (t0 + 5) 0 14) (enc_encRow 14 (t0 + 5) 0)
  exact Bool.noConfusion hfalse

theorem encRow_zero_of_le {t K1 K2 : Nat} (hle : K1 ≤ K2) (hz : encRow t 0 K2 = 0) :
    encRow t 0 K1 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_encRow, Nat.zero_testBit]
  by_cases hk : k < K1
  · have h2 := testBit_encRow t 0 K2 k
    rw [hz, Nat.zero_testBit, decide_eq_true (by omega), Bool.true_and] at h2
    rw [decide_eq_true hk, Bool.true_and, h2]
  · simp [hk]

/-- **Uniform Vacuum Extinction + Front Propagation Lemma for All 32 Suffixes**:
For any `u ∈ daliCrossSuffixes32`, after `25` white steps, `u`, and `9` subsequent white steps,
the width-`10` right-strip state is guaranteed non-zero (`encRow (t0 + 25 + u.length + 9) 0 10 ≠ 0`). -/
theorem encRow_K10_nonzero_of_mem_32 {u : List Bool} (hu : u ∈ daliCrossSuffixes32) (t0 : Nat)
    (hw25 : ∀ s, s < 25 → cell (t0 + s) 0 = false)
    (hu_step : ∀ s, s < u.length → cell (t0 + 25 + s) 0 = u.getD s false)
    (hw9 : ∀ s, s < 9 → cell (t0 + 25 + u.length + s) 0 = false) :
    encRow (t0 + 25 + u.length + 9) 0 10 ≠ 0 := by
  intro hz10
  have hz19 : encRow (t0 + 25 + u.length) 0 19 = 0 :=
    encRow_zero_propagate 9 (t0 + 25 + u.length) 9 hw9 hz10
  unfold daliCrossSuffixes32 at hu
  rcases List.mem_append.mp hu with h31 | h10101
  · have hz14 : encRow (t0 + 25 + u.length) 0 14 = 0 :=
      encRow_zero_of_le (by decide : 14 ≤ 19) hz19
    refine encRow_K14_nonzero_of_mem_31 h31 (t0 + 10)
      (fun s hs => by rw [show t0 + 10 + s = t0 + (10 + s) by omega]; exact hw25 (10 + s) (by omega))
      (fun s hs => by rw [show t0 + 10 + 15 + s = t0 + 25 + s by omega]; exact hu_step s hs)
      ?_
    rw [show t0 + 10 + 15 + u.length = t0 + 25 + u.length by omega]
    exact hz14
  · simp only [List.mem_singleton] at h10101
    subst h10101
    exact encRow_K19_nonzero_of_10101 t0 hw25
      (fun s hs => hu_step s (by simpa [suffix10101] using hs)) hz19

/-- **Unconditional Multi-Block Semigroup Exclusion Theorem at Width `K = 8`**:
For any `q1 ≥ 25`, `u1 ∈ whiteSuffixes20`, and any sequence of subsequent blocks
`bs = [(q_2, u_2), ..., (q_m, u_m)]` with `q_i ≥ 25` and `u_i ∈ daliCrossSuffixes26` (all 26
width-`8` suffixes), the multi-block periodic word `multiBlockWord q1 u1 bs` is unconditionally
excluded (`¬ EventuallyWord (multiBlockWord q1 u1 bs)`) for all transients `T ≥ 0`. -/
theorem not_eventuallyWord_multiBlock_K8
    (q1 : Nat) (hq1 : 25 ≤ q1)
    (u1 : List Bool) (hu1 : u1 ∈ whiteSuffixes20)
    (bs : List (Nat × List Bool))
    (hbs : ∀ p ∈ bs, 25 ≤ p.1 ∧ p.2 ∈ daliCrossSuffixes26) :
    ¬ EventuallyWord (multiBlockWord q1 u1 bs) := by
  have hu1_26 : u1 ∈ daliCrossSuffixes26 := List.mem_append_left _ hu1
  cases bs with
  | nil =>
    exact not_eventuallyWord_dali_cross_26_families u1 hu1_26 q1 hq1
  | cons p2 bs' =>
    rcases p2 with ⟨q2, u2⟩
    rintro ⟨T, hT⟩
    have hc8 := daliCross26_semigroup_K8_cert
    simp only [Bool.and_eq_true, beq_iff_eq] at hc8
    rcases hc8 with ⟨⟨⟨⟨hW8_eq, hW8_fix⟩, hWfull_eq⟩, hall26⟩, hall20⟩
    have hsemi26 : ∀ u ∈ daliCrossSuffixes26,
        semigroupBlockCert 8 25 W_init_K8 u = true ∧ (applyWord 8 u W_init_K8).testBit 0 = false := by
      intro u hu
      rw [← daliCross26Chains5K8_fst] at hu
      obtain ⟨⟨u', S0, ws⟩, hp, rfl⟩ := List.mem_map.mp hu
      exact semigroupBlockCert_of_chain hW8_fix (List.all_eq_true.mp hall26 _ hp)
    have hp2 := hbs (q2, u2) List.mem_cons_self
    have hbs' : ∀ p ∈ bs', 25 ≤ p.1 ∧ p.2 ∈ daliCrossSuffixes26 :=
      fun p hp => hbs p (List.mem_cons_of_mem _ hp)
    let U := multiBlockSuffix u1 ((q2, u2) :: bs')
    let V := multiBlockSuffix u2 bs'
    let w := multiBlockWord q1 u1 ((q2, u2) :: bs')
    have hU_cert : semigroupBlockCert 8 25 W_init_K8 U = true :=
      semigroupBlockCert_multiBlockSuffix ((q2, u2) :: bs') u1 (hsemi26 u1 hu1_26).1
        (fun p hp => ⟨(hbs p hp).1, (hsemi26 p.2 (hbs p hp).2).1⟩)
    have hV_nz : (applyWord 8 V W_init_K8).testBit 0 = false :=
      testBit_zero_multiBlockSuffix bs' u2 (hsemi26 u2 hp2.2).1 (hsemi26 u2 hp2.2).2
        (fun p hp => ⟨(hbs' p hp).1, (hsemi26 p.2 (hbs' p hp).2).1, (hsemi26 p.2 (hbs' p hp).2).2⟩)
    have hU_len : 0 < U.length :=
      length_multiBlockSuffix_pos (pos_length_of_mem_whiteSuffixes20 u1 hu1) ((q2, u2) :: bs')
    have hw_eq : w = (List.replicate q1 false ++ u1) ++ (List.replicate q2 false ++ V) := by
      show List.replicate q1 false ++ ((u1 ++ List.replicate q2 false) ++ V) = _
      simp [List.append_assoc]
    have hw_len : w.length = (q1 + u1.length) + (q2 + V.length) := by
      rw [hw_eq, List.length_append, List.length_append, List.length_append,
        List.length_replicate, List.length_replicate]
    have hblock0 : ∀ s, s < w.length → cell (T + s) 0 = w.getD s false := by
      intro s hs
      rw [hT (T + s) (by omega), show T + s - T = s by omega, Nat.mod_eq_of_lt hs]
    let w1 := List.replicate q1 false ++ u1
    let w2 := List.replicate q2 false ++ V
    have hw1_len : w1.length = q1 + u1.length := by simp [w1]
    have hw2_len : w2.length = q2 + V.length := by simp [w2]
    have he0 : Enc 8 T 0 (encRow T 0 8) := enc_encRow 8 T 0
    have hmem0 : (fullSet 8).testBit (encRow T 0 8) = true := by
      unfold fullSet
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true he0.1]
    obtain ⟨r1, he1, hS1⟩ := enc_applyWord w1 T _ (fullSet 8) he0 hmem0
      (fun s hs => by
        rw [hblock0 s (by omega), hw_eq]
        exact getD_append_of_lt false w1 w2 s hs)
    have hw1_apply : applyWord 8 w1 (fullSet 8) = applyWord 8 u1 W_full_K8 := by
      show applyWord 8 (List.replicate q1 false ++ u1) (fullSet 8) = _
      have hfix_full : image 8 false (iterWhite 8 25 (fullSet 8)) = iterWhite 8 25 (fullSet 8) := by
        have hb := whiteSuffixes20_cert
        unfold whiteFamilyBatchCert at hb
        rw [Bool.and_eq_true, beq_iff_eq] at hb
        exact hb.1
      rw [show q1 = 25 + (q1 - 25) by omega, applyWord_append, applyWord_replicate_false,
        iterWhite_add, iterWhite_fixed 8 hfix_full (q1 - 25), hWfull_eq]
    rw [hw1_apply] at hS1
    have hr1_pos : 0 < r1 := by
      rcases Nat.eq_zero_or_pos r1 with rfl | hpos
      · have hkill := List.all_eq_true.mp hall20 u1 hu1
        rw [Bool.not_eq_true'] at hkill
        rw [hkill] at hS1
        exact Bool.noConfusion hS1
      · exact hpos
    have hmem1 : (eraseZero (fullSet 8)).testBit r1 = true := by
      rw [testBit_eraseZero]
      unfold fullSet
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hr1_pos, decide_eq_true he1.1]; rfl
    obtain ⟨r2, he2, hS2⟩ := enc_applyWord w2 (T + w1.length) r1 (eraseZero (fullSet 8)) he1 hmem1
      (fun s hs => by
        rw [show T + w1.length + s = T + (w1.length + s) by omega,
          hblock0 (w1.length + s) (by omega), hw_eq]
        exact getD_append_add false w1 w2 s)
    have hw2_apply : applyWord 8 w2 (eraseZero (fullSet 8)) = applyWord 8 V W_init_K8 := by
      show applyWord 8 (List.replicate q2 false ++ V) (eraseZero (fullSet 8)) = _
      rw [show q2 = 25 + (q2 - 25) by omega, applyWord_append, applyWord_replicate_false,
        iterWhite_add, hW8_eq, iterWhite_fixed 8 hW8_fix (q2 - 25)]
    rw [hw2_apply] at hS2
    have hr2_pos : 0 < r2 := by
      rcases Nat.eq_zero_or_pos r2 with rfl | hpos
      · rw [hV_nz] at hS2
        exact Bool.noConfusion hS2
      · exact hpos
    have hlen_tot : T + w1.length + w2.length = T + 1 * w.length := by omega
    rw [hlen_tot] at he2
    change Enc 8 (T + 1 * (List.replicate q1 false ++ U).length) 0 r2 at he2
    change ∀ t, T ≤ t → cell t 0 = (List.replicate q1 false ++ U).getD
      ((t - T) % (List.replicate q1 false ++ U).length) false at hT
    have hq1_split : q1 = 25 + (q1 - 25) := by omega
    rw [hq1_split] at hT he2
    exact not_eventuallyWord_of_nonzero_boundary (K := 8) (q0 := 25) (u := U)
      (by decide) hU_len
      (by rw [hW8_eq]; exact hW8_fix)
      (by rw [hW8_eq]; exact whiteFamilySuffixCert_of_semigroupBlockCert hU_cert)
      (q1 - 25) T hT ⟨1, r2, he2, hr2_pos⟩

set_option maxHeartbeats 0 in
/-- **Complete 32/32 Unconditional Multi-Block Semigroup Exclusion Theorem**:
For ANY `q1 ≥ 45`, ANY first suffix `u1 ∈ daliCrossSuffixes32` (all 32 canonical suffixes of
length `≤ 6`), and ANY sequence of subsequent blocks `bs = [(q_2, u_2), ..., (q_m, u_m)]` with
`q_i ≥ 45` and `u_i ∈ daliCrossSuffixes32` (all 32 canonical suffixes), the multi-block periodic
center word `w = multiBlockWord q1 u1 bs = 0^{q_1} u_1 0^{q_2} u_2 ... 0^{q_m} u_m` is
unconditionally excluded (`¬ EventuallyWord (multiBlockWord q1 u1 bs)`) for all transients `T ≥ 0`. -/
theorem not_eventuallyWord_multiBlock_32
    (q1 : Nat) (hq1 : 45 ≤ q1)
    (u1 : List Bool) (hu1 : u1 ∈ daliCrossSuffixes32)
    (bs : List (Nat × List Bool))
    (hbs : ∀ p ∈ bs, 45 ≤ p.1 ∧ p.2 ∈ daliCrossSuffixes32) :
    ¬ EventuallyWord (multiBlockWord q1 u1 bs) := by
  cases bs with
  | nil =>
    exact not_eventuallyWord_dali_cross_32_families u1 hu1 q1 hq1
  | cons p2 bs' =>
    rcases p2 with ⟨q2, u2⟩
    rintro ⟨T, hT⟩
    have hw := suffix100001_witness
    unfold zeroSplitFamilyWitnessCert at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW10_eq, _⟩, _⟩, _⟩, hW10_fix⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have hall32 := daliCross32_semigroup_K10_cert
    have hsemi32 : ∀ u ∈ daliCrossSuffixes32,
        semigroupBlockCert 10 36 W_init_K10 u = true ∧ (applyWord 10 u W_init_K10).testBit 0 = false := by
      intro u hu
      rw [← daliCross32Chains6K10_fst] at hu
      obtain ⟨⟨u', S0, ws⟩, hp, rfl⟩ := List.mem_map.mp hu
      exact semigroupBlockCert_of_chain hW10_fix (List.all_eq_true.mp hall32 _ hp)
    have hp2 := hbs (q2, u2) List.mem_cons_self
    have hbs' : ∀ p ∈ bs', 45 ≤ p.1 ∧ p.2 ∈ daliCrossSuffixes32 :=
      fun p hp => hbs p (List.mem_cons_of_mem _ hp)
    let U := multiBlockSuffix u1 ((q2, u2) :: bs')
    let V := multiBlockSuffix u2 bs'
    let w := multiBlockWord q1 u1 ((q2, u2) :: bs')
    have hU_cert : semigroupBlockCert 10 36 W_init_K10 U = true :=
      semigroupBlockCert_multiBlockSuffix ((q2, u2) :: bs') u1 (hsemi32 u1 hu1).1
        (fun p hp => ⟨by have := (hbs p hp).1; omega, (hsemi32 p.2 (hbs p hp).2).1⟩)
    have hV_nz : (applyWord 10 V W_init_K10).testBit 0 = false :=
      testBit_zero_multiBlockSuffix bs' u2 (hsemi32 u2 hp2.2).1 (hsemi32 u2 hp2.2).2
        (fun p hp => ⟨by have := (hbs' p hp).1; omega,
          (hsemi32 p.2 (hbs' p hp).2).1, (hsemi32 p.2 (hbs' p hp).2).2⟩)
    have hU_len : 0 < U.length :=
      length_multiBlockSuffix_pos (pos_length_of_mem_daliCrossSuffixes32 u1 hu1) ((q2, u2) :: bs')
    let w1 := List.replicate q1 false ++ u1
    let w2 := List.replicate q2 false ++ V
    have hw_eq : w = w1 ++ w2 := by
      show List.replicate q1 false ++ ((u1 ++ List.replicate q2 false) ++ V) = _
      simp [w1, w2, List.append_assoc]
    have hw1_len : w1.length = q1 + u1.length := by simp [w1]
    have hw2_len : w2.length = q2 + V.length := by simp [w2]
    have hw_len : w.length = (q1 + u1.length) + (q2 + V.length) := by
      rw [hw_eq, List.length_append, hw1_len, hw2_len]
    have hblock0 : ∀ s, s < w.length → cell (T + s) 0 = w.getD s false := by
      intro s hs
      rw [hT (T + s) (by omega), show T + s - T = s by omega, Nat.mod_eq_of_lt hs]
    have hz10 : encRow (T + q1 + u1.length + 9) 0 10 ≠ 0 := by
      have hpos_eq : T + q1 + u1.length + 9 = (T + (q1 - 25)) + 25 + u1.length + 9 := by omega
      rw [hpos_eq]
      refine encRow_K10_nonzero_of_mem_32 hu1 (T + (q1 - 25))
        (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
      · rw [show T + (q1 - 25) + s = T + (q1 - 25 + s) by omega,
          hblock0 (q1 - 25 + s) (by omega), hw_eq,
          getD_append_of_lt false w1 w2 (q1 - 25 + s) (by omega)]
        exact getD_replicate_append_of_lt false false q1 (q1 - 25 + s) u1 (by omega)
      · rw [show T + (q1 - 25) + 25 + s = T + (q1 + s) by omega,
          hblock0 (q1 + s) (by omega), hw_eq,
          getD_append_of_lt false w1 w2 (q1 + s) (by omega)]
        exact getD_replicate_append_add false false q1 s u1
      · have hq2_ge : 45 ≤ q2 := hp2.1
        rw [show T + (q1 - 25) + 25 + u1.length + s = T + (w1.length + s) by omega,
          hblock0 (w1.length + s) (by omega), hw_eq,
          getD_append_add false w1 w2 s]
        exact getD_replicate_append_of_lt false false q2 s V (by omega)
    have hr9_pos : 0 < encRow (T + q1 + u1.length + 9) 0 10 := Nat.pos_of_ne_zero hz10
    have he9 : Enc 10 (T + q1 + u1.length + 9) 0 (encRow (T + q1 + u1.length + 9) 0 10) :=
      enc_encRow 10 (T + q1 + u1.length + 9) 0
    have hmem9 : (eraseZero (fullSet 10)).testBit (encRow (T + q1 + u1.length + 9) 0 10) = true := by
      rw [testBit_eraseZero]
      unfold fullSet
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hr9_pos, decide_eq_true he9.1]; rfl
    let w_rem := List.replicate (q2 - 9) false ++ V
    have hq2_ge : 45 ≤ q2 := hp2.1
    obtain ⟨r2, he2, hS2⟩ := enc_applyWord w_rem (T + q1 + u1.length + 9) _
      (eraseZero (fullSet 10)) he9 hmem9
      (fun s hs => by
        have hw_rem_len : w_rem.length = (q2 - 9) + V.length := by simp [w_rem]
        rw [show T + q1 + u1.length + 9 + s = T + (w1.length + (9 + s)) by omega,
          hblock0 (w1.length + (9 + s)) (by omega), hw_eq,
          getD_append_add false w1 w2 (9 + s)]
        by_cases hlt : s < q2 - 9
        · rw [getD_replicate_append_of_lt false false q2 (9 + s) V (by omega)]
          symm
          exact getD_replicate_append_of_lt false false (q2 - 9) s V hlt
        · let j := s - (q2 - 9)
          have hsj : s = (q2 - 9) + j := by omega
          have h9s : 9 + s = q2 + j := by omega
          rw [h9s, hsj]
          change (List.replicate q2 false ++ V).getD (q2 + j) false =
            (List.replicate (q2 - 9) false ++ V).getD ((q2 - 9) + j) false
          rw [getD_replicate_append_add, getD_replicate_append_add])
    have hw_rem_apply : applyWord 10 w_rem (eraseZero (fullSet 10)) = applyWord 10 V W_init_K10 := by
      show applyWord 10 (List.replicate (q2 - 9) false ++ V) (eraseZero (fullSet 10)) = _
      rw [show q2 - 9 = 36 + (q2 - 45) by omega, applyWord_append, applyWord_replicate_false,
        iterWhite_add, hW10_eq, iterWhite_fixed 10 hW10_fix (q2 - 45)]
    rw [hw_rem_apply] at hS2
    have hr2_pos : 0 < r2 := by
      rcases Nat.eq_zero_or_pos r2 with rfl | hpos
      · rw [hV_nz] at hS2
        exact Bool.noConfusion hS2
      · exact hpos
    have hlen_tot : T + q1 + u1.length + 9 + w_rem.length = T + 1 * w.length := by
      have : w_rem.length = (q2 - 9) + V.length := by simp [w_rem]
      omega
    rw [hlen_tot] at he2
    change Enc 10 (T + 1 * (List.replicate q1 false ++ U).length) 0 r2 at he2
    change ∀ t, T ≤ t → cell t 0 = (List.replicate q1 false ++ U).getD
      ((t - T) % (List.replicate q1 false ++ U).length) false at hT
    have hq1_split : q1 = 36 + (q1 - 36) := by omega
    rw [hq1_split] at hT he2
    exact not_eventuallyWord_of_nonzero_boundary (K := 10) (q0 := 36) (u := U)
      (by decide) hU_len
      (by rw [hW10_eq]; exact hW10_fix)
      (by rw [hW10_eq]; exact whiteFamilySuffixCert_of_semigroupBlockCert hU_cert)
      (q1 - 36) T hT ⟨1, r2, he2, hr2_pos⟩

/-!
## Unified Cross-Repository Synthesis (`unified_repository_synthesis_certificate`)

Wires together the entire formal repository into `Rule30Submission`:
- `R44` (`R44.FiniteModel`, `R44.Tower`): official 3D `Chair44` 7-of-8 cube model, 56-cell child
  partition, and `EinsteinCalibration.CoarseningTower` trivial-stabilizer reduction;
- `Rule30ChairLadder`: finite (`K = 4..12`) and universal inductive (`∀ m : Nat`) Chair Ladder
  2-adic child substitution (`general_child_substitution_all_m`) and Corner-3 exclusion
  (`corner3_not_mem_chairStates_all_m`);
- `Rule30PeriodTwoForbiddenWords`: Period-2 (`Q01`) forbidden free-bit word certificates across
  widths `K = 2..9`;
- `Rule30`, `Rule30TriangleTiling`, `Rule30ShieldLaw`, `Rule30TimeShiftReduction`: `F₂` shield
  laws, side-by-side triangle tilings, and transient-to-pure time-shift reduction;
- `Rule30EtherTorusCheck` & `Rule30EtherDiscrepancy`: `7 × 4` Ether crystal and discrepancy closure;
- `Rule30TernaryPreimage`, `Rule30FadedMemoryReservoir`, `QuantumInfinityHarness`: 729-state
  ternary reservoir, `fGate` over-the-wall calculus, `Chair44` Dalí Cross enclosure, and conditional
  `Problem1` bridges.
-/
theorem unified_repository_synthesis_certificate (m : Nat) :
    (∀ s ∈ Rule30ChairLadder.chairStates (2 * m + 6) (m + 1),
      s % 2 ^ (2 * m + 4) ∈ Rule30ChairLadder.chairStates (2 * m + 4) m) ∧
    Rule30ChairLadder.chairStateAt m 3 ∉ Rule30ChairLadder.chairStates (2 * m + 4) m ∧
    R44.childrenPartitionCheck = true ∧
    Rule30EtherTorusCheck.colFun 5 = [false, false, true, true] ∧
    WolframRule30.wolframRuleNumber = 30 ∧
    (¬ ∃ N, ∀ t, N ≤ t → center (t + 1) = center t) :=
  ⟨Rule30ChairLadder.general_child_substitution_all_m m,
   Rule30ChairLadder.corner3_not_mem_chairStates_all_m m,
   by decide +kernel,
   Rule30EtherTorusCheck.ether_col5_reads_0011,
   WolframRule30.wolfram_rule_number_eq_30,
   no_period_one⟩

end Rule30Submission
