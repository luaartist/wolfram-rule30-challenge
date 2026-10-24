import Ruliology.CellularAutomata.Rule30StripCertificates

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoForbiddenWords

open Rule30Jen Rule30Prize Rule30MaskedJen Rule30StripCertificates

/-!
# Forbidden Free-Bit Words & Block Subshift Constraints for `Q01` (Period 2)

Under an alternating center column `cell (T + 2*k) 0 = true ∧ cell (T + 2*k + 1) 0 = false`,
define the free bits on column `-1` at the white center steps:
  `s_k = cell (T + 2*k + 1) (-1)`.
At every white center step `t = T + 2*k + 1`, `cell t 0 = false` and `cell (t + 1) 0 = true`,
so `left_of_white` forces:
  `cell t 1 = !cell t (-1) = !s_k`.

Using the width-`K` right-strip subset transfer operator `image K`, we define the 2-step
conditioned operator `stepFreeBit K b S`, which filters a subset mask `S` of width-`K` right-strip
states to those matching `cell t 1 = !b` (`r.testBit 0 = !b`) and advances through one white
center step (`image K false`) followed by one black center step (`image K true`).

We prove the general soundness theorem `not_freeWord_of_cert`: whenever
`freeWordForbiddenCert K bs = true` (`1 ≤ K`), no trajectory with an alternating center can realize
the free-bit word `bs` on column `-1`. We then certify the forbidden words at widths `K = 2..9`:
1. `00` at width `K = 2` (`4` states).
2. `11111` at width `K = 4` (`16` states, vs `2048` states in `Rule30ZeroBoundary.col1_five_check`).
3. `1011010` (`BA`) and `101101110` (`BC`) at width `K = 5` (`32` states).
4. `010110` (`AB`) and `1010101111` (`AAD`) at width `K = 6` (`64` states).
5. `ACA`, `ACB`, `ACC`, `BDA` at width `K = 7` (`128` states), forcing every `AC` block pair to
   continue as `ACD`.
6. `CDC`, `DCB`, `DCD`, `DDC` at width `K = 9` (`512` states).
-/

/-- Filter states `< n` in bitmask `S` whose bit `0` (`cell t 1`) equals `!b`. -/
def filterFreeBitAux (b : Bool) (S : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => filterFreeBitAux b S n |||
      (if S.testBit n && (n.testBit 0 == !b) then 1 <<< n else 0)

def filterFreeBit (K : Nat) (b : Bool) (S : Nat) : Nat :=
  filterFreeBitAux b S (2 ^ K)

theorem mem_filterFreeBitAux {b : Bool} {S r : Nat}
    (hS : S.testBit r = true) (hb : r.testBit 0 = !b) :
    ∀ n, r < n → (filterFreeBitAux b S n).testBit r = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [filterFreeBitAux, Nat.testBit_or]
    by_cases hrn : r < n
    · rw [mem_filterFreeBitAux hS hb n hrn]; rfl
    · have : r = n := by omega
      subst this
      have hc : (r.testBit 0 == !b) = true := beq_iff_eq.mpr hb
      rw [hS, hc, Bool.true_and]
      simp

/-- Two-step right-strip subset transition conditioned on free bit `s_k = b`:
filter `S` to states with `r.testBit 0 = !b`, then apply `image K false` (center = 0)
followed by `image K true` (center = 1). -/
def stepFreeBit (K : Nat) (b : Bool) (S : Nat) : Nat :=
  image K true (image K false (filterFreeBit K b S))

/-- Run a sequence of free bits `bs : List Bool` from subset mask `S` at width `K`. -/
def runFreeWord (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | b :: bs, S => runFreeWord K bs (stepFreeBit K b S)

/-- Certificate that a free-bit word `bs` is impossible at width `K` starting from `fullSet K`. -/
def freeWordForbiddenCert (K : Nat) (bs : List Bool) : Bool :=
  runFreeWord K bs (fullSet K) == 0

/-- At a white center step followed by a black center step, `cell t 1 = !cell t (-1)`. -/
theorem col1_eq_not_col_neg1 (t : Nat) (h0 : cell t 0 = false) (h1 : cell (t + 1) 0 = true) :
    cell t 1 = !cell t (-1) := by
  have e := left_of_white t 0 h0
  rw [show (0 : Int) - 1 = -1 by rfl, show (0 : Int) + 1 = 1 by rfl, h1] at e
  rw [e]
  cases cell t 1 <;> rfl

/-- Single 2-step soundness: if `Enc K t 0 r` holds with `S.testBit r = true`, `cell t 0 = false`,
`cell (t + 1) 0 = true`, and `cell t (-1) = b`, then the strip state at `t + 2` lies in
`stepFreeBit K b S`. -/
theorem enc_stepFreeBit {K : Nat} (hK : 1 ≤ K) {t r S : Nat} {b : Bool}
    (he : Enc K t 0 r) (hS : S.testBit r = true)
    (hc0 : cell t 0 = false) (hc1 : cell (t + 1) 0 = true)
    (hb : cell t (-1) = b) :
    ∃ r', Enc K (t + 2) 0 r' ∧ (stepFreeBit K b S).testBit r' = true := by
  have hbit0 : r.testBit 0 = !b := by
    rw [he.2 0 hK]
    show cell t 1 = !b
    rw [col1_eq_not_col_neg1 t hc0 hc1, hb]
  have hfilt : (filterFreeBit K b S).testBit r = true :=
    mem_filterFreeBitAux hS hbit0 (2 ^ K) he.1
  have hu : ∀ s, s < ([false, true] : List Bool).length →
      cell (t + s) 0 = ([false, true] : List Bool).getD s false := by
    intro s hs
    rcases s with _ | ⟨_ | s⟩
    · simpa using hc0
    · simpa using hc1
    · simp at hs; omega
  obtain ⟨r', he', hS'⟩ := enc_applyWord [false, true] t r (filterFreeBit K b S) he hfilt hu
  exact ⟨r', he', hS'⟩

/-- Multi-step soundness along any free-bit word `bs`. -/
theorem enc_runFreeWord {K : Nat} (hK : 1 ≤ K) :
    ∀ (bs : List Bool) (t r S : Nat),
      Enc K t 0 r → S.testBit r = true →
      (∀ k, k < bs.length →
        cell (t + 2 * k) 0 = false ∧
        cell (t + 2 * k + 1) 0 = true ∧
        cell (t + 2 * k) (-1) = bs.getD k false) →
      ∃ r', Enc K (t + 2 * bs.length) 0 r' ∧ (runFreeWord K bs S).testBit r' = true
  | [], t, r, S, he, hS, _ => ⟨r, he, hS⟩
  | b :: bs, t, r, S, he, hS, hsteps => by
    have h0 := hsteps 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at h0
    obtain ⟨r1, he1, hS1⟩ := enc_stepFreeBit hK he hS h0.1 h0.2.1 h0.2.2
    obtain ⟨r', he', hS'⟩ := enc_runFreeWord hK bs (t + 2) r1 (stepFreeBit K b S) he1 hS1
      (fun k hk => by
        have hk1 := hsteps (k + 1) (by simp; omega)
        rw [show t + 2 * (k + 1) = t + 2 + 2 * k by omega] at hk1
        simpa using hk1)
    rw [show t + 2 + 2 * bs.length = t + 2 * (b :: bs).length by simp; omega] at he'
    exact ⟨r', he', hS'⟩

/-- **General Soundness Theorem for Forbidden Free-Bit Words (`Q01`)**:
If `freeWordForbiddenCert K bs = true` (`1 ≤ K`), then at any time `t` where the center column
alternates `0, 1, ...` for `bs.length` pairs of steps, column `-1` at the white steps `t + 2*k`
cannot match `bs`. -/
theorem not_freeWord_of_cert {K : Nat} (hK : 1 ≤ K) {bs : List Bool}
    (hcert : freeWordForbiddenCert K bs = true) (t : Nat)
    (halt : ∀ k, k < bs.length → cell (t + 2 * k) 0 = false ∧ cell (t + 2 * k + 1) 0 = true) :
    ¬ (∀ k, k < bs.length → cell (t + 2 * k) (-1) = bs.getD k false) := by
  intro hfree
  have he0 : Enc K t 0 (encRow t 0 K) := enc_encRow K t 0
  have hmem0 : (fullSet K).testBit (encRow t 0 K) = true := by
    unfold fullSet
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true he0.1]
  obtain ⟨r', _, hS'⟩ := enc_runFreeWord hK bs t (encRow t 0 K) (fullSet K) he0 hmem0
    (fun k hk => ⟨(halt k hk).1, (halt k hk).2, hfree k hk⟩)
  unfold freeWordForbiddenCert at hcert
  rw [beq_iff_eq] at hcert
  rw [hcert, Nat.zero_testBit] at hS'
  exact Bool.noConfusion hS'

/-- Width `K = 2`: `00` is forbidden (`[false, false]`). -/
theorem forbidden_00_K2 :
    freeWordForbiddenCert 2 [false, false] = true := by
  decide +kernel

/-- Width `K = 4` (16 states): `11111` is forbidden (`[true, true, true, true, true]`). -/
theorem forbidden_11111_K4 :
    freeWordForbiddenCert 4 [true, true, true, true, true] = true := by
  decide +kernel

/-- Width `K = 5` (32 states): `1011010` (block transition `BA`) and `101101110` (block transition `BC`)
are forbidden. -/
theorem forbidden_BA_BC_K5 :
    freeWordForbiddenCert 5 [true, false, true, true, false, true, false] = true ∧
    freeWordForbiddenCert 5 [true, false, true, true, false, true, true, true, false] = true := by
  decide +kernel

/-- Width `K = 6` (64 states): `010110` (block transition `AB`) and `1010101111` (block `AAD`)
are forbidden. -/
theorem forbidden_AB_AAD_K6 :
    freeWordForbiddenCert 6 [false, true, false, true, true, false] = true ∧
    freeWordForbiddenCert 6 [true, false, true, false, true, false, true, true, true, true] = true := by
  decide +kernel

/-- Width `K = 7` (128 states): `1010111010` (`ACA`), `10101110110` (`ACB`), `101011101110` (`ACC`),
and `101101111010` (`BDA`) are all forbidden. Note that forbidding `ACA`, `ACB`, `ACC` forces
every `AC` block pair to be followed by `D` (`ACD`). -/
theorem forbidden_AC_BD_K7 :
    freeWordForbiddenCert 7 [true, false, true, false, true, true, true, false, true, false] = true ∧
    freeWordForbiddenCert 7 [true, false, true, false, true, true, true, false, true, true, false] = true ∧
    freeWordForbiddenCert 7 [true, false, true, false, true, true, true, false, true, true, true, false] = true ∧
    freeWordForbiddenCert 7 [true, false, true, true, false, true, true, true, true, false, true, false] = true := by
  decide +kernel

/-- Width `K = 9` (512 states): `CDC`, `DCB`, `DCD`, `DDC` are all forbidden. -/
theorem forbidden_CDC_DCB_DCD_DDC_K9 :
    freeWordForbiddenCert 9 [true, false, true, true, true, false, true, true, true, true, false, true, true, true, false] = true ∧
    freeWordForbiddenCert 9 [true, false, true, true, true, true, false, true, true, true, false, true, true, false] = true ∧
    freeWordForbiddenCert 9 [true, false, true, true, true, true, false, true, true, true, false, true, true, true, true] = true ∧
    freeWordForbiddenCert 9 [true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, false] = true := by
  decide +kernel

end Rule30PeriodTwoForbiddenWords
end Ruliology.CellularAutomata
