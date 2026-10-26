import Ruliology.CellularAutomata.Rule30Jen
import Rule30TriangleTiling

/-!
# The F2 Shield Law: general-depth forcing under a run of ones

Generalizes the depth-2/3/4 hand cases of `Rule30.lean` to ALL depths.

**The law.** If the driver column has ones at `t, t+1, ..., t+k-1` (a run of
`k` ones), then the left cone diagonal satisfies, for every `1 <= k' <= k`:

    cell (t, i - k') = cell (t + k', i) XOR (k' mod 2)

clone at even depth, negate at odd depth - an affine F2 law tying the left
cone's past to the driver's future. Proof: induction on depth; the step uses
that the two adjacent cone cells have opposite parities, so their OR is
always true (the parity syzygy), reducing the depth-(k+1) cell to the
depth-k chain with one extra negation.

**Condrey corollary.** For an all-ones driver (period 1), the wall (finite
seed: zeros beyond depth w) forces `cell (t, i - (w+1)) = false` and the law
gives `cell (t, i - (w+1)) = not s`, `cell (t, i - (w+2)) = s` where
`s = decide ((w+1) is odd)`; the wall at w+1 pins `s = true`, so the wall at
w+2 demands `true = false` - collision at `T <= w + 2`, Condrey's bound.
-/

namespace Rule30ShieldLaw

open Ruliology.CellularAutomata.Rule30Jen

theorem sideways_left_inversion (p q r : Bool) :
    xor (rule p q r) (q || r) = p := by
  cases p <;> cases q <;> cases r <;> rfl

/-- One-mask forcing at the config level (via `cell_left` from `Rule30Jen`). -/
theorem cell_mask_one_left (t : Nat) (i : Int)
    (hq : cell t i = true) :
    cell t (i - 1) = xor (cell (t + 1) i) true := by
  rw [cell_left t i, hq]
  have h_or : (true || cell t (i + 1)) = true := rfl
  rw [h_or]

theorem xor_true_def (b : Bool) : xor true b = !b := by cases b <;> rfl
theorem xor_right_true (D b : Bool) : xor (xor D b) true = xor D (!b) := by
  cases D <;> cases b <;> rfl
theorem bool_or_not (b : Bool) : (b || !b) = true := by cases b <;> rfl
theorem bool_not_or (b : Bool) : (!b || b) = true := by cases b <;> rfl

def off (i : Int) (k : Nat) : Int := i - (k : Int)

theorem off_succ (i : Int) (k : Nat) : off i (k + 1) = (off i k) - 1 := by
  show i - ((k + 1 : Nat) : Int) = (i - (k : Nat) : Int) - 1
  omega

theorem off_zero (i : Int) : off i 0 = i := by
  show i - ((0 : Nat) : Int) = i
  omega

theorem off_pred (i : Int) (k : Nat) (hk : 1 <= k) :
    off i (k - 1) = (off i k) + 1 := by
  show i - ((k - 1 : Nat) : Int) = (i - (k : Nat) : Int) + 1
  omega

theorem parity_succ (k : Nat) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]
    have h1 : (k + 1) % 2 = 1 := by omega
    rw [h1]; rfl
  · rw [h]
    have h0 : (k + 1) % 2 = 0 := by omega
    rw [h0]; rfl

/-- **The F2 Shield Law.** Under a run of `L` ones in the driver column
(`cell (t + m) i = true` for `m < L`), the left cone diagonal is the
affine F2 image of the driver's future: for every `1 <= k <= L`,
`cell (t, i - k) = cell (t + k, i) XOR (k mod 2)`. -/
theorem run_shield_all : forall (L : Nat), forall (j : Nat), 1 <= j -> j <= L ->
    forall (t : Nat) (i : Int), (forall m, m < j -> cell (t + m) i = true) ->
      forall d : Nat, 1 <= d -> d <= j ->
        cell t (off i d) = xor (cell (t + d) i) (decide (d % 2 = 1)) := by
  intro L j
  induction j with
  | zero => intro h1; exact absurd h1 (by omega)
  | succ j ih =>
    intro h1 hL t i hrun d hd1 hdL
    have hjLle : j <= L := by omega
    rcases Nat.lt_or_ge d (j + 1) with hdlt | hdeq
    · -- d < j + 1: d <= j, covered by the IH
      have hj1le : 1 <= j := by omega
      exact ih hj1le hjLle t i (fun m hm => hrun m (by omega)) d hd1 (by omega)
    · -- d = j + 1: the new top depth, via depths j (t), j (t+1), j-1 (t)
      have hd : d = j + 1 := by omega
      subst hd
      rcases Nat.lt_or_ge j 1 with hj0 | hjpos
      · -- j = 0: depth 1 (base)
        have hjz : j = 0 := by omega
        subst hjz
        show cell t (i - 1) = xor (cell (t + 1) i) (decide (1 % 2 = 1))
        rw [cell_mask_one_left t i (hrun 0 (by omega))]
        rfl
      · -- j >= 1: depth j + 1 via depths j (t), j (t+1), j-1 (t)
        have hj1le : 1 <= j := hjpos
        have hrun_t : forall m, m < j -> cell (t + m) i = true :=
          fun m hm => hrun m (by omega)
        have hrun_t1 : forall m, m < j -> cell (t + 1 + m) i = true :=
          fun m hm => by
            rw [show t + 1 + m = t + (m + 1) from by omega]
            exact hrun (m + 1) (by omega)
        have ihA := ih hjpos hjLle t i hrun_t j hj1le (by omega)
        have ihB := ih hjpos hjLle (t + 1) i hrun_t1 j hj1le (by omega)
        rw [show t + 1 + j = t + (j + 1) from by omega] at ihB
        have hDj : cell (t + j) i = true := hrun j (by omega)
        rw [hDj, xor_true_def] at ihA
        have hpar : decide (j % 2 = 1) = !decide ((j - 1) % 2 = 1) := by
          have hj2 : j = (j - 1) + 1 := by omega
          rw [hj2]
          exact parity_succ (j - 1)
        have hor : (cell t (off i j) || cell t (off i (j - 1))) = true := by
          rw [ihA]
          have hsecond : cell t (off i (j - 1)) =
              xor (cell (t + (j - 1)) i) (decide ((j - 1) % 2 = 1)) := by
            rcases Nat.lt_or_ge (j - 1) 1 with hj1 | hj2
            · -- j - 1 = 0, i.e. j = 1: depth 0 trivial
              have hj1z : j - 1 = 0 := by omega
              have hs0 : decide (0 % 2 = 1) = false := by decide
              rw [hj1z, hs0, off_zero, Nat.add_zero, Bool.xor_false]
            · -- j - 1 >= 1: the IH at depth j - 1
              have ihC := ih hj1le hjLle t i hrun_t (j - 1) hj2 (by omega)
              have hDjm1 : cell (t + (j - 1)) i = true := hrun (j - 1) (by omega)
              rw [hDjm1, xor_true_def] at ihC
              rw [hDjm1, xor_true_def]
              exact ihC
          rw [hsecond, hrun (j - 1) (by omega), xor_true_def, <- hpar]
          exact bool_not_or _
        have hstep := cell_left t (off i j)
        rw [<- off_succ, <- off_pred i j hjpos] at hstep
        rw [hstep, ihB, hor, xor_right_true, parity_succ j]

/-- Raw-coordinate form. -/
theorem run_shield (t : Nat) (i : Int) (L k : Nat) (hk1 : 1 <= k) (hkL : k <= L)
    (hrun : forall m, m < L -> cell (t + m) i = true) :
    cell t (i - (k : Int)) = xor (cell (t + k) i) (decide (k % 2 = 1)) :=
  run_shield_all L k hk1 hkL t i (fun m hm => hrun m (by omega)) k hk1 (Nat.le_refl k)

/-! ### Condrey corollary: the collision at the wall -/

/-- **Condrey collision.** An all-ones driver (period 1) cannot coexist with
a zero wall: if `cell (t, i - (w+1)) = false` and `cell (t, i - (w+2)) =
false` (the finite-seed wall), the shield law forces the wall cells to be
`not s` and `s` with `s = decide ((w+1) is odd)` - contradiction at
`T <= w + 2`. -/
theorem condrey_collision (t : Nat) (i : Int) (w : Nat)
    (hrun : forall j, cell (t + j) i = true)
    (hf1 : cell t (i - ((w + 1 : Nat) : Int)) = false)
    (hf2 : cell t (i - ((w + 2 : Nat) : Int)) = false) : False := by
  have h1 := run_shield t i (w + 2) (w + 1) (by omega) (by omega)
    (fun j _ => hrun j)
  have h2 := run_shield t i (w + 2) (w + 2) (by omega) (by omega)
    (fun j _ => hrun j)
  rw [hrun (w + 1), xor_true_def] at h1
  rw [hrun (w + 2), show (w + 2) = (w + 1) + 1 from by omega,
    parity_succ (w + 1), xor_true_def] at h2
  rw [hf1] at h1
  rw [hf2] at h2
  cases hs : decide ((w + 1) % 2 = 1) <;> rw [hs] at h1 h2 <;> revert h1 h2 <;> decide


/-! ### Self-collision: a long run of ones at the center column destroys itself -/

theorem xor_right_false (b : Bool) : xor b false = b := by
  cases b <;> rfl

/-- **Even-offset collision (the mechanism, isolated).** Any EVEN offset `k`
with `t < k <= L` kills a run of ones at the center column: the shield law
clones the driver value to the wall cell (even depth = clone), the wall is
white, so the driver's own future value must be white - contradicting the
run. -/
theorem even_offset_collision (t L k : Nat)
    (hrun : forall m, m <= L -> cell (t + m) 0 = true)
    (hke : k % 2 = 0) (hrange : t < k) (hkL : k <= L) : False := by
  have hrun' : forall m, m < L -> cell (t + m) 0 = true :=
    fun m hm => hrun m (by omega)
  have hshield := run_shield t 0 L k (by omega) hkL hrun'
  have hwall : cell t (0 - ((k : Nat) : Int)) = false :=
    cell_eq_false_of_lt t _ (by omega)
  have hfuture : cell (t + k) 0 = true := hrun k hkL
  have hdec : decide (k % 2 = 1) = false := by
    rw [hke]
    rfl
  rw [hshield, hdec, xor_right_false] at hwall
  rw [hfuture] at hwall
  exact absurd hwall (by decide)

/-- **Self-collision (the first kit payoff).** In the single-cell Rule 30
evolution, the center column cannot hold a run of ones longer than `t + 1`
starting at time `t`: among the two offsets just past the left light-cone
wall (`t+1` and `t+2`, of which exactly one is even and both are in range),
the even one clones the driver value to the white wall - contradiction.
This is the shield law eating its own tail: the forcing that high-density
drivers exert on the left cone reflects back onto the driver through the
light-cone wall. -/
theorem center_ones_run_bound (t L : Nat) (_hL : 1 <= L)
    (hrun : forall m, m <= L -> cell (t + m) 0 = true)
    (hbig : t + 2 <= L) : False := by
  rcases Nat.mod_two_eq_zero_or_one t with htp | htp
  · exact even_offset_collision t L (t + 2) hrun (by omega) (by omega) hbig
  · exact even_offset_collision t L (t + 1) hrun (by omega) (by omega) (by omega)

/-! ### The 2-phase fiber step: window + shield strobing

Period-1 (Condrey) dies because an all-ones center column keeps the shield
UP at every step. A word with 0s (`01`, `001`, `0011`) strobes between two
phases: during 0-phases the inversion is LINEAR (the right neighbor passes
into the left cone as an F2 variable); during 1-phases the shield slams
shut. The fiber lemmas pin the left neighbor column for one full period of
the word; the strobes iterate them under the pure periodic hypothesis. -/

/-- **The linear window (0-phase).** When the center cell is white, the
inversion turns purely linear: the left neighbor is the XOR of the center
column's next value and the RIGHT neighbor - the right half-plane leaks
into the left cone. -/
theorem cell_pass_zero_left (t : Nat) (i : Int) (hz : cell t i = false) :
    cell t (i - 1) = xor (cell (t + 1) i) (cell t (i + 1)) := by
  rw [cell_left t i, hz]
  have h_or : (false || cell t (i + 1)) = cell t (i + 1) := by
    cases cell t (i + 1) <;> rfl
  rw [h_or]

theorem xor_false_left (b : Bool) : xor false b = b := by cases b <;> rfl

/-- **Period-2 (01) fiber, one period.** With `01` on the center column at
`t, t+1, t+2` (window, shield, window-next), the left neighbor column `-1`
is: BLACK (constant) at the shield phase, and the NOT of the right neighbor
at the window phase. -/
theorem fiber_01 (t : Nat)
    (h0 : cell t 0 = false) (h1 : cell (t + 1) 0 = true)
    (h2 : cell (t + 2) 0 = false) :
    cell (t + 1) (-1 : Int) = true ∧
    cell t (-1 : Int) = !(cell t 1) := by
  have hpW1 : ((0 : Int) - (1 : Int)) = (-1 : Int) := by omega
  have hpW1' : ((0 : Int) + (1 : Int)) = (1 : Int) := by omega
  have hpS1 : ((0 : Int) - ((1 : Nat) : Int)) = (-1 : Int) := by omega
  refine ⟨?_, ?_⟩
  · have hrun : forall m, m < 1 -> cell (t + 1 + m) 0 = true := by
      intro m hm
      have hm0 : m = 0 := by omega
      rw [hm0]
      exact h1
    have hshield := run_shield (t + 1) 0 1 1 (by omega) (by omega) hrun
    rw [hpS1] at hshield
    rw [hshield, show (t + 1 + 1) = t + 2 from by omega, h2]
    rfl
  · have hwin := cell_pass_zero_left t 0 h0
    rw [hpW1, hpW1'] at hwin
    rw [hwin, h1, xor_true_def]

/-- **Period-2 (01) strobe (iterated fiber).** If the center column is the
pure word `01` from time `t` on, then the left neighbor column is BLACK at
every shield phase and the negated copy of the right neighbor at every
window phase: the fiber couples column `-1` to column `1`. If additionally
column `1` is eventually periodic, then so is column `-1` - and then the
center column and column `-1` are TWO eventually periodic columns, which
Jen's theorem forbids. -/
theorem strobe_01 (t : Nat)
    (hpat : forall k, cell (t + 2 * k) 0 = false ∧ cell (t + 2 * k + 1) 0 = true) :
    forall k, cell (t + 2 * k + 1) (-1 : Int) = true ∧
      cell (t + 2 * k) (-1 : Int) = !(cell (t + 2 * k) 1) := by
  intro k
  obtain ⟨ha, hb⟩ := hpat k
  obtain ⟨hc, _⟩ := hpat (k + 1)
  have h2' : cell (t + 2 * k + 2) 0 = false := by
    rw [show t + 2 * k + 2 = t + 2 * (k + 1) from by omega]
    exact hc
  exact fiber_01 (t + 2 * k) ha hb h2'

/-- **Period-4 (0011) fiber, one period.** With `0011` on the center column
at `t, ..., t+4`, the left cone is pinned: the two window phases give a
pure copy and a negated copy of the right neighbor (column `1`), and the
two-step shield pins depth 1 to WHITE at `t+2` and BLACK at `t+3`, with
depth 2 WHITE at `t+2`. -/
theorem fiber_0011 (t : Nat)
    (h0 : cell t 0 = false) (h1 : cell (t + 1) 0 = false)
    (h2 : cell (t + 2) 0 = true) (h3 : cell (t + 3) 0 = true)
    (h4 : cell (t + 4) 0 = false) :
    cell t (-1 : Int) = cell t 1 ∧
    cell (t + 1) (-1 : Int) = !(cell (t + 1) 1) ∧
    cell (t + 2) (-1 : Int) = false ∧
    cell (t + 2) (-2 : Int) = false ∧
    cell (t + 3) (-1 : Int) = true := by
  have hpW1 : ((0 : Int) - (1 : Int)) = (-1 : Int) := by omega
  have hpW1' : ((0 : Int) + (1 : Int)) = (1 : Int) := by omega
  have hpS1 : ((0 : Int) - ((1 : Nat) : Int)) = (-1 : Int) := by omega
  have hpS2 : ((0 : Int) - ((2 : Nat) : Int)) = (-2 : Int) := by omega
  have hrun2 : forall m, m < 2 -> cell (t + 2 + m) 0 = true := by
    intro m hm
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with h | h
    · rw [h]; exact h2
    · rw [h]; exact h3
  have hrun1 : forall m, m < 1 -> cell (t + 3 + m) 0 = true := by
    intro m hm
    have hm0 : m = 0 := by omega
    rw [hm0]
    exact h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hwin := cell_pass_zero_left t 0 h0
    rw [hpW1, hpW1'] at hwin
    rw [hwin, h1, xor_false_left]
  · have hwin := cell_pass_zero_left (t + 1) 0 h1
    rw [hpW1, hpW1'] at hwin
    rw [hwin, h2, xor_true_def]
  · have hshield := run_shield (t + 2) 0 2 1 (by omega) (by omega) hrun2
    rw [hpS1] at hshield
    rw [hshield, show (t + 2 + 1) = t + 3 from by omega, h3]
    rfl
  · have hshield := run_shield (t + 2) 0 2 2 (by omega) (by omega) hrun2
    rw [hpS2] at hshield
    rw [hshield, show (t + 2 + 2) = t + 4 from by omega, h4]
    rfl
  · have hshield := run_shield (t + 3) 0 1 1 (by omega) (by omega) hrun1
    rw [hpS1] at hshield
    rw [hshield, show (t + 3 + 1) = t + 4 from by omega, h4]
    rfl

/-- **Period-4 (0011) strobe (iterated fiber).** If the center column is
the pure word `0011` from time `t` on, then at every period the left
neighbor column reads `[copy, !copy, false, true]` at depth 1, and depth 2
is WHITE during the shield phase: the 2-phase strobing pins a full
period-4 left-cone block per period, coupling column `-1` to column `1`
through the windows while pinning the shield depths absolutely. -/
theorem strobe_0011 (t : Nat)
    (hpat : forall k, cell (t + 4 * k) 0 = false ∧ cell (t + 4 * k + 1) 0 = false ∧
      cell (t + 4 * k + 2) 0 = true ∧ cell (t + 4 * k + 3) 0 = true) :
    forall k, cell (t + 4 * k) (-1 : Int) = cell (t + 4 * k) 1 ∧
      cell (t + 4 * k + 1) (-1 : Int) = !(cell (t + 4 * k + 1) 1) ∧
      cell (t + 4 * k + 2) (-1 : Int) = false ∧
      cell (t + 4 * k + 2) (-2 : Int) = false ∧
      cell (t + 4 * k + 3) (-1 : Int) = true := by
  intro k
  obtain ⟨ha, hb, hc, hd⟩ := hpat k
  obtain ⟨he, _, _, _⟩ := hpat (k + 1)
  have h4' : cell (t + 4 * k + 4) 0 = false := by
    rw [show t + 4 * k + 4 = t + 4 * (k + 1) from by omega]
    exact he
  exact fiber_0011 (t + 4 * k) ha hb hc hd h4'

end Rule30ShieldLaw
