import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30StripCertificates
import Rule30ShieldLaw

/-!
# Time-shift reduction: a transient is a wider PURE start

If the center column becomes the word `w` from time `T` on (transient `T`)
for a finitely supported start of width `w0`, then the row at time `T` is
finitely supported with width `W = w0 + T`, and re-starting the evolution
there is PURELY periodic from step 0. The Zone-4 transient case reduces
completely to the `T = 0` pure-periodic survival bound at width `W = w0 + T`:
any `T_surv <= W + C(pattern)` bound for pure starts kills every transient
at once. For the prize single-cell start (`cell`), `w0 = 0`, so the re-based
witness has width exactly `W = T`.
-/

namespace Ruliology.CellularAutomata
namespace Rule30TimeShiftReduction

open Rule30Jen Rule30StripCertificates

/-! ### Evolution from an arbitrary row -/

/-- Rule 30 evolved from an arbitrary initial row `R`. -/
def evolveRow (R : Int -> Bool) : Nat -> Int -> Bool
  | 0, p => R p
  | t + 1, p => rule (evolveRow R t (p - 1)) (evolveRow R t p) (evolveRow R t (p + 1))

/-- The single-cell evolution `cell` is `evolveRow` from the single-cell row. -/
theorem cell_eq_evolveRow : forall (t : Nat) (p : Int),
    cell t p = evolveRow (fun q => decide (q = 0)) t p
  | 0, p => rfl
  | t + 1, p => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
       = rule (evolveRow (fun q => decide (q = 0)) t (p - 1))
         (evolveRow (fun q => decide (q = 0)) t p)
         (evolveRow (fun q => decide (q = 0)) t (p + 1))
    rw [cell_eq_evolveRow t (p - 1), cell_eq_evolveRow t p,
      cell_eq_evolveRow t (p + 1)]

/-! ### Semiflow: re-starting the evolution at time `T` -/

/-- The evolution from `R` for `T + t` steps equals the evolution from the
`T`-th row for `t` steps (time-translation invariance). -/
theorem evolveRow_semi (R : Int -> Bool) : forall (T t : Nat) (p : Int),
    evolveRow R (T + t) p = evolveRow (evolveRow R T) t p
  | T, 0, p => rfl
  | T, t + 1, p => by
    rw [Nat.add_succ]
    show rule (evolveRow R (T + t) (p - 1)) (evolveRow R (T + t) p)
        (evolveRow R (T + t) (p + 1))
      = rule (evolveRow (evolveRow R T) t (p - 1)) (evolveRow (evolveRow R T) t p)
        (evolveRow (evolveRow R T) t (p + 1))
    rw [evolveRow_semi R T t (p - 1), evolveRow_semi R T t p,
      evolveRow_semi R T t (p + 1)]

/-! ### Light cone: the support grows one cell per step -/

/-- A start white outside `[-w0, w0]` is white outside `[-(w0+t), w0+t]`
at every time `t`. -/
theorem evolveRow_supp {R : Int -> Bool} {w0 : Nat}
    (hsupp : forall p, (p < -(w0 : Int) ∨ (w0 : Int) < p) -> R p = false) :
    forall (t : Nat) (p : Int),
      (p < -((w0 + t : Nat) : Int) ∨ ((w0 + t : Nat) : Int) < p) ->
      evolveRow R t p = false
  | 0, p, hp => by
    rw [Nat.add_zero] at hp
    exact hsupp p hp
  | t + 1, p, hp => by
    have hc : ((w0 + (t + 1) : Nat) : Int) = ((w0 + t : Nat) : Int) + 1 := by
      push_cast; omega
    rw [hc] at hp
    show rule (evolveRow R t (p - 1)) (evolveRow R t p) (evolveRow R t (p + 1)) = false
    have h1 : (p - 1 < -((w0 + t : Nat) : Int) ∨ ((w0 + t : Nat) : Int) < p - 1) := by
      rcases hp with hp | hp
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have h2 : (p < -((w0 + t : Nat) : Int) ∨ ((w0 + t : Nat) : Int) < p) := by
      rcases hp with hp | hp
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have h3 : (p + 1 < -((w0 + t : Nat) : Int) ∨ ((w0 + t : Nat) : Int) < p + 1) := by
      rcases hp with hp | hp
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [evolveRow_supp hsupp t (p - 1) h1, evolveRow_supp hsupp t p h2,
      evolveRow_supp hsupp t (p + 1) h3]
    rfl

/-! ### The reduction -/

/-- The center column of `R` is `w`-periodic from step 0 (PURE). -/
def PureWord (R : Int -> Bool) (w : List Bool) : Prop :=
  forall t : Nat, evolveRow R t 0 = w.getD (t % w.length) false

/-- The center column of `R` is `w`-periodic from time `T` on (transient `T`). -/
def TransWord (R : Int -> Bool) (w : List Bool) (T : Nat) : Prop :=
  forall t : Nat, T <= t -> evolveRow R t 0 = w.getD ((t - T) % w.length) false

/-- **The time-shift reduction (core).** A transient-`T` word for `R` is exactly
a PURE word for the re-based start `evolveRow R T`. -/
theorem transWord_iff_pureWord {R : Int -> Bool} {w : List Bool} {T : Nat} :
    TransWord R w T <-> PureWord (evolveRow R T) w := by
  apply Iff.intro
  · intro h t
    have hsem := evolveRow_semi R T t 0
    have hcore := h (T + t) (by omega)
    rw [hsem, show (T + t - T) % w.length = t % w.length by
      rw [Nat.add_sub_cancel_left]] at hcore
    exact hcore
  · intro h t ht
    have hte : T + (t - T) = t := by omega
    have hsem : evolveRow R t 0 = evolveRow (evolveRow R T) (t - T) 0 :=
      calc evolveRow R t 0 = evolveRow R (T + (t - T)) 0 := by rw [hte]
        _ = evolveRow (evolveRow R T) (t - T) 0 := evolveRow_semi R T (t - T) 0
    rw [hsem, h (t - T)]

/-- **Zone-4 reduction, packaged.** Every transient-`T` witness on a start of
width `w0` becomes a PURE witness on a start of width `w0 + T`: the light
cone pays for the transient. A pure-start bound `W + C` kills all transients. -/
theorem zone4_trans_reduces {R : Int -> Bool} {w : List Bool} {w0 T : Nat}
    (hsupp : forall p, (p < -(w0 : Int) ∨ (w0 : Int) < p) -> R p = false)
    (htrans : TransWord R w T) :
    PureWord (evolveRow R T) w ∧
    (forall p, (p < -((w0 + T : Nat) : Int) ∨ ((w0 + T : Nat) : Int) < p) ->
      (evolveRow R T) p = false) :=
  And.intro (Iff.mp transWord_iff_pureWord htrans) (evolveRow_supp hsupp T)

/-! ### Bridge to the prize statement `EventuallyWord` -/

/-- Right-side light cone for the single-cell start. -/
theorem cell_eq_false_of_gt : forall (t : Nat) (p : Int), (t : Int) < p -> cell t p = false
  | 0, p, hp => by
    have hne : p ≠ 0 := by omega
    simp [cell, hne]
  | t + 1, p, hp => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [cell_eq_false_of_gt t (p - 1) (by omega), cell_eq_false_of_gt t p (by omega),
      cell_eq_false_of_gt t (p + 1) (by omega)]
    rfl

/-- The `T`-th row of the single-cell evolution is supported in `[-T, T]`. -/
theorem cell_row_supp (T : Nat) (p : Int)
    (hp : p < -((T : Nat) : Int) ∨ ((T : Nat) : Int) < p) : cell T p = false := by
  rcases hp with hp | hp
  · exact cell_eq_false_of_lt T p hp
  · exact cell_eq_false_of_gt T p hp

/-- **The prize reduction.** `EventuallyWord w` (some transient `T`) holds iff
the re-based row `fun p => cell T p` (finitely supported, width `T`) has a
purely `w`-periodic center column from step 0. Zone 4 is therefore 100%
reduced to the `T = 0` pure-periodic bound at width `W = T`. -/
theorem eventuallyWord_iff_pure_row (w : List Bool) :
    EventuallyWord w <-> (Exists (fun T : Nat => PureWord (fun p => cell T p) w)) := by
  apply Iff.intro
  · intro h
    obtain ⟨T, hT⟩ := h
    refine ⟨T, fun t => ?_⟩
    have hfun : (evolveRow (fun q => decide (q = 0)) T) = (fun p => cell T p) :=
      funext fun p => (cell_eq_evolveRow T p).symm
    have hsem := evolveRow_semi (fun q => decide (q = 0)) T t 0
    rw [hfun] at hsem
    have hcore := hT (T + t) (by omega)
    rw [cell_eq_evolveRow (T + t) 0, hsem, show (T + t - T) % w.length = t % w.length by
      rw [Nat.add_sub_cancel_left]] at hcore
    exact hcore
  · intro h
    obtain ⟨T, hT⟩ := h
    refine ⟨T, fun t ht => ?_⟩
    have hfun : (evolveRow (fun q => decide (q = 0)) T) = (fun p => cell T p) :=
      funext fun p => (cell_eq_evolveRow T p).symm
    have hte : T + (t - T) = t := by omega
    have hsem : evolveRow (fun q => decide (q = 0)) t 0
        = evolveRow (fun p => cell T p) (t - T) 0 :=
      calc evolveRow (fun q => decide (q = 0)) t 0
          = evolveRow (fun q => decide (q = 0)) (T + (t - T)) 0 := by rw [hte]
        _ = evolveRow (evolveRow (fun q => decide (q = 0)) T) (t - T) 0 :=
            evolveRow_semi _ T (t - T) 0
        _ = evolveRow (fun p => cell T p) (t - T) 0 := by rw [hfun]
    rw [cell_eq_evolveRow t 0, hsem, hT (t - T)]

end Rule30TimeShiftReduction
end Ruliology.CellularAutomata