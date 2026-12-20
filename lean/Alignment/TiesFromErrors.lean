module

public import Mathlib
public import Alignment.ApprovalLoss
public import Information.PivotLottery

@[expose] public section

/-!
# The order of the ties, from errors of one shape

*What a Leader Can Lose under Approval* (`notes/strategy/strategic-information/loss-under-approval.md`):
Corollary 3, "The order of the ties" and the last clause of Proposition 4. `ApprovalLoss.lean` has the
bounds for given ties, `PivotLottery.tie_order` the comparison of two integrals; here the ties are
those of the beliefs.

The tally of `x` is believed to be `T x` plus an error with the density `f` and the distribution
function `F`, the same for all candidates and independent between them. The weight of a tie of `x` and
`y` on top is then (`tieProb`) the integral over the level `t` of
`f (t - T x) * f (t - T y) * ∏ F (t - T z)`, the product over all others. The shape is restricted as in
the note: `f / F` does not increase. That the integrals exist (`Ties`) is a hypothesis, and so is that
every tie is possible.

* `tie_order_all`: if `T y ≤ T x`, then `y` ties any third candidate at most as often as `x` does,
  for any number of candidates.
* `loss_errors` (Proposition 4, last clause): if the replies keep the order of the poll against `b`,
  the leader loses at most `1 - 1 / (m - 1) ^ 2`; `loss_self_confirming` is the case in which the
  tallies of the replies are the poll.
* `loss_three` (Corollary 3): with three candidates the leader loses at most `3 / 4`, and at most
  `1 / 2` against a candidate who is not last.
* `gumbel_shape`, `gumbel_product` (Section 3, "When the tallies are separated"): double exponential
  errors of scale `σ` have this shape, and the tie of `x` and `y` is `exp ((T x + T y) / σ)` times a
  number that is the same for all pairs.

That log-concave densities have this shape, and normal errors, for which nothing remains to be assumed, are
in `LogConcaveErrors.lean`.
-/

namespace TiesFromErrors

open Finset MeasureTheory ApprovalLoss

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The chance density that `x` and `y` are tied on top at the level `t`. -/
def tieAt (f F : ℝ → ℝ) (T : X → ℝ) (x y : X) (t : ℝ) : ℝ :=
  f (t - T x) * f (t - T y) * ∏ z ∈ (univ.erase x).erase y, F (t - T z)

/-- The weight of a tie of `x` and `y` on top. -/
noncomputable def tieProb (f F : ℝ → ℝ) (T : X → ℝ) (x y : X) : ℝ :=
  if x = y then 0 else ∫ t, tieAt f F T x y t

/-- The shape of the errors, and that the integrals exist. -/
structure Ties (f F : ℝ → ℝ) (T : X → ℝ) : Prop where
  dens : ∀ t, 0 ≤ f t
  dist : ∀ t, 0 < F t
  shape : Antitone fun t => f t / F t
  int : ∀ x y, x ≠ y → Integrable (tieAt f F T x y)

lemma tieAt_comm (f F : ℝ → ℝ) (T : X → ℝ) (x y : X) (t : ℝ) :
    tieAt f F T x y t = tieAt f F T y x t := by
  unfold tieAt
  rw [erase_right_comm, mul_comm (f (t - T x))]

lemma tieProb_comm (f F : ℝ → ℝ) (T : X → ℝ) (x y : X) :
    tieProb f F T x y = tieProb f F T y x := by
  simp only [tieProb, eq_comm (a := x), tieAt_comm f F T x y]

lemma tieProb_self (f F : ℝ → ℝ) (T : X → ℝ) (x : X) : tieProb f F T x x = 0 := by
  simp [tieProb]

lemma tieProb_nonneg {f F : ℝ → ℝ} {T : X → ℝ} (h : Ties f F T) (x y : X) :
    0 ≤ tieProb f F T x y := by
  unfold tieProb
  split_ifs
  · exact le_rfl
  · exact integral_nonneg fun t => mul_nonneg (mul_nonneg (h.dens _) (h.dens _))
      (prod_nonneg fun z _ => (h.dist _).le)

/-- Both ties with `z` in the form of `PivotLottery.tie_order`. -/
lemma tieAt_split (f F : ℝ → ℝ) (T : X → ℝ) {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (t : ℝ) :
    tieAt f F T x z t = (f (t - T z) * ∏ v ∈ ((univ.erase x).erase y).erase z, F (t - T v))
      * f (t - T x) * F (t - T y) := by
  have hy : y ∈ (univ.erase x).erase z := by simp [hxy.symm, hyz]
  unfold tieAt
  rw [← mul_prod_erase _ _ hy, erase_right_comm (a := z) (b := y)]
  ring

/-- **The order of the ties**, for any number of candidates. -/
theorem tie_order_all {f F : ℝ → ℝ} {T : X → ℝ} (h : Ties f F T) {x y z : X} (hxz : x ≠ z)
    (hyz : y ≠ z) (hT : T y ≤ T x) : tieProb f F T y z ≤ tieProb f F T x z := by
  by_cases hxy : x = y
  · rw [hxy]
  have e1 : tieAt f F T x z = fun t =>
      (f (t - T z) * ∏ v ∈ ((univ.erase x).erase y).erase z, F (t - T v))
        * f (t - T x) * F (t - T y) := funext fun t => tieAt_split f F T hxy hyz t
  have e2 : tieAt f F T y z = fun t =>
      (f (t - T z) * ∏ v ∈ ((univ.erase x).erase y).erase z, F (t - T v))
        * f (t - T y) * F (t - T x) := funext fun t => by
    rw [tieAt_split f F T (Ne.symm hxy) hxz t, erase_right_comm (a := y) (b := x)]
  have i1 := h.int x z hxz
  have i2 := h.int y z hyz
  rw [tieProb, tieProb, ite_eq_right hyz, ite_eq_right hxz]
  rw [e1] at i1 ⊢
  rw [e2] at i2 ⊢
  exact PivotLottery.tie_order h.dist h.shape (fun t => mul_nonneg (h.dens _)
    (prod_nonneg fun v _ => (h.dist _).le)) hT i2 i1

section Loss

variable {I : Type*} [Fintype I] {w : I → ℝ} {u : I → X → ℝ} {app : I → X → Bool}

/-- **Proposition 4, the last clause.** The voters reply to beliefs about the poll `T` with errors of
one shape. If `a` leads the poll, and every candidate that is not behind `b` in the poll gets at least
the tally of `b`, then `a` loses at most `1 - 1 / (m - 1) ^ 2` against `b`. -/
theorem loss_errors {f F : ℝ → ℝ} {T : X → ℝ} (h : Ties f F T)
    (hpos : ∀ x y, x ≠ y → 0 < tieProb f F T x y) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    (hr : ∀ i, Reply (tieProb f F T) (u i) (app i)) (hm : 3 ≤ Fintype.card X) {a b : X}
    (hab : a ≠ b) (hlead : ∀ x, T x ≤ T a)
    (hkeep : ∀ s, s ≠ b → T b ≤ T s → tally w app b ≤ tally w app s) :
    ∑ i, w i * (u i b - u i a) ≤ 1 - 1 / ((Fintype.card X : ℝ) - 1) ^ 2 := by
  refine loss_ordered (S := {s | s ≠ b ∧ T b ≤ T s}) (tieProb_nonneg h) (tieProb_self f F T) hw hw1
    h0 h1 hr (by simp [hab, hlead b]) (by simp) hm (hpos b a hab.symm) (fun z => ?_) (fun s hs => ?_)
    (fun s hs d hd hdb => ?_) fun s hs => ?_
  · by_cases hz : z = b
    · rw [hz, tieProb_self]; exact (hpos b a hab.symm).le
    · rw [tieProb_comm f F T b z, tieProb_comm f F T b a]
      exact tie_order_all h hab hz (hlead z)
  · exact hpos s b (by simpa using (mem_filter.1 hs).2.1)
  · have hs' := (mem_filter.1 hs).2
    have hd' : T d < T b := by
      by_contra hcon
      exact hd (by simp [hdb, not_lt.1 hcon])
    have hds : d ≠ s := fun e => by rw [e] at hd'; linarith [hs'.2]
    rw [tieProb_comm f F T s d, tieProb_comm f F T s b]
    exact tie_order_all h hs'.1.symm hds hd'.le
  · have hs' := (mem_filter.1 hs).2
    exact hkeep s hs'.1 hs'.2

/-- A poll that confirms itself: the tallies of the replies are the poll. -/
theorem loss_self_confirming {f F : ℝ → ℝ} (h : Ties f F (tally w app))
    (hpos : ∀ x y, x ≠ y → 0 < tieProb f F (tally w app) x y) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    (hr : ∀ i, Reply (tieProb f F (tally w app)) (u i) (app i)) (hm : 3 ≤ Fintype.card X) {a b : X}
    (hab : a ≠ b) (hlead : ∀ x, tally w app x ≤ tally w app a) :
    ∑ i, w i * (u i b - u i a) ≤ 1 - 1 / ((Fintype.card X : ℝ) - 1) ^ 2 :=
  loss_errors h hpos hw hw1 h0 h1 hr hm hab hlead fun _ _ hs => hs

end Loss

/-- **Corollary 3.** Three candidates and a poll that confirms itself, led by `0`. The leader loses at
most `3 / 4` against `1`, and at most `1 / 2` if `2` is not ahead of `1`. The names `1` and `2` stand
for the two others in either order. -/
theorem loss_three {I : Type*} [Fintype I] {w : I → ℝ} {u : I → Fin 3 → ℝ} {app : I → Fin 3 → Bool}
    {f F : ℝ → ℝ} (h : Ties f F (tally w app))
    (hpos : ∀ x y, x ≠ y → 0 < tieProb f F (tally w app) x y) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    (hr : ∀ i, Reply (tieProb f F (tally w app)) (u i) (app i))
    (hlead : ∀ x, tally w app x ≤ tally w app 0) :
    ∑ i, w i * (u i 1 - u i 0) ≤ 3 / 4 ∧
      (tally w app 2 ≤ tally w app 1 → ∑ i, w i * (u i 1 - u i 0) ≤ 1 / 2) := by
  constructor
  · have := loss_self_confirming h hpos hw hw1 h0 h1 hr (by simp) (a := 0) (b := 1) (by decide) hlead
    norm_num at this
    linarith
  · intro h21
    set P := tieProb f F (tally w app) with hP
    have hs : ∀ x y, P x y = P y x := tieProb_comm f F _
    have h00 : ∀ x, P x x = 0 := tieProb_self f F _
    have o1 : P 2 0 ≤ P 1 0 := tie_order_all h (by decide) (by decide) h21
    have o2 : P 2 1 ≤ P 0 1 := tie_order_all h (by decide) (by decide) (hlead 2)
    have k1 : 1 / 2 * ∑ z, P 0 z ≤ P 0 1 := by
      rw [Fin.sum_univ_three, h00, hs 0 2]; rw [hs 1 0] at o1; linarith
    have k2 : 1 / 2 * ∑ z, P 1 z ≤ P 0 1 := by
      rw [Fin.sum_univ_three, h00, hs 1 2, hs 1 0]; linarith
    have := loss_second hpos hs hw hw1 h00 h0 h1 hr (κ := 1 / 2) (by norm_num) k1 k2 (hlead 1)
    norm_num at this
    linarith

/-! ### Double exponential errors -/

/-- The distribution function of double exponential (Gumbel) errors of scale `σ`. -/
noncomputable def gF (σ : ℝ) (t : ℝ) : ℝ := Real.exp (-Real.exp (-(t / σ)))

/-- Their density. -/
noncomputable def gf (σ : ℝ) (t : ℝ) : ℝ := gF σ t * (Real.exp (-(t / σ)) / σ)

/-- `gf` is the derivative of `gF`. -/
theorem gumbel_deriv (σ t : ℝ) : HasDerivAt (gF σ) (gf σ t) t := by
  have h1 : HasDerivAt (fun x => -(x / σ)) (-(1 / σ)) t := ((hasDerivAt_id t).div_const σ).neg
  have h2 : HasDerivAt (fun x => -Real.exp (-(x / σ)))
      (-(Real.exp (-(t / σ)) * -(1 / σ))) t := h1.exp.neg
  have h3 : HasDerivAt (fun x => Real.exp (-Real.exp (-(x / σ))))
      (Real.exp (-Real.exp (-(t / σ))) * -(Real.exp (-(t / σ)) * -(1 / σ))) t := h2.exp
  refine h3.congr_deriv ?_
  simp only [gf, gF]
  ring

/-- Double exponential errors have the shape that the order of the ties asks for. -/
theorem gumbel_shape {σ : ℝ} (hσ : 0 < σ) :
    (∀ t, 0 ≤ gf σ t) ∧ (∀ t, 0 < gF σ t) ∧ Antitone fun t => gf σ t / gF σ t := by
  have hF : ∀ t, 0 < gF σ t := fun t => Real.exp_pos _
  refine ⟨fun t => mul_nonneg (hF t).le (by positivity), hF, fun s t hst => ?_⟩
  have e : ∀ t, gf σ t / gF σ t = Real.exp (-(t / σ)) / σ := fun t => by
    rw [gf, mul_div_cancel_left₀ _ (hF t).ne']
  simp only [e]
  have : s / σ ≤ t / σ := div_le_div_of_nonneg_right hst hσ.le
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hσ.le

/-- **The product form of the ties.** The ties of double exponential errors are products: the beliefs
have a pivot lottery, with weights proportional to `exp (T x / σ)`. -/
theorem gumbel_product (σ : ℝ) (T : X → ℝ) {x y : X} (hxy : x ≠ y) :
    tieProb (gf σ) (gF σ) T x y = Real.exp (T x / σ) * Real.exp (T y / σ) *
      ∫ t, (Real.exp (-(t / σ)) / σ) ^ 2 * ∏ z, gF σ (t - T z) := by
  rw [tieProb, ite_eq_right hxy, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hy : y ∈ univ.erase x := by simp [hxy.symm]
  have e : ∀ s : ℝ, Real.exp (-((t - s) / σ)) = Real.exp (s / σ) * Real.exp (-(t / σ)) := fun s => by
    rw [← Real.exp_add]; congr 1; ring
  simp only [tieAt, gf, e]
  rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase _ _ hy]
  ring

end TiesFromErrors
