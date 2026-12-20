/-
  Log-concave errors, and normal errors: *What a Leader Can Lose under Approval*
  (`notes/strategy/strategic-information/loss-under-approval.md`, "The order of the ties" and Corollary 3)
  and *Self-Confirming Polls* (Proposition 3, with its strict half).

  `TiesFromErrors.lean` and `PivotLottery.lean` ask of the errors that the density over the distribution
  function does not increase, and take it as a hypothesis that the integrals exist and that every tie is
  possible. Here these are shown.

  * `four_point`: a log-concave density gives two inner points at least the product of two outer points
    with the same sum.
  * `shape`: so f/F does not increase (the fact cited from Bagnoli and Bergstrom), by writing F(t) as the
    integral of f(t − r) over r ≥ 0 and comparing under the integral. `shape_strict`: it decreases strictly
    if the inequality at the four points is strict.
  * `ties`, `tieProb_pos`: for a bounded, measurable and integrable density the integrals exist; if it is
    positive every tie is possible.
  * `tie_order_lt`, `tie_order_strict`: **the strict half of Proposition 3**: of two candidates the one
    with the larger tally ties a third strictly more often.
  * `normal_four`, `normal_shape`, `normal_ties`: normal errors satisfy all of this; and so
    `normal_loss_three`, `normal_loss`: Corollary 3 and the last clause of Proposition 4 for normal errors,
    with no assumption on the ties left.
-/
module

public import Mathlib
public import Alignment.TiesFromErrors

@[expose] public section

open Finset MeasureTheory ApprovalLoss TiesFromErrors ProbabilityTheory

namespace LogConcaveErrors

/-! ### Log-concave densities -/

/-- A log-concave function: non-negative, with f(ax + by) ≥ f(x)ᵃ f(y)ᵇ. -/
def LogConcave (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x y a b : ℝ, 0 < a → 0 < b → a + b = 1 → f x ^ a * f y ^ b ≤ f (a * x + b * y)

/-- The inner two of four points have at least the product of the outer two. -/
def Four (f : ℝ → ℝ) : Prop := ∀ s t r, s ≤ t → 0 ≤ r → f t * f (s - r) ≤ f s * f (t - r)

/-- The same, strictly. -/
def FourLt (f : ℝ → ℝ) : Prop := ∀ s t r, s < t → 0 < r → f t * f (s - r) < f s * f (t - r)

theorem four_point {f : ℝ → ℝ} (h : LogConcave f) : Four f := by
  intro s t r hst hr
  obtain ⟨h0, hc⟩ := h
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  rcases hr.eq_or_lt with rfl | hr
  · simp [mul_comm]
  have hd : 0 < t - s + r := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = r / (t - s + r) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (t - s) / (t - s + r) := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ div_pos hr hd
  have b0 : 0 < b := hb ▸ div_pos (by linarith) hd
  have hab : a + b = 1 := by rw [ha, hb, ← add_div, add_comm r, div_self hd.ne']
  have e1 : a * t + b * (s - r) = s := by rw [ha, hb]; field_simp; ring
  have e2 : b * t + a * (s - r) = t - r := by rw [ha, hb]; field_simp; ring
  have h1 := hc t (s - r) a b a0 b0 hab
  have h2 := hc t (s - r) b a b0 a0 (by linarith)
  rw [e1] at h1
  rw [e2] at h2
  have hp : ∀ x, f x ^ a * f x ^ b = f x := fun x => by
    rw [← Real.rpow_add_of_nonneg (h0 x) a0.le b0.le, hab, Real.rpow_one]
  calc f t * f (s - r) = (f t ^ a * f (s - r) ^ b) * (f t ^ b * f (s - r) ^ a) := by
        conv_lhs => rw [← hp t, ← hp (s - r)]
        ring
    _ ≤ f s * f (t - r) := mul_le_mul h1 h2
        (mul_nonneg (Real.rpow_nonneg (h0 _) _) (Real.rpow_nonneg (h0 _) _)) (h0 _)

/-- The distribution function. -/
noncomputable def cdf (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in Set.Iic t, f u

/-- The density below the level t, by the distance from t. -/
noncomputable def below (f : ℝ → ℝ) (t r : ℝ) : ℝ := (Set.Iic t).indicator f (t - r)

lemma cdf_eq (f : ℝ → ℝ) (t : ℝ) : cdf f t = ∫ r, below f t r := by
  unfold cdf below
  rw [integral_sub_left_eq_self (fun u => (Set.Iic t).indicator f u) volume t,
    integral_indicator measurableSet_Iic]

lemma below_int {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) : Integrable (below f t) :=
  (hf.indicator measurableSet_Iic).comp_sub_left t

lemma below_of {f : ℝ → ℝ} {t r : ℝ} (h : 0 ≤ r) : below f t r = f (t - r) :=
  Set.indicator_of_mem (by simp [h]) f

lemma below_neg {f : ℝ → ℝ} {t r : ℝ} (h : r < 0) : below f t r = 0 :=
  Set.indicator_of_notMem (by simp [h]) f

/-- **Log-concave densities have the shape asked for.** -/
theorem shape {f : ℝ → ℝ} (h : Four f) (hf : Integrable f) (hF : ∀ t, 0 < cdf f t) :
    Antitone fun t => f t / cdf f t := by
  intro s t hst
  change f t / cdf f t ≤ f s / cdf f s
  rw [div_le_div_iff₀ (hF t) (hF s), cdf_eq, cdf_eq, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((below_int hf s).const_mul _) ((below_int hf t).const_mul _) fun r => ?_
  dsimp only
  rcases le_or_gt 0 r with hr | hr
  · rw [below_of hr, below_of hr]; exact h s t r hst hr
  · rw [below_neg hr, below_neg hr, mul_zero, mul_zero]

theorem shape_strict {f : ℝ → ℝ} (h : FourLt f) (hf : Integrable f) (hF : ∀ t, 0 < cdf f t) :
    StrictAnti fun t => f t / cdf f t := by
  intro s t hst
  change f t / cdf f t < f s / cdf f s
  rw [div_lt_div_iff₀ (hF t) (hF s), cdf_eq, cdf_eq, ← integral_const_mul, ← integral_const_mul,
    ← sub_pos, ← integral_sub ((below_int hf t).const_mul _) ((below_int hf s).const_mul _)]
  have hpos : ∀ r, 0 < r → 0 < f s * below f t r - f t * below f s r := fun r hr => by
    rw [below_of hr.le, below_of hr.le]; exact sub_pos.2 (h s t r hst hr)
  refine (integral_pos_iff_support_of_nonneg (f := fun r => f s * below f t r - f t * below f s r)
    (fun r => ?_) (((below_int hf t).const_mul _).sub ((below_int hf s).const_mul _))).2 ?_
  swap
  · refine lt_of_lt_of_le ?_ (measure_mono (fun r (hr : r ∈ Set.Ioi (0 : ℝ)) => (hpos r hr).ne'))
    simp
  · rcases lt_trichotomy r 0 with hr | rfl | hr
    · simp [below_neg hr]
    · simp [below_of, mul_comm]
    · exact (hpos r hr).le

/-! ### The ties -/

/-- **The strict comparison of two ties with a third candidate**, whose errors have any positive
density g. -/
theorem tie_order_lt {f F g : ℝ → ℝ} (hF : ∀ t, 0 < F t) (hr : StrictAnti fun t => f t / F t)
    (hg : ∀ t, 0 < g t) {Ta Tb : ℝ} (hab : Tb < Ta)
    (i1 : Integrable fun t => g t * f (t - Tb) * F (t - Ta))
    (i2 : Integrable fun t => g t * f (t - Ta) * F (t - Tb)) :
    ∫ t, g t * f (t - Tb) * F (t - Ta) < ∫ t, g t * f (t - Ta) * F (t - Tb) := by
  have hpos : ∀ t, 0 < g t * f (t - Ta) * F (t - Tb) - g t * f (t - Tb) * F (t - Ta) := fun t => by
    have hlt : f (t - Tb) / F (t - Tb) < f (t - Ta) / F (t - Ta) := hr (by linarith)
    rw [div_lt_div_iff₀ (hF _) (hF _)] at hlt
    have := mul_lt_mul_of_pos_left hlt (hg t)
    linarith
  rw [← sub_pos, ← integral_sub i2 i1,
    integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) (i2.sub i1)]
  have : Function.support (fun t => g t * f (t - Ta) * F (t - Tb) - g t * f (t - Tb) * F (t - Ta)) =
      Set.univ := Set.eq_univ_of_forall fun t => (hpos t).ne'
  rw [this]
  simp

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma cdf_mono {f : ℝ → ℝ} (h0 : ∀ t, 0 ≤ f t) (hf : Integrable f) : Monotone (cdf f) := fun _ _ hst =>
  setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall h0)
    (ae_of_all _ fun _ hx => le_trans hx hst)

lemma cdf_le {f : ℝ → ℝ} (h0 : ∀ t, 0 ≤ f t) (hf : Integrable f) (t : ℝ) : cdf f t ≤ ∫ u, f u :=
  setIntegral_le_integral hf (Filter.Eventually.of_forall h0)

lemma cdf_pos {f : ℝ → ℝ} (h0 : ∀ t, 0 < f t) (hf : Integrable f) (t : ℝ) : 0 < cdf f t := by
  unfold cdf
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun t => (h0 t).le)
    hf.integrableOn]
  have : Function.support f = Set.univ := Set.eq_univ_of_forall fun t => (h0 t).ne'
  rw [this, Set.univ_inter]
  simp

/-- **The integrals exist**, for a bounded density that is log-concave. -/
theorem ties {f : ℝ → ℝ} (h4 : Four f) (h0 : ∀ t, 0 ≤ f t) (hm : Measurable f) (hf : Integrable f)
    {C : ℝ} (hC : ∀ t, f t ≤ C) (hF : ∀ t, 0 < cdf f t) (T : X → ℝ) : Ties f (cdf f) T where
  dens := h0
  dist := hF
  shape := shape h4 hf hF
  int x y _ := by
    have hmF : Measurable (cdf f) := (cdf_mono h0 hf).measurable
    refine Integrable.mono' ((hf.comp_sub_right (T x)).mul_const
      (C * (∫ u, f u) ^ #((univ.erase x).erase y))) ?_ (Filter.Eventually.of_forall fun t => ?_)
    · unfold tieAt
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · have hp : ∏ z ∈ (univ.erase x).erase y, cdf f (t - T z) ≤
          (∫ u, f u) ^ #((univ.erase x).erase y) := by
        rw [← prod_const]
        gcongr with z _
        · exact fun z _ => (hF _).le
        · exact cdf_le h0 hf _
      have hp0 : 0 ≤ ∏ z ∈ (univ.erase x).erase y, cdf f (t - T z) :=
        prod_nonneg fun z _ => (hF _).le
      have hn : 0 ≤ tieAt f (cdf f) T x y t := mul_nonneg (mul_nonneg (h0 _) (h0 _)) hp0
      rw [Real.norm_of_nonneg hn]
      unfold tieAt
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hC _) hp hp0 ((h0 0).trans (hC 0))) (h0 _)

/-- **Every tie is possible** if the density is positive. -/
theorem tieProb_pos {f F : ℝ → ℝ} {T : X → ℝ} (h : Ties f F T) (hf : ∀ t, 0 < f t) {x y : X}
    (hxy : x ≠ y) : 0 < tieProb f F T x y := by
  have hp : ∀ t, 0 < tieAt f F T x y t := fun t =>
    mul_pos (mul_pos (hf _) (hf _)) (prod_pos fun z _ => h.dist _)
  rw [tieProb, ite_eq_right hxy, integral_pos_iff_support_of_nonneg (fun t => (hp t).le) (h.int x y hxy)]
  have : Function.support (tieAt f F T x y) = Set.univ :=
    Set.eq_univ_of_forall fun t => (hp t).ne'
  rw [this]
  simp

/-- **The strict order of the ties**, for any number of candidates. -/
theorem tie_order_strict {f F : ℝ → ℝ} {T : X → ℝ} (h : Ties f F T) (hf : ∀ t, 0 < f t)
    (hs : StrictAnti fun t => f t / F t) {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z) (hT : T y < T x) :
    tieProb f F T y z < tieProb f F T x z := by
  have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ hT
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
  exact tie_order_lt h.dist hs (fun t => mul_pos (hf _) (prod_pos fun v _ => h.dist _)) hT i2 i1

/-! ### Normal errors -/

/-- The normal density with mean 0 and variance v. -/
noncomputable def normal (v : NNReal) : ℝ → ℝ := gaussianPDFReal 0 v

lemma normal_pos {v : NNReal} (hv : v ≠ 0) (t : ℝ) : 0 < normal v t := gaussianPDFReal_pos 0 v t hv

theorem normal_four {v : NNReal} (hv : v ≠ 0) : FourLt (normal v) := by
  intro s t r hst hr
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hc : 0 < (√(2 * Real.pi * v))⁻¹ := by positivity
  have e : ∀ x y, normal v x * normal v y =
      (√(2 * Real.pi * v))⁻¹ ^ 2 * Real.exp (-(x ^ 2 + y ^ 2) / (2 * v)) := fun x y => by
    simp only [normal, gaussianPDFReal, sub_zero]
    rw [mul_mul_mul_comm, ← Real.exp_add, ← sq]
    congr 2
    ring
  rw [e, e]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
  refine div_lt_div_of_pos_right ?_ (by positivity)
  nlinarith [mul_pos hr (sub_pos.2 hst)]

lemma four_of_lt {f : ℝ → ℝ} (h : FourLt f) : Four f := by
  intro s t r hst hr
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  rcases hr.eq_or_lt with rfl | hr
  · simp [mul_comm]
  · exact (h s t r hst hr).le

/-- **The normal density has the shape, strictly.** -/
theorem normal_shape {v : NNReal} (hv : v ≠ 0) :
    StrictAnti fun t => normal v t / cdf (normal v) t :=
  shape_strict (normal_four hv) (integrable_gaussianPDFReal 0 v)
    (cdf_pos (normal_pos hv) (integrable_gaussianPDFReal 0 v))

/-- **Normal errors satisfy every assumption on the ties.** -/
theorem normal_ties {v : NNReal} (hv : v ≠ 0) (T : X → ℝ) :
    Ties (normal v) (cdf (normal v)) T := by
  refine ties (four_of_lt (normal_four hv)) (fun t => (normal_pos hv t).le)
    (measurable_gaussianPDFReal 0 v) (integrable_gaussianPDFReal 0 v)
    (C := (√(2 * Real.pi * v))⁻¹) (fun t => ?_)
    (cdf_pos (normal_pos hv) (integrable_gaussianPDFReal 0 v)) T
  simp only [normal, gaussianPDFReal]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- **Corollary 3 for normal errors**: at a poll that confirms itself the leader of three candidates loses at
most 3/4, and at most 1/2 against a candidate who is not last. -/
theorem normal_loss_three {v : NNReal} (hv : v ≠ 0) {I : Type*} [Fintype I] {w : I → ℝ}
    {u : I → Fin 3 → ℝ} {app : I → Fin 3 → Bool} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    (hr : ∀ i, Reply (tieProb (normal v) (cdf (normal v)) (tally w app)) (u i) (app i))
    (hlead : ∀ x, tally w app x ≤ tally w app 0) :
    ∑ i, w i * (u i 1 - u i 0) ≤ 3 / 4 ∧
      (tally w app 2 ≤ tally w app 1 → ∑ i, w i * (u i 1 - u i 0) ≤ 1 / 2) :=
  loss_three (normal_ties hv _) (fun _ _ h => tieProb_pos (normal_ties hv _) (normal_pos hv) h) hw hw1
    h0 h1 hr hlead

/-- **The bound for m candidates for normal errors**, at a poll that confirms itself. -/
theorem normal_loss {v : NNReal} (hv : v ≠ 0) {I : Type*} [Fintype I] {w : I → ℝ}
    {u : I → X → ℝ} {app : I → X → Bool} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    (hr : ∀ i, Reply (tieProb (normal v) (cdf (normal v)) (tally w app)) (u i) (app i))
    (hm : 3 ≤ Fintype.card X) {a b : X} (hab : a ≠ b) (hlead : ∀ x, tally w app x ≤ tally w app a) :
    ∑ i, w i * (u i b - u i a) ≤ 1 - 1 / ((Fintype.card X : ℝ) - 1) ^ 2 :=
  loss_self_confirming (normal_ties hv _) (fun _ _ h => tieProb_pos (normal_ties hv _)
    (normal_pos hv) h) hw hw1 h0 h1 hr hm hab hlead

end LogConcaveErrors
