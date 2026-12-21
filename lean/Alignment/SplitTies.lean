/-
  *What a Leader Can Lose under Approval* (`notes/strategy/strategic-information/loss-under-approval.md`), Section 4,
  "When the second lies above the middle" and "The Condorcet winner can lose the lead": three candidates c, r, x
  (`Fin 3`), normal errors of one variance v for all tallies, and the ties `SeparatedPolls.P`, as v tends to zero.

  * `conv_cdf`: a normal density of variance `v₁` around `a` integrated against the normal distribution function of
    variance `v₂` at `t - b` is the normal distribution function of variance `v₁ + v₂` at `a - b` (from Mathlib's
    convolution of Gaussian measures).
  * `mills_upper`, `mills_lower`: the two bounds of Mills's ratio, `φ(y) w / y · (1 - w / y²) ≤ ∫_y^∞ φ ≤ φ(y) w / y`
    for the normal density φ of variance w, the lower one where `3 w² ≤ y⁴`.
  * `tie_three`: **the tie of two of three candidates in closed form**. The two densities make a normal density around
    their middle, and the tie is a constant times the chance that a normal error of variance `3v/2` exceeds the
    distance of the third above that middle. `tie_bounds`: with Mills's ratio, the two-sided bound.
  * `split_limit`: **the deciding step.** If each of c and r lies above the middle between the other and x, the ties
    of x with c and with r are in the ratio `(T c - ℓ) : (T r - ℓ)` in the limit, `ℓ` the mean of the three tallies.
    The Gaussian factors of the two ties are equal (the sum of squares about the meeting of the three is symmetric in c
    and r), and the factors left by Mills's ratio are the inverse distances of the third from the middles.
    `share_limit`: the share of the ties of x that are with c tends to `κ = (2T_c − T_r − T_x)/(T_c + T_r − 2T_x)`.
  * `pair_limit`: if x is behind both, the ties of c and of r are nearly all with each other (from `dominate`).
  * The example (`wE`, `uE`, `T₀`, `T₁`, `T₂`): camps of 0.55, 0.30 and 0.15 with the utilities (1, 0, 0.9),
    (0, 1, 0.2) and (0.5, 1, 0) for (c, r, x); c beats r and x (`condorcet`). `first_reply`: at the poll
    (0.55, 0.45, 0.30) of the leader rule the ties of x split 7 : 1, and for all small variances every best reply
    gives (0.55, 0.45, 0.85), so x leads. `cycle`: by `one_step` at the two separated polls that follow, **every play of
    best replies from that poll runs through (0.55, 0.45, 0.85), (0.70, 0.45, 0.30) and back, with period three**.
    `totals`: the total utilities are 0.625 for c and 0.555 for x.

  Differences from the note: the limit needs only that each of c and r lies above the middle between the other and x
  (`T c + T x < 2 T r` and `T r + T x < 2 T c`); the order `T c > T r` is used only for `κ > 1/2`, which is not stated
  here. The note's proof concentrates the integral near the meeting of the three and applies Mills's ratio there; here
  the integral over the level is done exactly first (`tie_three`), and Mills's ratio is applied once, to a single
  normal tail. "A tie of c and r is likelier than either by a factor that grows without bound" is checked as
  `pair_limit`, which needs x behind both c and r.

  Not here: the play with replies to the mean of all polls, and the claim on intensities at the end of the paragraph.
-/
module

public import Mathlib
public import Alignment.SeparatedPolls

@[expose] public section

open Finset MeasureTheory ApprovalLoss TiesFromErrors LogConcaveErrors SeparatedPolls Filter Topology
open ProbabilityTheory

namespace SplitTies

/-! ### A normal density against a normal distribution function -/

lemma gauss_Ici {μ : ℝ} {v : NNReal} (hv : v ≠ 0) (b : ℝ) :
    gaussianReal μ v (Set.Ici b) = ENNReal.ofReal (cdf (normal v) (μ - b)) := by
  have e : gaussianReal μ v = (gaussianReal 0 v).map (μ - ·) := by
    rw [gaussianReal_map_const_sub, sub_zero]
  rw [e, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have : (μ - ·) ⁻¹' Set.Ici b = Set.Iic (μ - b) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  rw [this, gaussianReal_apply_eq_integral _ hv]
  rfl

lemma cdf_nonneg {v : NNReal} (hv : v ≠ 0) (t : ℝ) : 0 ≤ cdf (normal v) t :=
  (cdf_pos (normal_pos hv) (integrable_gaussianPDFReal 0 v) t).le

lemma cdf_measurable {v : NNReal} (hv : v ≠ 0) : Measurable (cdf (normal v)) :=
  (cdf_mono (fun t => (normal_pos hv t).le) (integrable_gaussianPDFReal 0 v)).measurable

/-- The chance that a normal error of variance `v₁` around `a` exceeds `b` plus an independent normal error of
variance `v₂`. -/
theorem conv_cdf {v₁ v₂ : NNReal} (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0) (a b : ℝ) :
    ∫ t, gaussianPDFReal a v₁ t * cdf (normal v₂) (t - b) = cdf (normal (v₁ + v₂)) (a - b) := by
  have h12 : v₁ + v₂ ≠ 0 := fun h => h1 (add_eq_zero.1 h).1
  have key : (gaussianReal a v₁ ∗ gaussianReal 0 v₂) (Set.Ici b) =
      ∫⁻ x, gaussianReal 0 v₂ ((x + ·) ⁻¹' Set.Ici b) ∂gaussianReal a v₁ := by
    rw [← lintegral_indicator_one measurableSet_Ici,
      Measure.lintegral_conv (measurable_one.indicator measurableSet_Ici)]
    congr 1; funext x
    rw [← lintegral_indicator_one (measurableSet_Ici.preimage (by fun_prop))]
    rfl
  rw [gaussianReal_conv_gaussianReal, add_zero, gauss_Ici h12] at key
  have inner : ∀ x, gaussianReal 0 v₂ ((x + ·) ⁻¹' Set.Ici b) = ENNReal.ofReal (cdf (normal v₂) (x - b)) :=
    fun x => by
      rw [← Measure.map_apply (by fun_prop) measurableSet_Ici, gaussianReal_map_const_add, zero_add, gauss_Ici h2]
  simp only [inner] at key
  have hint : Integrable (fun x => cdf (normal v₂) (x - b)) (gaussianReal a v₁) := by
    refine Integrable.of_bound (C := 1) ((cdf_measurable h2).comp (measurable_id.sub_const b)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg h2 _)]
    exact F_le h2 _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => cdf_nonneg h2 _),
    ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg h12 _) (integral_nonneg fun x => cdf_nonneg h2 _),
    integral_gaussianReal_eq_integral_smul h1] at key
  simpa using key.symm

/-! ### The tail of a normal distribution (Mills's ratio) -/

section Mills

variable {w : NNReal} (hw : w ≠ 0)

lemma tail_eq (y : ℝ) : cdf (normal w) (-y) = ∫ s in Set.Ioi y, normal w s := by
  have h3 := integral_comp_neg_Iic (-y) (normal w)
  have h4 : (fun x => normal w (-x)) = normal w := funext fun x => by rw [normal_eq, normal_eq, neg_sq]
  rw [neg_neg] at h3
  simp only [congrFun h4] at h3
  exact h3

lemma normal_deriv (s : ℝ) : HasDerivAt (normal w) (normal w s * (-s / w)) s := by
  have e : normal w = fun s => (√(2 * Real.pi * w))⁻¹ * Real.exp (-s ^ 2 / (2 * w)) := funext (normal_eq w)
  rw [e]
  have h : HasDerivAt (fun s : ℝ => -s ^ 2 / (2 * (w : ℝ))) (-(2 * s) / (2 * w)) s := by
    have := ((hasDerivAt_pow 2 s).neg).div_const (2 * (w : ℝ))
    simpa using this
  convert (h.exp).const_mul (√(2 * Real.pi * w))⁻¹ using 1
  by_cases hw : (w : ℝ) = 0
  · simp [hw]
  · field_simp

lemma normal_tendsto : Tendsto (normal w) atTop (𝓝 0) := by
  have e : normal w = fun s => (√(2 * Real.pi * w))⁻¹ * Real.exp (-s ^ 2 / (2 * w)) := funext (normal_eq w)
  rw [e]
  by_cases hw : (w : ℝ) = 0
  · simp [hw]
  have w0 : (0 : ℝ) < w := lt_of_le_of_ne w.2 (Ne.symm hw)
  have h : Tendsto (fun s : ℝ => -s ^ 2 / (2 * (w : ℝ))) atTop atBot := by
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const (by positivity : (0 : ℝ) < 2 * w)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun s => ?_
    simp [neg_div]
  simpa using (Real.tendsto_exp_atBot.comp h).const_mul (√(2 * Real.pi * w))⁻¹

include hw in
/-- **The upper bound of Mills's ratio.** -/
theorem mills_upper {y : ℝ} (hy : 0 < y) : ∫ s in Set.Ioi y, normal w s ≤ normal w y * (w / y) := by
  set g : ℝ → ℝ := fun s => -(normal w s * (w / s))
  set g' : ℝ → ℝ := fun s => normal w s * (1 + w / s ^ 2)
  have hd : ∀ s ∈ Set.Ici y, HasDerivAt g (g' s) s := fun s hs => by
    have s0 : s ≠ 0 := (hy.trans_le hs).ne'
    have := ((normal_deriv (w := w) s).mul ((hasDerivAt_inv s0).const_mul (w : ℝ))).neg
    convert this using 1
    · funext s; simp [g, div_eq_mul_inv]
    · simp only [g']; field_simp; ring
  have hpos : ∀ s ∈ Set.Ioi y, 0 ≤ g' s := fun s _ => mul_nonneg (normal_pos hw s).le (by positivity)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (w : ℝ) / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa [g] using ((normal_tendsto (w := w)).mul h1).neg
  have I := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
  have Ii := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have le : ∫ s in Set.Ioi y, normal w s ≤ ∫ s in Set.Ioi y, g' s :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 w).integrableOn Ii measurableSet_Ioi fun s hs => by
      simp only [g']
      have : 0 ≤ w / s ^ 2 := by positivity
      nlinarith [normal_pos hw s]
  rw [I] at le
  simpa [g] using le

include hw in
/-- **The lower bound of Mills's ratio**, where the tail is short against the width. -/
theorem mills_lower {y : ℝ} (hy : 0 < y) (hwy : 3 * (w : ℝ) ^ 2 ≤ y ^ 4) :
    normal w y * (w / y) * (1 - w / y ^ 2) ≤ ∫ s in Set.Ioi y, normal w s := by
  set g : ℝ → ℝ := fun s => -(normal w s * (w * s⁻¹ - w ^ 2 * (s ^ 3)⁻¹))
  set g' : ℝ → ℝ := fun s => normal w s * (1 - 3 * w ^ 2 / s ^ 4)
  have hd : ∀ s ∈ Set.Ici y, HasDerivAt g (g' s) s := fun s hs => by
    have s0 : s ≠ 0 := (hy.trans_le hs).ne'
    have h3 : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-(3 * s ^ 2) / (s ^ 3) ^ 2) s := by
      have := (hasDerivAt_pow 3 s).inv (pow_ne_zero 3 s0)
      convert this using 1
    have := ((normal_deriv (w := w) s).mul (((hasDerivAt_inv s0).const_mul (w : ℝ)).sub
      (h3.const_mul ((w : ℝ) ^ 2)))).neg
    convert this using 1
    simp only [g', Pi.sub_apply]; field_simp; ring
  have hpos : ∀ s ∈ Set.Ioi y, 0 ≤ g' s := fun s hs => by
    have s0 : 0 < s := hy.trans hs
    have : y ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hy.le (le_of_lt hs) 4
    have : 3 * (w : ℝ) ^ 2 / s ^ 4 ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact mul_nonneg (normal_pos hw s).le (by linarith)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (w : ℝ) * s⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (w : ℝ)
    have h2 : Tendsto (fun s : ℝ => (w : ℝ) ^ 2 * (s ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 3 ≠ 0))).const_mul
        ((w : ℝ) ^ 2)
    simpa [g] using ((normal_tendsto (w := w)).mul (h1.sub h2)).neg
  have I := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
  have Ii := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have le : ∫ s in Set.Ioi y, g' s ≤ ∫ s in Set.Ioi y, normal w s :=
    setIntegral_mono_on Ii (integrable_gaussianPDFReal 0 w).integrableOn measurableSet_Ioi fun s hs => by
      simp only [g']
      have : 0 ≤ 3 * (w : ℝ) ^ 2 / s ^ 4 := by positivity
      nlinarith [normal_pos hw s]
  rw [I] at le
  have e : (0 : ℝ) - g y = normal w y * (w / y) * (1 - w / y ^ 2) := by
    simp only [g]; field_simp; ring
  linarith

end Mills

/-! ### The ties of three candidates in closed form -/

/-- The factor of a tie of `a` and `b` that comes from their two densities. -/
noncomputable def K (v : NNReal) (T : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  (√(2 * Real.pi * v))⁻¹ ^ 2 * Real.exp (-(T a - T b) ^ 2 / (4 * v))

lemma K_pos (v : NNReal) (T : Fin 3 → ℝ) (a b : Fin 3) (hv : v ≠ 0) : 0 < K v T a b := by
  have : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  unfold K; positivity

lemma erase_three {a b z : Fin 3} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) : (univ.erase a).erase b = {z} := by
  fin_cases a <;> fin_cases b <;> fin_cases z <;> simp_all <;> decide

/-- **The tie of two of three candidates**, with the third below: their two densities make a normal density around
their middle, and the third falls below it with the chance that a normal error of variance `3v/2` exceeds the
distance of the third from that middle. -/
theorem tie_three {v : NNReal} (hv : v ≠ 0) (T : Fin 3 → ℝ) {a b z : Fin 3} (hab : a ≠ b) (haz : a ≠ z)
    (hbz : b ≠ z) : P v T a b = K v T a b * √(Real.pi * v) * cdf (normal (v / 2 + v)) ((T a + T b) / 2 - T z) := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hv2 : v / 2 ≠ 0 := by simpa using hv
  have e : ∀ t, tieAt (normal v) (cdf (normal v)) T a b t =
      K v T a b * √(Real.pi * v) * (gaussianPDFReal ((T a + T b) / 2) (v / 2) t * cdf (normal v) (t - T z)) := by
    intro t
    rw [tieAt, erase_three hab haz hbz, prod_singleton, mid_eq hv, K, gaussianPDFReal_def]
    have : √(2 * Real.pi * ((v / 2 : NNReal) : ℝ)) = √(Real.pi * v) := by
      congr 1; push_cast; ring
    rw [this]
    have p : 0 < √(Real.pi * v) := Real.sqrt_pos.2 (by positivity)
    have : Real.exp (-(1 / (v : ℝ)) * (t - (T a + T b) / 2) ^ 2) =
        Real.exp (-(t - (T a + T b) / 2) ^ 2 / (2 * ((v / 2 : NNReal) : ℝ))) := by
      congr 1; push_cast; field_simp
    rw [this]
    field_simp
  rw [P, tieProb, ite_eq_right hab, integral_congr_ae (Eventually.of_forall e), integral_const_mul, conv_cdf hv2 hv]

/-- The two-sided bound on a tie of two of three candidates, from Mills's ratio. -/
theorem tie_bounds {v : NNReal} (hv : v ≠ 0) (T : Fin 3 → ℝ) {a b z : Fin 3} (hab : a ≠ b) (haz : a ≠ z)
    (hbz : b ≠ z) (hy : 0 < T z - (T a + T b) / 2) :
    P v T a b ≤ K v T a b * √(Real.pi * v) * normal (v / 2 + v) (T z - (T a + T b) / 2) *
      ((3 * v / 2) / (T z - (T a + T b) / 2)) ∧
    (3 * ((3 * v / 2 : ℝ)) ^ 2 ≤ (T z - (T a + T b) / 2) ^ 4 →
      K v T a b * √(Real.pi * v) * normal (v / 2 + v) (T z - (T a + T b) / 2) *
        ((3 * v / 2) / (T z - (T a + T b) / 2)) * (1 - (3 * v / 2) / (T z - (T a + T b) / 2) ^ 2) ≤ P v T a b) := by
  have hw : v / 2 + v ≠ 0 := by simpa using hv
  have wc : ((v / 2 + v : NNReal) : ℝ) = 3 * v / 2 := by push_cast; ring
  have C0 : 0 ≤ K v T a b * √(Real.pi * v) := (mul_pos (K_pos v T a b hv) (Real.sqrt_pos.2 (by
    have : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    positivity))).le
  rw [tie_three hv T hab haz hbz, show (T a + T b) / 2 - T z = -(T z - (T a + T b) / 2) by ring, tail_eq]
  refine ⟨?_, fun h => ?_⟩
  · have := mills_upper hw hy
    rw [wc] at this
    rw [mul_assoc _ (normal _ _)]
    exact mul_le_mul_of_nonneg_left this C0
  · have := mills_lower hw hy (by rw [wc]; exact h)
    rw [wc] at this
    calc _ = K v T a b * √(Real.pi * v) * (normal (v / 2 + v) (T z - (T a + T b) / 2) *
          ((3 * v / 2) / (T z - (T a + T b) / 2)) * (1 - (3 * v / 2) / (T z - (T a + T b) / 2) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this C0

/-! ### How the ties of the third split -/

lemma coe_tendsto : Tendsto (fun v : NNReal => (v : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
  simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds

lemma ev_lt {g : ℝ → ℝ} (hg : Continuous g) {b : ℝ} (h : g 0 < b) :
    ∀ᶠ v : NNReal in 𝓝[≠] 0, g v < b :=
  ((hg.tendsto 0).comp coe_tendsto).eventually (gt_mem_nhds h)

/-- **The ties of the third split in the ratio of the distances of the two others from the mean of all three.** Let
each of c and r lie above the middle between the other and x. Then, as the variance of the normal errors tends to zero,
the ties of x with c and with r are in the ratio `(T c - ℓ) : (T r - ℓ)`, where `ℓ` is the mean of the three
tallies. -/
theorem split_limit {T : Fin 3 → ℝ} {c r x : Fin 3} (hcr : c ≠ r) (hcx : c ≠ x) (hrx : r ≠ x)
    (hr : T c + T x < 2 * T r) (hc : T r + T x < 2 * T c) :
    Tendsto (fun v : NNReal => P v T x c / P v T x r) (𝓝[≠] 0)
      (𝓝 ((T c - (T c + T r + T x) / 3) / (T r - (T c + T r + T x) / 3))) := by
  set yc := T r - (T x + T c) / 2 with hyc'
  set yr := T c - (T x + T r) / 2 with hyr'
  have hyc : 0 < yc := by rw [hyc']; linarith
  have hyr : 0 < yr := by rw [hyr']; linarith
  have lim : (T c - (T c + T r + T x) / 3) / (T r - (T c + T r + T x) / 3) = yr / yc := by
    rw [div_eq_div_iff (by linarith) hyc.ne']; rw [hyc', hyr']; ring
  rw [lim]
  set ρ := yr / yc with hρ
  have ρ0 : 0 < ρ := div_pos hyr hyc
  have hL : Tendsto (fun v : NNReal => ρ * (1 - (3 * v / 2) / yc ^ 2)) (𝓝[≠] 0) (𝓝 ρ) := by
    have := ((show Continuous (fun s : ℝ => ρ * (1 - (3 * s / 2) / yc ^ 2)) by fun_prop).tendsto 0).comp
      coe_tendsto
    rw [show ρ * (1 - 3 * 0 / 2 / yc ^ 2) = ρ by ring] at this
    exact this
  have hU : Tendsto (fun v : NNReal => ρ / (1 - (3 * v / 2) / yr ^ 2)) (𝓝[≠] 0) (𝓝 ρ) := by
    have h1 := ((show Continuous (fun s : ℝ => 1 - (3 * s / 2) / yr ^ 2) by fun_prop).tendsto 0).comp
      coe_tendsto
    rw [show (1 : ℝ) - 3 * 0 / 2 / yr ^ 2 = 1 by ring] at h1
    have := (tendsto_const_nhds (x := ρ)).div h1 one_ne_zero
    rw [div_one] at this
    exact this
  have e1 := ev_lt (g := fun s => 3 * (3 * s / 2) ^ 2) (by fun_prop) (b := yc ^ 4) (by simp; positivity)
  have e2 := ev_lt (g := fun s => 3 * (3 * s / 2) ^ 2) (by fun_prop) (b := yr ^ 4) (by simp; positivity)
  have e3 := ev_lt (g := fun s => (3 * s / 2) / yc ^ 2) (by fun_prop) (b := 1) (by simp)
  have e4 := ev_lt (g := fun s => (3 * s / 2) / yr ^ 2) (by fun_prop) (b := 1) (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [e1, e3, self_mem_nhdsWithin] with v h1 h3 hv
    have hv : v ≠ 0 := hv
    have v0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    have Bc := (tie_bounds hv T hcx.symm hrx.symm hcr hyc).2 h1.le
    have Br := (tie_bounds hv T hrx.symm hcx.symm hcr.symm hyr).1
    have Eq : K v T x c * √(Real.pi * v) * normal (v / 2 + v) yc =
        K v T x r * √(Real.pi * v) * normal (v / 2 + v) yr := by
      rw [K, K, normal_eq, normal_eq]
      have wc : ((v / 2 + v : NNReal) : ℝ) = 3 * v / 2 := by push_cast; ring
      rw [wc]
      have : Real.exp (-(T x - T c) ^ 2 / (4 * v)) * Real.exp (-yc ^ 2 / (2 * (3 * v / 2))) =
          Real.exp (-(T x - T r) ^ 2 / (4 * v)) * Real.exp (-yr ^ 2 / (2 * (3 * v / 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hyc', hyr']; field_simp; ring
      linear_combination ((√(2 * Real.pi * v))⁻¹ ^ 2 * √(Real.pi * v) * (√(2 * Real.pi * (3 * v / 2)))⁻¹) * this
    set E := K v T x c * √(Real.pi * v) * normal (v / 2 + v) yc
    rw [← Eq] at Br
    have pos := tieProb_pos (normal_ties hv T) (normal_pos hv) hrx.symm
    rw [← P] at pos
    rw [le_div_iff₀ pos]
    have k : 0 ≤ ρ * (1 - (3 * v / 2) / yc ^ 2) := mul_nonneg ρ0.le (by linarith)
    calc ρ * (1 - (3 * v / 2) / yc ^ 2) * P v T x r ≤ ρ * (1 - (3 * v / 2) / yc ^ 2) * (E * ((3 * v / 2) / yr)) :=
          mul_le_mul_of_nonneg_left Br k
      _ = E * ((3 * v / 2) / yc) * (1 - (3 * v / 2) / yc ^ 2) := by rw [hρ]; field_simp
      _ ≤ P v T x c := Bc
  · filter_upwards [e2, e4, self_mem_nhdsWithin] with v h2 h4 hv
    have hv : v ≠ 0 := hv
    have v0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    have Bc := (tie_bounds hv T hcx.symm hrx.symm hcr hyc).1
    have Br := (tie_bounds hv T hrx.symm hcx.symm hcr.symm hyr).2 h2.le
    have Eq : K v T x c * √(Real.pi * v) * normal (v / 2 + v) yc =
        K v T x r * √(Real.pi * v) * normal (v / 2 + v) yr := by
      rw [K, K, normal_eq, normal_eq]
      have wc : ((v / 2 + v : NNReal) : ℝ) = 3 * v / 2 := by push_cast; ring
      rw [wc]
      have : Real.exp (-(T x - T c) ^ 2 / (4 * v)) * Real.exp (-yc ^ 2 / (2 * (3 * v / 2))) =
          Real.exp (-(T x - T r) ^ 2 / (4 * v)) * Real.exp (-yr ^ 2 / (2 * (3 * v / 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hyc', hyr']; field_simp; ring
      linear_combination ((√(2 * Real.pi * v))⁻¹ ^ 2 * √(Real.pi * v) * (√(2 * Real.pi * (3 * v / 2)))⁻¹) * this
    set E := K v T x c * √(Real.pi * v) * normal (v / 2 + v) yc
    rw [← Eq] at Br
    have pos := tieProb_pos (normal_ties hv T) (normal_pos hv) hrx.symm
    rw [← P] at pos
    have d0 : 0 < 1 - (3 * v / 2) / yr ^ 2 := by linarith
    rw [div_le_iff₀ pos]
    calc P v T x c ≤ E * ((3 * v / 2) / yc) := Bc
      _ = ρ / (1 - (3 * v / 2) / yr ^ 2) * (E * ((3 * v / 2) / yr) * (1 - (3 * v / 2) / yr ^ 2)) := by
          have : 3 * (v : ℝ) / 2 < yr ^ 2 := by rwa [div_lt_one (by positivity)] at h4
          have d1 : 2 * yr ^ 2 - 3 * (v : ℝ) ≠ 0 := by linarith
          rw [hρ]; field_simp
      _ ≤ ρ / (1 - (3 * v / 2) / yr ^ 2) * P v T x r := mul_le_mul_of_nonneg_left Br (div_pos ρ0 d0).le

lemma P_pos {v : NNReal} (hv : v ≠ 0) (T : Fin 3 → ℝ) {a b : Fin 3} (hab : a ≠ b) : 0 < P v T a b :=
  tieProb_pos (normal_ties hv T) (normal_pos hv) hab

/-- **The share of the ties of x that are with c** tends to `κ = (2 T c - T r - T x) / (T c + T r - 2 T x)`. -/
theorem share_limit {T : Fin 3 → ℝ} {c r x : Fin 3} (hcr : c ≠ r) (hcx : c ≠ x) (hrx : r ≠ x)
    (hr : T c + T x < 2 * T r) (hc : T r + T x < 2 * T c) :
    Tendsto (fun v : NNReal => P v T x c / (P v T x c + P v T x r)) (𝓝[≠] 0)
      (𝓝 ((2 * T c - T r - T x) / (T c + T r - 2 * T x))) := by
  set ρ := (T c - (T c + T r + T x) / 3) / (T r - (T c + T r + T x) / 3)
  have ρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have h := (split_limit hcr hcx hrx hr hc).div ((split_limit hcr hcx hrx hr hc).add_const 1) (by linarith)
  have e : ρ / (ρ + 1) = (2 * T c - T r - T x) / (T c + T r - 2 * T x) := by
    have : T r - (T c + T r + T x) / 3 ≠ 0 := by linarith
    simp only [ρ]
    rw [div_add_one this, div_div_div_cancel_right₀ this, div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [← e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have p := P_pos hv T hrx.symm
  simp only [Pi.div_apply]
  rw [div_add_one p.ne', div_div_div_cancel_right₀ p.ne']

lemma third {c r x : Fin 3} (hcr : c ≠ r) (hcx : c ≠ x) (hrx : r ≠ x) : ∀ z, z ≠ c → z ≠ r → z = x := by
  intro z; fin_cases c <;> fin_cases r <;> fin_cases x <;> fin_cases z <;> simp_all

/-- **The ties of c and of r are nearly all with each other**, if x is behind both. (From `dominate`.) -/
theorem pair_limit {T : Fin 3 → ℝ} {c r x : Fin 3} (hcr : c ≠ r) (hcx : c ≠ x) (hrx : r ≠ x)
    (hxr : T x < T r) (hxc : T x < T c) :
    Tendsto (fun v : NNReal => P v T c x / P v T c r) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun v : NNReal => P v T r x / P v T r c) (𝓝[≠] 0) (𝓝 0) := by
  have mid : ∀ z, z ≠ c → z ≠ r → 2 * T z < T c + T r := fun z h1 h2 => by
    rw [third hcr hcx hrx z h1 h2]; linarith
  have key : ∀ a b : Fin 3, a ≠ b → a ≠ x → b ≠ x → T x < T b → (∀ z, z ≠ a → z ≠ b → 2 * T z < T a + T b) →
      Tendsto (fun v : NNReal => P v T a x / P v T a b) (𝓝[≠] 0) (𝓝 0) := by
    intro a b hab hax hbx hxb hm
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [dominate hab hm hax.symm hbx.symm hxb (half_pos hε), self_mem_nhdsWithin] with v h hv
    have p := P_pos hv T hab
    have q := (P_pos hv T hax).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg q p.le), div_lt_iff₀ p]
    have := mul_pos hε p
    linarith
  exact ⟨key c r hcr hcx hrx hxr mid, key r c hcr.symm hrx hcx hxc fun z h1 h2 => by linarith [mid z h2 h1]⟩

/-! ### The Condorcet winner can lose the lead -/

section Example

/-- The weights of the three camps. -/
noncomputable def wE : Fin 3 → ℝ := ![0.55, 0.30, 0.15]

/-- Their utilities for c, r and x (the candidates `0`, `1`, `2`). -/
noncomputable def uE : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0.9], ![0, 1, 0.2], ![0.5, 1, 0]]

/-- The poll of the leader rule, (c, r, x) = (0.55, 0.45, 0.30). -/
noncomputable def T₀ : Fin 3 → ℝ := ![0.55, 0.45, 0.30]

/-- The poll that x leads. -/
noncomputable def T₁ : Fin 3 → ℝ := ![0.55, 0.45, 0.85]

/-- The poll after it. -/
noncomputable def T₂ : Fin 3 → ℝ := ![0.70, 0.45, 0.30]

lemma wE_sum : ∑ i, wE i = 1 := by simp [wE, Fin.sum_univ_three]; norm_num

lemma uE_nonneg : ∀ i x, 0 ≤ uE i x := by
  intro i x; fin_cases i <;> fin_cases x <;> simp [uE] <;> norm_num

lemma uE_le : ∀ i x, uE i x ≤ 1 := by
  intro i x; fin_cases i <;> fin_cases x <;> simp [uE] <;> norm_num

/-- c beats r and x by majority: it is the Condorcet winner. -/
theorem condorcet : share wE uE 0 1 = 0.45 ∧ share wE uE 0 2 = 0.30 := by
  constructor <;> simp [share, wE, uE, Fin.sum_univ_three] <;> norm_num

lemma tru {Q : Fin 3 → Fin 3 → ℝ} {u : Fin 3 → ℝ} {s : Fin 3 → Bool} (h : Reply Q u s) {y : Fin 3}
    (g : 0 < ∑ z, Q y z * (u y - u z)) : s y = true := by
  by_contra k
  have := (h y).2 (by simpa using k)
  linarith

lemma fal {Q : Fin 3 → Fin 3 → ℝ} {u : Fin 3 → ℝ} {s : Fin 3 → Bool} (h : Reply Q u s) {y : Fin 3}
    (g : ∑ z, Q y z * (u y - u z) < 0) : s y = false := by
  by_contra k
  have := (h y).1 (by simpa using k)
  linarith

/-- **The first reply.** At the poll of the leader rule the second lies above the middle between c and x, the ties of
x split in the ratio 7 : 1, and for all small variances both of the first two camps approve x, which then leads. -/
theorem first_reply : ∀ᶠ v : NNReal in 𝓝[≠] 0, ∀ app : Fin 3 → Fin 3 → Bool,
    (∀ i, Reply (P v T₀) (uE i) (app i)) → tally wE app = T₁ := by
  have lim := split_limit (T := T₀) (c := 0) (r := 1) (x := 2) (by decide) (by decide) (by decide)
    (by simp [T₀]; norm_num) (by simp [T₀]; norm_num)
  have seven : (T₀ 0 - (T₀ 0 + T₀ 1 + T₀ 2) / 3) / (T₀ 1 - (T₀ 0 + T₀ 1 + T₀ 2) / 3) = 7 := by
    simp [T₀]; norm_num
  rw [seven] at lim
  have e1 := lim.eventually (Ioo_mem_nhds (by norm_num : (4 : ℝ) < 7) (by norm_num : (7 : ℝ) < 9))
  have e2 := (pair_limit (T := T₀) (c := 0) (r := 1) (x := 2) (by decide) (by decide) (by decide)
    (by simp [T₀]; norm_num) (by simp [T₀]; norm_num)).1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with v h1 h2 hv app hr
  have hv : v ≠ 0 := hv
  set A := P v T₀ 0 1
  set B := P v T₀ 0 2
  set C := P v T₀ 1 2
  have pA : 0 < A := P_pos hv T₀ (by decide)
  have pB : 0 < B := P_pos hv T₀ (by decide)
  have pC : 0 < C := P_pos hv T₀ (by decide)
  have s10 : P v T₀ 1 0 = A := tieProb_comm _ _ _ _ _
  have s20 : P v T₀ 2 0 = B := tieProb_comm _ _ _ _ _
  have s21 : P v T₀ 2 1 = C := tieProb_comm _ _ _ _ _
  have s00 : P v T₀ 0 0 = 0 := tieProb_self _ _ _ _
  have s11 : P v T₀ 1 1 = 0 := tieProb_self _ _ _ _
  have s22 : P v T₀ 2 2 = 0 := tieProb_self _ _ _ _
  rw [s20, s21] at h1
  obtain ⟨l1, l2⟩ := h1
  rw [lt_div_iff₀ pC] at l1
  rw [div_lt_iff₀ pC] at l2
  rw [div_lt_iff₀ pA, one_mul] at h2
  have G : ∀ i y, ∑ z, P v T₀ y z * (uE i y - uE i z) =
      P v T₀ y 0 * (uE i y - uE i 0) + P v T₀ y 1 * (uE i y - uE i 1) + P v T₀ y 2 * (uE i y - uE i 2) :=
    fun i y => Fin.sum_univ_three _
  have a00 := tru (hr 0) (y := 0) (by rw [G]; simp [uE, s00]; nlinarith)
  have a01 := fal (hr 0) (y := 1) (by rw [G]; simp [uE, s10, s11]; nlinarith)
  have a02 := tru (hr 0) (y := 2) (by rw [G]; simp [uE, s20, s21, s22]; nlinarith)
  have a10 := fal (hr 1) (y := 0) (by rw [G]; simp [uE, s00]; nlinarith)
  have a11 := tru (hr 1) (y := 1) (by rw [G]; simp [uE, s10, s11]; nlinarith)
  have a12 := tru (hr 1) (y := 2) (by rw [G]; simp [uE, s20, s21, s22]; nlinarith)
  have a20 := fal (hr 2) (y := 0) (by rw [G]; simp [uE, s00]; nlinarith)
  have a21 := tru (hr 2) (y := 1) (by rw [G]; simp [uE, s10, s11]; nlinarith)
  have a22 := fal (hr 2) (y := 2) (by rw [G]; simp [uE, s20, s21, s22]; nlinarith)
  funext y
  fin_cases y <;> simp [tally, Fin.sum_univ_three, ind, a00, a01, a02, a10, a11, a12, a20, a21, a22, wE, T₁] <;>
    norm_num

lemma sep₁ : Sep T₁ 2 0 := by
  refine ⟨by decide, by simp [T₁]; norm_num, fun z h1 h2 => ?_⟩
  fin_cases z <;> simp_all [T₁]
  norm_num

lemma sep₂ : Sep T₂ 0 1 := by
  refine ⟨by decide, by simp [T₂]; norm_num, fun z h1 h2 => ?_⟩
  fin_cases z <;> simp_all [T₂]
  norm_num

lemma rest₁ : rest wE uE 2 0 = T₂ := by
  funext y; fin_cases y <;> simp [rest, share, wE, uE, T₂, Fin.sum_univ_three] <;> norm_num

lemma rest₂ : rest wE uE 0 1 = T₀ := by
  funext y; fin_cases y <;> simp [rest, share, wE, uE, T₀, Fin.sum_univ_three] <;> norm_num

/-- **The cycle.** For all small variances, the best replies from the poll of the leader rule run
`T₀ = (c 0.55, r 0.45, x 0.30) → T₁ = (c 0.55, r 0.45, x 0.85) → T₂ = (c 0.70, r 0.45, x 0.30) → T₀`, whatever best
replies are given: x leads one poll in three although c is the Condorcet winner. -/
theorem cycle : ∀ᶠ v : NNReal in 𝓝[≠] 0, ∀ (T : ℕ → Fin 3 → ℝ) (app : ℕ → Fin 3 → Fin 3 → Bool), T 0 = T₀ →
    (∀ n i, Reply (P v (T n)) (uE i) (app n i)) → (∀ n, T (n + 1) = tally wE (app n)) →
    ∀ n, T (3 * n) = T₀ ∧ T (3 * n + 1) = T₁ ∧ T (3 * n + 2) = T₂ := by
  have o1 := one_step wE_sum (fun i x => uE_nonneg i x) (fun i x => uE_le i x) (c := 2) (by
    intro i y hy; fin_cases i <;> fin_cases y <;> simp_all [uE] <;> norm_num) sep₁
  have o2 := one_step wE_sum (fun i x => uE_nonneg i x) (fun i x => uE_le i x) (c := 0) (by
    intro i y hy; fin_cases i <;> fin_cases y <;> simp_all [uE] <;> norm_num) sep₂
  filter_upwards [first_reply, o1, o2] with v e0 e1 e2 T app t0 rep next n
  induction n with
  | zero =>
    have a : T 1 = T₁ := by rw [next 0]; exact e0 _ fun i => by have := rep 0 i; rwa [t0] at this
    have b : T 2 = T₂ := by rw [next 1, ← rest₁]; exact e1 _ fun i => by have := rep 1 i; rwa [a] at this
    exact ⟨t0, a, b⟩
  | succ n ih =>
    have c : T (3 * (n + 1)) = T₀ := by
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by ring, next, ← rest₂]
      exact e2 _ fun i => by have := rep (3 * n + 2) i; rwa [ih.2.2] at this
    have a : T (3 * (n + 1) + 1) = T₁ := by
      rw [next]; exact e0 _ fun i => by have := rep (3 * (n + 1)) i; rwa [c] at this
    have b : T (3 * (n + 1) + 2) = T₂ := by
      rw [show 3 * (n + 1) + 2 = (3 * (n + 1) + 1) + 1 by ring, next, ← rest₁]
      exact e1 _ fun i => by have := rep (3 * (n + 1) + 1) i; rwa [a] at this
    exact ⟨c, a, b⟩

/-- The total utilities: 0.625 for c and 0.555 for x, so the poll that x leads loses 0.07 per voter. -/
theorem totals : ∑ i, wE i * uE i 0 = 0.625 ∧ ∑ i, wE i * uE i 2 = 0.555 := by
  constructor <;> simp [wE, uE, Fin.sum_univ_three] <;> norm_num

end Example

end SplitTies
