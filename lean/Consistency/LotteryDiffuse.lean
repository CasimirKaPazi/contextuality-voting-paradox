/-
  Theorem 8 of *Maximal Lottery-Lotteries after the Counterexample*
  (`notes/consistency/maximal-lottery-lotteries.md`, Section 5; Kramer 1978): for a
  diffuse electorate every weak limit of grid solutions is a maximal
  lottery-lottery.

  The theorem is proved in a wider form than in the note. Let X be a compact
  metric space and g a bounded, measurable, antisymmetric payoff on X that is
  continuous away from the diagonal (`OffDiag`). Let μn n be probability
  measures living on sets G n that no element of G n beats, the sets filling X
  in the sense that every point is a limit of points of G n.

  * `margin_ae_zero`, `part_smooth`: Lemma 4 for such a measure, with a weight
    χ with values in [0, 1] in place of a set.
  * `uniform`: away from B the payoff against b near B is uniformly close to
    that against B, by compactness.
  * `limit_nonatom`: a point without mass does not beat the limit.
  * `limit_support`: on the support the payoff of the limit is 0.
  * `limit_solution`: no point beats the limit.
  * `marginV`, `Diffuse`: the margin for an electorate given as a probability
    measure on utilities, and diffuse electorates. The margin is continuous away
    from the diagonal (`marginV_offDiag`).
  * `thm8`, `thm8_exists` (Theorem 8): every limit is maximal, and a maximal
    lottery-lottery exists, from `LotteryLimits.exists_limit`.

  A difference to the note's proof. The note uses that the margin depends only
  on the direction of A − B, and takes radii ε and Kε. This is not needed. The
  proof here keeps a radius r fixed while the weight around B shrinks, bounds
  what lies between by the mass near B other than at B, and lets r tend to 0.
-/

module

public import Mathlib
public import Consistency.LotteryLimits

@[expose] public section

open Finset MeasureTheory Filter Topology MaximalLotteries

namespace LotteryDiffuse

open LotteryLotteries LotteryLimits

/-! ### Lemma 4 with a continuous weight in place of a set -/

section Part

variable {X : Type*} [MeasurableSpace X]

lemma int_bdd (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hb)

lemma meas_inner (ν : Measure X) [IsProbabilityMeasure ν] {h : X → X → ℝ}
    (hm : Measurable (Function.uncurry h)) : Measurable fun b => ∫ A, h A b ∂ν := by
  have h' : Measurable (Function.uncurry fun b A => h A b) := hm.comp measurable_swap
  exact (h'.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

lemma abs_int_le (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ} {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) : |∫ x, f x ∂ν| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := M) (Eventually.of_forall hb)
  simpa using this

/-- An antisymmetric function has double integral 0. -/
lemma anti_zero (ν : Measure X) [IsProbabilityMeasure ν] {h : X → X → ℝ}
    (hm : Measurable (Function.uncurry h)) {M : ℝ} (hb : ∀ A B, |h A B| ≤ M)
    (ha : ∀ A B, h A B = - h B A) : ∫ b, ∫ A, h A b ∂ν ∂ν = 0 := by
  have hi : Integrable (Function.uncurry h) (ν.prod ν) := int_bdd _ hm fun p => hb p.1 p.2
  have h1 := integral_integral_swap hi
  have h2 : ∫ b, ∫ A, h A b ∂ν ∂ν = - ∫ b, ∫ A, h b A ∂ν ∂ν := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun A => ha A b)
  linarith

/-- The margin of a solution is 0 almost everywhere under itself. -/
lemma margin_ae_zero (ν : Measure X) [IsProbabilityMeasure ν] {g : X → X → ℝ}
    (hm : Measurable (Function.uncurry g)) {M : ℝ} (hb : ∀ A B, |g A B| ≤ M)
    (ha : ∀ A B, g A B = - g B A) {S : Set X} (hS : ν Sᶜ = 0)
    (hn : ∀ B ∈ S, 0 ≤ ∫ A, g A B ∂ν) : ∀ᵐ b ∂ν, ∫ A, g A b ∂ν = 0 := by
  have h0 := anti_zero ν hm hb ha
  have hae : 0 ≤ᵐ[ν] fun b => ∫ A, g A b ∂ν := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with b hbS
    exact hn b (not_not.mp hbS)
  exact (integral_eq_zero_iff_of_nonneg_ae hae
    (int_bdd ν (meas_inner ν hm) fun b => abs_int_le ν fun A => hb A b)).mp h0

/-- **Lemma 4 with a weight.** The part of a solution weighted by χ ties with
    the rest. -/
lemma part_smooth (ν : Measure X) [IsProbabilityMeasure ν] {g : X → X → ℝ}
    (hm : Measurable (Function.uncurry g)) {M : ℝ} (hb : ∀ A B, |g A B| ≤ M)
    (ha : ∀ A B, g A B = - g B A) {S : Set X} (hS : ν Sᶜ = 0)
    (hn : ∀ B ∈ S, 0 ≤ ∫ A, g A B ∂ν) {χ : X → ℝ} (hχ : Measurable χ) (h0 : ∀ x, 0 ≤ χ x)
    (h1 : ∀ x, χ x ≤ 1) : ∫ b, χ b * ∫ A, (1 - χ A) * g A b ∂ν ∂ν = 0 := by
  have hc : ∀ x, |χ x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [h0 x], h1 x⟩
  have hM : ∀ A B, |χ A * g A B| ≤ M := fun A B => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc A)).trans (hb A B)
  have hm1 : Measurable (Function.uncurry fun A b => χ A * g A b) := (hχ.comp measurable_fst).mul hm
  have hm2 : Measurable (Function.uncurry fun A b => χ b * (χ A * g A b)) :=
    (hχ.comp measurable_snd).mul hm1
  have hgb : ∀ b, Integrable (fun A => g A b) ν := fun b =>
    int_bdd ν (hm.comp (measurable_id.prodMk measurable_const)) fun A => hb A b
  have hgc : ∀ b, Integrable (fun A => χ A * g A b) ν := fun b =>
    int_bdd ν (hm1.comp (measurable_id.prodMk measurable_const)) fun A => hM A b
  have z := anti_zero ν hm2 (M := M) (fun A B => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc B)).trans (hM A B))
    (fun A B => by rw [ha A B]; ring)
  have e : ∀ᵐ b ∂ν, χ b * ∫ A, (1 - χ A) * g A b ∂ν = - ∫ A, χ b * (χ A * g A b) ∂ν := by
    filter_upwards [margin_ae_zero ν hm hb ha hS hn] with b hbz
    have : ∫ A, (1 - χ A) * g A b ∂ν = ∫ A, g A b ∂ν - ∫ A, χ A * g A b ∂ν := by
      rw [← integral_sub (hgb b) (hgc b)]
      exact integral_congr_ae (Eventually.of_forall fun A => by ring)
    rw [this, hbz, integral_const_mul]
    ring
  rw [integral_congr_ae e, integral_neg, z, neg_zero]

end Part

/-! ### Weights around a point -/

section Weights

variable {X : Type*} [MetricSpace X]

/-- 1 at B, 0 from distance ε on. -/
noncomputable def bump (ε : ℝ) (B A : X) : ℝ := max 0 (1 - dist A B / ε)

/-- 0 up to distance r/2, 1 from distance r on. -/
noncomputable def cut (r : ℝ) (B A : X) : ℝ := max 0 (min 1 (2 * dist A B / r - 1))

lemma bump_cont (ε : ℝ) (B : X) : Continuous (bump ε B) := by unfold bump; fun_prop
lemma cut_cont (r : ℝ) (B : X) : Continuous (cut r B) := by unfold cut; fun_prop
lemma bump_nonneg (ε : ℝ) (B A : X) : 0 ≤ bump ε B A := le_max_left _ _
lemma cut_nonneg (r : ℝ) (B A : X) : 0 ≤ cut r B A := le_max_left _ _
lemma cut_le (r : ℝ) (B A : X) : cut r B A ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma bump_le {ε : ℝ} (hε : 0 < ε) (B A : X) : bump ε B A ≤ 1 := by
  have : 0 ≤ dist A B / ε := by positivity
  exact max_le zero_le_one (by linarith)

lemma bump_self (ε : ℝ) (B : X) : bump ε B B = 1 := by simp [bump]

lemma bump_far {ε : ℝ} (hε : 0 < ε) {B A : X} (h : ε ≤ dist A B) : bump ε B A = 0 := by
  have : 1 ≤ dist A B / ε := (one_le_div hε).mpr h
  exact max_eq_left (by linarith)

lemma bump_pos {ε : ℝ} (hε : 0 < ε) {B A : X} (h : dist A B < ε) : 0 < bump ε B A := by
  have : dist A B / ε < 1 := (div_lt_one hε).mpr h
  exact lt_max_of_lt_right (by linarith)

lemma cut_near {r : ℝ} (hr : 0 < r) {B A : X} (h : dist A B ≤ r / 2) : cut r B A = 0 := by
  have : 2 * dist A B / r ≤ 1 := (div_le_one hr).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma cut_far {r : ℝ} (hr : 0 < r) {B A : X} (h : r ≤ dist A B) : cut r B A = 1 := by
  have : 2 ≤ 2 * dist A B / r := by rw [le_div_iff₀ hr]; linarith
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- As r shrinks, the cut-off tends to 1 away from B and is 0 at B. -/
lemma cut_lim (B A : X) (hA : A ≠ B) :
    ∀ᶠ n in atTop, cut (dl n : ℝ) B A = 1 := by
  have h1 : Tendsto (fun n => (dl n : ℝ)) atTop (𝓝 0) := by simpa using tendsto_dl 1
  filter_upwards [h1.eventually (gt_mem_nhds (dist_pos.mpr hA))] with n hn
  exact cut_far (by simp only [dl]; positivity) hn.le

lemma cut_self {r : ℝ} (hr : 0 < r) (B : X) : cut r B B = 0 := cut_near hr (by simp; linarith)

variable [MeasurableSpace X] [BorelSpace X]

/-- The weight of a ball in the support is positive. -/
lemma bump_int_pos (μ : Measure X) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) {B : X}
    (h : 0 < μ (Metric.ball B ε)) : 0 < ∫ A, bump ε B A ∂μ := by
  have hi : Integrable (bump ε B) μ := int_bdd μ (bump_cont ε B).measurable (M := 1) fun A =>
    abs_le.mpr ⟨by linarith [bump_nonneg ε B A], bump_le hε B A⟩
  rw [integral_pos_iff_support_of_nonneg (fun A => bump_nonneg ε B A) hi]
  exact h.trans_le (measure_mono fun A hA => (bump_pos hε hA).ne')

end Weights

/-! ### Games that are continuous away from the diagonal -/

section Game

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Continuous away from the diagonal. -/
def OffDiag (g : X → X → ℝ) : Prop := ContinuousOn (Function.uncurry g) {p | p.1 ≠ p.2}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma cut_mul_cont {g : X → X → ℝ} (hc : OffDiag g) {r : ℝ} (hr : 0 < r) (B : X) :
    Continuous fun A => cut r B A * g A B := by
  rw [continuous_iff_continuousAt]
  intro A
  by_cases h : A = B
  · subst h
    have : (fun A' => cut r A A' * g A' A) =ᶠ[𝓝 A] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds A (half_pos hr)] with A' hA'
      rw [cut_near hr (le_of_lt hA'), zero_mul]
    exact continuousAt_const.congr this.symm
  · have ho : IsOpen {p : X × X | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    have h1 : ContinuousAt (Function.uncurry g) (A, B) := hc.continuousAt (ho.mem_nhds h)
    have h2 : ContinuousAt (fun A' : X => (A', B)) A := by fun_prop
    exact (cut_cont r B).continuousAt.mul (ContinuousAt.comp (f := fun A' : X => (A', B)) h1 h2)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Away from B the margin against b near B is uniformly close to that
    against B. -/
lemma uniform {g : X → X → ℝ} (hc : OffDiag g) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (B : X) :
    ∃ ε, 0 < ε ∧ ε ≤ r / 4 ∧ ∀ b, dist b B < ε → ∀ A, |cut r B A * (g A b - g A B)| ≤ η := by
  let K : Set X := {A | r / 2 ≤ dist A B}
  have hK : IsCompact K := (isClosed_le continuous_const (by fun_prop)).isCompact
  have hcont : ContinuousOn (Function.uncurry fun b A => g A b) (Metric.ball B (r / 4) ×ˢ K) := by
    refine ContinuousOn.comp (g := Function.uncurry g) (f := Prod.swap) hc
      continuous_swap.continuousOn ?_
    rintro ⟨b, A⟩ ⟨hb, hA⟩ h
    have hb' : dist b B < r / 4 := hb
    have hA' : r / 2 ≤ dist A B := hA
    have h' : A = b := h
    rw [h'] at hA'
    linarith
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hcont
    (Metric.mem_ball_self (by linarith : 0 < r / 4)) (Metric.dist_mem_uniformity hη)
  rw [(Metric.isOpen_ball).nhdsWithin_eq (Metric.mem_ball_self (by linarith : 0 < r / 4))] at hv
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨min ε (r / 4), lt_min hε (by linarith), min_le_right _ _, fun b hb A => ?_⟩
  by_cases hA : r / 2 ≤ dist A B
  · have h1 : dist (g A b) (g A B) < η := hvu b (hsub (hb.trans_le (min_le_left _ _))) A hA
    rw [abs_mul, abs_of_nonneg (cut_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _ _)).trans h1.le
  · rw [cut_near hr (not_le.mp hA).le, zero_mul, abs_zero]
    exact hη.le

/-- The limit of integrals of a continuous function. -/
lemma tendsto_int {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μn atTop (𝓝 μ)) {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ A, f A ∂(μn n : Measure X)) atTop (𝓝 (∫ A, f A ∂(μ : Measure X))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

omit [CompactSpace X] in
/-- The cut-off margin tends to the margin. -/
lemma cut_int_lim (μ : Measure X) [IsProbabilityMeasure μ] {g : X → X → ℝ}
    (hm : Measurable (Function.uncurry g)) {M : ℝ} (hb : ∀ A B, |g A B| ≤ M)
    (ha : ∀ A B, g A B = - g B A) (B : X) :
    Tendsto (fun n => ∫ A, cut (dl n : ℝ) B A * g A B ∂μ) atTop (𝓝 (∫ A, g A B ∂μ)) := by
  have hgB : Measurable fun A => g A B := hm.comp (measurable_id.prodMk measurable_const)
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((cut_cont _ B).measurable.mul hgB).aestronglyMeasurable) (integrable_const M)
    (fun n => Eventually.of_forall fun A => ?_) (Eventually.of_forall fun A => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _ _)).trans (hb A B)
  · by_cases h : A = B
    · subst h
      have : g A A = 0 := by linarith [ha A A]
      simp [this]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_lim B A h] with n hn
      rw [hn, one_mul]

omit [CompactSpace X] in
/-- The mass inside the cut-off tends to the mass of the point. -/
lemma cut_mass_lim (μ : Measure X) [IsProbabilityMeasure μ] (B : X) :
    Tendsto (fun n => ∫ A, (1 - cut (dl n : ℝ) B A) ∂μ) atTop (𝓝 (μ.real {B})) := by
  have e : μ.real {B} = ∫ A, ({B} : Set X).indicator (fun _ => (1 : ℝ)) A ∂μ := by
    rw [integral_indicator_const _ (measurableSet_singleton B)]; simp
  rw [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (measurable_const.sub (cut_cont _ B).measurable).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun A => ?_)
    (Eventually.of_forall fun A => ?_)
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [cut_nonneg (dl n : ℝ) B A, cut_le (dl n : ℝ) B A]
  · by_cases h : A = B
    · subst h
      have : ∀ n, cut (dl n : ℝ) A A = 0 := fun n => cut_self (by simp only [dl]; positivity) A
      simp [this]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_lim B A h] with n hn
      rw [hn, sub_self, Set.indicator_of_notMem (by simpa using h)]

/-- At a point without mass the limit is not beaten. -/
theorem limit_nonatom {g : X → X → ℝ} (hc : OffDiag g) (hm : Measurable (Function.uncurry g))
    {M : ℝ} (hb : ∀ A B, |g A B| ≤ M) (ha : ∀ A B, g A B = - g B A)
    {G : ℕ → Set X} {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, g A B ∂(μn n : Measure X))
    {B : X} {b : ℕ → X} (hbG : ∀ n, b n ∈ G n) (hbl : Tendsto b atTop (𝓝 B))
    (h0 : (μ : Measure X).real {B} = 0) : 0 ≤ ∫ A, g A B ∂(μ : Measure X) := by
  have hgB : ∀ B, Measurable fun A => g A B := fun B =>
    hm.comp (measurable_id.prodMk measurable_const)
  have key : ∀ r, 0 < r → 0 ≤ ∫ A, cut r B A * g A B ∂(μ : Measure X) +
      M * ∫ A, (1 - cut r B A) ∂(μ : Measure X) := fun r hr => by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨ε, hε, -, hu⟩ := uniform hc hr hη B
    have hcc : Continuous fun A => 1 - cut r B A := continuous_const.sub (cut_cont r B)
    have hl := ((tendsto_int hμ (cut_mul_cont hc hr B)).add
      ((tendsto_int hμ hcc).const_mul M)).add_const η
    refine ge_of_tendsto hl ?_
    filter_upwards [hbl.eventually (Metric.ball_mem_nhds B hε)] with n hbn
    refine (hn n _ (hbG n)).trans ?_
    have i1 : Integrable (fun A => cut r B A * g A B) (μn n : Measure X) :=
      int_bdd _ ((cut_cont r B).measurable.mul (hgB B)) (M := M) fun A => by
        rw [abs_mul, abs_of_nonneg (cut_nonneg _ _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _ _)).trans (hb A B)
    have i2 : Integrable (fun A => 1 - cut r B A) (μn n : Measure X) :=
      int_bdd _ (measurable_const.sub (cut_cont r B).measurable) (M := 1) fun A =>
        abs_le.mpr ⟨by linarith [cut_le r B A], by linarith [cut_nonneg r B A]⟩
    have i3 : Integrable (fun A => cut r B A * g A B + M * (1 - cut r B A)) (μn n : Measure X) :=
      i1.add (i2.const_mul M)
    have e : ∫ A, (cut r B A * g A B + M * (1 - cut r B A) + η) ∂(μn n : Measure X) =
        ∫ A, cut r B A * g A B ∂(μn n : Measure X) +
          M * ∫ A, (1 - cut r B A) ∂(μn n : Measure X) + η := by
      rw [integral_add i3 (integrable_const η),
        integral_add i1 (i2.const_mul M), integral_const_mul]
      simp
    rw [← e]
    refine integral_mono (int_bdd _ (hgB _) fun A => hb A _)
      (i3.add (integrable_const η)) fun A => ?_
    have h1 := (abs_le.mp (hu (b n) hbn A)).2
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hb A (b n))).2
      (sub_nonneg.mpr (cut_le r B A))
    simp only
    nlinarith
  have hl := (cut_int_lim (μ : Measure X) hm hb ha B).add
    ((cut_mass_lim (μ : Measure X) B).const_mul M)
  rw [h0, mul_zero, add_zero] at hl
  exact ge_of_tendsto' hl fun n => key _ (by simp only [dl]; positivity)

/-- On the support the margin of the limit is 0. -/
theorem limit_support {g : X → X → ℝ} (hc : OffDiag g) (hm : Measurable (Function.uncurry g))
    {M : ℝ} (hb : ∀ A B, |g A B| ≤ M) (ha : ∀ A B, g A B = - g B A)
    {G : ℕ → Set X} {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hG : ∀ n, (μn n : Measure X) (G n)ᶜ = 0)
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, g A B ∂(μn n : Measure X))
    {B : X} (hB : ∀ ε, 0 < ε → 0 < (μ : Measure X) (Metric.ball B ε)) :
    ∫ A, g A B ∂(μ : Measure X) = 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb B B)
  have hgB : ∀ B, Measurable fun A => g A B := fun B =>
    hm.comp (measurable_id.prodMk measurable_const)
  have key : ∀ r, 0 < r → |∫ A, cut r B A * g A B ∂(μ : Measure X)| ≤
      M * (∫ A, (1 - cut r B A) ∂(μ : Measure X) - (μ : Measure X).real {B}) := fun r hr => by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨ε, hε, hεr, hu⟩ := uniform hc hr hη B
    -- the rest between the two weights
    have hrest : ∀ A, 0 ≤ 1 - cut r B A - bump ε B A := fun A => by
      by_cases hA : dist A B ≤ r / 2
      · rw [cut_near hr hA]; linarith [bump_le hε B A]
      · rw [bump_far hε (by linarith [not_le.mp hA])]; linarith [cut_le r B A]
    have hcr : Continuous fun A => 1 - cut r B A - bump ε B A :=
      (continuous_const.sub (cut_cont r B)).sub (bump_cont ε B)
    have hfin : ∀ n, |(∫ A, bump ε B A ∂(μn n : Measure X)) *
        ∫ A, cut r B A * g A B ∂(μn n : Measure X)| ≤ (∫ A, bump ε B A ∂(μn n : Measure X)) *
          (η + M * ∫ A, (1 - cut r B A - bump ε B A) ∂(μn n : Measure X)) := fun n => by
      set ν : Measure X := (μn n : Measure X)
      have hbi : Integrable (bump ε B) ν := int_bdd ν (bump_cont ε B).measurable (M := 1)
        fun A => abs_le.mpr ⟨by linarith [bump_nonneg ε B A], bump_le hε B A⟩
      have z := part_smooth ν hm hb ha (hG n) (hn n) (bump_cont ε B).measurable
        (bump_nonneg ε B) (bump_le hε B)
      set c := ∫ A, cut r B A * g A B ∂ν
      set E := η + M * ∫ A, (1 - cut r B A - bump ε B A) ∂ν
      have i1 : Integrable (fun A => cut r B A * g A B) ν :=
        int_bdd _ ((cut_cont r B).measurable.mul (hgB B)) (M := M) fun A => by
          rw [abs_mul, abs_of_nonneg (cut_nonneg _ _ _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _ _)).trans (hb A B)
      have i2 : ∀ b, Integrable (fun A => (1 - bump ε B A) * g A b) ν := fun b =>
        int_bdd _ ((measurable_const.sub (bump_cont ε B).measurable).mul (hgB b)) (M := M)
          fun A => by
            rw [abs_mul, abs_of_nonneg (by linarith [bump_le hε B A])]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (by linarith [bump_nonneg ε B A])).trans (hb A b)
      have i3 : Integrable (fun A => 1 - cut r B A - bump ε B A) ν :=
        int_bdd _ hcr.measurable (M := 1) fun A => abs_le.mpr
          ⟨by linarith [hrest A], by linarith [cut_nonneg r B A, bump_nonneg ε B A]⟩
      have hJ : ∀ b, dist b B < ε → |∫ A, (1 - bump ε B A) * g A b ∂ν - c| ≤ E := fun b hbB => by
        have e : E = ∫ A, (η + M * (1 - cut r B A - bump ε B A)) ∂ν := by
          rw [integral_add (integrable_const η) (i3.const_mul M), integral_const_mul]
          simp [E]
        rw [← integral_sub (i2 b) i1, e]
        refine (abs_integral_le_integral_abs).trans (integral_mono ((i2 b).sub i1).abs
          ((integrable_const η).add (i3.const_mul M)) fun A => ?_)
        have e2 : (1 - bump ε B A) * g A b - cut r B A * g A B =
            cut r B A * (g A b - g A B) + (1 - cut r B A - bump ε B A) * g A b := by ring
        simp only
        rw [e2]
        refine (abs_add_le _ _).trans (add_le_add (hu b hbB A) ?_)
        rw [abs_mul, abs_of_nonneg (hrest A), mul_comm]
        exact mul_le_mul_of_nonneg_right (hb A b) (hrest A)
      have hJm : Measurable fun b => ∫ A, (1 - bump ε B A) * g A b ∂ν :=
        meas_inner ν (h := fun A b => (1 - bump ε B A) * g A b)
          (((measurable_const.sub (bump_cont ε B).measurable).comp measurable_fst).mul hm)
      have hJb : ∀ b, |∫ A, (1 - bump ε B A) * g A b ∂ν| ≤ M := fun b => abs_int_le ν fun A => by
        rw [abs_mul, abs_of_nonneg (by linarith [bump_le hε B A])]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (by linarith [bump_nonneg ε B A])).trans (hb A b)
      have i4 : Integrable (fun b => bump ε B b * ∫ A, (1 - bump ε B A) * g A b ∂ν) ν :=
        int_bdd ν ((bump_cont ε B).measurable.mul hJm) (M := M) fun b => by
          rw [abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (bump_le hε B b)).trans (hJb b)
      have e3 : (∫ A, bump ε B A ∂ν) * c = - ∫ b, (bump ε B b * ∫ A, (1 - bump ε B A) * g A b ∂ν -
          bump ε B b * c) ∂ν := by
        rw [integral_sub i4 (hbi.mul_const c), z, integral_mul_const]; ring
      rw [e3, abs_neg, ← integral_mul_const]
      refine (abs_integral_le_integral_abs).trans (integral_mono (i4.sub (hbi.mul_const c)).abs
        (hbi.mul_const E) fun b => ?_)
      simp only
      rw [← mul_sub, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
      by_cases hbB : dist b B < ε
      · exact mul_le_mul_of_nonneg_left (hJ b hbB) (bump_nonneg _ _ _)
      · rw [bump_far hε (not_lt.mp hbB), zero_mul, zero_mul]
    have hlb := tendsto_int hμ (bump_cont ε B)
    have hlim := le_of_tendsto_of_tendsto' (hlb.mul (tendsto_int hμ (cut_mul_cont hc hr B))).abs
      (hlb.mul (((tendsto_int hμ hcr).const_mul M).const_add η)) hfin
    have hpos := bump_int_pos (μ : Measure X) hε (hB ε hε)
    rw [abs_mul, abs_of_pos hpos] at hlim
    have h1 := le_of_mul_le_mul_left hlim hpos
    have hbi : Integrable (bump ε B) (μ : Measure X) :=
      int_bdd _ (bump_cont ε B).measurable (M := 1)
        fun A => abs_le.mpr ⟨by linarith [bump_nonneg ε B A], bump_le hε B A⟩
    have hci : Integrable (fun A => 1 - cut r B A) (μ : Measure X) :=
      int_bdd _ (measurable_const.sub (cut_cont r B).measurable) (M := 1) fun A =>
        abs_le.mpr ⟨by linarith [cut_le r B A], by linarith [cut_nonneg r B A]⟩
    have h2 : (μ : Measure X).real {B} ≤ ∫ A, bump ε B A ∂(μ : Measure X) := by
      have e : (μ : Measure X).real {B} =
          ∫ A, ({B} : Set X).indicator (fun _ => (1 : ℝ)) A ∂(μ : Measure X) := by
        rw [integral_indicator_const _ (measurableSet_singleton B)]; simp
      rw [e]
      refine integral_mono ((integrable_const 1).indicator (measurableSet_singleton B)) hbi
        fun A => ?_
      by_cases h : A = B
      · subst h; simp [bump_self]
      · simpa [h] using bump_nonneg ε B A
    rw [integral_sub hci hbi] at h1
    nlinarith
  have hl := (cut_int_lim (μ : Measure X) hm hb ha B).abs
  have hl2 := ((cut_mass_lim (μ : Measure X) B).sub_const ((μ : Measure X).real {B})).const_mul M
  rw [sub_self, mul_zero] at hl2
  have := le_of_tendsto_of_tendsto' hl hl2 fun n => key _ (by simp only [dl]; positivity)
  exact abs_nonpos_iff.mp this

/-- **The limit is a solution**, for every bounded antisymmetric game on a
    compact metric space that is continuous away from the diagonal. -/
theorem limit_solution {g : X → X → ℝ} (hc : OffDiag g) (hm : Measurable (Function.uncurry g))
    {M : ℝ} (hb : ∀ A B, |g A B| ≤ M) (ha : ∀ A B, g A B = - g B A)
    {G : ℕ → Set X} {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hG : ∀ n, (μn n : Measure X) (G n)ᶜ = 0)
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, g A B ∂(μn n : Measure X))
    (hfill : ∀ B : X, ∃ b : ℕ → X, (∀ n, b n ∈ G n) ∧ Tendsto b atTop (𝓝 B)) (B : X) :
    0 ≤ ∫ A, g A B ∂(μ : Measure X) := by
  by_cases hB : ∀ ε, 0 < ε → 0 < (μ : Measure X) (Metric.ball B ε)
  · exact (limit_support hc hm hb ha hμ hG hn hB).ge
  · push Not at hB
    obtain ⟨ε, hε, h⟩ := hB
    obtain ⟨b, hbG, hbl⟩ := hfill B
    refine limit_nonatom hc hm hb ha hμ hn hbG hbl ?_
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))
      (nonpos_iff_eq_zero.mp h)

end Game

/-! ### Theorem 8: diffuse electorates -/

variable {C : Type*} [Fintype C]

/-- The margin for an electorate given as a measure on utilities. -/
noncomputable def marginV (V : Measure (C → ℝ)) (A B : Lot C) : ℝ :=
  ∫ u, sg (eu u A - eu u B) ∂V

/-- The voters indifferent between two distinct lotteries have measure zero. -/
def Diffuse (V : Measure (C → ℝ)) : Prop :=
  ∀ A B : Lot C, A ≠ B → V {u | eu u A = eu u B} = 0

lemma eu_cont2 : Continuous fun p : (C → ℝ) × Lot C => eu p.1 p.2 := by
  unfold eu
  exact continuous_finsetSum _ fun x _ => ((continuous_apply x).comp continuous_fst).mul
    ((continuous_apply x).comp (continuous_subtype_val.comp continuous_snd))

lemma sg_contAt {t : ℝ} (ht : t ≠ 0) : ContinuousAt sg t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine continuousAt_const.congr (f := fun _ => (-1 : ℝ)) ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    have hs' : s < 0 := hs
    simp [sg, hs', hs'.not_gt]
  · refine continuousAt_const.congr (f := fun _ => (1 : ℝ)) ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    have hs' : 0 < s := hs
    simp [sg, hs']

variable (V : Measure (C → ℝ)) [IsProbabilityMeasure V]

omit [IsProbabilityMeasure V] in
lemma marginV_anti (A B : Lot C) : marginV V A B = - marginV V B A := by
  unfold marginV
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [← neg_sub, sg_neg]

lemma marginV_abs (A B : Lot C) : |marginV V A B| ≤ 1 := abs_int_le V fun _ => abs_sg _

lemma marginV_meas : Measurable (Function.uncurry (marginV V)) := by
  have h : Measurable fun q : (Lot C × Lot C) × (C → ℝ) => sg (eu q.2 q.1.1 - eu q.2 q.1.2) :=
    measurable_sg.comp ((eu_cont2.comp (continuous_snd.prodMk
      (continuous_fst.comp continuous_fst))).sub (eu_cont2.comp (continuous_snd.prodMk
      (continuous_snd.comp continuous_fst)))).measurable
  exact (h.stronglyMeasurable.integral_prod_right (ν := V)).measurable

lemma marginV_offDiag (hV : Diffuse V) : OffDiag (marginV V) := by
  rintro ⟨A, B⟩ hAB
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => Eventually.of_forall fun u =>
      abs_sg _) (integrable_const 1) ?_
  · exact (measurable_sg.comp ((eu_cont2.comp (continuous_id.prodMk continuous_const)).sub
      (eu_cont2.comp (continuous_id.prodMk continuous_const))).measurable).aestronglyMeasurable
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hV A B hAB)] with u hu
    have h1 : ContinuousAt (fun p : Lot C × Lot C => eu u p.1 - eu u p.2) (A, B) :=
      (((eu_cont u).comp continuous_fst).sub ((eu_cont u).comp continuous_snd)).continuousAt
    exact ContinuousAt.comp (g := sg) (f := fun p : Lot C × Lot C => eu u p.1 - eu u p.2)
      (sg_contAt (sub_ne_zero.mpr hu)) h1

/-- **Theorem 8.** For a diffuse electorate every weak limit of solutions on
    sets that fill the simplex is maximal. -/
theorem thm8 (hV : Diffuse V) {G : ℕ → Set (Lot C)} (hfill : Fills G)
    {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hG : ∀ n, (μn n : Measure (Lot C)) (G n)ᶜ = 0)
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, marginV V A B ∂(μn n : Measure (Lot C))) (B : Lot C) :
    0 ≤ ∫ A, marginV V A B ∂(μ : Measure (Lot C)) := by
  have : CompactSpace (Lot C) := isCompact_iff_compactSpace.mp isCompact_simplex
  exact limit_solution (marginV_offDiag V hV) (marginV_meas V) (marginV_abs V) (marginV_anti V)
    hμ hG hn hfill B

/-- **Theorem 8, existence** (Kramer). A diffuse electorate has a maximal
    lottery-lottery. -/
theorem thm8_exists [DecidableEq C] [Nonempty C] (hV : Diffuse V) :
    ∃ μ : ProbabilityMeasure (Lot C), ∀ ν : Measure (Lot C), IsProbabilityMeasure ν →
      0 ≤ ∫ B, ∫ A, marginV V A B ∂(μ : Measure (Lot C)) ∂ν := by
  obtain ⟨φ, μn, μ, hφ, hl, hG, hn⟩ := exists_limit (C := C) (marginV V) (marginV_anti V)
  exact ⟨μ, fun ν _ => integral_nonneg fun B =>
    thm8 V hV (grid_fills.sub hφ) hl hG hn B⟩

end LotteryDiffuse
