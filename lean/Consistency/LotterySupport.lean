/-
  Proposition 5 with its remark, Corollary 6 and Theorem 7 of *Maximal
  Lottery-Lotteries after the Counterexample*
  (`notes/consistency/maximal-lottery-lotteries.md`, Section 4).

  Setting as in `LotteryLimits.lean`: weights w i ≥ 0, solutions μn n that live
  on sets G n filling the simplex and converge weakly to μ. `off μ (u i) B` is
  the mass of μ on voter i's indifference line through B, away from B (the
  m_i(v) of the note for a candidate v).

  * `prop5_support` (the remark after Proposition 5, and its first part): at
    any lottery B in the support |g(μ, B)| ≤ Σ_i w_i · off. General position is
    not needed.
  * `prop5_lower`: in general position g(μ, v) ≥ − Σ_i w_i · off at every
    candidate v, in the support or not.
  * `cor6` (Corollary 6): in general position, without mass on these lines, the
    limit is maximal. Voters of weight 0 do not count.
  * `interior_line`: for three candidates without parallel indifference lines
    (`NonParallel`), at an interior lottery the margin of the limit is at least
    w_i times the mass on voter i's line through it.
  * `thm7` (Theorem 7): if moreover the limit has no atoms other than at the
    candidates, it is a maximal lottery-lottery.

  Differences in form. The sums run over all voters. The note sums over those
  who rank v neither first nor last; for the others the line meets the simplex
  only in v, and the term is 0. The ball around B is a continuous weight, so no
  radii with spheres of measure zero have to be chosen. The constant L of the
  note is `Lc u`, and the limit n → ∞ is taken before ε → 0, as in the note.
-/

module

public import Mathlib
public import Consistency.LotteryDiffuse

@[expose] public section

open Finset MeasureTheory Filter Topology MaximalLotteries

namespace LotterySupport

open LotteryLotteries LotteryLimits LotteryDiffuse

variable {C I : Type*} [Fintype C] [Fintype I]

lemma margin_meas2 (w : I → ℝ) (u : I → C → ℝ) :
    Measurable (Function.uncurry fun A B : Lot C => margin w u A B) := by
  unfold margin Function.uncurry
  exact Finset.measurable_sum _ fun i _ => (measurable_sg.comp
    (((measurable_eu (u i)).comp measurable_fst).sub
      ((measurable_eu (u i)).comp measurable_snd))).const_mul _

/-- The mass on voter i's indifference line through B, away from B. -/
noncomputable def off (μ : ProbabilityMeasure (Lot C)) (u : C → ℝ) (B : Lot C) : ℝ :=
  (μ : Measure (Lot C)).real (H u B \ {B})

lemma off_nonneg (μ : ProbabilityMeasure (Lot C)) (u : C → ℝ) (B : Lot C) : 0 ≤ off μ u B :=
  measureReal_nonneg

/-- The mass on the line is that at B and that away from B. -/
lemma mass_H (μ : ProbabilityMeasure (Lot C)) (u : C → ℝ) (B : Lot C) :
    (μ : Measure (Lot C)).real (H u B) = (μ : Measure (Lot C)).real {B} + off μ u B := by
  have h := measureReal_inter_add_sdiff (μ := (μ : Measure (Lot C))) (s := H u B)
    (measurableSet_singleton B)
  have e : H u B ∩ {B} = {B} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (show eu u B = eu u B from rfl))
  rw [e] at h
  exact h.symm

/-! ### Proposition 5 -/

/-- A constant with |u_i(A) − u_i(B)| ≤ L · dist A B for every voter. -/
noncomputable def Lc (u : I → C → ℝ) : ℝ := 1 + ∑ i, ∑ x, |u i x|

lemma Lc_pos (u : I → C → ℝ) : 0 < Lc u := by
  have : 0 ≤ ∑ i, ∑ x, |u i x| := by positivity
  unfold Lc; linarith

lemma eu_lip (u : I → C → ℝ) (i : I) (A B : Lot C) : |eu (u i) A - eu (u i) B| ≤ Lc u * dist A B := by
  have e : eu (u i) A - eu (u i) B = ∑ x, u i x * ((A : C → ℝ) x - (B : C → ℝ) x) := by
    simp only [eu, ← Finset.sum_sub_distrib, mul_sub]
  have h1 : |eu (u i) A - eu (u i) B| ≤ (∑ x, |u i x|) * dist A B := by
    rw [e, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := dist_le_pi_dist (A : C → ℝ) (B : C → ℝ) x
    rwa [Real.dist_eq] at this
  have h2 : ∑ x, |u i x| ≤ Lc u := by
    have := Finset.single_le_sum (f := fun i => ∑ x, |u i x|) (fun j _ => by positivity)
      (mem_univ i)
    unfold Lc; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

/-- Against a lottery b near B the margin is at most a continuous function. -/
lemma margin_le_ramp (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ) {ε : ℝ} (hε : 0 < ε)
    {b B : Lot C} (hb : dist b B < ε) (A : Lot C) : margin w u A b ≤
      ∑ i, w i * ramp (Lc u * ε) (eu (u i) A - eu (u i) B + Lc u * ε) := by
  have hL := Lc_pos u
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  have hp : 0 < Lc u * ε := mul_pos hL hε
  refine (sg_le_ramp hp _).trans (ramp_mono hp ?_)
  have h1 := (abs_le.mp (eu_lip u i b B)).1
  have h2 := mul_le_mul_of_nonneg_left hb.le hL.le
  linarith

omit [Fintype I] in
/-- The identity of Lemma 4 with the part around B, bounded by a function f that
    does not depend on the lottery of the part, for any bounded kernel k. -/
lemma fin_side (ν : Measure (Lot C)) [IsProbabilityMeasure ν] {k : Lot C → Lot C → ℝ}
    (hk : Measurable (Function.uncurry k)) {M : ℝ} (hkb : ∀ A b, |k A b| ≤ M)
    {ε : ℝ} (hε : 0 < ε) {B : Lot C} {f : Lot C → ℝ} (hf : Measurable f) {W : ℝ}
    (hfb : ∀ A, |f A| ≤ W) (hle : ∀ A b : Lot C, dist b B < ε → k A b ≤ f A)
    (hz : ∫ b, bump ε B b * ∫ A, k A b ∂ν ∂ν = 0) :
    0 ≤ (∫ b, bump ε B b ∂ν) * ∫ A, f A ∂ν := by
  rw [← hz, ← integral_mul_const]
  have hJ : Measurable fun b => ∫ A, k A b ∂ν := meas_inner ν hk
  have i1 : Integrable (fun b => bump ε B b * ∫ A, k A b ∂ν) ν := by
    refine int_bdd ν ((bump_cont ε B).measurable.mul hJ) (M := M) fun b => ?_
    rw [abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bump_le hε B b)).trans
      (abs_int_le ν fun A => hkb A b)
  have i2 : Integrable (bump ε B) ν := int_bdd ν (bump_cont ε B).measurable (M := 1) fun A =>
    abs_le.mpr ⟨by linarith [bump_nonneg ε B A], bump_le hε B A⟩
  refine integral_mono i1 (i2.mul_const _) fun b => ?_
  simp only
  by_cases hb : dist b B < ε
  · have i3 : Integrable (fun A => k A b) ν :=
      int_bdd ν (hk.comp (measurable_id.prodMk measurable_const)) fun A => hkb A b
    exact mul_le_mul_of_nonneg_left (integral_mono i3 (int_bdd ν hf hfb) fun A => hle A b hb)
      (bump_nonneg _ _ _)
  · rw [bump_far hε (not_lt.mp hb), zero_mul, zero_mul]

/-- One side of Proposition 5 at a lottery in the support, from the identity
    that the weighted part around B ties with the rest. -/
lemma support_side (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ)
    {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ)) {B : Lot C}
    (hz : ∀ n ε, 0 < ε → ∫ b, bump ε B b * ∫ A, (1 - bump ε B A) * margin w u A b
      ∂(μn n : Measure (Lot C)) ∂(μn n : Measure (Lot C)) = 0)
    (hB : ∀ ε, 0 < ε → 0 < (μ : Measure (Lot C)) (Metric.ball B ε)) :
    - ∑ i, w i * off μ (u i) B ≤ ∫ A, margin w u A B ∂(μ : Measure (Lot C)) := by
  have : CompactSpace (Lot C) := isCompact_iff_compactSpace.mp isCompact_simplex
  have hd : ∀ n, 0 < (dl n : ℝ) := fun n => by simp only [dl]; positivity
  have hL := Lc_pos u
  let W : ℝ := ∑ i, w i
  let R : ℝ → Lot C → ℝ := fun ε A => ∑ i, w i * ramp (Lc u * ε) (eu (u i) A - eu (u i) B + Lc u * ε)
  let f : ℝ → Lot C → ℝ := fun ε A => (1 - bump ε B A) * R ε A
  have hRc : ∀ ε, Continuous (R ε) := fun ε => continuous_finsetSum _ fun i _ =>
    ((ramp_cont _).comp (((eu_cont (u i)).sub continuous_const).add continuous_const)).const_mul _
  have hfc : ∀ ε, Continuous (f ε) := fun ε => (continuous_const.sub (bump_cont ε B)).mul (hRc ε)
  have hRb : ∀ ε A, |R ε A| ≤ W := fun ε A => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_of_le_one_right (hw i) (ramp_abs _ _)
  have hfb : ∀ ε, 0 < ε → ∀ A, |f ε A| ≤ W := fun ε hε A => by
    simp only [f]
    rw [abs_mul, abs_of_nonneg (by linarith [bump_le hε B A])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [bump_nonneg ε B A])).trans (hRb ε A)
  have hkm : ∀ ε, Measurable (Function.uncurry fun A b : Lot C =>
      (1 - bump ε B A) * margin w u A b) := fun ε => by
    have h1 : Measurable fun A : Lot C => 1 - bump ε B A :=
      measurable_const.sub (bump_cont ε B).measurable
    exact (h1.comp measurable_fst).mul (margin_meas2 w u)
  -- the bound for the limit, at each ε
  have key : ∀ ε, 0 < ε → 0 ≤ ∫ A, f ε A ∂(μ : Measure (Lot C)) := fun ε hε => by
    have hfin : ∀ n, 0 ≤ (∫ b, bump ε B b ∂(μn n : Measure (Lot C))) *
        ∫ A, f ε A ∂(μn n : Measure (Lot C)) := fun n =>
      fin_side _ (k := fun A b => (1 - bump ε B A) * margin w u A b) (M := ∑ i, |w i|)
        (hkm ε) (fun A b => by
            rw [abs_mul, abs_of_nonneg (by linarith [bump_le hε B A])]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (by linarith [bump_nonneg ε B A])).trans (abs_margin w u _ _))
        hε (hfc ε).measurable (hfb ε hε) (fun A b hb =>
        mul_le_mul_of_nonneg_left (margin_le_ramp w hw u hε hb A)
          (by linarith [bump_le hε B A])) (hz n ε hε)
    have hl := (tendsto_int hμ (bump_cont ε B)).mul (tendsto_int hμ (hfc ε))
    exact (mul_nonneg_iff_of_pos_left (bump_int_pos (μ : Measure (Lot C)) hε (hB ε hε))).mp
      (ge_of_tendsto' hl hfin)
  -- the limit as ε → 0
  let F : Lot C → ℝ := fun A => ∑ i, w i * (sg (eu (u i) A - eu (u i) B) +
    (H (u i) B \ {B}).indicator (fun _ => 1) A)
  have hlim : ∀ A, Tendsto (fun n => f (dl n) A) atTop (𝓝 (F A)) := fun A => by
    by_cases hA : A = B
    · subst hA
      have : F A = 0 := by simp [F, sg]
      rw [this]
      refine tendsto_const_nhds.congr fun n => ?_
      simp [f, bump_self]
    have h1 : Tendsto (fun n => Lc u * (dl n : ℝ)) atTop (𝓝 0) := by
      simpa [mul_comm] using tendsto_dl (Lc u)
    have hR : Tendsto (fun n => R (dl n) A) atTop (𝓝 (F A)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
      refine tendsto_const_nhds.congr' ?_
      rcases lt_trichotomy (eu (u i) A) (eu (u i) B) with h | h | h
      · have hi : A ∉ H (u i) B \ {B} := fun h' => h.ne h'.1
        filter_upwards [h1.eventually (gt_mem_nhds
          (show 0 < (eu (u i) B - eu (u i) A) / 2 by linarith))] with n hn
        rw [Set.indicator_of_notMem hi, ramp_neg_one (mul_pos hL (hd n)) (by linarith), sg,
          ite_eq_right (by linarith), ite_eq_left (by linarith), add_zero]
      · have hi : A ∈ H (u i) B \ {B} := ⟨h, hA⟩
        refine Eventually.of_forall fun n => ?_
        have hp := mul_pos hL (hd n)
        have h2 : 0 ≤ eu (u i) A - eu (u i) B + Lc u * (dl n : ℝ) := by linarith
        show sg (eu (u i) A - eu (u i) B) + (H (u i) B \ {B}).indicator (fun _ => 1) A = ramp _ _
        rw [Set.indicator_of_mem hi, ramp_one hp h2, h, sub_self]
        simp [sg]
      · have hi : A ∉ H (u i) B \ {B} := fun h' => h.ne' h'.1
        refine Eventually.of_forall fun n => ?_
        have hp := mul_pos hL (hd n)
        have h2 : 0 ≤ eu (u i) A - eu (u i) B + Lc u * (dl n : ℝ) := by linarith
        show sg (eu (u i) A - eu (u i) B) + (H (u i) B \ {B}).indicator (fun _ => 1) A = ramp _ _
        rw [Set.indicator_of_notMem hi, ramp_one hp h2, sg, ite_eq_left (by linarith), add_zero]
    refine hR.congr' ?_
    have h0 : Tendsto (fun n => (dl n : ℝ)) atTop (𝓝 0) := by simpa using tendsto_dl 1
    filter_upwards [h0.eventually (gt_mem_nhds (dist_pos.mpr hA))] with n hn
    simp only [f]
    rw [bump_far (hd n) hn.le, sub_zero, one_mul]
  have hconv := tendsto_integral_of_dominated_convergence (μ := (μ : Measure (Lot C))) (fun _ => W)
    (fun n => (hfc (dl n)).aestronglyMeasurable) (integrable_const W)
    (fun n => Eventually.of_forall fun A => hfb _ (hd n) A) (Eventually.of_forall hlim)
  have h0 := ge_of_tendsto' hconv fun n => key _ (hd n)
  have hms : ∀ i, Integrable (fun A : Lot C => sg (eu (u i) A - eu (u i) B))
      (μ : Measure (Lot C)) := fun i =>
    int_bdd _ (measurable_sg.comp ((measurable_eu (u i)).sub_const _)) fun A => abs_sg _
  have hSm : ∀ i, MeasurableSet (H (u i) B \ {B}) := fun i =>
    (measurableSet_H _ _).diff (measurableSet_singleton B)
  have hin : ∀ i, Integrable ((H (u i) B \ {B}).indicator fun _ => (1 : ℝ))
      (μ : Measure (Lot C)) := fun i => (integrable_const _).indicator (hSm i)
  have e : ∫ A, F A ∂(μ : Measure (Lot C)) = ∫ A, margin w u A B ∂(μ : Measure (Lot C)) +
      ∑ i, w i * off μ (u i) B := by
    have hmi : ∀ i, Integrable (fun A : Lot C => w i * (sg (eu (u i) A - eu (u i) B) +
        (H (u i) B \ {B}).indicator (fun _ => 1) A)) (μ : Measure (Lot C)) := fun i =>
      ((hms i).add (hin i)).const_mul _
    simp only [F, margin]
    rw [integral_finsetSum _ fun i _ => hmi i,
      integral_finsetSum _ fun i _ => (hms i).const_mul _, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_add (hms i) (hin i),
      integral_indicator_const _ (hSm i), smul_eq_mul, mul_one, off]
    ring
  linarith

lemma eu_neg (u : C → ℝ) (A : C → ℝ) : eu (-u) A = - eu u A := by
  simp [eu, Finset.sum_neg_distrib]

lemma margin_neg (w : I → ℝ) (u : I → C → ℝ) (A B : C → ℝ) :
    margin w (fun i => -u i) A B = - margin w u A B := by
  unfold margin
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eu_neg, eu_neg, show -eu (u i) A - -eu (u i) B = -(eu (u i) A - eu (u i) B) by ring, sg_neg]
  ring

lemma off_neg (μ : ProbabilityMeasure (Lot C)) (u : C → ℝ) (B : Lot C) :
    off μ (-u) B = off μ u B := by
  have : H (-u) B = H u B := by
    ext A
    simp [H, eu_neg]
  rw [off, off, this]

/-- **Proposition 5 and its remark, in the support.** At any lottery in the
    support the margin of the limit is at most the mass on the voters'
    indifference lines through it, away from it. -/
theorem prop5_support (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ) {G : ℕ → Set (Lot C)}
    {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hG : ∀ n, (μn n : Measure (Lot C)) (G n)ᶜ = 0)
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot C))) {B : Lot C}
    (hB : ∀ ε, 0 < ε → 0 < (μ : Measure (Lot C)) (Metric.ball B ε)) :
    |∫ A, margin w u A B ∂(μ : Measure (Lot C))| ≤ ∑ i, w i * off μ (u i) B := by
  have hz : ∀ n ε, 0 < ε → ∫ b, bump ε B b * ∫ A, (1 - bump ε B A) * margin w u A b
      ∂(μn n : Measure (Lot C)) ∂(μn n : Measure (Lot C)) = 0 := fun n ε hε =>
    part_smooth _ (margin_meas2 w u) (fun A B => abs_margin w u A B)
      (fun A B => margin_anti w u A B) (hG n) (hn n) (bump_cont ε B).measurable
      (bump_nonneg ε B) (bump_le hε B)
  have h1 := support_side w hw u hμ hz hB
  have h2 := support_side w hw (fun i => -u i) hμ (fun n ε hε => by
    simp only [margin_neg, mul_neg, integral_neg, hz n ε hε, neg_zero]) hB
  simp only [margin_neg, integral_neg, off_neg] at h2
  exact abs_le.mpr ⟨h1, by linarith⟩

/-- A pure candidate. -/
noncomputable def pure [DecidableEq C] (x : C) : Lot C := ⟨Pi.single x 1, fun y => by
  by_cases h : y = x
  · subst h; simp
  · simp [Pi.single_eq_of_ne h], by simp⟩

lemma eu_pure [DecidableEq C] (u : C → ℝ) (x : C) : eu u (pure x) = u x := by
  simp [eu, pure, Pi.single_apply]

lemma pure_inj [DecidableEq C] : Function.Injective (pure (C := C)) := fun x y h => by
  by_contra hxy
  have := congr_fun (congrArg Subtype.val h) x
  simp [pure, Pi.single_eq_of_ne hxy] at this

/-- **Proposition 5, the lower bound at every candidate**, in the support or
    not, in general position. -/
theorem prop5_lower [DecidableEq C] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ)
    (hu : ∀ i, Function.Injective (u i)) {G : ℕ → Set (Lot C)} (hfill : Fills G)
    {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hG : ∀ n, (μn n : Measure (Lot C)) (G n)ᶜ = 0)
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot C))) (v : C) :
    - ∑ i, w i * off μ (u i) (pure v) ≤ ∫ A, margin w u A (pure v) ∂(μ : Measure (Lot C)) := by
  by_cases hB : ∀ ε, 0 < ε → 0 < (μ : Measure (Lot C)) (Metric.ball (pure v) ε)
  · exact (abs_le.mp (prop5_support w hw u hμ hG hn hB)).1
  push Not at hB
  obtain ⟨ε, hε, h⟩ := hB
  have h0 : (μ : Measure (Lot C)).real {pure v} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))
      (nonpos_iff_eq_zero.mp h)
  by_cases hy : ∃ y, y ≠ v
  · obtain ⟨y, hy⟩ := hy
    have h1 := prop2_one w hw u hfill hμ hn (pure v) (pure y) fun i _ h => by
      rw [eu_pure, eu_pure] at h
      exact hy (hu i h)
    refine le_trans ?_ h1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mass_H, h0, zero_add, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have := (abs_le.mp (abs_sg (eu (u i) (pure y) - eu (u i) (pure v)))).1
    nlinarith [off_nonneg μ (u i) (pure v)]
  · push Not at hy
    have e : ∀ A : Lot C, margin w u A (pure v) = 0 := fun A => by
      have hA : A = pure v := Subtype.ext (funext fun x => by
        have h1 := A.2.2
        rw [Finset.sum_eq_single v (fun b _ hb => absurd (hy b) hb) (by simp)] at h1
        rw [hy x, h1]; simp [pure])
      rw [hA]; simp [margin, sg]
    simp only [e, integral_zero]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (off_nonneg _ _ _))

/-- **Corollary 6.** In general position, if the limit puts no mass on the
    indifference lines through the candidates, away from the candidates, no
    lottery beats it. Only voters with positive weight matter. -/
theorem cor6 [DecidableEq C] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ)
    (hu : ∀ i, Function.Injective (u i)) {G : ℕ → Set (Lot C)} (hfill : Fills G)
    {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hG : ∀ n, (μn n : Measure (Lot C)) (G n)ᶜ = 0)
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot C)))
    (h0 : ∀ v i, w i * off μ (u i) (pure v) = 0) : IsMaximal w u (μ : Measure (Lot C)) := by
  rw [isMaximal_iff]
  intro B
  by_cases hB : ∃ v, B = pure v
  · obtain ⟨v, rfl⟩ := hB
    have := prop5_lower w hw u hu hfill hμ hG hn v
    simpa [h0] using this
  · exact cor3 w hw u hu hfill hμ hn B fun v h => hB ⟨v, Subtype.ext h⟩

/-! ### Theorem 7: three candidates -/

lemma small {K : Type*} [Finite K] (a c : K → ℝ) (hc : ∀ k, 0 < c k) :
    ∃ t : ℝ, 0 < t ∧ ∀ k, |t * a k| < c k := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k, |t * a k| < c k := eventually_all.mpr fun k => by
    have : Tendsto (fun t : ℝ => |t * a k|) (𝓝 0) (𝓝 |0 * a k|) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_mul, abs_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (hc k))
  obtain ⟨t, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

lemma sg_pert {s a b : ℝ} (hs : 0 < s) (h : |b| < |a|) : sg (s * (a + b)) = sg a := by
  have hb := abs_lt.mp h
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [abs_of_neg ha] at hb
    have : s * (a + b) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
    simp [sg, this, this.not_gt, ha, ha.not_gt]
  · subst ha; rw [abs_zero] at h; exact absurd h (abs_nonneg b).not_gt
  · rw [abs_of_pos ha] at hb
    have : 0 < s * (a + b) := mul_pos hs (by linarith)
    simp [sg, this, ha]

/-- No two voters have parallel indifference lines. -/
def NonParallel (u : I → Fin 3 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ e : Fin 3 → ℝ, ∑ x, e x = 0 → eu (u i) e = 0 → eu (u j) e = 0 → e = 0

lemma eu_comb (u : C → ℝ) (s t : ℝ) (e f : C → ℝ) :
    eu u (fun x => s * (e x + t * f x)) = s * (eu u e + t * eu u f) := by
  simp only [eu, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- At an interior lottery the margin of the limit is at least voter i's weight
    times the mass on voter i's line. -/
lemma interior_line [DecidableEq I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → Fin 3 → ℝ)
    (hu : ∀ i, Function.Injective (u i)) (hp : NonParallel u) {G : ℕ → Set (Lot (Fin 3))}
    (hfill : Fills G) {μn : ℕ → ProbabilityMeasure (Lot (Fin 3))}
    {μ : ProbabilityMeasure (Lot (Fin 3))} (hμ : Tendsto μn atTop (𝓝 μ))
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot (Fin 3))))
    (B : Lot (Fin 3)) (hB : ∀ x, 0 < (B : Fin 3 → ℝ) x) (i : I) :
    w i * (μ : Measure (Lot (Fin 3))).real (H (u i) B) ≤
      ∫ A, margin w u A B ∂(μ : Measure (Lot (Fin 3))) := by
  -- e along the line of voter i, f across it
  let e : Fin 3 → ℝ := ![u i 1 - u i 2, u i 2 - u i 0, u i 0 - u i 1]
  let f : Fin 3 → ℝ := ![1, -1, 0]
  have he0 : ∑ x, e x = 0 := by simp [e, Fin.sum_univ_three]
  have hf0 : ∑ x, f x = 0 := by simp [f, Fin.sum_univ_three]
  have hei : eu (u i) e = 0 := by simp [eu, e, Fin.sum_univ_three]; ring
  have hne : e ≠ 0 := fun h => by
    have h0 := congr_fun h 0
    simp only [e, Matrix.cons_val_zero, Pi.zero_apply] at h0
    exact absurd (hu i (sub_eq_zero.mp h0)) (by decide)
  have hfi : eu (u i) f ≠ 0 := fun h => by
    have h' : u i 0 - u i 1 = 0 := by
      simp [eu, f, Fin.sum_univ_three] at h
      linarith
    exact absurd (hu i (sub_eq_zero.mp h')) (by decide)
  have hej : ∀ j, j ≠ i → eu (u j) e ≠ 0 := fun j hj h => hne (hp i j hj.symm e he0 hei h)
  obtain ⟨t, ht, htj⟩ := small (fun j => eu (u j) f) (fun j => if j = i then 1 else |eu (u j) e|)
    fun j => by
      by_cases h : j = i
      · simp [h]
      · simpa [h] using hej j h
  have htj' : ∀ j, j ≠ i → |t * eu (u j) f| < |eu (u j) e| := fun j hj => by
    simpa [hj] using htj j
  have main : ∀ τ : ℝ, (τ = t ∨ τ = -t) →
      |∑ j, w j * ((μ : Measure (Lot (Fin 3))).real (H (u j) B) *
        (if j = i then sg (τ * eu (u i) f) else sg (eu (u j) e)))| ≤
        ∫ A, margin w u A B ∂(μ : Measure (Lot (Fin 3))) := fun τ hτ => by
    have hτ0 : τ ≠ 0 := by rcases hτ with h | h <;> rw [h] <;> [exact ht.ne'; exact neg_ne_zero.mpr ht.ne']
    have hτj : ∀ j, j ≠ i → |τ * eu (u j) f| < |eu (u j) e| := fun j hj => by
      rcases hτ with h | h <;> rw [h]
      · exact htj' j hj
      · rw [neg_mul, abs_neg]; exact htj' j hj
    obtain ⟨s, hs, hsB⟩ := small (fun x => e x + τ * f x) (B : Fin 3 → ℝ) hB
    have hsum : ∑ x, s * (e x + τ * f x) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, he0, hf0]; ring
    have hsgn : ∀ j, sg (eu (u j) fun x => s * (e x + τ * f x)) =
        if j = i then sg (τ * eu (u i) f) else sg (eu (u j) e) := fun j => by
      rw [eu_comb]
      by_cases h : j = i
      · subst h
        rw [ite_eq_left rfl, hei, zero_add]
        have := sg_pert (a := τ * eu (u j) f) (b := 0) hs (by
          rw [abs_zero]; exact abs_pos.mpr (mul_ne_zero hτ0 hfi))
        rwa [add_zero] at this
      · rw [ite_eq_right h]
        exact sg_pert hs (hτj j h)
    have h2 := prop2 w hw u hfill hμ hn B (fun x => s * (e x + τ * f x))
      ⟨fun x => by
        have := (abs_lt.mp (hsB x)).1
        simp only [Pi.add_apply]; linarith, by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, B.2.2, add_zero]⟩
      ⟨fun x => by
        have := (abs_lt.mp (hsB x)).2
        simp only [Pi.sub_apply]; linarith, by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, B.2.2, sub_zero]⟩
      fun j _ h => by
        rw [eu_comb] at h
        rcases mul_eq_zero.mp h with h | h
        · exact hs.ne' h
        · by_cases hj : j = i
          · subst hj
            rw [hei, zero_add] at h
            exact mul_ne_zero hτ0 hfi h
          · have h3 := hτj j hj
            rw [eq_neg_of_add_eq_zero_left h, abs_neg] at h3
            exact lt_irrefl _ h3
    simp only [hsgn] at h2
    exact h2
  have a1 := main t (Or.inl rfl)
  have a2 := main (-t) (Or.inr rfl)
  rw [← Finset.add_sum_erase _ _ (mem_univ i)] at a1 a2
  have er : ∀ τ : ℝ, ∑ j ∈ univ.erase i, w j * ((μ : Measure (Lot (Fin 3))).real (H (u j) B) *
      (if j = i then sg (τ * eu (u i) f) else sg (eu (u j) e))) =
      ∑ j ∈ univ.erase i, w j * ((μ : Measure (Lot (Fin 3))).real (H (u j) B) *
        sg (eu (u j) e)) := fun τ => sum_congr rfl fun j hj => by
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [er, ite_eq_left rfl] at a1 a2
  rw [neg_mul, sg_neg] at a2
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  have hsg : sg (t * eu (u i) f) = 1 ∨ sg (t * eu (u i) f) = -1 := by
    rcases lt_or_gt_of_ne (mul_ne_zero ht.ne' hfi) with h | h
    · right; simp [sg, h, h.not_gt]
    · left; simp [sg, h]
  rcases hsg with h | h <;> rw [h] at b1 b2 <;> linarith [b1.1, b1.2, b2.1, b2.2]

lemma eu_sub (u : C → ℝ) (A B : C → ℝ) : eu u (A - B) = eu u A - eu u B := by
  simp [eu, mul_sub, Finset.sum_sub_distrib]

/-- A set with at most one point, none of them an atom, is null. -/
lemma null_of_subsingleton {X : Type*} [MeasurableSpace X] (μ : Measure X) {S : Set X}
    (hS : S.Subsingleton) (h : ∀ B ∈ S, μ {B} = 0) : μ S = 0 := by
  rcases hS.eq_empty_or_singleton with e | ⟨B, e⟩
  · rw [e, measure_empty]
  · rw [e]; exact h B (by rw [e]; rfl)

/-- **Theorem 7.** Three candidates, general position, no parallel indifference
    lines: if the limit has no atoms other than at the candidates, it is a
    maximal lottery-lottery. -/
theorem thm7 [DecidableEq I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → Fin 3 → ℝ)
    (hu : ∀ i, Function.Injective (u i)) (hp : NonParallel u) {G : ℕ → Set (Lot (Fin 3))}
    (hfill : Fills G) {μn : ℕ → ProbabilityMeasure (Lot (Fin 3))}
    {μ : ProbabilityMeasure (Lot (Fin 3))} (hμ : Tendsto μn atTop (𝓝 μ))
    (hG : ∀ n, (μn n : Measure (Lot (Fin 3))) (G n)ᶜ = 0)
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot (Fin 3))))
    (hat : ∀ B : Lot (Fin 3), (∀ v, B ≠ pure v) → (μ : Measure (Lot (Fin 3))) {B} = 0) :
    IsMaximal w u (μ : Measure (Lot (Fin 3))) := by
  refine cor6 w hw u hu hfill hμ hG hn ?_
  set m : Measure (Lot (Fin 3)) := (μ : Measure (Lot (Fin 3)))
  let h : Lot (Fin 3) → ℝ := fun B => ∫ A, margin w u A B ∂m
  let L : Fin 3 × I → Set (Lot (Fin 3)) := fun k => H (u k.2) (pure k.1) \ {pure k.1}
  let V : Finset (Lot (Fin 3)) := univ.map ⟨pure, pure_inj⟩
  have hV : ∀ B, B ∉ (V : Set (Lot (Fin 3))) ↔ ∀ v, B ≠ pure v := fun B => by
    simp [V, eq_comm]
  have hLm : ∀ k, MeasurableSet (L k) := fun k =>
    (measurableSet_H _ _).diff (measurableSet_singleton _)
  -- the lines contain no other candidate
  have hLV : ∀ k, ∀ B ∈ L k, ∀ v, B ≠ pure v := fun k B hB v e => by
    subst e
    have h1 : eu (u k.2) (pure v) = eu (u k.2) (pure k.1) := hB.1
    rw [eu_pure, eu_pure] at h1
    exact hB.2 (by rw [hu _ h1]; rfl)
  have hLat : ∀ k, ∀ B ∈ L k, m {B} = 0 := fun k B hB => hat B (hLV k B hB)
  -- two of them meet in a null set
  have hpair : ∀ k k', k ≠ k' → m (L k ∩ L k') = 0 := fun k k' hkk => by
    refine null_of_subsingleton m (fun A hA B hB => ?_) fun B hB => hLat k B hB.1
    by_cases hi : k.2 = k'.2
    · have h1 : eu (u k.2) A = eu (u k.2) (pure k.1) := hA.1.1
      have h2 : eu (u k'.2) A = eu (u k'.2) (pure k'.1) := hA.2.1
      rw [← hi, h1, eu_pure, eu_pure] at h2
      exact absurd (Prod.ext (hu _ h2) hi) hkk
    · have h1 : eu (u k.2) A = eu (u k.2) (pure k.1) := hA.1.1
      have h2 : eu (u k'.2) A = eu (u k'.2) (pure k'.1) := hA.2.1
      have h3 : eu (u k.2) B = eu (u k.2) (pure k.1) := hB.1.1
      have h4 : eu (u k'.2) B = eu (u k'.2) (pure k'.1) := hB.2.1
      have := hp _ _ hi ((A : Fin 3 → ℝ) - B)
        (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, A.2.2, B.2.2, sub_self])
        (by rw [eu_sub, h1, h3, sub_self]) (by rw [eu_sub, h2, h4, sub_self])
      exact Subtype.ext (sub_eq_zero.mp this)
  -- each meets the edges in a null set
  have hedge : ∀ k x, m (L k ∩ {B | (B : Fin 3 → ℝ) x = 0}) = 0 := fun k x => by
    refine null_of_subsingleton m (fun A hA B hB => ?_) fun B hB => hLat k B hB.1
    have h1 : eu (u k.2) A = eu (u k.2) (pure k.1) := hA.1.1
    have h3 : eu (u k.2) B = eu (u k.2) (pure k.1) := hB.1.1
    have h5 : (A : Fin 3 → ℝ) x = 0 := hA.2
    have h6 : (B : Fin 3 → ℝ) x = 0 := hB.2
    have h7 : eu (u k.2) A = eu (u k.2) B := h1.trans h3.symm
    have sA := A.2.2
    have sB := B.2.2
    simp only [eu, Fin.sum_univ_three] at h7 sA sB
    have d01 : u k.2 0 - u k.2 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hu _ h) (by decide)
    have d02 : u k.2 0 - u k.2 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hu _ h) (by decide)
    have d12 : u k.2 1 - u k.2 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hu _ h) (by decide)
    have fin : (A : Fin 3 → ℝ) 0 = (B : Fin 3 → ℝ) 0 ∧ (A : Fin 3 → ℝ) 1 = (B : Fin 3 → ℝ) 1 ∧
        (A : Fin 3 → ℝ) 2 = (B : Fin 3 → ℝ) 2 := by
      generalize (A : Fin 3 → ℝ) = a at *
      generalize (B : Fin 3 → ℝ) = b at *
      fin_cases x
      · simp only [Fin.zero_eta] at h5 h6
        have : (u k.2 1 - u k.2 2) * (a 1 - b 1) = 0 := by
          have e1 : a 2 = 1 - a 1 := by linarith
          have e2 : b 2 = 1 - b 1 := by linarith
          rw [h5, h6, e1, e2] at h7; linarith
        have := (mul_eq_zero.mp this).resolve_left d12
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [Fin.mk_one] at h5 h6
        have : (u k.2 0 - u k.2 2) * (a 0 - b 0) = 0 := by
          have e1 : a 2 = 1 - a 0 := by linarith
          have e2 : b 2 = 1 - b 0 := by linarith
          rw [h5, h6, e1, e2] at h7; linarith
        have := (mul_eq_zero.mp this).resolve_left d02
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [Fin.reduceFinMk] at h5 h6
        have : (u k.2 0 - u k.2 1) * (a 0 - b 0) = 0 := by
          have e1 : a 1 = 1 - a 0 := by linarith
          have e2 : b 1 = 1 - b 0 := by linarith
          rw [h5, h6, e1, e2] at h7; linarith
        have := (mul_eq_zero.mp this).resolve_left d01
        exact ⟨by linarith, by linarith, by linarith⟩
    refine Subtype.ext (funext fun y => ?_)
    fin_cases y
    exacts [fin.1, fin.2.1, fin.2.2]
  -- the bound away from the candidates
  let c : Fin 3 × I → ℝ := fun k => w k.2 * m.real (H (u k.2) (pure k.1))
  let S : Lot (Fin 3) → ℝ := fun B => ∑ k, (L k).indicator (fun _ => c k) B
  have hae : ∀ᵐ B ∂m, (∀ k k', k ≠ k' → B ∉ L k ∩ L k') ∧
      ∀ k x, B ∉ L k ∩ {B | (B : Fin 3 → ℝ) x = 0} := by
    refine Filter.Eventually.and ?_ ?_
    · refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun k' => ?_
      by_cases hkk : k = k'
      · exact Eventually.of_forall fun _ h' => absurd hkk h'
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hpair k k' hkk)] with B hB _
        exact hB
    · exact ae_all_iff.mpr fun k => ae_all_iff.mpr fun x =>
        measure_eq_zero_iff_ae_notMem.mp (hedge k x)
  have hbound : ∀ᵐ B ∂m, B ∈ (V : Set (Lot (Fin 3)))ᶜ → S B ≤ h B := by
    filter_upwards [hae] with B hB hBV
    by_cases hk : ∃ k, B ∈ L k
    · obtain ⟨k, hk⟩ := hk
      have e : S B = c k := by
        simp only [S]
        rw [Finset.sum_eq_single k (fun k' _ hkk => Set.indicator_of_notMem
          (fun h' => hB.1 k' k hkk ⟨h', hk⟩) _) (by simp), Set.indicator_of_mem hk]
      have hH : H (u k.2) (pure k.1) = H (u k.2) B := by
        have h1 : eu (u k.2) B = eu (u k.2) (pure k.1) := hk.1
        ext A
        simp only [H, Set.mem_ofPred_eq, h1]
      rw [e]
      simp only [c, hH]
      exact interior_line w hw u hu hp hfill hμ hn B
        (fun x => (B.2.1 x).lt_of_ne' fun h' => hB.2 k x ⟨hk, h'⟩) k.2
    · push Not at hk
      have e : S B = 0 := Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (hk k) _
      rw [e]
      exact cor3 w hw u hu hfill hμ hn B fun v h' => (hV B).mp hBV v (Subtype.ext h')
  -- the accounting
  have hhm : Measurable h := meas_inner m (margin_meas2 w u)
  have hhi : Integrable h m := int_bdd m hhm fun B => abs_int_le m fun A => abs_margin w u A B
  have hSi : Integrable S m := integrable_finsetSum _ fun k _ =>
    (integrable_const _).indicator (hLm k)
  have hVm : MeasurableSet (V : Set (Lot (Fin 3))) := V.finite_toSet.measurableSet
  have hzero : ∫ B, h B ∂m = 0 := anti_zero m (margin_meas2 w u)
    (fun A B => abs_margin w u A B) fun A B => margin_anti w u A B
  rw [← integral_add_compl hVm hhi] at hzero
  have hVsum : ∫ B in (V : Set (Lot (Fin 3))), h B ∂m = ∑ v, m.real {pure v} * h (pure v) := by
    rw [setIntegral_finset V hhi.integrableOn, Finset.sum_map]
    rfl
  have hSint : ∫ B in (V : Set (Lot (Fin 3)))ᶜ, S B ∂m = ∑ k, c k * off μ (u k.2) (pure k.1) := by
    have e : ∀ B, (V : Set (Lot (Fin 3)))ᶜ.indicator S B = S B := fun B => by
      by_cases hB : B ∈ (V : Set (Lot (Fin 3)))ᶜ
      · rw [Set.indicator_of_mem hB]
      · rw [Set.indicator_of_notMem hB]
        refine (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hk => hB ?_) _).symm
        exact (hV B).mpr (hLV k B hk)
    rw [← integral_indicator hVm.compl, integral_congr_ae (Eventually.of_forall e)]
    simp only [S]
    rw [integral_finsetSum _ fun k _ => (integrable_const _).indicator (hLm k)]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (hLm k), smul_eq_mul, mul_comm]
    rfl
  have hge : ∑ k, c k * off μ (u k.2) (pure k.1) ≤ ∫ B in (V : Set (Lot (Fin 3)))ᶜ, h B ∂m := by
    rw [← hSint]
    exact setIntegral_mono_on_ae hSi.integrableOn hhi.integrableOn hVm.compl hbound
  have hlow : - ∑ k : Fin 3 × I, m.real {pure k.1} * (w k.2 * off μ (u k.2) (pure k.1)) ≤
      ∑ v, m.real {pure v} * h (pure v) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ∑ i, m.real {pure v} * (w i * off μ (u i) (pure v)) =
        m.real {pure v} * ∑ i, w i * off μ (u i) (pure v) := by rw [Finset.mul_sum]
    show - ∑ i, m.real {pure v} * (w i * off μ (u i) (pure v)) ≤ _
    rw [e, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (prop5_lower w hw u hu hfill hμ hG hn v) measureReal_nonneg
  have hsq : ∑ k : Fin 3 × I, w k.2 * off μ (u k.2) (pure k.1) ^ 2 ≤ 0 := by
    have e : ∑ k : Fin 3 × I, w k.2 * off μ (u k.2) (pure k.1) ^ 2 =
        ∑ k, c k * off μ (u k.2) (pure k.1) -
          ∑ k : Fin 3 × I, m.real {pure k.1} * (w k.2 * off μ (u k.2) (pure k.1)) := by
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [c, m]
      rw [mass_H]
      ring
    rw [e]
    rw [hVsum] at hzero
    linarith
  intro v i
  have hnn : ∀ k ∈ (univ : Finset (Fin 3 × I)), 0 ≤ w k.2 * off μ (u k.2) (pure k.1) ^ 2 :=
    fun k _ => mul_nonneg (hw _) (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hsq (Finset.sum_nonneg hnn))
    (v, i) (mem_univ _)
  rcases mul_eq_zero.mp h1 with h2 | h2
  · simp only at h2
    rw [h2, zero_mul]
  · have h3 : off μ (u i) (pure v) = 0 := by simpa using h2
    rw [h3, mul_zero]

end LotterySupport
