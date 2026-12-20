/-
  The leader rule with memory in continuous time: *The Leader Rule with Memory as Fictitious Play*
  (`notes/alignment/leader-rule-fictitious-play.md`, Section 2, Propositions 1 and 2).

  The scores Z move continuously. With L the highest and R the second highest candidate, Z_L grows at the rate
  m_LR and every other Z_x at the rate m_xL (`Play`). The scores are absolutely continuous and have these rates
  at almost every time; nothing is assumed on ties, which may last and may involve three candidates or more.

  * `top_two`: the sum of the two highest scores is constant, c (Proposition 1 (1)).
  * `margins`: the margins U_x of x summed over the past leaders satisfy U_x(t) + min(Z_x(0), c/2) =
    min(Z_x(t), c/2). So the sum is c/2 for the leader and at most c/2 for the others (`leader_highest`,
    Proposition 1 (2)): the leader is a candidate with the highest U, as in fictitious play.
  * `margin_le`: the margin of x against the lottery of past leaders is at most (c/2 − min(Z_x(0), c/2))/t
    (Proposition 2).
  * `distance`: so that lottery is within a constant over t of a maximal lottery, and `tends`: if there is only one
    maximal lottery, the frequencies of the leaders converge to it.

  The proof. At almost every time the functions have derivatives. A function that lies below another and touches
  it at t has the same derivative there. The sum of the scores of L and R at t lies below the sum of the two
  highest, so this sum has the derivative m_LR + m_RL = 0. And min(Z_x, c/2) lies below Z_x and below c/2 and
  touches the first if x does not lead and the second if x leads.

  * `correction`: the bonus of a candidate divided by the time tends to zero, if the one maximal lottery gives
    somebody else a positive chance. While x is above c/2 only x leads, so the time in which another candidate y
    led stands still; as the share of y tends to a positive number, x has been above c/2 only for a short time
    against t.

  * `no_play`: not every start has a play. If all scores are equal, no margin is zero and a lottery with positive
    chances has margin zero against every candidate, the identity keeps every score in place, while the leader
    would have to move; a cycle of three is the first case (`no_play_cycle`).

  Which starts have a play, for three candidates in a cycle, is in `LeaderPlayExists.lean`.
-/
module

public import Mathlib
public import Strategy.MeanMemoryPlay
public import Alignment.DistanceToMaximal

@[expose] public section

open Finset Filter Topology MeasureTheory ClonesMaximal

namespace ContinuousLeader

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A play in continuous time: L leads and R is second. -/
structure Play (m : C → C → ℝ) (Z : ℝ → C → ℝ) (L R : ℝ → C) : Prop where
  ac : ∀ x T, 0 ≤ T → AbsolutelyContinuousOnInterval (fun t => Z t x) 0 T
  ne : ∀ t, 0 ≤ t → L t ≠ R t
  first : ∀ t, 0 ≤ t → Z t (R t) ≤ Z t (L t)
  second : ∀ t, 0 ≤ t → ∀ x, x ≠ L t → Z t x ≤ Z t (R t)
  moves : ∀ᵐ t : ℝ, 0 ≤ t → ∀ x,
    HasDerivAt (fun s => Z s x) (if x = L t then m (L t) (R t) else m x (L t)) t

/-- If f lies below g and touches it at t, the derivatives agree. -/
lemma touch {f g : ℝ → ℝ} {a b t : ℝ} (hfg : ∀ s, f s ≤ g s) (ht : f t = g t)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) : a = b := by
  have h : IsLocalMin (fun s => g s - f s) t := Filter.Eventually.of_forall fun s => by
    change g t - f t ≤ g s - f s
    rw [ht, sub_self]; exact sub_nonneg.2 (hfg s)
  have := h.hasDerivAt_eq_zero (hg.fun_sub hf)
  linarith

variable {m : C → C → ℝ} {Z : ℝ → C → ℝ} {L R : ℝ → C}

/-- The sum of the two highest scores. -/
noncomputable def top (Z : ℝ → C → ℝ) (h : (univ : Finset C).offDiag.Nonempty) (t : ℝ) : ℝ :=
  (univ : Finset C).offDiag.sup' h fun p => Z t p.1 + Z t p.2

lemma pairs (h : Play m Z L R) : (univ : Finset C).offDiag.Nonempty :=
  ⟨(L 0, R 0), mem_offDiag.2 ⟨mem_univ _, mem_univ _, h.ne 0 le_rfl⟩⟩

omit [DecidableEq C] in
lemma pair_le (hne : (univ : Finset C).offDiag.Nonempty) (t : ℝ) {a b : C} (hab : a ≠ b) :
    Z t a + Z t b ≤ top Z hne t :=
  le_sup' (f := fun p : C × C => Z t p.1 + Z t p.2) (b := (a, b))
    (mem_offDiag.2 ⟨mem_univ a, mem_univ b, hab⟩)

lemma top_eq (h : Play m Z L R) {t : ℝ} (ht : 0 ≤ t) :
    top Z (pairs h) t = Z t (L t) + Z t (R t) := by
  refine le_antisymm (sup'_le _ _ fun p hp => ?_)
    (pair_le (pairs h) t (h.ne t ht))
  have hp' := (mem_offDiag.1 hp).2.2
  have all : ∀ x, Z t x ≤ Z t (L t) := fun x => by
    by_cases hx : x = L t
    · rw [hx]
    · exact (h.second t ht x hx).trans (h.first t ht)
  by_cases h1 : p.1 = L t
  · have := h.second t ht p.2 fun e => hp' (h1.trans e.symm)
    rw [h1]; linarith
  · linarith [h.second t ht p.1 h1, all p.2]

lemma ac_max {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) : AbsolutelyContinuousOnInterval (f ⊔ g) a b := by
  have h := (MeanMemory.ac_min hf.fun_neg hg.fun_neg).fun_neg
  convert h using 1
  funext t
  simp [← max_neg_neg]

lemma top_ac (h : Play m Z L R) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (top Z (pairs h)) 0 T := by
  have h1 : AbsolutelyContinuousOnInterval
      ((univ : Finset C).offDiag.sup' (pairs h) fun p t => Z t p.1 + Z t p.2) 0 T :=
    sup'_induction (pairs h) (fun p t => Z t p.1 + Z t p.2)
      (p := fun f : ℝ → ℝ => AbsolutelyContinuousOnInterval f 0 T)
      (fun _ hf _ hg => ac_max hf hg) fun p _ => (h.ac p.1 T hT).fun_add (h.ac p.2 T hT)
  convert h1 using 1
  funext t
  simp [top, Finset.sup'_apply]

/-- **Proposition 1 (1)**: the sum of the two highest scores is constant. -/
theorem top_two (h : Play m Z L R) (hm : Skew m) {t : ℝ} (ht : 0 ≤ t) :
    Z t (L t) + Z t (R t) = Z 0 (L 0) + Z 0 (R 0) := by
  rw [← top_eq h ht, ← top_eq h le_rfl]
  have hD : ∀ᵐ s : ℝ, 0 ≤ s → ∀ d, HasDerivAt (top Z (pairs h)) d s → d = 0 := by
    filter_upwards [h.moves] with s hs h0 d hd
    have h1 := (hs h0 (L s)).fun_add (hs h0 (R s))
    rw [ite_eq_left rfl, ite_eq_right (h.ne s h0).symm, hm (L s) (R s), neg_add_cancel] at h1
    exact (touch (fun u => pair_le (pairs h) u (h.ne s h0)) (top_eq h h0).symm h1 hd).symm
  refine le_antisymm (MeanMemory.le_of_ae_deriv_nonpos ht (top_ac h ht) ?_) ?_
  · filter_upwards [hD] with s hs h0 d hd
    exact (hs h0 d hd).le
  · have := MeanMemory.le_of_ae_deriv_nonpos (f := fun s => -top Z (pairs h) s) ht
      (top_ac h ht).fun_neg (by
        filter_upwards [hD] with s hs h0 d hd
        have h2 := hs h0 (-d) (by simpa using hd.fun_neg)
        linarith)
    linarith

/-- Half the sum of the two highest scores. -/
noncomputable def half (Z : ℝ → C → ℝ) (L R : ℝ → C) : ℝ := (Z 0 (L 0) + Z 0 (R 0)) / 2

lemma leader_ge (h : Play m Z L R) (hm : Skew m) {t : ℝ} (ht : 0 ≤ t) : half Z L R ≤ Z t (L t) := by
  unfold half; linarith [top_two h hm ht, h.first t ht]

lemma other_le (h : Play m Z L R) (hm : Skew m) {t : ℝ} (ht : 0 ≤ t) {x : C} (hx : x ≠ L t) :
    Z t x ≤ half Z L R := by
  unfold half; linarith [top_two h hm ht, h.first t ht, h.second t ht x hx]

/-- The margins of x against the leaders up to the time T. -/
noncomputable def U (m : C → C → ℝ) (L : ℝ → C) (T : ℝ) (x : C) : ℝ := ∫ t in (0 : ℝ)..T, m x (L t)

/-- **Proposition 1 (2)**, as an identity. -/
theorem margins (h : Play m Z L R) (hm : Skew m) {T : ℝ} (hT : 0 ≤ T) (x : C) :
    U m L T x + min (Z 0 x) (half Z L R) = min (Z T x) (half Z L R) := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => half Z L R) 0 T :=
    (LipschitzWith.const (half Z L R)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval (fun t => min (Z t x) (half Z L R)) 0 T :=
    MeanMemory.ac_min (h.ac x T hT) hc
  have h1 := hv.integral_deriv_eq_sub
  have h2 : ∫ t in (0 : ℝ)..T, deriv (fun t => min (Z t x) (half Z L R)) t = U m L T x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h.moves, hv.ae_differentiableAt] with t ht hd hmem
    have h0 : 0 ≤ t := by rw [Set.uIoc_of_le hT] at hmem; exact hmem.1.le
    have hd' := (hd (Set.uIoc_subset_uIcc hmem)).hasDerivAt
    have hZ := ht h0 x
    by_cases hx : x = L t
    · rw [← hx]
      have h3 := touch (fun s => min_le_right (Z s x) (half Z L R))
        (min_eq_right (by rw [hx]; exact leader_ge h hm h0)) hd' (hasDerivAt_const t (half Z L R))
      rw [h3]
      linarith [hm x x]
    · rw [ite_eq_right hx] at hZ
      exact touch (fun s => min_le_left (Z s x) (half Z L R)) (min_eq_left (other_le h hm h0 hx)) hd' hZ
  rw [h2] at h1
  linarith

/-- The leader is a candidate with the highest sum, c/2. -/
theorem leader_highest (h : Play m Z L R) (hm : Skew m) {T : ℝ} (hT : 0 ≤ T) :
    U m L T (L T) + min (Z 0 (L T)) (half Z L R) = half Z L R ∧
      ∀ x, U m L T x + min (Z 0 x) (half Z L R) ≤ half Z L R := by
  refine ⟨?_, fun x => ?_⟩
  · rw [margins h hm hT, min_eq_right (leader_ge h hm hT)]
  · rw [margins h hm hT]; exact min_le_right _ _

/-! ### The lottery of past leaders (Proposition 2) -/

/-- The share of the time up to T in which y led. -/
noncomputable def freq (L : ℝ → C) (T : ℝ) (y : C) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, if L t = y then (1 : ℝ) else 0

variable [MeasurableSpace C] [MeasurableSingletonClass C]

omit [Fintype C] in
lemma led_integrable (hL : Measurable L) (T : ℝ) (y : C) :
    IntervalIntegrable (fun t => if L t = y then (1 : ℝ) else 0) volume 0 T := by
  have hmeas : Measurable fun t => if L t = y then (1 : ℝ) else 0 :=
    Measurable.ite (hL (measurableSet_singleton y)) measurable_const measurable_const
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  split_ifs <;> simp

lemma freq_lottery (hL : Measurable L) {T : ℝ} (hT : 0 < T) :
    (∀ y, 0 ≤ freq L T y) ∧ ∑ y, freq L T y = 1 := by
  refine ⟨fun y => mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT.le fun t _ => by split_ifs <;> norm_num), ?_⟩
  unfold freq
  rw [← mul_sum, ← intervalIntegral.integral_finsetSum fun y _ => led_integrable hL T y]
  simp [hT.ne']

/-- The margin of x against the lottery of past leaders is U_x/T. -/
lemma margin_eq (m : C → C → ℝ) (hL : Measurable L) (T : ℝ) (x : C) :
    ∑ y, freq L T y * m x y = U m L T x / T := by
  have e : U m L T x = ∑ y, (∫ t in (0 : ℝ)..T, if L t = y then (1 : ℝ) else 0) * m x y := by
    unfold U
    simp only [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum fun y _ => (led_integrable hL T y).mul_const _]
    exact intervalIntegral.integral_congr fun t _ => by simp
  rw [e, sum_div]
  exact sum_congr rfl fun y _ => by unfold freq; ring

/-- **Proposition 2**: the margin of every candidate against the lottery of past leaders is at most a constant over
the time. -/
theorem margin_le (h : Play m Z L R) (hm : Skew m) (hL : Measurable L) {T : ℝ} (hT : 0 < T) (x : C) :
    ∑ y, freq L T y * m x y ≤ (half Z L R - min (Z 0 x) (half Z L R)) / T := by
  rw [margin_eq m hL]
  exact div_le_div_of_nonneg_right (by linarith [(leader_highest h hm hT.le).2 x]) hT.le

/-- **The frequencies of the leaders** are within a constant over the time of a maximal lottery. -/
theorem distance (h : Play m Z L R) (hm : Skew m) (hL : Measurable L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T, 0 < T → ∃ π, IsMaxL m π ∧ ∀ y, |freq L T y - π y| ≤ K / T := by
  have : Nonempty C := ⟨L 0⟩
  obtain ⟨p₀, hp₀⟩ := MaximalLotteries.exists_maxL hm
  obtain ⟨K, hK0, hK⟩ := DistanceToMaximal.hoffman m hp₀
  let b : ℝ := ∑ x, (half Z L R - min (Z 0 x) (half Z L R))
  have hb : ∀ x, 0 ≤ half Z L R - min (Z 0 x) (half Z L R) := fun x =>
    sub_nonneg.2 (min_le_right _ _)
  have hb0 : 0 ≤ b := sum_nonneg fun x _ => hb x
  refine ⟨K * b, mul_nonneg hK0 hb0, fun T hT => ?_⟩
  obtain ⟨f0, f1⟩ := freq_lottery hL hT
  obtain ⟨π, hπ, hd⟩ := hK (freq L T) (b / T) f0 f1 (fun x => by
    have h1 := (margin_le h hm hL hT x).trans (div_le_div_of_nonneg_right
      (single_le_sum (fun x _ => hb x) (mem_univ x)) hT.le)
    have e : ∑ a, freq L T a * m a x = -∑ a, freq L T a * m x a := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by rw [hm a x]; ring
    rw [e]; linarith) (div_nonneg hb0 hT.le)
  exact ⟨π, hπ, fun y => by rw [mul_div_assoc]; exact hd y⟩

/-- **With one maximal lottery the frequencies of the leaders converge to it.** -/
theorem tends (h : Play m Z L R) (hm : Skew m) (hL : Measurable L) {p : C → ℝ}
    (hp : ∀ π, IsMaxL m π → π = p) : Tendsto (freq L) atTop (𝓝 p) := by
  obtain ⟨K, -, hK⟩ := distance h hm hL
  refine tendsto_pi_nhds.2 fun y => ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun T => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ => K / T) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with T hT
  obtain ⟨π, hπ, hd⟩ := hK T hT
  rw [Real.dist_eq, ← hp π hπ]
  exact hd y

/-! ### The correction -/

/-- The bonus of x: what it has above half the sum of the two highest scores. -/
noncomputable def bonus (Z : ℝ → C → ℝ) (L R : ℝ → C) (t : ℝ) (x : C) : ℝ :=
  Z t x - min (Z t x) (half Z L R)

/-- The time up to T in which y led. -/
noncomputable def led (L : ℝ → C) (T : ℝ) (y : C) : ℝ := ∫ t in (0 : ℝ)..T, if L t = y then (1 : ℝ) else 0

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The scores move at most at the rate of the largest margin. -/
lemma score_sub (h : Play m Z L R) {μ : ℝ} (hμ : ∀ a b, |m a b| ≤ μ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (x : C) : Z t x - Z s x ≤ μ * (t - s) := by
  have a1 := h.ac x t (hs.trans hst)
  have a2 := h.ac x s hs
  have e1 := a1.integral_deriv_eq_sub
  have e2 := a2.integral_deriv_eq_sub
  have e3 := intervalIntegral.integral_interval_sub_left a1.intervalIntegrable_deriv
    a2.intervalIntegrable_deriv
  have b := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := s) (b := t) (C := μ)
    (f := deriv fun t => Z t x) (by
      filter_upwards [h.moves] with u hu hmem
      rw [Set.uIoc_of_le hst] at hmem
      rw [(hu (hs.trans hmem.1.le) x).deriv, Real.norm_eq_abs]
      split_ifs <;> exact hμ _ _)
  rw [abs_of_nonneg (sub_nonneg.2 hst), Real.norm_eq_abs] at b
  have := le_abs_self (∫ u in s..t, deriv (fun t => Z t x) u)
  linarith

/-- Since some earlier time s the bonus has grown at most at the rate μ, and nobody but x led. -/
lemma since (h : Play m Z L R) (hm : Skew m) (hL : Measurable L) {μ : ℝ}
    (hμ : ∀ a b, |m a b| ≤ μ) {x y : C} (hxy : y ≠ x) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s, 0 ≤ s ∧ s ≤ t ∧ bonus Z L R t x ≤ bonus Z L R 0 x + μ * (t - s) ∧ led L t y = led L s y := by
  have b0 : ∀ u, 0 ≤ bonus Z L R u x := fun u => sub_nonneg.2 (min_le_left _ _)
  by_cases hcase : Z t x ≤ half Z L R
  · refine ⟨t, ht, le_rfl, ?_, rfl⟩
    have : bonus Z L R t x = 0 := by unfold bonus; rw [min_eq_left hcase, sub_self]
    rw [this, sub_self, mul_zero, add_zero]; exact b0 0
  rw [not_le] at hcase
  have bt : bonus Z L R t x = Z t x - half Z L R := by unfold bonus; rw [min_eq_right hcase.le]
  -- if x is above c/2 after s, then x led since s
  have lead : ∀ s, 0 ≤ s → s ≤ t → (∀ u, s < u → u ≤ t → half Z L R < Z u x) →
      led L t y = led L s y := fun s hs hst hu => by
    have e := intervalIntegral.integral_interval_sub_left (led_integrable hL t y)
      (led_integrable hL s y)
    have z : ∫ u in s..t, (if L u = y then (1 : ℝ) else 0) = 0 :=
      intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun u hmem => by
        rw [Set.uIoc_of_le hst] at hmem
        have hx : x = L u := by
          by_contra hne
          exact absurd (other_le h hm (hs.trans hmem.1.le) hne) (not_le.2 (hu u hmem.1 hmem.2))
        rw [← hx, ite_eq_right (Ne.symm hxy)])
    unfold led
    linarith
  let A : Set ℝ := {u | u ∈ Set.Icc 0 t ∧ Z u x ≤ half Z L R}
  have hcont : ContinuousOn (fun u => Z u x) (Set.Icc 0 t) := by
    have := (h.ac x t ht).continuousOn
    rwa [Set.uIcc_of_le ht] at this
  by_cases hA : A.Nonempty
  · have hAc : IsCompact A := by
      have : A = Set.Icc 0 t ∩ (fun u => Z u x) ⁻¹' Set.Iic (half Z L R) := rfl
      rw [this]
      exact isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
    have hmem := hAc.sSup_mem hA
    obtain ⟨⟨s0, s1⟩, s2⟩ := hmem
    refine ⟨sSup A, s0, s1, ?_, lead _ s0 s1 fun u hu hut => ?_⟩
    · have := score_sub h hμ s0 s1 x
      linarith [b0 0]
    · by_contra hn
      exact absurd (le_csSup hAc.bddAbove ⟨⟨s0.trans hu.le, hut⟩, not_lt.1 hn⟩) (not_le.2 hu)
  · have hall : ∀ u, 0 ≤ u → u ≤ t → half Z L R < Z u x := fun u h0 h1 => by
      by_contra hn
      exact hA ⟨u, ⟨h0, h1⟩, not_lt.1 hn⟩
    refine ⟨0, le_rfl, ht, ?_, lead 0 le_rfl ht fun u h0 h1 => hall u h0.le h1⟩
    have b1 : bonus Z L R 0 x = Z 0 x - half Z L R := by
      unfold bonus; rw [min_eq_right (hall 0 le_rfl ht).le]
    have := score_sub h hμ le_rfl ht x
    linarith

/-- **The correction tends to zero** (Proposition 2, last statement): if the one maximal lottery gives a candidate
other than x a positive chance, the bonus of x divided by the time tends to zero. -/
theorem correction (h : Play m Z L R) (hm : Skew m) (hL : Measurable L) {p : C → ℝ}
    (hp : ∀ π, IsMaxL m π → π = p) {x y : C} (hxy : y ≠ x) (hy : 0 < p y) :
    Tendsto (fun t => bonus Z L R t x / t) atTop (𝓝 0) := by
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ ∀ a b, |m a b| ≤ μ := by
    refine ⟨∑ a, ∑ b, |m a b|, sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _, fun a b => ?_⟩
    exact (single_le_sum (f := fun b => |m a b|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans
      (single_le_sum (f := fun a => ∑ b, |m a b|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ a))
  have b0 : ∀ u, 0 ≤ bonus Z L R u x := fun u => sub_nonneg.2 (min_le_left _ _)
  have hlim := tendsto_pi_nhds.1 (tends h hm hL hp) y
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set P := p y with hP
  let δ := min (P / 2) (ε * P / (8 * (μ + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim δ hδ)
  let T₁ := max T₀ 1
  have hT₁ : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have close : ∀ u, T₁ ≤ u → (P - δ) * u ≤ led L u y ∧ led L u y ≤ (P + δ) * u := fun u hu => by
    have hu0 : 0 < u := hT₁.trans_le hu
    have h1 := hT₀ u ((le_max_left _ _).trans hu)
    rw [Real.dist_eq, abs_lt] at h1
    have e : led L u y = freq L u y * u := by unfold led freq; field_simp
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hu0.le,
      mul_le_mul_of_nonneg_right (by linarith) hu0.le⟩
  filter_upwards [eventually_ge_atTop T₁, eventually_gt_atTop (2 * T₁ / P),
    eventually_gt_atTop (4 * bonus Z L R 0 x / ε)] with t h1 h2 h3
  have ht : 0 < t := hT₁.trans_le h1
  obtain ⟨s, s0, s1, s2, s3⟩ := since h hm hL hμ hxy ht.le
  have c1 := (close t h1).1
  have d1 : δ ≤ P / 2 := min_le_left _ _
  have d2 : δ * (8 * (μ + 1)) ≤ ε * P := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [div_lt_iff₀ hy] at h2
  rw [div_lt_iff₀ hε] at h3
  have hsT : T₁ ≤ s := by
    by_contra hn
    rw [not_le] at hn
    have c2 : led L s y ≤ s := by
      have h4 : led L s y ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on s0 (led_integrable hL s y) intervalIntegrable_const
          fun u _ => by split_ifs <;> norm_num
      simpa using h4
    have := mul_le_mul_of_nonneg_right (show P / 2 ≤ P - δ by linarith) ht.le
    linarith
  have c2 := (close s hsT).2
  -- P (t − s) ≤ 2 δ t
  have c3 : P * (t - s) ≤ 2 * δ * t := by
    have := mul_le_mul_of_nonneg_left s1 hδ.le
    rw [s3] at c1
    linarith
  have c4 : μ * (t - s) ≤ ε * t / 4 := by
    have e1 : (μ + 1) * (P * (t - s)) ≤ (μ + 1) * (2 * δ * t) :=
      mul_le_mul_of_nonneg_left c3 (by linarith)
    have e2 := mul_le_mul_of_nonneg_right d2 ht.le
    have e3 : P * ((μ + 1) * (t - s)) ≤ P * (ε * t / 4) := by linarith
    have e4 := le_of_mul_le_mul_left e3 hy
    linarith [sub_nonneg.2 s1]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (b0 t) ht.le), div_lt_iff₀ ht]
  nlinarith [mul_pos hε ht]

/-! ### A start without a play -/

/-- **From a tie of all candidates there is no play**, if a lottery that gives everybody a positive chance has
margin zero against every candidate and no two candidates are level. -/
theorem no_play (hm : Skew m) (hne : ∀ a b, a ≠ b → m a b ≠ 0) {p : C → ℝ} (hp : ∀ x, 0 < p x)
    (hp0 : ∀ y, ∑ x, p x * m x y = 0) (hL : Measurable L) (htie : ∀ x y, Z 0 x = Z 0 y) :
    ¬ Play m Z L R := by
  intro h
  have hh : ∀ x, Z 0 x = half Z L R := fun x => by
    unfold half; rw [htie (R 0) (L 0), htie x (L 0)]; ring
  -- the scores stay where they are
  have stay : ∀ T, 0 < T → ∀ x, Z T x = half Z L R := fun T hT => by
    have e1 : ∑ x, p x * U m L T x = 0 := by
      have e : ∀ x, U m L T x = T * ∑ y, freq L T y * m x y := fun x => by
        rw [margin_eq m hL]; field_simp
      simp only [e, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun y _ => ?_
      have : ∑ x, p x * (T * (freq L T y * m x y)) = T * freq L T y * ∑ x, p x * m x y := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [this, hp0, mul_zero]
    have hU : ∀ x, U m L T x ≤ 0 := fun x => by
      have := (leader_highest h hm hT.le).2 x
      rw [hh x, min_self] at this; linarith
    have hU0 : ∀ x, U m L T x = 0 := fun x => by
      have := (sum_eq_zero_iff_of_nonpos fun x _ =>
        mul_nonpos_of_nonneg_of_nonpos (hp x).le (hU x)).1 e1 x (mem_univ x)
      exact (mul_eq_zero.1 this).resolve_left (hp x).ne'
    have hge : ∀ x, half Z L R ≤ Z T x := fun x => by
      have := margins h hm hT.le x
      rw [hU0, hh x, min_self, zero_add] at this
      rw [this]; exact min_le_left _ _
    have hR := le_antisymm (other_le h hm hT.le (h.ne T hT.le).symm) (hge (R T))
    intro x
    by_cases hx : x = L T
    · have := top_two h hm hT.le
      have e : Z 0 (L 0) + Z 0 (R 0) = 2 * half Z L R := by unfold half; ring
      rw [hx]; linarith
    · exact le_antisymm (other_le h hm hT.le hx) (hge x)
  -- but the leader moves
  have hev : ∀ᵐ t : ℝ, t ∉ Set.Ioi (0 : ℝ) := by
    filter_upwards [h.moves] with t ht h0
    have h0' : (0 : ℝ) < t := h0
    have h1 := ht h0'.le (L t)
    rw [ite_eq_left rfl] at h1
    have h2 : (fun s => Z s (L t)) =ᶠ[𝓝 t] fun _ => half Z L R := by
      filter_upwards [lt_mem_nhds h0'] with s hs using stay s hs _
    exact hne _ _ (h.ne t h0'.le)
      ((h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const t (half Z L R)))
  have h3 := measure_eq_zero_iff_ae_notMem.2 hev
  simp at h3

/-- The margins of a cycle of three. -/
def cyc (a b : Fin 3) : ℝ := if b = a + 1 then 1 else if a = b + 1 then -1 else 0

/-- **A cycle of three from equal scores** has no play in continuous time. -/
theorem no_play_cycle {Z : ℝ → Fin 3 → ℝ} {L R : ℝ → Fin 3} (hL : Measurable L)
    (htie : ∀ x y, Z 0 x = Z 0 y) : ¬ Play cyc Z L R := by
  refine no_play (p := fun _ => 1) ?_ ?_ (fun _ => one_pos) ?_ hL htie
  · intro a b; fin_cases a <;> fin_cases b <;> simp [cyc]
  · intro a b; fin_cases a <;> fin_cases b <;> simp [cyc]
  · intro y; fin_cases y <;> simp [cyc, Fin.sum_univ_three]

end ContinuousLeader
