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

  Not here: that the correction H/t tends to zero, and that there is a play from every start.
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

end ContinuousLeader
