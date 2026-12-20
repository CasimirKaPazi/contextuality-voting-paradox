/-
  The motion of the urn with two different draws converges to the pair lottery: *The Pair Lottery*
  (`notes/alignment/pair-lottery.md`), Proposition 2 (d).

  A motion (`Motion`) is a lottery μ(t) for every t ≥ 0, continuous, never a sure candidate, with
  μ_a′ = μ_a ((Mμ)_a − μ_a + |μ|²) / (1 − |μ|²) for t > 0, which is the chance that the favourite of two different
  draws is a, less μ_a (`rate_eq`). It is taken as given; that one exists from every start is in
  `PairMotionStart.lean`.

  * `pos`: a candidate with a positive chance at the start keeps one.
  * `V_deriv`: V = Σ p_a log(p_a/μ_a) falls at least at the rate |p − μ|² (from `PairLottery.motion_toward`).
  * `V_ge`: |p − μ|² ≤ 4 V, by log x ≤ x − 1 at the roots.
  * `converges`: from every start in which each candidate with a positive chance under the pair lottery p is in the
    urn, the motion converges to p. Otherwise V would stay above some ε, so μ would keep a distance from p, and V
    would fall below zero.
-/
module

public import Mathlib
public import Alignment.PairLottery

@[expose] public section

open Finset Filter Topology ClonesMaximal MaximalLotteries

namespace PairLottery

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The growth rate of candidate a. -/
noncomputable def rate (M : C → C → ℝ) (μ : C → ℝ) (a : C) : ℝ := (ap M μ a + sq μ) / (1 - sq μ)

/-- The mean motion of the urn with two different draws. -/
structure Motion (M : C → C → ℝ) (μ : ℝ → C → ℝ) : Prop where
  lot : ∀ t, 0 ≤ t → IsLot (μ t)
  unsure : ∀ t, 0 ≤ t → sq (μ t) < 1
  cont : ∀ a, ContinuousOn (fun t => μ t a) (Set.Ici 0)
  moves : ∀ t, 0 < t → ∀ a, HasDerivAt (fun s => μ s a) (μ t a * rate M (μ t) a) t

omit [DecidableEq C] in
/-- The motion is the chance of a among two different draws, less μ_a. -/
lemma rate_eq (M : C → C → ℝ) {μ : C → ℝ} (h : sq μ < 1) (a : C) :
    μ a * rate M μ a = μ a * (1 - μ a + ∑ x, M a x * μ x) / (1 - sq μ) - μ a := by
  have : 1 - sq μ ≠ 0 := by linarith
  unfold rate ap
  field_simp
  ring

variable {M : C → C → ℝ} {μ : ℝ → C → ℝ} {p : C → ℝ}

omit [DecidableEq C] in
lemma rate_cont (h : Motion M μ) (a : C) : ContinuousOn (fun t => rate M (μ t) a) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun t => sq (μ t)) (Set.Ici 0) := by
    unfold sq; exact continuousOn_finsetSum _ fun b _ => (h.cont b).pow 2
  have h2 : ContinuousOn (fun t => ap M (μ t) a) (Set.Ici 0) := by
    unfold ap
    exact (continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (h.cont b)).sub (h.cont a)
  exact (h2.add h1).div (continuousOn_const.sub h1) fun t ht => by have := h.unsure t ht; linarith

omit [DecidableEq C] in
/-- A candidate that is in the urn at the start stays in it. -/
lemma pos (h : Motion M μ) {a : C} (h0 : 0 < μ 0 a) {T : ℝ} (hT : 0 ≤ T) : 0 < μ T a := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((rate_cont h a).mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0))
  have mono : MonotoneOn (fun t => μ t a * Real.exp (K * t)) (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (((h.cont a).mono Set.Icc_subset_Ici_self).mul (by fun_prop)) ?_ ?_
    all_goals
      intro t ht
      rw [interior_Icc] at ht
      have hd := (h.moves t ht.1 a).fun_mul (((hasDerivAt_id' t).const_mul K).exp)
    · exact hd.differentiableAt.differentiableWithinAt
    · rw [hd.deriv]
      have h1 := (abs_le.1 (hK t ⟨ht.1.le, ht.2.le⟩)).1
      have h2 := (h.lot t ht.1.le).1 a
      have : μ t a * rate M (μ t) a * Real.exp (K * t) + μ t a * (Real.exp (K * t) * (K * 1)) =
          μ t a * (rate M (μ t) a + K) * Real.exp (K * t) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg h2 (by linarith)) (Real.exp_pos _).le
  have h1 := mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  exact pos_of_mul_pos_left (h0.trans_le h1) (Real.exp_pos _).le

/-- The distance of the note. -/
noncomputable def V (p μ : C → ℝ) : ℝ := ∑ a, p a * Real.log (p a / μ a)

omit [DecidableEq C] in
/-- |p − μ|² ≤ 4 V. -/
lemma V_ge {μ : C → ℝ} (hp : IsLot p) (hμ : IsLot μ) (hs : ∀ a, 0 < p a → 0 < μ a) :
    ∑ a, (p a - μ a) ^ 2 ≤ 4 * V p μ := by
  have term : ∀ a, (p a - μ a) ^ 2 ≤ 4 * (p a * Real.log (p a / μ a)) + 4 * (μ a - p a) := fun a => by
    rcases (hp.1 a).eq_or_lt with h | h
    · rw [← h]
      have h1 : μ a ≤ 1 := by
        rw [← hμ.2]; exact single_le_sum (fun b _ => hμ.1 b) (mem_univ a)
      nlinarith [hμ.1 a]
    · have hm := hs a h
      -- with the roots x of p and y of μ: log (p/μ) ≥ 2 (1 − y/x)
      obtain ⟨x, hx, hx2⟩ : ∃ x, 0 < x ∧ p a = x ^ 2 := ⟨√(p a), Real.sqrt_pos.2 h, (Real.sq_sqrt h.le).symm⟩
      obtain ⟨y, hy, hy2⟩ : ∃ y, 0 < y ∧ μ a = y ^ 2 := ⟨√(μ a), Real.sqrt_pos.2 hm, (Real.sq_sqrt hm.le).symm⟩
      have hx1 : x ^ 2 ≤ 1 := by
        rw [← hx2, ← hp.2]; exact single_le_sum (fun b _ => hp.1 b) (mem_univ a)
      have hy1 : y ^ 2 ≤ 1 := by
        rw [← hy2, ← hμ.2]; exact single_le_sum (fun b _ => hμ.1 b) (mem_univ a)
      have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
      have e : Real.log (p a / μ a) = -(2 * Real.log (y / x)) := by
        rw [hx2, hy2, ← div_pow, Real.log_pow, ← mul_neg, ← Real.log_inv, inv_div, Nat.cast_ofNat]
      rw [e, hx2, hy2]
      have h1 : x ^ 2 * (y / x) = x * y := by field_simp
      have h2 := mul_le_mul_of_nonneg_left hl (sq_nonneg x)
      have h3 : (x + y) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (x - y)]
      have h4 : (x ^ 2 - y ^ 2) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by ring
      have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (x - y))
      nlinarith
  have h := sum_le_sum fun a (_ : a ∈ univ) => term a
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, hp.2, hμ.2] at h
  unfold V
  linarith

omit [DecidableEq C] in
/-- V is small near p. -/
lemma V_near (p : C → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ : C → ℝ, ∑ a, (p a - μ a) ^ 2 < δ → V p μ < ε := by
  have hc : ContinuousAt (V p) p := by
    unfold V
    refine tendsto_finsetSum _ fun a _ => ?_
    by_cases h : p a = 0
    · simp [h]
    · have h1 : ContinuousAt (fun μ : C → ℝ => p a / μ a) p :=
        continuousAt_const.div (continuous_apply a).continuousAt h
      exact continuousAt_const.mul (h1.log (by simp [h]))
  have h0 : V p p = 0 := by
    unfold V
    refine sum_eq_zero fun a _ => ?_
    by_cases h : p a = 0
    · simp [h]
    · rw [div_self h, Real.log_one, mul_zero]
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨r ^ 2, by positivity, fun μ hμ => ?_⟩
  have h1 : dist μ p < r := (dist_pi_lt_iff hr).2 fun a => by
    have h2 := (single_le_sum (f := fun a => (p a - μ a) ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)).trans_lt hμ
    rw [Real.dist_eq, abs_sub_comm]
    exact abs_lt_of_sq_lt_sq h2 hr.le
  have h3 := hball h1
  rw [h0, Real.dist_eq, sub_zero] at h3
  exact (abs_lt.1 h3).2

omit [DecidableEq C] in
/-- **V falls** at least at the rate |p − μ|². -/
lemma V_deriv (hM : Skew M) (hp : IsPairL M p) (hpl : IsLot p) (h : Motion M μ)
    (hs : ∀ a, 0 < p a → 0 < μ 0 a) {t : ℝ} (ht : 0 < t) :
    ∃ d, HasDerivAt (fun s => V p (μ s)) d t ∧ d ≤ -∑ a, (p a - μ t a) ^ 2 := by
  refine ⟨∑ a, -(p a * rate M (μ t) a), ?_, ?_⟩
  · unfold V
    refine HasDerivAt.fun_sum fun a _ => ?_
    rcases (hpl.1 a).eq_or_lt with h0 | h0
    · simpa [← h0] using hasDerivAt_const t (0 : ℝ)
    · have hm := pos h (hs a h0) ht.le
      have h1 := ((h.moves t ht a).log hm.ne').const_sub (Real.log (p a))
      have h2 := h1.const_mul (p a)
      rw [mul_div_cancel_left₀ _ hm.ne', mul_neg] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with s hs'
      rw [Real.log_div h0.ne' (pos h (hs a h0) hs'.le).ne']
  · have hl := h.lot t ht.le
    have hq := h.unsure t ht.le
    have hq0 : 0 ≤ sq (μ t) := by unfold sq; exact sum_nonneg fun _ _ => sq_nonneg _
    have h1 := motion_toward hM hp hl
    have h2 : ∑ a, p a * rate M (μ t) a =
        (∑ a, (p a - μ t a) * ap M (μ t) a) / (1 - sq (μ t)) := by
      have e := ap_self hM (μ t)
      have h3 : ∑ a, p a * rate M (μ t) a = (∑ a, p a * ap M (μ t) a + sq (μ t)) / (1 - sq (μ t)) := by
        have h4 : ∑ a, p a * sq (μ t) = sq (μ t) := by rw [← sum_mul, hpl.2, one_mul]
        rw [← h4, ← sum_add_distrib, sum_div]
        exact sum_congr rfl fun a _ => by rw [h4]; unfold rate; ring
      rw [h3]
      congr 1
      simp only [sub_mul, sum_sub_distrib]
      linarith
    rw [sum_neg_distrib, h2, neg_le_neg_iff]
    refine h1.trans ((le_div_iff₀ (by linarith)).2 ?_)
    have h5 : 0 ≤ ∑ a, (p a - μ t a) * ap M (μ t) a := (sum_nonneg fun _ _ => sq_nonneg _).trans h1
    nlinarith

omit [DecidableEq C] in
/-- **Proposition 2 (d)**: the motion converges to the pair lottery, from every start in which each candidate with
a positive chance under the pair lottery is in the urn. -/
theorem converges (hM : Skew M) (hp : IsPairL M p) (h : Motion M μ)
    (hs : ∀ a, 0 < p a → 0 < μ 0 a) : Tendsto μ atTop (𝓝 p) := by
  have hpl := hp.1
  have hcont : ContinuousOn (fun t => V p (μ t)) (Set.Ici 0) := by
    unfold V
    refine continuousOn_finsetSum _ fun a _ => ?_
    rcases (hpl.1 a).eq_or_lt with h0 | h0
    · simpa [← h0] using continuousOn_const
    · exact continuousOn_const.mul ((continuousOn_const.div (h.cont a) fun t ht =>
        (pos h (hs a h0) ht).ne').log fun t ht => (div_pos h0 (pos h (hs a h0) ht)).ne')
  have hge : ∀ t, 0 ≤ t → ∑ a, (p a - μ t a) ^ 2 ≤ 4 * V p (μ t) := fun t ht =>
    V_ge hpl (h.lot t ht) fun a ha => pos h (hs a ha) ht
  -- a bound from below on the squared distance makes V fall linearly
  have fall : ∀ δ, (∀ t, 0 < t → δ ≤ ∑ a, (p a - μ t a) ^ 2) → AntitoneOn (fun t => V p (μ t) + δ * t) (Set.Ici 0) := by
    intro δ hδ
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hcont.add (by fun_prop)) ?_ ?_
    all_goals
      intro t ht
      rw [interior_Ici] at ht
      obtain ⟨d, hd, hle⟩ := V_deriv hM hp hpl h hs ht
      have hd' := hd.fun_add ((hasDerivAt_id' t).const_mul δ)
    · exact hd'.differentiableAt.differentiableWithinAt
    · rw [hd'.deriv]; linarith [hδ t ht]
  have anti : AntitoneOn (fun t => V p (μ t)) (Set.Ici 0) := by
    have := fall 0 fun t _ => sum_nonneg fun _ _ => sq_nonneg _
    simpa using this
  -- V becomes as small as we like
  have small : ∀ ε > 0, ∃ T, 0 ≤ T ∧ V p (μ T) < ε := fun ε hε => by
    by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hnear⟩ := V_near p hε
    have hd : ∀ t, 0 < t → δ ≤ ∑ a, (p a - μ t a) ^ 2 := fun t ht => by
      by_contra hlt
      exact absurd (hnear _ (not_le.1 hlt)) (not_lt.2 (hcon t ht.le))
    have hV0 : ε ≤ V p (μ 0) := hcon 0 le_rfl
    have hT : (0 : ℝ) ≤ V p (μ 0) / δ := div_nonneg (hε.le.trans hV0) hδ.le
    have h1 := fall δ hd (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
    simp only [mul_zero, add_zero] at h1
    rw [mul_div_cancel₀ _ hδ.ne'] at h1
    linarith [hcon _ hT]
  refine tendsto_pi_nhds.2 fun a => Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨T, hT, hV⟩ := small (ε ^ 2 / 4) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have ht0 := hT.trans ht
  have h1 := hge t ht0
  have h2 : V p (μ t) ≤ V p (μ T) := anti (Set.mem_Ici.2 hT) (Set.mem_Ici.2 ht0) ht
  have h3 := single_le_sum (f := fun a => (p a - μ t a) ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_lt_of_sq_lt_sq (by linarith) hε.le

end PairLottery
