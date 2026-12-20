/-
  The motion of the urn with two different draws exists from every start that is not a sure candidate:
  *The Pair Lottery* (`notes/alignment/pair-lottery.md`), Proposition 2 (d), with `PairMotion.lean`.

  The field μ_a ((Mμ)_a − μ_a + |μ|²) / (1 − |μ|²) has a denominator that vanishes at the sure candidates. `field`
  clamps the coordinates to [0, 1] and the denominator to at least δ = u e^(−t), with u = (1 − |μ(0)|²)/2, and is
  bounded and Lipschitz on every bounded stretch of time, so that the theorem of Picard and Lindelöf gives a solution
  on each, and the solutions agree (`global`). The clamps never act:

  * a chance stays non-negative, since the field is 0 where it is negative (`nonneg`);
  * the sum stays 1, since it moves away from 1 at a bounded rate times its distance from 1 (`total`);
  * μ_a′ ≤ 1 − μ_a, since μ_a′ is a chance less μ_a (`G_le`), so 1 − μ_a ≥ u e^(−t) (`below`).

  * `exists_motion`: the motion exists. `exists_converges`: Proposition 2 (d).
-/
module

public import Mathlib
public import Alignment.PairMotion

@[expose] public section

open Finset Filter Topology ClonesMaximal MaximalLotteries
open scoped NNReal

namespace PairLottery

variable {C : Type*} [Fintype C] {M : C → C → ℝ}

/-- The coordinates clamped to [0, 1]. -/
def clamp (x : C → ℝ) : C → ℝ := fun a => max 0 (min 1 (x a))

/-- The field without its denominator. -/
def G (M : C → C → ℝ) (y : C → ℝ) : C → ℝ := fun a => y a * (ap M y a + sq y)

/-- The clamped field. -/
noncomputable def field (M : C → C → ℝ) (δ : ℝ) (x : C → ℝ) : C → ℝ :=
  fun a => G M (clamp x) a / max (1 - sq (clamp x)) δ

omit [Fintype C] in
lemma clamp_mem (x : C → ℝ) : clamp x ∈ Set.Icc (0 : C → ℝ) 1 :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_lip (x y : C → ℝ) : dist (clamp x) (clamp y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).2 fun a => le_trans ?_ (dist_le_pi_dist x y a)
  rw [Real.dist_eq, Real.dist_eq]
  unfold clamp
  have h1 := abs_max_sub_max_le_max 0 (min 1 (x a)) 0 (min 1 (y a))
  have h2 := abs_min_sub_min_le_max 1 (x a) 1 (y a)
  simp only [sub_self, abs_zero] at h1 h2
  exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))

lemma clamp_eq {x : C → ℝ} (hx : IsLot x) : clamp x = x := by
  funext a
  have h1 : x a ≤ 1 := by rw [← hx.2]; exact single_le_sum (fun b _ => hx.1 b) (mem_univ a)
  unfold clamp
  rw [min_eq_right h1, max_eq_right (hx.1 a)]

/-- The field without denominator and |y|² are Lipschitz and bounded on the clamped points. -/
lemma parts (M : C → C → ℝ) : ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ x y : C → ℝ, ∀ a,
    |G M (clamp x) a - G M (clamp y) a| ≤ K * dist x y) ∧
    (∀ x y : C → ℝ, |sq (clamp x) - sq (clamp y)| ≤ K * dist x y) ∧ ∀ (x : C → ℝ) a, |G M (clamp x) a| ≤ B := by
  have hsq : ContDiff ℝ 1 (sq : (C → ℝ) → ℝ) := by unfold sq; fun_prop
  have hG : ContDiff ℝ 1 (G M) := by unfold G ap; fun_prop
  have hcv : Convex ℝ (Set.Icc (0 : C → ℝ) 1) := convex_Icc 0 1
  have hcp : IsCompact (Set.Icc (0 : C → ℝ) 1) := isCompact_Icc
  obtain ⟨K1, h1⟩ := hsq.contDiffOn.exists_lipschitzOnWith one_ne_zero hcv hcp
  obtain ⟨K2, h2⟩ := hG.contDiffOn.exists_lipschitzOnWith one_ne_zero hcv hcp
  obtain ⟨B, hB⟩ := hcp.exists_bound_of_continuousOn hG.continuous.continuousOn
  refine ⟨max K1 K2, max B 0, le_max_of_le_left K1.2, le_max_right _ _, fun x y a => ?_, fun x y => ?_,
    fun x a => ?_⟩
  · have h := h2.dist_le_mul _ (clamp_mem x) _ (clamp_mem y)
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist _ _ a).trans (h.trans ?_)
    exact mul_le_mul (le_max_right _ _) (clamp_lip x y) dist_nonneg (le_max_of_le_left K1.2)
  · have h := h1.dist_le_mul _ (clamp_mem x) _ (clamp_mem y)
    rw [← Real.dist_eq]
    exact h.trans (mul_le_mul (le_max_left _ _) (clamp_lip x y) dist_nonneg (le_max_of_le_left K1.2))
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (G M (clamp x)) a).trans ((hB _ (clamp_mem x)).trans (le_max_left _ _))

/-- The clamped field is bounded and Lipschitz, uniformly while δ stays above some η > 0. -/
lemma field_lip (M : C → C → ℝ) {η : ℝ} (hη : 0 < η) : ∃ K L : ℝ≥0, ∀ δ, η ≤ δ →
    LipschitzWith K (field M δ) ∧ ∀ x, ‖field M δ x‖ ≤ L := by
  obtain ⟨K, B, hK, hB, h1, h2, h3⟩ := parts M
  refine ⟨⟨K / η + B * K / η ^ 2, by positivity⟩, ⟨B / η, by positivity⟩, fun δ hδ => ⟨?_, fun x => ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun a => ?_
    rw [Real.dist_eq]
    show |G M (clamp x) a / max (1 - sq (clamp x)) δ - G M (clamp y) a / max (1 - sq (clamp y)) δ| ≤
      (K / η + B * K / η ^ 2) * dist x y
    set d := max (1 - sq (clamp x)) δ
    set d' := max (1 - sq (clamp y)) δ
    have hd : η ≤ d := hδ.trans (le_max_right _ _)
    have hd' : η ≤ d' := hδ.trans (le_max_right _ _)
    have hd0 : 0 < d := hη.trans_le hd
    have hd0' : 0 < d' := hη.trans_le hd'
    have hdd : |d' - d| ≤ K * dist x y := by
      have h := abs_max_sub_max_le_abs (1 - sq (clamp y)) (1 - sq (clamp x)) δ
      refine h.trans ?_
      rw [show 1 - sq (clamp y) - (1 - sq (clamp x)) = sq (clamp x) - sq (clamp y) by ring]
      exact h2 x y
    have e : G M (clamp x) a / d - G M (clamp y) a / d' =
        (G M (clamp x) a - G M (clamp y) a) / d + G M (clamp y) a * (d' - d) / (d * d') := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos hd0, abs_of_pos (mul_pos hd0 hd0'), add_mul]
    refine add_le_add ?_ ?_
    · rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (h1 x y a) hη hd
    · rw [div_mul_eq_mul_div, mul_assoc, pow_two]
      exact div_le_div₀ (by positivity) (mul_le_mul (h3 y a) hdd (abs_nonneg _) hB) (by positivity)
        (mul_le_mul hd hd' hη.le hd0.le)
  · refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun a => ?_
    show ‖G M (clamp x) a / max (1 - sq (clamp x)) δ‖ ≤ B / η
    have hd : η ≤ max (1 - sq (clamp x)) δ := hδ.trans (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hη.trans_le hd)]
    exact div_le_div₀ hB (h3 x a) hη hd

/-- The clamped field has a solution for all times from every start. -/
lemma global (M : C → C → ℝ) {u : ℝ} (hu : 0 < u) (x₀ : C → ℝ) : ∃ x : ℝ → C → ℝ, x 0 = x₀ ∧
    ContinuousOn x (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt x (field M (u * Real.exp (-t)) (x t)) (Set.Ici t) t) ∧
    ∀ t, 0 < t → HasDerivAt x (field M (u * Real.exp (-t)) (x t)) t := by
  have lip : ∀ T : ℝ, ∃ K L : ℝ≥0, ∀ t ≤ T, LipschitzWith K (field M (u * Real.exp (-t))) ∧
      ∀ x, ‖field M (u * Real.exp (-t)) x‖ ≤ L := fun T => by
    obtain ⟨K, L, h⟩ := field_lip M (η := u * Real.exp (-T)) (by positivity)
    exact ⟨K, L, fun t ht => h _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hu.le)⟩
  have loc : ∀ n : ℕ, ∃ x : ℝ → C → ℝ, x 0 = x₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) (n + 1),
      HasDerivWithinAt x (field M (u * Real.exp (-t)) (x t)) (Set.Icc 0 (n + 1)) t := fun n => by
    obtain ⟨K, L, h⟩ := lip (n + 1)
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    obtain ⟨N, hN⟩ : ∃ N : ℝ≥0, (N : ℝ) = n + 1 := ⟨⟨n + 1, hn⟩, rfl⟩
    have pl : IsPicardLindelof (fun t => field M (u * Real.exp (-t))) (⟨0, le_rfl, hn⟩ : Set.Icc (0 : ℝ) (n + 1))
        x₀ (L * N) 0 L K :=
      { lipschitzOnWith := fun t ht => (h t ht.2).1.lipschitzOnWith
        continuousOn := fun x _ => by
          refine continuousOn_pi.2 fun a => ?_
          refine continuousOn_const.div (by fun_prop) fun t _ => ?_
          exact (lt_max_of_lt_right (by positivity)).ne'
        norm_le := fun t ht x _ => (h t ht.2).2 x
        mul_max_le := by
          simp only [sub_zero, sub_self, max_eq_left hn, NNReal.coe_zero]
          rw [NNReal.coe_mul, hN] }
    exact pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose X hX0 hX using loc
  have right : ∀ n : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) (n + 1),
      HasDerivWithinAt (X n) (field M (u * Real.exp (-t)) (X n t)) (Set.Ici t) t := fun n t ht =>
    (hX n t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Set.Icc_subset_Icc_left ht.1))
  have agree : ∀ n m : ℕ, n ≤ m → Set.EqOn (X n) (X m) (Set.Icc 0 (n + 1)) := fun n m hnm => by
    obtain ⟨K, L, h⟩ := lip (n + 1)
    have hc : (n : ℝ) + 1 ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t => field M (u * Real.exp (-t)))
      (s := fun _ => Set.univ) (K := K) (fun t ht => (h t ht.2.le).1.lipschitzOnWith)
      (fun t ht => (hX n t ht).continuousWithinAt) (fun t ht => right n t ht) (fun _ _ => Set.mem_univ _)
      (fun t ht => ((hX m t ⟨ht.1, ht.2.trans hc⟩).continuousWithinAt).mono (Set.Icc_subset_Icc_right hc))
      (fun t ht => right m t ⟨ht.1, ht.2.trans_le hc⟩) (fun _ _ => Set.mem_univ _) (by rw [hX0, hX0])
  let x : ℝ → C → ℝ := fun t => X ⌊t⌋₊ t
  have hx : ∀ n : ℕ, Set.EqOn x (X n) (Set.Ico 0 (n + 1)) := fun n t ht => by
    have h1 : ⌊t⌋₊ ≤ n := Nat.lt_succ_iff.1 ((Nat.floor_lt ht.1).2 (by push_cast; exact ht.2))
    exact agree _ n h1 ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
  refine ⟨x, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hx 0 ⟨le_rfl, by positivity⟩, hX0]
  · have ht' : t ∈ Set.Ico (0 : ℝ) (⌊t⌋₊ + 1) := ⟨ht, Nat.lt_floor_add_one t⟩
    have h1 := (hX ⌊t⌋₊ t ⟨ht'.1, ht'.2.le⟩).continuousWithinAt
    have h2 : ContinuousWithinAt x (Set.Ico 0 (⌊t⌋₊ + 1)) t :=
      (h1.mono Set.Ico_subset_Icc_self).congr (fun s hs => hx _ hs) (hx _ ht')
    refine h2.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht'.2)] with s h3 h4
    exact ⟨h3, h4⟩
  · have ht' : t ∈ Set.Ico (0 : ℝ) (⌊t⌋₊ + 1) := ⟨ht, Nat.lt_floor_add_one t⟩
    have h1 := right ⌊t⌋₊ t ht'
    rw [← hx _ ht'] at h1
    refine h1.congr_of_eventuallyEq ?_ (hx _ ht')
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht'.2)] with s h3 h4
    exact hx _ ⟨ht.trans h3, h4⟩
  · have ht' : t ∈ Set.Ico (0 : ℝ) (⌊t⌋₊ + 1) := ⟨ht.le, Nat.lt_floor_add_one t⟩
    have h1 := (hX ⌊t⌋₊ t ⟨ht'.1, ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht ht'.2)
    rw [← hx _ ht'] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht ht'.2] with s hs
    exact hx _ ⟨hs.1.le, hs.2⟩

/-! ### The clamps never act -/

/-- A function whose right derivative is 0 where it is negative stays non-negative. -/
lemma nonneg {f f' : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici t) t) (h0 : 0 ≤ f 0)
    (hz : ∀ t, 0 ≤ t → f t < 0 → f' t = 0) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ f T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 1 + T := by linarith
  have h := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -f t) (f' := fun t => -f' t) (a := 0) (b := T)
    (B := fun t => ε / (1 + T) * (1 + t)) (B' := fun _ => ε / (1 + T))
    ((hc.mono Set.Icc_subset_Ici_self).neg) (fun t ht => (hd t ht.1).neg)
    (by have : 0 < ε / (1 + T) := by positivity
        linarith)
    (fun t => by simpa using ((hasDerivAt_id' t).const_add 1).const_mul (ε / (1 + T)))
    (fun t ht he => by
      have h1 : 0 < ε / (1 + T) * (1 + t) := by have := ht.1; positivity
      rw [hz t ht.1 (by linarith), neg_zero]
      positivity) ⟨hT, le_rfl⟩
  simp only [div_mul_cancel₀ _ hp.ne'] at h
  linarith

lemma sum_G (hM : Skew M) (y : C → ℝ) : ∑ a, G M y a = sq y * (∑ a, y a - 1) := by
  have h := ap_self hM y
  unfold G
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  linarith

lemma sq_nonneg' (y : C → ℝ) : 0 ≤ sq y := by unfold sq; exact sum_nonneg fun _ _ => sq_nonneg _

/-- Clamping brings a sum of non-negative numbers no further from 1. -/
lemma clamp_sum {x : C → ℝ} (hx : ∀ a, 0 ≤ x a) : |∑ a, clamp x a - 1| ≤ |∑ a, x a - 1| := by
  have e : ∀ a, clamp x a = min 1 (x a) := fun a => max_eq_right (le_min zero_le_one (hx a))
  by_cases h : ∀ a, x a ≤ 1
  · simp only [e, min_eq_right (h _), le_refl]
  · push Not at h
    obtain ⟨a, ha⟩ := h
    have h1 : 1 ≤ ∑ a, clamp x a := by
      have := single_le_sum (f := clamp x) (fun b _ => le_max_left _ _) (mem_univ a)
      rwa [e a, min_eq_left ha.le] at this
    have h2 : ∑ a, clamp x a ≤ ∑ a, x a := sum_le_sum fun b _ => by rw [e]; exact min_le_right _ _
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- |y|² ≤ y_a² + (1 − y_a)². -/
lemma sq_le {y : C → ℝ} (hy : IsLot y) (a : C) : sq y ≤ y a ^ 2 + (1 - y a) ^ 2 := by
  classical
  have h1 : ∑ b ∈ univ.erase a, y b = 1 - y a := by
    have := add_sum_erase univ y (mem_univ a); rw [hy.2] at this; linarith
  have h2 : ∑ b ∈ univ.erase a, y b ^ 2 ≤ (∑ b ∈ univ.erase a, y b) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun b _ => hy.1 b
  have h3 := add_sum_erase univ (fun b => y b ^ 2) (mem_univ a)
  unfold sq
  rw [h1] at h2
  linarith

/-- The chance of a is at most one: G_a ≤ (1 − |y|²)(1 − y_a). -/
lemma G_le (hM : Skew M) (hM1 : ∀ a b, M a b ≤ 1) {y : C → ℝ} (hy : IsLot y) (a : C) :
    G M y a ≤ (1 - sq y) * (1 - y a) := by
  classical
  have h0 : M a a = 0 := by have := hM a a; linarith
  have h1 : ∑ x, M a x * y x ≤ 1 - y a := by
    rw [← add_sum_erase univ _ (mem_univ a), h0, zero_mul, zero_add]
    have h2 := add_sum_erase univ y (mem_univ a)
    rw [hy.2] at h2
    have h3 : ∑ x ∈ univ.erase a, M a x * y x ≤ ∑ x ∈ univ.erase a, y x :=
      sum_le_sum fun x _ => by nlinarith [hy.1 x, hM1 a x]
    linarith
  have h4 := sq_le hy a
  have h5 := mul_le_mul_of_nonneg_left h1 (hy.1 a)
  unfold G ap
  nlinarith

/-- **The motion exists** from every start that is not a sure candidate. -/
theorem exists_motion (hM : Skew M) (hM1 : ∀ a b, M a b ≤ 1) {x₀ : C → ℝ} (h0 : IsLot x₀) (hs : sq x₀ < 1) :
    ∃ μ, Motion M μ ∧ μ 0 = x₀ := by
  obtain ⟨u, hu'⟩ : ∃ u, u = (1 - sq x₀) / 2 := ⟨_, rfl⟩
  have hu : 0 < u := by linarith
  obtain ⟨x, hx0, hc, hr, hd⟩ := global M hu x₀
  have hca : ∀ a, ContinuousOn (fun t => x t a) (Set.Ici 0) := fun a => (continuousOn_pi.1 hc) a
  have hra : ∀ t, 0 ≤ t → ∀ a, HasDerivWithinAt (fun s => x s a) (field M (u * Real.exp (-t)) (x t) a)
      (Set.Ici t) t := fun t ht a => (hasDerivWithinAt_pi.1 (hr t ht)) a
  have pos' : ∀ t, 0 ≤ t → ∀ a, 0 ≤ x t a := fun t ht a => by
    refine nonneg (hca a) (fun s hs => hra s hs a) (by rw [hx0]; exact h0.1 a) (fun s _ hneg => ?_) ht
    have h1 : clamp (x s) a = 0 := max_eq_left ((min_le_right _ _).trans hneg.le)
    unfold field G
    rw [h1, zero_mul, zero_div]
  have total : ∀ T, 0 ≤ T → ∑ a, x T a = 1 := fun T hT => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : C → ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := (sq : (C → ℝ) → ℝ)) (by unfold sq; fun_prop)
    have hη : 0 < u * Real.exp (-T) := by positivity
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => ∑ a, x t a - 1)
      (f' := fun t => ∑ a, field M (u * Real.exp (-t)) (x t) a) (δ := 0) (K := B / (u * Real.exp (-T))) (ε := 0)
      (a := 0) (b := T)
      (((continuousOn_finsetSum _ fun a _ => hca a).sub continuousOn_const).mono Set.Icc_subset_Ici_self)
      (fun t ht => (HasDerivWithinAt.fun_sum fun a _ => hra t ht.1 a).sub_const 1)
      (by simp [hx0, h0.2])
      (fun t ht => by
        have e : ∑ a, field M (u * Real.exp (-t)) (x t) a = sq (clamp (x t)) * (∑ a, clamp (x t) a - 1) /
            max (1 - sq (clamp (x t))) (u * Real.exp (-t)) := by
          unfold field; rw [← sum_div, sum_G hM]
        have hm : u * Real.exp (-T) ≤ max (1 - sq (clamp (x t))) (u * Real.exp (-t)) :=
          le_max_of_le_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [ht.2])) hu.le)
        have h1 := hB _ (clamp_mem (x t))
        rw [e, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hη.trans_le hm),
          div_mul_eq_mul_div]
        rw [Real.norm_eq_abs] at h1
        exact div_le_div₀ (mul_nonneg ((abs_nonneg _).trans h1) (abs_nonneg _))
          (mul_le_mul h1 (clamp_sum (pos' t ht.1)) (abs_nonneg _) ((abs_nonneg _).trans h1)) hη hm)
      T ⟨hT, le_rfl⟩
    rw [gronwallBound_ε0, zero_mul] at h
    have := norm_le_zero_iff.1 h
    linarith
  have lot : ∀ t, 0 ≤ t → IsLot (x t) := fun t ht => ⟨pos' t ht, total t ht⟩
  -- no candidate comes nearer to being sure than u e^(−t)
  have below : ∀ T, 0 ≤ T → ∀ a, x T a ≤ 1 - u * Real.exp (-T) := fun T hT a => by
    have mono : MonotoneOn (fun t => (1 - x t a) * Real.exp t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuousOn_const.sub (hca a)).mul Real.continuous_exp.continuousOn) ?_ ?_
      all_goals
        intro t ht
        rw [interior_Ici] at ht
        have h1 := (((hasDerivAt_pi.1 (hd t ht)) a).const_sub 1).fun_mul (Real.hasDerivAt_exp t)
      · exact h1.differentiableAt.differentiableWithinAt
      · rw [h1.deriv]
        have hl := lot t (le_of_lt ht)
        have h2 : field M (u * Real.exp (-t)) (x t) a ≤ 1 - x t a := by
          unfold field
          rw [clamp_eq hl]
          have hm : 0 < max (1 - sq (x t)) (u * Real.exp (-t)) := lt_max_of_lt_right (by positivity)
          have h3 : x t a ≤ 1 := by rw [← hl.2]; exact single_le_sum (fun b _ => hl.1 b) (mem_univ a)
          rw [div_le_iff₀ hm, mul_comm]
          exact (G_le hM hM1 hl a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
        have h4 := Real.exp_pos t
        nlinarith
    have h1 := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
    simp only [Real.exp_zero, mul_one, hx0] at h1
    have h2 : u ≤ 1 - x₀ a := by
      have h3 : x₀ a ^ 2 ≤ sq x₀ := single_le_sum (f := fun b => x₀ b ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
      nlinarith [sq_nonneg (1 - x₀ a)]
    have h3 : u * Real.exp (-T) ≤ (1 - x T a) * Real.exp T * Real.exp (-T) :=
      mul_le_mul_of_nonneg_right (h2.trans h1) (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
    linarith
  have den : ∀ t, 0 ≤ t → u * Real.exp (-t) ≤ 1 - sq (x t) := fun t ht => by
    have h1 : sq (x t) ≤ ∑ a, x t a * (1 - u * Real.exp (-t)) := sum_le_sum fun a _ => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (below t ht a) (pos' t ht a)
    rw [← sum_mul, total t ht] at h1
    linarith
  refine ⟨x, ⟨lot, fun t ht => ?_, hca, fun t ht a => ?_⟩, hx0⟩
  · have := den t ht
    have h2 : 0 < u * Real.exp (-t) := by positivity
    linarith
  · have h1 := (hasDerivAt_pi.1 (hd t ht)) a
    have e : field M (u * Real.exp (-t)) (x t) a = x t a * rate M (x t) a := by
      unfold field G rate
      rw [clamp_eq (lot t ht.le), max_eq_left (den t ht.le), mul_div_assoc]
    rwa [e] at h1

/-- **Proposition 2 (d)**: from every start that is not a sure candidate and has in the urn each candidate with a
positive chance under the pair lottery, there is a motion, and every motion from there converges to the pair
lottery. -/
theorem exists_converges (hM : Skew M) (hM1 : ∀ a b, M a b ≤ 1) {p x₀ : C → ℝ} (hp : IsPairL M p)
    (h0 : IsLot x₀) (hs : sq x₀ < 1) (hpos : ∀ a, 0 < p a → 0 < x₀ a) :
    (∃ μ, Motion M μ ∧ μ 0 = x₀) ∧ ∀ μ, Motion M μ → μ 0 = x₀ → Tendsto μ atTop (𝓝 p) :=
  ⟨exists_motion hM hM1 h0 hs, fun _ h e => converges hM hp h fun a ha => by rw [e]; exact hpos a ha⟩

end PairLottery
