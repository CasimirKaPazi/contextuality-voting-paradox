/-
  *What Smoothing Keeps of the Maximal Lottery* (`notes/alignment/what-smoothing-keeps.md`),
  Propositions 1 to 7.

  Setting. `M b x` is the margin of b over x, skew-symmetric (`Skew`), and `mp M p b` is (Mp)_b. For a
  penalty P on lotteries and a noise t, `Smooth M t P p` says that p is a lottery and that no lottery q has
  q·Mp − t P(q) above the value of p, which is −t P(p). `Logit M β p` is p_b = exp(β (Mp)_b) / Σ_c exp(β (Mp)_c).

  * `exists_smooth`, `smooth_unique`: **Proposition 1**, existence for a continuous convex penalty (Sion's
    minimax theorem) and uniqueness for a strictly convex one.
  * `pairL_smooth`: the pair lottery is the case P(p) = |p|²/2 with noise 1; `logit_smooth`: logit is the case
    P(p) = Σ p log p with noise 1/β. `exists_logit` is from Brouwer's theorem, `logit_unique` direct.
  * `least_penalty`, `margin_le`, `penalty_mono`, `limit`: **Proposition 2**.
  * `glues`, `joins`: **Proposition 3**.
  * `loss`: **Proposition 4**, from the condition of first order. The condition v‴ ≤ 0 of the note enters as
    what is used of it, that the tangent of v′ at 1/m lies above v′. `loss_logit` is the case β = m, from the
    definition of logit.
  * `logit_margin`, `loser_not_likeliest`, `winner_ge`: **Proposition 5**; the second for any response in which
    every candidate has a chance and a higher margin gives a higher one.
  * `logit_shift`: **Proposition 6** (a), the bound on the shift, with the inequality of Pinsker's kind that it
    needs (`sym_ge`).
  * `clones`: **Proposition 7**.
  * `scale_const`: a continuous response that does not see the unit of the margins is constant.
  * `two_rests`: the example of a regular response with two resting lotteries, from four values of the response.

  Not here: that v‴ ≤ 0 gives the condition of `loss`; the statements on lotteries over lotteries; the memory.
-/
module

public import Mathlib
public import Alignment.PairLottery
public import Alignment.SimplexCover

@[expose] public section

open Finset

namespace SmoothedLottery

open ClonesMaximal MaximalLotteries PairLottery

variable {C : Type*} [Fintype C]

/-- (Mp)_b, the margin of b against p. -/
def mp (M : C → C → ℝ) (p : C → ℝ) (b : C) : ℝ := ∑ x, M b x * p x

/-- The smoothed lottery with penalty P and noise t. -/
def Smooth (M : C → C → ℝ) (t : ℝ) (P : (C → ℝ) → ℝ) (p : C → ℝ) : Prop :=
  IsLot p ∧ ∀ q, IsLot q → ∑ b, q b * mp M p b - t * P q ≤ -(t * P p)

lemma mp_self {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) : ∑ b, p b * mp M p b = 0 := quad_zero hM p

lemma mp_swap {M : C → C → ℝ} (hM : Skew M) (p q : C → ℝ) :
    ∑ b, p b * mp M q b = -∑ b, q b * mp M p b := bil_swap hM p q

/-! ### Proposition 1 -/

/-- **Proposition 1**, existence. -/
theorem exists_smooth [Nonempty C] {M : C → C → ℝ} (hM : Skew M) {t : ℝ} (ht : 0 ≤ t) {P : (C → ℝ) → ℝ}
    (hP : Continuous P) (hc : ConvexOn ℝ (simplex C) P) : ∃ p, Smooth M t P p := by
  classical
  let f : (C → ℝ) → (C → ℝ) → ℝ := fun x y => ∑ b, y b * mp M x b - t * P y + t * P x
  have hne : (simplex C).Nonempty :=
    ⟨fun _ => 1 / Fintype.card C, fun _ => by positivity, by simp [Finset.card_univ]⟩
  have hS := convex_simplex (α := C)
  have hk := isCompact_simplex (α := C)
  have hcx : ∀ y, Continuous fun x => f x y := fun y => by simp only [f, mp]; fun_prop
  have hcy : ∀ x, Continuous fun y => f x y := fun x => by simp only [f, mp]; fun_prop
  have hvx : ∀ y ∈ simplex C, ConvexOn ℝ (simplex C) fun x => f x y := fun y _ => by
    refine ⟨hS, fun x hx z hz a b ha hb hab => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hc.2 hx hz ha hb hab) ht
    have h2 : ∑ i, y i * mp M (a • x + b • z) i =
        a * ∑ i, y i * mp M x i + b * ∑ i, y i * mp M z i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : mp M (a • x + b • z) i = a * mp M x i + b * mp M z i := by
        simp only [mp, mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun c _ => by ring
      rw [this]; ring
    simp only [f, smul_eq_mul] at h1 ⊢
    rw [h2]
    have : t * P y = a * (t * P y) + b * (t * P y) := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hvy : ∀ x ∈ simplex C, ConcaveOn ℝ (simplex C) fun y => f x y := fun x _ => by
    refine ⟨hS, fun y hy z hz a b ha hb hab => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hc.2 hy hz ha hb hab) ht
    have h2 : ∑ i, (a • y + b • z) i * mp M x i =
        a * ∑ i, y i * mp M x i + b * ∑ i, z i * mp M x i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [f, smul_eq_mul] at h1 ⊢
    rw [h2]
    have : t * P x = a * (t * P x) + b * (t * P x) := by rw [← add_mul, hab, one_mul]
    nlinarith
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := f) hne hS hk
    (fun y _ => (hcx y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y hy => (hvx y hy).quasiconvexOn)
    hS hne hk
    (fun x _ => (hcy x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x hx => (hvy x hx).quasiconcaveOn)
  refine ⟨a, ha, fun q hq => ?_⟩
  have h1 := hab b hb q hq
  simp only [f, mp_self hM] at h1
  linarith

/-- **Proposition 1**, uniqueness. -/
theorem smooth_unique {M : C → C → ℝ} (hM : Skew M) {t : ℝ} (ht : 0 < t) {P : (C → ℝ) → ℝ}
    (hc : StrictConvexOn ℝ (simplex C) P) {p q : C → ℝ} (hp : Smooth M t P p) (hq : Smooth M t P q) :
    p = q := by
  by_contra hne
  have h1 := hc.2 hp.1 hq.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hh : IsLot ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) :=
    convex_simplex hp.1 hq.1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hp.2 _ hh
  have h3 := hq.2 _ hh
  have e : ∀ g : C → ℝ, ∑ b, ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) b * g b =
      1 / 2 * ∑ b, p b * g b + 1 / 2 * ∑ b, q b * g b := fun g => by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, mp_self hM] at h2
  rw [e, mp_self hM, mp_swap hM p q] at h3
  have h4 := mul_lt_mul_of_pos_left h1 ht
  simp only [smul_eq_mul] at h4
  nlinarith

/-- The pair lottery is the case of the squares with noise 1. -/
theorem pairL_smooth {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} :
    IsPairL M p ↔ Smooth M 1 (fun q => PairLottery.sq q / 2) p := by
  have e : ∀ q : C → ℝ, ∑ b, (q b - ∑ x, M b x * p x) ^ 2 =
      PairLottery.sq q - 2 * ∑ b, q b * mp M p b + ∑ b, mp M p b ^ 2 := fun q => by
    unfold PairLottery.sq mp
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  constructor
  · intro h
    refine ⟨h.1, fun q hq => ?_⟩
    have h1 := (nearest_iff hM h.1).1 h q hq
    rw [e, e, mp_self hM] at h1
    linarith
  · intro h
    refine (nearest_iff hM h.1).2 fun q hq => ?_
    have h1 := h.2 q hq
    rw [e, e, mp_self hM]
    linarith

/-! ### Proposition 2 -/

/-- **Proposition 2 (a)**: no maximal lottery has a smaller penalty. -/
theorem least_penalty {M : C → C → ℝ} (hM : Skew M) {t : ℝ} (ht : 0 < t) {P : (C → ℝ) → ℝ} {p q : C → ℝ}
    (hp : Smooth M t P p) (hq : IsLot q) (hm : ∀ b, mp M q b ≤ 0) : P p ≤ P q := by
  have h1 := hp.2 q hq
  rw [mp_swap hM q p] at h1
  have h2 : ∑ b, p b * mp M q b ≤ 0 :=
    sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (hp.1.1 b) (hm b)
  exact le_of_mul_le_mul_left (by linarith) ht

/-- **Proposition 2 (b)**: the margin of a candidate against p. -/
theorem margin_le [DecidableEq C] {M : C → C → ℝ} {t : ℝ} {P : (C → ℝ) → ℝ} {p : C → ℝ}
    (hp : Smooth M t P p) (b : C) : mp M p b ≤ t * (P (Pi.single b 1) - P p) := by
  have h := hp.2 (Pi.single b 1) ⟨fun i => by by_cases h : i = b <;> simp [h], by simp⟩
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h
  linarith

/-- **Proposition 2 (c)**: more noise, less penalty. -/
theorem penalty_mono {M : C → C → ℝ} (hM : Skew M) {t t' : ℝ} (ht : t < t') {P : (C → ℝ) → ℝ}
    {p p' : C → ℝ} (hp : Smooth M t P p) (hp' : Smooth M t' P p') : P p' ≤ P p := by
  have h1 := hp.2 p' hp'.1
  have h2 := hp'.2 p hp.1
  rw [mp_swap hM p p'] at h2
  exact le_of_mul_le_mul_left (by linarith : (t' - t) * P p' ≤ (t' - t) * P p) (by linarith)

/-- **Proposition 2 (d)**: a limit for noise going to zero is a maximal lottery of least penalty. -/
theorem limit [DecidableEq C] {M : C → C → ℝ} (hM : Skew M) {P : (C → ℝ) → ℝ} (hP : Continuous P) {t : ℕ → ℝ}
    (ht : ∀ k, 0 < t k) (ht0 : Filter.Tendsto t Filter.atTop (nhds 0)) {p : ℕ → C → ℝ} {l : C → ℝ}
    (hp : ∀ k, Smooth M (t k) P (p k)) (hl : Filter.Tendsto p Filter.atTop (nhds l)) :
    IsLot l ∧ (∀ b, mp M l b ≤ 0) ∧ ∀ q, IsLot q → (∀ b, mp M q b ≤ 0) → P l ≤ P q := by
  have hPl := (hP.tendsto l).comp hl
  refine ⟨isCompact_simplex.isClosed.mem_of_tendsto hl (Filter.Eventually.of_forall fun k => (hp k).1),
    fun b => ?_, fun q hq hm => ?_⟩
  · have hc : Continuous fun x : C → ℝ => mp M x b := by unfold mp; fun_prop
    have h1 := (hc.tendsto l).comp hl
    have h2 := ht0.mul ((tendsto_const_nhds (x := P (Pi.single b 1))).sub hPl)
    rw [zero_mul] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => margin_le (hp k) b
  · exact le_of_tendsto' hPl fun k => least_penalty hM (ht k) (hp k) hq hm

/-! ### Proposition 3 -/

/-- **Proposition 3 (a)**: with margins as shares, two electorates with the same lottery have it together. -/
theorem glues {M M' : C → C → ℝ} {t : ℝ} {P : (C → ℝ) → ℝ} {p : C → ℝ} (h : Smooth M t P p)
    (h' : Smooth M' t P p) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    Smooth (fun b x => w * M b x + (1 - w) * M' b x) t P p := by
  refine ⟨h.1, fun q hq => ?_⟩
  have e : ∑ b, q b * mp (fun b x => w * M b x + (1 - w) * M' b x) p b =
      w * ∑ b, q b * mp M p b + (1 - w) * ∑ b, q b * mp M' p b := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have : mp (fun b x => w * M b x + (1 - w) * M' b x) p b = w * mp M p b + (1 - w) * mp M' p b := by
      simp only [mp, mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [this]; ring
  have h2 := mul_le_mul_of_nonneg_left (h.2 q hq) h0
  have h3 := mul_le_mul_of_nonneg_left (h'.2 q hq) (sub_nonneg.2 h1)
  rw [e]
  nlinarith

/-- **Proposition 3 (b)**: with margins as counts, a voter with the comparisons v who joins does not lose: a
    draw from the lottery with her beats a draw from the one without at least as often as the reverse. -/
theorem joins {M v : C → C → ℝ} (hM : Skew M) {t : ℝ} {P : (C → ℝ) → ℝ} {p q : C → ℝ}
    (hv : Skew v) (hq : Smooth M t P q) (hp : Smooth (fun b x => M b x + v b x) t P p) :
    0 ≤ ∑ b, p b * mp v q b := by
  have h1 := hq.2 p hp.1
  have h2 := hp.2 q hq.1
  have e : ∑ b, q b * mp (fun b x => M b x + v b x) p b = ∑ b, q b * mp M p b + ∑ b, q b * mp v p b := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [mp, add_mul, sum_add_distrib]; ring
  rw [e, mp_swap hM q p, mp_swap hv q p] at h2
  linarith

/-! ### Proposition 4 -/

/-- **Proposition 4**: the best guarantee. d is the derivative of the penalty of one candidate; `h1` is the
    condition of first order, `h2` that d lies below its tangent at 1/m, whose slope is 1/t. -/
theorem loss {V : Type*} [Fintype V] [Nonempty V] [Nonempty C] (r : V → C → ℕ) {p : C → ℝ} (hp : IsLot p)
    {d : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h1 : ∀ b, mp (mrg r) p b ≤ t * (d (p b) - ∑ x, p x * d (p x)))
    (h2 : ∀ b, d (p b) ≤ d (1 / Fintype.card C) + (p b - 1 / Fintype.card C) / t)
    (h3 : ConvexOn ℝ (Set.Icc 0 1) fun x => x * d x) :
    defeat r p ≤ ((Fintype.card C : ℝ) - 1) / (2 * Fintype.card C) := by
  have hm : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (Fintype.card C : ℝ) with hmdef
  have hle : ∀ b, p b ≤ 1 := fun b => hp.2 ▸ single_le_sum (fun i _ => hp.1 i) (mem_univ b)
  have hJ : d (1 / m) ≤ ∑ x, p x * d (p x) := by
    have h := h3.map_sum_le (t := univ) (w := fun _ : C => 1 / m) (p := p) (fun _ _ => by positivity)
      (by simp [Finset.card_univ, ← hmdef, hm.ne']) fun i _ => ⟨hp.1 i, hle i⟩
    simp only [smul_eq_mul, ← mul_sum, hp.2, mul_one] at h
    exact le_of_mul_le_mul_left h (by positivity)
  refine sup'_le _ _ fun b _ => (against_le r hp b).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (h2 b) ht.le
  have h5 := mul_le_mul_of_nonneg_left hJ ht.le
  have h6 : t * ((p b - 1 / m) / t) = p b - 1 / m := by field_simp
  have h7 : ap (mrg r) p b = mp (mrg r) p b - p b := rfl
  have h8 := h1 b
  have h9 : (m - 1) / (2 * m) = (1 - 1 / m) / 2 := by field_simp
  rw [h7, h9]
  nlinarith

/-! ### Logit -/

/-- The weight of all candidates, the denominator of logit. -/
noncomputable def Z (M : C → C → ℝ) (β : ℝ) (p : C → ℝ) : ℝ := ∑ c, Real.exp (β * mp M p c)

/-- The logit case: p is proportional to exp(β Mp). -/
def Logit (M : C → C → ℝ) (β : ℝ) (p : C → ℝ) : Prop := ∀ b, p b = Real.exp (β * mp M p b) / Z M β p

lemma Z_pos [Nonempty C] (M : C → C → ℝ) (β : ℝ) (p : C → ℝ) : 0 < Z M β p :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma logit_lot [Nonempty C] {M : C → C → ℝ} {β : ℝ} {p : C → ℝ} (h : Logit M β p) : IsLot p :=
  ⟨fun b => by rw [h b]; exact div_nonneg (Real.exp_pos _).le (Z_pos M β p).le, by
    rw [sum_congr rfl fun b _ => h b, ← sum_div]; exact div_self (Z_pos M β p).ne'⟩

lemma logit_pos [Nonempty C] {M : C → C → ℝ} {β : ℝ} {p : C → ℝ} (h : Logit M β p) (b : C) : 0 < p b := by
  rw [h b]; exact div_pos (Real.exp_pos _) (Z_pos M β p)

lemma logit_log [Nonempty C] {M : C → C → ℝ} {β : ℝ} {p : C → ℝ} (h : Logit M β p) (b : C) :
    Real.log (p b) = β * mp M p b - Real.log (Z M β p) := by
  conv_lhs => rw [h b]
  rw [Real.log_div (Real.exp_pos _).ne' (Z_pos M β p).ne', Real.log_exp]

/-- The entropy. -/
noncomputable def ent (p : C → ℝ) : ℝ := -∑ x, p x * Real.log (p x)

/-- **Proposition 5 (a)**: the margin of b against p is (log p_b + H)/β. -/
theorem logit_margin [Nonempty C] {M : C → C → ℝ} (hM : Skew M) {β : ℝ} {p : C → ℝ} (h : Logit M β p) (b : C) :
    β * mp M p b = Real.log (p b) + ent p := by
  have h1 : ent p = Real.log (Z M β p) := by
    unfold ent
    have : ∑ x, p x * Real.log (p x) = β * ∑ x, p x * mp M p x - Real.log (Z M β p) * ∑ x, p x := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by rw [logit_log h x]; ring
    rw [this, mp_self hM, (logit_lot h).2]; ring
  rw [h1, logit_log h b]; ring

/-- Logit is the case of the entropy with noise 1/β. -/
theorem logit_smooth [Nonempty C] {M : C → C → ℝ} (hM : Skew M) {β : ℝ} (hβ : 0 < β) {p : C → ℝ}
    (h : Logit M β p) : Smooth M β⁻¹ (fun q => ∑ x, q x * Real.log (q x)) p := by
  refine ⟨logit_lot h, fun q hq => ?_⟩
  have h1 : ∑ b, q b * (β * mp M p b) = ∑ b, q b * Real.log (p b) + ent p := by
    rw [← mul_one (ent p), ← hq.2, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by rw [logit_margin hM h b]; ring
  have h2 : ∑ b, q b * Real.log (p b) - ∑ b, q b * Real.log (q b) ≤ 0 := by
    have : ∑ b, (p b - q b) = 0 := by rw [sum_sub_distrib, (logit_lot h).2, hq.2, sub_self]
    rw [← this, ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    rcases (hq.1 b).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using (logit_pos h b).le
    · have hl := Real.log_le_sub_one_of_pos (div_pos (logit_pos h b) h0)
      rw [Real.log_div (logit_pos h b).ne' h0.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl h0.le
      have e : q b * (p b / q b - 1) = p b - q b := by field_simp
      linarith
  have h3 : ∑ b, q b * mp M p b = β⁻¹ * ∑ b, q b * (β * mp M p b) := by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by field_simp
  have h4 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hβ).le h2
  rw [h3, h1]
  unfold ent
  nlinarith

/-- Logit has a solution, from Brouwer's theorem. -/
theorem exists_logit [Nonempty C] (M : C → C → ℝ) (β : ℝ) : ∃ p, Logit M β p := by
  have hc : Continuous fun p : C → ℝ => fun b => Real.exp (β * mp M p b) / Z M β p := by
    refine continuous_pi fun b => Continuous.div ?_ ?_ fun p => (Z_pos M β p).ne'
    · unfold mp; fun_prop
    · unfold Z mp; fun_prop
  obtain ⟨p, _, hp⟩ := SimplexCover.brouwer hc.continuousOn fun p _ =>
    ⟨fun b => div_nonneg (Real.exp_pos _).le (Z_pos M β p).le, by
      rw [← sum_div]; exact div_self (Z_pos M β p).ne'⟩
  exact ⟨p, fun b => (congrFun hp b).symm⟩

/-- (a − b)(log a − log b) ≥ 2(a − b)²/(a + b). -/
lemma log_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * ((a - b) ^ 2 / (a + b)) ≤ (a - b) * (Real.log a - Real.log b) := by
  wlog h : b ≤ a generalizing a b
  · have := this hb ha (le_of_not_ge h)
    rw [add_comm a b, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
    linarith
  have h1 := Real.le_log_one_add_of_nonneg (x := (a - b) / b) (div_nonneg (sub_nonneg.2 h) hb.le)
  have e1 : 1 + (a - b) / b = a / b := by field_simp; ring
  have e2 : 2 * ((a - b) / b) / ((a - b) / b + 2) = 2 * (a - b) / (a + b) := by
    have : (a - b) / b + 2 = (a + b) / b := by field_simp; ring
    rw [this]; field_simp
  rw [e1, e2, Real.log_div ha.ne' hb.ne'] at h1
  calc 2 * ((a - b) ^ 2 / (a + b)) = (a - b) * (2 * (a - b) / (a + b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)

/-- For lotteries without zeros, Σ (p − q)(log p − log q) ≥ (Σ |p − q|)². -/
lemma sym_ge {p q : C → ℝ} (hp : IsLot p) (hq : IsLot q) (h0 : ∀ b, 0 < p b) (h1 : ∀ b, 0 < q b) :
    (∑ b, |p b - q b|) ^ 2 ≤ ∑ b, (p b - q b) * (Real.log (p b) - Real.log (q b)) := by
  have h := sq_sum_div_le_sum_sq_div (univ : Finset C) (fun b => |p b - q b|)
    (g := fun b => p b + q b) fun b _ => add_pos (h0 b) (h1 b)
  rw [sum_add_distrib, hp.2, hq.2] at h
  have h2 : ∑ b, 2 * (|p b - q b| ^ 2 / (p b + q b)) ≤
      ∑ b, (p b - q b) * (Real.log (p b) - Real.log (q b)) :=
    sum_le_sum fun b _ => by rw [sq_abs]; exact log_mean (h0 b) (h1 b)
  rw [← mul_sum] at h2
  linarith

/-- What a change of the margins does: Σ (p′ − p)(log p′ − log p) = β (p′ − p)·(M′ − M)p′. -/
lemma logit_key [Nonempty C] {M M' : C → C → ℝ} (hM : Skew M) (hM' : Skew M') {β : ℝ} {p p' : C → ℝ}
    (h : Logit M β p) (h' : Logit M' β p') :
    ∑ b, (p' b - p b) * (Real.log (p' b) - Real.log (p b)) =
      β * ∑ b, (p' b - p b) * mp (fun b x => M' b x - M b x) p' b := by
  have e1 : ∑ b, (p' b - p b) * (Real.log (p' b) - Real.log (p b)) =
      β * (∑ b, p' b * mp M' p' b - ∑ b, p' b * mp M p b - ∑ b, p b * mp M' p' b + ∑ b, p b * mp M p b)
        + (Real.log (Z M β p) - Real.log (Z M' β p')) * (∑ b, p' b - ∑ b, p b) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun b _ => by rw [logit_log h b, logit_log h' b]; ring
  have e2 : ∑ b, (p' b - p b) * mp (fun b x => M' b x - M b x) p' b =
      ∑ b, p' b * mp M' p' b - ∑ b, p' b * mp M p' b - ∑ b, p b * mp M' p' b + ∑ b, p b * mp M p' b := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have : mp (fun b x => M' b x - M b x) p' b = mp M' p' b - mp M p' b := by
      simp only [mp, sub_mul, sum_sub_distrib]
    rw [this]; ring
  rw [e1, e2, (logit_lot h).2, (logit_lot h').2, mp_self hM, mp_self hM, mp_self hM', mp_swap hM p p']
  ring

/-- Logit has one solution. -/
theorem logit_unique [Nonempty C] {M : C → C → ℝ} (hM : Skew M) {β : ℝ} {p q : C → ℝ}
    (hp : Logit M β p) (hq : Logit M β q) : p = q := by
  have h1 := sym_ge (logit_lot hq) (logit_lot hp) (logit_pos hq) (logit_pos hp)
  rw [logit_key hM hM hp hq] at h1
  simp only [mp, sub_self, zero_mul, sum_const_zero, mul_zero] at h1
  have h2 : ∑ b, |q b - p b| = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  funext b
  have := (sum_eq_zero_iff_of_nonneg fun b _ => abs_nonneg _).1 h2 b (mem_univ b)
  linarith [abs_eq_zero.1 this]

/-- **Proposition 6 (a)**: if no margin moves by more than e, the lottery moves by at most βe in all. For one
    ballot among n, with margins as shares, e = 2/n. -/
theorem logit_shift [Nonempty C] {M M' : C → C → ℝ} (hM : Skew M) (hM' : Skew M') {β e : ℝ} (hβ : 0 ≤ β)
    {p p' : C → ℝ} (h : Logit M β p) (h' : Logit M' β p') (he : ∀ b x, |M' b x - M b x| ≤ e) :
    ∑ b, |p' b - p b| ≤ β * e := by
  have h1 := sym_ge (logit_lot h') (logit_lot h) (logit_pos h') (logit_pos h)
  rw [logit_key hM hM' h h'] at h1
  have hb : ∀ b, |mp (fun b x => M' b x - M b x) p' b| ≤ e := fun b => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |(M' b x - M b x) * p' x| ≤ ∑ x, e * p' x := sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_pos (logit_pos h' x)]
          exact mul_le_mul_of_nonneg_right (he b x) (logit_pos h' x).le
      _ = e := by rw [← mul_sum, (logit_lot h').2, mul_one]
  have h2 : ∑ b, (p' b - p b) * mp (fun b x => M' b x - M b x) p' b ≤ (∑ b, |p' b - p b|) * e := by
    rw [sum_mul]
    refine sum_le_sum fun b _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
  set S := ∑ b, |p' b - p b| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun b _ => abs_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    obtain ⟨b⟩ := ‹Nonempty C›
    exact mul_nonneg hβ ((abs_nonneg _).trans (he b b))
  · exact le_of_mul_le_mul_left (by nlinarith : S * S ≤ S * (β * e)) h0

/-- **Proposition 4** for logit: β = m gives the best guarantee. -/
theorem loss_logit {V : Type*} [Fintype V] [Nonempty V] [Nonempty C] (r : V → C → ℕ) {p : C → ℝ}
    (h : Logit (mrg r) (Fintype.card C) p) :
    defeat r p ≤ ((Fintype.card C : ℝ) - 1) / (2 * Fintype.card C) := by
  have hm : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  refine loss r (logit_lot h) (d := Real.log) (t := 1 / Fintype.card C) (by positivity) (fun b => ?_)
    (fun b => ?_) (Real.convexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 1))
  · have := logit_margin (mrg_skew r) h b
    unfold ent at this
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm]
    linarith
  · have hl := Real.log_le_sub_one_of_pos (mul_pos hm (logit_pos h b))
    rw [Real.log_mul hm.ne' (logit_pos h b).ne'] at hl
    have : (p b - 1 / Fintype.card C) / (1 / (Fintype.card C : ℝ)) = Fintype.card C * p b - 1 := by field_simp
    rw [this, one_div, Real.log_inv]
    linarith

/-! ### Proposition 5 -/

/-- **Proposition 5 (b)**: under any response that gives every candidate a chance and a higher margin a higher
    one, a candidate beaten by every other is not the likeliest. -/
theorem loser_not_likeliest {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (h0 : ∀ b, 0 < p b)
    (hmono : ∀ a b, mp M p a < mp M p b → p a < p b) {l c : C} (hc : c ≠ l) (hl : ∀ x, x ≠ l → M l x < 0) :
    ∃ b, p l < p b := by
  have h1 : mp M p l < 0 := by
    refine sum_neg' (fun x _ => ?_) ⟨c, mem_univ c, mul_neg_of_neg_of_pos (hl c hc) (h0 c)⟩
    by_cases hx : x = l
    · have := hM l l
      rw [hx, show M l l = 0 by linarith, zero_mul]
    · exact (mul_neg_of_neg_of_pos (hl x hx) (h0 x)).le
  obtain ⟨b, hb⟩ : ∃ b, 0 ≤ mp M p b := by
    by_contra hno
    push Not at hno
    have := sum_neg' (s := univ) (f := fun b => p b * mp M p b)
      (fun b _ => (mul_neg_of_pos_of_neg (h0 b) (hno b)).le)
      ⟨c, mem_univ c, mul_neg_of_pos_of_neg (h0 c) (hno c)⟩
    rw [mp_self hM] at this
    exact lt_irrefl _ this
  exact ⟨b, hmono l b (h1.trans_le hb)⟩

/-- **Proposition 5 (c)**: under logit a candidate whom no other beats has at least the chance 1/m. -/
theorem winner_ge [Nonempty C] {M : C → C → ℝ} (hM : Skew M) {β : ℝ} (hβ : 0 ≤ β) {p : C → ℝ}
    (h : Logit M β p) {w : C} (hw : ∀ x, 0 ≤ M w x) : 1 / (Fintype.card C : ℝ) ≤ p w := by
  have hm : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h1 : 0 ≤ β * mp M p w :=
    mul_nonneg hβ (sum_nonneg fun x _ => mul_nonneg (hw x) (logit_pos h x).le)
  rw [logit_margin hM h w] at h1
  have h2 : ent p ≤ Real.log (Fintype.card C) := by
    unfold ent
    have : ∑ x, (p x * -Real.log (p x) - p x * Real.log (Fintype.card C)) ≤
        ∑ x, (1 / (Fintype.card C : ℝ) - p x) := sum_le_sum fun x _ => by
      have hx := logit_pos h x
      have hl := Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos hm hx))
      rw [Real.log_inv, Real.log_mul hm.ne' hx.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl hx.le
      have e : p x * ((Fintype.card C * p x)⁻¹ - 1) = 1 / (Fintype.card C : ℝ) - p x := by field_simp
      linarith
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, (logit_lot h).2] at this
    simp only [mul_neg, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul] at this
    rw [mul_one_div_cancel hm.ne'] at this
    linarith
  rw [one_div, ← Real.log_le_log_iff (inv_pos.2 hm) (logit_pos h w), Real.log_inv]
  linarith

/-! ### Proposition 7 -/

/-- **Proposition 7**: let the candidates of X have the same margin `G y` against each y outside X. Their chance
    together is e^H times the weight that one of them would have with no contest inside X, where H is the
    entropy of the division inside X. -/
theorem clones [DecidableEq C] [Nonempty C] {M : C → C → ℝ} (hM : Skew M) {β : ℝ} {p : C → ℝ} (h : Logit M β p)
    {X : Finset C} (hX : X.Nonempty) {G : C → ℝ} (hG : ∀ c ∈ X, ∀ y ∉ X, M c y = G y) :
    ∑ c ∈ X, p c = Real.exp (-∑ c ∈ X, p c / (∑ a ∈ X, p a) * Real.log (p c / ∑ a ∈ X, p a)) *
      (Real.exp (β * ∑ y ∈ Xᶜ, G y * p y) / Z M β p) := by
  set s := ∑ c ∈ X, p c with hs
  have hs0 : 0 < s := sum_pos (fun c _ => logit_pos h c) hX
  have h1 : ∑ c ∈ X, p c * ∑ x ∈ X, M c x * p x = 0 := by
    have e : ∑ c ∈ X, p c * ∑ x ∈ X, M c x * p x = -∑ c ∈ X, p c * ∑ x ∈ X, M c x * p x := by
      simp only [mul_sum]
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun c _ => by rw [hM c b]; ring
    linarith
  have h2 : ∀ c ∈ X, mp M p c = ∑ x ∈ X, M c x * p x + ∑ y ∈ Xᶜ, G y * p y := fun c hc => by
    unfold mp
    rw [← sum_add_sum_compl X]
    exact congrArg _ (sum_congr rfl fun y hy => by rw [hG c hc y (mem_compl.1 hy)])
  have h3 : ∑ c ∈ X, p c * Real.log (p c) = s * (β * ∑ y ∈ Xᶜ, G y * p y - Real.log (Z M β p)) := by
    have : ∑ c ∈ X, p c * Real.log (p c) = β * ∑ c ∈ X, p c * ∑ x ∈ X, M c x * p x +
        (∑ c ∈ X, p c) * (β * ∑ y ∈ Xᶜ, G y * p y - Real.log (Z M β p)) := by
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun c hc => by rw [logit_log h c, h2 c hc]; ring
    rw [this, h1, mul_zero, zero_add]
  have h4 : ∑ c ∈ X, p c / s * Real.log (p c / s) =
      β * ∑ y ∈ Xᶜ, G y * p y - Real.log (Z M β p) - Real.log s := by
    have : ∑ c ∈ X, p c / s * Real.log (p c / s) =
        (∑ c ∈ X, p c * Real.log (p c)) / s - (∑ c ∈ X, p c) / s * Real.log s := by
      rw [sum_div, sum_div, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by rw [Real.log_div (logit_pos h c).ne' hs0.ne']; ring
    rw [this, h3, ← hs]
    field_simp
  rw [h4, ← Real.exp_log (Z_pos M β p), ← Real.exp_sub, ← Real.exp_add, Real.log_exp]
  rw [show -(β * ∑ y ∈ Xᶜ, G y * p y - Real.log (Z M β p) - Real.log s) +
    (β * ∑ y ∈ Xᶜ, G y * p y - Real.log (Z M β p)) = Real.log s by ring, Real.exp_log hs0]

/-! ### Weaker conditions on the response -/

omit [Fintype C] in
/-- A response that is continuous at zero and does not see the unit of the margins is constant. -/
theorem scale_const {Q : (C → ℝ) → C → ℝ} (hc : ContinuousAt Q 0)
    (hs : ∀ l : ℝ, 0 < l → ∀ g, Q (l • g) = Q g) (g : C → ℝ) : Q g = Q 0 := by
  have h1 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) • g) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const g
    rwa [zero_smul] at h
  have h2 : Filter.Tendsto (fun k : ℕ => Q ((1 / ((k : ℝ) + 1)) • g)) Filter.atTop (nhds (Q 0)) := hc.tendsto.comp h1
  simp only [hs _ (Nat.one_div_pos_of_nat (α := ℝ))] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-- Two candidates with the margin 3/5, and the response p_a : p_b = f(margin of a) : f(margin of b). If f has the
    four values named, which rise with the margin, the lotteries (2/3, 1/3) and (4/5, 1/5) both answer
    themselves. -/
theorem two_rests {f : ℝ → ℝ} (h1 : f (-12 / 25) = 1) (h2 : f (-2 / 5) = 21 / 10) (h3 : f (3 / 25) = 4)
    (h4 : f (1 / 5) = 21 / 5) :
    ∀ p ∈ ({2 / 3, 4 / 5} : Set ℝ), p = f (3 / 5 * (1 - p)) / (f (3 / 5 * (1 - p)) + f (-(3 / 5) * p)) := by
  intro p hp
  rcases hp with rfl | rfl
  · rw [show (3 / 5 * (1 - 2 / 3) : ℝ) = 1 / 5 by norm_num, show (-(3 / 5) * (2 / 3) : ℝ) = -2 / 5 by norm_num,
      h2, h4]; norm_num
  · rw [show (3 / 5 * (1 - 4 / 5) : ℝ) = 3 / 25 by norm_num, show (-(3 / 5) * (4 / 5) : ℝ) = -12 / 25 by norm_num,
      h1, h3]; norm_num

end SmoothedLottery
