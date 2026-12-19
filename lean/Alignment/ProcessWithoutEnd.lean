/-
  *A Process without a Fixed End* (`notes/alignment/process-without-end.md`), Propositions 1,
  3 and 5.

  Setting. A finite non-empty set A of m actions and a sequence u of payoff vectors
  u t : A → ℝ with values in [0, 1]. `cum u t a` is U_t(a), the total of a over the stages
  before t; `weights η u t` is the lottery of the rule of weights at stage t, proportional to
  exp(η U_t(a)); `gain η u t` is the mean ⟨p_t, u_t⟩ under it. Stages are counted from 0, so
  "the first T stages" are t < T.

  Why a statement for all sequences covers an adversary who sees the lottery. The lottery of
  stage t depends on u only through u 0, …, u (t − 1) (`weights_past`). A conduct of the others
  that chooses u t knowing the rule, the history and the lottery of stage t produces one
  sequence u, and the theorems below hold for every sequence. So they hold for every such
  conduct, with no assumption on how it is computed; the inequality is about numbers, not
  chances, and nothing about the draw enters.

  * `hoeffding_finite`: Hoeffding's lemma for a finite lottery p and values x in [0, 1],
    Σ p_a exp(η x_a) ≤ exp(η Σ p_a x_a + η²/8), from Mathlib's
    `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` on the measure of p.
  * `wsum_step`, `wsum_le`: W_{t+1} ≤ W_t exp(η ⟨p_t, u_t⟩ + η²/8), and so
    W_T ≤ m exp(η Σ_{t<T} ⟨p_t, u_t⟩ + T η²/8).
  * `prop1`, `prop1_max`: **Proposition 1** for every η > 0, with the sharp constant:
    Σ_{t<T} ⟨p_t, u_t⟩ ≥ U_T(a) − log m / η − η T / 8 for every action a, and so for the
    largest U_T(a).
  * `prop1_tuned`: with η = √(8 log m / T) the term is √(T log m / 2). Stated for m ≥ 2 and
    T ≥ 1, where η > 0; for m = 1 the note's η is 0, the rule is the one action and the
    bound holds with equality, which is not stated here.
  * `prop3_count`: **Proposition 3**, the count. For actions a t, forecasts f t and payoffs
    x t ≤ 1 with x t ≤ w wherever f t = a t, the total over T stages is at most
    R w + (T − R), R the number of stages at which the forecast is right. No bound on w and
    no lower bound on x are needed.
  * `prop3_share`: if the total is at least T (v − ε), then R / T ≤ (1 − v + ε)/(1 − w). This
    needs w < 1, which the note uses by dividing by 1 − w and does not state; it holds under
    the hypothesis w < v of Proposition 4, since v ≤ 1.
  * `prop3_worst`, `prop3_no_draws`: the step from the game to the count. With u b c the
    payoff of b against c, the pure floor w = max_b min_c u b c, and the others answering the
    forecast action with a worst answer, the payoff at a stage with a right forecast is at most
    w; a rule without draws is its own forecast and earns at most T w over T stages.
  * `IsPolls`, `polls`, `polls_isPolls`: the polls of Proposition 5, given by their defining
    equation p_t(a) ∝ exp(η Σ_{s<t} (M p_s)_a), and a sequence that satisfies it, by
    recursion on the stage.
  * `polls_weights`: the polls are the rule of weights with the parameter 2η for the payoffs
    (1 + (M p_t)_a)/2, the margins rescaled from [−1, 1] to [0, 1].
  * `prop5`: **Proposition 5**. For skew-symmetric margins M with |M a b| ≤ 1 (`Skew` of
    `Symmetry/ClonesMaximal.lean`), η > 0 and T ≥ 1, every candidate a has a margin of at most
    log m / (η T) + η / 2 against the mean of the first T polls. The step is that a poll has
    margin zero against itself, Σ_a p_a (M p)_a = 0 (`ClonesMaximal.inner_zero`).
  * `prop5_tuned`: with η = √(2 log m / T) the bound is √(2 log m / T), for m ≥ 2.

  Not here: Corollary 2 (it needs the minimax theorem for one side), Proposition 4, which
  puts the others together, and the statements on what is drawn as against the lotteries.
-/
module

public import Mathlib
public import Symmetry.ClonesMaximal

@[expose] public section

open Finset Real

namespace ProcessWithoutEnd

variable {A : Type*} [Fintype A]

/-- Hoeffding's lemma for a finite lottery: for p a lottery and values in [0, 1],
    log Σ p_a exp(η x_a) ≤ η Σ p_a x_a + η²/8, written without the logarithm. -/
theorem hoeffding_finite (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (x : A → ℝ) (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (η : ℝ) :
    ∑ a, p a * exp (η * x a) ≤ exp (η * ∑ a, p a * x a + η ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hsum : ∑ a, ENNReal.ofReal (p a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp0 a), hp1, ENNReal.ofReal_one]
  let P : PMF A := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) hsum
  let μ := P.toMeasure
  have hint : ∀ f : A → ℝ, ∫ a, f a ∂μ = ∑ a, p a * f a := fun f => by
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun a _ => ?_
    simp [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp0 a), smul_eq_mul]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := x) (a := 0) (b := 1)
    (measurable_of_finite _).aemeasurable (Filter.Eventually.of_forall fun a => hx a)).mgf_le η
  rw [ProbabilityTheory.mgf, hint, hint] at h
  have hc : ((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = (1/4 : ℝ) := by
    norm_num
  rw [hc] at h
  set m := ∑ a, p a * x a
  have e : ∑ a, p a * exp (η * x a) = exp (η * m) * ∑ a, p a * exp (η * (x a - m)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [show η * x a = η * m + η * (x a - m) by ring, exp_add]; ring
  rw [e, exp_add]
  have : (1 / 4 : ℝ) * η ^ 2 / 2 = η ^ 2 / 8 := by ring
  rw [this] at h
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

/-! ### The rule of weights -/

/-- U_t(a), what the action a would have earned over the stages before t. -/
def cum (u : ℕ → A → ℝ) (t : ℕ) (a : A) : ℝ := ∑ s ∈ range t, u s a

/-- W_t, the sum of the weights at stage t. -/
noncomputable def wsum (η : ℝ) (u : ℕ → A → ℝ) (t : ℕ) : ℝ := ∑ a, exp (η * cum u t a)

/-- The lottery of the rule of weights at stage t: a has a weight proportional to
    exp(η U_t(a)). It depends on u only through u 0, …, u (t − 1) (`weights_past`). -/
noncomputable def weights (η : ℝ) (u : ℕ → A → ℝ) (t : ℕ) (a : A) : ℝ :=
  exp (η * cum u t a) / wsum η u t

/-- The mean under the lottery of stage t, ⟨p_t, u_t⟩. -/
noncomputable def gain (η : ℝ) (u : ℕ → A → ℝ) (t : ℕ) : ℝ := ∑ a, weights η u t a * u t a

lemma weights_past (η : ℝ) {u v : ℕ → A → ℝ} {t : ℕ} (h : ∀ s < t, u s = v s) :
    weights η u t = weights η v t := by
  have hc : ∀ a, cum u t a = cum v t a := fun a =>
    sum_congr rfl fun s hs => by rw [h s (mem_range.1 hs)]
  funext a; simp only [weights, wsum, hc]

variable [Nonempty A]

lemma wsum_pos (η : ℝ) (u : ℕ → A → ℝ) (t : ℕ) : 0 < wsum η u t :=
  Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma weights_nonneg (η : ℝ) (u : ℕ → A → ℝ) (t : ℕ) (a : A) : 0 ≤ weights η u t a :=
  div_nonneg (exp_pos _).le (wsum_pos η u t).le

lemma weights_sum (η : ℝ) (u : ℕ → A → ℝ) (t : ℕ) : ∑ a, weights η u t a = 1 := by
  simp only [weights, ← Finset.sum_div]; exact div_self (wsum_pos η u t).ne'

/-- The step: W_{t+1} ≤ W_t exp(η ⟨p_t, u_t⟩ + η²/8), by Hoeffding's lemma. -/
lemma wsum_step (η : ℝ) (u : ℕ → A → ℝ) (hu : ∀ t a, 0 ≤ u t a ∧ u t a ≤ 1) (t : ℕ) :
    wsum η u (t + 1) ≤ wsum η u t * exp (η * gain η u t + η ^ 2 / 8) := by
  have e : wsum η u (t + 1) = wsum η u t * ∑ a, weights η u t a * exp (η * u t a) := by
    rw [Finset.mul_sum]; unfold wsum
    refine sum_congr rfl fun a _ => ?_
    simp only [cum, sum_range_succ, weights]
    rw [mul_add, exp_add]; field_simp [(wsum_pos η u t).ne']; rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (hoeffding_finite _ (weights_nonneg η u t) (weights_sum η u t) _ (hu t) η)
    (wsum_pos η u t).le

lemma wsum_le (η : ℝ) (u : ℕ → A → ℝ) (hu : ∀ t a, 0 ≤ u t a ∧ u t a ≤ 1) (T : ℕ) :
    wsum η u T ≤ Fintype.card A *
      exp (η * ∑ t ∈ range T, gain η u t + T * (η ^ 2 / 8)) := by
  induction T with
  | zero => simp [wsum, cum]
  | succ T ih =>
    refine (wsum_step η u hu T).trans ?_
    calc wsum η u T * exp (η * gain η u T + η ^ 2 / 8)
        ≤ Fintype.card A * exp (η * ∑ t ∈ range T, gain η u t + T * (η ^ 2 / 8)) *
            exp (η * gain η u T + η ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = _ := by
          rw [mul_assoc, ← exp_add, sum_range_succ]; push_cast; ring_nf

/-- **Proposition 1** (Hannan's theorem in the form with weights, Freund and Schapire).
    For every η > 0, every horizon T, every sequence of payoff vectors with values in
    [0, 1] and every action a,
    Σ_{t<T} ⟨p_t, u_t⟩ ≥ Σ_{t<T} u_t(a) − log m / η − η T / 8. -/
theorem prop1 {η : ℝ} (hη : 0 < η) (u : ℕ → A → ℝ) (hu : ∀ t a, 0 ≤ u t a ∧ u t a ≤ 1)
    (T : ℕ) (a : A) :
    cum u T a - log (Fintype.card A) / η - η * T / 8 ≤ ∑ t ∈ range T, gain η u t := by
  have hm : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : exp (η * cum u T a) ≤ wsum η u T :=
    single_le_sum (f := fun b => exp (η * cum u T b)) (fun b _ => (exp_pos _).le) (mem_univ a)
  have h2 := h1.trans (wsum_le η u hu T)
  rw [← exp_log hm, ← exp_add, exp_le_exp] at h2
  have : η * (cum u T a - log (Fintype.card A) / η - η * T / 8) ≤
      η * ∑ t ∈ range T, gain η u t := by
    have : η * (cum u T a - log (Fintype.card A) / η - η * T / 8) =
        η * cum u T a - log (Fintype.card A) - T * (η ^ 2 / 8) := by
      field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_left this hη

/-- Proposition 1 with the largest total of a single action. -/
theorem prop1_max {η : ℝ} (hη : 0 < η) (u : ℕ → A → ℝ) (hu : ∀ t a, 0 ≤ u t a ∧ u t a ≤ 1)
    (T : ℕ) :
    univ.sup' univ_nonempty (cum u T) - log (Fintype.card A) / η - η * T / 8 ≤
      ∑ t ∈ range T, gain η u t := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' univ_nonempty (cum u T)
  rw [ha]; exact prop1 hη u hu T a

/-- **Proposition 1** with η = √(8 log m / T): the loss against the best single action is
    at most √(T log m / 2). For m ≥ 2 actions and T ≥ 1 stages. -/
theorem prop1_tuned (hA : 1 < Fintype.card A) {T : ℕ} (hT : 0 < T) (u : ℕ → A → ℝ)
    (hu : ∀ t a, 0 ≤ u t a ∧ u t a ≤ 1) (a : A) :
    cum u T a - √(T * log (Fintype.card A) / 2) ≤
      ∑ t ∈ range T, gain (√(8 * log (Fintype.card A) / T)) u t := by
  set L := log (Fintype.card A)
  have hL : 0 < L := log_pos (by exact_mod_cast hA)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hη : 0 < √(8 * L / T) := sqrt_pos.2 (by positivity)
  have h := prop1 hη u hu T a
  have key : L / √(8 * L / T) + √(8 * L / T) * T / 8 = √(T * L / 2) := by
    have e1 : √(8 * L / T) = 4 * √(T * L / 2) / T := by
      rw [show 8 * L / T = (4 * √(T * L / 2) / T) ^ 2 by
        rw [div_pow, mul_pow, sq_sqrt (by positivity)]; field_simp; ring]
      exact sqrt_sq (by positivity)
    have hs : 0 < √(T * L / 2) := sqrt_pos.2 (by positivity)
    have hs2 : √(T * L / 2) ^ 2 = T * L / 2 := sq_sqrt (by positivity)
    rw [e1]
    generalize √(T * L / 2) = s at hs hs2
    field_simp; nlinarith [hs2]
  linarith

/-! ### Proposition 3: a forecast that is right -/

/-- **Proposition 3**, the count. At the stages where the forecast f t is the action a t,
    the payoff is at most w; elsewhere at most 1. Then the total over T stages is at most
    R w + (T − R), R the number of stages at which the forecast is right. -/
theorem prop3_count {B : Type*} [DecidableEq B] (a f : ℕ → B) (x : ℕ → ℝ) (w : ℝ)
    (hx : ∀ t, x t ≤ 1) (hw : ∀ t, f t = a t → x t ≤ w) (T : ℕ) :
    ∑ t ∈ range T, x t ≤
      ((range T).filter fun t => f t = a t).card * w +
        (T - ((range T).filter fun t => f t = a t).card) := by
  classical
  rw [← sum_filter_add_sum_filter_not (range T) (fun t => f t = a t)]
  have h1 : ∑ t ∈ (range T).filter (fun t => f t = a t), x t ≤
      ((range T).filter fun t => f t = a t).card * w := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun t ht => hw t (mem_filter.1 ht).2
  have h2 : ∑ t ∈ (range T).filter (fun t => ¬ f t = a t), x t ≤
      ((range T).filter fun t => ¬ f t = a t).card := by
    have := sum_le_sum (s := (range T).filter fun t => ¬ f t = a t) (fun t _ => hx t)
    simpa using this
  have hc := card_filter_add_card_filter_not (s := range T) (fun t => f t = a t)
  rw [card_range] at hc
  have hc' : (((range T).filter fun t => ¬ f t = a t).card : ℝ) =
      T - ((range T).filter fun t => f t = a t).card := by
    have : (T : ℝ) = (((range T).filter fun t => f t = a t).card : ℝ) +
        ((range T).filter fun t => ¬ f t = a t).card := by exact_mod_cast hc.symm
    linarith
  linarith

/-- **Proposition 3**, the share. If the total is at least T (v − ε) and w < 1, the number R
    of stages at which the forecast is right satisfies R (1 − w) ≤ T (1 − v + ε), so for
    T > 0 the share R / T is at most (1 − v + ε)/(1 − w). -/
theorem prop3_share {B : Type*} [DecidableEq B] (a f : ℕ → B) (x : ℕ → ℝ) {w v ε : ℝ}
    (hw1 : w < 1) (hx : ∀ t, x t ≤ 1) (hw : ∀ t, f t = a t → x t ≤ w) {T : ℕ} (hT : 0 < T)
    (hmean : T * (v - ε) ≤ ∑ t ∈ range T, x t) :
    (((range T).filter fun t => f t = a t).card : ℝ) / T ≤ (1 - v + ε) / (1 - w) := by
  have h := prop3_count a f x w hx hw T
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [div_le_div_iff₀ hT' (by linarith)]
  nlinarith

/-- **Proposition 3**, the game. Let u b c be what i has from b when the others choose c,
    let w be the pure floor (the largest over b of the least over c), and let the others answer
    every stage with an answer `worst (f t)` that is worst for the forecast action f t. Then at
    every stage where the forecast is right the payoff is at most w. -/
theorem prop3_worst {B Cc : Type*} [Fintype B] [Nonempty B] [Fintype Cc] [Nonempty Cc]
    (u : B → Cc → ℝ) (worst : B → Cc) (hworst : ∀ b c, u b (worst b) ≤ u b c)
    (a f : ℕ → B) (t : ℕ) (h : f t = a t) :
    u (a t) (worst (f t)) ≤
      univ.sup' univ_nonempty (fun b => univ.inf' univ_nonempty (u b)) := by
  rw [h]
  refine le_trans ?_ (le_sup' (fun b => univ.inf' univ_nonempty (u b)) (mem_univ (a t)))
  obtain ⟨c, -, hc⟩ := exists_mem_eq_inf' univ_nonempty (u (a t))
  rw [hc]; exact hworst _ _

/-- A rule without draws is a forecast of itself that is always right: against the worst
    answers it earns at most the pure floor w at every stage, so at most T w over T stages. -/
theorem prop3_no_draws {B Cc : Type*} [Fintype B] [Nonempty B] [Fintype Cc] [Nonempty Cc]
    (u : B → Cc → ℝ) (worst : B → Cc) (hworst : ∀ b c, u b (worst b) ≤ u b c)
    (a : ℕ → B) (T : ℕ) :
    ∑ t ∈ range T, u (a t) (worst (a t)) ≤
      T * univ.sup' univ_nonempty (fun b => univ.inf' univ_nonempty (u b)) := by
  have := sum_le_sum (s := range T) fun t _ => prop3_worst u worst hworst a a t rfl
  simpa using this

/-! ### Proposition 5: the game of margins -/

section Margins

variable {C : Type*} [Fintype C] [Nonempty C]

/-- The defining equation of the polls: the poll of stage t gives the candidate a a weight
    proportional to exp(η Σ_{s<t} (M p_s)_a). -/
def IsPolls (M : C → C → ℝ) (η : ℝ) (p : ℕ → C → ℝ) : Prop :=
  ∀ t a, p t a = exp (η * ∑ s ∈ range t, ∑ b, M a b * p s b) /
    ∑ c, exp (η * ∑ s ∈ range t, ∑ b, M c b * p s b)

/-- The polls, by recursion on the stage. -/
noncomputable def polls (M : C → C → ℝ) (η : ℝ) : ℕ → C → ℝ
  | t => fun a => exp (η * ∑ s : Fin t, ∑ b, M a b * polls M η s b) /
      ∑ c, exp (η * ∑ s : Fin t, ∑ b, M c b * polls M η s b)
decreasing_by all_goals exact s.2

omit [Nonempty C] in
theorem polls_isPolls (M : C → C → ℝ) (η : ℝ) : IsPolls M η (polls M η) := by
  intro t a
  have h : ∀ c, ∑ s : Fin t, ∑ b, M c b * polls M η s b =
      ∑ s ∈ range t, ∑ b, M c b * polls M η s b := fun c =>
    Fin.sum_univ_eq_sum_range (fun s => ∑ b, M c b * polls M η s b) t
  rw [polls]
  simp only [h]

/-- The payoffs of the side that follows the polls, rescaled from [−1, 1] to [0, 1]. -/
noncomputable def resc (M : C → C → ℝ) (p : ℕ → C → ℝ) (t : ℕ) (a : C) : ℝ :=
  (1 + ∑ b, M a b * p t b) / 2

omit [Nonempty C] in
lemma polls_weights {M : C → C → ℝ} {η : ℝ} {p : ℕ → C → ℝ} (hp : IsPolls M η p) (t : ℕ) :
    p t = weights (2 * η) (resc M p) t := by
  funext a
  have e : ∀ c, exp (2 * η * cum (resc M p) t c) =
      exp (η * t) * exp (η * ∑ s ∈ range t, ∑ b, M c b * p s b) := fun c => by
    rw [← exp_add]; congr 1
    simp only [cum, resc, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hp t a, weights, wsum, e a]
  simp only [e, ← mul_sum]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

/-- **Proposition 5.** For skew-symmetric margins with values in [−1, 1], polls by the rule of
    weights with the parameter η > 0, and T ≥ 1 stages, no candidate beats the mean of the
    first T polls by more than log m / (η T) + η / 2. -/
theorem prop5 {M : C → C → ℝ} (hM : ClonesMaximal.Skew M) (hb : ∀ a b, |M a b| ≤ 1)
    {η : ℝ} (hη : 0 < η) {p : ℕ → C → ℝ} (hp : IsPolls M η p) {T : ℕ} (hT : 0 < T) (a : C) :
    ∑ b, M a b * ((1 / T) * ∑ t ∈ range T, p t b) ≤
      log (Fintype.card C) / (η * T) + η / 2 := by
  have hw := polls_weights hp
  have p0 : ∀ t b, 0 ≤ p t b := fun t b => by rw [hw t]; exact weights_nonneg _ _ _ _
  have p1 : ∀ t, ∑ b, p t b = 1 := fun t => by rw [hw t]; exact weights_sum _ _ _
  have hMp : ∀ t c, |∑ b, M c b * p t b| ≤ 1 := fun t c => by
    calc |∑ b, M c b * p t b| ≤ ∑ b, |M c b * p t b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, p t b := sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg (p0 t b)]
          exact mul_le_of_le_one_left (p0 t b) (hb c b)
      _ = 1 := p1 t
  have hu : ∀ t c, 0 ≤ resc M p t c ∧ resc M p t c ≤ 1 := fun t c => by
    have := abs_le.1 (hMp t c); unfold resc; constructor <;> linarith
  have h1 := prop1 (by linarith : 0 < 2 * η) (resc M p) hu T a
  -- a poll has margin zero against itself
  have hz : ∀ t, ∑ c, p t c * ∑ b, M c b * p t b = 0 := fun t => by
    have := ClonesMaximal.inner_zero (G := fun x y => M y x) (fun x y => hM y x) (p t)
    simpa [mul_comm] using this
  have hg : ∀ t, gain (2 * η) (resc M p) t = 1 / 2 := fun t => by
    unfold gain; rw [← hw t]
    simp only [resc, mul_div_assoc', mul_add, mul_one, sum_add_distrib, ← sum_div]
    rw [p1 t, hz t]; ring
  simp only [hg, sum_const, card_range, nsmul_eq_mul] at h1
  have hcum : cum (resc M p) T a = T / 2 + (∑ t ∈ range T, ∑ b, M a b * p t b) / 2 := by
    simp only [cum, resc, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hcum] at h1
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hswap : ∑ b, M a b * ((1 / T) * ∑ t ∈ range T, p t b) =
      (1 / T) * ∑ t ∈ range T, ∑ b, M a b * p t b := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun b _ => by ring
  rw [hswap]
  have key : ∑ t ∈ range T, ∑ b, M a b * p t b ≤
      log (Fintype.card C) / η + η * T / 2 := by
    have : log (Fintype.card C) / (2 * η) = log (Fintype.card C) / η / 2 := by
      field_simp
    rw [this] at h1; linarith
  calc (1 / T) * ∑ t ∈ range T, ∑ b, M a b * p t b
      ≤ (1 / T) * (log (Fintype.card C) / η + η * T / 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-- **Proposition 5** with η = √(2 log m / T): no candidate beats the mean poll by more than
    √(2 log m / T). For m ≥ 2 candidates. -/
theorem prop5_tuned {M : C → C → ℝ} (hM : ClonesMaximal.Skew M) (hb : ∀ a b, |M a b| ≤ 1)
    (hC : 1 < Fintype.card C) {T : ℕ} (hT : 0 < T) {p : ℕ → C → ℝ}
    (hp : IsPolls M (√(2 * log (Fintype.card C) / T)) p) (a : C) :
    ∑ b, M a b * ((1 / T) * ∑ t ∈ range T, p t b) ≤ √(2 * log (Fintype.card C) / T) := by
  set L := log (Fintype.card C)
  have hL : 0 < L := log_pos (by exact_mod_cast hC)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hη : 0 < √(2 * L / T) := sqrt_pos.2 (by positivity)
  refine (prop5 hM hb hη hp hT a).trans_eq ?_
  have hs2 : √(2 * L / T) ^ 2 = 2 * L / T := sq_sqrt (by positivity)
  generalize √(2 * L / T) = s at hη hs2
  field_simp
  field_simp at hs2
  nlinarith [hs2]

end Margins

end ProcessWithoutEnd
