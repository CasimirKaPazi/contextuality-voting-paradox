/-
  *Maximal Lottery-Lotteries after the Counterexample*
  (`notes/consistency/maximal-lottery-lotteries.md`): Lemma 1 and the remark after it
  (Section 2), Lemma 4 (Section 4), and the published counterexample
  (Section 1; harfe 2026).

  Setting. Candidates form a finite set C, lotteries are the points of the
  simplex (`Lot C`, the `simplex` of `MaximalLotteries.lean`). Voter types
  i have weights w i and utilities u i, extended to lotteries by expectation
  (`eu`). `margin w u A B` is the weight of the voters who prefer A minus that
  of those who prefer B. A lottery-lottery is a probability measure on the
  simplex. `marginLL` is the margin over independent draws, written as an
  integral over the second lottery of the integral over the first.
  Neither the weights nor the utilities are restricted.

  * `isMaximal_iff`: a lottery-lottery dominates every lottery-lottery exactly
    when it dominates every lottery.
  * `lemma1` (certificates): tests (B k, P k) with weights q k ≥ 0 whose
    weighted score is negative at every lottery exclude a maximal
    lottery-lottery. By dominated convergence along the steps 1/(n+1).
  * `no_unstepped` (the remark): without steps the weighted margin is not
    negative at every test.
  * `lemma4_support`, `lemma4_part` (Lemma 4): for a finite set X with an
    antisymmetric margin and weights μ ≥ 0 that no element of X beats, the
    margin is 0 on the support, and the part of μ in any subset ties with the
    part outside. The weights need not add up to one. The set G_n of the note
    is one case of X.
  * `certificate`: for harfe's electorate (utilities (1,0,0), (1,0,1),
    (0,1,½), (0,0,1), weights 10, 10, 10, 1) and the five published tests the
    weighted score is at most −2 at every lottery. The part of each voter is a
    step function of the voter's utility (`val0` to `val3`), and the cases are
    linear arithmetic.
  * `no_maximal`: hence this electorate has no maximal lottery-lottery.

  A difference in form. The note's test is a lottery B with a direction d.
  Here the step goes towards a second lottery P, so d = P − B. Every direction
  that keeps B a lottery for a small step is a positive multiple of such a
  difference, and the score depends only on the signs of u_i(d).

  The proof of `certificate` was written here from the tests and weights in
  `scripts/lottery_lotteries/check_counterexample.py`. Harfe's own Lean proof
  was neither built nor used.

  Proposition 2 and Corollary 3 are in `LotteryLimits.lean`, Proposition 5,
  Corollary 6 and Theorem 7 in `LotterySupport.lean`, and Theorem 8 in
  `LotteryDiffuse.lean`.
-/

module

public import Mathlib
public import Symmetry.MaximalLotteries

@[expose] public section

open Finset MeasureTheory Filter Topology MaximalLotteries

namespace LotteryLotteries

/-! ### Lemma 4: finite sets of lotteries -/

section Finite

variable {X : Type*} [Fintype X]

omit [Fintype X] in
/-- A part ties with itself. -/
lemma part_self (g : X → X → ℝ) (hg : ∀ A B, g A B = - g B A) (μ : X → ℝ) (S : Finset X) :
    ∑ B ∈ S, ∑ A ∈ S, μ A * μ B * g A B = 0 := by
  have h : ∑ B ∈ S, ∑ A ∈ S, μ A * μ B * g A B = - ∑ B ∈ S, ∑ A ∈ S, μ A * μ B * g A B := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun B _ => sum_congr rfl fun A _ => ?_
    rw [hg B A]; ring
  linarith

/-- **Lemma 4, the margin is 0 on the support.** -/
theorem lemma4_support (g : X → X → ℝ) (hg : ∀ A B, g A B = - g B A) (μ : X → ℝ)
    (h0 : ∀ A, 0 ≤ μ A) (hmax : ∀ B, 0 ≤ ∑ A, μ A * g A B) {B : X} (hB : μ B ≠ 0) :
    ∑ A, μ A * g A B = 0 := by
  have h := part_self g hg μ univ
  have h' : ∑ B, μ B * ∑ A, μ A * g A B = 0 := by
    rw [← h]
    refine sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun A _ => by ring
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun B _ => mul_nonneg (h0 B) (hmax B))).mp h' B (mem_univ B)
  exact (mul_eq_zero.mp this).resolve_left hB

/-- **Lemma 4, a part tests the rest.** -/
theorem lemma4_part [DecidableEq X] (g : X → X → ℝ) (hg : ∀ A B, g A B = - g B A) (μ : X → ℝ)
    (h0 : ∀ A, 0 ≤ μ A) (hmax : ∀ B, 0 ≤ ∑ A, μ A * g A B) (S : Finset X) :
    ∑ B ∈ S, ∑ A ∈ Sᶜ, μ A * μ B * g A B = 0 := by
  have h1 : ∑ B ∈ S, ∑ A, μ A * μ B * g A B = 0 := by
    refine Finset.sum_eq_zero fun B _ => ?_
    by_cases hB : μ B = 0
    · simp [hB]
    · have := lemma4_support g hg μ h0 hmax hB
      calc ∑ A, μ A * μ B * g A B = μ B * ∑ A, μ A * g A B := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun A _ => by ring
        _ = 0 := by rw [this, mul_zero]
  have h2 := part_self g hg μ S
  simp only [← Finset.sum_add_sum_compl S, Finset.sum_add_distrib] at h1
  linarith

end Finite

/-! ### Lottery-lotteries -/

variable {C I : Type*} [Fintype C] [Fintype I]

/-- The lotteries over the candidates. -/
abbrev Lot (C : Type*) [Fintype C] := ↥(simplex C)

/-- Expected utility. -/
def eu (u : C → ℝ) (A : C → ℝ) : ℝ := ∑ x, u x * A x

/-- The sign as a real number. -/
noncomputable def sg (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

lemma sg_neg (t : ℝ) : sg (-t) = - sg t := by
  unfold sg
  split_ifs <;> first | rfl | (exfalso; linarith) | norm_num

lemma abs_sg (t : ℝ) : |sg t| ≤ 1 := by
  unfold sg
  split_ifs <;> norm_num

lemma measurable_sg : Measurable sg :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma measurable_eu (u : C → ℝ) : Measurable fun A : Lot C => eu u A := by
  unfold eu
  exact Finset.measurable_sum _ fun x _ =>
    ((measurable_pi_apply x).comp measurable_subtype_coe).const_mul _

/-- The margin of A over B. -/
noncomputable def margin (w : I → ℝ) (u : I → C → ℝ) (A B : C → ℝ) : ℝ :=
  ∑ i, w i * sg (eu (u i) A - eu (u i) B)

lemma margin_anti (w : I → ℝ) (u : I → C → ℝ) (A B : C → ℝ) :
    margin w u A B = - margin w u B A := by
  unfold margin
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← neg_sub, sg_neg]; ring

lemma measurable_margin (w : I → ℝ) (u : I → C → ℝ) (B : C → ℝ) :
    Measurable fun A : Lot C => margin w u A B := by
  unfold margin
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_sg.comp ((measurable_eu (u i)).sub_const _)).const_mul _

lemma abs_margin (w : I → ℝ) (u : I → C → ℝ) (A B : C → ℝ) :
    |margin w u A B| ≤ ∑ i, |w i| := by
  unfold margin
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sg _)

/-- The margin of lottery-lotteries, over independent draws. -/
noncomputable def marginLL (w : I → ℝ) (u : I → C → ℝ) (μ ν : Measure (Lot C)) : ℝ :=
  ∫ B, ∫ A, margin w u A B ∂μ ∂ν

/-- μ dominates every lottery-lottery. -/
def IsMaximal (w : I → ℝ) (u : I → C → ℝ) (μ : Measure (Lot C)) : Prop :=
  ∀ ν : Measure (Lot C), IsProbabilityMeasure ν → 0 ≤ marginLL w u μ ν

/-- It is enough to dominate every lottery. -/
theorem isMaximal_iff (w : I → ℝ) (u : I → C → ℝ) (μ : Measure (Lot C)) :
    IsMaximal w u μ ↔ ∀ B : Lot C, 0 ≤ ∫ A, margin w u A B ∂μ := by
  constructor
  · intro h B
    have := h (Measure.dirac B) inferInstance
    rwa [marginLL, integral_dirac] at this
  · intro h ν _
    exact integral_nonneg h

/-! ### Lemma 1: certificates -/

/-- The score of a voter against the test B, moved an infinitesimal step
    towards P. -/
noncomputable def step (a b p : ℝ) : ℝ := if a = b then - sg (p - b) else sg (a - b)

/-- The score of A against the test (B, P). -/
noncomputable def score (w : I → ℝ) (u : I → C → ℝ) (B P A : C → ℝ) : ℝ :=
  ∑ i, w i * step (eu (u i) A) (eu (u i) B) (eu (u i) P)

/-- The lottery moved from B towards P by δ. -/
def move (B P : Lot C) (δ : unitInterval) : Lot C :=
  ⟨(1 - (δ : ℝ)) • (B : C → ℝ) + (δ : ℝ) • (P : C → ℝ),
    convex_simplex B.2 P.2 (by linarith [δ.2.2]) δ.2.1 (by ring)⟩

lemma eu_move (u : C → ℝ) (B P : Lot C) (δ : unitInterval) :
    eu u (move B P δ) = eu u B + δ * (eu u P - eu u B) := by
  simp only [eu, move, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- The sequence of steps 1/(n+1). -/
noncomputable def dl (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩

lemma tendsto_dl (c : ℝ) : Tendsto (fun n => (dl n : ℝ) * c) atTop (𝓝 0) := by
  simpa [dl] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c

lemma sg_step (a b p : ℝ) :
    Tendsto (fun n => sg (a - (b + dl n * (p - b)))) atTop (𝓝 (step a b p)) := by
  refine tendsto_const_nhds.congr' ?_
  have hd : ∀ n, 0 < (dl n : ℝ) := fun n => by simp only [dl]; positivity
  have ht := tendsto_dl (p - b)
  by_cases h : a = b
  · subst h
    refine Eventually.of_forall fun n => ?_
    simp only [step, ite_true]
    rw [show a - (a + dl n * (p - a)) = -(dl n * (p - a)) by ring, sg_neg]
    congr 1
    have := hd n
    have hn : dl n * (p - a) < 0 ↔ p - a < 0 := by
      constructor
      · intro h; by_contra h'; exact absurd (mul_nonneg this.le (not_lt.mp h')) (not_le.mpr h)
      · exact mul_neg_of_pos_of_neg this
    simp only [sg, mul_pos_iff_of_pos_left this, hn]
  · rcases lt_or_gt_of_ne h with h' | h'
    · filter_upwards [ht.eventually (lt_mem_nhds (show a - b < 0 by linarith))] with n hn
      rw [step, ite_eq_right h, sg, sg, ite_eq_right (by linarith), ite_eq_left (by linarith),
        ite_eq_right (by linarith), ite_eq_left (by linarith)]
    · filter_upwards [ht.eventually (gt_mem_nhds (show 0 < a - b by linarith))] with n hn
      rw [step, ite_eq_right h, sg, sg, ite_eq_left (by linarith), ite_eq_left (by linarith)]

lemma tendsto_margin (w : I → ℝ) (u : I → C → ℝ) (B P A : Lot C) :
    Tendsto (fun n => margin w u A (move B P (dl n))) atTop (𝓝 (score w u B P A)) := by
  unfold margin score
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  simp only [eu_move]
  exact sg_step _ _ _

/-- **Lemma 1 (certificates).** If tests with weights q ≥ 0 have a negative
    weighted score at every lottery, no lottery-lottery is maximal. -/
theorem lemma1 {K : Type*} [Fintype K] (w : I → ℝ) (u : I → C → ℝ) (B P : K → Lot C) (q : K → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hF : ∀ A : Lot C, ∑ k, q k * score w u (B k) (P k) A < 0)
    (μ : Measure (Lot C)) [IsProbabilityMeasure μ] : ¬ IsMaximal w u μ := by
  intro hmax
  rw [isMaximal_iff] at hmax
  let f : ℕ → Lot C → ℝ := fun n A => ∑ k, q k * margin w u A (move (B k) (P k) (dl n))
  let F : Lot C → ℝ := fun A => ∑ k, q k * score w u (B k) (P k) A
  have hfm : ∀ n, Measurable (f n) := fun n =>
    Finset.measurable_sum _ fun k _ => (measurable_margin w u _).const_mul _
  have hlim : ∀ A, Tendsto (fun n => f n A) atTop (𝓝 (F A)) := fun A =>
    tendsto_finsetSum _ fun k _ => (tendsto_margin w u (B k) (P k) A).const_mul _
  have hFm : Measurable F := measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim)
  let c : ℝ := ∑ k, q k * ∑ i, |w i|
  have hb : ∀ n A, ‖f n A‖ ≤ c := fun n A => by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hq k)]
    exact mul_le_mul_of_nonneg_left (abs_margin w u _ _) (hq k)
  have hFb : ∀ A, ‖F A‖ ≤ c := fun A =>
    le_of_tendsto (hlim A).norm (Eventually.of_forall fun n => hb n A)
  have hint : ∀ n, 0 ≤ ∫ A, f n A ∂μ := fun n => by
    simp only [f]
    rw [integral_finsetSum _ fun k _ => ?_]
    · refine Finset.sum_nonneg fun k _ => ?_
      rw [integral_const_mul]
      exact mul_nonneg (hq k) (hmax _)
    · exact (Integrable.of_bound (measurable_margin w u _).aestronglyMeasurable (∑ i, |w i|)
        (Eventually.of_forall fun A => abs_margin w u _ _)).const_mul _
  have hconv := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => c)
    (fun n => (hfm n).aestronglyMeasurable) (integrable_const c)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hlim)
  have h0 : 0 ≤ ∫ A, F A ∂μ := ge_of_tendsto' hconv hint
  have hFi : Integrable F μ :=
    Integrable.of_bound hFm.aestronglyMeasurable c (Eventually.of_forall hFb)
  have hpos : 0 < ∫ A, - F A ∂μ := by
    have hn : 0 ≤ fun A => - F A := fun A => (neg_pos.mpr (hF A)).le
    rw [integral_pos_iff_support_of_nonneg hn hFi.neg]
    have : Function.support (fun A => - F A) = Set.univ := by
      ext A
      simpa using (hF A).ne
    rw [this, measure_univ]
    exact one_pos
  rw [integral_neg] at hpos
  linarith

/-! ### The remark: why steps are needed -/

/-- **Remark.** Without steps no certificate exists: the weighted margin is not
    negative at every test. -/
theorem no_unstepped {K : Type*} [Fintype K] [Nonempty K] (w : I → ℝ) (u : I → C → ℝ)
    (B : K → C → ℝ) (q : K → ℝ) (hq : ∀ k, 0 ≤ q k) (hpos : ∃ k, 0 < q k) :
    ¬ ∀ j, ∑ k, q k * margin w u (B j) (B k) < 0 := by
  intro h
  have h0 := part_self (fun j k => margin w u (B j) (B k)) (fun _ _ => margin_anti w u _ _) q univ
  obtain ⟨k₀, hk₀⟩ := hpos
  have : ∑ j, q j * ∑ k, q k * margin w u (B j) (B k) < 0 :=
    Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hq j) (h j).le)
      ⟨k₀, mem_univ _, mul_neg_of_pos_of_neg hk₀ (h k₀)⟩
  rw [Finset.sum_comm] at h0
  have e : ∑ j, q j * ∑ k, q k * margin w u (B j) (B k) =
      ∑ j, ∑ k, q j * q k * margin w u (B j) (B k) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun k _ => by ring
  linarith

/-! ### The counterexample -/

/-- The weights of harfe's electorate. -/
def wH : Fin 4 → ℝ := ![10, 10, 10, 1]

/-- The utilities of harfe's electorate, on the candidates x, y, z. -/
noncomputable def uH : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![1, 0, 1], ![0, 1, 1 / 2], ![0, 0, 1]]

/-- A lottery on three candidates. -/
def lot (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : Lot (Fin 3) :=
  ⟨![a, b, c], fun i => by fin_cases i <;> simpa, by simpa [Fin.sum_univ_three] using h⟩

/-- The tests: z, z, (½, 0, ½), (½, ½, 0), x. -/
noncomputable def BH : Fin 5 → Lot (Fin 3) :=
  ![lot 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- Where the tests step: z (no step), (⅓, ⅔, 0), z, (0, ¼, ¾), z. -/
noncomputable def PH : Fin 5 → Lot (Fin 3) :=
  ![lot 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot (1 / 3) (2 / 3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot 0 (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lot 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- The weights of the tests. -/
def qH : Fin 5 → ℝ := ![219, 12, 165, 17, 87]

/-- What a voter adds, over the five tests, with utility t. -/
noncomputable def part (i : Fin 4) (t : ℝ) : ℝ :=
  ∑ k, qH k * step t (eu (uH i) (BH k)) (eu (uH i) (PH k))

lemma score_parts (A : Lot (Fin 3)) :
    ∑ k, qH k * score wH uH (BH k) (PH k) A = ∑ i, wH i * part i (eu (uH i) A) := by
  simp only [score, part, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

lemma step_lt {a b : ℝ} (p : ℝ) (h : a < b) : step a b p = -1 := by
  rw [step, ite_eq_right h.ne, sg, ite_eq_right (by linarith), ite_eq_left (by linarith)]

lemma step_gt {a b : ℝ} (p : ℝ) (h : b < a) : step a b p = 1 := by
  rw [step, ite_eq_right h.ne', sg, ite_eq_left (by linarith)]

lemma step_self (b p : ℝ) : step b b p = - sg (p - b) := by
  rw [step, ite_eq_left rfl]

lemma part0 (t : ℝ) : part 0 t = 219 * step t 0 0 + 12 * step t 0 (1 / 3) +
    165 * step t (1 / 2) 0 + 17 * step t (1 / 2) 0 + 87 * step t 1 0 := by
  simp [part, Fin.sum_univ_five, qH, BH, PH, uH, eu, lot, Fin.sum_univ_three]

lemma part1 (t : ℝ) : part 1 t = 219 * step t 1 1 + 12 * step t 1 (1 / 3) +
    165 * step t 1 1 + 17 * step t (1 / 2) (3 / 4) + 87 * step t 1 1 := by
  simp [part, Fin.sum_univ_five, qH, BH, PH, uH, eu, lot, Fin.sum_univ_three]
  norm_num

lemma part2 (t : ℝ) : part 2 t = 219 * step t (1 / 2) (1 / 2) + 12 * step t (1 / 2) (2 / 3) +
    165 * step t (1 / 4) (1 / 2) + 17 * step t (1 / 2) (5 / 8) + 87 * step t 0 (1 / 2) := by
  simp [part, Fin.sum_univ_five, qH, BH, PH, uH, eu, lot, Fin.sum_univ_three]
  norm_num

lemma part3 (t : ℝ) : part 3 t = 219 * step t 1 1 + 12 * step t 1 0 +
    165 * step t (1 / 2) 1 + 17 * step t 0 (3 / 4) + 87 * step t 0 1 := by
  simp [part, Fin.sum_univ_five, qH, BH, PH, uH, eu, lot, Fin.sum_univ_three]

/-- The values of the first voter's part, by the thresholds 0, ½, 1. -/
lemma val0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t = 0 ∧ part 0 t = -281) ∨
    (0 < t ∧ t < 1 / 2 ∧ part 0 t = -38) ∨ (1 / 2 ≤ t ∧ t < 1 ∧ part 0 t = 326) ∨
    (t = 1 ∧ part 0 t = 500) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    refine Or.inl ⟨rfl, ?_⟩
    rw [part0, step_self, step_self, step_lt _ (by norm_num : (0 : ℝ) < 1 / 2),
      step_lt _ (by norm_num : (0 : ℝ) < 1)]
    norm_num [sg]
  rcases lt_trichotomy t (1 / 2) with g | g | g
  · refine Or.inr (Or.inl ⟨h, g, ?_⟩)
    rw [part0, step_gt _ h, step_gt _ h, step_lt _ g, step_lt _ (by linarith : t < 1)]
    norm_num
  · subst g
    refine Or.inr (Or.inr (Or.inl ⟨le_rfl, by norm_num, ?_⟩))
    rw [part0, step_gt _ h, step_gt _ h, step_self, step_lt _ (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num [sg]
  · rcases h1.eq_or_lt with k | k
    · subst k
      refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
      rw [part0, step_gt _ h, step_gt _ h, step_gt _ g, step_self]
      norm_num [sg]
    · refine Or.inr (Or.inr (Or.inl ⟨g.le, k, ?_⟩))
      rw [part0, step_gt _ h, step_gt _ h, step_gt _ g, step_lt _ k]
      norm_num

/-- The second voter's part, by the thresholds ½ and 1. -/
lemma val1 {t : ℝ} (h1 : t ≤ 1) : (t ≤ 1 / 2 ∧ part 1 t = -500) ∨
    (1 / 2 < t ∧ t < 1 ∧ part 1 t = -466) ∨ (t = 1 ∧ part 1 t = 29) := by
  rcases lt_trichotomy t (1 / 2) with g | g | g
  · refine Or.inl ⟨g.le, ?_⟩
    have k : t < 1 := by linarith
    rw [part1, step_lt _ k, step_lt _ k, step_lt _ g]
    norm_num
  · subst g
    refine Or.inl ⟨le_rfl, ?_⟩
    have k : (1 / 2 : ℝ) < 1 := by norm_num
    rw [part1, step_lt _ k, step_lt _ k, step_self]
    norm_num [sg]
  · rcases h1.eq_or_lt with k | k
    · subst k
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rw [part1, step_self, step_self, step_gt _ g]
      norm_num [sg]
    · refine Or.inr (Or.inl ⟨g, k, ?_⟩)
      rw [part1, step_lt _ k, step_lt _ k, step_gt _ g]
      norm_num

/-- The third voter's part, by the thresholds 0, ¼, ½. -/
lemma val2 {t : ℝ} (h0 : 0 ≤ t) : (t = 0 ∧ part 2 t = -500) ∨
    (0 < t ∧ t ≤ 1 / 4 ∧ part 2 t = -326) ∨ (1 / 4 < t ∧ t < 1 / 2 ∧ part 2 t = 4) ∨
    (t = 1 / 2 ∧ part 2 t = 223) ∨ (1 / 2 < t ∧ part 2 t = 500) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    refine Or.inl ⟨rfl, ?_⟩
    have k : (0 : ℝ) < 1 / 2 := by norm_num
    rw [part2, step_lt _ k, step_lt _ k, step_lt _ k, step_lt _ (by norm_num : (0 : ℝ) < 1 / 4),
      step_self]
    norm_num [sg]
  rcases lt_trichotomy t (1 / 4) with g | g | g
  · refine Or.inr (Or.inl ⟨h, g.le, ?_⟩)
    have k : t < 1 / 2 := by linarith
    rw [part2, step_lt _ k, step_lt _ k, step_lt _ k, step_lt _ g, step_gt _ h]
    norm_num
  · subst g
    refine Or.inr (Or.inl ⟨h, le_rfl, ?_⟩)
    have k : (1 / 4 : ℝ) < 1 / 2 := by norm_num
    rw [part2, step_lt _ k, step_lt _ k, step_lt _ k, step_self, step_gt _ h]
    norm_num [sg]
  rcases lt_trichotomy t (1 / 2) with k | k | k
  · refine Or.inr (Or.inr (Or.inl ⟨g, k, ?_⟩))
    rw [part2, step_lt _ k, step_lt _ k, step_lt _ k, step_gt _ g, step_gt _ h]
    norm_num
  · subst k
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
    rw [part2, step_self, step_self, step_self, step_gt _ g, step_gt _ h]
    norm_num [sg]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨k, ?_⟩)))
    rw [part2, step_gt _ k, step_gt _ k, step_gt _ k, step_gt _ g, step_gt _ h]
    norm_num

/-- The fourth voter's part, by the thresholds 0, ½, 1. -/
lemma val3 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t = 0 ∧ part 3 t = -500) ∨
    (0 < t ∧ t ≤ 1 / 2 ∧ part 3 t = -292) ∨ (1 / 2 < t ∧ t < 1 ∧ part 3 t = 38) ∨
    (t = 1 ∧ part 3 t = 281) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    refine Or.inl ⟨rfl, ?_⟩
    have k : (0 : ℝ) < 1 := by norm_num
    rw [part3, step_lt _ k, step_lt _ k, step_lt _ (by norm_num : (0 : ℝ) < 1 / 2), step_self,
      step_self]
    norm_num [sg]
  rcases lt_trichotomy t (1 / 2) with g | g | g
  · refine Or.inr (Or.inl ⟨h, g.le, ?_⟩)
    have k : t < 1 := by linarith
    rw [part3, step_lt _ k, step_lt _ k, step_lt _ g, step_gt _ h, step_gt _ h]
    norm_num
  · subst g
    refine Or.inr (Or.inl ⟨h, le_rfl, ?_⟩)
    have k : (1 / 2 : ℝ) < 1 := by norm_num
    rw [part3, step_lt _ k, step_lt _ k, step_self, step_gt _ h, step_gt _ h]
    norm_num [sg]
  · rcases h1.eq_or_lt with k | k
    · subst k
      refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
      rw [part3, step_self, step_self, step_gt _ g, step_gt _ h, step_gt _ h]
      norm_num [sg]
    · refine Or.inr (Or.inr (Or.inl ⟨g, k, ?_⟩))
      rw [part3, step_lt _ k, step_lt _ k, step_gt _ g, step_gt _ h, step_gt _ h]
      norm_num

/-- The cases, as linear arithmetic. -/
lemma cases_le {a b c p0 p1 p2 p3 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1)
    (v0 : (a = 0 ∧ p0 = -281) ∨ (0 < a ∧ a < 1 / 2 ∧ p0 = -38) ∨
      (1 / 2 ≤ a ∧ a < 1 ∧ p0 = 326) ∨ (a = 1 ∧ p0 = 500))
    (v1 : (a + c ≤ 1 / 2 ∧ p1 = -500) ∨ (1 / 2 < a + c ∧ a + c < 1 ∧ p1 = -466) ∨
      (a + c = 1 ∧ p1 = 29))
    (v2 : (b + 1 / 2 * c = 0 ∧ p2 = -500) ∨ (0 < b + 1 / 2 * c ∧ b + 1 / 2 * c ≤ 1 / 4 ∧ p2 = -326) ∨
      (1 / 4 < b + 1 / 2 * c ∧ b + 1 / 2 * c < 1 / 2 ∧ p2 = 4) ∨
      (b + 1 / 2 * c = 1 / 2 ∧ p2 = 223) ∨ (1 / 2 < b + 1 / 2 * c ∧ p2 = 500))
    (v3 : (c = 0 ∧ p3 = -500) ∨ (0 < c ∧ c ≤ 1 / 2 ∧ p3 = -292) ∨
      (1 / 2 < c ∧ c < 1 ∧ p3 = 38) ∨ (c = 1 ∧ p3 = 281)) :
    10 * p0 + 10 * p1 + 10 * p2 + p3 ≤ -2 := by
  rcases v0 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
  rcases v1 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
  rcases v2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases v3 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
  linarith

/-- **The certificate.** The weighted score is at most −2 at every lottery. -/
theorem certificate (A : Lot (Fin 3)) : ∑ k, qH k * score wH uH (BH k) (PH k) A ≤ -2 := by
  rw [score_parts]
  obtain ⟨A, hA0, hA1⟩ := A
  rw [Fin.sum_univ_three] at hA1
  have ha := hA0 0
  have hb := hA0 1
  have hc := hA0 2
  have e0 : eu (uH 0) A = A 0 := by simp [eu, uH, Fin.sum_univ_three]
  have e1 : eu (uH 1) A = A 0 + A 2 := by simp [eu, uH, Fin.sum_univ_three]
  have e2 : eu (uH 2) A = A 1 + 1 / 2 * A 2 := by simp [eu, uH, Fin.sum_univ_three]
  have e3 : eu (uH 3) A = A 2 := by simp [eu, uH, Fin.sum_univ_three]
  have hw : ∑ i, wH i * part i (eu (uH i) A) = 10 * part 0 (A 0) + 10 * part 1 (A 0 + A 2) +
      10 * part 2 (A 1 + 1 / 2 * A 2) + part 3 (A 2) := by
    rw [Fin.sum_univ_four, e0, e1, e2, e3]
    simp [wH]
  show ∑ i, wH i * part i (eu (uH i) A) ≤ -2
  rw [hw]
  have v0 := val0 ha (by linarith)
  have v1 := val1 (t := A 0 + A 2) (by linarith)
  have v2 := val2 (t := A 1 + 1 / 2 * A 2) (by linarith)
  have v3 := val3 hc (by linarith)
  exact cases_le ha hb hc hA1 v0 v1 v2 v3

/-- **The counterexample.** Harfe's electorate has no maximal lottery-lottery. -/
theorem no_maximal (μ : Measure (Lot (Fin 3))) [IsProbabilityMeasure μ] :
    ¬ IsMaximal wH uH μ :=
  lemma1 wH uH BH PH qH (fun k => by fin_cases k <;> simp [qH])
    (fun A => (certificate A).trans_lt (by norm_num)) μ

end LotteryLotteries
