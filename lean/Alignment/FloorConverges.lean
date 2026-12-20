/-
  Why deliberation comes to an end: *A Floor at Every Stage of a Decision* (`notes/alignment/floor-at-every-stage.md`),
  Proposition 3. `FloorStages.lean` treats finite procedures; here a play may go on for ever.

  A play is given by its states x_n, random lotteries on a finite set of alternatives, and what is known at stage n, a
  filtration ℱ. Each stage is one of chance or one of moves, and it is known which (`Play`). Chance is fair: at a
  stage of chance the next state is on average the present one, given the history. At a stage of moves the next state
  is for every participant at least as good, which is what safe actions secure.

  * `submartingale`: so the utility of the state is a submartingale for every participant.
  * `converges`: it converges along almost every play.
  * `gains_bound`: the expected number of stages at which some participant's expected gain at the next step, given the
    history, is at least ε is at most Σ_i (M_i − E U_i(0))/ε, M_i the utility of i's best alternative.
-/
module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open CoreDraw (eu)

namespace FloorConverges

variable {Ω I X : Type*} [Fintype X] {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- A play with fair chance in which every participant plays safe actions. -/
structure Play (μ : Measure Ω) (ℱ : Filtration ℕ m0) (u : I → X → ℝ) (x : ℕ → Ω → X → ℝ) (chance : ℕ → Set Ω) :
    Prop where
  lot : ∀ n ω, (∀ a, 0 ≤ x n ω a) ∧ ∑ a, x n ω a = 1
  known : ∀ n a, StronglyMeasurable[ℱ n] fun ω => x n ω a
  stage : ∀ n, MeasurableSet[ℱ n] (chance n)
  fair : ∀ n a, ∀ᵐ ω ∂μ, ω ∈ chance n → (μ[fun ω => x (n + 1) ω a | ℱ n]) ω = x n ω a
  safe : ∀ n i, ∀ᵐ ω ∂μ, ω ∉ chance n → eu (x n ω) (u i) ≤ eu (x (n + 1) ω) (u i)

variable {ℱ : Filtration ℕ m0} {u : I → X → ℝ} {x : ℕ → Ω → X → ℝ} {chance : ℕ → Set Ω}

/-- The utility of the state for i. -/
noncomputable def U (u : I → X → ℝ) (x : ℕ → Ω → X → ℝ) (i : I) (n : ℕ) (ω : Ω) : ℝ := eu (x n ω) (u i)

/-- The expected gain of i at the next step, given the history. -/
noncomputable def gain (μ : Measure Ω) (ℱ : Filtration ℕ m0) (u : I → X → ℝ) (x : ℕ → Ω → X → ℝ) (i : I) (n : ℕ) :
    Ω → ℝ := μ[fun ω => U u x i (n + 1) ω - U u x i n ω | ℱ n]

lemma U_le (h : Play μ ℱ u x chance) {i : I} {M : ℝ} (hM : ∀ a, u i a ≤ M) (n : ℕ) (ω : Ω) : U u x i n ω ≤ M := by
  have h1 := h.lot n ω
  calc U u x i n ω = ∑ a, x n ω a * u i a := rfl
    _ ≤ ∑ a, x n ω a * M := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hM a) (h1.1 a)
    _ = M := by rw [← sum_mul, h1.2, one_mul]

lemma U_abs (h : Play μ ℱ u x chance) (i : I) (n : ℕ) (ω : Ω) : |U u x i n ω| ≤ ∑ a, |u i a| := by
  have h1 := h.lot n ω
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (h1.1 a)]
  have : x n ω a ≤ 1 := by rw [← h1.2]; exact single_le_sum (fun b _ => h1.1 b) (mem_univ a)
  exact mul_le_of_le_one_left (abs_nonneg _) this

lemma U_meas (h : Play μ ℱ u x chance) (i : I) (n : ℕ) : StronglyMeasurable[ℱ n] (U u x i n) := by
  have : U u x i n = fun ω => ∑ a, x n ω a * u i a := rfl
  rw [this]
  exact Finset.stronglyMeasurable_fun_sum _ fun a _ => (h.known n a).mul_const _

variable [IsProbabilityMeasure μ]

lemma U_int (h : Play μ ℱ u x chance) (i : I) (n : ℕ) : Integrable (U u x i n) μ :=
  Integrable.of_bound ((U_meas h i n).mono (ℱ.le n)).aestronglyMeasurable (∑ a, |u i a|)
    (ae_of_all _ fun ω => U_abs h i n ω)

lemma x_int (h : Play μ ℱ u x chance) (n : ℕ) (a : X) : Integrable (fun ω => x n ω a) μ := by
  refine Integrable.of_bound ((h.known n a).mono (ℱ.le n)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  have h1 := h.lot n ω
  rw [Real.norm_of_nonneg (h1.1 a), ← h1.2]
  exact single_le_sum (fun b _ => h1.1 b) (mem_univ a)

/-- No participant expects to lose at the next step. -/
lemma gain_nonneg (h : Play μ ℱ u x chance) (i : I) (n : ℕ) : 0 ≤ᵐ[μ] gain μ ℱ u x i n := by
  have hd : Integrable (fun ω => U u x i (n + 1) ω - U u x i n ω) μ := (U_int h i (n + 1)).sub (U_int h i n)
  -- at a stage of moves
  have h1 : 0 ≤ᵐ[μ] (chance n)ᶜ.indicator (gain μ ℱ u x i n) := by
    refine (condExp_nonneg (m := ℱ n) (f := (chance n)ᶜ.indicator fun ω => U u x i (n + 1) ω - U u x i n ω) ?_).trans_eq
      (condExp_indicator hd (h.stage n).compl)
    filter_upwards [h.safe n i] with ω hω
    by_cases hc : ω ∈ chance n
    · simp [hc]
    · rw [Set.indicator_of_mem (show ω ∈ (chance n)ᶜ from hc)]
      exact sub_nonneg.2 (hω hc)
  -- at a stage of chance
  have h2 : gain μ ℱ u x i n =ᵐ[μ] fun ω => ∑ a, (μ[fun ω => x (n + 1) ω a | ℱ n]) ω * u i a - U u x i n ω := by
    have e1 := condExp_sub (m := ℱ n) (U_int h i (n + 1)) (U_int h i n)
    have e2 : μ[U u x i n | ℱ n] = U u x i n :=
      condExp_of_stronglyMeasurable (ℱ.le n) (U_meas h i n) (U_int h i n)
    have e3 : μ[U u x i (n + 1) | ℱ n] =ᵐ[μ] ∑ a, μ[fun ω => x (n + 1) ω a * u i a | ℱ n] := by
      have : U u x i (n + 1) = ∑ a, fun ω => x (n + 1) ω a * u i a := by
        funext ω; rw [Finset.sum_apply]; rfl
      rw [this]
      exact condExp_finsetSum (fun a _ => (x_int h (n + 1) a).mul_const _) _
    have e4 : ∀ᵐ ω ∂μ, ∀ a, (μ[fun ω => x (n + 1) ω a * u i a | ℱ n]) ω =
        (μ[fun ω => x (n + 1) ω a | ℱ n]) ω * u i a := ae_all_iff.2 fun a => by
      have := condExp_smul (μ := μ) (u i a) (fun ω => x (n + 1) ω a) (ℱ n)
      have e : (u i a • fun ω => x (n + 1) ω a) = fun ω => x (n + 1) ω a * u i a := by
        funext ω; simp [mul_comm]
      rw [e] at this
      filter_upwards [this] with ω hω
      rw [hω, Pi.smul_apply, smul_eq_mul, mul_comm]
    filter_upwards [e1, e3, e4] with ω h1 h3 h4
    have h5 : gain μ ℱ u x i n ω = (μ[U u x i (n + 1) | ℱ n]) ω - (μ[U u x i n | ℱ n]) ω := h1
    rw [h5, e2, h3, Finset.sum_apply]
    simp only [h4]
  filter_upwards [h1, h2, ae_all_iff.2 (h.fair n)] with ω h3 h4 h5
  by_cases hc : ω ∈ chance n
  · rw [h4]
    simp only [h5 _ hc]
    exact (sub_self (U u x i n ω)).ge
  · rwa [Set.indicator_of_mem (show ω ∈ (chance n)ᶜ from hc)] at h3

/-- The utility of the state is a submartingale for every participant. -/
theorem submartingale (h : Play μ ℱ u x chance) (i : I) : Submartingale (U u x i) ℱ μ :=
  submartingale_of_condExp_sub_nonneg_nat (fun n => U_meas h i n) (U_int h i) fun n => gain_nonneg h i n

/-- **Proposition 3, convergence**: along almost every play the utility of the state converges for every
participant. -/
theorem converges [Countable I] (h : Play μ ℱ u x chance) :
    ∀ᵐ ω ∂μ, ∀ i, ∃ c, Tendsto (fun n => U u x i n ω) atTop (𝓝 c) := by
  refine ae_all_iff.2 fun i => ?_
  refine (submartingale h i).exists_ae_tendsto_of_bdd ?_
  refine (iSup_le (a := ENNReal.ofReal (∑ a, |u i a|)) fun n => ?_).trans_lt ENNReal.ofReal_lt_top
  refine (eLpNorm_le_of_ae_bound (C := ∑ a, |u i a|) (U_int h i n).aestronglyMeasurable
    (ae_of_all _ fun ω => U_abs h i n ω)).trans ?_
  simp

/-- **Proposition 3, the bound**: the expected number of stages at which some participant expects a gain of at least
ε is at most the room above the first state, summed over the participants, divided by ε. -/
theorem gains_bound [Fintype I] (h : Play μ ℱ u x chance) {M : I → ℝ} (hM : ∀ i a, u i a ≤ M i) {ε : ℝ}
    (hε : 0 < ε) : ∫⁻ ω, ∑' n, {ω | ∃ i, ε ≤ gain μ ℱ u x i n ω}.indicator (fun _ => (1 : ENNReal)) ω ∂μ ≤
      ENNReal.ofReal ((∑ i, (M i - ∫ ω, U u x i 0 ω ∂μ)) / ε) := by
  have hgm : ∀ i n, StronglyMeasurable (gain μ ℱ u x i n) := fun i n =>
    stronglyMeasurable_condExp.mono (ℱ.le n)
  have hS : ∀ n, MeasurableSet {ω | ∃ i, ε ≤ gain μ ℱ u x i n ω} := fun n => by
    have : {ω | ∃ i, ε ≤ gain μ ℱ u x i n ω} = ⋃ i, {ω | ε ≤ gain μ ℱ u x i n ω} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (hgm i n).measurable
  have hgi : ∀ i n, Integrable (gain μ ℱ u x i n) μ := fun i n => integrable_condExp
  have hge : ∀ i n, ∫ ω, gain μ ℱ u x i n ω ∂μ = ∫ ω, U u x i (n + 1) ω ∂μ - ∫ ω, U u x i n ω ∂μ := fun i n => by
    unfold gain
    rw [integral_condExp (ℱ.le n), integral_sub (U_int h i (n + 1)) (U_int h i n)]
  -- one stage
  have one : ∀ n, μ.real {ω | ∃ i, ε ≤ gain μ ℱ u x i n ω} * ε ≤ ∑ i, ∫ ω, gain μ ℱ u x i n ω ∂μ := fun n => by
    rw [← integral_finsetSum _ fun i _ => hgi i n, ← smul_eq_mul, ← setIntegral_const]
    have hsum : Integrable (fun ω => ∑ i, gain μ ℱ u x i n ω) μ := integrable_finsetSum _ fun i _ => hgi i n
    have hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ gain μ ℱ u x i n ω := ae_all_iff.2 fun i => gain_nonneg h i n
    refine (setIntegral_mono_ae_restrict (integrable_const ε).integrableOn hsum.integrableOn ?_).trans
      (setIntegral_le_integral hsum ?_)
    · filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem (hS n)] with ω h1 h2
      obtain ⟨i, hi⟩ := h2
      exact hi.trans (single_le_sum (f := fun i => gain μ ℱ u x i n ω) (fun i _ => h1 i) (mem_univ i))
    · filter_upwards [hpos] with ω h1 using sum_nonneg fun i _ => h1 i
  -- the first N stages
  have part : ∀ N : ℕ, ∑ n ∈ range N, μ.real {ω | ∃ i, ε ≤ gain μ ℱ u x i n ω} ≤
      (∑ i, (M i - ∫ ω, U u x i 0 ω ∂μ)) / ε := fun N => by
    rw [le_div_iff₀ hε, sum_mul]
    refine (sum_le_sum fun n _ => one n).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    simp only [hge]
    rw [sum_range_sub (fun n => ∫ ω, U u x i n ω ∂μ)]
    have : ∫ ω, U u x i N ω ∂μ ≤ M i := by
      have h1 := integral_mono (U_int h i N) (integrable_const (M i)) fun ω => U_le h (hM i) N ω
      simpa using h1
    linarith
  rw [lintegral_tsum fun n => (measurable_const.indicator (hS n)).aemeasurable]
  simp only [lintegral_indicator_const (hS _), one_mul]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_toReal (a := ∑ n ∈ range N, μ {ω | ∃ i, ε ≤ gain μ ℱ u x i n ω})
    (ENNReal.sum_ne_top.2 fun n _ => measure_ne_top _ _), ENNReal.toReal_sum fun n _ => measure_ne_top _ _]
  exact ENNReal.ofReal_le_ofReal (part N)

end FloorConverges
