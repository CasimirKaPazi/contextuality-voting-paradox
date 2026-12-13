/-
  *Maximal Lottery-Lotteries after the Counterexample*
  (`notes/consistency/maximal-lottery-lotteries.md`, Section 3): Proposition 2 and
  Corollary 3, on the limit of the solutions on finer and finer grids, with
  the existence of that limit.

  Setting as in `LotteryLotteries.lean`, with weights w i ≥ 0. Sets G n of
  lotteries fill the simplex (`Fills`): every lottery is a limit of lotteries
  b n in G n. Lottery-lotteries μn n that no lottery of G n beats converge
  weakly to μ. That μn n lives on G n is not needed for these statements.

  * `limit_step`: for a step from B towards P the limit has a score ≥ 0, where
    a voter whose utility the step does not change counts for the limit at a
    tie. The sign is bounded from above by a continuous ramp (`ramp`), whose
    integrals converge, and then the ramp and the step shrink together, by
    dominated convergence. This replaces the note's inequalities for open and
    closed sets.
  * `prop2_one`, `prop2` (Proposition 2): the bound for one direction, and the
    absolute value for a direction that can be followed both ways. The step d
    is scaled so that B + d and B − d are lotteries.
  * `cor3` (Corollary 3): in general position no lottery other than a pure
    candidate beats the limit, for any number of candidates.
  * `grid_fills`: the lotteries with multiples of 1/(n+1) fill the simplex.
  * `exists_limit`: for any antisymmetric margin there are solutions on these grids, living on them, and a
    subsequence that converges weakly. By `MaximalLotteries.exists_maxL` and
    the compactness of the probability measures on a compact space (Mathlib).
  * `cor3_exists`: hence in general position there is a lottery-lottery that
    only a pure candidate can beat.

  A difference in the proof of Corollary 3. The note chooses a direction in
  the face of B that avoids finitely many proper subspaces. The direction
  between two candidates to which B gives positive probability is enough
  (`exists_dir`): in general position no voter is constant along it.

  Proposition 5, Corollary 6 and Theorem 7 are in `LotterySupport.lean`,
  Theorem 8 is in `LotteryDiffuse.lean`.
-/

module

public import Mathlib
public import Consistency.LotteryLotteries

@[expose] public section

open Finset MeasureTheory Filter Topology MaximalLotteries

namespace LotteryLimits

open LotteryLotteries

variable {C I : Type*} [Fintype C] [Fintype I]

/-! ### A continuous bound on the sign -/

/-- 1 from 0 on, −1 up to −η, linear between. -/
noncomputable def ramp (η t : ℝ) : ℝ := max (-1) (min 1 (1 + 2 * t / η))

lemma ramp_cont (η : ℝ) : Continuous (ramp η) := by
  unfold ramp
  fun_prop

lemma ramp_abs (η t : ℝ) : |ramp η t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma ramp_mono {η : ℝ} (hη : 0 < η) : Monotone (ramp η) := fun s t h => by
  unfold ramp
  gcongr

lemma ramp_one {η t : ℝ} (hη : 0 < η) (h : 0 ≤ t) : ramp η t = 1 := by
  have : 0 ≤ 2 * t / η := by positivity
  rw [ramp, min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma ramp_neg_one {η t : ℝ} (hη : 0 < η) (h : t ≤ -η) : ramp η t = -1 := by
  have : 2 * t / η ≤ -2 := by
    rw [div_le_iff₀ hη]; linarith
  rw [ramp, max_eq_left ((min_le_right _ _).trans (by linarith))]

lemma sg_le_ramp {η : ℝ} (hη : 0 < η) (t : ℝ) : sg t ≤ ramp η t := by
  by_cases h : 0 ≤ t
  · rw [ramp_one hη h]
    exact (abs_le.mp (abs_sg t)).2
  · have h' : t < 0 := not_le.mp h
    rw [sg, ite_eq_right h'.not_gt, ite_eq_left h']
    exact (abs_le.mp (ramp_abs η t)).1

/-- The limit of the ramp, with steps e towards the test. -/
noncomputable def lim1 (a b e : ℝ) : ℝ := if a = b then (if 0 < e then -1 else 1) else sg (a - b)

lemma ramp_lim (a b e : ℝ) :
    Tendsto (fun n => ramp ((dl n : ℝ) ^ 2) (a - (b + dl n * e) + (dl n : ℝ) ^ 2)) atTop
      (𝓝 (lim1 a b e)) := by
  have hd : ∀ n, 0 < (dl n : ℝ) := fun n => by simp only [dl]; positivity
  have h1 : Tendsto (fun n => (dl n : ℝ)) atTop (𝓝 0) := by simpa using tendsto_dl 1
  refine tendsto_const_nhds.congr' ?_
  by_cases h : a = b
  · subst h
    by_cases he : 0 < e
    · filter_upwards [h1.eventually (gt_mem_nhds (show 0 < e / 2 by linarith))] with n hn
      have := hd n
      rw [lim1, ite_eq_left rfl, ite_eq_left he, ramp_neg_one (by positivity) (by nlinarith)]
    · refine Eventually.of_forall fun n => ?_
      have := hd n
      have h0 : 0 ≤ a - (a + dl n * e) + (dl n : ℝ) ^ 2 := by
        nlinarith [mul_nonneg this.le (neg_nonneg.mpr (not_lt.mp he)), sq_nonneg (dl n : ℝ)]
      have hp : 0 < (dl n : ℝ) ^ 2 := by positivity
      show lim1 a a e = ramp _ _
      rw [lim1, ite_eq_left rfl, ite_eq_right he, ramp_one hp h0]
  · have h2 : Tendsto (fun n => a - (b + dl n * e) + (dl n : ℝ) ^ 2) atTop (𝓝 (a - b)) := by
      have := ((tendsto_dl e).const_add b).const_sub a |>.add (h1.pow 2)
      simpa using this
    have h3 : Tendsto (fun n => a - (b + dl n * e) + 2 * (dl n : ℝ) ^ 2) atTop (𝓝 (a - b)) := by
      have := ((tendsto_dl e).const_add b).const_sub a |>.add ((h1.pow 2).const_mul 2)
      simpa using this
    rcases lt_or_gt_of_ne h with g | g
    · filter_upwards [h3.eventually (gt_mem_nhds (show a - b < 0 by linarith))] with n hn
      have := hd n
      rw [lim1, ite_eq_right h, sg, ite_eq_right (by linarith), ite_eq_left (by linarith),
        ramp_neg_one (by positivity) (by linarith)]
    · filter_upwards [h2.eventually (lt_mem_nhds (show 0 < a - b by linarith))] with n hn
      have := hd n
      rw [lim1, ite_eq_right h, sg, ite_eq_left (by linarith), ramp_one (by positivity) hn.le]

/-! ### The limit against a test with a step -/

lemma eu_cont (u : C → ℝ) : Continuous fun A : Lot C => eu u A := by
  unfold eu
  exact continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).comp continuous_subtype_val).const_mul _

/-- Every lottery is a limit of lotteries of the sets G n. -/
def Fills (G : ℕ → Set (Lot C)) : Prop :=
  ∀ B : Lot C, ∃ b : ℕ → Lot C, (∀ n, b n ∈ G n) ∧ Tendsto b atTop (𝓝 B)

/-- The margin of the limit against a test with a step towards P, where a voter
    whose utility the step does not change is counted for A at a tie. -/
theorem limit_step (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ) {G : ℕ → Set (Lot C)}
    (hG : Fills G) {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ))
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot C))) (B P : Lot C) :
    0 ≤ ∫ A, ∑ i, w i * lim1 (eu (u i) A) (eu (u i) B) (eu (u i) P - eu (u i) B)
      ∂(μ : Measure (Lot C)) := by
  let φ : ℕ → Lot C → ℝ := fun k A => ∑ i, w i * ramp ((dl k : ℝ) ^ 2)
    (eu (u i) A - (eu (u i) B + dl k * (eu (u i) P - eu (u i) B)) + (dl k : ℝ) ^ 2)
  have hd : ∀ n, 0 < (dl n : ℝ) := fun n => by simp only [dl]; positivity
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    continuous_finsetSum _ fun i _ => ((ramp_cont _).comp
      (((eu_cont (u i)).sub continuous_const).add continuous_const)).const_mul _
  have hφb : ∀ k A, ‖φ k A‖ ≤ ∑ i, w i := fun k A => by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_of_le_one_right (hw i) (ramp_abs _ _)
  have hφ : ∀ k, 0 ≤ ∫ A, φ k A ∂(μ : Measure (Lot C)) := fun k => by
    let f : BoundedContinuousFunction (Lot C) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (φ k) (hφc k) _ (hφb k)
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) f
    refine ge_of_tendsto ht ?_
    obtain ⟨b, hb, hbl⟩ := hG (move B P (dl k))
    have hev : ∀ᶠ n in atTop, ∀ i, eu (u i) (move B P (dl k)) - (dl k : ℝ) ^ 2 < eu (u i) (b n) :=
      eventually_all.mpr fun i => (((eu_cont (u i)).tendsto _).comp hbl).eventually
        (lt_mem_nhds (by have := hd k; simp only [sub_lt_self_iff]; positivity))
    filter_upwards [hev] with n hen
    refine (hn n (b n) (hb n)).trans (integral_mono ?_ ?_ fun A => ?_)
    · exact Integrable.of_bound (measurable_margin w u _).aestronglyMeasurable (∑ i, |w i|)
        (Eventually.of_forall fun A => abs_margin w u _ _)
    · exact Integrable.of_bound (hφc k).aestronglyMeasurable _ (Eventually.of_forall (hφb k))
    · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      have hp : 0 < (dl k : ℝ) ^ 2 := by have := hd k; positivity
      refine (sg_le_ramp hp _).trans (ramp_mono hp ?_)
      have := hen i
      rw [eu_move] at this
      linarith
  have hconv := tendsto_integral_of_dominated_convergence (μ := (μ : Measure (Lot C)))
    (fun _ => ∑ i, w i) (fun k => (hφc k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall (hφb k))
    (Eventually.of_forall fun A => tendsto_finsetSum _ fun i _ =>
      (ramp_lim (eu (u i) A) (eu (u i) B) (eu (u i) P - eu (u i) B)).const_mul (w i))
  exact ge_of_tendsto' hconv hφ

/-! ### Proposition 2 -/

/-- The lotteries that voter i holds equal to B. -/
def H (u : C → ℝ) (B : Lot C) : Set (Lot C) := {A | eu u A = eu u B}

lemma measurableSet_H (u : C → ℝ) (B : Lot C) : MeasurableSet (H u B) :=
  measurableSet_eq_fun (measurable_eu u) measurable_const

/-- One direction of Proposition 2. -/
theorem prop2_one (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ) {G : ℕ → Set (Lot C)}
    (hG : Fills G) {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ))
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot C))) (B P : Lot C)
    (hP : ∀ i, (μ : Measure (Lot C)).real (H (u i) B) ≠ 0 → eu (u i) P ≠ eu (u i) B) :
    ∑ i, w i * ((μ : Measure (Lot C)).real (H (u i) B) * sg (eu (u i) P - eu (u i) B)) ≤
      ∫ A, margin w u A B ∂(μ : Measure (Lot C)) := by
  have h := limit_step w hw u hG hμ hn B P
  have hms : ∀ i, Integrable (fun A : Lot C => sg (eu (u i) A - eu (u i) B))
      (μ : Measure (Lot C)) := fun i =>
    Integrable.of_bound (measurable_sg.comp ((measurable_eu (u i)).sub_const _)).aestronglyMeasurable
      1 (Eventually.of_forall fun A => abs_sg _)
  have hin : ∀ i, Integrable ((H (u i) B).indicator fun _ => sg (eu (u i) P - eu (u i) B))
      (μ : Measure (Lot C)) := fun i => (integrable_const _).indicator (measurableSet_H _ _)
  have key : ∀ i, (fun A : Lot C => lim1 (eu (u i) A) (eu (u i) B) (eu (u i) P - eu (u i) B))
      =ᵐ[(μ : Measure (Lot C))] fun A => sg (eu (u i) A - eu (u i) B) -
        (H (u i) B).indicator (fun _ => sg (eu (u i) P - eu (u i) B)) A := fun i => by
    by_cases h0 : (μ : Measure (Lot C)).real (H (u i) B) = 0
    · have hz : (μ : Measure (Lot C)) (H (u i) B) = 0 := by
        rwa [measureReal_eq_zero_iff] at h0
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with A hA
      rw [Set.indicator_of_notMem hA, lim1,
        ite_eq_right (show ¬ eu (u i) A = eu (u i) B from hA), sub_zero]
    · refine Eventually.of_forall fun A => ?_
      by_cases hA : A ∈ H (u i) B
      · have hA' : eu (u i) A = eu (u i) B := hA
        have hne := sub_ne_zero.mpr (hP i h0)
        simp only [Set.indicator_of_mem hA, lim1, hA', sub_self]
        rcases lt_or_gt_of_ne hne with g | g
        · simp [sg, g, g.not_gt]
        · simp [sg, g]
      · simp only [Set.indicator_of_notMem hA, sub_zero]
        rw [lim1, ite_eq_right (show ¬ eu (u i) A = eu (u i) B from hA)]
  have e : ∫ A, ∑ i, w i * lim1 (eu (u i) A) (eu (u i) B) (eu (u i) P - eu (u i) B)
      ∂(μ : Measure (Lot C)) = ∫ A, margin w u A B ∂(μ : Measure (Lot C)) -
        ∑ i, w i * ((μ : Measure (Lot C)).real (H (u i) B) * sg (eu (u i) P - eu (u i) B)) := by
    unfold margin
    rw [integral_finsetSum _ fun i _ => (((hms i).sub (hin i)).congr (key i).symm).const_mul _,
      integral_finsetSum _ fun i _ => (hms i).const_mul _, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_congr_ae (key i),
      integral_sub (hms i) (hin i), integral_indicator_const _ (measurableSet_H _ _), smul_eq_mul]
    ring
  linarith

/-- **Proposition 2.** -/
theorem prop2 (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ) {G : ℕ → Set (Lot C)}
    (hG : Fills G) {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ))
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot C))) (B : Lot C)
    (d : C → ℝ) (h1 : (B : C → ℝ) + d ∈ simplex C) (h2 : (B : C → ℝ) - d ∈ simplex C)
    (hd : ∀ i, (μ : Measure (Lot C)).real (H (u i) B) ≠ 0 → eu (u i) d ≠ 0) :
    |∑ i, w i * ((μ : Measure (Lot C)).real (H (u i) B) * sg (eu (u i) d))| ≤
      ∫ A, margin w u A B ∂(μ : Measure (Lot C)) := by
  have e1 : ∀ i, eu (u i) ((B : C → ℝ) + d) - eu (u i) B = eu (u i) d := fun i => by
    simp [eu, mul_add, Finset.sum_add_distrib]
  have e2 : ∀ i, eu (u i) ((B : C → ℝ) - d) - eu (u i) B = - eu (u i) d := fun i => by
    simp [eu, mul_sub, Finset.sum_sub_distrib]
  have a1 := prop2_one w hw u hG hμ hn B ⟨_, h1⟩ fun i h0 h => hd i h0 (by
    rw [← e1 i]; exact sub_eq_zero.mpr h)
  have a2 := prop2_one w hw u hG hμ hn B ⟨_, h2⟩ fun i h0 h => hd i h0 (by
    rw [← neg_eq_zero, ← e2 i]; exact sub_eq_zero.mpr h)
  simp only [e1] at a1
  simp only [e2, sg_neg, mul_neg, Finset.sum_neg_distrib] at a2
  exact abs_le.mpr ⟨by linarith, a1⟩

/-! ### Corollary 3 -/

omit [Fintype I] in
/-- In general position there is a direction in the face of B that can be
    followed both ways and changes every voter's utility. -/
lemma exists_dir [DecidableEq C] (u : I → C → ℝ) (hu : ∀ i, Function.Injective (u i)) (B : Lot C)
    (hB : ∀ x, (B : C → ℝ) ≠ Pi.single x 1) :
    ∃ d : C → ℝ, (B : C → ℝ) + d ∈ simplex C ∧ (B : C → ℝ) - d ∈ simplex C ∧
      ∀ i, eu (u i) d ≠ 0 := by
  obtain ⟨B, hB0, hB1⟩ := B
  simp only at hB ⊢
  -- two candidates in the support
  obtain ⟨x, hx⟩ : ∃ x, B x ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hB1
  obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ B y ≠ 0 := by
    by_contra h
    push Not at h
    apply hB x
    funext z
    by_cases hz : z = x
    · subst hz
      rw [Finset.sum_eq_single z (fun b _ hb => h b hb) (by simp)] at hB1
      simpa using hB1
    · rw [h z hz, Pi.single_eq_of_ne hz]
  -- along the edge between them every voter's utility changes
  have hxp := (hB0 x).lt_of_ne' hx
  have hyp := (hB0 y).lt_of_ne' hy
  let s : ℝ := min (B x) (B y)
  have hs : 0 < s := lt_min hxp hyp
  have hsx : s ≤ B x := min_le_left _ _
  have hsy : s ≤ B y := min_le_right _ _
  refine ⟨Pi.single x s - Pi.single y s, ⟨fun z => ?_, ?_⟩, ⟨fun z => ?_, ?_⟩, fun i => ?_⟩
  · have := hB0 z
    by_cases hzx : z = x
    · subst hzx; simp [Pi.single_eq_of_ne hyx.symm]; linarith
    · by_cases hzy : z = y
      · subst hzy; simp [Pi.single_eq_of_ne hzx]; linarith
      · simpa [Pi.single_eq_of_ne hzx, Pi.single_eq_of_ne hzy]
  · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hB1]
  · have := hB0 z
    by_cases hzx : z = x
    · subst hzx; simp [Pi.single_eq_of_ne hyx.symm]; linarith
    · by_cases hzy : z = y
      · subst hzy; simp [Pi.single_eq_of_ne hzx]; linarith
      · simpa [Pi.single_eq_of_ne hzx, Pi.single_eq_of_ne hzy]
  · simp [Finset.sum_sub_distrib, hB1]
  · have e : eu (u i) (Pi.single x s - Pi.single y s) = (u i x - u i y) * s := by
      simp [eu, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
      ring
    rw [e]
    exact mul_ne_zero (sub_ne_zero.mpr fun h => hyx (hu i h).symm) hs.ne'

/-- **Corollary 3.** In general position the limit is not beaten by a lottery
    that is not a pure candidate. -/
theorem cor3 [DecidableEq C] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → C → ℝ)
    (hu : ∀ i, Function.Injective (u i)) {G : ℕ → Set (Lot C)}
    (hG : Fills G) {μn : ℕ → ProbabilityMeasure (Lot C)} {μ : ProbabilityMeasure (Lot C)}
    (hμ : Tendsto μn atTop (𝓝 μ))
    (hn : ∀ n, ∀ B ∈ G n, 0 ≤ ∫ A, margin w u A B ∂(μn n : Measure (Lot C))) (B : Lot C)
    (hB : ∀ x, (B : C → ℝ) ≠ Pi.single x 1) :
    0 ≤ ∫ A, margin w u A B ∂(μ : Measure (Lot C)) := by
  obtain ⟨d, h1, h2, hd⟩ := exists_dir u hu B hB
  exact (abs_nonneg _).trans (prop2 w hw u hG hμ hn B d h1 h2 fun i _ => hd i)

/-! ### The grids -/

/-- The lotteries whose probabilities are multiples of 1/(n+1). -/
def grid (C : Type*) [Fintype C] (n : ℕ) : Set (Lot C) :=
  {B | ∀ x, ∃ k : ℕ, (B : C → ℝ) x = k / ((n : ℝ) + 1)}

/-- Every lottery is a limit of lotteries on the grids: round down at all
    candidates but one, which takes the rest. -/
theorem grid_fills [DecidableEq C] : Fills (grid C) := by
  intro B
  obtain ⟨B, hB0, hB1⟩ := B
  obtain ⟨o⟩ : Nonempty C := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hB1
  let r : ℕ → C → ℕ := fun n x => ⌊B x * ((n : ℝ) + 1)⌋₊
  have hp : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hr : ∀ n x, (r n x : ℝ) ≤ B x * ((n : ℝ) + 1) := fun n x =>
    Nat.floor_le (mul_nonneg (hB0 x) (hp n).le)
  have hle : ∀ n, ∑ x ∈ univ.erase o, r n x ≤ n + 1 := fun n => by
    have h1 : ∑ x ∈ univ.erase o, (r n x : ℝ) ≤ (n : ℝ) + 1 := by
      calc ∑ x ∈ univ.erase o, (r n x : ℝ) ≤ ∑ x ∈ univ.erase o, B x * ((n : ℝ) + 1) :=
            Finset.sum_le_sum fun x _ => hr n x
        _ ≤ ∑ x, B x * ((n : ℝ) + 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hB0 x) (hp n).le
        _ = (n : ℝ) + 1 := by rw [← Finset.sum_mul, hB1, one_mul]
    exact_mod_cast h1
  let k : ℕ → C → ℕ := fun n x => if x = o then n + 1 - ∑ y ∈ univ.erase o, r n y else r n x
  have hk : ∀ n, ∑ x, (k n x : ℝ) = (n : ℝ) + 1 := fun n => by
    have h : ∑ x, k n x = n + 1 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ o)]
      have e : ∑ x ∈ univ.erase o, k n x = ∑ x ∈ univ.erase o, r n x :=
        sum_congr rfl fun x hx => by simp [k, Finset.ne_of_mem_erase hx]
      rw [e]
      simp only [k, ite_true]
      have := hle n
      omega
    exact_mod_cast h
  let b : ℕ → Lot C := fun n => ⟨fun x => k n x / ((n : ℝ) + 1),
    fun x => by positivity, by rw [← Finset.sum_div, hk n, div_self (hp n).ne']⟩
  refine ⟨b, fun n x => ⟨k n x, rfl⟩, ?_⟩
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  -- away from o by rounding
  have hx : ∀ x, x ≠ o → Tendsto (fun n => (b n : C → ℝ) x) atTop (𝓝 (B x)) := fun x hxo => by
    have hlow : Tendsto (fun n : ℕ => B x - 1 / ((n : ℝ) + 1)) atTop (𝓝 (B x)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (B x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · show B x - 1 / ((n : ℝ) + 1) ≤ (k n x : ℝ) / ((n : ℝ) + 1)
      simp only [k, ite_eq_right hxo]
      have := Nat.lt_floor_add_one (B x * ((n : ℝ) + 1))
      rw [le_div_iff₀ (hp n), sub_mul, div_mul_cancel₀ _ (hp n).ne']
      simp only [r]
      linarith
    · show (k n x : ℝ) / ((n : ℝ) + 1) ≤ B x
      simp only [k, ite_eq_right hxo]
      rw [div_le_iff₀ (hp n)]
      exact hr n x
  intro x
  by_cases hxo : x = o
  · subst hxo
    have e : ∀ A : C → ℝ, ∑ y, A y = 1 → A x = 1 - ∑ y ∈ univ.erase x, A y := fun A hA => by
      rw [← hA, ← Finset.add_sum_erase _ _ (mem_univ x)]; ring
    simp only [e B hB1]
    have e' : ∀ n, (b n : C → ℝ) x = 1 - ∑ y ∈ univ.erase x, (b n : C → ℝ) y := fun n =>
      e _ (b n).2.2
    simp only [e']
    exact (tendsto_finsetSum _ fun y hy => hx y (Finset.ne_of_mem_erase hy)).const_sub 1
  · exact hx x hxo

/-! ### Existence of the limit -/

lemma grid_finite (n : ℕ) : (grid C n).Finite := by
  have hf : (Set.range fun (k : C → Fin (n + 2)) (x : C) =>
      ((k x : ℕ) : ℝ) / ((n : ℝ) + 1)).Finite := Set.finite_range _
  refine Set.Finite.of_finite_image (f := fun B : Lot C => (B : C → ℝ)) (hf.subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨B, hB, rfl⟩
  choose k hk using hB
  have hk' : ∀ x, k x < n + 2 := fun x => by
    have h1 : (B : C → ℝ) x ≤ 1 := by
      rw [← B.2.2]
      exact Finset.single_le_sum (fun y _ => B.2.1 y) (mem_univ x)
    rw [hk, div_le_one (by positivity)] at h1
    have : k x ≤ n + 1 := by exact_mod_cast h1
    omega
  exact ⟨fun x => ⟨k x, hk' x⟩, funext fun x => (hk x).symm⟩

omit [Fintype C] [Fintype I] in
/-- On a finite nonempty set there is a probability measure that no element of
    the set beats, for any antisymmetric margin. -/
lemma exists_on_finite {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (g : X → X → ℝ) (hg : ∀ A B, g A B = - g B A) {S : Set X} (hS : S.Finite)
    (hne : S.Nonempty) : ∃ μ : ProbabilityMeasure X, (μ : Measure X) Sᶜ = 0 ∧
      ∀ B ∈ S, 0 ≤ ∫ A, g A B ∂(μ : Measure X) := by
  have := hS.fintype
  have := hne.to_subtype
  obtain ⟨π, h0, h1, h2⟩ := exists_maxL (α := S) (G := fun A B => g A B) fun _ _ => hg _ _
  let ν : Measure X := ∑ A : S, ENNReal.ofReal (π A) • Measure.dirac (A : X)
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun A _ => h0 A, h1, ENNReal.ofReal_one]⟩
  refine ⟨⟨ν, hν⟩, ?_, fun B hB => ?_⟩
  · show ν Sᶜ = 0
    simp only [ν, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [Measure.dirac_apply' _ hS.measurableSet.compl, Set.indicator_of_notMem (by simp), mul_zero]
  · show 0 ≤ ∫ A, g A B ∂ν
    have e : ∫ A, g A B ∂ν = ∑ A : S, π A * g A B := by
      simp only [ν]
      rw [integral_finsetSum_measure fun A _ => ?_]
      · refine sum_congr rfl fun A _ => ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 A), smul_eq_mul]
      · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [e]
    exact h2 ⟨B, hB⟩

omit [Fintype I] in
lemma Fills.sub {G : ℕ → Set (Lot C)} (hG : Fills G) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Fills (G ∘ φ) := fun B => by
  obtain ⟨b, hb, hl⟩ := hG B
  exact ⟨b ∘ φ, fun n => hb _, hl.comp hφ.tendsto_atTop⟩

omit [Fintype I] in
/-- **The limit exists.** For any antisymmetric margin there are solutions on
    the grids of which a subsequence converges weakly. -/
theorem exists_limit [DecidableEq C] [Nonempty C] (g : Lot C → Lot C → ℝ)
    (hg : ∀ A B, g A B = - g B A) :
    ∃ (φ : ℕ → ℕ) (μn : ℕ → ProbabilityMeasure (Lot C)) (μ : ProbabilityMeasure (Lot C)),
      StrictMono φ ∧ Tendsto μn atTop (𝓝 μ) ∧
      (∀ n, (μn n : Measure (Lot C)) (grid C (φ n))ᶜ = 0) ∧
      ∀ n, ∀ B ∈ grid C (φ n), 0 ≤ ∫ A, g A B ∂(μn n : Measure (Lot C)) := by
  have hne : ∀ n, (grid C n).Nonempty := fun n => by
    obtain ⟨o⟩ := ‹Nonempty C›
    obtain ⟨b, hb, -⟩ := grid_fills (C := C) ⟨Pi.single o 1, fun x => by
      by_cases h : x = o
      · subst h; simp
      · simp [Pi.single_eq_of_ne h], by simp⟩
    exact ⟨b n, hb n⟩
  choose ν h1 h2 using fun n => exists_on_finite g hg (grid_finite (C := C) n) (hne n)
  have : CompactSpace (Lot C) := isCompact_iff_compactSpace.mp isCompact_simplex
  obtain ⟨μ, φ, hφ, hl⟩ := CompactSpace.tendsto_subseq ν
  exact ⟨φ, ν ∘ φ, μ, hφ, hl, fun n => h1 _, fun n => h2 _⟩

/-- **Corollary 3, existence.** In general position there is a lottery-lottery
    that only a pure candidate can beat. -/
theorem cor3_exists [DecidableEq C] [Nonempty C] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : I → C → ℝ) (hu : ∀ i, Function.Injective (u i)) :
    ∃ μ : ProbabilityMeasure (Lot C), ∀ B : Lot C, (∀ x, (B : C → ℝ) ≠ Pi.single x 1) →
      0 ≤ ∫ A, margin w u A B ∂(μ : Measure (Lot C)) := by
  obtain ⟨φ, μn, μ, hφ, hl, -, hn⟩ := exists_limit (C := C) (fun A B => margin w u A B)
    fun _ _ => margin_anti w u _ _
  exact ⟨μ, fun B hB => cor3 w hw u hu (grid_fills.sub hφ) hl hn B hB⟩

end LotteryLimits
