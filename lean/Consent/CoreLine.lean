/-
  The theorem "no strategy-proof improvement on the line" of *CORE and the
  Formal Results* (`notes/consent/core-connection.md`, Section 3h), without the
  characterisation of Ehlers, Peters and Storcken. `CoreRandomBallot.lean` has
  the note's own proof, with that characterisation as a hypothesis.

  Setting. Members `N`, finitely many. A single-peaked preference (`Pref`) is a
  complete and transitive relation on the line with one peak, strictly worse
  away from it on both sides; continuity is not assumed. A rule F gives each
  profile of preferences a probability measure on the line and may depend on
  the whole preferences. `D` is the domain of preferences that may be reported.

  * `StrategyProof D F`: for each member the true report gives every set of
    outcomes at least as good as some z at least the probability that any other
    report gives it (stochastic dominance).
  * `NoHarm D F`: every member who reports a loss proportional to distance
    (`euclid`) weakly prefers F to the random ballot of the reported ideals.
    Nothing is asked for members with other reports. This is the weaker reading
    of the note's hypothesis.
  * `HasTents D`: the domain holds every preference with one slope of loss to
    the left of the ideal and another to the right (`tent`). The domain of all
    single-peaked preferences has this (`hasTents_univ`), and so has that of the
    continuous ones (`hasTents_cont`).
  * `random_ballot`: then F is the random ballot at every profile of D.
  * `rb_strategyProof`, `rb_noHarm`: the random ballot has both properties, so
    the hypotheses are not empty and the theorem is a characterisation.

  The proof. Write φ(x) for the expected excess E max(X − x, 0) (`pos`).
  1. When all losses are proportional to distance, no harm to the two members
     at the edges gives the mean of the ideals and nothing beyond the edges
     (`euclid_facts`).
  2. A member who moves to x lowers φ(x) at least as much as under the random
     ballot (`step`). On the way the member reports a tent at x that is almost
     flat on one side; strategy-proofness of the tent and then of the loss
     proportional to distance gives the two halves (`step_left`, `step_right`).
  3. Moving all members to x one after the other, φ(x) is at least the random
     ballot's, for every x (`lower`).
  4. At the ideal of a member no harm gives the reverse (`at_ideal`). φ is
     convex and the random ballot's φ is linear between neighbouring ideals, so
     the two agree everywhere, and φ determines the lottery (`ext_of_pos`,
     `euclid_ballot`).
  5. The other preferences enter one member at a time (`one_member`). Balls
     around the ideals bound the probability of every interval with the
     member's ideal from above, the member's own contour sets bound theirs from
     below, and the two together give every half-line.

  Neither the characterisation nor unanimity is used, nor that F depends on the
  ideals only; the last is part of the conclusion.

  Not here: the characterisation of Ehlers, Peters and Storcken itself.
-/

module

public import Mathlib
public import Consent.CoreRandomBallot

@[expose] public section

open MeasureTheory Set Filter Topology

namespace CoreLine

open CoreRandomBallot (rbMeasure)

/-! ### Single-peaked preferences -/

/-- A single-peaked preference on the line: `pref y z` says that y is at least
    as good as z. Continuity is not assumed. -/
structure Pref where
  pref : ℝ → ℝ → Prop
  peak : ℝ
  total : ∀ y z, pref y z ∨ pref z y
  trans : ∀ x y z, pref x y → pref y z → pref x z
  right : ∀ y z, peak ≤ y → y < z → ¬ pref z y
  left : ∀ y z, y ≤ peak → z < y → ¬ pref z y

/-- The outcomes at least as good as z. -/
def Pref.contour (R : Pref) (z : ℝ) : Set ℝ := {y | R.pref y z}

/-- The loss with slope α to the right of the ideal and β to the left. -/
noncomputable def loss (α β p y : ℝ) : ℝ := α * max (y - p) 0 + β * max (p - y) 0

lemma loss_right {α β p y : ℝ} (h : p ≤ y) : loss α β p y = α * (y - p) := by
  rw [loss, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma loss_left {α β p y : ℝ} (h : y ≤ p) : loss α β p y = β * (p - y) := by
  rw [loss, max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma loss_one (p y : ℝ) : loss 1 1 p y = |y - p| := by
  rcases le_total p y with h | h
  · rw [loss_right h, abs_of_nonneg (by linarith)]; ring
  · rw [loss_left h, abs_of_nonpos (by linarith)]; ring

/-- The preference with a loss of slopes α and β. -/
noncomputable def tent (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (p : ℝ) : Pref where
  pref y z := loss α β p y ≤ loss α β p z
  peak := p
  total y z := le_total _ _
  trans _ _ _ := le_trans
  right y z hy hz := by
    rw [loss_right hy, loss_right (by linarith), not_le]
    exact mul_lt_mul_of_pos_left (by linarith) hα
  left y z hy hz := by
    rw [loss_left hy, loss_left (by linarith), not_le]
    exact mul_lt_mul_of_pos_left (by linarith) hβ

/-- Loss proportional to the distance from the ideal. -/
noncomputable def euclid (p : ℝ) : Pref := tent 1 1 one_pos one_pos p

@[simp] lemma peak_euclid (p : ℝ) : (euclid p).peak = p := rfl

lemma contour_euclid {a b : ℝ} (hab : a ≤ b) : (euclid ((a + b) / 2)).contour b = Icc a b := by
  ext y
  change loss 1 1 _ y ≤ loss 1 1 _ b ↔ _
  rw [loss_one, loss_one, abs_of_nonneg (by linarith : 0 ≤ b - (a + b) / 2), abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **Strategy-proofness** in the sense of stochastic dominance, on a domain. -/
def StrategyProof (D : Set Pref) (F : (N → Pref) → Measure ℝ) : Prop :=
  ∀ R, (∀ j, R j ∈ D) → ∀ i, ∀ S ∈ D, ∀ z,
    F (Function.update R i S) ((R i).contour z) ≤ F R ((R i).contour z)

/-- **No harm**, for the members who report a loss proportional to distance. -/
def NoHarm (D : Set Pref) (F : (N → Pref) → Measure ℝ) : Prop :=
  ∀ R, (∀ j, R j ∈ D) → ∀ i, R i = euclid (R i).peak →
    Integrable (fun x => |x - (R i).peak|) (F R) ∧
    ∫ x, |x - (R i).peak| ∂(F R) ≤ (Fintype.card N : ℝ)⁻¹ * ∑ j, |(R j).peak - (R i).peak|

/-! ### The expected excess over a point -/

noncomputable def pos (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, max (y - x) 0 ∂μ
noncomputable def neg (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, max (x - y) 0 ∂μ
noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ y, y ∂μ

section measures

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma int_id {a : ℝ} (h : Integrable (fun x => |x - a|) μ) : Integrable (fun x : ℝ => x) μ := by
  have h1 : Integrable (fun x => x - a) μ :=
    (integrable_norm_iff (by fun_prop)).mp (by simpa [Real.norm_eq_abs] using h)
  exact (h1.add (integrable_const a)).congr (.of_forall fun x => sub_add_cancel x a)

lemma int_pos (h : Integrable (fun x : ℝ => x) μ) (x : ℝ) :
    Integrable (fun y => max (y - x) 0) μ := (h.sub (integrable_const x)).pos_part

lemma int_neg (h : Integrable (fun x : ℝ => x) μ) (x : ℝ) :
    Integrable (fun y => max (x - y) 0) μ := ((integrable_const x).sub h).pos_part

lemma pos_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ pos μ x := integral_nonneg fun _ => le_max_right _ _
lemma neg_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ neg μ x := integral_nonneg fun _ => le_max_right _ _

lemma pos_sub_neg (h : Integrable (fun x : ℝ => x) μ) (x : ℝ) :
    pos μ x - neg μ x = mean μ - x := by
  rw [pos, neg, ← integral_sub (int_pos h x) (int_neg h x)]
  have : ∀ y : ℝ, max (y - x) 0 - max (x - y) 0 = y - x := fun y => by
    rcases le_total x y with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  simp only [this]
  rw [integral_sub h (integrable_const x)]
  simp [mean]

lemma integral_loss (h : Integrable (fun x : ℝ => x) μ) (α β x : ℝ) :
    ∫ y, loss α β x y ∂μ = α * pos μ x + β * neg μ x := by
  simp only [loss]
  rw [integral_add ((int_pos h x).const_mul α) ((int_neg h x).const_mul β),
    integral_const_mul, integral_const_mul, pos, neg]

lemma integral_abs (h : Integrable (fun x : ℝ => x) μ) (x : ℝ) :
    ∫ y, |y - x| ∂μ = pos μ x + neg μ x := by
  simp only [← loss_one]; rw [integral_loss h]; ring

lemma pos_anti (h : Integrable (fun x : ℝ => x) μ) {x y : ℝ} (hxy : x ≤ y) : pos μ y ≤ pos μ x :=
  integral_mono (int_pos h y) (int_pos h x) fun _ => max_le_max (by linarith) le_rfl

lemma neg_mono (h : Integrable (fun x : ℝ => x) μ) {x y : ℝ} (hxy : x ≤ y) : neg μ x ≤ neg μ y :=
  integral_mono (int_neg h x) (int_neg h y) fun _ => max_le_max (by linarith) le_rfl

/-- The expected excess is convex in the point. -/
lemma pos_convex (h : Integrable (fun x : ℝ => x) μ) {a b s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    pos μ ((1 - s) * a + s * b) ≤ (1 - s) * pos μ a + s * pos μ b := by
  simp only [pos]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int_pos h a).const_mul _) ((int_pos h b).const_mul _)]
  refine integral_mono (int_pos h _) (((int_pos h a).const_mul _).add ((int_pos h b).const_mul _))
    fun y => ?_
  have e1 := mul_le_mul_of_nonneg_left (le_max_left (y - a) 0) (by linarith : 0 ≤ 1 - s)
  have e2 := mul_le_mul_of_nonneg_left (le_max_left (y - b) 0) h0
  have e3 := mul_nonneg (by linarith : 0 ≤ 1 - s) (le_max_right (y - a) 0)
  have e4 := mul_nonneg h0 (le_max_right (y - b) 0)
  exact max_le (by simp only; linarith) (by simp only; linarith)

/-- The expected excesses determine the measure. -/
lemma real_Ioi_of_pos (h : Integrable (fun x : ℝ => x) μ) (x : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (pos μ x - pos μ (x + 1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (μ.real (Ioi x))) := by
  have key : ∀ k : ℕ, ((k : ℝ) + 1) * (pos μ x - pos μ (x + 1 / ((k : ℝ) + 1))) =
      ∫ y, ((k : ℝ) + 1) * (max (y - x) 0 - max (y - (x + 1 / ((k : ℝ) + 1))) 0) ∂μ := fun k => by
    rw [integral_const_mul, integral_sub (int_pos h _) (int_pos h _)]; rfl
  simp only [key]
  rw [← integral_indicator_one measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => by fun_prop)
    (integrable_const _) (fun k => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hd : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
    have hk' : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have l0 : 0 ≤ max (y - x) 0 - max (y - (x + 1 / ((k : ℝ) + 1))) 0 :=
      sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    have l1 : max (y - x) 0 - max (y - (x + 1 / ((k : ℝ) + 1))) 0 ≤ 1 / ((k : ℝ) + 1) := by
      rw [sub_le_iff_le_add]
      refine max_le ?_ (by linarith [le_max_right (y - (x + 1 / ((k : ℝ) + 1))) 0])
      linarith [le_max_left (y - (x + 1 / ((k : ℝ) + 1))) 0]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le l0)]
    exact (mul_le_mul_of_nonneg_left l1 hk.le).trans hd.le
  · by_cases hy : x < y
    · rw [indicator_of_mem (mem_Ioi.mpr hy)]
      refine tendsto_const_nhds.congr' ?_
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (sub_pos.mpr hy))
      filter_upwards [ht] with k hk
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      simp only [Pi.one_apply]
      field_simp
      ring
    · rw [indicator_of_notMem (by simpa using hy)]
      refine tendsto_const_nhds.congr fun k => ?_
      have hk' : 0 < 1 / ((k : ℝ) + 1) := by positivity
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma ext_of_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Integrable (fun x : ℝ => x) μ)
    (h' : Integrable (fun x : ℝ => x) ν) (he : ∀ x, pos μ x = pos ν x) : μ = ν := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have h1 := real_Ioi_of_pos h x
  simp only [he] at h1
  have h2 := tendsto_nhds_unique h1 (real_Ioi_of_pos h' x)
  have c1 := measureReal_compl (μ := μ) (measurableSet_Iic (a := x))
  have c2 := measureReal_compl (μ := ν) (measurableSet_Iic (a := x))
  rw [compl_Iic, probReal_univ] at c1 c2
  exact (measureReal_eq_measureReal_iff).mp (by linarith)

end measures

/-! ### The random ballot -/

section ballot

variable [Nonempty N]

omit [DecidableEq N] [Nonempty N] in
lemma rb_apply (q : N → ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    rbMeasure q A = (Fintype.card N : ENNReal)⁻¹ * ∑ j, A.indicator 1 (q j) := by
  simp [rbMeasure, Measure.dirac_apply' _ hA]

omit [DecidableEq N] in
instance rb_prob (q : N → ℝ) : IsProbabilityMeasure (rbMeasure q) := ⟨by
  rw [rb_apply q _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

omit [DecidableEq N] [Nonempty N] in
lemma rb_le {q q' : N → ℝ} {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ j, q j ∈ A → q' j ∈ B) : rbMeasure q A ≤ rbMeasure q' B := by
  rw [rb_apply q A hA, rb_apply q' B hB]
  gcongr with j
  by_cases hj : q j ∈ A
  · simp [hj, h j hj]
  · simp [hj]

omit [DecidableEq N] in
lemma rb_int (q : N → ℝ) (f : ℝ → ℝ) : Integrable f (rbMeasure q) :=
  Integrable.smul_measure (integrable_finsetSum_measure.mpr fun j _ => integrable_dirac (by simp))
    (by simp)

omit [DecidableEq N] [Nonempty N] in
lemma rb_pos (q : N → ℝ) (x : ℝ) :
    pos (rbMeasure q) x = (Fintype.card N : ℝ)⁻¹ * ∑ j, max (q j - x) 0 := by
  rw [pos, rbMeasure, integral_smul_measure,
    integral_finsetSum_measure fun j _ => integrable_dirac (by simp)]
  simp

end ballot

/-! ### Strategy-proofness for tents -/

variable {D : Set Pref} {F : (N → Pref) → Measure ℝ}

omit [Fintype N] in
/-- Stochastic dominance gives the comparison of the expected losses, through
    the layer-cake formula. -/
lemma sp_lintegral (hSP : StrategyProof D F) {R : N → Pref} (hR : ∀ j, R j ∈ D) (i : N)
    {S : Pref} (hS : S ∈ D) {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hi : R i = tent α β hα hβ p)
    [IsProbabilityMeasure (F R)] [IsProbabilityMeasure (F (Function.update R i S))] :
    ∫⁻ y, ENNReal.ofReal (loss α β p y) ∂(F R) ≤
      ∫⁻ y, ENNReal.ofReal (loss α β p y) ∂(F (Function.update R i S)) := by
  have h0 : ∀ y, 0 ≤ loss α β p y := fun y => by unfold loss; positivity
  have hm : Measurable (loss α β p) := by unfold loss; fun_prop
  rw [lintegral_eq_lintegral_meas_lt _ (.of_forall h0) hm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (.of_forall h0) hm.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have hc : {y | t < loss α β p y} = ((R i).contour (p + t / α))ᶜ := by
    ext y
    rw [hi]
    change t < loss α β p y ↔ ¬ (loss α β p y ≤ loss α β p (p + t / α))
    rw [loss_right (by linarith [div_pos ht hα] : p ≤ p + t / α), not_le,
      show α * (p + t / α - p) = t by field_simp; ring]
  have hmc : MeasurableSet ((R i).contour (p + t / α)) := by
    rw [← MeasurableSet.compl_iff, ← hc]; exact measurableSet_lt measurable_const hm
  rw [hc, prob_compl_eq_one_sub hmc, prob_compl_eq_one_sub hmc]
  exact tsub_le_tsub_left (hSP R hR i S hS _) 1

omit [Fintype N] in
lemma sp_loss (hSP : StrategyProof D F) {R : N → Pref} (hR : ∀ j, R j ∈ D) (i : N)
    {S : Pref} (hS : S ∈ D) {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hi : R i = tent α β hα hβ p)
    [IsProbabilityMeasure (F R)] [IsProbabilityMeasure (F (Function.update R i S))]
    (h1 : Integrable (fun x : ℝ => x) (F R))
    (h2 : Integrable (fun x : ℝ => x) (F (Function.update R i S))) :
    α * pos (F R) p + β * neg (F R) p ≤ α * pos (F (Function.update R i S)) p +
      β * neg (F (Function.update R i S)) p := by
  have h0 : ∀ y, 0 ≤ loss α β p y := fun y => by unfold loss; positivity
  have i1 : Integrable (loss α β p) (F R) := ((int_pos h1 p).const_mul α).add ((int_neg h1 p).const_mul β)
  have i2 : Integrable (loss α β p) (F (Function.update R i S)) :=
    ((int_pos h2 p).const_mul α).add ((int_neg h2 p).const_mul β)
  have := sp_lintegral hSP hR i hS hα hβ hi
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall h0),
    ← ofReal_integral_eq_lintegral_ofReal i2 (.of_forall h0),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0), integral_loss h1, integral_loss h2] at this
  exact this

/-! ### No harm to the members at the edges -/

/-- The mean of the ideals. -/
noncomputable def avg (q : N → ℝ) : ℝ := (Fintype.card N : ℝ)⁻¹ * ∑ j, q j

variable [Nonempty N]

omit [DecidableEq N] in
lemma avg_sub (q : N → ℝ) (a : ℝ) : (Fintype.card N : ℝ)⁻¹ * ∑ j, (q j - a) = avg q - a := by
  have := CoreRandomBallot.card_pos (N := N)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
  field_simp

omit [DecidableEq N] in
lemma edge_max (hP : ∀ R, IsProbabilityMeasure (F R)) (hNH : NoHarm D F) {R : N → Pref}
    (hR : ∀ j, R j ∈ D) {j : N} (hj : R j = euclid (R j).peak)
    (hmax : ∀ k, (R k).peak ≤ (R j).peak) :
    Integrable (fun x : ℝ => x) (F R) ∧
      pos (F R) (R j).peak + neg (F R) (R j).peak ≤ (R j).peak - avg fun k => (R k).peak := by
  have := hP R
  obtain ⟨h1, h2⟩ := hNH R hR j hj
  have hi := int_id h1
  refine ⟨hi, ?_⟩
  rw [integral_abs hi] at h2
  refine h2.trans (le_of_eq ?_)
  have : ∀ k, |(R k).peak - (R j).peak| = -((R k).peak - (R j).peak) := fun k =>
    abs_of_nonpos (by linarith [hmax k])
  simp only [this, Finset.sum_neg_distrib, mul_neg]
  rw [avg_sub (fun k => (R k).peak)]; ring

omit [DecidableEq N] in
lemma edge_min (hP : ∀ R, IsProbabilityMeasure (F R)) (hNH : NoHarm D F) {R : N → Pref}
    (hR : ∀ j, R j ∈ D) {j : N} (hj : R j = euclid (R j).peak)
    (hmin : ∀ k, (R j).peak ≤ (R k).peak) :
    Integrable (fun x : ℝ => x) (F R) ∧
      pos (F R) (R j).peak + neg (F R) (R j).peak ≤ (avg fun k => (R k).peak) - (R j).peak := by
  have := hP R
  obtain ⟨h1, h2⟩ := hNH R hR j hj
  have hi := int_id h1
  refine ⟨hi, ?_⟩
  rw [integral_abs hi] at h2
  refine h2.trans (le_of_eq ?_)
  have : ∀ k, |(R k).peak - (R j).peak| = (R k).peak - (R j).peak := fun k =>
    abs_of_nonneg (by linarith [hmin k])
  simp only [this]
  rw [avg_sub (fun k => (R k).peak)]

omit [DecidableEq N] in
lemma mean_ge (hP : ∀ R, IsProbabilityMeasure (F R)) (hNH : NoHarm D F) {R : N → Pref}
    (hR : ∀ j, R j ∈ D) {j : N} (hj : R j = euclid (R j).peak)
    (hmax : ∀ k, (R k).peak ≤ (R j).peak) : (avg fun k => (R k).peak) ≤ mean (F R) := by
  have := hP R
  obtain ⟨hi, h⟩ := edge_max hP hNH hR hj hmax
  linarith [pos_sub_neg hi (R j).peak, pos_nonneg (F R) (R j).peak]

omit [DecidableEq N] in
lemma mean_le (hP : ∀ R, IsProbabilityMeasure (F R)) (hNH : NoHarm D F) {R : N → Pref}
    (hR : ∀ j, R j ∈ D) {j : N} (hj : R j = euclid (R j).peak)
    (hmin : ∀ k, (R j).peak ≤ (R k).peak) : mean (F R) ≤ avg fun k => (R k).peak := by
  have := hP R
  obtain ⟨hi, h⟩ := edge_min hP hNH hR hj hmin
  linarith [pos_sub_neg hi (R j).peak, neg_nonneg (F R) (R j).peak]

/-! ### Profiles in which every loss is proportional to distance -/

/-- The profile of these losses with ideals q. -/
noncomputable def E (q : N → ℝ) : N → Pref := fun j => euclid (q j)

omit [Fintype N] [Nonempty N] in
lemma E_update (q : N → ℝ) (i : N) (x : ℝ) :
    Function.update (E q) i (euclid x) = E (Function.update q i x) := by
  ext1 j
  by_cases h : j = i
  · subst h; simp [E]
  · simp [E, h]

/-- The domain holds every tent. -/
def HasTents (D : Set Pref) : Prop := ∀ α β (hα : 0 < α) (hβ : 0 < β) p, tent α β hα hβ p ∈ D

lemma HasTents.euclid {D : Set Pref} (hD : HasTents D) (p : ℝ) : euclid p ∈ D :=
  hD 1 1 one_pos one_pos p

section Euclid

variable (hD : HasTents D) (hP : ∀ R, IsProbabilityMeasure (F R)) (hSP : StrategyProof D F)
  (hNH : NoHarm D F)

include hD hP hNH

omit [DecidableEq N] in
/-- The mean is the mean of the ideals, and there is nothing beyond the edges. -/
lemma euclid_facts (q : N → ℝ) : Integrable (fun x : ℝ => x) (F (E q)) ∧
    mean (F (E q)) = avg q ∧ (∀ x, (∀ j, q j ≤ x) → pos (F (E q)) x = 0) ∧
    (∀ x, (∀ j, x ≤ q j) → neg (F (E q)) x = 0) := by
  have := hP (E q)
  have hR : ∀ j, E q j ∈ D := fun j => hD.euclid _
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  have ha' : ∀ k, (E q a).peak ≤ (E q k).peak := fun k => ha k (Finset.mem_univ k)
  have hb' : ∀ k, (E q k).peak ≤ (E q b).peak := fun k => hb k (Finset.mem_univ k)
  obtain ⟨hi, h1⟩ := edge_min hP hNH hR (j := a) rfl ha'
  obtain ⟨-, h2⟩ := edge_max hP hNH hR (j := b) rfl hb'
  have hm : mean (F (E q)) = avg q := le_antisymm (mean_le hP hNH hR (j := a) rfl ha')
    (mean_ge hP hNH hR (j := b) rfl hb')
  have e1 := pos_sub_neg hi (q a)
  have e2 := pos_sub_neg hi (q b)
  change pos _ (q a) + neg _ (q a) ≤ avg q - q a at h1
  change pos _ (q b) + neg _ (q b) ≤ q b - avg q at h2
  refine ⟨hi, hm, fun x hx => le_antisymm ?_ (pos_nonneg _ _),
    fun x hx => le_antisymm ?_ (neg_nonneg _ _)⟩
  · exact (pos_anti hi (hx b)).trans (by linarith)
  · exact (neg_mono hi (hx a)).trans (by linarith)

include hSP

/-- A member who moves to x does not raise the expected excess over x. Used for
    ideals at most x. -/
lemma step_left (q : N → ℝ) (i : N) (x : ℝ) :
    pos (F (E (Function.update q i x))) x ≤ pos (F (E q)) x := by
  set q' := Function.update q i x with hq'
  have hq'i : q' i = x := by simp [hq']
  have hq'j : ∀ j, j ≠ i → q' j = q j := fun j h => by simp [hq', h]
  obtain ⟨hi, -, -, -⟩ := euclid_facts hD hP hNH q
  obtain ⟨hi', hm', hp', hn'⟩ := euclid_facts hD hP hNH q'
  by_cases hall : ∀ j, q' j ≤ x
  · rw [hp' x hall]; exact pos_nonneg _ _
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  have hj₀i : j₀ ≠ i := fun h => by rw [h, hq'i] at hj₀; exact lt_irrefl _ hj₀
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ q' Finset.univ_nonempty
  have hbi : b ≠ i := fun h => by
    have := hb j₀ (Finset.mem_univ _); rw [h, hq'i] at this; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- the slope to the left is small
  set c := ε / (neg (F (E q)) x + 1)
  have hn0 := neg_nonneg (F (E q)) x
  have hc : 0 < c := by positivity
  have hcε : c * neg (F (E q)) x ≤ ε := by
    have : c * (neg (F (E q)) x + 1) = ε := by simp only [c]; field_simp
    linarith
  set t := tent 1 c one_pos hc x
  set T := Function.update (E q) i t with hT
  have hTi : T i = t := by simp [hT]
  have hTj : ∀ j, j ≠ i → T j = euclid (q' j) := fun j h => by simp [hT, h, E, hq'j j h]
  have hTp : ∀ j, (T j).peak = q' j := fun j => by
    by_cases h : j = i
    · rw [h, hTi, hq'i]; rfl
    · rw [hTj j h]; rfl
  have hTD : ∀ j, T j ∈ D := fun j => by
    by_cases h : j = i
    · rw [h, hTi]; exact hD _ _ _ _ _
    · rw [hTj j h]; exact hD.euclid _
  have := hP T
  have hTe : ∀ j, j ≠ i → T j = euclid (T j).peak := fun j h => by rw [hTp, hTj j h]
  have hTavg : (avg fun k => (T k).peak) = avg q' := by simp only [hTp]
  have hmaxT : ∀ k, (T k).peak ≤ (T b).peak := fun k => by
    rw [hTp, hTp]; exact hb k (Finset.mem_univ k)
  have hiT := (edge_max hP hNH hTD (hTe b hbi) hmaxT).1
  have hge := mean_ge hP hNH hTD (hTe b hbi) hmaxT
  rw [hTavg] at hge
  -- from the old report to the tent
  have hback : Function.update T i (E q i) = E q := by simp [hT]
  have s1 : pos (F T) x ≤ pos (F (E q)) x + ε := by
    have := hP (Function.update T i (E q i))
    have h := sp_loss hSP hTD i (S := E q i) (hD.euclid _) one_pos hc hTi hiT
      (by rw [hback]; exact hi)
    rw [hback] at h
    nlinarith [mul_nonneg hc.le (neg_nonneg (F T) x)]
  -- from the tent to the loss proportional to distance
  have s2 : pos (F (E q')) x ≤ pos (F T) x := by
    have := hP (E q')
    have e' := pos_sub_neg hi' x
    have eT := pos_sub_neg hiT x
    by_cases hx : ∀ j, x ≤ q' j
    · linarith [hn' x hx, neg_nonneg (F T) x]
    push Not at hx
    obtain ⟨k₀, hk₀⟩ := hx
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ q' Finset.univ_nonempty
    have hai : a ≠ i := fun h => by
      have := ha k₀ (Finset.mem_univ _); rw [h, hq'i] at this; linarith
    have hle := mean_le hP hNH hTD (hTe a hai) fun k => by
      rw [hTp, hTp]; exact ha k (Finset.mem_univ k)
    rw [hTavg] at hle
    have hup : Function.update (E q') i t = T := by
      rw [hq', ← E_update, Function.update_idem]
    have := hP (Function.update (E q') i t)
    have h := sp_loss hSP (R := E q') (fun j => hD.euclid _) i (S := t) (hD _ _ _ _ _)
      one_pos one_pos (p := x) (by rw [E, hq'i]; rfl) hi' (by rw [hup]; exact hiT)
    rw [hup] at h
    linarith
  linarith

/-- The mirror image, used for ideals at least x. -/
lemma step_right (q : N → ℝ) (i : N) (x : ℝ) :
    neg (F (E (Function.update q i x))) x ≤ neg (F (E q)) x := by
  set q' := Function.update q i x with hq'
  have hq'i : q' i = x := by simp [hq']
  have hq'j : ∀ j, j ≠ i → q' j = q j := fun j h => by simp [hq', h]
  obtain ⟨hi, -, -, -⟩ := euclid_facts hD hP hNH q
  obtain ⟨hi', hm', hp', hn'⟩ := euclid_facts hD hP hNH q'
  by_cases hall : ∀ j, x ≤ q' j
  · rw [hn' x hall]; exact neg_nonneg _ _
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ q' Finset.univ_nonempty
  have hai : a ≠ i := fun h => by
    have := ha j₀ (Finset.mem_univ _); rw [h, hq'i] at this; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c := ε / (pos (F (E q)) x + 1)
  have hn0 := pos_nonneg (F (E q)) x
  have hc : 0 < c := by positivity
  have hcε : c * pos (F (E q)) x ≤ ε := by
    have : c * (pos (F (E q)) x + 1) = ε := by simp only [c]; field_simp
    linarith
  set t := tent c 1 hc one_pos x
  set T := Function.update (E q) i t with hT
  have hTi : T i = t := by simp [hT]
  have hTj : ∀ j, j ≠ i → T j = euclid (q' j) := fun j h => by simp [hT, h, E, hq'j j h]
  have hTp : ∀ j, (T j).peak = q' j := fun j => by
    by_cases h : j = i
    · rw [h, hTi, hq'i]; rfl
    · rw [hTj j h]; rfl
  have hTD : ∀ j, T j ∈ D := fun j => by
    by_cases h : j = i
    · rw [h, hTi]; exact hD _ _ _ _ _
    · rw [hTj j h]; exact hD.euclid _
  have := hP T
  have hTe : ∀ j, j ≠ i → T j = euclid (T j).peak := fun j h => by rw [hTp, hTj j h]
  have hTavg : (avg fun k => (T k).peak) = avg q' := by simp only [hTp]
  have hminT : ∀ k, (T a).peak ≤ (T k).peak := fun k => by
    rw [hTp, hTp]; exact ha k (Finset.mem_univ k)
  have hiT := (edge_min hP hNH hTD (hTe a hai) hminT).1
  have hle := mean_le hP hNH hTD (hTe a hai) hminT
  rw [hTavg] at hle
  have hback : Function.update T i (E q i) = E q := by simp [hT]
  have s1 : neg (F T) x ≤ neg (F (E q)) x + ε := by
    have := hP (Function.update T i (E q i))
    have h := sp_loss hSP hTD i (S := E q i) (hD.euclid _) hc one_pos hTi hiT
      (by rw [hback]; exact hi)
    rw [hback] at h
    nlinarith [mul_nonneg hc.le (pos_nonneg (F T) x)]
  have s2 : neg (F (E q')) x ≤ neg (F T) x := by
    have := hP (E q')
    have e' := pos_sub_neg hi' x
    have eT := pos_sub_neg hiT x
    by_cases hx : ∀ j, q' j ≤ x
    · linarith [hp' x hx, pos_nonneg (F T) x]
    push Not at hx
    obtain ⟨k₀, hk₀⟩ := hx
    obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ q' Finset.univ_nonempty
    have hbi : b ≠ i := fun h => by
      have := hb k₀ (Finset.mem_univ _); rw [h, hq'i] at this; linarith
    have hge := mean_ge hP hNH hTD (hTe b hbi) fun k => by
      rw [hTp, hTp]; exact hb k (Finset.mem_univ k)
    rw [hTavg] at hge
    have hup : Function.update (E q') i t = T := by
      rw [hq', ← E_update, Function.update_idem]
    have := hP (Function.update (E q') i t)
    have h := sp_loss hSP (R := E q') (fun j => hD.euclid _) i (S := t) (hD _ _ _ _ _)
      one_pos one_pos (p := x) (by rw [E, hq'i]; rfl) hi' (by rw [hup]; exact hiT)
    rw [hup] at h
    linarith
  linarith

/-- One member moves to x: the expected excess over x falls at least as much as
    under the random ballot. -/
lemma step (q : N → ℝ) (i : N) (x : ℝ) :
    pos (F (E (Function.update q i x))) x + (Fintype.card N : ℝ)⁻¹ * max (q i - x) 0 ≤
      pos (F (E q)) x := by
  rcases le_total (q i) x with h | h
  · rw [max_eq_right (by linarith), mul_zero, add_zero]
    exact step_left hD hP hSP hNH q i x
  · have hs := step_right hD hP hSP hNH q i x
    obtain ⟨hi, hm, -, -⟩ := euclid_facts hD hP hNH q
    obtain ⟨hi', hm', -, -⟩ := euclid_facts hD hP hNH (Function.update q i x)
    have := hP (E q)
    have := hP (E (Function.update q i x))
    have e := pos_sub_neg hi x
    have e' := pos_sub_neg hi' x
    have ha : avg q - avg (Function.update q i x) = (Fintype.card N : ℝ)⁻¹ * (q i - x) := by
      rw [avg, avg, ← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [max_eq_left (by linarith)]
    linarith

/-- **The lower bound**: the expected excess is at least the random ballot's. -/
lemma lower (q : N → ℝ) (x : ℝ) : pos (rbMeasure q) x ≤ pos (F (E q)) x := by
  have key : ∀ s : Finset N, pos (F (E fun j => if j ∈ s then x else q j)) x +
      (Fintype.card N : ℝ)⁻¹ * ∑ j ∈ s, max (q j - x) 0 ≤ pos (F (E q)) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      have h := step hD hP hSP hNH (fun j => if j ∈ s then x else q j) i x
      have hu : Function.update (fun j => if j ∈ s then x else q j) i x =
          fun j => if j ∈ insert i s then x else q j := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hu] at h
      simp only [his, ite_false] at h
      rw [Finset.sum_insert his, mul_add]
      linarith
  have := key Finset.univ
  rw [rb_pos]
  linarith [pos_nonneg (F (E fun j => if j ∈ Finset.univ then x else q j)) x]

/-- At an ideal no harm gives equality. -/
lemma at_ideal (q : N → ℝ) (i : N) : pos (F (E q)) (q i) = pos (rbMeasure q) (q i) := by
  refine le_antisymm ?_ (lower hD hP hSP hNH q (q i))
  have := hP (E q)
  obtain ⟨hi, hm, -, -⟩ := euclid_facts hD hP hNH q
  have h := (hNH (E q) (fun j => hD.euclid _) i rfl).2
  change ∫ x, |x - q i| ∂_ ≤ (Fintype.card N : ℝ)⁻¹ * ∑ j, |q j - q i| at h
  rw [integral_abs hi] at h
  have e := pos_sub_neg hi (q i)
  have hab : ∀ j, |q j - q i| = 2 * max (q j - q i) 0 - (q j - q i) := fun j => by
    rcases le_total (q i) (q j) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  simp only [hab] at h
  rw [Finset.sum_sub_distrib, mul_sub, avg_sub, ← Finset.mul_sum] at h
  rw [rb_pos]
  linarith

/-- **The random ballot at profiles of losses proportional to distance.** -/
theorem euclid_ballot (q : N → ℝ) : F (E q) = rbMeasure q := by
  have := hP (E q)
  obtain ⟨hi, hm, hp0, hn0⟩ := euclid_facts hD hP hNH q
  refine ext_of_pos hi (rb_int q _) fun x => le_antisymm ?_ (lower hD hP hSP hNH q x)
  by_cases hr : ∀ j, q j ≤ x
  · rw [hp0 x hr]; exact pos_nonneg _ _
  by_cases hl : ∀ j, x ≤ q j
  · have e := pos_sub_neg hi x
    rw [hn0 x hl, hm] at e
    rw [rb_pos]
    simp only [fun j => max_eq_left (sub_nonneg.mpr (hl j))]
    rw [avg_sub]; linarith
  push Not at hr hl
  obtain ⟨j₁, hj₁⟩ := hr
  obtain ⟨j₂, hj₂⟩ := hl
  -- the neighbouring ideals
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (Finset.univ.filter fun j => q j ≤ x) q
    ⟨j₂, by simp [hj₂.le]⟩
  obtain ⟨b, hb, hb'⟩ := Finset.exists_min_image (Finset.univ.filter fun j => x < q j) q
    ⟨j₁, by simp [hj₁]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha' hb hb'
  have hab : 0 < q b - q a := by linarith
  set s := (x - q a) / (q b - q a)
  have hs : s * (q b - q a) = x - q a := by simp only [s]; field_simp
  have h0 : 0 ≤ s := div_nonneg (by linarith) hab.le
  have h1 : s ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hx : (1 - s) * q a + s * q b = x := by linarith
  have hc := pos_convex hi (a := q a) (b := q b) h0 h1
  rw [hx, at_ideal hD hP hSP hNH, at_ideal hD hP hSP hNH] at hc
  refine hc.trans (le_of_eq ?_)
  rw [rb_pos, rb_pos, rb_pos, mul_left_comm, mul_left_comm s, ← mul_add, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_or_gt (q j) x with h | h
  · rw [max_eq_right (by linarith [ha' j h]), max_eq_right (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith [hb' j h]),
      max_eq_left (by linarith)]; linarith

end Euclid

/-! ### All single-peaked preferences -/

lemma contour_ordConnected (R : Pref) (z : ℝ) : (R.contour z).OrdConnected := by
  refine ⟨fun u hu v hv w hw => ?_⟩
  have hu : R.pref u z := hu
  have hv : R.pref v z := hv
  change R.pref w z
  rcases le_total R.peak w with h | h
  · rcases hw.2.eq_or_lt with e | e
    · rwa [e]
    · exact R.trans _ _ _ ((R.total w v).resolve_right (R.right w v h e)) hv
  · rcases hw.1.eq_or_lt with e | e
    · rwa [← e]
    · exact R.trans _ _ _ ((R.total w u).resolve_right (R.left w u h e)) hu

lemma self_mem (R : Pref) (z : ℝ) : z ∈ R.contour z := (R.total z z).elim id id

lemma peak_mem (R : Pref) (z : ℝ) : R.peak ∈ R.contour z := by
  rcases lt_trichotomy z R.peak with h | h | h
  · exact (R.total _ _).resolve_right (R.left _ _ le_rfl h)
  · rw [← h]; exact (R.total z z).elim id id
  · exact (R.total _ _).resolve_right (R.right _ _ le_rfl h)

/-- One member with any single-peaked preference, when the rule is the random
    ballot for each ideal with loss proportional to distance in its place. -/
lemma one_member (hD : HasTents D) (hP : ∀ R, IsProbabilityMeasure (F R))
    (hSP : StrategyProof D F) {R : N → Pref} (hR : ∀ j, R j ∈ D) (i : N)
    (h : ∀ x, F (Function.update R i (euclid x)) =
      rbMeasure (Function.update (fun j => (R j).peak) i x)) :
    F R = rbMeasure fun j => (R j).peak := by
  have := hP R
  set P : N → ℝ := fun j => (R j).peak with hPdef
  set ν := rbMeasure P
  set p := (R i).peak
  -- intervals with the ideal
  have up : ∀ U : Set ℝ, U.OrdConnected → p ∈ U → F R U ≤ ν U := by
    intro U hU hpU
    refine le_of_forall_lt fun r hr => ?_
    obtain ⟨K, hKU, hK, hrK⟩ := hU.measurableSet.exists_lt_isCompact hr
    have hne : K.Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty.mp h0, measure_empty] at hrK
      exact not_lt_zero hrK
    have ha := hK.sInf_mem hne
    have hb := hK.sSup_mem hne
    set a := sInf K
    set b := sSup K
    have hKI : K ⊆ Icc a b := fun y hy => ⟨csInf_le hK.bddBelow hy, le_csSup hK.bddAbove hy⟩
    have hab : a ≤ b := (hKI ha).2
    have hIU : Icc a b ⊆ U := hU.out (hKU ha) (hKU hb)
    set m := (a + b) / 2 with hm
    have hs := hSP (Function.update R i (euclid m)) (fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hD.euclid _
      · simpa [hj] using hR j) i (R i) (hR i) b
    rw [Function.update_idem, Function.update_eq_self, Function.update_self, h,
      hm, contour_euclid hab] at hs
    refine hrK.trans_le ((measure_mono hKI).trans (hs.trans ?_))
    refine rb_le measurableSet_Icc hU.measurableSet fun j hj => ?_
    by_cases hji : j = i
    · subst hji; exact hpU
    · rw [Function.update_of_ne hji] at hj; exact hIU hj
  -- the contour sets of the preference
  have con : ∀ z, ν ((R i).contour z) ≤ F R ((R i).contour z) := fun z => by
    have hs := hSP R hR i (euclid p) (hD.euclid _) z
    rw [h] at hs
    have : Function.update P i p = P := Function.update_eq_self i P
    rwa [this] at hs
  -- half-lines with the ideal, closed at an outcome z
  have half : ∀ z, ∀ U : Set ℝ, MeasurableSet U → (R i).contour z ⊆ U →
      (U \ (R i).contour z)ᶜ.OrdConnected → ν U ≤ F R U := by
    intro z U hU hBU hJ
    have hBm := (contour_ordConnected (R i) z).measurableSet
    have hJm := hU.diff hBm
    have h1 := up _ hJ fun hh => hh.2 (peak_mem (R i) z)
    rw [prob_compl_eq_one_sub hJm, prob_compl_eq_one_sub hJm] at h1
    have h2 : ν (U \ (R i).contour z) ≤ F R (U \ (R i).contour z) :=
      (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).mp h1
    rw [← measure_sdiff_add_inter (μ := ν) U hBm, ← measure_sdiff_add_inter (μ := F R) U hBm,
      inter_eq_self_of_subset_right hBU]
    exact add_le_add h2 (con z)
  have hIic : ∀ z, p ≤ z → ν (Iic z) ≤ F R (Iic z) := fun z hz => by
    refine half z _ measurableSet_Iic (fun y hy => ?_) ?_
    · by_contra hc; exact (R i).right z y hz (not_le.mp hc) hy
    · refine IsUpperSet.ordConnected fun u v huv hu hv => hu ⟨huv.trans hv.1, fun hc => hv.2 ?_⟩
      exact (contour_ordConnected (R i) z).out hc (self_mem (R i) z) ⟨huv, hv.1⟩
  have hIci : ∀ z, z ≤ p → ν (Ici z) ≤ F R (Ici z) := fun z hz => by
    refine half z _ measurableSet_Ici (fun y hy => ?_) ?_
    · by_contra hc; exact (R i).left z y hz (not_le.mp hc) hy
    · refine IsLowerSet.ordConnected fun u v huv hu hv => hu ⟨le_trans hv.1 huv, fun hc => hv.2 ?_⟩
      exact (contour_ordConnected (R i) z).out (self_mem (R i) z) hc ⟨hv.1, huv⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rcases le_or_gt p x with hx | hx
  · exact le_antisymm (up _ ordConnected_Iic hx) (hIic x hx)
  · have hI : F R (Ioi x) = ν (Ioi x) := by
      refine le_antisymm (up _ ordConnected_Ioi hx) (le_of_forall_lt fun r hr => ?_)
      obtain ⟨K, hKU, hK, hrK⟩ := measurableSet_Ioi.exists_lt_isCompact hr
      have hne : K.Nonempty := by
        by_contra h0; rw [not_nonempty_iff_eq_empty.mp h0, measure_empty] at hrK
        exact not_lt_zero hrK
      have hxz : x < min p (sInf K) := lt_min hx (hKU (hK.sInf_mem hne))
      refine hrK.trans_le ((measure_mono fun y hy => ?_).trans
        ((hIci _ (min_le_left p (sInf K))).trans (measure_mono fun y hy => hxz.trans_le hy)))
      exact (min_le_right _ _).trans (csInf_le hK.bddBelow hy)
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi, hI]

/-- **No strategy-proof improvement on the line**, without the characterisation. -/
theorem random_ballot (hD : HasTents D) (hP : ∀ R, IsProbabilityMeasure (F R))
    (hSP : StrategyProof D F) (hNH : NoHarm D F) {R : N → Pref} (hR : ∀ j, R j ∈ D) :
    F R = rbMeasure fun j => (R j).peak := by
  have key : ∀ s : Finset N, ∀ R : N → Pref, (∀ j, R j ∈ D) →
      (∀ j, j ∉ s → R j = euclid (R j).peak) → F R = rbMeasure fun j => (R j).peak := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro R _ hE
      have : R = E fun j => (R j).peak := funext fun j => hE j (by simp)
      conv_lhs => rw [this]
      exact euclid_ballot hD hP hSP hNH _
    | insert i s his ih =>
      intro R hR hE
      refine one_member hD hP hSP hR i fun x => ?_
      rw [ih (Function.update R i (euclid x))]
      · congr 1
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      · intro j
        by_cases hj : j = i
        · subst hj; simpa using hD.euclid _
        · simpa [hj] using hR j
      · intro j hjs
        by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using hE j (by simp [hj, hjs])
  exact key Finset.univ R hR (by simp)

/-! ### The converse, and continuous preferences -/

omit [Nonempty N] in
/-- The random ballot is strategy-proof on every domain. -/
theorem rb_strategyProof (D : Set Pref) :
    StrategyProof D fun R : N → Pref => rbMeasure fun j => (R j).peak := by
  intro R _ i S _ z
  have hm := (contour_ordConnected (R i) z).measurableSet
  refine rb_le hm hm fun j hj => ?_
  by_cases hji : j = i
  · subst hji; exact peak_mem _ _
  · simpa [hji] using hj

omit [DecidableEq N] in
/-- The random ballot harms no one. -/
theorem rb_noHarm (D : Set Pref) :
    NoHarm D fun R : N → Pref => rbMeasure fun j => (R j).peak := by
  intro R _ i _
  refine ⟨rb_int _ _, le_of_eq ?_⟩
  change ∫ x, |x - (R i).peak| ∂(rbMeasure fun j => (R j).peak) = _
  rw [rbMeasure, integral_smul_measure,
    integral_finsetSum_measure fun j _ => integrable_dirac (by simp)]
  simp

/-- The preferences with a continuous utility. -/
def Cont : Set Pref := {R | ∃ u : ℝ → ℝ, Continuous u ∧ ∀ y z, R.pref y z ↔ u z ≤ u y}

lemma hasTents_cont : HasTents Cont := fun α β _ _ p =>
  ⟨fun y => -loss α β p y, by unfold loss; fun_prop, fun _ _ => neg_le_neg_iff.symm⟩

lemma hasTents_univ : HasTents univ := fun _ _ _ _ _ => mem_univ _

end CoreLine
