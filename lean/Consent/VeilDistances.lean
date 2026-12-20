/-
  The expected distances behind the veil: *CORE and the Formal Results* (`notes/consent/core-connection.md`,
  Section 3h, "Before the others' ideals are known").

  `Consent/CoreVeil.lean` takes the note's closed form `dist n p j` of the expected distance from a member of type
  p to the j-th smallest of the n ideals as a definition. Here it is proved to be that expected distance, for
  n − 1 others whose ideals are independent and uniform on [0, 1] (`expected`).

  The way is not the one of the note, which takes the order statistics of uniform points as known.

  * `rank y j` is the j-th smallest of the numbers y, as the least of the largest members of the sets of size j;
    it is at most t exactly when at least j of the numbers are (`rank_le`).
  * For t below p the j-th smallest ideal is at most t exactly when at least j of the others are below t, and for t
    above p it is larger than t exactly when fewer than j − 1 of them are. So the expected distance is an integral
    over t of such probabilities (`layer`), which are binomial (`count_mean`).
  * The mean `mean n f p` of f over the binomial distribution has the derivative n · mean (n − 1) Δf p
    (`mean_deriv`), so these integrals are the means of the positive parts of k − j and of j − 1 − k over n draws,
    divided by n. The closed form of the note is the same number (`dist_eq`).
  * `median_expected`: the proposition of the note for the expected distances themselves.
-/
module

public import Mathlib
public import Consent.CoreVeil

@[expose] public section

open Finset MeasureTheory

namespace CoreVeil

/-! ### Means over the binomial distribution -/

/-- The mean of f over the number of successes in n draws with chance p. -/
noncomputable def mean (n : ℕ) (f : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ antidiagonal n, (n.choose k.1 : ℝ) * (p ^ k.1 * (1 - p) ^ k.2 * f k.1)

lemma mean_range (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    mean n f p = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k) * f k) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n

lemma mean_succ (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    mean (n + 1) f p = p * mean n (fun k => f (k + 1)) p + (1 - p) * mean n f p := by
  unfold mean
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun a b => p ^ a * (1 - p) ^ b * f a) n, add_comm,
    mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [← Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hk).symm]; ring
  · exact sum_congr rfl fun k _ => by ring

/-- **The derivative of a binomial mean** is the mean of the differences. -/
lemma mean_deriv (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (mean (n + 1) f) (((n : ℝ) + 1) * mean n (fun k => f (k + 1) - f k) p) p := by
  have sub : ∀ (n : ℕ) (f g : ℕ → ℝ) (p : ℝ), mean n (fun k => f k - g k) p = mean n f p - mean n g p := by
    intro n f g p
    unfold mean
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  induction n generalizing f with
  | zero =>
    have e : mean (0 + 1) f = fun p => p * f 1 + (1 - p) * f 0 := by
      funext p; rw [mean_succ]; simp [mean]
    rw [e]
    refine (((hasDerivAt_id' p).mul_const (f 1)).fun_add
      (((hasDerivAt_id' p).const_sub 1).mul_const (f 0))).congr_deriv ?_
    have z : mean 0 (fun k => f (k + 1) - f k) p = f 1 - f 0 := by simp [mean]
    rw [z]; push_cast; ring
  | succ n ih =>
    have e : mean (n + 1 + 1) f =
        fun p => p * mean (n + 1) (fun k => f (k + 1)) p + (1 - p) * mean (n + 1) f p :=
      funext fun p => mean_succ _ _ _
    rw [e]
    refine (((hasDerivAt_id' p).fun_mul (ih fun k => f (k + 1))).fun_add
      (((hasDerivAt_id' p).const_sub 1).fun_mul (ih f))).congr_deriv ?_
    have s := mean_succ n (fun k => f (k + 1) - f k) p
    rw [sub (n + 1)] at s ⊢
    push_cast
    linear_combination (-((n : ℝ) + 1)) * s

lemma mean_continuous (n : ℕ) (f : ℕ → ℝ) : Continuous (mean n f) := by
  unfold mean; fun_prop

lemma mean_zero (n : ℕ) (f : ℕ → ℝ) : mean n f 0 = f 0 := by
  rw [mean_range, sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma mean_one (n : ℕ) (f : ℕ → ℝ) : mean n f 1 = f n := by
  rw [mean_range, sum_eq_single n]
  · simp
  · intro k hk hkn
    have : n - k ≠ 0 := by have := mem_range.1 hk; omega
    simp [this]
  · simp

/-! ### The closed form of the note -/

/-- The closed form as two binomial means over n draws. -/
lemma dist_eq (N : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {j : ℕ} (hj : j ≤ N + 1) :
    dist (N + 1) p j = (mean (N + 1) (fun k => max ((k : ℝ) - j) 0) p +
      mean (N + 1) (fun k => max ((j : ℝ) - 1 - k) 0) p) / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e1 : mean (N + 1) (fun k => max ((k : ℝ) - j) 0) p / ((N : ℝ) + 1) =
      ∑ b ∈ range (N + 1), wt (N + 1) p b * (p * max ((b : ℝ) + 1 - j) 0 / ((b : ℝ) + 1)) := by
    have z : ((N + 1).choose 0 : ℝ) * (p ^ 0 * (1 - p) ^ (N + 1 - 0) * max (((0 : ℕ) : ℝ) - j) 0) = 0 := by
      rw [max_eq_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]), mul_zero, mul_zero]
    rw [mean_range, sum_range_succ', z, add_zero, sum_div]
    refine sum_congr rfl fun b _ => ?_
    have c : ((N : ℝ) + 1) * N.choose b = (N + 1).choose (b + 1) * ((b : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq N b
    have d1 : (b : ℝ) + 1 ≠ 0 := by positivity
    have c' : ((N + 1).choose (b + 1) : ℝ) = ((N : ℝ) + 1) * N.choose b / ((b : ℝ) + 1) := by
      rw [eq_div_iff d1]; exact c.symm
    unfold wt
    rw [c', Nat.add_sub_add_right, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have e2 : mean (N + 1) (fun k => max ((j : ℝ) - 1 - k) 0) p / ((N : ℝ) + 1) =
      ∑ b ∈ range (N + 1), wt (N + 1) p b *
        ((1 - p) * max ((j : ℝ) - 1 - b) 0 / (((N + 1 : ℕ) : ℝ) - b)) := by
    have hj' : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hj
    rw [mean_range, sum_range_succ, max_eq_right (by push_cast; linarith), mul_zero, mul_zero, add_zero,
      sum_div]
    refine sum_congr rfl fun b hb => ?_
    have hb' : b ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hb)
    have c : (N.choose b : ℝ) * ((N : ℝ) + 1) = (N + 1).choose b * (((N + 1 : ℕ) : ℝ) - b) := by
      have := Nat.choose_mul_succ_eq N b
      rw [← Nat.cast_sub (by omega : b ≤ N + 1)]
      exact_mod_cast this
    have d2 : ((N + 1 : ℕ) : ℝ) - b ≠ 0 := by
      have : (b : ℝ) ≤ N := by exact_mod_cast hb'
      push_cast; linarith
    have c' : ((N + 1).choose b : ℝ) = N.choose b * ((N : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) - b) := by
      rw [eq_div_iff d2]; exact c.symm
    unfold wt
    rw [c', Nat.add_sub_cancel, Nat.succ_sub hb', pow_succ]
    field_simp
  rw [add_div, e1, e2, ← sum_add_distrib]
  unfold dist
  refine sum_congr rfl fun b hb => ?_
  have hb' : (b : ℝ) < N + 1 := by exact_mod_cast mem_range.1 hb
  rw [← mul_add]
  congr 1
  unfold g
  have d1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have d2 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) - b := by push_cast; linarith
  rcases le_total ((j : ℝ)) ((b : ℝ) + 1) with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (b : ℝ) + 1 - j),
      max_eq_right (by linarith : (j : ℝ) - 1 - b ≤ 0), max_eq_left]
    · simp
    · refine (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (by linarith)) d2.le).trans (div_nonneg (mul_nonneg h0 (by linarith)) d1.le)
  · rw [max_eq_right (by linarith : (b : ℝ) + 1 - j ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ (j : ℝ) - 1 - b), max_eq_right]
    · rw [mul_zero, zero_div, zero_add, sub_right_comm]
    · refine (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0
        (by linarith)) d1.le).trans (div_nonneg (mul_nonneg (by linarith) (by linarith)) d2.le)

/-! ### The j-th smallest of some numbers -/

variable {ι : Type*} [Fintype ι]

/-- The j-th smallest of the numbers y: the least of the largest members of the sets of size j. -/
noncomputable def rank (y : ι → ℝ) (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ Fintype.card ι) : ℝ :=
  ((univ : Finset ι).powersetCard j).attach.inf'
    (attach_nonempty_iff.2 (powersetCard_nonempty.2 hj)) fun T =>
      T.1.sup' (card_pos.1 (by rw [(mem_powersetCard.1 T.2).2]; exact h1)) y

lemma rank_le (y : ι → ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ Fintype.card ι) (t : ℝ) :
    rank y j h1 hj ≤ t ↔ j ≤ #{i | y i ≤ t} := by
  unfold rank
  rw [inf'_le_iff]
  constructor
  · rintro ⟨T, -, hT⟩
    rw [sup'_le_iff] at hT
    rw [← (mem_powersetCard.1 T.2).2]
    exact card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, hT i hi⟩
  · intro h
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
    exact ⟨⟨T, mem_powersetCard.2 ⟨subset_univ T, hc⟩⟩, mem_attach _ _,
      (sup'_le_iff _ _).2 fun i hi => (mem_filter.1 (hT hi)).2⟩

/-- The ideals: the member's own, p, and those of the N others. -/
def ideals {N : ℕ} (p : ℝ) (x : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.cons p x

/-- How many of the others are at most t. -/
noncomputable def count {N : ℕ} (x : Fin N → ℝ) (t : ℝ) : ℕ := #{i | x i ≤ t}

lemma count_ideals {N : ℕ} (p : ℝ) (x : Fin N → ℝ) (t : ℝ) :
    #{i | ideals p x i ≤ t} = (if p ≤ t then 1 else 0) + count x t := by
  unfold count
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp [ideals]

/-! ### The others' ideals are independent and uniform -/

/-- The uniform distribution on [0, 1]. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The distribution of the N others' ideals. -/
noncomputable def others (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => unif

instance (N : ℕ) : IsProbabilityMeasure (others N) := by unfold others; infer_instance

lemma unif_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∫ x, (if x ≤ t then (1 : ℝ) else 0) ∂unif = t := by
  have e : (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) = (Set.Iic t).indicator fun _ => 1 := by
    funext x; simp [Set.indicator_apply]
  have e2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, b.trans h1⟩
  rw [e, integral_indicator_const _ measurableSet_Iic, unif, measureReal_def,
    Measure.restrict_apply measurableSet_Iic, e2]
  simp [h0]

lemma ind_integrable (t : ℝ) : Integrable (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) unif := by
  refine (integrable_const (1 : ℝ)).mono'
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  split_ifs <;> simp

/-- **The number of others below t is binomial.** -/
lemma count_mean (N : ℕ) (f : ℕ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ x, f (count x t) ∂others N = mean N f t := by
  let a : Finset (Fin N) → Fin N → ℝ → ℝ := fun T i z =>
    if i ∈ T then (if z ≤ t then 1 else 0) else 1 - (if z ≤ t then 1 else 0)
  have ha : ∀ T i, Integrable (a T i) unif := fun T i => by
    by_cases hi : i ∈ T
    · simpa [a, hi] using ind_integrable t
    · have h := (integrable_const (μ := unif) (1 : ℝ)).sub (ind_integrable t)
      simp only [a, hi, ite_false]
      exact h
  have hint : ∀ T i, ∫ z, a T i z ∂unif = if i ∈ T then t else 1 - t := fun T i => by
    by_cases hi : i ∈ T
    · simp only [a, hi, ite_true]; exact unif_le h0 h1
    · simp only [a, hi, ite_false]
      rw [integral_sub (integrable_const _) (ind_integrable t), unif_le h0 h1]; simp
  have e : ∀ x : Fin N → ℝ, f (count x t) =
      ∑ T ∈ (univ : Finset (Fin N)).powerset, f #T * ∏ i, a T i (x i) := fun x => by
    rw [sum_eq_single ({i | x i ≤ t} : Finset (Fin N))]
    · rw [prod_eq_one, mul_one]; · rfl
      intro i _
      by_cases hi : x i ≤ t <;> simp [a, hi]
    · intro T _ hT
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ x i ≤ t) := by
        by_contra hcon
        push Not at hcon
        exact hT (ext fun i => by rw [hcon i]; simp)
      rw [prod_eq_zero (mem_univ i), mul_zero]
      by_cases h2 : i ∈ T <;> by_cases h3 : x i ≤ t <;> simp [a, h2, h3] at hi ⊢
    · intro h; exact absurd (mem_powerset.2 (subset_univ _)) h
  have hI : ∀ T : Finset (Fin N), Integrable (fun x : Fin N → ℝ => f #T * ∏ i, a T i (x i)) (others N) :=
    fun T => (Integrable.fintype_prod (ha T)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun T _ => hI T]
  have e3 : ∀ T : Finset (Fin N), ∫ x, f #T * ∏ i, a T i (x i) ∂others N =
      t ^ #T * (1 - t) ^ (N - #T) * f #T := fun T => by
    rw [integral_const_mul]
    have : ∫ x : Fin N → ℝ, ∏ i, a T i (x i) ∂others N = ∏ i, ∫ z, a T i z ∂unif :=
      integral_fintype_prod_eq_prod _
    rw [this, prod_congr rfl fun i _ => hint T i, prod_ite, prod_const, prod_const]
    have c1 : #{i | i ∈ T} = #T := by simp
    have c2 : #{i | i ∉ T} = N - #T := by
      have := card_compl T
      rw [Fintype.card_fin] at this
      rw [← this]; congr 1; ext i; simp
    rw [c1, c2]; ring
  rw [sum_congr rfl fun T _ => e3 T, mean_range,
    sum_powerset_apply_card (fun k => t ^ k * (1 - t) ^ (N - k) * f k), card_univ, Fintype.card_fin]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]

/-! ### The expected distance -/

/-- The distance of two numbers in [0, 1] as an integral over the numbers between them. -/
lemma layer {p y : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    ∫ t in (0 : ℝ)..1, (if t < p then (if y ≤ t then (1 : ℝ) else 0) else if y ≤ t then 0 else 1) = |y - p| := by
  have e : ∀ t, (if t < p then (if y ≤ t then (1 : ℝ) else 0) else if y ≤ t then 0 else 1) =
      (Set.Ico (min y p) (max y p)).indicator (fun _ => (1 : ℝ)) t := fun t => by
    rw [Set.indicator_apply]
    simp only [Set.mem_Ico, min_le_iff, lt_max_iff]
    by_cases h1 : t < p <;> by_cases h2 : y ≤ t
    · simp [h1, h2]
    · simp [h1, h2]
    · have h3 := not_lt.1 h1
      have : ¬ t < y := not_lt.2 h2
      simp [h1, h2, this]
    · have h3 := not_lt.1 h1
      have := not_le.1 h2
      simp [h1, h2, h3, this]
  simp only [e]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator_const _ measurableSet_Ico,
    measureReal_def, Measure.restrict_apply measurableSet_Ico]
  have hae : volume (Set.Ico (min y p) (max y p) ∩ Set.Ioc (0 : ℝ) 1) =
      volume (Set.Ico (min y p) (max y p)) := by
    refine measure_congr ?_
    have hz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hz] with t ht
    refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
    · exact lt_of_le_of_ne ((le_min y0 p0).trans h.1) (Ne.symm ht)
    · exact h.2.le.trans (max_le y1 p1)
  rw [hae, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 min_le_max), max_sub_min_eq_abs]
  simp [abs_sub_comm]

/-- The rank of the ideals is measurable in the others' ideals. -/
lemma rank_continuous {N : ℕ} (p : ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ Fintype.card (Fin (N + 1))) :
    Continuous fun x : Fin N → ℝ => rank (ideals p x) j h1 hj := by
  unfold rank
  refine Continuous.finset_inf'_apply _ fun T _ => Continuous.finset_sup'_apply _ fun i _ => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [ideals] using continuous_const
  · simpa [ideals] using continuous_apply i

/-- **The closed form of the note is the expected distance** from p to the j-th smallest of the ideals, the N
others' being independent and uniform on [0, 1]. -/
theorem expected (N : ℕ) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j ≤ Fintype.card (Fin (N + 1))) :
    ∫ x, |rank (ideals p x) j h1 hj - p| ∂others N = dist (N + 1) p j := by
  have hjN : j ≤ N + 1 := by simpa using hj
  have hjR : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hjN
  have h1R : (1 : ℝ) ≤ j := by exact_mod_cast h1
  let Y : (Fin N → ℝ) → ℝ := fun x => rank (ideals p x) j h1 hj
  have hYc : Continuous Y := rank_continuous p h1 hj
  let φ : (Fin N → ℝ) → ℝ → ℝ := fun x t =>
    if t < p then (if Y x ≤ t then (1 : ℝ) else 0) else if Y x ≤ t then 0 else 1
  -- almost surely the others' ideals lie in [0, 1]
  have hae : ∀ᵐ x ∂others N, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun i => ?_
    have hu : ∀ᵐ z ∂unif, z ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    exact (measurePreserving_eval (fun _ : Fin N => unif) i).quasiMeasurePreserving.ae hu
  have hY : ∀ᵐ x ∂others N, Y x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hae] with x hx
    have hi : ∀ i, ideals p x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨p0, p1⟩
      · exact hx i
    constructor
    · by_contra hn
      obtain ⟨s, hs1, hs2⟩ := exists_between (not_le.1 hn)
      have := (rank_le (ideals p x) h1 hj s).1 hs1.le
      have hz : #{i | ideals p x i ≤ s} = 0 := card_eq_zero.2
        (filter_eq_empty_iff.2 fun i _ => not_le.2 (hs2.trans_le (hi i).1))
      omega
    · refine (rank_le _ h1 hj 1).2 (hj.trans (le_of_eq ?_))
      rw [filter_true_of_mem fun i _ => (hi i).2, card_univ]
  have step1 : ∫ x, |Y x - p| ∂others N = ∫ x, (∫ t in (0 : ℝ)..1, φ x t) ∂others N := by
    refine integral_congr_ae ?_
    filter_upwards [hY] with x hx
    exact (layer p0 p1 hx.1 hx.2).symm
  have hmeas : Measurable (Function.uncurry φ) := by
    have m1 : MeasurableSet {z : (Fin N → ℝ) × ℝ | z.2 < p} :=
      measurableSet_lt measurable_snd measurable_const
    have m2 : MeasurableSet {z : (Fin N → ℝ) × ℝ | Y z.1 ≤ z.2} :=
      measurableSet_le (hYc.measurable.comp measurable_fst) measurable_snd
    exact Measurable.ite m1 (Measurable.ite m2 measurable_const measurable_const)
      (Measurable.ite m2 measurable_const measurable_const)
  have step2 : ∫ x, (∫ t in (0 : ℝ)..1, φ x t) ∂others N = ∫ t in (0 : ℝ)..1, ∫ x, φ x t ∂others N := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ((integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_))
    simp only [Function.uncurry, φ]
    split_ifs <;> simp
  -- at each t the mean is binomial
  have below : ∀ t, 0 ≤ t → t < p → ∫ x, φ x t ∂others N = mean N (fun k => if j ≤ k then 1 else 0) t :=
    fun t t0 tp => by
      rw [← count_mean N _ t0 (tp.le.trans p1)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have := rank_le (ideals p x) h1 hj t
      rw [count_ideals, ite_eq_right (not_le.2 tp), zero_add] at this
      simp only [φ, Y, tp, ite_true, this]
  have above : ∀ t, p ≤ t → t ≤ 1 → ∫ x, φ x t ∂others N = mean N (fun k => if k + 1 < j then 1 else 0) t :=
    fun t tp t1 => by
      rw [← count_mean N _ (p0.trans tp) t1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have := rank_le (ideals p x) h1 hj t
      rw [count_ideals, ite_eq_left tp, add_comm 1 (count x t)] at this
      simp only [φ, Y, not_lt.2 tp, ite_false, this]
      by_cases h : j ≤ count x t + 1
      · rw [ite_eq_left h, ite_eq_right (not_lt.2 h)]
      · rw [ite_eq_right h, ite_eq_left (not_le.1 h)]
  -- the two integrals
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have int1 : ∫ t in (0 : ℝ)..p, mean N (fun k => if j ≤ k then 1 else 0) t =
      mean (N + 1) (fun k => max ((k : ℝ) - j) 0) p / ((N : ℝ) + 1) := by
    have hD : ∀ t ∈ Set.uIcc 0 p, HasDerivAt
        (fun t => mean (N + 1) (fun k => max ((k : ℝ) - j) 0) t / ((N : ℝ) + 1))
        (mean N (fun k => if j ≤ k then 1 else 0) t) t := fun t _ => by
      convert (mean_deriv N (fun k => max ((k : ℝ) - j) 0) t).div_const ((N : ℝ) + 1) using 1
      rw [mul_div_cancel_left₀ _ hN]
      congr 1
      funext k
      by_cases h : j ≤ k
      · have : (j : ℝ) ≤ k := by exact_mod_cast h
        rw [ite_eq_left h, max_eq_left (by push_cast; linarith), max_eq_left (by linarith)]
        push_cast; ring
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast not_le.1 h
        rw [ite_eq_right h, max_eq_right (by push_cast; linarith), max_eq_right (by linarith), sub_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      ((mean_continuous _ _).intervalIntegrable _ _), mean_zero]
    rw [max_eq_right (by push_cast; linarith), zero_div, sub_zero]
  have int2 : ∫ t in p..(1 : ℝ), mean N (fun k => if k + 1 < j then 1 else 0) t =
      mean (N + 1) (fun k => max ((j : ℝ) - 1 - k) 0) p / ((N : ℝ) + 1) := by
    have hD : ∀ t ∈ Set.uIcc p 1, HasDerivAt
        (fun t => -(mean (N + 1) (fun k => max ((j : ℝ) - 1 - k) 0) t / ((N : ℝ) + 1)))
        (mean N (fun k => if k + 1 < j then 1 else 0) t) t := fun t _ => by
      convert ((mean_deriv N (fun k => max ((j : ℝ) - 1 - k) 0) t).div_const ((N : ℝ) + 1)).fun_neg using 1
      rw [mul_div_cancel_left₀ _ hN]
      unfold mean
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      dsimp only
      by_cases h : k.1 + 1 < j
      · have : (k.1 : ℝ) + 1 + 1 ≤ j := by exact_mod_cast h
        rw [ite_eq_left h, max_eq_left (by push_cast; linarith), max_eq_left (by linarith)]
        push_cast; ring
      · have : (j : ℝ) ≤ k.1 + 1 := by exact_mod_cast not_lt.1 h
        rw [ite_eq_right h, max_eq_right (by push_cast; linarith), max_eq_right (by linarith)]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      ((mean_continuous _ _).intervalIntegrable _ _), mean_one]
    rw [max_eq_right (by push_cast; linarith)]; ring
  change ∫ x, |Y x - p| ∂others N = _
  rw [step1, step2, dist_eq N p0 p1 hjN, add_div, ← int1, ← int2]
  have c1 : ∫ t in (0 : ℝ)..p, ∫ x, φ x t ∂others N =
      ∫ t in (0 : ℝ)..p, mean N (fun k => if j ≤ k then 1 else 0) t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hz : ∀ᵐ t : ℝ, t ≠ p := by simp [ae_iff]
    filter_upwards [hz] with t ht hmem
    rw [Set.uIoc_of_le p0] at hmem
    exact below t hmem.1.le (lt_of_le_of_ne hmem.2 ht)
  have c2 : ∫ t in p..(1 : ℝ), ∫ x, φ x t ∂others N =
      ∫ t in p..(1 : ℝ), mean N (fun k => if k + 1 < j then 1 else 0) t := by
    refine intervalIntegral.integral_congr fun t hmem => ?_
    rw [Set.uIcc_of_le p1] at hmem
    exact above t hmem.1 hmem.2
  rw [← c1, ← c2, intervalIntegral.integral_add_adjacent_intervals]
  all_goals
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (hmeas.stronglyMeasurable.integral_prod_left (μ := others N)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    refine (norm_integral_le_of_norm_le_const (μ := others N) (C := 1)
      (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
    simp only [φ]
    split_ifs <;> simp

/-- The expected distance from p to the j-th smallest of the ideals, for 1 ≤ j ≤ N + 1. -/
noncomputable def away (N : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ Fintype.card (Fin (N + 1)) then ∫ x, |rank (ideals p x) j h.1 h.2 - p| ∂others N else 0

lemma away_eq (N : ℕ) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) {j : ℕ} (hj : j ∈ Icc 1 (N + 1)) :
    away N p j = dist (N + 1) p j := by
  have h : 1 ≤ j ∧ j ≤ Fintype.card (Fin (N + 1)) := by simpa using hj
  unfold away
  rw [dite_eq_left h]
  exact expected N p0 p1 h.1 h.2

/-- **The median behind a veil**, for the expected distances themselves: with 2k others whose ideals are
independent and uniform, a member of every type expects at most the distance to the median that they expect to an
ideal drawn evenly, with equality exactly for the two types at the ends. -/
theorem median_expected {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    away (2 * k) p (k + 1) ≤ (∑ j ∈ Icc 1 (2 * k + 1), away (2 * k) p j) / ((2 * k + 1 : ℕ) : ℝ) ∧
      (away (2 * k) p (k + 1) = (∑ j ∈ Icc 1 (2 * k + 1), away (2 * k) p j) / ((2 * k + 1 : ℕ) : ℝ) ↔
        p = 0 ∨ p = 1) := by
  have e : ((k + 1 : ℕ) : ℝ) = mid (2 * k + 1) := by unfold mid; push_cast; ring
  rw [sum_congr rfl fun j hj => away_eq (2 * k) p0 p1 hj,
    away_eq (2 * k) p0 p1 (mem_Icc.2 ⟨by omega, by omega⟩), e]
  exact median_veil hk p0 p1

end CoreVeil
