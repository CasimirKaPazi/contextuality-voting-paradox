module

public import Mathlib
public import PowerLotteries

@[expose] public section

/-!
# Agreement and width: when the mean alone is the zero lottery

*Agreement and Width* (`notes/agreement-and-width.md`), Proposition 3. Outcomes are the points of
a real inner product space, participant j has the ideal `p j` and all have the width `s`, with the
utility `u s (p j) x = exp(−‖x − p_j‖²/(2s²))`. The zero lottery maximises the sum of the
logarithms of the expected utilities; here lotteries are finitely supported, given by weights `w`
on points `t` (`nash`), and `MeanIsZero` says that the mean of the ideals is such a maximum.

* `meanIsZero_iff`: the optimality condition, `Σ_j u_j(x)/u_j(μ) ≤ n` for every x. Necessity by
  the first-order condition along the segment to x (`PowerLotteries.foc`), sufficiency by
  `log y ≤ y − 1`.
* `prop3`: **Proposition 3.** The mean is a zero lottery exactly when
  `(1/n) Σ_j exp(y · (p_j − μ)) ≤ exp(s² ‖y‖²/2)` for every y (`ratio_eq` is the substitution
  `y = (x − μ)/s²`).
* `cov_le`: then `y · C y ≤ s² ‖y‖²`, C the covariance of the ideals, by the inequality at `t y`
  as `t → 0` with third-order bounds on the exponential.
* `meanIsZero_of_diam`: if no two ideals are farther apart than `2s`, the mean is a zero lottery,
  by Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) for
  the uniform draw of a participant.

Differences from the note. Lotteries are finitely supported, as in the note's computations; the
note's zero lottery ranges over all lotteries. The note cites Hoeffding's lemma from memory; it
is in Mathlib. Not here: Propositions 1 and 2 and the corollary of Section 2.
-/

open Finset Real

namespace AgreementWidth

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The utility of a participant with ideal `q` and width `s`. -/
noncomputable def u (s : ℝ) (q x : E) : ℝ := exp (-‖x - q‖ ^ 2 / (2 * s ^ 2))

/-- The mean of the ideals. -/
noncomputable def mean (p : V → E) : E := (Fintype.card V : ℝ)⁻¹ • ∑ j, p j

/-- The sum of the logarithms of the expected utilities of the finite lottery with weights `w`
on the points `t`. -/
noncomputable def nash (s : ℝ) (p : V → E) {m : ℕ} (w : Fin m → ℝ) (t : Fin m → E) : ℝ :=
  ∑ j, log (∑ i, w i * u s (p j) (t i))

/-- The mean is a zero lottery: no finite lottery has a larger sum of logarithms. -/
def MeanIsZero (s : ℝ) (p : V → E) : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (t : Fin m → E), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    nash s p w t ≤ ∑ j, log (u s (p j) (mean p))

omit [InnerProductSpace ℝ E] in
lemma u_pos (s : ℝ) (q x : E) : 0 < u s q x := exp_pos _

/-- The optimality condition: the mean is a zero lottery exactly when
`Σ_j u_j(x)/u_j(μ) ≤ n` for every outcome x. -/
theorem meanIsZero_iff [DecidableEq V] (s : ℝ) (p : V → E) :
    MeanIsZero s p ↔ ∀ x, ∑ j, u s (p j) x / u s (p j) (mean p) ≤ Fintype.card V := by
  set a : V → ℝ := fun j => u s (p j) (mean p) with ha
  have hapos : ∀ j, 0 < a j := fun j => u_pos _ _ _
  constructor
  · intro h x
    let b : V → ℝ := fun j => u s (p j) x
    have hfoc := PowerLotteries.foc a b hapos (fun ε hε => by
      have hc : ∀ j, 0 < a j + ε * (b j - a j) := fun j => by
        have hb : 0 < b j := u_pos s (p j) x
        have e : a j + ε * (b j - a j) = (1 - ε) * a j + ε * b j := by ring
        rw [e]
        rcases eq_or_lt_of_le hε.2 with h1 | h1
        · rw [h1]; simpa using hb
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hapos j))
            (mul_nonneg hε.1 hb.le)
      have hmix := h 2 ![1 - ε, ε] ![mean p, x]
        (fun i => by fin_cases i <;> simp [hε.1, hε.2])
        (by simp)
      have e : nash s p ![1 - ε, ε] ![mean p, x] = ∑ j, log (a j + ε * (b j - a j)) := by
        simp only [nash, Fin.sum_univ_two]
        refine sum_congr rfl fun j _ => ?_
        congr 1; simp [a, b]; ring
      rw [e] at hmix
      rw [← log_prod (fun j _ => (hc j).ne'), ← log_prod (fun j _ => (hapos j).ne')] at hmix
      exact (log_le_log_iff (prod_pos fun j _ => hc j) (prod_pos fun j _ => hapos j)).1 hmix)
    have e : ∀ j, (b j - a j) / a j = b j / a j - 1 := fun j => by
      field_simp [(hapos j).ne']
    simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hfoc
    linarith
  · intro h m w t hw0 hw1
    -- log y ≤ y − 1, summed
    have hE : ∀ j, 0 < ∑ i, w i * u s (p j) (t i) := fun j => by
      obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
        by_contra hc; push Not at hc
        have : ∑ i, w i ≤ 0 := sum_nonpos fun i _ => hc i
        linarith
      exact lt_of_lt_of_le (mul_pos hi (u_pos _ _ _))
        (single_le_sum (fun k _ => mul_nonneg (hw0 k) (u_pos _ _ _).le) (mem_univ i))
    have hstep : ∀ j, log (∑ i, w i * u s (p j) (t i)) - log (a j)
        ≤ (∑ i, w i * u s (p j) (t i)) / a j - 1 := fun j => by
      rw [← log_div (hE j).ne' (hapos j).ne']
      exact log_le_sub_one_of_pos (div_pos (hE j) (hapos j))
    have hswap : ∑ j, (∑ i, w i * u s (p j) (t i)) / a j
        = ∑ i, w i * ∑ j, u s (p j) (t i) / a j := by
      simp only [sum_div, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hbound : ∑ i, w i * ∑ j, u s (p j) (t i) / a j ≤ Fintype.card V := by
      calc ∑ i, w i * ∑ j, u s (p j) (t i) / a j ≤ ∑ i, w i * (Fintype.card V : ℝ) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (t i)) (hw0 i)
        _ = Fintype.card V := by rw [← sum_mul, hw1, one_mul]
    have := sum_le_sum fun j (_ : j ∈ univ) => hstep j
    rw [sum_sub_distrib, sum_sub_distrib, hswap, sum_const, card_univ, nsmul_eq_mul, mul_one]
      at this
    unfold nash
    linarith

/-- The ratio of utilities in terms of `y = (x − μ)/s²`. -/
lemma ratio_eq (s : ℝ) (hs : 0 < s) (q μ y : E) :
    u s q (μ + (s ^ 2) • y) / u s q μ = exp (inner ℝ y (q - μ) - s ^ 2 * ‖y‖ ^ 2 / 2) := by
  unfold u
  rw [← exp_sub]
  congr 1
  have h1 : μ + s ^ 2 • y - q = s ^ 2 • y - (q - μ) := by abel
  have h2 : μ - q = -(q - μ) := by abel
  rw [h1, h2, norm_neg, norm_sub_sq_real, norm_smul, inner_smul_left]
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hs, RCLike.conj_to_real]
  field_simp
  ring

/-- **Proposition 3 (when the mean alone is the zero lottery).** The mean of the ideals is a zero
lottery exactly when `(1/n) Σ_j exp(y · (p_j − μ)) ≤ exp(s² ‖y‖² / 2)` for every vector y, that
is, when the ideals are sub-Gaussian with variance proxy s². -/
theorem prop3 [DecidableEq V] [Nonempty V] {s : ℝ} (hs : 0 < s) (p : V → E) :
    MeanIsZero s p ↔ ∀ y : E, (Fintype.card V : ℝ)⁻¹ * ∑ j, exp (inner ℝ y (p j - mean p))
      ≤ exp (s ^ 2 * ‖y‖ ^ 2 / 2) := by
  rw [meanIsZero_iff]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have key : ∀ y : E, ∑ j, u s (p j) (mean p + (s ^ 2) • y) / u s (p j) (mean p)
      = (∑ j, exp (inner ℝ y (p j - mean p))) * exp (-(s ^ 2 * ‖y‖ ^ 2 / 2)) := fun y => by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [ratio_eq s hs, sub_eq_add_neg, exp_add]
  have hiff : ∀ y : E, ∑ j, u s (p j) (mean p + (s ^ 2) • y) / u s (p j) (mean p)
      ≤ Fintype.card V ↔ (Fintype.card V : ℝ)⁻¹ * ∑ j, exp (inner ℝ y (p j - mean p))
        ≤ exp (s ^ 2 * ‖y‖ ^ 2 / 2) := fun y => by
    rw [key, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), inv_mul_le_iff₀ hn, mul_comm]
  constructor
  · intro h y; exact (hiff y).1 (h _)
  · intro h x
    have hx : x = mean p + (s ^ 2) • ((s ^ 2)⁻¹ • (x - mean p)) := by
      rw [smul_smul, mul_inv_cancel₀ hs2.ne', one_smul]; abel
    rw [hx]
    exact (hiff _).2 (h _)

open MeasureTheory ProbabilityTheory in
/-- **Proposition 3, the last statement**, from Hoeffding's lemma
(`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`): if no two ideals are
farther apart than `2s`, the mean is a zero lottery. -/
theorem meanIsZero_of_diam [DecidableEq V] [Nonempty V] {s : ℝ} (hs : 0 < s) (p : V → E)
    (hd : ∀ j k, ‖p j - p k‖ ≤ 2 * s) : MeanIsZero s p := by
  rw [prop3 hs]
  intro y
  let _ : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  set n := Fintype.card V with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  let ν : Measure V := ((n : ENNReal)⁻¹) • Measure.count
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hn0.ne') (ENNReal.natCast_ne_top _)⟩
  have hint : ∀ f : V → ℝ, ∫ j, f j ∂ν = (n : ℝ)⁻¹ * ∑ j, f j := fun f => by
    rw [integral_smul_measure, integral_fintype (Integrable.of_finite)]
    simp [Measure.real, smul_eq_mul, ENNReal.toReal_inv]
  set X : V → ℝ := fun j => inner ℝ y (p j - mean p)
  -- the range of X
  obtain ⟨j₁, -, hj₁⟩ := exists_max_image univ X univ_nonempty
  obtain ⟨j₂, -, hj₂⟩ := exists_min_image univ X univ_nonempty
  have hrange : X j₁ - X j₂ ≤ 2 * s * ‖y‖ := by
    have : X j₁ - X j₂ = inner ℝ y (p j₁ - p j₂) := by
      simp only [X, ← inner_sub_right]; congr 1; abel
    rw [this]
    calc inner ℝ y (p j₁ - p j₂) ≤ ‖y‖ * ‖p j₁ - p j₂‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (2 * s) := mul_le_mul_of_nonneg_left (hd _ _) (norm_nonneg _)
      _ = 2 * s * ‖y‖ := by ring
  have hmean : ∫ j, X j ∂ν = 0 := by
    rw [hint]
    have hsum0 : ∑ j, (p j - mean p) = 0 := by
      rw [sum_sub_distrib, sum_const, card_univ, mean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hn0.ne' : (Fintype.card V : ℝ) ≠ 0), one_smul, sub_self]
    have : ∑ j, X j = inner ℝ y (∑ j, (p j - mean p)) := by simp only [X, inner_sum]
    rw [this, hsum0, inner_zero_right, mul_zero]
  have hH := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := ν) (X := X) (a := X j₂)
    (b := X j₁) (Measurable.of_discrete).aemeasurable
    (ae_of_all _ fun j => ⟨hj₂ j (mem_univ j), hj₁ j (mem_univ j)⟩) hmean
  have hmgf := hH.mgf_le 1
  rw [mgf, hint] at hmgf
  simp only [one_mul] at hmgf
  refine hmgf.trans (exp_le_exp.2 ?_)
  have hab : 0 ≤ X j₁ - X j₂ := sub_nonneg.2 (hj₁ j₂ (mem_univ _))
  have hnn : ((‖X j₁ - X j₂‖₊ / 2) ^ 2 : NNReal) = ((X j₁ - X j₂) / 2) ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg hab]
  rw [hnn]
  have h1 : (X j₁ - X j₂) / 2 ≤ s * ‖y‖ := by linarith
  have h0 : 0 ≤ (X j₁ - X j₂) / 2 := by linarith
  have := pow_le_pow_left₀ h0 h1 2
  nlinarith [this]

lemma sum_sub_mean (p : V → E) [Nonempty V] : ∑ j, (p j - mean p) = 0 := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, mean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ hn0, one_smul, sub_self]

lemma exp_lower {x : ℝ} (hx : |x| ≤ 1) : 1 + x + x ^ 2 / 2 - |x| ^ 3 ≤ exp x := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
  norm_num at h
  have := (abs_le.1 h).1
  nlinarith [pow_nonneg (abs_nonneg x) 3]

lemma exp_upper {a : ℝ} (ha : |a| ≤ 1) : exp a ≤ 1 + a + a ^ 2 := by
  have h := Real.exp_bound ha (n := 2) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
  norm_num at h
  have := (abs_le.1 h).2
  nlinarith [sq_abs a, sq_nonneg a]

/-- **Proposition 3, the covariance.** If the mean is a zero lottery, then
`y · C y ≤ s² ‖y‖²` for every y, C being the covariance of the ideals: s² is at least the largest
eigenvalue of C. From the sub-Gaussian inequality at `t y` as `t → 0`. -/
theorem cov_le [DecidableEq V] [Nonempty V] {s : ℝ} (hs : 0 < s) (p : V → E) (h : MeanIsZero s p)
    (z : E) : (Fintype.card V : ℝ)⁻¹ * ∑ j, (inner ℝ z (p j - mean p)) ^ 2 ≤ s ^ 2 * ‖z‖ ^ 2 := by
  have hc := (prop3 hs p).1 h
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set d : V → ℝ := fun j => inner ℝ z (p j - mean p) with hd
  have hd0 : ∑ j, d j = 0 := by simp only [d, ← inner_sum, sum_sub_mean, inner_zero_right]
  set c := s ^ 2 * ‖z‖ ^ 2
  set v := n⁻¹ * ∑ j, d j ^ 2
  set K := n⁻¹ * ∑ j, |d j| ^ 3
  -- the inequality at t z, for small t > 0
  have key : ∀ t : ℝ, 0 < t → (∀ j, |t * d j| ≤ 1) → |c * t ^ 2 / 2| ≤ 1 →
      v / 2 ≤ c / 2 + t * K + t ^ 2 * (c ^ 2 / 4) := by
    intro t ht hj ha
    have h1 := hc (t • z)
    have hin : ∀ j, inner ℝ (t • z) (p j - mean p) = t * d j := fun j => by
      simp [d, inner_smul_left]
    simp only [hin] at h1
    have hnorm : s ^ 2 * ‖t • z‖ ^ 2 / 2 = c * t ^ 2 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; simp only [c]; ring
    rw [hnorm] at h1
    have hlow : n⁻¹ * ∑ j, (1 + t * d j + (t * d j) ^ 2 / 2 - |t * d j| ^ 3)
        ≤ n⁻¹ * ∑ j, exp (t * d j) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => exp_lower (hj j)) (by positivity)
    have hup := exp_upper ha
    have hexp : n⁻¹ * ∑ j, (1 + t * d j + (t * d j) ^ 2 / 2 - |t * d j| ^ 3)
        = 1 + t ^ 2 * (v / 2) - t ^ 3 * K := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
        ← mul_sum, hd0, mul_zero, add_zero, abs_mul, mul_pow, ← sum_div, v, K]
      rw [← hn, pow_abs, abs_of_pos (pow_pos ht 3)]
      field_simp
    rw [hexp] at hlow
    have : t ^ 2 * (v / 2) ≤ t ^ 2 * (c / 2 + t * K + t ^ 2 * (c ^ 2 / 4)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  -- let t tend to 0 from above
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), v / 2 ≤ c / 2 + t * K + t ^ 2 * (c ^ 2 / 4) := by
    have hcont1 : ∀ j, ∀ᶠ t in nhds (0 : ℝ), |t * d j| ≤ 1 := fun j => by
      have : Filter.Tendsto (fun t : ℝ => |t * d j|) (nhds 0) (nhds 0) := by
        have hct : Continuous fun t : ℝ => |t * d j| := by fun_prop
        simpa using hct.tendsto 0
      exact this.eventually (ge_mem_nhds one_pos)
    have hcont2 : ∀ᶠ t in nhds (0 : ℝ), |c * t ^ 2 / 2| ≤ 1 := by
      have : Filter.Tendsto (fun t : ℝ => |c * t ^ 2 / 2|) (nhds 0) (nhds 0) := by
        have hct : Continuous fun t : ℝ => |c * t ^ 2 / 2| := by fun_prop
        simpa using hct.tendsto 0
      exact this.eventually (ge_mem_nhds one_pos)
    have hall := Filter.eventually_all.2 hcont1
    filter_upwards [nhdsWithin_le_nhds hall, nhdsWithin_le_nhds hcont2, self_mem_nhdsWithin]
      with t h1 h2 h3
    exact key t h3 h1 h2
  have hlim : Filter.Tendsto (fun t : ℝ => c / 2 + t * K + t ^ 2 * (c ^ 2 / 4))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c / 2)) := by
    have hct : Continuous fun t : ℝ => c / 2 + t * K + t ^ 2 * (c ^ 2 / 4) := by fun_prop
    simpa using (hct.tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim hev
  linarith

end AgreementWidth
