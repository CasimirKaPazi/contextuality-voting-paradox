module

public import Mathlib
public import Alignment.PowerLotteries

@[expose] public section

/-!
# Agreement and width: the zero lottery as a safe agreement, and when the mean alone is it

*Agreement and Width* (`notes/consent/agreement-and-width.md`), Propositions 2 and 3 and the Corollary. Outcomes are the points of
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

Proposition 2, for a finitely supported zero lottery q with weights `w` on points `t` (`IsZero`):

* `zero_cond`, `zero_cond_eq`: the optimality condition `c(x) = (1/n) Σ_j u_j(x)/E_q u_j ≤ 1`
  at every x, with equality on the support.
* `centroid`: at a support point t, with `ω_j = u_j(t)/E_q u_j`, `Σ_j ω_j (t − p_j) = 0`, since
  t maximises c and the derivative along the direction of that sum is minus its squared norm.
* `rule_spec`, `rule_mean`: the rule `r(i | j) = w_i u_j(t_i)/E_q u_j` is a conditional
  distribution for each participant, a uniformly drawn participant then draws `t i` with
  probability `w i`, and the conditional mean of the ideal given `t i` is `t i`.
* `zero_mean_and_convex`: so q has the mean μ, and for every convex f its expectation of f is at
  most the average of f over the ideals, by Jensen's inequality at each support point. This is
  the direction of Strassen's theorem that the note uses; Strassen's theorem itself is not needed
  for finitely many points, since the rule is the coupling.

The Corollary:

* `tangent`, `jensen_u`: within distance s of its ideal the utility lies below its tangents (on
  a segment g'' ≤ 0, so g' is antitone, and the mean value theorem), hence Jensen's inequality
  for convex combinations of points within s of the ideal.
* `no_harm`: **Corollary.** If no two ideals are farther apart than s, a zero lottery gives every
  participant at least the endowment, by Jensen's inequality at each support point for the
  conditional distribution of the rule.

Differences from the note. Lotteries are finitely supported, as in the note's computations; the
note's zero lottery ranges over all lotteries. The note cites Hoeffding's lemma from memory; it
is in Mathlib. Not here: Proposition 1.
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

/-! ### Proposition 2: the zero lottery is a safe agreement -/

/-- A finite lottery is a zero lottery: no finite lottery has a larger sum of logarithms. -/
def IsZero (s : ℝ) (p : V → E) {m : ℕ} (w : Fin m → ℝ) (t : Fin m → E) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ (m' : ℕ) (w' : Fin m' → ℝ) (t' : Fin m' → E),
    (∀ i, 0 ≤ w' i) → ∑ i, w' i = 1 → nash s p w' t' ≤ nash s p w t

/-- The expected utility of participant j under the lottery. -/
noncomputable def eu (s : ℝ) (q : E) {m : ℕ} (w : Fin m → ℝ) (t : Fin m → E) : ℝ :=
  ∑ i, w i * u s q (t i)

omit [InnerProductSpace ℝ E] in
lemma eu_pos (s : ℝ) (q : E) {m : ℕ} {w : Fin m → ℝ} {t : Fin m → E} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) : 0 < eu s q w t := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra hc; push Not at hc
    have : ∑ i, w i ≤ 0 := sum_nonpos fun i _ => hc i
    linarith
  exact lt_of_lt_of_le (mul_pos hi (u_pos _ _ _))
    (single_le_sum (fun k _ => mul_nonneg (hw0 k) (u_pos _ _ _).le) (mem_univ i))

omit [InnerProductSpace ℝ E] in
/-- **The optimality condition** for a zero lottery: `c(x) = (1/n) Σ_j u_j(x)/E_q u_j ≤ 1` at
every outcome x. -/
theorem zero_cond [DecidableEq V] {s : ℝ} {p : V → E} {m : ℕ} {w : Fin m → ℝ} {t : Fin m → E}
    (hq : IsZero s p w t) (x : E) :
    ∑ j, u s (p j) x / eu s (p j) w t ≤ Fintype.card V := by
  obtain ⟨hw0, hw1, hmax⟩ := hq
  set a : V → ℝ := fun j => eu s (p j) w t
  have hapos : ∀ j, 0 < a j := fun j => eu_pos s (p j) hw0 hw1
  let b : V → ℝ := fun j => u s (p j) x
  have hfoc := PowerLotteries.foc a b hapos (fun ε hε => by
    have hb : ∀ j, 0 < b j := fun j => u_pos s (p j) x
    have hc : ∀ j, 0 < a j + ε * (b j - a j) := fun j => by
      have e : a j + ε * (b j - a j) = (1 - ε) * a j + ε * b j := by ring
      rw [e]
      rcases eq_or_lt_of_le hε.2 with h1 | h1
      · rw [h1]; simpa using hb j
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hapos j)) (mul_nonneg hε.1 (hb j).le)
    have hmix := hmax (m + 1) (Fin.cons ε fun i => (1 - ε) * w i) (Fin.cons x t)
      (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hε.1
        · simpa using mul_nonneg (by linarith [hε.2] : (0 : ℝ) ≤ 1 - ε) (hw0 i))
      (by rw [Fin.sum_univ_succ]; simp [← mul_sum, hw1])
    have e : nash s p (Fin.cons ε fun i => (1 - ε) * w i) (Fin.cons x t)
        = ∑ j, log (a j + ε * (b j - a j)) := by
      simp only [nash, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      refine sum_congr rfl fun j _ => ?_
      congr 1; simp only [a, b, eu, mul_assoc, ← mul_sum]; ring
    have e' : nash s p w t = ∑ j, log (a j) := rfl
    rw [e, e'] at hmix
    rw [← log_prod (fun j _ => (hc j).ne'), ← log_prod (fun j _ => (hapos j).ne')] at hmix
    exact (log_le_log_iff (prod_pos fun j _ => hc j) (prod_pos fun j _ => hapos j)).1 hmix)
  have e : ∀ j, (b j - a j) / a j = b j / a j - 1 := fun j => by field_simp [(hapos j).ne']
  simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hfoc
  linarith

omit [InnerProductSpace ℝ E] in
/-- On the support of a zero lottery the condition holds with equality. -/
theorem zero_cond_eq [DecidableEq V] {s : ℝ} {p : V → E} {m : ℕ} {w : Fin m → ℝ}
    {t : Fin m → E} (hq : IsZero s p w t) (i : Fin m) (hi : 0 < w i) :
    ∑ j, u s (p j) (t i) / eu s (p j) w t = Fintype.card V := by
  have hw0 := hq.1; have hw1 := hq.2.1
  have hE : ∀ j, 0 < eu s (p j) w t := fun j => eu_pos s (p j) hw0 hw1
  -- the average of the condition over the lottery is exactly n
  have havg : ∑ k, w k * ∑ j, u s (p j) (t k) / eu s (p j) w t = Fintype.card V := by
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ j, ∑ k, w k * (u s (p j) (t k) / eu s (p j) w t) = 1 := fun j => by
      simp only [← mul_div_assoc, ← sum_div]
      exact div_self (hE j).ne'
    simp [this]
  by_contra hne
  have hlt : ∑ j, u s (p j) (t i) / eu s (p j) w t < Fintype.card V :=
    lt_of_le_of_ne (zero_cond hq _) hne
  have : ∑ k, w k * ∑ j, u s (p j) (t k) / eu s (p j) w t < ∑ k, w k * (Fintype.card V : ℝ) :=
    sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (zero_cond hq _) (hw0 k))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left hlt hi⟩
  rw [← sum_mul, hw1, one_mul, havg] at this
  exact lt_irrefl _ this

/-- The derivative of a utility along a line. -/
lemma hasDerivAt_u (s : ℝ) (q t v : E) :
    HasDerivAt (fun τ : ℝ => u s q (t + τ • v)) (u s q t * (-(inner ℝ (t - q) v) / s ^ 2)) 0 := by
  have e : (fun τ : ℝ => u s q (t + τ • v)) = fun τ => exp (-(‖t - q‖ ^ 2 + 2 * τ * inner ℝ (t - q) v
      + τ ^ 2 * ‖v‖ ^ 2) / (2 * s ^ 2)) := by
    funext τ
    unfold u
    have : t + τ • v - q = (t - q) + τ • v := by abel
    rw [this, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring_nf
  rw [e]
  have hin : HasDerivAt (fun τ : ℝ => -(‖t - q‖ ^ 2 + 2 * τ * inner ℝ (t - q) v
      + τ ^ 2 * ‖v‖ ^ 2) / (2 * s ^ 2)) (-(inner ℝ (t - q) v) / s ^ 2) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ (t - q) v)).const_add (‖t - q‖ ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2))).neg.div_const (2 * s ^ 2)
    convert h using 1
    · funext τ; simp; ring
    · by_cases hs : s = 0
      · simp [hs]
      · field_simp; simp
  have := (Real.hasDerivAt_exp _).comp 0 hin
  convert this using 1
  · rfl
  · simp [u]

/-- **The centroid condition.** At a point of the support of a zero lottery the weights
`ω_j = u_j(t)/E_q u_j` satisfy `Σ_j ω_j (t − p_j) = 0`: the point is the mean of the ideals
weighted by ω, and `Σ_j ω_j = n`. -/
theorem centroid [DecidableEq V] {s : ℝ} (hs : 0 < s) {p : V → E} {m : ℕ} {w : Fin m → ℝ} {t : Fin m → E}
    (hq : IsZero s p w t) (i : Fin m) (hi : 0 < w i) :
    ∑ j, (u s (p j) (t i) / eu s (p j) w t) • (t i - p j) = 0 := by
  set z := ∑ j, (u s (p j) (t i) / eu s (p j) w t) • (t i - p j)
  -- along the line through t i in the direction z the condition has a maximum at t i
  let g : ℝ → ℝ := fun τ => ∑ j, u s (p j) (t i + τ • z) / eu s (p j) w t
  have hmax : IsLocalMax g 0 := Filter.Eventually.of_forall fun τ => by
    simp only [g, zero_smul, add_zero]
    rw [zero_cond_eq hq i hi]; exact zero_cond hq _
  have hd : HasDerivAt g (∑ j, u s (p j) (t i) * (-(inner ℝ (t i - p j) z) / s ^ 2)
      / eu s (p j) w t) 0 :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_u s (p j) (t i) z).div_const _
  have h0 := hmax.hasDerivAt_eq_zero hd
  have hzz : inner ℝ z z = ∑ j, (u s (p j) (t i) / eu s (p j) w t) * inner ℝ (t i - p j) z := by
    simp only [z, sum_inner, inner_smul_left, RCLike.conj_to_real]
  have : ∑ j, u s (p j) (t i) * (-(inner ℝ (t i - p j) z) / s ^ 2) / eu s (p j) w t
      = -(inner ℝ z z) / s ^ 2 := by
    rw [hzz, neg_div, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [this] at h0
  have : inner ℝ z z = 0 := by
    have hs2 : s ^ 2 ≠ 0 := by positivity
    field_simp at h0; linarith
  exact inner_self_eq_zero.1 this

/-- The rule of the proof of Proposition 2: given participant j, the point `t i` is drawn with
probability `w i u_j(t i) / E_q u_j`. -/
noncomputable def rule (s : ℝ) (p : V → E) {m : ℕ} (w : Fin m → ℝ) (t : Fin m → E) (j : V)
    (i : Fin m) : ℝ := w i * u s (p j) (t i) / eu s (p j) w t

omit [InnerProductSpace ℝ E] in
/-- **Proposition 2, the signal.** The rule is a conditional distribution for each participant,
and with a uniformly drawn participant the point drawn has the distribution q. -/
theorem rule_spec [DecidableEq V] [Nonempty V] {s : ℝ} {p : V → E} {m : ℕ} {w : Fin m → ℝ} {t : Fin m → E}
    (hq : IsZero s p w t) :
    (∀ j i, 0 ≤ rule s p w t j i) ∧ (∀ j, ∑ i, rule s p w t j i = 1) ∧
      ∀ i, (Fintype.card V : ℝ)⁻¹ * ∑ j, rule s p w t j i = w i := by
  have hw0 := hq.1; have hw1 := hq.2.1
  have hE : ∀ j, 0 < eu s (p j) w t := fun j => eu_pos s (p j) hw0 hw1
  refine ⟨fun j i => div_nonneg (mul_nonneg (hw0 i) (u_pos _ _ _).le) (hE j).le,
    fun j => ?_, fun i => ?_⟩
  · simp only [rule, ← sum_div]; exact div_self (hE j).ne'
  · rcases eq_or_lt_of_le (hw0 i) with h | h
    · simp [rule, ← h]
    · have := zero_cond_eq hq i h
      simp only [rule, mul_div_assoc, ← mul_sum, this]
      have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp

/-- **Proposition 2, the conditional mean.** Given the point `t i` drawn, the mean of the ideal of
the participant is `t i`: `Σ_j r(i|j) p_j / Σ_j r(i|j) = t i`. -/
theorem rule_mean [DecidableEq V] {s : ℝ} (hs : 0 < s) {p : V → E} {m : ℕ} {w : Fin m → ℝ}
    {t : Fin m → E} (hq : IsZero s p w t) (i : Fin m) (hi : 0 < w i) :
    ∑ j, rule s p w t j i • p j = (∑ j, rule s p w t j i) • t i := by
  have hc := centroid hs hq i hi
  have e : ∀ j, rule s p w t j i = w i * (u s (p j) (t i) / eu s (p j) w t) := fun j => by
    simp only [rule]; ring
  simp only [e, ← smul_smul, ← smul_sum, sum_smul]
  congr 1
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rw [← neg_eq_zero, ← sum_neg_distrib]
  convert hc using 2 with j
  rw [smul_sub]; abel

/-- **Proposition 2, the consequences.** A zero lottery has the mean μ, and it is less risky than
the random ballot: for every convex function f, its expectation of f is at most the average of f
over the ideals. -/
theorem zero_mean_and_convex [DecidableEq V] [Nonempty V] {s : ℝ} (hs : 0 < s) {p : V → E}
    {m : ℕ} {w : Fin m → ℝ} {t : Fin m → E} (hq : IsZero s p w t) :
    ∑ i, w i • t i = mean p ∧ ∀ f : E → ℝ, ConvexOn ℝ Set.univ f →
      ∑ i, w i * f (t i) ≤ (Fintype.card V : ℝ)⁻¹ * ∑ j, f (p j) := by
  obtain ⟨hr0, hr1, hrw⟩ := rule_spec hq
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set r := rule s p w t
  -- w i • t i = (1/n) Σ_j r j i • p j, at every i
  have hpt : ∀ i, w i • t i = n⁻¹ • ∑ j, r j i • p j := fun i => by
    rcases eq_or_lt_of_le (hq.1 i) with h | h
    · have hz : ∀ j, r j i = 0 := fun j => by simp [r, rule, ← h]
      simp [← h, hz]
    · rw [rule_mean hs hq i h, smul_smul, ← hrw i]
  refine ⟨?_, fun f hf => ?_⟩
  · simp only [hpt, ← smul_sum]
    rw [sum_comm]
    simp only [← sum_smul, hr1, one_smul, mean, n]
  · -- Jensen at each point, then exchange the sums
    have hj : ∀ i, w i * f (t i) ≤ n⁻¹ * ∑ j, r j i * f (p j) := fun i => by
      rcases eq_or_lt_of_le (hq.1 i) with h | h
      · have hz : ∀ j, r j i = 0 := fun j => by simp [r, rule, ← h]
        simp [← h, hz]
      · have hsum : ∑ j, r j i = n * w i := by rw [← hrw i]; field_simp
        have hpos : 0 < ∑ j, r j i := by rw [hsum]; positivity
        set c := ∑ j, r j i
        have hcvx := hf.map_sum_le (t := univ) (w := fun j => r j i / c) (p := p)
          (fun j _ => div_nonneg (hr0 j i) hpos.le) (by rw [← sum_div]; exact div_self hpos.ne')
          (fun j _ => Set.mem_univ _)
        have ht : ∑ j, (r j i / c) • p j = t i := by
          simp only [div_eq_inv_mul, ← smul_smul, ← smul_sum]
          rw [rule_mean hs hq i h, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [ht] at hcvx
        simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hcvx
        rw [le_div_iff₀ hpos] at hcvx
        rw [hsum] at hcvx
        have : n * (w i * f (t i)) ≤ ∑ j, r j i * f (p j) := by linarith
        rw [le_inv_mul_iff₀ hn]; exact this
    calc ∑ i, w i * f (t i) ≤ ∑ i, n⁻¹ * ∑ j, r j i * f (p j) := sum_le_sum fun i _ => hj i
      _ = n⁻¹ * ∑ j, f (p j) := by
        rw [← mul_sum, sum_comm]
        simp only [← sum_mul, hr1, one_mul]

/-! ### The corollary: no harm when the ideals are within one width -/

/-- **The tangent inequality within the width.** If t and t + v lie within s of q, the utility at
t + v is at most its tangent at t: the Gaussian is concave on the ball of radius s. -/
lemma tangent (s : ℝ) (hs : 0 < s) (q t v : E) (h0 : ‖t - q‖ ≤ s) (h1 : ‖t + v - q‖ ≤ s) :
    u s q (t + v) ≤ u s q t + u s q t * (-(inner ℝ (t - q) v) / s ^ 2) := by
  set A := ‖t - q‖ ^ 2
  set B := inner ℝ (t - q) v
  set C := ‖v‖ ^ 2
  set k := 2 * s ^ 2
  have hk : 0 < k := by positivity
  let g : ℝ → ℝ := fun τ => exp (-(A + 2 * B * τ + C * τ ^ 2) / k)
  let g1 : ℝ → ℝ := fun τ => g τ * (-(2 * B + 2 * C * τ) / k)
  have hg : ∀ τ, g τ = u s q (t + τ • v) := fun τ => by
    simp only [g, u]
    have : t + τ • v - q = (t - q) + τ • v := by abel
    rw [this, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1; simp only [A, B, C, k]; ring
  have hd1 : ∀ τ, HasDerivAt g (g1 τ) τ := fun τ => by
    have hin : HasDerivAt (fun τ : ℝ => -(A + 2 * B * τ + C * τ ^ 2) / k)
        (-(2 * B + 2 * C * τ) / k) τ := by
      have := ((((hasDerivAt_id τ).const_mul (2 * B)).const_add A).add
        (((hasDerivAt_id τ).pow 2).const_mul C)).neg.div_const k
      convert this using 1
      · funext x; simp
      · simp; ring
    exact (Real.hasDerivAt_exp _).comp τ hin
  have hd2 : ∀ τ, HasDerivAt g1 (g τ * ((2 * B + 2 * C * τ) / k) ^ 2 + g τ * (-(2 * C) / k)) τ :=
    fun τ => by
    have h2 : HasDerivAt (fun τ : ℝ => -(2 * B + 2 * C * τ) / k) (-(2 * C) / k) τ := by
      have := (((hasDerivAt_id τ).const_mul (2 * C)).const_add (2 * B)).neg.div_const k
      convert this using 1
      · funext x; simp
      · ring
    convert (hd1 τ).mul h2 using 1
    simp only [g1]; ring
  -- the point t + τ v stays within s of q
  have hball : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖t - q + τ • v‖ ≤ s := fun τ hτ => by
    have e : t - q + τ • v = (1 - τ) • (t - q) + τ • (t + v - q) := by
      rw [smul_sub, smul_sub, smul_add, sub_smul, one_smul]; abel_nf; module
    rw [e]
    calc ‖(1 - τ) • (t - q) + τ • (t + v - q)‖
        ≤ ‖(1 - τ) • (t - q)‖ + ‖τ • (t + v - q)‖ := norm_add_le _ _
      _ = (1 - τ) * ‖t - q‖ + τ * ‖t + v - q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]),
          Real.norm_of_nonneg hτ.1]
      _ ≤ (1 - τ) * s + τ * s := by
        gcongr
        · linarith [hτ.2]
        · exact hτ.1
      _ = s := by ring
  -- g'' ≤ 0 on [0, 1]
  have hneg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      g τ * ((2 * B + 2 * C * τ) / k) ^ 2 + g τ * (-(2 * C) / k) ≤ 0 := fun τ hτ => by
    have hBC : (B + C * τ) ^ 2 ≤ s ^ 2 * C := by
      have : B + C * τ = inner ℝ (t - q + τ • v) v := by
        rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp [B, C]; ring
      rw [this]
      have h := abs_real_inner_le_norm (t - q + τ • v) v
      have h' : |inner ℝ (t - q + τ • v) v| ≤ s * ‖v‖ :=
        h.trans (mul_le_mul_of_nonneg_right (hball τ hτ) (norm_nonneg _))
      rw [← sq_abs]
      calc |inner ℝ (t - q + τ • v) v| ^ 2 ≤ (s * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h' 2
        _ = s ^ 2 * C := by simp only [C]; ring
    rw [← mul_add]
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
    have e : ((2 * B + 2 * C * τ) / k) ^ 2 + -(2 * C) / k = ((B + C * τ) ^ 2 - s ^ 2 * C) / s ^ 4 := by
      simp only [k]; field_simp; ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  -- g' is antitone on [0, 1], and the mean value theorem
  have hanti : AntitoneOn g1 (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun τ _ => (hd1 τ).continuousAt.continuousWithinAt.mul (by fun_prop)) ?_ ?_
    · exact fun τ _ => (hd2 τ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [(hd2 τ).deriv]
      exact hneg τ (interior_subset hτ)
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope g g1 zero_lt_one
    (fun τ _ => (hd1 τ).continuousAt.continuousWithinAt) (fun τ _ => hd1 τ)
  have hle : g1 ξ ≤ g1 0 := hanti ⟨le_refl 0, zero_le_one⟩
    ⟨hξ.1.le, hξ.2.le⟩ hξ.1.le
  rw [sub_zero, div_one] at hξe
  have hg0 : g 0 = u s q t := by rw [hg]; simp
  have hg1 : g 1 = u s q (t + v) := by rw [hg]; simp
  have hg10 : g1 0 = u s q t * (-B / s ^ 2) := by
    simp only [g1, hg0]; congr 1; simp only [k]; field_simp; ring
  calc u s q (t + v) = g 1 := hg1.symm
    _ = g 0 + g1 ξ := by linarith
    _ ≤ g 0 + g1 0 := by linarith
    _ = u s q t + u s q t * (-B / s ^ 2) := by rw [hg0, hg10]
    _ = u s q t + u s q t * (-(inner ℝ (t - q) v) / s ^ 2) := rfl

omit [Fintype V] in
/-- **Jensen's inequality within the width.** For a convex combination of points all within s
of q, the average utility is at most the utility at the combination. -/
lemma jensen_u {s : ℝ} (hs : 0 < s) (q : E) (S : Finset V) (lam : V → ℝ) (x : V → E)
    (h0 : ∀ j ∈ S, 0 ≤ lam j) (h1 : ∑ j ∈ S, lam j = 1) (hx : ∀ j ∈ S, ‖x j - q‖ ≤ s) :
    ∑ j ∈ S, lam j * u s q (x j) ≤ u s q (∑ j ∈ S, lam j • x j) := by
  set t := ∑ j ∈ S, lam j • x j
  have ht : ‖t - q‖ ≤ s := by
    have : t - q = ∑ j ∈ S, lam j • (x j - q) := by
      simp only [smul_sub, sum_sub_distrib, t, ← sum_smul, h1, one_smul]
    rw [this]
    calc ‖∑ j ∈ S, lam j • (x j - q)‖ ≤ ∑ j ∈ S, ‖lam j • (x j - q)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ S, lam j * s := sum_le_sum fun j hj => by
          rw [norm_smul, Real.norm_of_nonneg (h0 j hj)]
          exact mul_le_mul_of_nonneg_left (hx j hj) (h0 j hj)
      _ = s := by rw [← sum_mul, h1, one_mul]
  have htan : ∀ j ∈ S, u s q (x j) ≤ u s q t + u s q t * (-(inner ℝ (t - q) (x j - t)) / s ^ 2) :=
    fun j hj => by
    have := tangent s hs q t (x j - t) ht (by simpa using hx j hj)
    simpa using this
  calc ∑ j ∈ S, lam j * u s q (x j)
      ≤ ∑ j ∈ S, lam j * (u s q t + u s q t * (-(inner ℝ (t - q) (x j - t)) / s ^ 2)) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (htan j hj) (h0 j hj)
    _ = u s q t * ∑ j ∈ S, lam j
          + (-(u s q t / s ^ 2)) * ∑ j ∈ S, lam j * inner ℝ (t - q) (x j - t) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ = u s q t := by
        have h0' : ∑ j ∈ S, lam j • (x j - t) = 0 := by
          simp only [smul_sub, sum_sub_distrib, ← sum_smul, h1, one_smul, t, sub_self]
        have ha : ∑ j ∈ S, lam j * inner ℝ (t - q) (x j - t) = 0 := by
          have := congrArg (inner ℝ (t - q)) h0'
          simpa [inner_sum, inner_smul_right] using this
        rw [h1, ha]; ring

/-- **Corollary (no harm when the ideals are within one width).** If no two ideals are farther
apart than s, a zero lottery gives every participant at least the endowment, the expected
utility under the random ballot. -/
theorem no_harm [DecidableEq V] [Nonempty V] {s : ℝ} (hs : 0 < s) {p : V → E} {m : ℕ}
    {w : Fin m → ℝ} {t : Fin m → E} (hq : IsZero s p w t) (hd : ∀ j k, ‖p j - p k‖ ≤ s) (k : V) :
    (Fintype.card V : ℝ)⁻¹ * ∑ j, u s (p k) (p j) ≤ eu s (p k) w t := by
  obtain ⟨hr0, hr1, hrw⟩ := rule_spec hq
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set r := rule s p w t
  have hj : ∀ i, n⁻¹ * ∑ j, r j i * u s (p k) (p j) ≤ w i * u s (p k) (t i) := fun i => by
    rcases eq_or_lt_of_le (hq.1 i) with h | h
    · have hz : ∀ j, r j i = 0 := fun j => by simp [r, rule, ← h]
      simp [← h, hz]
    · have hsum : ∑ j, r j i = n * w i := by rw [← hrw i]; field_simp
      have hpos : 0 < ∑ j, r j i := by rw [hsum]; positivity
      set c := ∑ j, r j i
      have hJ := jensen_u hs (p k) univ (fun j => r j i / c) p
        (fun j _ => div_nonneg (hr0 j i) hpos.le) (by rw [← sum_div]; exact div_self hpos.ne')
        (fun j _ => hd j k)
      have ht : ∑ j, (r j i / c) • p j = t i := by
        simp only [div_eq_inv_mul, ← smul_smul, ← smul_sum]
        rw [rule_mean hs hq i h, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rw [ht] at hJ
      simp only [div_mul_eq_mul_div, ← sum_div] at hJ
      rw [div_le_iff₀ hpos, hsum] at hJ
      rw [inv_mul_le_iff₀ hn]; linarith
  calc n⁻¹ * ∑ j, u s (p k) (p j) = ∑ i, n⁻¹ * ∑ j, r j i * u s (p k) (p j) := by
        rw [← mul_sum, sum_comm]
        simp only [← sum_mul, hr1, one_mul]
    _ ≤ ∑ i, w i * u s (p k) (t i) := sum_le_sum fun i _ => hj i
    _ = eu s (p k) w t := rfl

end AgreementWidth
