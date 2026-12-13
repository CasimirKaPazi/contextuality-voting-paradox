/-
  The theorem "no strategy-proof improvement on the line" of *CORE and the
  Formal Results* (`notes/consent/core-connection.md`, Section 3h), with the
  characterisation of Ehlers, Peters and Storcken as a hypothesis.

  Setting. Members `N`, finitely many, report ideals p : N → ℝ (the rules
  characterised depend on the ideals only). A rule F gives each profile a
  probability measure on the line. The characterisation (Theorem 4.1 of Ehlers,
  Peters and Storcken, with their Proposition 5.2 for unanimity) says that a
  strategy-proof unanimous rule is a fixed-probabilistic-ballots rule
  (`FixedBallots`): for every coalition L there is a monotone function D_L, and
  the probability of an outcome at most x is D_L(x), with L the members whose
  ideal is at most x (`below`). The note's proof derives unanimity from no harm
  first; here the characterisation is the hypothesis.

  * `NoHarm F`: at every profile every member with loss proportional to the
    distance from their ideal weakly prefers F to the random ballot (the
    expected distance is finite and at most the random ballot's).
  * `two_point`: at the profile with the ideals of L at a and the others at
    b > a, the outcome lies in [a, b] and has mean a + (b − a)(1 − |L|/n): no
    harm to the members at the two edges.
  * `integral_ballot`: so ∫ₐᵇ (1 − D_L) = (b − a)(1 − |L|/n) for all a < b
    (the layer-cake formula for the mean), and since D_L is monotone it is the
    constant |L|/n (`const_of_integral`). Right-continuity, which the note
    uses, is not needed.
  * `random_ballot`: so the probability of an outcome at most x is the share
    of the members whose ideal is at most x, and F is the random ballot
    (`random_ballot_measure`).
-/

module

public import Mathlib

@[expose] public section

open MeasureTheory Set

namespace CoreRandomBallot

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The members whose ideal is at most x. -/
noncomputable def below (p : N → ℝ) (x : ℝ) : Finset N := Finset.univ.filter fun i => p i ≤ x

/-- The share of a coalition. -/
noncomputable def share (L : Finset N) : ℝ := (L.card : ℝ) / Fintype.card N

/-- **No harm.** Every member with loss proportional to distance weakly prefers
    the rule to the random ballot. -/
def NoHarm (F : (N → ℝ) → Measure ℝ) : Prop :=
  ∀ p i, Integrable (fun x => |x - p i|) (F p) ∧
    ∫ x, |x - p i| ∂(F p) ≤ (Fintype.card N : ℝ)⁻¹ * ∑ j, |p j - p i|

/-- **Fixed probabilistic ballots** (the form given by Ehlers, Peters and
    Storcken): monotone D_L, and the probability of an outcome at most x is
    D_L(x) with L the members whose ideal is at most x. -/
def FixedBallots (F : (N → ℝ) → Measure ℝ) (D : Finset N → ℝ → ℝ) : Prop :=
  (∀ L, Monotone (D L)) ∧ ∀ p x, (F p).real (Iic x) = D (below p x) x

/-! ### A point mass from a zero expected distance -/

lemma null_of_integral_abs {μ : Measure ℝ} {b : ℝ} (hint : Integrable (fun x => |x - b|) μ)
    (h : ∫ x, |x - b| ∂μ ≤ 0) : μ {x | x ≠ b} = 0 := by
  have h0 : ∫ x, |x - b| ∂μ = 0 := le_antisymm h (integral_nonneg fun x => abs_nonneg _)
  have := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (x - b)) hint).mp h0
  rw [Filter.EventuallyEq, ae_iff] at this
  convert this using 2
  ext x; simp [sub_eq_zero]

variable [Nonempty N]

omit [DecidableEq N] in
lemma card_pos : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos

omit [DecidableEq N] in
/-- At a unanimous profile the outcome is the common ideal. -/
lemma unanimous {F : (N → ℝ) → Measure ℝ} (hNH : NoHarm F) (b : ℝ) :
    F (fun _ => b) {x | x ≠ b} = 0 := by
  obtain ⟨i⟩ := ‹Nonempty N›
  obtain ⟨hint, h⟩ := hNH (fun _ => b) i
  exact null_of_integral_abs hint (by simpa using h)

omit [DecidableEq N] in
lemma ballot_empty {F : (N → ℝ) → Measure ℝ} {D : Finset N → ℝ → ℝ} (hFB : FixedBallots F D)
    (hNH : NoHarm F) (x : ℝ) : D ∅ x = 0 := by
  have hb : below (fun _ : N => x + 1) x = ∅ := by
    ext i
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_le]
    linarith
  rw [← hb, ← hFB.2]
  have : F (fun _ => x + 1) (Iic x) = 0 :=
    measure_mono_null (fun y hy => by
      show y ≠ x + 1
      rw [mem_Iic] at hy
      intro e; linarith) (unanimous hNH (x + 1))
  simp [Measure.real, this]

omit [DecidableEq N] in
lemma ballot_univ {F : (N → ℝ) → Measure ℝ} {D : Finset N → ℝ → ℝ} (hFB : FixedBallots F D)
    (hNH : NoHarm F) (hP : ∀ p, IsProbabilityMeasure (F p)) (x : ℝ) : D Finset.univ x = 1 := by
  have hb : below (fun _ : N => x) x = Finset.univ := by
    ext i; simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
  rw [← hb, ← hFB.2]
  have hc : F (fun _ => x) (Iic x)ᶜ = 0 :=
    measure_mono_null (fun y hy => by
      simp only [mem_compl_iff, mem_Iic, not_le] at hy
      exact ne_of_gt hy) (unanimous hNH x)
  have := measureReal_compl (μ := F fun _ => x) (s := Iic x) measurableSet_Iic
  rw [Measure.real, hc, ENNReal.toReal_zero, probReal_univ] at this
  linarith

/-! ### Two points -/

/-- The profile with the ideals of L at a and the others at b. -/
noncomputable def prof (L : Finset N) (a b : ℝ) : N → ℝ := fun i => if i ∈ L then a else b

omit [Nonempty N] in
lemma sum_prof (L : Finset N) {a b : ℝ} (f : ℝ → ℝ) :
    ∑ j, f (prof L a b j) = L.card * f a + (Fintype.card N - L.card) * f b := by
  simp only [prof, apply_ite f]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, nsmul_eq_mul, nsmul_eq_mul]
  have : (Finset.univ.filter fun j => j ∉ L).card = Fintype.card N - L.card := by
    rw [show (Finset.univ.filter fun j => j ∉ L) = Lᶜ by ext; simp, Finset.card_compl]
  rw [this, Nat.cast_sub (Finset.card_le_univ L)]

/-- **Two points.** With the ideals of a nonempty proper coalition L at a and
    the others at b > a, no harm to the members at the two edges puts the
    outcome in [a, b] and its mean at a + (b − a)(1 − |L|/n). -/
lemma two_point {F : (N → ℝ) → Measure ℝ} (hP : ∀ p, IsProbabilityMeasure (F p))
    (hNH : NoHarm F) {L : Finset N} (hL : L.Nonempty) (hLu : L ≠ Finset.univ) {a b : ℝ}
    (hab : a < b) :
    F (prof L a b) {x | x < a ∨ b < x} = 0 ∧
      ∫ x, (x - a) ∂(F (prof L a b)) = (1 - share L) * (b - a) := by
  set μ := F (prof L a b)
  have := hP (prof L a b)
  obtain ⟨i, hi⟩ := hL
  obtain ⟨j, hj⟩ : ∃ j, j ∉ L := by
    by_contra h; push Not at h; exact hLu (Finset.eq_univ_iff_forall.mpr h)
  have hpi : prof L a b i = a := by simp [prof, hi]
  have hpj : prof L a b j = b := by simp [prof, hj]
  obtain ⟨hinta, ha⟩ := hNH (prof L a b) i
  obtain ⟨hintb, hb⟩ := hNH (prof L a b) j
  rw [hpi] at hinta ha
  rw [hpj] at hintb hb
  have hn := card_pos (N := N)
  have hsa : (Fintype.card N : ℝ)⁻¹ * ∑ k, |prof L a b k - a| = (1 - share L) * (b - a) := by
    rw [sum_prof L (fun y => |y - a|), sub_self, abs_zero, mul_zero, zero_add,
      abs_of_pos (by linarith : (0 : ℝ) < b - a), share]
    field_simp
  have hsb : (Fintype.card N : ℝ)⁻¹ * ∑ k, |prof L a b k - b| = share L * (b - a) := by
    rw [sum_prof L (fun y => |y - b|), sub_self, abs_zero, mul_zero, add_zero,
      abs_of_neg (by linarith : a - b < 0), share]
    field_simp; ring
  rw [hsa] at ha
  rw [hsb] at hb
  -- the two edge members together
  set g : ℝ → ℝ := fun x => |x - a| + |x - b| - (b - a)
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]
    have := abs_sub_abs_le_abs_sub (x - a) (x - b)
    have := abs_sub_comm x b
    rw [show x - a - (x - b) = b - a by ring, abs_of_pos (by linarith : (0 : ℝ) < b - a)] at *
    linarith [abs_nonneg (x - a), abs_nonneg (x - b), le_abs_self (x - a), le_abs_self (b - x),
      neg_abs_le (x - a)]
  have hgint : Integrable g μ :=
    (hinta.add hintb : Integrable (fun x => |x - a| + |x - b|) μ).sub (integrable_const (b - a))
  have hgi : ∫ x, g x ∂μ = 0 := by
    have hs : Integrable (fun x => |x - a| + |x - b|) μ := hinta.add hintb
    have : ∫ x, g x ∂μ = ∫ x, |x - a| ∂μ + ∫ x, |x - b| ∂μ - (b - a) := by
      have h1 := integral_sub hs (integrable_const (μ := μ) (b - a))
      have h2 := integral_add hinta hintb
      simp only [integral_const, probReal_univ, one_smul] at h1
      simp only [g]
      rw [h1, h2]
    refine le_antisymm ?_ (integral_nonneg hg0)
    rw [this]; nlinarith
  have hgae := (integral_eq_zero_iff_of_nonneg hg0 hgint).mp hgi
  have hout : μ {x | x < a ∨ b < x} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hgae)
    simp only [mem_ofPred_eq, Pi.zero_apply, g] at hx ⊢
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith : x - a < 0), abs_of_neg (by linarith : x - b < 0)]; intro e; linarith
    · rw [abs_of_pos (by linarith : 0 < x - a), abs_of_pos (by linarith : 0 < x - b)]; intro e; linarith
  refine ⟨hout, ?_⟩
  -- on [a, b] the distances are x − a and b − x
  have hin : ∀ᵐ x ∂μ, a ≤ x ∧ x ≤ b := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hout
    simp only [mem_ofPred_eq, not_and_or, not_le] at hx ⊢
    exact hx
  have e1 : ∫ x, |x - a| ∂μ = ∫ x, (x - a) ∂μ :=
    integral_congr_ae (hin.mono fun x hx => abs_of_nonneg (by linarith [hx.1]))
  have e2 : ∫ x, |x - b| ∂μ = ∫ x, (b - x) ∂μ :=
    integral_congr_ae (hin.mono fun x hx => by
      show |x - b| = b - x
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hx.2]))
  have hxint : Integrable (fun x => x - a) μ := by
    refine hinta.congr (hin.mono fun x hx => ?_)
    exact abs_of_nonneg (by linarith [hx.1])
  have hsum : ∫ x, (x - a) ∂μ + ∫ x, (b - x) ∂μ = b - a := by
    have hbint : Integrable (fun x => b - x) μ := by
      have : (fun x => b - x) = fun x => (b - a) - (x - a) := by funext x; ring
      rw [this]; exact (integrable_const _).sub hxint
    rw [← integral_add hxint hbint]
    simp only [show ∀ x, x - a + (b - x) = b - a from fun x => by ring, integral_const,
      probReal_univ, one_smul]
  rw [e1] at ha
  rw [e2] at hb
  nlinarith

/-! ### The ballots are forced -/

/-- The mean through the layer-cake formula. -/
lemma integral_ballot {F : (N → ℝ) → Measure ℝ} {D : Finset N → ℝ → ℝ}
    (hP : ∀ p, IsProbabilityMeasure (F p)) (hFB : FixedBallots F D) (hNH : NoHarm F)
    {L : Finset N} (hL : L.Nonempty) (hLu : L ≠ Finset.univ) {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (D L x - share L) = 0 := by
  set μ := F (prof L a b)
  have := hP (prof L a b)
  obtain ⟨hout, hmean⟩ := two_point hP hNH hL hLu hab
  have hin : ∀ᵐ x ∂μ, a ≤ x ∧ x ≤ b := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hout
    simp only [mem_ofPred_eq, not_and_or, not_le] at hx ⊢
    exact hx
  -- the integrability of x − a, from no harm
  obtain ⟨i, hi⟩ := hL
  have hpi : prof L a b i = a := by simp [prof, hi]
  have hinta := (hNH (prof L a b) i).1
  rw [hpi] at hinta
  have hxint : Integrable (fun x => x - a) μ :=
    hinta.congr (hin.mono fun x hx => abs_of_nonneg (by linarith [hx.1]))
  have hlc := hxint.integral_eq_integral_meas_lt (hin.mono fun x hx => by
    simp only [Pi.zero_apply]; linarith [hx.1])
  -- beyond b − a the tail is empty; before it, it is 1 − D_L
  have htail : ∫ t in Ioi 0, μ.real {x | t < x - a} =
      ∫ t in Ioo 0 (b - a), (1 - D L (a + t)) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      fun t ht => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hset : {x | t < x - a} = (Iic (a + t))ᶜ := by
        ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_Iic, not_le]; constructor <;> intro h <;> linarith
      rw [hset, measureReal_compl measurableSet_Iic, probReal_univ, hFB.2]
      congr 2
      ext k
      unfold below prof
      rw [Finset.mem_filter]
      by_cases hk : k ∈ L
      · simp only [hk, ite_true, Finset.mem_univ, true_and, iff_true]
        linarith [ht.1]
      · simp only [hk, ite_false, Finset.mem_univ, true_and, iff_false, not_le]
        linarith [ht.2]
    · simp only [mem_sdiff, mem_Ioi, mem_Ioo, not_and_or, not_lt] at ht
      have hbt : b - a ≤ t := by rcases ht.2 with h | h <;> [linarith; exact h]
      have : μ {x | t < x - a} = 0 :=
        measure_mono_null (fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; right; linarith) hout
      simp [Measure.real, this]
  have hint : ∫ t in Ioo 0 (b - a), (1 - D L (a + t)) = ∫ x in a..b, (1 - D L x) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun x => 1 - D L x) a]
    simp
  have hDint : IntervalIntegrable (D L) volume a b := (hFB.1 L).intervalIntegrable
  have h1 : ∫ x in a..b, (1 - D L x) = (1 - share L) * (b - a) := by
    rw [← hint, ← htail, ← hlc, hmean]
  rw [intervalIntegral.integral_sub hDint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hDint, intervalIntegral.integral_const,
    smul_eq_mul] at h1
  linarith

/-- A monotone function whose integral over every interval is that of a
    constant c is the constant c. -/
lemma const_of_integral {D : ℝ → ℝ} (hD : Monotone D) {c : ℝ}
    (h : ∀ a b, a < b → ∫ x in a..b, (D x - c) = 0) (x₀ : ℝ) : D x₀ = c := by
  have hint : ∀ a b, IntervalIntegrable (fun x => D x - c) volume a b := fun a b =>
    (hD.intervalIntegrable).sub intervalIntegrable_const
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := intervalIntegral.integral_mono_on (by linarith : x₀ - 1 ≤ x₀) (hint _ _)
      (intervalIntegrable_const (c := D x₀ - c)) fun x hx => by linarith [hD hx.2]
    rw [h _ _ (by linarith), intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith
  · have := intervalIntegral.integral_mono_on (by linarith : x₀ ≤ x₀ + 1)
      (intervalIntegrable_const (c := D x₀ - c)) (hint _ _) fun x hx => by linarith [hD hx.1]
    rw [h _ _ (by linarith), intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith

/-- **The ballots are forced**: D_L is the constant share of L. -/
lemma ballot_eq {F : (N → ℝ) → Measure ℝ} {D : Finset N → ℝ → ℝ}
    (hP : ∀ p, IsProbabilityMeasure (F p)) (hFB : FixedBallots F D) (hNH : NoHarm F)
    (L : Finset N) (x : ℝ) : D L x = share L := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rw [ballot_empty hFB hNH, share, Finset.card_empty, Nat.cast_zero, zero_div]
  by_cases hLu : L = Finset.univ
  · subst hLu
    rw [ballot_univ hFB hNH hP, share, Finset.card_univ, div_self card_pos.ne']
  exact const_of_integral (hFB.1 L) (fun a b hab => integral_ballot hP hFB hNH hL hLu hab) x

/-- **No strategy-proof improvement on the line.** A rule with fixed
    probabilistic ballots that harms no one gives an outcome at most x the
    probability of the share of the members whose ideal is at most x. -/
theorem random_ballot {F : (N → ℝ) → Measure ℝ} {D : Finset N → ℝ → ℝ}
    (hP : ∀ p, IsProbabilityMeasure (F p)) (hFB : FixedBallots F D) (hNH : NoHarm F)
    (p : N → ℝ) (x : ℝ) : (F p).real (Iic x) = share (below p x) := by
  rw [hFB.2, ballot_eq hP hFB hNH]

/-- The random ballot: each member's ideal with probability 1/n. -/
noncomputable def rbMeasure (p : N → ℝ) : Measure ℝ :=
  ((Fintype.card N : ENNReal))⁻¹ • ∑ j, Measure.dirac (p j)

/-- **F is the random ballot.** -/
theorem random_ballot_measure {F : (N → ℝ) → Measure ℝ} {D : Finset N → ℝ → ℝ}
    (hP : ∀ p, IsProbabilityMeasure (F p)) (hFB : FixedBallots F D) (hNH : NoHarm F)
    (p : N → ℝ) : F p = rbMeasure p := by
  have := hP p
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have h := random_ballot hP hFB hNH p x
  have hrb : rbMeasure p (Iic x) = ((below p x).card : ENNReal) / Fintype.card N := by
    simp only [rbMeasure, smul_apply, smul_eq_mul]
    rw [ENNReal.div_eq_inv_mul]
    congr 1
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [Measure.dirac_apply' _ measurableSet_Iic]
    rw [Finset.sum_indicator_eq_sum_filter, below]
    simp
  rw [hrb]
  rw [Measure.real, share] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (F p) (Iic x)), h,
    ENNReal.ofReal_div_of_pos card_pos]
  simp

end CoreRandomBallot
