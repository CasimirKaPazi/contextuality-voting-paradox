/-
  *What a Leader Can Lose under Approval* (`notes/strategy/strategic-information/loss-under-approval.md`), Section 4: the
  polls that follow in Proposition 9 stay separated, for small normal errors.

  * `Sep T c r`: the poll T is led by c, r is second, and r lies below the middle between c and every other candidate.
  * `dominate`: for normal errors with a small variance, if every other candidate lies below the middle between a and b,
    then nearly all ties of a with b or with a candidate below b are with b. The density of a tie of a and y is never
    above that of a tie of a and b. Near the middle it is smaller by a factor that tends to zero, and away from the
    middle there is nearly nothing of either.
  * `one_step`: so at a separated poll, if no voter is indifferent between c and another candidate, the best replies are
    those of the leader rule: c is approved by those who prefer it to r, and every other candidate by those who prefer it
    to c.
  * `stays`: **let c be a Condorcet winner, r the candidate that loses to it by least, and let three times the share that
    prefers r to c be below 1 plus the share that prefers x to c, for every other x. Then from a separated first poll on
    c leads every poll, and from the second reply on the poll is the same**, for all small variances.

  Not here: polls at which the second lies above the middle between the first and the third. There the third ties with
  either of the two, and the replies are not those of the leader rule.
-/
module

public import Mathlib
public import Alignment.LogConcaveErrors

@[expose] public section

open Finset MeasureTheory ApprovalLoss TiesFromErrors LogConcaveErrors Filter Topology

namespace SeparatedPolls

/-! ### Normal errors -/

section Normal

variable {v : NNReal} (hv : v ≠ 0)

lemma normal_eq (v : NNReal) (t : ℝ) : normal v t = (√(2 * Real.pi * v))⁻¹ * Real.exp (-t ^ 2 / (2 * v)) := by
  simp only [normal, ProbabilityTheory.gaussianPDFReal, sub_zero]

include hv in
lemma F_le (t : ℝ) : cdf (normal v) t ≤ 1 := by
  have := cdf_le (fun t => (normal_pos hv t).le) (ProbabilityTheory.integrable_gaussianPDFReal 0 v) t
  rwa [show ∫ u, normal v u = 1 from ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv] at this

include hv in
lemma F_half {t : ℝ} (ht : 0 ≤ t) : 1 / 2 ≤ cdf (normal v) t := by
  have hi : Integrable (normal v) := ProbabilityTheory.integrable_gaussianPDFReal 0 v
  have h1 : ∫ u, normal v u = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv
  have h2 := integral_add_compl (μ := volume) (measurableSet_Iic (a := (0 : ℝ))) hi
  have h3 := integral_comp_neg_Iic 0 (normal v)
  have h4 : (fun x => normal v (-x)) = normal v := funext fun x => by rw [normal_eq, normal_eq, neg_sq]
  rw [neg_zero] at h3
  simp only [congrFun h4] at h3
  rw [Set.compl_Iic, h1] at h2
  have h5 : cdf (normal v) 0 = ∫ x in Set.Iic 0, normal v x := rfl
  have h6 := cdf_mono (fun t => (normal_pos hv t).le) hi ht
  linarith

/-- The middle of two tallies: the product of their densities is a normal density around it. -/
lemma mid_eq (hv : v ≠ 0) (a b t : ℝ) : normal v (t - a) * normal v (t - b) =
    (√(2 * Real.pi * v))⁻¹ ^ 2 * Real.exp (-(a - b) ^ 2 / (4 * v)) * Real.exp (-(1 / v) * (t - (a + b) / 2) ^ 2) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [normal_eq, normal_eq, mul_mul_mul_comm, ← Real.exp_add, ← sq, mul_assoc ((√(2 * Real.pi * v))⁻¹ ^ 2),
    ← Real.exp_add]
  congr 2
  field_simp
  ring

lemma small {c e : ℝ} (hc : 0 < c) (he : 0 < e) : ∀ᶠ v : NNReal in 𝓝[≠] 0, Real.exp (-c / v) < e := by
  have h : ∀ᶠ v : NNReal in 𝓝 0, (v : ℝ) < c * e :=
    (NNReal.continuous_coe.tendsto 0).eventually (gt_mem_nhds (by simpa using mul_pos hc he))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h, self_mem_nhdsWithin] with v h1 h2
  have hv : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 h2
  have h3 : c / v < Real.exp (c / v) := by linarith [Real.add_one_le_exp (c / v)]
  have h4 : 0 < c / v := div_pos hc hv
  rw [neg_div, Real.exp_neg]
  calc (Real.exp (c / v))⁻¹ < (c / v)⁻¹ := inv_strictAnti₀ h4 h3
    _ = v / c := inv_div _ _
    _ < e := by rw [div_lt_iff₀ hc]; linarith

end Normal

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The weights of the ties under normal errors with variance v. -/
noncomputable def P (v : NNReal) (T : X → ℝ) : X → X → ℝ := tieProb (normal v) (cdf (normal v)) T

/-- Comparing two ties of a at one level. -/
lemma compare {v : NNReal} (hv : v ≠ 0) {T : X → ℝ} {a b y : X} (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) {t ρ : ℝ}
    (h : normal v (t - T y) / cdf (normal v) (t - T y) ≤ ρ * (normal v (t - T b) / cdf (normal v) (t - T b))) :
    tieAt (normal v) (cdf (normal v)) T a y t ≤ ρ * tieAt (normal v) (cdf (normal v)) T a b t := by
  have ht := normal_ties hv T
  rw [tieAt_comm _ _ T a y, tieAt_comm _ _ T a b, tieAt_split _ _ T hyb.symm hya, tieAt_split _ _ T hyb hab.symm,
    erase_right_comm (a := y) (b := b)]
  set W := normal v (t - T a) * ∏ z ∈ ((univ.erase b).erase y).erase a, cdf (normal v) (t - T z)
  have W0 : 0 ≤ W := mul_nonneg (ht.dens _) (prod_nonneg fun z _ => (ht.dist _).le)
  have F1 := ht.dist (t - T y)
  have F2 := ht.dist (t - T b)
  have k : normal v (t - T y) * cdf (normal v) (t - T b) ≤ ρ * (normal v (t - T b) * cdf (normal v) (t - T y)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ F1 F2] at h
    linarith
  have := mul_le_mul_of_nonneg_left k W0
  linarith

/-- **The pair whose middle lies above all others.** For small normal errors nearly all ties of a with b or with a
candidate below b are with b. -/
theorem dominate {T : X → ℝ} {a b : X} (hab : a ≠ b) (hm : ∀ z, z ≠ a → z ≠ b → 2 * T z < T a + T b) {y : X}
    (hya : y ≠ a) (hyb : y ≠ b) (hy : T y < T b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ v : NNReal in 𝓝[≠] 0, P v T a y ≤ η * P v T a b := by
  set m := (T a + T b) / 2 with hmd
  obtain ⟨δ, ⟨hz, hd⟩, δ0⟩ : ∃ δ, ((∀ z, z ≠ a → z ≠ b → T z < m - δ) ∧ m + δ - T b < m - δ - T y) ∧ 0 < δ := by
    have l1 : Tendsto (fun δ : ℝ => m - δ) (𝓝[>] 0) (𝓝 m) := by
      have : Tendsto (fun δ : ℝ => m - δ) (𝓝 0) (𝓝 (m - 0)) := (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z, z ≠ a → z ≠ b → T z < m - δ := by
      refine eventually_all.2 fun z => ?_
      by_cases h : z ≠ a ∧ z ≠ b
      · filter_upwards [l1.eventually (lt_mem_nhds (by linarith [hm z h.1 h.2] : T z < m))] with δ hδ _ _ using hδ
      · exact Eventually.of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ h
    have e2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < (T b - T y) / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith))
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    exact ⟨δ, ⟨h1, by linarith⟩, h3⟩
  set e := max 0 (m + δ - T b) with he
  have e0 : 0 ≤ e := le_max_left _ _
  have se : e < m - δ - T y := max_lt (by linarith [hz y hya hyb]) hd
  set D := (m - δ - T y) ^ 2 - e ^ 2 with hD
  have D0 : 0 < D := by rw [hD]; nlinarith
  set N : ℝ := 2 ^ Fintype.card X with hN
  have N0 : 0 < N := by positivity
  filter_upwards [small (c := D / 2) (e := η / 4) (by linarith) (by linarith),
    small (c := δ ^ 2 / 2) (e := min (1 / 4) (η / (8 * N))) (by positivity) (by positivity),
    self_mem_nhdsWithin] with v s1 s2 hv
  have hv : v ≠ 0 := hv
  have v0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have ht := normal_ties hv T
  have shape := (normal_shape hv).antitone
  set f := normal v with hf
  set F := cdf (normal v) with hF
  set q := Real.exp (-(δ ^ 2 / 2) / v) with hq
  set ρ := 2 * Real.exp (-(D / 2) / v) with hρ
  have q0 : 0 < q := Real.exp_pos _
  have ρ0 : 0 < ρ := by positivity
  have q1 : q < 1 / 4 := s2.trans_le (min_le_left _ _)
  have q2 : q * (8 * N) < η := (lt_div_iff₀ (by positivity)).1 (s2.trans_le (min_le_right _ _))
  clear s2
  set K := (√(2 * Real.pi * v))⁻¹ ^ 2 * Real.exp (-(T a - T b) ^ 2 / (4 * v)) with hK
  have K0 : 0 < K := by positivity
  set g : ℝ → ℝ := fun t => Real.exp (-(1 / v) * (t - m) ^ 2) with hg
  set g' : ℝ → ℝ := fun t => Real.exp (-(1 / (2 * v)) * (t - m) ^ 2) with hg'
  have far : ∀ t, δ ≤ |t - m| → g t ≤ q * g' t := fun t h => by
    simp only [hg, hg', hq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : δ ^ 2 ≤ (t - m) ^ 2 := by rw [← sq_abs (t - m)]; exact pow_le_pow_left₀ δ0.le h 2
    have : 0 ≤ ((t - m) ^ 2 - δ ^ 2) / (2 * v) := div_nonneg (by linarith) (by positivity)
    have r : -(δ ^ 2 / 2) / v + -(1 / (2 * v)) * (t - m) ^ 2 - -(1 / v) * (t - m) ^ 2 =
        ((t - m) ^ 2 - δ ^ 2) / (2 * v) := by field_simp; ring
    exact sub_nonneg.1 (r ▸ this)
  have Beq : ∀ t, tieAt f F T a b t = K * g t * ∏ z ∈ (univ.erase a).erase b, F (t - T z) := fun t => by
    rw [tieAt, hf, mid_eq hv]
  have prod0 : ∀ t, 0 ≤ ∏ z ∈ (univ.erase a).erase b, F (t - T z) := fun t => prod_nonneg fun z _ => (ht.dist _).le
  have prod1 : ∀ t, ∏ z ∈ (univ.erase a).erase b, F (t - T z) ≤ 1 := fun t =>
    prod_le_one₀ (fun z _ => (ht.dist _).le) fun z _ => F_le hv _
  have g0 : ∀ t, 0 < g t := fun t => Real.exp_pos _
  have g0' : ∀ t, 0 < g' t := fun t => Real.exp_pos _
  have B0 : ∀ t, 0 ≤ tieAt f F T a b t := fun t => by
    rw [Beq]; exact mul_nonneg (mul_nonneg K0.le (g0 t).le) (prod0 t)
  -- the tie with y, level by level
  have up : ∀ t, tieAt f F T a y t ≤ ρ * tieAt f F T a b t + K * q * g' t := fun t => by
    have pos : 0 ≤ K * q * g' t := by have := g0' t; positivity
    rcases le_or_gt δ |t - m| with h | h
    · have c1 := compare hv hya hyb hab (t := t) (ρ := 1) (by
        rw [one_mul]; exact shape (by linarith : t - T b ≤ t - T y))
      have c2 : tieAt f F T a b t ≤ K * g t := by
        rw [Beq]; exact mul_le_of_le_one_right (mul_nonneg K0.le (g0 t).le) (prod1 t)
      have c3 := mul_le_mul_of_nonneg_left (far t h) K0.le
      have c4 := mul_nonneg ρ0.le (B0 t)
      rw [one_mul] at c1
      linarith
    · obtain ⟨h1, h2⟩ := abs_lt.1 h
      have c1 := compare hv hya hyb hab (t := t) (ρ := ρ) (by
        have a1 : f (t - T y) / F (t - T y) ≤ f (m - δ - T y) / F (m - δ - T y) := shape (by linarith)
        have a2 : f e / F e ≤ f (t - T b) / F (t - T b) :=
          shape ((by linarith : t - T b ≤ m + δ - T b).trans (le_max_right _ _))
        have a3 : f (m - δ - T y) / F (m - δ - T y) ≤ 2 * f (m - δ - T y) := by
          rw [div_le_iff₀ (ht.dist _)]
          have := F_half hv (by linarith : 0 ≤ m - δ - T y)
          have := mul_le_mul_of_nonneg_left this (ht.dens (m - δ - T y))
          linarith only [this]
        have a4 : f e ≤ f e / F e := by
          rw [le_div_iff₀ (ht.dist _)]
          exact mul_le_of_le_one_right (ht.dens _) (F_le hv _)
        have a5 : 2 * f (m - δ - T y) = ρ * f e := by
          rw [hf, normal_eq, normal_eq, hρ]
          have : Real.exp (-(m - δ - T y) ^ 2 / (2 * v)) =
              Real.exp (-(D / 2) / v) * Real.exp (-e ^ 2 / (2 * v)) := by
            rw [← Real.exp_add, hD]; congr 1; field_simp; ring
          rw [this]; ring
        exact a1.trans (a3.trans (a5.trans_le (mul_le_mul_of_nonneg_left (a4.trans a2) ρ0.le))))
      linarith
  -- the tie with b has most of the normal density around the middle
  have down : ∀ t, K * (g t - q * g' t) ≤ N * tieAt f F T a b t := fun t => by
    rcases le_or_gt (m - δ) t with h | h
    · have p : N⁻¹ ≤ ∏ z ∈ (univ.erase a).erase b, F (t - T z) := by
        calc N⁻¹ = (1 / 2) ^ Fintype.card X := by rw [hN, one_div, inv_pow]
          _ ≤ (1 / 2) ^ #((univ.erase a).erase b) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_univ _)
          _ = ∏ _z ∈ (univ.erase a).erase b, (1 / 2 : ℝ) := by rw [prod_const]
          _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun z hz' => by
            have h1 := mem_erase.1 hz'
            exact F_half hv (by linarith [hz z (mem_erase.1 h1.2).1 h1.1])
      have r := mul_le_mul_of_nonneg_left p (mul_nonneg (mul_nonneg N0.le K0.le) (g0 t).le)
      have : N * K * g t * N⁻¹ = K * g t := by field_simp
      rw [Beq]
      have s : 0 ≤ K * (q * g' t) := by have := g0' t; positivity
      linarith
    · have c := far t (by rw [abs_of_neg (by linarith)]; linarith)
      have c2 := mul_nonneg N0.le (B0 t)
      have c3 := mul_nonneg K0.le (sub_nonneg.2 c)
      linarith
  -- the integrals
  have gi : Integrable g := by
    have := (integrable_exp_neg_mul_sq (b := 1 / (v : ℝ)) (by positivity)).comp_sub_right m
    exact this
  have gi' : Integrable g' := by
    have := (integrable_exp_neg_mul_sq (b := 1 / (2 * (v : ℝ))) (by positivity)).comp_sub_right m
    exact this
  have G : ∫ t, g t = √(Real.pi * v) := by
    have h1 := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => Real.exp (-(1 / (v : ℝ)) * x ^ 2)) m
    have h2 := integral_gaussian (1 / (v : ℝ))
    rw [h2, div_div_eq_mul_div, div_one] at h1
    exact h1
  have G' : ∫ t, g' t = √(Real.pi * (2 * v)) := by
    have h1 := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => Real.exp (-(1 / (2 * (v : ℝ))) * x ^ 2)) m
    have h2 := integral_gaussian (1 / (2 * (v : ℝ)))
    rw [h2, div_div_eq_mul_div, div_one] at h1
    exact h1
  have GG : ∫ t, g' t ≤ 2 * ∫ t, g t := by
    rw [G, G']
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := mul_pos Real.pi_pos v0
    linarith
  have Gp : 0 < ∫ t, g t := by rw [G]; exact Real.sqrt_pos.2 (mul_pos Real.pi_pos v0)
  have iA := ht.int a y hya.symm
  have iB := ht.int a b hab
  have J1 := integral_mono iA ((iB.const_mul ρ).add (gi'.const_mul (K * q))) up
  have J2 := integral_mono ((gi.sub (gi'.const_mul q)).const_mul K) (iB.const_mul N) down
  have I1 : ∫ t, (ρ * tieAt f F T a b t + K * q * g' t) = ρ * (∫ t, tieAt f F T a b t) + K * q * ∫ t, g' t := by
    rw [integral_add (iB.const_mul ρ) (gi'.const_mul (K * q)), integral_const_mul, integral_const_mul]
  have I2 : ∫ t, K * (g t - q * g' t) = K * ((∫ t, g t) - q * ∫ t, g' t) := by
    rw [integral_const_mul, integral_sub gi (gi'.const_mul q), integral_const_mul]
  have I3 : ∫ t, N * tieAt f F T a b t = N * ∫ t, tieAt f F T a b t := integral_const_mul _ _
  have J1' : ∫ t, tieAt f F T a y t ≤ ρ * (∫ t, tieAt f F T a b t) + K * q * ∫ t, g' t := by
    rw [← I1]; exact J1
  have J2' : K * ((∫ t, g t) - q * ∫ t, g' t) ≤ N * ∫ t, tieAt f F T a b t := by
    rw [← I2, ← I3]; exact J2
  rw [P, tieProb, tieProb, ite_eq_right hya.symm, ite_eq_right hab]
  have B1 : 0 ≤ ∫ t, tieAt f F T a b t := integral_nonneg B0
  set IB := ∫ t, tieAt f F T a b t
  set IG := ∫ t, g t
  set IG' := ∫ t, g' t
  have c1 : q * IG' ≤ q * (2 * IG) := mul_le_mul_of_nonneg_left GG q0.le
  have c2 : q * (2 * IG) ≤ 1 / 4 * (2 * IG) := mul_le_mul_of_nonneg_right q1.le (by linarith)
  have c3 : K * (IG / 2) ≤ N * IB := (mul_le_mul_of_nonneg_left (by linarith) K0.le).trans J2'
  have c4 : K * (q * IG') ≤ K * (q * (2 * IG)) := mul_le_mul_of_nonneg_left c1 K0.le
  have c5 : 4 * q * (K * (IG / 2)) ≤ 4 * q * (N * IB) := mul_le_mul_of_nonneg_left c3 (by positivity)
  have c6 : 4 * q * N ≤ η / 2 := by linarith
  have c7 := mul_le_mul_of_nonneg_right c6 B1
  have c8 : ρ * IB ≤ η / 2 * IB := mul_le_mul_of_nonneg_right (by rw [hρ]; linarith) B1
  linarith

/-! ### Replies at a separated poll -/

/-- The poll is led by c, r is second, and r lies below the middle between c and every other candidate. -/
def Sep (T : X → ℝ) (c r : X) : Prop :=
  r ≠ c ∧ T r < T c ∧ ∀ x, x ≠ c → x ≠ r → T x < T r ∧ 2 * T r < T c + T x

lemma sum_share {Q : X → X → ℝ} {a b : X} (hQ : ∀ x y, 0 ≤ Q x y) (h0 : Q a a = 0) {η : ℝ} (hη : 0 < η)
    (h : ∀ y, y ≠ a → y ≠ b → Q a y ≤ η / Fintype.card X * Q a b) : ∑ z, Q a z ≤ (1 + η) * Q a b := by
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have k : ∀ z, Q a z ≤ (if z = b then Q a b else 0) + η / Fintype.card X * Q a b := fun z => by
    have p : 0 ≤ η / Fintype.card X * Q a b := mul_nonneg (by positivity) (hQ _ _)
    by_cases h1 : z = b
    · rw [ite_eq_left h1, h1]; linarith
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : z = a
      · rw [h2, h0]; exact p
      · exact h z h2 h1
  refine (sum_le_sum fun z _ => k z).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ b), sum_const, card_univ, nsmul_eq_mul]
  field_simp

variable {I : Type*} [Fintype I]

/-- The share that prefers x to c. -/
noncomputable def share (w : I → ℝ) (u : I → X → ℝ) (c x : X) : ℝ := ∑ i, w i * if u i c < u i x then 1 else 0

/-- The poll of the leader rule if c leads and r is second. -/
noncomputable def rest (w : I → ℝ) (u : I → X → ℝ) (c r x : X) : ℝ := if x = c then 1 - share w u c r else share w u c x

/-- A voter who is not nearly indifferent replies as under the leader rule. -/
lemma side {Q : X → X → ℝ} (hQ : ∀ x y, 0 ≤ Q x y) {u : X → ℝ} (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) {s : X → Bool}
    (hr : Reply Q u s) {x y : X} {η : ℝ} (hp : 0 < Q x y) (hs : ∑ z, Q x z ≤ (1 + η) * Q x y)
    (hg : η < |u x - u y|) : ind (s x) = if u y < u x then 1 else 0 := by
  cases h : s x
  · have := near (u := fun x => 1 - u x) (fun x => by linarith [h1 x]) (fun x => by linarith [h0 x]) hQ hp hs (by
      have e : ∀ z, Q x z * ((1 - u x) - (1 - u z)) = -(Q x z * (u x - u z)) := fun z => by ring
      simp only [e, sum_neg_distrib]; linarith [(hr x).2 h])
    rw [ite_eq_right]
    · rfl
    · intro hlt
      rw [abs_of_pos (by linarith)] at hg
      linarith
  · have := near h0 h1 hQ hp hs ((hr x).1 h)
    rw [ite_eq_left]
    · rfl
    · by_contra hlt
      rw [abs_of_nonpos (by linarith)] at hg
      linarith

variable {w : I → ℝ} {u : I → X → ℝ} {c r : X}

/-- **At a separated poll the replies are those of the leader rule**, for small normal errors. -/
theorem one_step (hw1 : ∑ i, w i = 1) (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    (hne : ∀ i x, x ≠ c → u i x ≠ u i c) {T : X → ℝ} (hT : Sep T c r) :
    ∀ᶠ v : NNReal in 𝓝[≠] 0, ∀ app : I → X → Bool, (∀ i, Reply (P v T) (u i) (app i)) → tally w app = rest w u c r := by
  obtain ⟨hrc, hlt, hT⟩ := hT
  obtain ⟨η, gap, η0⟩ : ∃ η, (∀ i x, x ≠ c → η < |u i c - u i x|) ∧ 0 < η := by
    have : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i x, x ≠ c → η < |u i c - u i x| := by
      refine eventually_all.2 fun i => eventually_all.2 fun x => ?_
      by_cases h : x = c
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hne i x h).symm)))] with η hη _ using hη
    exact (this.and self_mem_nhdsWithin).exists
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
  have η' : 0 < η / Fintype.card X := by positivity
  have below : ∀ x, x ≠ c → T x < T c := fun x hx => by
    by_cases h : x = r
    · rw [h]; exact hlt
    · exact (hT x hx h).1.trans hlt
  have d1 : ∀ᶠ v : NNReal in 𝓝[≠] 0, ∀ y, y ≠ c → y ≠ r → P v T c y ≤ η / Fintype.card X * P v T c r := by
    refine eventually_all.2 fun y => ?_
    by_cases h : y ≠ c ∧ y ≠ r
    · filter_upwards [dominate hrc.symm (fun z z1 z2 => by linarith [(hT z z1 z2).1]) h.1 h.2 (hT y h.1 h.2).1 η']
        with v hv _ _ using hv
    · exact Eventually.of_forall fun _ a b => absurd ⟨a, b⟩ h
  have d2 : ∀ᶠ v : NNReal in 𝓝[≠] 0, ∀ x, x ≠ c → ∀ y, y ≠ x → y ≠ c → P v T x y ≤ η / Fintype.card X * P v T x c := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : x = c
    · exact Eventually.of_forall fun _ h => absurd hx h
    have : ∀ᶠ v : NNReal in 𝓝[≠] 0, ∀ y, y ≠ x → y ≠ c → P v T x y ≤ η / Fintype.card X * P v T x c := by
      refine eventually_all.2 fun y => ?_
      by_cases h : y ≠ x ∧ y ≠ c
      · have mid : ∀ z, z ≠ x → z ≠ c → 2 * T z < T x + T c := fun z z1 z2 => by
          by_cases hzr : z = r
          · have := (hT x hx fun e => z1 (hzr.trans e.symm)).2
            rw [hzr]; linarith
          · have a1 := (hT z z2 hzr).1
            by_cases hxr : x = r
            · rw [hxr]; linarith
            · have := (hT x hx hxr).2
              linarith
        filter_upwards [dominate hx mid h.1 h.2 (below y h.2) η'] with v hv _ _ using hv
      · exact Eventually.of_forall fun _ a b => absurd ⟨a, b⟩ h
    filter_upwards [this] with v hv _ using hv
  filter_upwards [d1, d2, self_mem_nhdsWithin] with v e1 e2 hv app hr
  have hv : v ≠ 0 := hv
  have ht := normal_ties hv T
  have hQ : ∀ x y, 0 ≤ P v T x y := tieProb_nonneg ht
  have hp : ∀ x y, x ≠ y → 0 < P v T x y := fun x y h => tieProb_pos ht (normal_pos hv) h
  have hs : ∀ x, P v T x x = 0 := tieProb_self _ _ T
  funext x
  by_cases hx : x = c
  · subst hx
    have e : ∀ i, w i * ind (app i x) = w i - w i * if u i x < u i r then 1 else 0 := fun i => by
      rw [side hQ (h0 i) (h1 i) (hr i) (hp x r hrc.symm) (sum_share hQ (hs x) η0 e1) (gap i r hrc)]
      rcases lt_or_gt_of_ne (hne i r hrc) with h | h
      · rw [ite_eq_left h, ite_eq_right h.le.not_gt]; ring
      · rw [ite_eq_left h, ite_eq_right h.le.not_gt]; ring
    rw [tally, rest, ite_eq_left rfl, share, sum_congr rfl fun i _ => e i, sum_sub_distrib, hw1]
  · rw [tally, rest, ite_eq_right hx, share]
    refine sum_congr rfl fun i _ => ?_
    rw [side hQ (h0 i) (h1 i) (hr i) (hp x c hx) (sum_share hQ (hs x) η0 fun y y1 y2 => e2 x hx y y1 y2)
      (by rw [abs_sub_comm]; exact gap i x hx)]

omit [Fintype X] in
/-- The poll of the leader rule is separated if no candidate other than the closest rival r is far behind it. -/
lemma rest_sep (hmaj : ∀ x, x ≠ c → share w u c x < 1 / 2) (hrc : r ≠ c)
    (hr : ∀ x, x ≠ c → x ≠ r → share w u c x < share w u c r ∧ 3 * share w u c r < 1 + share w u c x) {s : X}
    (hs : s ≠ c) : Sep (rest w u c s) c r := by
  have le : share w u c s ≤ share w u c r := by
    by_cases h : s = r
    · rw [h]
    · exact (hr s hs h).1.le
  refine ⟨hrc, ?_, fun x hx hxr => ?_⟩
  · rw [rest, rest, ite_eq_right hrc, ite_eq_left rfl]
    linarith [hmaj r hrc, hmaj s hs]
  · rw [rest, rest, rest, ite_eq_right hrc, ite_eq_left rfl, ite_eq_right hx]
    obtain ⟨a, b⟩ := hr x hx hxr
    exact ⟨a, by linarith⟩

/-- **A Condorcet winner stays, at every poll that follows.** Let c be preferred to every other candidate by more than
half and nobody be indifferent between c and another. Let r be its closest rival, and let three times the share for r
against c be below 1 plus the share for any third against c. Let the first poll be separated. Then for all small
variances of the normal errors c leads every poll, whatever best replies are given, and from the second reply on the poll
is that of the leader rule. -/
theorem stays (hw1 : ∑ i, w i = 1) (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    (hne : ∀ i x, x ≠ c → u i x ≠ u i c) (hmaj : ∀ x, x ≠ c → share w u c x < 1 / 2) (hrc : r ≠ c)
    (hr : ∀ x, x ≠ c → x ≠ r → share w u c x < share w u c r ∧ 3 * share w u c r < 1 + share w u c x)
    {T₀ : X → ℝ} {s : X} (hT : Sep T₀ c s) :
    ∀ᶠ v : NNReal in 𝓝[≠] 0, ∀ (T : ℕ → X → ℝ) (app : ℕ → I → X → Bool), T 0 = T₀ →
      (∀ n i, Reply (P v (T n)) (u i) (app n i)) → (∀ n, T (n + 1) = tally w (app n)) →
      (∀ n x, x ≠ c → T n x < T n c) ∧ ∀ n, T (n + 2) = rest w u c r := by
  have S1 := rest_sep hmaj hrc hr hT.1
  have S2 := rest_sep hmaj hrc hr hrc
  filter_upwards [one_step hw1 h0 h1 hne hT, one_step hw1 h0 h1 hne S1, one_step hw1 h0 h1 hne S2]
    with v e0 e1 e2 T app t0 rep next
  have t1 : T 1 = rest w u c s := by
    rw [next 0]; exact e0 _ fun i => by have := rep 0 i; rwa [t0] at this
  have t2 : ∀ n, T (n + 2) = rest w u c r := fun n => by
    induction n with
    | zero => rw [next 1]; exact e1 _ fun i => by have := rep 1 i; rwa [t1] at this
    | succ n ih => rw [next (n + 2)]; exact e2 _ fun i => by have := rep (n + 2) i; rwa [ih] at this
  have lead : ∀ {T : X → ℝ} {r : X}, Sep T c r → ∀ x, x ≠ c → T x < T c := fun h x hx => by
    rename_i T r'
    by_cases hxr : x = r'
    · rw [hxr]; exact h.2.1
    · exact (h.2.2 x hx hxr).1.trans h.2.1
  refine ⟨fun n x hx => ?_, t2⟩
  match n with
  | 0 => rw [t0]; exact lead hT x hx
  | 1 => rw [t1]; exact lead S1 x hx
  | n + 2 => rw [t2]; exact lead S2 x hx

end SeparatedPolls
