/-
  One question read twice, with the operators: *What Amplitudes Hold* (`notes/loops/what-amplitudes-hold.md`,
  Section 3, Proposition 2).

  The space is a real inner product space of any dimension. Complex and quaternionic spaces are of this kind,
  with the real part of their product, and their operators are real linear, so the upper bounds hold for
  them too. An effect E is an operator with 0 ≤ ⟨Ex, x⟩ ≤ ⟨x, x⟩. One joint measurement reads it twice:
  four positive operators that add up to E and 1 − E for each reading (`Twice`).

  * `differ_le_effect`: for every effect the two readings differ with chance at most 4⟨E(1 − E)ψ, ψ⟩. Write
    ψ = (1 − E)ψ + Eψ; for the positive form D of "yes, then no" the value at a sum is at most twice the sum
    of the values, and D is below E at the first part and below 1 − E at the second.
  * `differ_le_sharpness`: for a question of sharpness η, E = (1 + ηA)/2 with A² = 1, this is 1 − η².
  * `differ_attained`: in a state that gives the answers of A equal chances, 1 − η² is reached.
  * `commuting_differ_le`, `commuting_attained`: if the effects commute with E, the readings differ with
    chance at most 1 − η, and this is reached in every state.
-/
module

public import Mathlib

@[expose] public section

open RealInnerProductSpace

namespace UnsharpOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A positive form. -/
def Pos (D : H →ₗ[ℝ] H) : Prop := ∀ x, 0 ≤ ⟪D x, x⟫

/-- One joint measurement that reads the effect E twice. The operators are for yes-yes, yes-no, no-yes, no-no. -/
structure Twice (E yy yn ny nn : H →ₗ[ℝ] H) : Prop where
  pos : Pos yy ∧ Pos yn ∧ Pos ny ∧ Pos nn
  first_yes : yy + yn = E
  first_no : ny + nn = 1 - E
  second_yes : yy + ny = E
  second_no : yn + nn = 1 - E

/-- The chance, in the state ψ, that the readings differ. -/
noncomputable def differ (yn ny : H →ₗ[ℝ] H) (ψ : H) : ℝ := ⟪yn ψ, ψ⟫ + ⟪ny ψ, ψ⟫

variable {E yy yn ny nn : H →ₗ[ℝ] H}

/-- The effect of "yes, then no" is that of "no, then yes", and it is below E and below 1 − E. -/
lemma Twice.same (h : Twice E yy yn ny nn) : ny = yn ∧ (∀ x, ⟪yn x, x⟫ ≤ ⟪E x, x⟫) ∧
    ∀ x, ⟪yn x, x⟫ ≤ ⟪(1 - E) x, x⟫ := by
  refine ⟨add_left_cancel (h.second_yes.trans h.first_yes.symm), fun x => ?_, fun x => ?_⟩
  · rw [← h.first_yes, LinearMap.add_apply, inner_add_left]
    linarith [h.pos.1 x]
  · rw [← h.second_no, LinearMap.add_apply, inner_add_left]
    linarith [h.pos.2.2.2 x]

/-- A positive form at a sum is at most twice the sum of its values. -/
lemma Pos.add_le {D : H →ₗ[ℝ] H} (hD : Pos D) (x y : H) :
    ⟪D (x + y), x + y⟫ ≤ 2 * ⟪D x, x⟫ + 2 * ⟪D y, y⟫ := by
  have h := hD (x - y)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    at h ⊢
  linarith

/-- **The bound for every effect**: the readings differ with chance at most 4⟨E(1 − E)ψ, ψ⟩. -/
theorem differ_le_effect (h : Twice E yy yn ny nn) (ψ : H) :
    differ yn ny ψ ≤ 4 * ⟪E (ψ - E ψ), ψ⟫ := by
  obtain ⟨e, h1, h2⟩ := h.same
  have h3 := h.pos.2.1.add_le (ψ - E ψ) (E ψ)
  have h4 := h1 (ψ - E ψ)
  have h5 := h2 (E ψ)
  have h6 : (1 - E) (E ψ) = E (ψ - E ψ) := by simp
  rw [h6] at h5
  have h7 : ⟪E (ψ - E ψ), ψ - E ψ⟫ + ⟪E (ψ - E ψ), E ψ⟫ = ⟪E (ψ - E ψ), ψ⟫ := by
    rw [← inner_add_right, sub_add_cancel]
  rw [sub_add_cancel] at h3
  unfold differ
  rw [e]
  linarith

/-! ### Questions of sharpness η -/

/-- The effect of a question of sharpness η: the answer of A with chance η, and a fair coin otherwise. -/
noncomputable def sharp (η : ℝ) (A : H →ₗ[ℝ] H) : H →ₗ[ℝ] H := (1 / 2 : ℝ) • (1 + η • A)

lemma sharp_apply (η : ℝ) (A : H →ₗ[ℝ] H) (x : H) :
    sharp η A x = (1 / 2 : ℝ) • x + (η / 2) • A x := by
  simp only [sharp, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, smul_add,
    smul_smul]
  congr 2
  ring

lemma one_sub_sharp (η : ℝ) (A : H →ₗ[ℝ] H) : 1 - sharp η A = sharp (-η) A := by
  ext x
  rw [LinearMap.sub_apply, one_apply_eq_self, sharp_apply, sharp_apply]
  module

variable {η : ℝ} {A : H →ₗ[ℝ] H}

/-- **Proposition 2 (a), the bound.** -/
theorem differ_le_sharpness (hA : ∀ x, A (A x) = x) (h : Twice (sharp η A) yy yn ny nn) {ψ : H}
    (hψ : ‖ψ‖ = 1) : differ yn ny ψ ≤ 1 - η ^ 2 := by
  refine (differ_le_effect h ψ).trans_eq ?_
  have e : sharp η A (ψ - sharp η A ψ) = ((1 - η ^ 2) / 4) • ψ := by
    simp only [sharp_apply, map_sub, map_add, map_smul, hA]
    module
  rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, hψ]
  ring

/-- The two parts of a vector under A, and what they carry of the form. -/
lemma parts (hA : ∀ x, A (A x) = x) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (x y : H) :
    ⟪x, y⟫ = ⟪(1 / 2 : ℝ) • (x + A x), (1 / 2 : ℝ) • (y + A y)⟫ +
      ⟪(1 / 2 : ℝ) • (x - A x), (1 / 2 : ℝ) • (y - A y)⟫ := by
  have h1 : ⟪A x, A y⟫ = ⟪x, y⟫ := by rw [hs, hA]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, h1]
  ring

lemma sharp_parts (hA : ∀ x, A (A x) = x) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (η : ℝ) (x : H) :
    ⟪sharp η A x, x⟫ = ((1 + η) * ‖(1 / 2 : ℝ) • (x + A x)‖ ^ 2 +
      (1 - η) * ‖(1 / 2 : ℝ) • (x - A x)‖ ^ 2) / 2 := by
  have h1 : ⟪A x, A x⟫ = ⟪x, x⟫ := by rw [hs, hA]
  have h2 : ⟪x, A x⟫ = ⟪A x, x⟫ := real_inner_comm _ _
  rw [sharp_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, h1, h2]
  ring

/-- A multiple of the projection on ψ. -/
noncomputable def ray (c : ℝ) (ψ : H) : H →ₗ[ℝ] H :=
  c • (LinearMap.toSpanSingleton ℝ H ψ ∘ₗ (innerₛₗ ℝ ψ))

lemma ray_form (c : ℝ) (ψ x : H) : ⟪ray c ψ x, x⟫ = c * ⟪ψ, x⟫ ^ 2 := by
  simp only [ray, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    innerₛₗ_apply_apply, real_inner_smul_left]
  ring

/-- If ψ gives the answers of A equal chances, the multiple (1 − η²)/2 of its projection is below the effect. -/
lemma ray_le (hA : ∀ x, A (A x) = x) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {ψ : H} (hψ : ‖ψ‖ = 1)
    (h0 : ⟪A ψ, ψ⟫ = 0) (h1 : -1 ≤ η) (h2 : η ≤ 1) (x : H) :
    ⟪ray ((1 - η ^ 2) / 2) ψ x, x⟫ ≤ ⟪sharp η A x, x⟫ := by
  rw [ray_form, sharp_parts hA hs, parts hA hs ψ x]
  set a := (1 / 2 : ℝ) • (ψ + A ψ) with ha
  set b := (1 / 2 : ℝ) • (ψ - A ψ) with hb
  set u := (1 / 2 : ℝ) • (x + A x)
  set v := (1 / 2 : ℝ) • (x - A x)
  have hAA : ⟪A ψ, A ψ⟫ = 1 := by rw [hs, hA, real_inner_self_eq_norm_sq, hψ]; norm_num
  have hpp : ⟪ψ, ψ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hψ]; norm_num
  have h0' : ⟪ψ, A ψ⟫ = 0 := by rw [real_inner_comm]; exact h0
  have na : ‖a‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, ha]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hAA,
      hpp, h0, h0']
    norm_num
  have nb : ‖b‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, hb]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, hAA,
      hpp, h0, h0']
    norm_num
  have cs : ∀ y z : H, ‖y‖ ^ 2 = 1 / 2 → 2 * ⟪y, z⟫ ^ 2 ≤ ‖z‖ ^ 2 := fun y z hy => by
    have h := abs_real_inner_le_norm y z
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, hy] at h'
    linarith
  have p1 := mul_le_mul_of_nonneg_left (cs a u na) (show 0 ≤ 1 + η by linarith)
  have p2 := mul_le_mul_of_nonneg_left (cs b v nb) (show 0 ≤ 1 - η by linarith)
  nlinarith [sq_nonneg ((1 + η) * ⟪a, u⟫ - (1 - η) * ⟪b, v⟫)]

/-- A positive form below E and below 1 − E is the "yes, then no" of a joint measurement. -/
lemma twice_of {D : H →ₗ[ℝ] H} (h0 : Pos D) (h1 : ∀ x, ⟪D x, x⟫ ≤ ⟪E x, x⟫)
    (h2 : ∀ x, ⟪D x, x⟫ ≤ ⟪(1 - E) x, x⟫) : Twice E (E - D) D D (1 - E - D) where
  pos := ⟨fun x => by rw [LinearMap.sub_apply, inner_sub_left]; linarith [h1 x], h0, h0,
    fun x => by rw [LinearMap.sub_apply, inner_sub_left]; linarith [h2 x]⟩
  first_yes := by abel
  first_no := by abel
  second_yes := by abel
  second_no := by abel

/-- **Proposition 2 (a), reached**: in a state ψ that gives the answers of A equal chances there is a joint
measurement whose readings differ with chance 1 − η². -/
theorem differ_attained (hA : ∀ x, A (A x) = x) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {ψ : H}
    (hψ : ‖ψ‖ = 1) (h0 : ⟪A ψ, ψ⟫ = 0) (h1 : -1 ≤ η) (h2 : η ≤ 1) :
    ∃ yy yn ny nn : H →ₗ[ℝ] H, Twice (sharp η A) yy yn ny nn ∧ differ yn ny ψ = 1 - η ^ 2 := by
  have hc : 0 ≤ (1 - η ^ 2) / 2 := by nlinarith
  refine ⟨_, _, _, _, twice_of (D := ray ((1 - η ^ 2) / 2) ψ)
    (fun x => by rw [ray_form]; positivity) (ray_le hA hs hψ h0 h1 h2) (fun x => ?_), ?_⟩
  · have h := ray_le (η := -η) hA hs hψ h0 (by linarith) (by linarith) x
    rw [neg_sq] at h
    rw [one_sub_sharp]; exact h
  · unfold differ
    rw [ray_form, real_inner_self_eq_norm_sq, hψ]
    ring

/-- **Proposition 2 (b), the bound**: if "yes, then no" commutes with the effect, the readings differ with
chance at most 1 − η. -/
theorem commuting_differ_le (hA : ∀ x, A (A x) = x) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h0 : 0 ≤ η)
    (h : Twice (sharp η A) yy yn ny nn) (hc : ∀ x, yn (sharp η A x) = sharp η A (yn x)) {ψ : H}
    (hψ : ‖ψ‖ = 1) : differ yn ny ψ ≤ 1 - η := by
  obtain ⟨e, h1, h2⟩ := h.same
  unfold differ
  rw [e]
  rcases h0.eq_or_lt with rfl | hη
  · have := h1 ψ
    rw [sharp_apply, zero_div, zero_smul, add_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hψ] at this
    linarith
  have hc' : ∀ x, yn (A x) = A (yn x) := fun x => by
    have := hc x
    rw [sharp_apply, sharp_apply, map_add, map_smul, map_smul, add_right_inj] at this
    exact smul_right_injective H (by positivity : η / 2 ≠ 0) this
  set a := (1 / 2 : ℝ) • (ψ + A ψ) with ha
  set b := (1 / 2 : ℝ) • (ψ - A ψ) with hb
  have Aa : A a = a := by rw [ha, map_smul, map_add, hA, add_comm]
  have Ab : A b = -b := by rw [hb, map_smul, map_sub, hA, ← smul_neg, neg_sub]
  have hab : a + b = ψ := by rw [ha, hb]; module
  have c1 : ⟪yn a, b⟫ = 0 := by
    have : ⟪yn a, b⟫ = -⟪yn a, b⟫ := by
      conv_lhs => rw [← Aa, hc', hs, Ab, inner_neg_right]
    linarith
  have c2 : ⟪yn b, a⟫ = 0 := by
    have : ⟪yn b, a⟫ = -⟪yn b, a⟫ := by
      conv_lhs => rw [← Aa, ← hs, ← hc', Ab, map_neg, inner_neg_left]
    linarith
  have d1 := h2 a
  have d2 := h1 b
  rw [one_sub_sharp, sharp_apply, Aa, ← add_smul, real_inner_smul_left] at d1
  rw [sharp_apply, Ab, smul_neg, ← sub_eq_add_neg, ← sub_smul, real_inner_smul_left] at d2
  have hn : ⟪a, a⟫ + ⟪b, b⟫ = 1 := by
    have := parts hA hs ψ ψ
    rw [real_inner_self_eq_norm_sq, hψ] at this
    rw [ha, hb, ← this]; norm_num
  have : ⟪yn ψ, ψ⟫ = ⟪yn a, a⟫ + ⟪yn b, b⟫ := by
    rw [← hab, map_add, inner_add_left, inner_add_right, inner_add_right, c1, c2]; ring
  rw [this]
  linear_combination 2 * d1 + 2 * d2 + (1 - η) * hn

/-- **Proposition 2 (b), reached** in every state, by a multiple of the identity. -/
theorem commuting_attained (hA : ∀ x, A (A x) = x) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ∃ yy yn ny nn : H →ₗ[ℝ] H, Twice (sharp η A) yy yn ny nn ∧
      (∀ x, yn (sharp η A x) = sharp η A (yn x)) ∧ differ yn ny ψ = 1 - η := by
  have form : ∀ x : H, ⟪(((1 - η) / 2) • (1 : H →ₗ[ℝ] H)) x, x⟫ = (1 - η) / 2 * ‖x‖ ^ 2 := fun x => by
    rw [LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have low : ∀ ζ : ℝ, (1 - η ≤ 1 + ζ) → (1 - η ≤ 1 - ζ) → ∀ x : H,
      ⟪(((1 - η) / 2) • (1 : H →ₗ[ℝ] H)) x, x⟫ ≤ ⟪sharp ζ A x, x⟫ := fun ζ hz hz' x => by
    have hn := parts hA hs x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hn
    rw [form, sharp_parts hA hs, hn]
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖(1 / 2 : ℝ) • (x + A x)‖),
      mul_le_mul_of_nonneg_right hz' (sq_nonneg ‖(1 / 2 : ℝ) • (x - A x)‖)]
  refine ⟨_, _, _, _, twice_of (D := ((1 - η) / 2) • (1 : H →ₗ[ℝ] H))
    (fun x => by rw [form]; exact mul_nonneg (by linarith) (sq_nonneg _))
    (low η (by linarith) le_rfl) (fun x => ?_), fun x => by simp, ?_⟩
  · rw [one_sub_sharp]; exact low (-η) (by linarith) (by linarith) x
  · unfold differ; rw [form, hψ]; ring

end UnsharpOperators
