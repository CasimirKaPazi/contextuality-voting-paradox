module

public import Mathlib

@[expose] public section

/-!
# Bounds on the loss of approval voters who reply to beliefs about ties

The statements of *Bounds on the Loss from Rankings* (`notes/alignment/bounds-on-the-loss.md`,
Section 4b). Voters `i` have weights `w i` with sum one and utilities `u i x` between 0 and 1. The
weight of a tie between `x` and `y` is `P x y`. A voter's approvals `app i` are a best reply when
every approved candidate is at least as good, and every other at most as good, as the average of
its rivals weighted with the ties (`Reply`).

* `loss_general` (Proposition 6): if `a` has at least the tally of `b`, and the tie of `a` and `b`
  has at least the share `κ > 0` of the ties of `a` and of the ties of `b`, then `b`'s utility
  exceeds `a`'s by at most `1 / (1 + κ)`. Any number of candidates.
* `loss_second` (Proposition 7 (a)): with three candidates it is at most `max (1/2) (1 - κ)`.
* `loss_third` (Proposition 7 (b)): with three candidates, if `b` has the lowest tally and its tie
  with `a` is at least as likely as its tie with `c`, it is at most `3/4`.
-/

namespace ApprovalLoss

open Finset

variable {I X : Type*} [Fintype I]

/-- The approvals `s` are a best reply for utilities `u` to the tie weights `P`. -/
def Reply [Fintype X] (P : X → X → ℝ) (u : X → ℝ) (s : X → Bool) : Prop :=
  ∀ y, (s y = true → 0 ≤ ∑ z, P y z * (u y - u z)) ∧
    (s y = false → ∑ z, P y z * (u y - u z) ≤ 0)

/-- One or zero. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- The tally of `x`. -/
def tally (w : I → ℝ) (app : I → X → Bool) (x : X) : ℝ := ∑ i, w i * ind (app i x)

/-- From one voter to the electorate. -/
theorem sum_bound {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {f g : I → ℝ} {K : ℝ}
    (h : ∀ i, f i + g i ≤ K) (hg : 0 ≤ ∑ i, w i * g i) : ∑ i, w i * f i ≤ K := by
  have : ∑ i, w i * (f i + g i) ≤ ∑ i, w i * K :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  rw [← sum_mul, h1, one_mul] at this
  simp only [mul_add, sum_add_distrib] at this
  linarith

/-- An approved `a` is worth at least `κ` times `b`. -/
theorem approved [Fintype X] [DecidableEq X] {P : X → X → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {u : X → ℝ} (h0 : ∀ x, 0 ≤ u x) {a b : X} {κ : ℝ} (hab : 0 < P a b)
    (hκ : κ * ∑ z, P a z ≤ P a b) (h : 0 ≤ ∑ z, P a z * (u a - u z)) : κ * u b ≤ u a := by
  have hS : P a b ≤ ∑ z, P a z := single_le_sum (fun z _ => hP a z) (mem_univ b)
  have h1 : P a b * u b ≤ ∑ z, P a z * u z :=
    single_le_sum (f := fun z => P a z * u z) (fun z _ => mul_nonneg (hP a z) (h0 z)) (mem_univ b)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  have h2 := mul_le_mul_of_nonneg_right hκ (h0 b)
  have h3 : (∑ z, P a z) * (κ * u b) ≤ (∑ z, P a z) * u a := by linarith
  exact le_of_mul_le_mul_left h3 (hab.trans_le hS)

/-- A `b` that is not approved is worth at most `1 - κ (1 - u a)`. -/
theorem not_approved [Fintype X] [DecidableEq X] {P : X → X → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {u : X → ℝ} (h1 : ∀ x, u x ≤ 1) {a b : X} {κ : ℝ} (hab : 0 < P b a)
    (hκ : κ * ∑ z, P b z ≤ P b a) (h : ∑ z, P b z * (u b - u z) ≤ 0) :
    u b ≤ 1 - κ * (1 - u a) := by
  have := approved (u := fun x => 1 - u x) hP (fun x => by have := h1 x; linarith) hab hκ (by
    have e : ∀ z, P b z * ((1 - u b) - (1 - u z)) = -(P b z * (u b - u z)) := fun z => by ring
    simp only [e, sum_neg_distrib]
    linarith)
  linarith

/-- **Proposition 6.** -/
theorem loss_general [Fintype X] [DecidableEq X] {P : X → X → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hs : ∀ x y, P x y = P y x) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {u : I → X → ℝ} (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1) {app : I → X → Bool}
    (hr : ∀ i, Reply P (u i) (app i)) {a b : X} {κ : ℝ} (hκ0 : 0 < κ)
    (hab : 0 < P a b) (ha : κ * ∑ z, P a z ≤ P a b) (hb : κ * ∑ z, P b z ≤ P a b)
    (ht : tally w app b ≤ tally w app a) :
    ∑ i, w i * (u i b - u i a) ≤ 1 / (1 + κ) := by
  refine sum_bound hw hw1 (g := fun i => κ / (1 + κ) * (ind (app i a) - ind (app i b)))
    (fun i => ?_) ?_
  · have ea : app i a = true → κ * u i b ≤ u i a := fun h =>
      approved hP (h0 i) hab ha (((hr i) a).1 h)
    have eb : app i b = false → u i b ≤ 1 - κ * (1 - u i a) := fun h =>
      not_approved hP (h1 i) (hs a b ▸ hab) (hs a b ▸ hb) (((hr i) b).2 h)
    have a0 := h0 i a; have a1 := h1 i a; have b0 := h0 i b; have b1 := h1 i b
    have hk : 0 < 1 + κ := by linarith
    have e : 1 / (1 + κ) = 1 - κ / (1 + κ) := by field_simp; ring
    have hl : κ / (1 + κ) * (1 + κ) = κ := div_mul_cancel₀ _ hk.ne'
    set l := κ / (1 + κ)
    have hl0 : 0 ≤ l := by positivity
    rw [e]
    cases hA : app i a <;> cases hB : app i b <;> simp only [ind, ite_true, Bool.false_eq_true,
      ite_false]
    · -- neither
      have := eb hB
      nlinarith
    · linarith
    · -- only `a`
      have h2 := ea hA
      have h3 := eb hB
      -- (1 + κ)(u b - u a) ≤ 1 - κ
      have h4 : (1 + κ) * (u i b - u i a) ≤ 1 - κ := by nlinarith
      have h5 : (1 + κ) * (u i b - u i a + l * (1 - 0)) ≤ (1 + κ) * (1 - l) := by nlinarith
      exact le_of_mul_le_mul_left h5 hk
    · have := ea hA
      nlinarith
  · have : ∑ i, w i * (κ / (1 + κ) * (ind (app i a) - ind (app i b)))
        = κ / (1 + κ) * (tally w app a - tally w app b) := by
      simp only [tally, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    exact mul_nonneg (by positivity) (by linarith)

/-! ### Three candidates -/

section Three

variable {P : Fin 3 → Fin 3 → ℝ} (hpos : ∀ x y, x ≠ y → 0 < P x y) (hs : ∀ x y, P x y = P y x)
include hpos hs

/-- With `a = 0`, `b = 1`, `c = 2`: if `a` is approved and `b` is not, the voter does not prefer
`b` to `a`. -/
theorem only_a {u : Fin 3 → ℝ} {s : Fin 3 → Bool} (hr : Reply P u s) (ha : s 0 = true)
    (hb : s 1 = false) : u 1 ≤ u 0 := by
  have h1 := (hr 0).1 ha
  have h2 := (hr 1).2 hb
  simp only [Fin.sum_univ_three, sub_self, mul_zero, zero_add, add_zero] at h1 h2
  rw [hs 1 0] at h2
  have p01 := hpos 0 1 (by decide)
  have p02 := hpos 0 2 (by decide)
  have p12 := hpos 1 2 (by decide)
  by_contra hlt
  push Not at hlt
  have h3 : u 2 < u 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos p01 (sub_pos.2 hlt), mul_nonneg p02.le (sub_nonneg.2 h)]
  nlinarith [mul_pos p01 (sub_pos.2 hlt), mul_pos p12 (sub_pos.2 (h3.trans hlt))]

/-- **Proposition 7 (a).** -/
theorem loss_second {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h00 : ∀ x, P x x = 0)
    {u : I → Fin 3 → ℝ} (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1) {app : I → Fin 3 → Bool}
    (hr : ∀ i, Reply P (u i) (app i)) {κ : ℝ} (hκ1 : κ ≤ 1)
    (ha : κ * ∑ z, P 0 z ≤ P 0 1) (hb : κ * ∑ z, P 1 z ≤ P 0 1)
    (ht : tally w app 1 ≤ tally w app 0) :
    ∑ i, w i * (u i 1 - u i 0) ≤ max (1 / 2) (1 - κ) := by
  have hP : ∀ x y, 0 ≤ P x y := fun x y => by
    by_cases h : x = y
    · subst h; rw [h00]
    · exact (hpos x y h).le
  have p01 := hpos 0 1 (by decide)
  have m1 := le_max_left (1 / 2 : ℝ) (1 - κ)
  have m2 := le_max_right (1 / 2 : ℝ) (1 - κ)
  refine sum_bound hw hw1 (g := fun i => 1 / 2 * (ind (app i 0) - ind (app i 1)))
    (fun i => ?_) ?_
  · have a0 := h0 i 0; have a1 := h1 i 0; have b0 := h0 i 1; have b1 := h1 i 1
    cases hA : app i 0 <;> cases hB : app i 1 <;> simp only [ind, ite_true, Bool.false_eq_true,
      ite_false]
    · have := not_approved hP (h1 i) (hs 0 1 ▸ p01) (hs 0 1 ▸ hb) (((hr i) 1).2 hB)
      nlinarith
    · linarith
    · have := only_a hpos hs (hr i) hA hB
      linarith
    · have := approved hP (h0 i) p01 ha (((hr i) 0).1 hA)
      nlinarith
  · have : ∑ i, w i * (1 / 2 * (ind (app i 0) - ind (app i 1)))
        = 1 / 2 * (tally w app 0 - tally w app 1) := by
      simp only [tally, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    linarith

/-- **Proposition 7 (b).** -/
theorem loss_third {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {u : I → Fin 3 → ℝ} (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1) {app : I → Fin 3 → Bool}
    (hr : ∀ i, Reply P (u i) (app i)) (hbc : P 1 2 ≤ P 0 1)
    (ht : tally w app 1 ≤ tally w app 0) (ht' : tally w app 1 ≤ tally w app 2) :
    ∑ i, w i * (u i 1 - u i 0) ≤ 3 / 4 := by
  have p01 := hpos 0 1 (by decide)
  have p02 := hpos 0 2 (by decide)
  have p12 := hpos 1 2 (by decide)
  refine sum_bound hw hw1
    (g := fun i => 1 / 4 * (ind (app i 0) + ind (app i 2) - 2 * ind (app i 1))) (fun i => ?_) ?_
  · have a0 := h0 i 0; have a1 := h1 i 0; have b0 := h0 i 1; have b1 := h1 i 1
    have c0 := h0 i 2; have c1 := h1 i 2
    have hnot : app i 1 = false → u i 1 - u i 0 ≤ 1 / 2 := fun hB => by
      have h2 := ((hr i) 1).2 hB
      simp only [Fin.sum_univ_three, sub_self, mul_zero, add_zero] at h2
      rw [hs 1 0] at h2
      by_contra hlt
      push Not at hlt
      nlinarith [mul_pos p01 (sub_pos.2 hlt), mul_le_mul_of_nonneg_left hbc (by norm_num : (0:ℝ) ≤ 1 / 2)]
    cases hA : app i 0 <;> cases hB : app i 1 <;> cases hC : app i 2 <;>
      simp only [ind, ite_true, Bool.false_eq_true, ite_false]
    · have := hnot hB; linarith
    · have := hnot hB; linarith
    · linarith
    · linarith
    · have := only_a hpos hs (hr i) hA hB; linarith
    · have := only_a hpos hs (hr i) hA hB; linarith
    · linarith
    · -- all three approved: the voter does not prefer `b` to `a`
      have h2 := ((hr i) 0).1 hA
      have h3 := ((hr i) 2).1 hC
      simp only [Fin.sum_univ_three, sub_self, mul_zero, zero_add, add_zero] at h2 h3
      rw [hs 2 0, hs 2 1] at h3
      have : u i 1 ≤ u i 0 := by
        by_contra hlt
        push Not at hlt
        have h4 : u i 2 < u i 0 := by
          by_contra h
          push Not at h
          nlinarith [mul_pos p01 (sub_pos.2 hlt), mul_nonneg p02.le (sub_nonneg.2 h)]
        nlinarith [mul_pos p02 (sub_pos.2 h4), mul_pos p12 (sub_pos.2 (h4.trans hlt))]
      linarith
  · have : ∑ i, w i * (1 / 4 * (ind (app i 0) + ind (app i 2) - 2 * ind (app i 1)))
        = 1 / 4 * ((tally w app 0 - tally w app 1) + (tally w app 2 - tally w app 1)) := by
      simp only [tally, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    linarith

end Three

end ApprovalLoss
