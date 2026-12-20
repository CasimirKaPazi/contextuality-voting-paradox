module

public import Mathlib

@[expose] public section

/-!
# Bounds on the loss of approval voters who reply to beliefs about ties

The statements of *What a Leader Can Lose under Approval*
(`notes/strategy/strategic-information/loss-under-approval.md`). Voters `i` have weights `w i` with sum one and utilities `u i x` between 0 and 1. The
weight of a tie between `x` and `y` is `P x y`. A voter's approvals `app i` are a best reply when
every approved candidate is at least as good, and every other at most as good, as the average of
its rivals weighted with the ties (`Reply`).

* `loss_general` (Proposition 1): if `a` has at least the tally of `b`, and the tie of `a` and `b`
  has at least the share `κ > 0` of the ties of `a` and of the ties of `b`, then `b`'s utility
  exceeds `a`'s by at most `1 / (1 + κ)`. Any number of candidates.
* `loss_second` (Proposition 2 (a)): with three candidates it is at most `max (1/2) (1 - κ)`.
* `loss_third` (Proposition 2 (b)): with three candidates, if `b` has the lowest tally and its tie
  with `a` is at least as likely as its tie with `c`, it is at most `3/4`.
* `loss_ordered` (Proposition 4, Section 2): with `m ≥ 3` candidates and ties ordered as the
  tallies, it is at most `1 - 1 / (m - 1) ^ 2`.
* `camps_reply`, `camps_dominated`, `camps_loss` (Proposition 5): two camps of equal size and
  `k + 2` candidates, all ties equally likely: the ballots are the only best replies, all tallies are
  one half, everybody prefers `b` to `a`, and `a` loses `1 - 1 / (k + 1) - e`.
* `loss_separated` (Proposition 6, Section 3): when the two first tie nearly only with each other
  and `κ` of the ties of `b` are with the leader, it is at most `1 - κ/2`, plus what the voters who
  are nearly indifferent between the two first can add.
* `leave_reply`, `leave_loss`, `leave_tally` (Proposition 7): a family in which every camp leaves out one
  candidate, with separated tallies and a loss near `1 - 1 / m`.
* `leaveD_reply`, `leaveD_honest` (Proposition 8, Section 4): with enough candidates added whom
  everybody values at 0, the poll of that family is the honest one.
* `condorcet_stays` (Proposition 9): a poll led by a Condorcet winner, with separated tallies and
  no voter nearly indifferent, is answered by one that the Condorcet winner leads.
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

/-- **Proposition 1.** -/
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

/-- **Proposition 2 (a).** -/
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

/-- **Proposition 2 (b).** -/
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

/-! ### Any number of candidates, ties ordered as the tallies -/

section Ordered

variable [Fintype X] [DecidableEq X] {P : X → X → ℝ}

/-- The candidate `x`, approved and at most as good as everything in `S` and as `b`: if its ties
with the candidates outside are at most as likely as its tie with `b`, it is worth at least
`u b / (l + 1)`, with `l` a bound on the number of candidates outside `S` and other than `b`. -/
theorem lowest {u : X → ℝ} (h0 : ∀ x, 0 ≤ u x) (hP : ∀ x y, 0 ≤ P x y) {S : Finset X} {b x : X}
    (hbS : b ∉ S) (hxb : 0 < P x b) (hlow : ∀ s ∈ S, u x ≤ u s)
    (hout : ∀ d, d ∉ S → d ≠ b → P x d ≤ P x b)
    (h : 0 ≤ ∑ z, P x z * (u x - u z)) :
    u b ≤ (((univ \ S).erase b).card + 1) * u x := by
  have hb : b ∈ univ \ S := by simp [hbS]
  rw [← sum_sdiff (subset_univ S), ← add_sum_erase _ _ hb] at h
  have h1 : ∑ z ∈ S, P x z * (u x - u z) ≤ 0 :=
    sum_nonpos fun s hs => mul_nonpos_of_nonneg_of_nonpos (hP x s) (by linarith [hlow s hs])
  have h2 : ∑ z ∈ (univ \ S).erase b, P x z * (u x - u z)
      ≤ ∑ _z ∈ (univ \ S).erase b, P x b * u x := by
    refine sum_le_sum fun d hd => ?_
    simp only [mem_erase, mem_sdiff, mem_univ, true_and] at hd
    have := hout d hd.2 hd.1
    nlinarith [hP x d, h0 d, h0 x, mul_nonneg (hP x d) (h0 d), mul_le_mul_of_nonneg_right this (h0 x)]
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 : 0 ≤ P x b * ((((univ \ S).erase b).card + 1) * u x - u b) := by linarith
  have := nonneg_of_mul_nonneg_right h3 hxb
  linarith

/-- **Proposition 4.** Let `S` be the candidates with at least the tally of `b`, with `a` among
them. If the tie of `b` with `a` is the likeliest of `b`, and the tie of each candidate of `S` with
`b` is at least as likely as its ties with the candidates below `b`, then `b`'s utility exceeds
`a`'s by at most `1 - 1 / (m - 1) ^ 2`, with `m` the number of candidates. -/
theorem loss_ordered (hP : ∀ x y, 0 ≤ P x y) (h00 : ∀ x, P x x = 0)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {u : I → X → ℝ} (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1) {app : I → X → Bool}
    (hr : ∀ i, Reply P (u i) (app i)) {a b : X} {S : Finset X} (haS : a ∈ S) (hbS : b ∉ S)
    (hm : 3 ≤ Fintype.card X) (hba : 0 < P b a) (hbz : ∀ z, P b z ≤ P b a)
    (hSb : ∀ s ∈ S, 0 < P s b) (hSd : ∀ s ∈ S, ∀ d, d ∉ S → d ≠ b → P s d ≤ P s b)
    (hT : ∀ s ∈ S, tally w app b ≤ tally w app s) :
    ∑ i, w i * (u i b - u i a) ≤ 1 - 1 / ((Fintype.card X : ℝ) - 1) ^ 2 := by
  set M : ℝ := (Fintype.card X : ℝ) - 1 with hM
  have hM2 : 2 ≤ M := by
    have : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hm
    linarith
  have hM0 : 0 < M := by linarith
  -- the sizes
  have hcard : (S.card : ℝ) + (((univ \ S).erase b).card + 1) = M + 1 := by
    have hb : b ∈ univ \ S := by simp [hbS]
    have e1 := card_erase_add_one hb
    have e2 := card_sdiff_add_card_eq_card (subset_univ S)
    have : S.card + (((univ \ S).erase b).card + 1) = Fintype.card X := by
      rw [e1, add_comm, e2, card_univ]
    have h : (S.card : ℝ) + (((univ \ S).erase b).card + 1) = Fintype.card X := by exact_mod_cast this
    rw [h, hM]; ring
  set q : ℝ := (S.card : ℝ) with hq
  set l : ℝ := (((univ \ S).erase b).card : ℝ) with hl
  have hq1 : 1 ≤ q := by
    have : 1 ≤ S.card := card_pos.2 ⟨a, haS⟩
    rw [hq]; exact_mod_cast this
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  -- `b` not approved
  have hnot : ∀ i, app i b = false → u i b - u i a ≤ 1 - 1 / M := fun i hB => by
    have hs : 1 / M * ∑ z, P b z ≤ P b a := by
      have : ∑ z, P b z ≤ M * P b a := by
        rw [← add_sum_erase _ _ (mem_univ b), h00, zero_add]
        refine (sum_le_card_nsmul _ _ (P b a) fun z _ => hbz z).trans (le_of_eq ?_)
        rw [card_erase_of_mem (mem_univ b), card_univ, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [one_div, inv_mul_le_iff₀ hM0]
      exact this
    have h2 := not_approved hP (h1 i) hba hs (((hr i) b).2 hB)
    have h3 : 1 / M ≤ 1 := by rw [div_le_one hM0]; linarith
    nlinarith [h0 i a]
  -- everything in `S` approved
  have hall : ∀ i, (∀ s ∈ S, app i s = true) → u i b - u i a ≤ 1 - 1 / (l + 1) := fun i hA => by
    obtain ⟨x, hxS, hx⟩ := exists_min_image S (u i) ⟨a, haS⟩
    have h2 := lowest (h0 i) hP hbS (hSb x hxS) hx (hSd x hxS) (((hr i) x).1 (hA x hxS))
    have h3 := hx a haS
    have hl1 : 0 < l + 1 := by linarith
    have h4 : u i b / (l + 1) ≤ u i a := by
      rw [div_le_iff₀ hl1]; nlinarith
    have h5 : 1 / (l + 1) ≤ 1 := by rw [div_le_one hl1]; linarith
    have h6 : u i b - u i b / (l + 1) = u i b * (1 - 1 / (l + 1)) := by ring
    nlinarith [h1 i b]
  -- the weights
  obtain ⟨μ, hμ0, e1, e2, e3, e4⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ μ / q ≥ 1 / M ^ 2 ∧
      1 - 1 / (l + 1) ≤ 1 - 1 / M ^ 2 ∧
      (1 - 1 / M + μ * ((q - 1) / q) ≤ 1 - 1 / M ^ 2) ∧
      (1 - 1 / (l + 1) + μ ≤ 1 - 1 / M ^ 2 ∨ 1 - 1 / M + μ ≤ 1 - 1 / M ^ 2) := by
    have hq0 : 0 < q := by linarith
    have hl1 : 0 < l + 1 := by linarith
    have hlM : l + 1 ≤ M := by linarith
    have hinv : 1 / M ≤ 1 / (l + 1) := one_div_le_one_div_of_le hl1 hlM
    have hMM : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM0 (by nlinarith)
    have hsq : 1 / M ^ 2 = 1 / M * (1 / M) := by field_simp
    have ht : 1 / M ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hM2
    have hp : 0 < 1 / M := by positivity
    refine ⟨q * (1 / M ^ 2), by positivity, ?_, by linarith, ?_, ?_⟩
    · rw [mul_div_assoc, mul_div_cancel₀]
      exact hq0.ne'
    · have : q * (1 / M ^ 2) * ((q - 1) / q) = (q - 1) * (1 / M ^ 2) := by field_simp
      rw [this]
      have h3 : q * (1 / M ^ 2) ≤ M * (1 / M ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : M * (1 / M ^ 2) = 1 / M := by field_simp
      linarith
    · left
      have hqM : q = M + 1 - (l + 1) := by linarith
      rw [hqM, ← sub_nonneg]
      have : 1 - 1 / M ^ 2 - (1 - 1 / (l + 1) + (M + 1 - (l + 1)) * (1 / M ^ 2))
          = (M ^ 2 - (l + 1) * (M + 2 - (l + 1))) / ((l + 1) * M ^ 2) := by
        field_simp; ring
      rw [this]
      apply div_nonneg _ (by positivity)
      nlinarith [sq_nonneg (M - (l + 1)), mul_nonneg hl0 (sub_nonneg.2 hlM)]
  have hq0 : 0 < q := by linarith
  refine sum_bound hw hw1 (g := fun i => μ / q * ∑ s ∈ S, (ind (app i s) - ind (app i b)))
    (fun i => ?_) ?_
  · have hsum : ∑ s ∈ S, (ind (app i s) - ind (app i b))
        = ∑ s ∈ S, ind (app i s) - q * ind (app i b) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [hsum]
    have hind : ∀ c : Bool, ind c ≤ 1 := fun c => by cases c <;> simp [ind]
    have hind0 : ∀ c : Bool, 0 ≤ ind c := fun c => by cases c <;> simp [ind]
    have hk : 0 ≤ μ / q := by positivity
    have hkq : μ / q * q = μ := div_mul_cancel₀ _ hq0.ne'
    by_cases hA : ∀ s ∈ S, app i s = true
    · have hS : ∑ s ∈ S, ind (app i s) = q := by
        rw [sum_congr rfl fun s hs => by rw [hA s hs], sum_const, nsmul_eq_mul]
        simp [ind, hq]
      have h2 := hall i hA
      rw [hS]
      cases hB : app i b
      · have h3 := hnot i hB
        simp only [ind, Bool.false_eq_true, ite_false, mul_zero, sub_zero, hkq]
        rcases e4 with h | h <;> linarith
      · simp only [ind, ite_true, mul_one, sub_self, mul_zero]
        linarith
    · push Not at hA
      obtain ⟨s, hs, hsA⟩ := hA
      have hsA' : app i s = false := by simpa using hsA
      have hS : ∑ s ∈ S, ind (app i s) ≤ q - 1 := by
        rw [← add_sum_erase _ _ hs, hsA']
        have := sum_le_card_nsmul (S.erase s) (fun s => ind (app i s)) 1 fun z _ => hind _
        rw [card_erase_of_mem hs, nsmul_eq_mul, mul_one,
          Nat.cast_sub (card_pos.2 ⟨s, hs⟩), Nat.cast_one] at this
        simp only [ind, Bool.false_eq_true, ite_false, zero_add] at this ⊢
        exact this
      have h3 := mul_le_mul_of_nonneg_left hS hk
      cases hB : app i b
      · have h2 := hnot i hB
        have h4 : μ / q * (q - 1) = μ * ((q - 1) / q) := by ring
        simp only [ind, Bool.false_eq_true, ite_false, mul_zero, sub_zero] at h3 ⊢
        linarith
      · have h4 : μ / q * (∑ s ∈ S, ind (app i s) - q * 1) ≤ - (μ / q) := by
          have : μ / q * (q - 1) = μ / q * q - μ / q := by ring
          rw [mul_sub, mul_one]; linarith
        have e : ind true = 1 := rfl
        rw [e]
        have := h0 i a; have := h1 i b
        linarith
  · have : ∑ i, w i * (μ / q * ∑ s ∈ S, (ind (app i s) - ind (app i b)))
        = μ / q * ∑ s ∈ S, (tally w app s - tally w app b) := by
      simp only [tally, ← sum_sub_distrib, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring
    rw [this]
    exact mul_nonneg (by positivity) (sum_nonneg fun s hs => sub_nonneg.2 (hT s hs))

end Ordered

/-! ### Two camps -/

section Camps

/-- The utilities of the two camps for `a` (`inl false`), `b` (`inl true`) and `k` others. -/
noncomputable def camp (k : ℕ) (e : ℝ) : Bool → Bool ⊕ Fin k → ℝ
  | false, .inl false => 0
  | false, .inl true => k / (k + 1) - e
  | false, .inr _ => 1
  | true, .inl false => 1 / (k + 1) + e
  | true, .inl true => 1
  | true, .inr _ => 0

/-- Their ballots: the others only, or `a` and `b`. -/
def ballot (k : ℕ) : Bool → Bool ⊕ Fin k → Bool
  | c, .inl _ => c
  | c, .inr _ => !c

/-- **Proposition 5.** When all ties are equally likely, the ballots of the two camps are the only
best reply: each approval gains and each omission would lose. -/
theorem camps_reply {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) (he1 : e < 1) (c : Bool) (y : Bool ⊕ Fin k) :
    (ballot k c y = true → 0 < ∑ z, (camp k e c y - camp k e c z)) ∧
      (ballot k c y = false → ∑ z, (camp k e c y - camp k e c z) < 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have e1 : (k : ℝ) / (k + 1) * (k + 1) = k := div_mul_cancel₀ _ hk1.ne'
  have e2 : 1 / ((k : ℝ) + 1) * (k + 1) = 1 := div_mul_cancel₀ _ hk1.ne'
  have p1 : 0 < (k : ℝ) / (k + 1) := by positivity
  have p2 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have p3 : (k : ℝ) / (k + 1) < 1 := by rw [div_lt_one hk1]; linarith
  have p4 : 0 < e * k := by positivity
  have p5 : (k : ℝ) / (k + 1) + 1 / (k + 1) = 1 := by field_simp
  have p6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have key : ∑ z, (camp k e c y - camp k e c z) = (camp k e c y - camp k e c (.inl true))
      + (camp k e c y - camp k e c (.inl false)) + k * (camp k e c y - if c then 0 else 1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    cases c <;> simp [camp, mul_sub]
  rw [key]
  clear key
  rcases c with _ | _ <;> rcases y with (_ | _) | y <;>
    simp only [ballot, camp, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
      false_implies, true_implies, true_and, and_true, reduceCtorEq] <;>
    generalize (k : ℝ) / (k + 1) = α at * <;> generalize (1 : ℝ) / (k + 1) = β at * <;> nlinarith

/-- Everybody prefers `b` to `a`. -/
theorem camps_dominated {k : ℕ} {e : ℝ} (h1 : e < k / (k + 1)) (c : Bool) :
    camp k e c (.inl false) < camp k e c (.inl true) := by
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have : (k : ℝ) / (k + 1) = 1 - 1 / (k + 1) := by field_simp; ring
  cases c <;> simp only [camp] <;> linarith

/-- With camps of equal size every tally is one half, and `a` loses `1 - 1/(k+1) - e` against `b`. -/
theorem camps_loss {k : ℕ} (e : ℝ) :
    (∀ x, ∑ c : Bool, (1 / 2 : ℝ) * ind (ballot k c x) = 1 / 2) ∧
      ∑ c : Bool, (1 / 2 : ℝ) * (camp k e c (.inl true) - camp k e c (.inl false))
        = 1 - 1 / (k + 1) - e := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · rintro (_ | x) <;> simp [ballot, ind]
  · simp only [Fintype.sum_bool, camp]
    field_simp
    ring

end Camps

/-! ### Separated tallies -/

section Separated

variable [Fintype X] [DecidableEq X] {P : X → X → ℝ}

/-- If nearly all ties of `x` are with `y` and approving `x` pays, then `x` is nearly as good as
`y`. -/
theorem near {u : X → ℝ} (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (hP : ∀ x y, 0 ≤ P x y) {x y : X}
    {η : ℝ} (hxy : 0 < P x y) (hs : ∑ z, P x z ≤ (1 + η) * P x y)
    (h : 0 ≤ ∑ z, P x z * (u x - u z)) : u y - u x ≤ η := by
  rw [← add_sum_erase _ _ (mem_univ y)] at h hs
  have h2 : ∑ z ∈ univ.erase y, P x z * (u x - u z) ≤ ∑ z ∈ univ.erase y, P x z :=
    sum_le_sum fun z _ => by nlinarith [hP x z, h0 z, h1 x]
  have h3 : 0 ≤ P x y * (η - (u y - u x)) := by linarith
  have := nonneg_of_mul_nonneg_right h3 hxy
  linarith

/-- **Proposition 6.** Let nearly all ties of `a` be with `r` and nearly all ties of `r` with `a`
(up to the share `η`), let `κ` of the ties of `b` be with `a`, and let `b` have at most the tallies
of `a` and of `r`. Then `b`'s utility exceeds `a`'s by at most `1 - κ/2 + κν/2`, with `ν` the weight
of the voters whose utilities for `a` and `r` differ by at most `η`. -/
theorem loss_separated (hP : ∀ x y, 0 ≤ P x y) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {u : I → X → ℝ} (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1)
    {app : I → X → Bool} (hr : ∀ i, Reply P (u i) (app i)) {a r b : X} {η κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (har : 0 < P a r) (hra : 0 < P r a) (hba : 0 < P b a)
    (sa : ∑ z, P a z ≤ (1 + η) * P a r) (sr : ∑ z, P r z ≤ (1 + η) * P r a)
    (sb : κ * ∑ z, P b z ≤ P b a)
    (ha : tally w app b ≤ tally w app a) (hr' : tally w app b ≤ tally w app r) :
    ∑ i, w i * (u i b - u i a)
      ≤ 1 - κ / 2 + κ / 2 * ∑ i, w i * if |u i a - u i r| ≤ η then 1 else 0 := by
  have key := sum_bound hw hw1 (K := 1 - κ / 2)
    (f := fun i => u i b - u i a - κ / 2 * if |u i a - u i r| ≤ η then 1 else 0)
    (g := fun i => κ / 2 * (ind (app i a) + ind (app i r) - 2 * ind (app i b))) (fun i => ?_) ?_
  · have e : ∀ i, w i * (u i b - u i a - κ / 2 * if |u i a - u i r| ≤ η then 1 else 0)
        = w i * (u i b - u i a) - κ / 2 * (w i * if |u i a - u i r| ≤ η then 1 else 0) :=
      fun i => by ring
    rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← mul_sum] at key
    linarith
  · have a0 := h0 i a; have b1 := h1 i b; have a1 := h1 i a
    have hnot : app i b = false → u i b - u i a ≤ 1 - κ := fun hB => by
      have := not_approved hP (h1 i) hba sb (((hr i) b).2 hB)
      nlinarith
    have hboth : app i a = true → app i r = true → |u i a - u i r| ≤ η := fun hA hR => by
      have h2 := near (h0 i) (h1 i) hP har sa (((hr i) a).1 hA)
      have h3 := near (h0 i) (h1 i) hP hra sr (((hr i) r).1 hR)
      rw [abs_le]; constructor <;> linarith
    have hN : (0 : ℝ) ≤ if |u i a - u i r| ≤ η then 1 else 0 := by split_ifs <;> norm_num
    have hN' := mul_nonneg (half_pos (zero_lt_one' ℝ)).le (mul_nonneg hκ0 hN)
    have hone : app i a = true → app i r = true →
        (if |u i a - u i r| ≤ η then (1 : ℝ) else 0) = 1 := fun hA hR => by simp [hboth hA hR]
    cases hA : app i a <;> cases hR : app i r <;> cases hB : app i b <;>
      simp only [ind, ite_true, Bool.false_eq_true, ite_false]
    all_goals first
      | (have h4 := hnot hB; rw [hone hA hR]; linarith)
      | (rw [hone hA hR]; linarith)
      | (have h4 := hnot hB; linarith)
      | linarith
  · have : ∑ i, w i * (κ / 2 * (ind (app i a) + ind (app i r) - 2 * ind (app i b)))
        = κ / 2 * ((tally w app a - tally w app b) + (tally w app r - tally w app b)) := by
      simp only [tally, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)

end Separated

/-! ### Everybody leaves out one -/

section LeaveOne

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The candidates are `b` (`none`) and the elements of `S`, and there is one camp for each. The camp
of `c ∈ S` has `b` at 1, `c` at 0 and the others at `h`; the camp of `b` has `b` at 0 and the others
at `h`. -/
def leave (h : ℝ) : Option S → Option S → ℝ
  | some _, none => 1
  | some c, some x => if x = c then 0 else h
  | none, none => 0
  | none, some _ => h

/-- **Proposition 7.** Each camp's only best reply is to approve everybody but its own candidate,
if for `x` and `c` in `S` the tie of `x` with `b` is rare enough against the tie of `x` with `c`. -/
theorem leave_reply {P : Option S → Option S → ℝ} (hpos : ∀ x y, 0 < P x y) {h : ℝ} (h0 : 0 < h)
    (h1 : h < 1) [Nonempty S]
    (hrare : ∀ x c : S, x ≠ c → P (some x) none * (1 - h) < P (some x) (some c) * h)
    (c y : Option S) :
    (y ≠ c → 0 < ∑ z, P y z * (leave h c y - leave h c z)) ∧
      (y = c → ∑ z, P y z * (leave h c y - leave h c z) < 0) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  rw [Fintype.sum_option]
  rcases c with _ | c <;> rcases y with _ | y
  · refine ⟨fun hn => absurd rfl hn, fun _ => ?_⟩
    simp only [leave, sub_self, mul_zero, zero_add]
    exact sum_neg (fun z _ => by nlinarith [hpos none (some z)]) ⟨s, mem_univ s⟩
  · refine ⟨fun _ => ?_, fun hn => absurd hn (by simp)⟩
    simp only [leave, sub_self, mul_zero, sum_const_zero, add_zero, sub_zero]
    exact mul_pos (hpos _ _) h0
  · refine ⟨fun _ => ?_, fun hn => absurd hn (by simp)⟩
    simp only [leave, sub_self, mul_zero, zero_add]
    refine sum_pos (fun z _ => mul_pos (hpos _ _) ?_) ⟨s, mem_univ s⟩
    split_ifs <;> linarith
  · constructor
    · intro hn
      have hyc : y ≠ c := fun e => hn (by rw [e])
      have e : ∀ z, P (some y) (some z) * (leave h (some c) (some y) - leave h (some c) (some z))
          = if z = c then P (some y) (some c) * h else 0 := fun z => by
        by_cases hz : z = c
        · subst hz; simp [leave, hyc]
        · simp [leave, hyc, hz]
      rw [sum_congr rfl fun z _ => e z, sum_ite_eq' univ c]
      simp only [mem_univ, ite_true]
      have e2 : leave h (some c) (some y) = h := by simp [leave, hyc]
      have e3 : leave h (some c) none = 1 := rfl
      rw [e2, e3]
      have := hrare y c hyc
      linarith
    · intro hn
      obtain rfl : y = c := by simpa using hn
      have h2 : ∑ z, P (some y) (some z) * (leave h (some y) (some y) - leave h (some y) (some z))
          ≤ 0 := sum_nonpos fun z _ => by
        refine mul_nonpos_of_nonneg_of_nonpos (hpos _ _).le ?_
        simp only [leave, ite_true]
        split_ifs <;> linarith
      have h3 : P (some y) none * (leave h (some y) (some y) - leave h (some y) none) < 0 := by
        simp only [leave, ite_true]
        nlinarith [hpos (some y) none]
      linarith

/-- With camps of equal size, `a ∈ S` loses `q (1 - h) / (q + 1)` against `b`, `q` the number of
elements of `S`. -/
theorem leave_loss (h : ℝ) (a : S) :
    ∑ c : Option S, 1 / ((Fintype.card S : ℝ) + 1) * (leave h c none - leave h c (some a))
      = Fintype.card S * (1 - h) / (Fintype.card S + 1) := by
  have e : ∑ c : S, (leave h (some c) none - leave h (some c) (some a))
      = Fintype.card S * (1 - h) + h := by
    have : ∀ c : S, leave h (some c) none - leave h (some c) (some a)
        = (1 - h) + if a = c then h else 0 := fun c => by
      simp only [leave]; split_ifs <;> ring
    rw [sum_congr rfl fun c _ => this c, sum_add_distrib, sum_ite_eq univ a]
    simp [card_univ, mul_sub]
  rw [← mul_sum, Fintype.sum_option, e]
  simp only [leave]
  ring

/-- With camps of equal size, where each camp approves everybody but its own candidate, every one of the
`m = q + 1` candidates has the tally `1 - 1 / m`. -/
theorem leave_tally (x : Option S) :
    ∑ c : Option S, 1 / ((Fintype.card S : ℝ) + 1) * (if x ≠ c then 1 else 0)
      = 1 - 1 / ((Fintype.card S : ℝ) + 1) := by
  have e : ∑ c : Option S, (if x ≠ c then (1 : ℝ) else 0) = Fintype.card S := by
    have : ∀ c : Option S, (if x ≠ c then (1 : ℝ) else 0) = 1 - if x = c then 1 else 0 := fun c => by
      by_cases h : x = c <;> simp [h]
    rw [sum_congr rfl fun c _ => this c, sum_sub_distrib, sum_ite_eq univ x]
    simp [card_univ]
  rw [← mul_sum, e]
  field_simp
  ring

end LeaveOne

/-! ### The honest poll, and a poll led by a Condorcet winner -/

section Honest

variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D]

/-- The camps of `leave`, with further candidates `D` whom everybody values at 0. -/
def leaveD (h : ℝ) (c : Option S) : Option S ⊕ D → ℝ
  | .inl x => leave h c x
  | .inr _ => 0

/-- The ballot of a camp: everybody but its own candidate and those in `D`. -/
def leaveBallot (c : Option S) : Option S ⊕ D → Prop
  | .inl x => x ≠ c
  | .inr _ => False

omit [Fintype S] in
theorem leave_nonneg {h : ℝ} (h0 : 0 < h) (c x : Option S) : 0 ≤ leave h c x := by
  rcases c with _ | c <;> rcases x with _ | x <;> simp only [leave] <;> try split_ifs
  all_goals linarith

omit [Fintype S] in
theorem leave_own (h : ℝ) (c : Option S) : leave h c c = 0 := by
  rcases c with _ | c <;> simp [leave]

/-- **Proposition 8 (a).** With the added candidates the ballots are still the only best replies. -/
theorem leaveD_reply {P : Option S ⊕ D → Option S ⊕ D → ℝ} (hpos : ∀ x y, 0 < P x y) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) [Nonempty S]
    (hrare : ∀ x c : S, x ≠ c →
      P (.inl (some x)) (.inl none) * (1 - h) < P (.inl (some x)) (.inl (some c)) * h)
    (c : Option S) (y : Option S ⊕ D) :
    (leaveBallot c y → 0 < ∑ z, P y z * (leaveD h c y - leaveD h c z)) ∧
      (¬ leaveBallot c y → ∑ z, P y z * (leaveD h c y - leaveD h c z) < 0) := by
  rw [Fintype.sum_sum_type]
  rcases y with y | d
  · have key := leave_reply (P := fun x y => P (.inl x) (.inl y)) (fun _ _ => hpos _ _) h0 h1 hrare c y
    simp only [leaveBallot, leaveD, sub_zero]
    refine ⟨fun hy => add_pos_of_pos_of_nonneg (key.1 hy)
      (sum_nonneg fun z _ => mul_nonneg (hpos _ _).le (leave_nonneg h0 c y)), fun hy => ?_⟩
    have hy' : y = c := not_not.1 hy
    have := key.2 hy'
    subst hy'
    simpa [leave_own] using this
  · refine ⟨fun hy => hy.elim, fun _ => ?_⟩
    simp only [leaveD, sub_self, mul_zero, sum_const_zero, add_zero, zero_sub, mul_neg,
      sum_neg_distrib, neg_lt_zero]
    obtain ⟨s⟩ := ‹Nonempty S›
    refine sum_pos' (fun z _ => mul_nonneg (hpos _ _).le (leave_nonneg h0 c z)) ?_
    rcases c with _ | c
    · exact ⟨some s, mem_univ _, mul_pos (hpos _ _) h0⟩
    · exact ⟨none, mem_univ _, mul_pos (hpos _ _) one_pos⟩

/-- **Proposition 8 (b).** With enough added candidates, approving what is above one's own mean is
the same ballot. -/
theorem leaveD_honest {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hD : 1 - 2 * h < Fintype.card D * h) (c : Option S) (y : Option S ⊕ D) :
    leaveBallot c y ↔
      ∑ z : Option S ⊕ D, leaveD h c z < Fintype.card (Option S ⊕ D) * leaveD h c y := by
  have hcard : (Fintype.card (Option S ⊕ D) : ℝ) = Fintype.card S + 1 + Fintype.card D := by
    simp [Fintype.card_sum, Fintype.card_option]
  have hsum : ∑ z, leaveD (D := D) h c z = ∑ z, leave h c z := by
    rw [Fintype.sum_sum_type]; simp [leaveD]
  have hq : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hle : ∑ z, leave h c z < (Fintype.card S + 1 + Fintype.card D) * h := by
    rw [Fintype.sum_option]
    rcases c with _ | c
    · simp only [leave, sum_const, card_univ, nsmul_eq_mul]
      nlinarith [mul_nonneg hd h0.le]
    · have : ∑ x, leave h (some c) (some x) = Fintype.card S * h - h := by
        have e : ∀ x, leave h (some c) (some x) = h - if x = c then h else 0 := fun x => by
          simp only [leave]; split_ifs <;> ring
        rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, sum_ite_eq' univ c]
        simp
      rw [this]
      simp only [leave]
      linarith
  have hge : 0 ≤ ∑ z, leave h c z := sum_nonneg fun z _ => leave_nonneg h0 c z
  rw [hsum, hcard]
  have hC : (0 : ℝ) < Fintype.card S + 1 + Fintype.card D := by linarith
  rcases y with y | d
  · simp only [leaveBallot, leaveD]
    constructor
    · intro hy
      have hy2 : h ≤ leave h c y := by
        rcases c with _ | c <;> rcases y with _ | y
        · exact absurd rfl hy
        · simp [leave]
        · simpa [leave] using h1.le
        · have : y ≠ c := fun e => hy (by rw [e])
          simp [leave, this]
      exact hle.trans_le (mul_le_mul_of_nonneg_left hy2 hC.le)
    · rintro hlt rfl
      rw [leave_own, mul_zero] at hlt
      linarith
  · simp only [leaveBallot, leaveD, mul_zero, false_iff, not_lt]
    exact hge

/-- **Proposition 9.** Let nearly all ties of every other candidate be with `c`, and nearly all ties
of `c` with the runner-up `r`, up to the share `η`. If no voter is within `η` of indifference between
`c` and another candidate, and `c` is preferred to each of them by more than half, then the replies
give `c` more than half and every other candidate less than half. -/
theorem condorcet_stays {X : Type*} [Fintype X] [DecidableEq X] {P : X → X → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {u : I → X → ℝ}
    (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1) {app : I → X → Bool}
    (hr : ∀ i, Reply P (u i) (app i)) {c r : X} {η : ℝ} (hrc : r ≠ c)
    (hcr : 0 < P c r) (sc : ∑ z, P c z ≤ (1 + η) * P c r)
    (hz : ∀ z, z ≠ c → 0 < P z c ∧ ∑ y, P z y ≤ (1 + η) * P z c)
    (hgap : ∀ i z, z ≠ c → η < |u i c - u i z|)
    (hmaj : ∀ z, z ≠ c → 1 / 2 < ∑ i, w i * if u i z < u i c then 1 else 0) :
    1 / 2 < tally w app c ∧ ∀ z, z ≠ c → tally w app z < 1 / 2 := by
  constructor
  · refine (hmaj r hrc).trans_le (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
    split_ifs with h
    · cases hB : app i c
      · have h2 := ((hr i) c).2 hB
        have := near (u := fun x => 1 - u i x) (fun x => by have := h1 i x; linarith)
          (fun x => by have := h0 i x; linarith) hP hcr sc (by
            have e : ∀ z, P c z * ((1 - u i c) - (1 - u i z)) = -(P c z * (u i c - u i z)) :=
              fun z => by ring
            simp only [e, sum_neg_distrib]; linarith)
        have h3 := hgap i r hrc
        rw [abs_of_pos (by linarith)] at h3
        linarith
      · simp [ind]
    · cases app i c <;> simp [ind]
  · intro z hzc
    have h2 : tally w app z ≤ ∑ i, w i * (1 - if u i z < u i c then 1 else 0) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      split_ifs with h
      · cases hB : app i z
        · simp [ind]
        · have h3 := near (h0 i) (h1 i) hP (hz z hzc).1 (hz z hzc).2 (((hr i) z).1 hB)
          have h4 := hgap i z hzc
          rw [abs_of_pos (by linarith)] at h4
          linarith
      · cases app i z <;> simp [ind]
    have h3 : ∑ i, w i * (1 - if u i z < u i c then (1 : ℝ) else 0)
        = 1 - ∑ i, w i * if u i z < u i c then (1 : ℝ) else 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hw1]
    rw [h3] at h2
    have := hmaj z hzc
    linarith

end Honest

/-- **The bound of Proposition 4 is reached for given ties.** With `q` candidates besides `b`,
ties among them of weight one and ties with `b` of weight `δ`: a camp that values `b` at 1, one
candidate at 0 and the others at `ε` approves the others (first part); the camp that values the
leader at 0, the others at 1 and `b` at `1 - 1/q - η` does not approve `b` (second part); and with
`q - 1` camps of the first kind and one of the second, each of size `1/q`, the leader loses
`1 - 1/q²` less a term that vanishes with `ε` and `η` (third part). -/
theorem ordered_sharp (q ε δ η : ℝ) (hq : 0 < q) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδε : δ < ε)
    (hη : 0 < η) :
    0 < (ε - 0) + δ * (ε - 1) ∧
    δ * ((1 - 1 / q - η) - 0) + (q - 1) * (δ * ((1 - 1 / q - η) - 1)) < 0 ∧
    ((q - 1) * (1 - ε) + ((1 - 1 / q - η) - 0)) / q = 1 - 1 / q ^ 2 - ((q - 1) * ε + η) / q := by
  refine ⟨by nlinarith, ?_, by field_simp; ring⟩
  have h : δ * ((1 - 1 / q - η) - 0) + (q - 1) * (δ * ((1 - 1 / q - η) - 1)) = -(δ * q * η) := by
    field_simp; ring
  rw [h]; have := mul_pos (mul_pos hδ hq) hη; linarith

end ApprovalLoss
