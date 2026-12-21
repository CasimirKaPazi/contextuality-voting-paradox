/-
  *Loops of Relations* (`notes/loops/loops-of-relations.md`), Section 5c: one
  game in which each side sees a part of the other's choice, with floors,
  sections and contextuality as cases.

  Setting. The first side chooses b, the second c, and the first gets u b c.
  The first side sees the cell τ c before it draws b. The second sees the cell
  σ b of the draw before it settles on c in the cell it has shown.

  * `secured_iff` (Proposition 14): the first side secures t exactly when for
    every cell of c some lottery inside one cell of b secures t against every
    fixed c of that cell. It rests on `JointAnswers.guarantee_cells`.
  * `fraction_iff` (Proposition 15): a model has a noncontextual part of
    weight l > 0 exactly when some lottery over assignments holds every guess,
    paid at the odds of the model, to 1/l. A guess names a context and values
    in it; `shows g k` says that the assignment g shows them.
  * `rules_suffice` (Proposition 16): for k + 1 alternatives, k ≥ 2, and any
    number of voters there are k rules that elect every Condorcet winner, such
    that every join of two electorates is consistent under one of them. The
    profiles are any set with an addition and margins that add.

  Not here: that one bit on the context repairs every loop, which follows by
  hand from `LoopModels.line_law`, and that for three alternatives one rule
  does not suffice from eight voters on, which is
  `ConsistencyCertificates.det8`.
-/

module

public import Mathlib
public import Loops.JointAnswers

@[expose] public section

open Finset

namespace WhatEachSideSees

/-! ### The game with cells on both sides -/

section Cells

variable {B C S T : Type*} [Fintype B] [Fintype S] [DecidableEq S]

/-- For every cell of c a lottery that holds t against every plan that
    answers the cell of the draw with a choice inside the cell shown. -/
def Secured (σ : B → S) (τ : C → T) (u : B → C → ℝ) (t : ℝ) : Prop :=
  ∀ i : T, ∃ β, JointAnswers.IsLottery β ∧
    ∀ g : S → {c // τ c = i}, t ≤ ∑ b, β b * u b (g (σ b)).1

/-- **Proposition 14.** -/
theorem secured_iff (σ : B → S) (τ : C → T) (u : B → C → ℝ) (t : ℝ) :
    Secured σ τ u t ↔ ∀ i : T, ∃ s β, JointAnswers.IsLottery β ∧ (∀ b, σ b ≠ s → β b = 0) ∧
      ∀ c, τ c = i → t ≤ ∑ b, β b * u b c := by
  refine forall_congr' fun i => ?_
  rw [JointAnswers.guarantee_cells σ (fun b (c : {c // τ c = i}) => u b c.1) t]
  simp only [Subtype.forall]

end Cells

/-! ### Contextuality as a floor -/

section Guess

variable {G K : Type*} [Fintype G]

/-- **Proposition 15.** The noncontextual part of a model e and the best guess
    at the odds 1 / e k. -/
theorem fraction_iff (shows : G → K → Prop) [∀ g k, Decidable (shows g k)] (e : K → ℝ)
    (he : ∀ k, 0 ≤ e k) {l : ℝ} (hl : 0 < l) :
    (∃ ν : G → ℝ, (∀ g, 0 ≤ ν g) ∧ ∑ g, ν g = l ∧ ∀ k, ∑ g with shows g k, ν g ≤ e k) ↔
      ∃ μ : G → ℝ, JointAnswers.IsLottery μ ∧ (∀ k, e k = 0 → ∑ g with shows g k, μ g = 0) ∧
        ∀ k, 0 < e k → (∑ g with shows g k, μ g) * (1 / e k) ≤ 1 / l := by
  constructor
  · rintro ⟨ν, h0, h1, h2⟩
    refine ⟨fun g => ν g / l, ⟨fun g => div_nonneg (h0 g) hl.le, ?_⟩, ?_, ?_⟩
    · rw [← sum_div, h1, div_self hl.ne']
    · intro k hk
      have : ∑ g with shows g k, ν g = 0 :=
        le_antisymm (hk ▸ h2 k) (sum_nonneg fun g _ => h0 g)
      rw [← sum_div, this, zero_div]
    · intro k hk
      rw [← sum_div, div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hl hk) hl]
      nlinarith [h2 k]
  · rintro ⟨μ, ⟨h0, h1⟩, hz, h2⟩
    refine ⟨fun g => l * μ g, fun g => mul_nonneg hl.le (h0 g), by rw [← mul_sum, h1, mul_one], ?_⟩
    intro k
    rw [← mul_sum]
    rcases (he k).eq_or_lt with hk | hk
    · rw [hz k hk.symm, mul_zero, hk]
    · have := h2 k hk
      rw [mul_one_div, div_le_div_iff₀ hk hl] at this
      linarith

end Guess

/-! ### Rules enough for every join -/

section Rules

variable {P : Type*} [Add P] {k : ℕ}

/-- x beats every other alternative. `none` is the last alternative. -/
def CW (m : P → Option (Fin k) → Option (Fin k) → ℤ) (p : P) (x : Option (Fin k)) : Prop :=
  ∀ y, y ≠ x → 0 < m p x y

/-- x is the first alternative that the last one does not beat. -/
def First (m : P → Option (Fin k) → Option (Fin k) → ℤ) (p : P) (x : Fin k) : Prop :=
  0 ≤ m p (some x) none ∧ ∀ y < x, m p (some y) none < 0

variable {m : P → Option (Fin k) → Option (Fin k) → ℤ}

omit [Add P] in
lemma cw_unique (anti : ∀ p x y, m p x y = -m p y x) {p : P} {x y : Option (Fin k)}
    (hx : CW m p x) (hy : CW m p y) : x = y := by
  by_contra h
  have a := hx y (Ne.symm h)
  have b := hy x h
  rw [anti] at b
  omega

omit [Add P] in
lemma first_unique {p : P} {x y : Fin k} (hx : First m p x) (hy : First m p y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hy.2 x h; have := hx.1; omega
  · exact h
  · have := hx.2 y h; have := hy.1; omega

omit [Add P] in
lemma first_exists (anti : ∀ p x y, m p x y = -m p y x) {p : P} (h : ¬ CW m p none) :
    ∃ x, First m p x := by
  unfold CW at h
  push Not at h
  obtain ⟨y, hy, hle⟩ := h
  obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp hy
  have h0 : 0 ≤ m p (some x) none := by rw [anti]; omega
  obtain ⟨z, hz, hmin⟩ :=
    (wellFounded_lt (α := Fin k)).has_min {x | 0 ≤ m p (some x) none} ⟨x, h0⟩
  exact ⟨z, hz, fun y hy => not_le.mp fun hn => hmin y hn hy⟩

/-- **Proposition 16.** k rules for k + 1 alternatives. -/
theorem rules_suffice (hk : 2 ≤ k) (anti : ∀ p x y, m p x y = -m p y x)
    (add : ∀ p q x y, m (p + q) x y = m p x y + m q x y) :
    ∃ f : Fin k → P → Option (Fin k), (∀ i p x, CW m p x → f i p = x) ∧
      ∀ p q, ∃ i, f i p = f i q → f i (p + q) = f i p := by
  classical
  have : NeZero k := ⟨by omega⟩
  let f : Fin k → P → Option (Fin k) := fun i p =>
    if h : ∃ x, CW m p x then h.choose else
      if h : ∃ x, First m p x then some (h.choose + i) else none
  have fcw : ∀ i p x, CW m p x → f i p = x := fun i p x hx => by
    have h : ∃ x, CW m p x := ⟨x, hx⟩
    simp only [f, dite_eq_left h]
    exact cw_unique anti h.choose_spec hx
  have ffree : ∀ p, (¬ ∃ x, CW m p x) → ∃ x, First m p x ∧ ∀ i, f i p = some (x + i) := by
    intro p hp
    have h := first_exists anti (fun h => hp ⟨_, h⟩)
    exact ⟨h.choose, h.choose_spec, fun i => by simp only [f, dite_eq_right hp, dite_eq_left h]⟩
  -- a fixed winner on one side and all k different ones on the other
  have mixed : ∀ (x : Option (Fin k)) (y : Fin k), ∃ i, x ≠ some (y + i) := by
    intro x y
    by_contra hn
    push Not at hn
    have e := (hn 0).symm.trans (hn 1)
    have e' : (0 : Fin k) = 1 := add_left_cancel (Option.some.inj e)
    have := congrArg Fin.val e'
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine ⟨f, fcw, fun p q => ?_⟩
  by_cases hp : ∃ x, CW m p x
  · obtain ⟨x, hx⟩ := hp
    by_cases hq : ∃ y, CW m q y
    · obtain ⟨y, hy⟩ := hq
      refine ⟨0, fun h => ?_⟩
      rw [fcw 0 p x hx, fcw 0 q y hy] at h
      subst h
      rw [fcw 0 p x hx]
      exact fcw 0 _ x fun z hz => by rw [add]; exact add_pos (hx z hz) (hy z hz)
    · obtain ⟨y, -, hy⟩ := ffree q hq
      obtain ⟨i, hi⟩ := mixed x y
      exact ⟨i, fun h => absurd (by rw [← fcw i p x hx, h, hy]) hi⟩
  · obtain ⟨x, hx, fx⟩ := ffree p hp
    by_cases hq : ∃ y, CW m q y
    · obtain ⟨y, hy⟩ := hq
      obtain ⟨i, hi⟩ := mixed y x
      exact ⟨i, fun h => absurd (by rw [← fcw i q y hy, ← h, fx]) hi⟩
    · obtain ⟨y, hy, fy⟩ := ffree q hq
      by_cases hxy : x = y
      · subst hxy
        have hF : First m (p + q) x := ⟨by rw [add]; exact add_nonneg hx.1 hy.1,
          fun z hz => by rw [add]; exact add_neg (hx.2 z hz) (hy.2 z hz)⟩
        by_cases hw : ∃ z, CW m (p + q) z
        · obtain ⟨z, hz⟩ := hw
          cases z with
          | none =>
            have a := hz (some x) (by simp)
            rw [anti] at a
            have := hF.1
            omega
          | some z =>
            refine ⟨z - x, fun _ => ?_⟩
            rw [fcw _ _ _ hz, fx]
            simp
        · obtain ⟨z, hz, fz⟩ := ffree _ hw
          obtain rfl := first_unique hF hz
          exact ⟨0, fun _ => by rw [fz, fx]⟩
      · refine ⟨0, fun h => absurd ?_ hxy⟩
        rw [fx, fy] at h
        exact add_right_cancel (Option.some.inj h)

end Rules

end WhatEachSideSees
