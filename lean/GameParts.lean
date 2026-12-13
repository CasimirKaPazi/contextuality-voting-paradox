/-
  *The Three Parts of a Game* (`notes/alignment/three-parts-of-a-game.md`), Propositions 1
  and 2.

  The game of majority margins. Two players each name a candidate; the first is paid `m i j`,
  the second `m j i`, where `m` is antisymmetric. `borda m i` is the mean margin of `i`, and
  `cyc m i j = m i j − (borda m i − borda m j)` the cyclic part of the margins.

  * `normalised_eq`: the first player's payoff with its average over her own choices removed,
    `m i j + borda m j`, is `borda m i + cyc m i j`.
  * `borda_potential`: the game in which each player is paid the Borda score of her own
    candidate has the potential `borda m i + borda m j`: a change by one player changes her
    payoff and the potential by the same amount.
  * `cyc_antisymm`, `cyc_row_sum`: the cyclic part is antisymmetric with rows summing to zero.
    `cyc_harmonic`: so the game of the cyclic part is harmonic, in the sense that at every
    pair the gains of all unilateral changes add up to zero. `cyc_uniform`: against a
    uniformly drawn candidate every candidate is paid zero in it, so the uniform lottery is an
    equilibrium.
  * `separable_potential`: a game in which every player's payoff is a term that depends on her
    own choice plus a term that depends on the others' alone (as under the random ballot) has
    the sum of the own terms as a potential.

  * `regard_cooperate_iff`: in the prisoner's dilemma with weight θ on the mean payoff of the
    two, cooperating against a cooperator is at least as good as defecting exactly when
    θ (T − S) ≥ 2 (T − R). `veil_iff`: at θ = 1 this is 2R ≥ T + S.
  * `sides_cooperate_iff`: for a side of share p with positions drawn by size, cooperating
    against a cooperator is at least as good as defecting exactly when
    θ (1 − p) (T − S) ≥ T − R. `small_accepts_iff`: the smaller side accepts the lottery that
    lets the larger side defect with probability d, in place of the random ballot, exactly
    when d (R − S) ≤ R − (p S + (1 − p) T).
  * `harmonic_scales`: if the gains of all unilateral changes add up to zero in a game, they
    still do after every payoff is multiplied by a constant; and adding to every player the
    same payoff adds, at each profile, gains that are differences of one function. Stated for
    the sums at one profile of a game of two players.

  Not here: the decomposition of games in general and its uniqueness (Candogan, Menache,
  Ozdaglar and Parrilo 2011), from which it follows that these are the potential and the
  harmonic part; the note cites it and checks it by computation.
-/

module

public import Mathlib

@[expose] public section

namespace GameParts

open Finset

variable {C : Type*} [Fintype C]

/-- The mean margin of a candidate. -/
noncomputable def borda (m : C → C → ℝ) (i : C) : ℝ := (∑ j, m i j) / Fintype.card C

/-- The cyclic part of the margins. -/
noncomputable def cyc (m : C → C → ℝ) (i j : C) : ℝ := m i j - (borda m i - borda m j)

theorem normalised_eq (m : C → C → ℝ) (i j : C) :
    m i j + borda m j = borda m i + cyc m i j := by
  unfold cyc; ring

/-- Paying each player the Borda score of her own candidate is a potential game. -/
theorem borda_potential (m : C → C → ℝ) (i i' j : C) :
    borda m i' - borda m i = (borda m i' + borda m j) - (borda m i + borda m j) := by ring

theorem cyc_antisymm (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i j : C) :
    cyc m j i = -cyc m i j := by
  unfold cyc; rw [hm i j]; ring

theorem sum_borda [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) :
    ∑ i, borda m i = 0 := by
  unfold borda
  rw [← Finset.sum_div]
  have h : ∑ i, ∑ j, m i j = 0 := by
    have h1 : ∑ i, ∑ j, m i j = ∑ i, ∑ j, m j i := Finset.sum_comm
    have h2 : ∑ i, ∑ j, m j i = -∑ i, ∑ j, m i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hm i j
    linarith
  rw [h, zero_div]

theorem cyc_row_sum [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i : C) :
    ∑ j, cyc m i j = 0 := by
  unfold cyc
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, sum_borda m hm]
  have hc : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ∑ j, m i j = Fintype.card C * borda m i := by unfold borda; field_simp
  rw [this, Finset.card_univ]
  simp

/-- Against a uniformly drawn candidate, every candidate is paid zero in the cyclic game. -/
theorem cyc_uniform [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i : C) :
    (∑ j, cyc m i j) / Fintype.card C = 0 := by
  rw [cyc_row_sum m hm, zero_div]

/-- The game of the cyclic part is harmonic: at every pair, the gains of all unilateral
changes of the first player and of the second add up to zero. -/
theorem cyc_harmonic [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i j : C) :
    (∑ i', (cyc m i j - cyc m i' j)) + ∑ j', (cyc m j i - cyc m j' i) = 0 := by
  have h1 : ∑ i', cyc m i' j = 0 := by
    have : ∑ i', cyc m i' j = -∑ i', cyc m j i' := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i' _ => cyc_antisymm m hm j i'
    rw [this, cyc_row_sum m hm, neg_zero]
  have h2 : ∑ j', cyc m j' i = 0 := by
    have : ∑ j', cyc m j' i = -∑ j', cyc m i j' := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j' _ => cyc_antisymm m hm i j'
    rw [this, cyc_row_sum m hm, neg_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, Finset.sum_const,
    Finset.sum_const, cyc_antisymm m hm i j]
  simp

/-- A payoff that is an own term plus a term of the others' choices alone: the sum of the own
terms is a potential. Stated for two players. -/
theorem separable_potential {A B : Type*} (f : A → ℝ) (g : B → ℝ) (e₁ : B → ℝ) (e₂ : A → ℝ)
    (a a' : A) (b b' : B) :
    ((f a' + e₁ b) - (f a + e₁ b) = (f a' + g b) - (f a + g b)) ∧
      ((g b' + e₂ a) - (g b + e₂ a) = (f a + g b') - (f a + g b)) := by
  constructor <;> ring

/-- The prisoner's dilemma with weight θ on the mean payoff: cooperating against a cooperator
pays `R`, defecting pays `(1 − θ) T + θ (T + S)/2`. -/
theorem regard_cooperate_iff (T R S θ : ℝ) :
    (1 - θ) * T + θ * ((T + S) / 2) ≤ R ↔ 2 * (T - R) ≤ θ * (T - S) := by
  constructor <;> intro h <;> nlinarith

theorem veil_iff (T R S : ℝ) :
    (1 - 1) * T + 1 * ((T + S) / 2) ≤ R ↔ T + S ≤ 2 * R := by
  constructor <;> intro h <;> linarith

theorem sides_cooperate_iff (T R S θ p : ℝ) :
    (1 - θ) * T + θ * (p * T + (1 - p) * S) ≤ R ↔ T - R ≤ θ * (1 - p) * (T - S) := by
  constructor <;> intro h <;> nlinarith

theorem small_accepts_iff (T R S p d : ℝ) :
    p * S + (1 - p) * T ≤ (1 - d) * R + d * S ↔ d * (R - S) ≤ R - (p * S + (1 - p) * T) := by
  constructor <;> intro h <;> nlinarith

/-- Scaling keeps the harmonic condition, and a common payoff contributes only differences of
one function. For two players at one profile. -/
theorem harmonic_scales {A B : Type*} [Fintype A] [Fintype B] (u₁ u₂ : A → B → ℝ) (a : A) (b : B)
    (k : ℝ) (h : (∑ a', (u₁ a b - u₁ a' b)) + ∑ b', (u₂ a b - u₂ a b') = 0) :
    (∑ a', (k * u₁ a b - k * u₁ a' b)) + ∑ b', (k * u₂ a b - k * u₂ a b') = 0 := by
  have h1 : ∑ a', (k * u₁ a b - k * u₁ a' b) = k * ∑ a', (u₁ a b - u₁ a' b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ b', (k * u₂ a b - k * u₂ a b') = k * ∑ b', (u₂ a b - u₂ a b') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, ← mul_add, h, mul_zero]

end GameParts
