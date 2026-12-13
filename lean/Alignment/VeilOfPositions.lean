/-
  The proposition of Section 3.3 of *Cooperation and Regard*
  (`notes/alignment/cooperation-and-regard.md`): voters who do not know which position is
  theirs have one goal, and what follows for an agreement on sincere voting.

  Setting. Voters ι, outcomes X, utilities `u i x`. Behind the veil a voter is assigned a
  position by a permutation of the voters drawn evenly; `veil u i x` is the sum over all
  permutations σ of u (σ i) x, which is the expected utility of voter i up to the factor n!.

  * `veil_eq`: all voters have the same goal behind the veil.
  * `card_smul_veil`: n times that goal is n! times the total utility.
  * `veil_le_of_total_le`: so an outcome with the larger total utility is at least as good
    for every voter behind the veil.
  * `veil_max_of_total_max`: an outcome that maximises the total utility is best for every
    voter behind the veil. For a rule that elects the alternative with the largest total
    score, and voters whose utilities are the scores, this is the sincere winner.

  Not here: the computations on voting rules (`scripts/strategy/sincere_voting_dilemma.py`).
-/

module

public import Mathlib

@[expose] public section

namespace VeilOfPositions

open Finset

variable {ι X : Type} [Fintype ι] [DecidableEq ι]

/-- The goal of voter i behind the veil, up to the factor n!. -/
def veil (u : ι → X → ℝ) (i : ι) (x : X) : ℝ := ∑ σ : Equiv.Perm ι, u (σ i) x

/-- **Behind the veil all voters have the same goal.** -/
theorem veil_eq (u : ι → X → ℝ) (i k : ι) (x : X) : veil u i x = veil u k x := by
  unfold veil
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i k)) _ _ fun σ => ?_
  simp

/-- n times the goal behind the veil is n! times the total utility. -/
theorem card_smul_veil (u : ι → X → ℝ) (i : ι) (x : X) :
    (Fintype.card ι : ℝ) * veil u i x = (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ j, u j x := by
  have h1 : ∑ k : ι, veil u k x = (Fintype.card ι : ℝ) * veil u i x := by
    rw [sum_congr rfl fun k _ => veil_eq u k i x, sum_const, card_univ, nsmul_eq_mul]
  have h2 : ∑ k : ι, veil u k x = (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ j, u j x := by
    unfold veil
    rw [sum_comm]
    have : ∀ σ : Equiv.Perm ι, ∑ k, u (σ k) x = ∑ j, u j x := fun σ =>
      Equiv.sum_comp σ fun j => u j x
    rw [sum_congr rfl fun σ _ => this σ, sum_const, card_univ, nsmul_eq_mul]
  rw [← h1, h2]

/-- An outcome with the larger total utility is at least as good for every voter behind the
veil. -/
theorem veil_le_of_total_le [Nonempty ι] (u : ι → X → ℝ) {x y : X}
    (h : ∑ j, u j y ≤ ∑ j, u j x) (i : ι) : veil u i y ≤ veil u i x := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) ≤ Fintype.card (Equiv.Perm ι) := by positivity
  have ex := card_smul_veil u i x
  have ey := card_smul_veil u i y
  have : (Fintype.card ι : ℝ) * veil u i y ≤ (Fintype.card ι : ℝ) * veil u i x := by
    rw [ex, ey]; exact mul_le_mul_of_nonneg_left h hp
  exact le_of_mul_le_mul_left this hn

/-- An outcome that maximises the total utility is best for every voter behind the veil. -/
theorem veil_max_of_total_max [Nonempty ι] (u : ι → X → ℝ) {x : X}
    (h : ∀ y, ∑ j, u j y ≤ ∑ j, u j x) (i : ι) (y : X) : veil u i y ≤ veil u i x :=
  veil_le_of_total_le u (h y) i

end VeilOfPositions
