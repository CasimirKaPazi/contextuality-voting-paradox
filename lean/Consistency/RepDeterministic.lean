/-
  *Representative Consistency with Lotteries* (`papers/drafts/representative-consistency-with-lotteries.md`),
  Corollary 2 (2), from Theorem 1: the deterministic rules with the support condition and representative
  consistency are the priority rules.

  * `cor2_deterministic`: a deterministic rule with these properties elects, at every non-empty profile,
    the highest alternative voted for in one fixed order.
  * `prio_fam`, `prio_isRule`: conversely, these rules belong to the family, with every alternative in
    the chain, and so are consistent.

  The statement is Corollary 1 of Chambers (2008); the proof here goes through the classification of
  lottery rules.
-/
module

public import Mathlib
public import Consistency.RepConsistency

@[expose] public section

open Finset

namespace RepConsistency

variable {X : Type} [Fintype X] [DecidableEq X]

open Classical in
/-- **Corollary 2 (2).** A deterministic rule with the support condition and representative consistency is
a priority rule. -/
theorem cor2_deterministic {f : (X → ℕ) → X → ℝ} (R : IsRule f)
    (hd : ∀ k, 0 < size k → ∀ x, f k x = 0 ∨ f k x = 1) :
    ∃ ρ : X → ℕ, Function.Injective ρ ∧ ∀ k : X → ℕ, 0 < size k → ∀ z,
      f k z = if IsTop ρ k z then 1 else 0 := by
  refine ⟨place f, place_inj R, fun k hk z => ?_⟩
  by_cases hc : ChainVoted (place f) (chainLen f) k
  · rw [thm1_eq R k hk z]
    unfold fam
    rw [ite_eq_left hc]
  · -- no alternative of the chain has a vote, and then only one alternative has any
    have hout : ∀ y, 0 < k y → ¬ InChain f y := fun y hy hin =>
      hc ⟨y, (chain_iff R y).1 hin, hy⟩
    have hone : ∀ a b, 0 < k a → 0 < k b → a = b := by
      intro a b ha hb
      by_contra hab
      rcases hd (e a + e b) (by simp only [size_add, size_e]; norm_num) a with h | h
      · exact hout b hb ⟨a, Ne.symm hab, by rw [q_swap R hab, q, h, sub_zero]⟩
      · exact hout a ha ⟨b, hab, h⟩
    by_cases hz : 0 < k z
    · have htop : IsTop (place f) k z := ⟨hz, fun y hy => by rw [hone z y hz hy]⟩
      rw [ite_eq_left htop, ← R.sum k hk]
      refine (sum_eq_single z (fun y _ hy => R.supp k y ?_) fun h => absurd (mem_univ z) h).symm
      by_contra h0
      exact hy (hone y z (Nat.pos_of_ne_zero h0) hz)
    · rw [ite_eq_right fun h => hz h.1, R.supp k z (by omega)]

omit [DecidableEq X] in
open Classical in
/-- The priority rule of an order is the member of the family whose chain has all alternatives. -/
theorem prio_fam {ρ : X → ℕ} {t : ℕ} (ht : ∀ x, ρ x < t) (r : ℝ) {k : X → ℕ} (hk : 0 < size k)
    (z : X) : fam ρ t r k z = if IsTop ρ k z then 1 else 0 := by
  obtain ⟨u, hu⟩ := exists_top_of_size (ρ := ρ) hk
  unfold fam
  rw [ite_eq_left (show ChainVoted ρ t k from ⟨u, ht u, hu.1⟩)]

/-- So every priority rule, in this form, satisfies the two conditions. -/
theorem prio_isRule {ρ : X → ℕ} (hρ : Function.Injective ρ) (t : ℕ) : IsRule (fam ρ t 1) :=
  fam_isRule hρ zero_le_one le_rfl t

end RepConsistency
