/-
  The game of K namers has a symmetric equilibrium for every K, so the urn with K draws has a resting point that is
  a stable lottery: *An Urn with K Draws* (`notes/alignment/urn-with-samples.md`), the existence in Propositions 1 (b)
  and 3 (a), with `UrnDraws.lean`. It follows from the covering lemma for the simplex (`SimplexCover.lean`).

  * `exists_eq`: a lottery p with W_a(p) ≤ 1/K for every a, at which the urn rests. `exists_stable`: so there is a
    lottery of which K − 1 draws are a stable lottery.
  * `exists_random`: the same for a number of names drawn at random.
-/
module

public import Mathlib
public import Alignment.SimplexCover
public import Alignment.UrnDraws

@[expose] public section

open Finset

namespace UrnDraws

open PairLottery

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]

omit [DecidableEq C] in
lemma WW_cont [DecidableEq C] (r : V → C → ℕ) (n : ℕ) (a : C) : Continuous fun p => WW r p n a := by
  unfold WW win pr
  fun_prop

/-- **Proposition 1 (b), existence**: for every number K = n + 1 of namers there is a symmetric equilibrium, and the
urn rests there. -/
theorem exists_eq [Nonempty C] [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) (n : ℕ) :
    ∃ p, IsEq r p n ∧ ∀ a, FF r p (n + 1) a = p a := by
  obtain ⟨p, hp, h⟩ := SimplexCover.equilibrium (W := fun a p => WW r p n a) fun a =>
    (WW_cont r n a).continuousOn
  have hl : IsLot p := hp
  have he : IsEq r p n := ⟨hl, fun a => (h a).trans_eq (total_win hr hl n)⟩
  exact ⟨p, he, rests hr he⟩

/-- So some lottery is such that n draws from it are a stable lottery. -/
theorem exists_stable [Nonempty C] [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) (n : ℕ) :
    ∃ p, IsLot p ∧ ∀ a, beats r p n a ≤ 1 / (n + 1) := by
  obtain ⟨p, h, -⟩ := exists_eq hr n
  exact ⟨p, h.1, prop2b h⟩

/-- **Proposition 3 (a), existence**: the same for a number of names drawn from N with chances ρ. -/
theorem exists_random [Nonempty C] [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v))
    (N : Finset ℕ) (ρ : ℕ → ℝ) : ∃ p, IsLot p ∧ ∀ a, WR r p N ρ a ≤ inv N ρ := by
  obtain ⟨p, hp, h⟩ := SimplexCover.equilibrium (W := fun a p => WR r p N ρ a) fun a => by
    unfold WR
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul (WW_cont r n a)).continuousOn
  exact ⟨p, hp, fun a => (h a).trans_eq (prop3a hr hp N ρ)⟩

end UrnDraws
