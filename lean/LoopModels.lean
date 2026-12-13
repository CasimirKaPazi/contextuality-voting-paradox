/-
  *Runs, Models and Grounds of a Loop* (`notes/loops/runs-models-grounds.md`), Section 4,
  Proposition 5 and Theorem 6.

  Setting. One finite value set `V` for all variables. A model of a loop of n contexts is a
  family `e i : V → V → ℝ` of distributions on consecutive pairs. A path is a function
  `Fin (n + 1) → V`; it returns if its last value is its first.

  * `first_marginal`, `second_marginal`, `closes`: channels `K i` (rows summing to one) and
    lotteries with `π (i + 1) = π i · K i` give distributions `π i x * K i x y` whose
    marginals are `π i` and `π (i + 1)`; if `π n = π 0`, that is, if the product of the
    channels leaves `π 0` in place, the last marginal is the first, so they form a model of
    the loop.
  * `PathLaw e P`: `P` is a law of paths with `e i` on the i-th consecutive pair.
    `BelowModel e ν`: `ν` is non-negative, supported on returning paths, and its marginals lie
    below the model; such a `ν` is a subdistribution on global assignments of the loop.
  * `returning_below`: the part of a path law on the returning paths is below the model.
    `returning_mass`: its mass is the probability of return. So the noncontextual fraction is
    at least the probability that a run returns, for every path law.
  * `glue`: two non-negative tables f(x, y) and g(y, z) with the same weights on y are the
    marginals of f(x, y) g(y, z) / m(y). This is the step by which a family of distributions
    along a line, with equal marginals on shared variables, has a joint law; the converse
    inequality in the note is proved from it by hand and is not formalised.
-/

module

public import Mathlib

@[expose] public section

namespace LoopModels

open Finset

variable {V : Type*} [Fintype V]

/-! ### Channels with a lottery left in place -/

theorem first_marginal (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ) (hK : ∀ i x, ∑ y, K i x y = 1)
    (i : ℕ) (x : V) : ∑ y, π i x * K i x y = π i x := by
  rw [← Finset.mul_sum, hK, mul_one]

theorem second_marginal (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ)
    (hπ : ∀ i y, π (i + 1) y = ∑ x, π i x * K i x y) (i : ℕ) (y : V) :
    ∑ x, π i x * K i x y = π (i + 1) y := (hπ i y).symm

/-- If the lottery is left in place once around, the last marginal is the first. -/
theorem closes (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ)
    (hπ : ∀ i y, π (i + 1) y = ∑ x, π i x * K i x y) (n : ℕ) (hst : π (n + 1) = π 0) (y : V) :
    ∑ x, π n x * K n x y = π 0 y := by
  rw [← hπ, hst]

/-! ### Paths and the part that returns -/

variable [DecidableEq V] {n : ℕ}

/-- `P` is a law of paths with `e i` on the i-th consecutive pair. -/
def PathLaw (e : Fin n → V → V → ℝ) (P : (Fin (n + 1) → V) → ℝ) : Prop :=
  (∀ p, 0 ≤ P p) ∧
    ∀ i a b, (∑ p, if p i.castSucc = a ∧ p i.succ = b then P p else 0) = e i a b

/-- A subdistribution on returning paths whose marginals lie below the model. -/
def BelowModel (e : Fin n → V → V → ℝ) (ν : (Fin (n + 1) → V) → ℝ) : Prop :=
  (∀ p, 0 ≤ ν p) ∧ (∀ p, ν p ≠ 0 → p (Fin.last n) = p 0) ∧
    ∀ i a b, (∑ p, if p i.castSucc = a ∧ p i.succ = b then ν p else 0) ≤ e i a b

/-- The part of a path law on the paths that return. -/
def returning (P : (Fin (n + 1) → V) → ℝ) : (Fin (n + 1) → V) → ℝ :=
  fun p => if p (Fin.last n) = p 0 then P p else 0

theorem returning_below {e : Fin n → V → V → ℝ} {P : (Fin (n + 1) → V) → ℝ}
    (h : PathLaw e P) : BelowModel e (returning P) := by
  refine ⟨fun p => ?_, fun p hp => ?_, fun i a b => ?_⟩
  · unfold returning; split_ifs
    · exact h.1 p
    · exact le_refl 0
  · unfold returning at hp
    by_contra hne
    exact hp (by simp [hne])
  · rw [← h.2 i a b]
    apply Finset.sum_le_sum
    intro p _
    unfold returning
    split_ifs
    · exact le_refl _
    · exact h.1 p
    · exact le_refl _

/-- The mass of the returning part is the probability of return. -/
theorem returning_mass (P : (Fin (n + 1) → V) → ℝ) :
    ∑ p, returning P p = ∑ p, if p (Fin.last n) = p 0 then P p else 0 := rfl

/-! ### Gluing along a shared variable -/

/-- Two non-negative tables with the same weights on the shared variable are the marginals of
one table on all three. -/
theorem glue {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → ℝ) (g : Y → Z → ℝ) (hf : ∀ x y, 0 ≤ f x y) (hg : ∀ y z, 0 ≤ g y z)
    (hm : ∀ y, ∑ x, f x y = ∑ z, g y z) :
    (∀ x y, ∑ z, f x y * g y z / (∑ x', f x' y) = f x y) ∧
      (∀ y z, ∑ x, f x y * g y z / (∑ x', f x' y) = g y z) ∧
      ∀ x y z, 0 ≤ f x y * g y z / (∑ x', f x' y) := by
  have hm0 : ∀ y, 0 ≤ ∑ x', f x' y := fun y => Finset.sum_nonneg fun x _ => hf x y
  refine ⟨fun x y => ?_, fun y z => ?_, fun x y z => ?_⟩
  · by_cases h0 : ∑ x', f x' y = 0
    · have hx : f x y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hf x' y).1 h0 x (Finset.mem_univ x)
      simp [h0, hx]
    · rw [← Finset.sum_div, ← Finset.mul_sum, ← hm y]
      field_simp
  · by_cases h0 : ∑ x', f x' y = 0
    · have hz : g y z = 0 := by
        have h0' : ∑ z', g y z' = 0 := by rw [← hm y]; exact h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => hg y z').1 h0' z (Finset.mem_univ z)
      simp [h0, hz]
    · rw [← Finset.sum_div, ← Finset.sum_mul]
      field_simp
  · exact div_nonneg (mul_nonneg (hf x y) (hg y z)) (hm0 y)

end LoopModels
