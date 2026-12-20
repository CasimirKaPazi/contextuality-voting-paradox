/-
  Squares that are not flat, and steps open to manipulation: *Flat Squares: What a Product of Loops Keeps*
  (`notes/loops/flat-squares.md`, Section 5, Proposition 6), for rules of two voters on three alternatives.

  The six rankings stand around a hexagon, and the step from ranking k to ranking k + 1 exchanges two neighbours
  (`Symmetry/GlobalFormSP.lean`). A step is open to manipulation if the outcome changes at it otherwise than from the alternative
  lowered to the alternative raised.

  * `open_iff`: Proposition 6 (a). Such a step is one at which the voter gains by reporting the neighbouring
    ranking, at one of its two ends.
  * `flat_of_closed`, `count`: Proposition 6 (b). A square that is not flat has a step open to manipulation, so
    there are at most twice as many such squares as such steps.
  * `second`: Proposition 6 (c). The rule that takes the first voter's second choice has no square that is not
    flat and 18 of 72 steps open to manipulation.
  * `plurality_count`, `borda_count`: the numbers of the note for plurality and Borda's rule with ties by the
    alphabet, 2 squares and 4 steps, and 2 squares and 14 steps.
-/
module

public import Mathlib
public import Symmetry.GlobalFormSP

@[expose] public section

open Finset GlobalFormSP

namespace FlatOrOpen

/-- A rule of two voters on three alternatives. -/
abbrev Rule := Fin 6 → Fin 6 → Fin 3

/-- **Proposition 6 (a)**: a step is open to manipulation exactly when the voter gains by reporting the other
ranking at one of its two ends. -/
theorem open_iff : ∀ (k : Fin 6) (o o' : Fin 3), ¬ Perm k o o' ↔ pref k o' o ∨ pref (k + 1) o o' := by decide

/-- The step of the first voter from a to a + 1, the other reporting b, is open to manipulation. -/
def Open₁ (f : Rule) (a b : Fin 6) : Prop := ¬ Perm a (f a b) (f (a + 1) b)

/-- The step of the second voter from b to b + 1, the other reporting a, is open to manipulation. -/
def Open₂ (f : Rule) (a b : Fin 6) : Prop := ¬ Perm b (f a b) (f a (b + 1))

/-- The square at (a, b) is flat. -/
def FlatAt (f : Rule) (a b : Fin 6) : Prop :=
  d3 (f a b) (f (a + 1) b) + d3 (f (a + 1) b) (f (a + 1) (b + 1)) =
    d3 (f a b) (f a (b + 1)) + d3 (f a (b + 1)) (f (a + 1) (b + 1))

instance (f : Rule) (a b : Fin 6) : Decidable (Open₁ f a b) := by unfold Open₁; infer_instance
instance (f : Rule) (a b : Fin 6) : Decidable (Open₂ f a b) := by unfold Open₂; infer_instance
instance (f : Rule) (a b : Fin 6) : Decidable (FlatAt f a b) := by unfold FlatAt; infer_instance

/-- **Proposition 6 (b)**: a square none of whose four steps is open to manipulation is flat. -/
theorem flat_of_closed (f : Rule) (a b : Fin 6) (h1 : ¬ Open₁ f a b) (h2 : ¬ Open₁ f a (b + 1))
    (h3 : ¬ Open₂ f a b) (h4 : ¬ Open₂ f (a + 1) b) : FlatAt f a b :=
  square_fin a b _ _ _ _ (not_not.1 h1) (not_not.1 h2) (not_not.1 h3) (not_not.1 h4)

/-- The number of squares that are not flat. -/
def bent (f : Rule) : ℕ := ∑ a, ∑ b, if FlatAt f a b then 0 else 1

/-- The number of steps open to manipulation. -/
def opens (f : Rule) : ℕ :=
  (∑ a, ∑ b, if Open₁ f a b then 1 else 0) + ∑ a, ∑ b, if Open₂ f a b then 1 else 0

/-- **Proposition 6 (b), the count**: each step lies in two squares. -/
theorem count (f : Rule) : bent f ≤ 2 * opens f := by
  have key : ∀ a b, (if FlatAt f a b then 0 else 1) ≤
      ((if Open₁ f a b then 1 else 0) + (if Open₁ f a (b + 1) then 1 else 0)) +
        ((if Open₂ f a b then 1 else 0) + if Open₂ f (a + 1) b then 1 else 0) := fun a b => by
    by_cases h1 : Open₁ f a b
    · simp only [h1, ite_true]; split_ifs <;> omega
    by_cases h2 : Open₁ f a (b + 1)
    · simp only [h2, ite_true]; split_ifs <;> omega
    by_cases h3 : Open₂ f a b
    · simp only [h3, ite_true]; split_ifs <;> omega
    by_cases h4 : Open₂ f (a + 1) b
    · simp only [h4, ite_true]; split_ifs <;> omega
    · simp [flat_of_closed f a b h1 h2 h3 h4]
  have h := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => key a b
  simp only [sum_add_distrib] at h
  have e1 : ∀ a, ∑ b, (if Open₁ f a (b + 1) then 1 else 0) = ∑ b, if Open₁ f a b then 1 else 0 := fun a =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) fun b => if Open₁ f a b then 1 else 0
  have e2 : ∑ a, ∑ b, (if Open₂ f (a + 1) b then 1 else 0) = ∑ a, ∑ b, if Open₂ f a b then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) fun a => ∑ b, if Open₂ f a b then 1 else 0
  simp only [e1, e2] at h
  unfold bent opens
  omega

/-! ### The rules of the note -/

/-- The first voter's second choice. -/
def secondChoice : Rule := fun a _ => if rpos a 0 = 1 then 0 else if rpos a 1 = 1 then 1 else 2

/-- **Proposition 6 (c).** -/
theorem second : bent secondChoice = 0 ∧ opens secondChoice = 18 := by decide +kernel

/-- Plurality, ties by the alphabet. -/
def plurality : Rule := fun a b => min (top a) (top b)

theorem plurality_count : bent plurality = 2 ∧ opens plurality = 4 := by decide +kernel

/-- Borda's rule, ties by the alphabet: the least sum of places. -/
def borda : Rule := fun a b =>
  let s := fun x => rpos a x + rpos b x
  if s 0 ≤ s 1 ∧ s 0 ≤ s 2 then 0 else if s 1 ≤ s 2 then 1 else 2

theorem borda_count : bent borda = 2 ∧ opens borda = 14 := by decide +kernel

end FlatOrOpen
