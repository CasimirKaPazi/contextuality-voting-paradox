module

public import Mathlib

@[expose] public section

/-!
# A total for maps with cuts

The statements of *Where the Fixed Point Goes* (`notes/loops/where-the-fixed-point-goes.md`),
Section 3b, for maps of an interval to itself with no assumption of continuity.

* `crossing` (Proposition 11): any map `f` with `a ≤ f a` and `f b ≤ b` has a point `c` of the
  interval near which, as near as one likes, `f` is at or above the diagonal at one point and at
  or below it at another. So `c` is fixed, or the map jumps across the diagonal at `c`.
* `index_sum` (Proposition 12, the count): signs that start at `+1` and end at `-1`, with no
  zero between, change downwards once more than upwards.
-/

namespace Cuts

/-- **Proposition 11.** A map of an interval that starts at or above the diagonal and ends at or
below it, however it jumps, has a point at which it passes the diagonal. -/
theorem crossing (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (ha : a ≤ f a) (hb : f b ≤ b) :
    ∃ c ∈ Set.Icc a b, ∀ ε > 0,
      (∃ x ∈ Set.Icc a b, |x - c| < ε ∧ x ≤ f x) ∧ (∃ y ∈ Set.Icc a b, |y - c| < ε ∧ f y ≤ y) := by
  set S : Set ℝ := {x | x ∈ Set.Icc a b ∧ x ≤ f x} with hS
  have hne : S.Nonempty := ⟨a, ⟨le_refl a, hab⟩, ha⟩
  have hbd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hc1 : a ≤ sSup S := le_csSup hbd ⟨⟨le_refl a, hab⟩, ha⟩
  have hc2 : sSup S ≤ b := csSup_le hne fun x hx => hx.1.2
  refine ⟨sSup S, ⟨hc1, hc2⟩, fun ε hε => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
    refine ⟨x, hx.1, ?_, hx.2⟩
    have := le_csSup hbd hx
    rw [abs_lt]; constructor <;> linarith
  · rcases eq_or_lt_of_le hc2 with h | h
    · refine ⟨b, ⟨hab, le_refl b⟩, ?_, hb⟩
      rw [h]; simpa using hε
    · set y := min b (sSup S + ε / 2) with hy
      have hy1 : sSup S < y := lt_min h (by linarith)
      have hy2 : y ≤ b := min_le_left _ _
      have hy3 : y ≤ sSup S + ε / 2 := min_le_right _ _
      refine ⟨y, ⟨by linarith, hy2⟩, ?_, ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · by_contra hcon
        have : y ∈ S := ⟨⟨by linarith, hy2⟩, le_of_lt (not_le.mp hcon)⟩
        exact absurd (le_csSup hbd this) (not_le.mpr hy1)

/-- **Proposition 12**, the count. Along a list of signs `+1` and `-1`, half the sum of the
changes from each to the next is half of first minus last: one if the list starts at `+1` and
ends at `-1`. -/
theorem index_sum (s : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (s i - s (i + 1)) = s 0 - s n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

end Cuts
