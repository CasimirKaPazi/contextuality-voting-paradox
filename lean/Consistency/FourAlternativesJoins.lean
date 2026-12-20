/-
  Four alternatives: the join inequality for the lottery rule of `FourAlternativesRules.lean` on six counts, for first
  parts of three and four voters, and all sizes together (`joins_all`).
-/
module

public import Mathlib
public import Consistency.FourAlternativesTables

@[expose] public section

namespace FourAlternatives

lemma j32 : ∀ i < 4, checkJ 3 2 i = true := by decide +kernel
lemma j33 : ∀ i < 4, checkJ 3 3 i = true := by decide +kernel
lemma j42a : ∀ i < 3, checkJ 4 2 i = true := by decide +kernel
lemma j42b : checkJ 4 2 3 = true := by decide +kernel
lemma j42c : checkJ 4 2 4 = true := by decide +kernel

lemma joins_all {s t i : ℕ} (hs : 0 < s) (ht : 0 < t) (hst : s + t ≤ 6) (hi : i < s + 1) : checkJ s t i = true := by
  obtain rfl | ht1 : t = 1 ∨ 1 < t := by omega
  · exact j1 s (by omega) i hi
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 1 ∧ t = 2) ∨ (s = 1 ∧ t = 3) ∨ (s = 1 ∧ t = 4) ∨ (s = 1 ∧ t = 5) ∨
      (s = 2 ∧ t = 2) ∨ (s = 2 ∧ t = 3) ∨ (s = 2 ∧ t = 4) ∨ (s = 3 ∧ t = 2) ∨ (s = 3 ∧ t = 3) ∨ (s = 4 ∧ t = 2) := by
    omega
  · exact j12 i hi
  · exact j13 i hi
  · exact j14 i hi
  · exact j15 i hi
  · exact j22 i hi
  · exact j23 i hi
  · exact j24 i hi
  · exact j32 i hi
  · exact j33 i hi
  · obtain h | rfl | rfl : i < 3 ∨ i = 3 ∨ i = 4 := by omega
    exacts [j42a i h, j42b, j42c]

end FourAlternatives
