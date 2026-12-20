/-
  Four alternatives: participation for the lottery rule of `FourAlternativesRules.lean` on six counts (`ext_all`), and
  consistency and participation for the deterministic rule (`black_all`, `black_ext`).
-/
module

public import Mathlib
public import Consistency.FourAlternativesJoins

@[expose] public section

namespace FourAlternatives

lemma e5a : checkE 5 0 = true := by decide +kernel
lemma e5b : checkE 5 1 = true := by decide +kernel
lemma e5c : checkE 5 2 = true := by decide +kernel
lemma e5d : checkE 5 3 = true := by decide +kernel
lemma e5e : checkE 5 4 = true := by decide +kernel
lemma e5f : checkE 5 5 = true := by decide +kernel

lemma ext_all {s i : ℕ} (hs : s < 6) (hi : i < s + 1) : checkE s i = true := by
  obtain h | rfl | rfl : s < 4 ∨ s = 4 ∨ s = 5 := by omega
  · exact e0 s h i hi
  · obtain h | rfl | rfl | rfl : i < 2 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    exacts [e4a i h, e4b, e4c 0 (by omega), e4c 1 (by omega)]
  · obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    exacts [e5a, e5b, e5c, e5d, e5e, e5f]

lemma black_a : ∀ s < 3, 0 < s → ∀ t < 5 - s, s ≤ t → checkB 0 s t = true := by decide +kernel
lemma black_b : ∀ s < 3, 0 < s → ∀ t < 5 - s, s ≤ t → checkB 1 s t = true := by decide +kernel
lemma black_c : ∀ s < 3, 0 < s → ∀ t < 5 - s, s ≤ t → checkB 2 s t = true := by decide +kernel
lemma black_d : ∀ s < 3, 0 < s → ∀ t < 5 - s, s ≤ t → checkB 3 s t = true := by decide +kernel

lemma black_all (w : Fin 4) : ∀ s < 3, 0 < s → ∀ t < 5 - s, s ≤ t → checkB w s t = true := by
  have c : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by revert w; decide
  rcases c with rfl | rfl | rfl | rfl
  exacts [black_a, black_b, black_c, black_d]

lemma p0 : ∀ s < 3, ∀ i < s + 1, checkP s i = true := by decide +kernel
lemma p3a : checkP 3 0 = true := by decide +kernel
lemma p3b : checkP 3 1 = true := by decide +kernel
lemma p3c : checkP 3 2 = true := by decide +kernel
lemma p3d : checkP 3 3 = true := by decide +kernel

lemma black_ext {s i : ℕ} (hs : s < 4) (hi : i < s + 1) : checkP s i = true := by
  obtain h | rfl : s < 3 ∨ s = 3 := by omega
  · exact p0 s h i hi
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    exacts [p3a, p3b, p3c, p3d]

end FourAlternatives
