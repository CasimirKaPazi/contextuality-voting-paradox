/-
  The arithmetic of *What Amplitudes Hold* (`notes/loops/what-amplitudes-hold.md`),
  Proposition 2: how often two readings of one unsharp question can differ.

  A question of sharpness η has the effects E₊ and E₋ with the values (1 ± η)/2
  on the two answers of a sharp question. Two readings differ with the chance
  2⟨D⟩, where D lies below E₊ and below E₋. If D has the value c on a state
  that gives the sharp answers the chances p and 1 − p, then "below E±" says
  c (2p/(1 ± η) + 2(1 − p)/(1 ∓ η)) ≤ 1.

  * `differ_le`: from these two conditions, 2c ≤ 1 − η²;
  * `differ_reached`: at p = 1/2 the value c = (1 − η²)/2 meets both with equality;
  * `commuting_le`: if D is below both values at one answer, 2d ≤ 1 − η.

  What is not here: the operators themselves, and that "below E±" for a multiple
  of a projection onto a state is the condition above.
-/

module

public import Mathlib.Tactic

@[expose] public section

namespace UnsharpReadings

/-- Two readings of a question of sharpness η differ with chance at most 1 − η². -/
theorem differ_le (η c p : ℝ) (h0 : 0 ≤ η) (h1 : η < 1)
    (hp : c * (2 * p / (1 + η) + 2 * (1 - p) / (1 - η)) ≤ 1)
    (hm : c * (2 * p / (1 - η) + 2 * (1 - p) / (1 + η)) ≤ 1) : 2 * c ≤ 1 - η ^ 2 := by
  have ha : (0 : ℝ) < 1 + η := by linarith
  have hb : (0 : ℝ) < 1 - η := by linarith
  have hab : (0 : ℝ) < (1 + η) * (1 - η) := mul_pos ha hb
  have key : c * (2 * p / (1 + η) + 2 * (1 - p) / (1 - η)) +
      c * (2 * p / (1 - η) + 2 * (1 - p) / (1 + η)) = 4 * c / ((1 + η) * (1 - η)) := by
    field_simp
    ring
  have h2 : 4 * c / ((1 + η) * (1 - η)) ≤ 2 := by rw [← key]; linarith
  rw [div_le_iff₀ hab] at h2
  nlinarith

/-- The bound is met at p = 1/2. -/
theorem differ_reached (η : ℝ) (h0 : 0 ≤ η) (h1 : η < 1) :
    (1 - η ^ 2) / 2 * (2 * (1 / 2) / (1 + η) + 2 * (1 - 1 / 2) / (1 - η)) = 1 := by
  have ha : (1 + η) ≠ 0 := by linarith
  have hb : (1 - η) ≠ 0 := by linarith
  field_simp
  ring

/-- If everything commutes, the two readings differ with chance at most 1 − η. -/
theorem commuting_le (η d : ℝ) (hm : d ≤ (1 - η) / 2) : 2 * d ≤ 1 - η := by linarith

end UnsharpReadings
