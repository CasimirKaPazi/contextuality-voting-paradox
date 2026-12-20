/-
  The mean of the peaks for participants outside the group: *CORE and the Formal Results*
  (`notes/consent/core-connection.md`, Section 3d, the proposition on the mean of the peaks).

  On a line with losses proportional to distance an agreement that is efficient for the members of S has
  mean μ, the mean of their ideals (`CoreDraw.line_ir_le_mean`), and gives every member the value of the
  point μ (`CoreDraw.line_efficient`). From these two facts:

  * `one_side`: equality in Jensen's inequality for the distance to p holds only for a lottery that stays
    on the side of p on which its mean lies;
  * `between`: so the agreement stays between any member ideal at or below μ and any at or above it;
  * `outside`: and a participant whose peak does not lie strictly between the two member ideals next to μ
    has the value of μ as well, member or not.
  * `inside_fails`: the example of the note: members at 0 and 2, even odds on the two, and a participant at
    1, who has expected distance 1 and not 0.
-/
module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset CoreDraw

namespace CoreOutside

variable {X : Type*} [Fintype X] {L : X → ℝ} {pos : X → ℝ} {p : ℝ}

/-- **Equality in Jensen's inequality** for a distance. -/
theorem one_side (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (h : eu L (fun x => |pos x - p|) = |eu L pos - p|) :
    (p ≤ eu L pos → ∀ x, L x ≠ 0 → p ≤ pos x) ∧ (eu L pos ≤ p → ∀ x, L x ≠ 0 → pos x ≤ p) := by
  constructor <;> intro hp x hx
  · have h0 := eu_eq_zero_of_nonneg L hL0 (fun x => |pos x - p| - (pos x - p))
      (fun x => sub_nonneg.2 (le_abs_self _)) (by
        have e : eu L (fun x => |pos x - p| - (pos x - p)) =
            eu L (fun x => |pos x - p|) - eu L fun x => pos x - p := by
          unfold eu; simp only [mul_sub, sum_sub_distrib]
        rw [e, h, eu_sub_const L hL1, abs_of_nonneg (sub_nonneg.2 hp), sub_self]) x hx
    have : 0 ≤ pos x - p := (abs_nonneg _).trans_eq (sub_eq_zero.1 h0)
    linarith
  · have h0 := eu_eq_zero_of_nonneg L hL0 (fun x => |pos x - p| - (p - pos x))
      (fun x => sub_nonneg.2 (by rw [← neg_sub]; exact neg_le_abs _)) (by
        have e : eu L (fun x => |pos x - p| - (p - pos x)) =
            eu L (fun x => |pos x - p|) - eu L fun x => p - pos x := by
          unfold eu; simp only [mul_sub, sum_sub_distrib]
        rw [e, h, eu_const_sub L hL1, abs_of_nonpos (sub_nonpos.2 hp), neg_sub, sub_self]) x hx
    have : 0 ≤ p - pos x := (abs_nonneg _).trans_eq (sub_eq_zero.1 h0)
    linarith

variable {V : Type*} {S : Finset V} {ideal : V → X} {α β : V → ℝ} {μ : ℝ}

/-- A member with the value of the mean has the distance of the mean as their expected distance. -/
lemma dist_of_value (hL1 : ∑ x, L x = 1) {a b : ℝ} (ha : 0 < a)
    (h : eu L (lineUtil b a p pos) = b - a * |μ - p|) : eu L (fun x => |pos x - p|) = |μ - p| := by
  rw [eu_line L hL1] at h
  exact mul_left_cancel₀ ha.ne' (by linarith)

section
variable (hα : ∀ m, 0 < α m) (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1) (hmean : eu L pos = μ)
  (hval : ∀ m ∈ S, eu L (lineUtil (β m) (α m) (pos (ideal m)) pos) =
    β m - α m * |μ - pos (ideal m)|)
include hα hL0 hL1 hmean hval

/-- **The agreement stays between the member ideals next to the mean.** -/
theorem between {m : V} (hm : m ∈ S) :
    (pos (ideal m) ≤ μ → ∀ x, L x ≠ 0 → pos (ideal m) ≤ pos x) ∧
      (μ ≤ pos (ideal m) → ∀ x, L x ≠ 0 → pos x ≤ pos (ideal m)) := by
  have h := dist_of_value hL1 (hα m) (hval m hm)
  rw [← hmean] at h ⊢
  exact one_side hL0 hL1 h

/-- **Participants outside the group.** If some member's ideal lies between the peak p and the mean, p
included, the agreement is worth the point μ to a participant with peak p. -/
theorem outside (a b : ℝ) (hp : ∃ m ∈ S, p ≤ pos (ideal m) ∧ pos (ideal m) ≤ μ ∨
      μ ≤ pos (ideal m) ∧ pos (ideal m) ≤ p) :
    eu L (lineUtil b a p pos) = b - a * |μ - p| := by
  obtain ⟨m, hm, h | h⟩ := hp
  · have hs := (between hα hL0 hL1 hmean hval hm).1 h.2
    rw [eu_line L hL1, eu_congr_supp L (g := fun x => pos x - p)
      (fun x hx => abs_of_nonneg (by linarith [hs x hx, h.1])), eu_sub_const L hL1, hmean,
      abs_of_nonneg (by linarith [h.1, h.2])]
  · have hs := (between hα hL0 hL1 hmean hval hm).2 h.1
    rw [eu_line L hL1, eu_congr_supp L (g := fun x => p - pos x)
      (fun x hx => by rw [abs_of_nonpos (by linarith [hs x hx, h.2])]; ring),
      eu_const_sub L hL1, hmean, abs_of_nonpos (by linarith [h.1, h.2])]
    ring

end

/-- **Strictly between the two member ideals it can fail**: even odds on 0 and 2 have mean 1, both members
have the value of the mean, and the expected distance to 1 is 1. -/
theorem inside_fails : ∃ L : Fin 3 → ℝ, (∀ x, 0 ≤ L x) ∧ ∑ x, L x = 1 ∧
    eu L (fun x => (x.val : ℝ)) = 1 ∧ eu L (fun x => |(x.val : ℝ) - 0|) = |(1 : ℝ) - 0| ∧
    eu L (fun x => |(x.val : ℝ) - 2|) = |(1 : ℝ) - 2| ∧ eu L (fun x => |(x.val : ℝ) - 1|) = 1 := by
  refine ⟨![1 / 2, 0, 1 / 2], fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases x <;> norm_num
  all_goals norm_num [eu, Fin.sum_univ_three]

end CoreOutside
