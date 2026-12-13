module

public import Mathlib
public import Information.LeaderRule
public import Information.StrategicInformation

@[expose] public section

/-!
# Positions as utilities: the two encodings of the leader rule

`LeaderRule.lean` takes the best replies as definitions, on ballots that give each candidate a
position. `StrategicInformation.lean` derives the best approval ballot from real utilities and the
weights of ties (Proposition 6 of *Plurality and Approval*,
`notes/strategy/strategic-information/approval-plurality.md`). This file connects the two: with the
positions read as utilities `−position`, in the finite corner with `2 δ D < 1`, the best approval
ballot is the leader-rule ballot (`bridge_approval`).
-/

namespace LeaderBridge

open LeaderRule StrategicInformation

variable {V A : Type}

/-- Distinct positions, read as utilities `−position`, differ by at least 1. -/
theorem one_le_gap {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(-(a : ℝ)) - (-(b : ℝ))| := by
  rcases Nat.lt_or_gt_of_ne h with hab | hab
  · have hab' : a + 1 ≤ b := hab
    have hc : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab'
    rw [abs_of_nonneg (show (0 : ℝ) ≤ -(a : ℝ) - -(b : ℝ) by linarith)]
    linarith
  · have hab' : b + 1 ≤ a := hab
    have hc : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab'
    rw [abs_of_nonpos (show -(a : ℝ) - -(b : ℝ) ≤ 0 by linarith)]
    linarith

/-- In the finite corner with `2 δ D < 1`, the best approval ballot of a voter with positions
    `P i` is the leader-rule ballot of `LeaderRule.lean`. -/
theorem bridge_approval [Fintype A] [DecidableEq A] (P : V → A → Nat) (hs : LeaderRule.Strict P) (i : V)
    (p : A → A → ℝ) (hp0 : ∀ x y, 0 ≤ p x y) {D δ : ℝ}
    (hD : ∀ x y, |(-(P i x : ℝ)) - (-(P i y : ℝ))| ≤ D) (hδ : 0 ≤ δ) (hgap : 2 * δ * D < 1)
    {a1 a2 : A} (h12 : a1 ≠ a2) (hp12 : 0 < p a1 a2)
    (hw1 : ∑ y ∈ Finset.univ.erase a2, p a1 y ≤ δ * p a1 a2)
    (hpa : ∀ x, x ≠ a1 → 0 < p x a1)
    (hw : ∀ x, x ≠ a1 → ∑ y ∈ Finset.univ.erase a1, p x y ≤ δ * p x a1) (x : A) :
    approveR p (fun y => -(P i y : ℝ)) x = if approve P a1 a2 i x = true then 1 else 0 := by
  rw [prop6_approval p (fun y => -(P i y : ℝ)) hp0 hD
    (fun x y hxy => one_le_gap (hs i x y hxy)) hδ hgap h12 hp12 hw1 hpa hw x]
  unfold approve
  by_cases hx : x = a1 <;> simp [hx]

end LeaderBridge
