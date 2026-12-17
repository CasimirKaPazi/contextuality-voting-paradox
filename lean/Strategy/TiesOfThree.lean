module

public import Mathlib

@[expose] public section

/-!
# Ties of three or more in approval voting

The statements of *Ties of Three* (`notes/strategy/strategic-information/ties-of-three.md`).

* `join_tie`: a voter whose approved candidates `S` are all tied on top and who approves `x`, tied
  with them, as well, gains `(u x - mean of S) / (|S| + 1)`.
* `leader_weight_half`, `leader_weight_lt`: in Proposition 1 the leader's weight in the cut for a
  third candidate is at least one half, and less than one.
* `loss_mean` (Proposition 3): if nobody approves both of the two first, and whoever does not approve
  `b` values it at most at a mean of the candidates ahead in which the leader `a` has the weight `κ`,
  the leader loses at most `1 - κ/2` against `b`.
* `cycle_low`, `cycle_high`, `cycle_rests` (Proposition 4): a majority cycle of three camps under the
  rule of the mean: the polls at rest; at least one if no middle candidate reaches the cut, none if
  all do.
* `no_rest` (Proposition 5): an electorate with a Condorcet winner in which no poll is at rest.
-/

namespace TiesOfThree

open Finset

/-- The gain from joining a tie. -/
theorem join_tie {X : Type*} [DecidableEq X] (u : X → ℝ) {S : Finset X} {x : X} (hS : S.Nonempty)
    (hx : x ∉ S) :
    (∑ y ∈ insert x S, u y) / (insert x S).card - (∑ y ∈ S, u y) / S.card
      = (u x - (∑ y ∈ S, u y) / S.card) / (S.card + 1) := by
  have h : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [sum_insert hx, card_insert_of_notMem hx]
  push_cast
  field_simp
  ring

/-- The weight of the leader before normalisation, `r` and `s` the rates of the leader and of the
second; the weight of the second is `weight s r`. -/
noncomputable def weight (r s : ℝ) : ℝ := 1 / 6 + r * s / 3 + s * (1 + r * s) / (2 * (1 - s))

theorem weight_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) : 0 < weight r s := by
  have : 0 < 1 - s := by linarith
  unfold weight
  positivity

/-- The leader, who has the smaller rate, has at least the weight of the second. -/
theorem leader_weight_half {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs1 : s < 1) :
    weight s r ≤ weight r s := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < 1 - r := by linarith
  have hs : 0 < s := by linarith
  have h3 : r * (1 + s * r) / (2 * (1 - r)) ≤ s * (1 + r * s) / (2 * (1 - s)) := by
    rw [mul_comm s r]
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hrs (by positivity))
      (by positivity) (by linarith)
  unfold weight
  rw [mul_comm s r] at *
  linarith

theorem leader_weight_lt {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1) :
    weight r s / (weight r s + weight s r) < 1 := by
  have := weight_pos hr hs hs1
  have := weight_pos hs hr hr1
  rw [div_lt_one (by linarith)]
  linarith

/-- One or zero. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- **Proposition 3.** -/
theorem loss_mean {I X : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {u : I → X → ℝ} (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1) {app : I → X → Bool}
    {a r b : X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hone : ∀ i, ¬(app i a = true ∧ app i r = true))
    (hcut : ∀ i, app i b = false → u i b ≤ κ * u i a + (1 - κ))
    (ha : ∑ i, w i * ind (app i b) ≤ ∑ i, w i * ind (app i a))
    (hr : ∑ i, w i * ind (app i b) ≤ ∑ i, w i * ind (app i r)) :
    ∑ i, w i * (u i b - u i a) ≤ 1 - κ / 2 := by
  have key : ∀ i, w i * (u i b - u i a)
      ≤ w i * (1 - κ / 2) - κ / 2 * (w i * ind (app i a) + w i * ind (app i r)
          - 2 * (w i * ind (app i b))) := fun i => by
    have e : w i * (1 - κ / 2) - κ / 2 * (w i * ind (app i a) + w i * ind (app i r)
          - 2 * (w i * ind (app i b)))
        = w i * (1 - κ / 2 - κ / 2 * (ind (app i a) + ind (app i r) - 2 * ind (app i b))) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have a0 := h0 i a; have a1 := h1 i a; have b1 := h1 i b
    have hc := hcut i
    have ho := hone i
    cases hA : app i a <;> cases hR : app i r <;> cases hB : app i b <;>
      simp only [hA, hR, hB, ind, ite_true, Bool.false_eq_true, ite_false, true_implies, and_self,
        not_true_eq_false, reduceCtorEq, false_implies] at * <;> nlinarith
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [sum_sub_distrib, ← sum_mul, hw1, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  nlinarith

/-! ### A cycle of three camps

The camps `abc`, `bca`, `cab` have the weights `α`, `β`, `γ`; `p`, `q`, `s` are the shares of each
camp whose middle candidate (`b`, `c`, `a`) is better for them than the mean of the other two. The
poll with leader `x`, second `y` and third `z` gives `x` the voters who prefer it to `y`, `y` the
others, and `z` its own camp and the share of the camp in which it is in the middle. -/

/-- The poll (a, b, c) is at rest. -/
def RestA (α β γ q : ℝ) : Prop := β < α + γ ∧ γ + q * β < β
/-- The poll (b, c, a) is at rest. -/
def RestB (α β γ s : ℝ) : Prop := γ < α + β ∧ α + s * γ < γ
/-- The poll (c, a, b) is at rest. -/
def RestC (α β γ p : ℝ) : Prop := α < β + γ ∧ β + p * α < α

/-- **Proposition 4.** With a majority cycle, a poll rests exactly when the camp of the third is
smaller than the part of the second's camp that does not approve it. -/
theorem cycle_rests {α β γ q : ℝ} (hβ : β < α + γ) : RestA α β γ q ↔ γ < β * (1 - q) := by
  unfold RestA
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨hβ, by linarith⟩

/-- If no middle candidate reaches the cut, some poll is at rest, unless the camps are equal. -/
theorem cycle_low {α β γ : ℝ} (h1 : β < α + γ) (h2 : γ < α + β) (h3 : α < β + γ)
    (hne : ¬(α = β ∧ β = γ)) : RestA α β γ 0 ∨ RestB α β γ 0 ∨ RestC α β γ 0 := by
  unfold RestA RestB RestC
  by_contra h
  simp only [zero_mul, add_zero, h1, h2, h3, true_and, not_or, not_lt] at h
  obtain ⟨x, y, z⟩ := h
  exact hne ⟨by linarith, by linarith⟩

/-- If every middle candidate reaches the cut, no poll is at rest. -/
theorem cycle_high {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ¬RestA α β γ 1 ∧ ¬RestB α β γ 1 ∧ ¬RestC α β γ 1 := by
  unfold RestA RestB RestC
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨-, h⟩ <;> linarith

/-! ### A Condorcet winner and no poll at rest -/

/-- Four camps of weights 3, 3, 2, 2; utilities in tenths for the candidates `c = 0`, `z = 1`,
`r = 2`. -/
def wt : Fin 4 → ℕ := ![3, 3, 2, 2]
/-- The utilities. -/
def ut : Fin 4 → Fin 3 → ℕ := ![![10, 9, 0], ![10, 0, 9], ![0, 10, 6], ![0, 6, 10]]

/-- Votes for `x` against `y`. -/
def versus (x y : Fin 3) : ℕ := ∑ i, if ut i y < ut i x then wt i else 0
/-- Votes for a third candidate `z` behind `x` and `y`. -/
def third (x y z : Fin 3) : ℕ := ∑ i, if ut i x + ut i y < 2 * ut i z then wt i else 0

/-- **Proposition 5.** `c` beats both others, and no order of the three candidates is reproduced by
the replies to it. -/
theorem no_rest : (∀ y, y ≠ 0 → versus y 0 < versus 0 y) ∧
    ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      ¬(versus y x < versus x y ∧ third x y z < versus y x) := by
  decide

end TiesOfThree
