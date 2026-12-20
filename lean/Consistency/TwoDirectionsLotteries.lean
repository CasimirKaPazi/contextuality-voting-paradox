/-
  Section 4a of *Electorates and Agendas* (`notes/consistency/two-directions.md`):
  the weights of the voters across electorates.

  At every electorate N a voter is drawn with the chances w N. If the lottery of a
  union of two electorates always lies between those of its parts, the weights
  inside a part are in proportion to those in the whole (the note, Proposition 7).
  From this:

  * `luce`: with all weights at the largest electorate positive, the chance of a
    voter at N is its weight there divided by the weight of N;
  * `luce_between`: conversely such chances are in proportion in every part;
  * `ceva`: weights of three pairs that come from one weight per voter have the
    product of ratios 1.

  The lotteries themselves, the condition on agendas and the other direction of
  `ceva` are in `Consistency/WeightsAcrossElectorates.lean`. Not here: weights that
  vanish.
-/

module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace TwoDirectionsLotteries

variable {V : Type*} [Fintype V]

/-- The weights inside a part are in proportion to those in the whole. -/
def Proportional (w : Finset V → V → ℝ) : Prop :=
  ∀ N N₁ : Finset V, N₁ ⊆ N → ∀ i ∈ N₁, w N i = (∑ j ∈ N₁, w N j) * w N₁ i

theorem luce (w : Finset V → V → ℝ) (h : Proportional w) (hpos : ∀ i, 0 < w univ i)
    (N : Finset V) (i : V) (hi : i ∈ N) : w N i = w univ i / ∑ j ∈ N, w univ j := by
  have hs : 0 < ∑ j ∈ N, w univ j :=
    Finset.sum_pos (fun j _ => hpos j) ⟨i, hi⟩
  rw [h univ N (subset_univ N) i hi]
  field_simp

omit [Fintype V] in
theorem luce_between (ω : V → ℝ) (hpos : ∀ i, 0 < ω i) :
    Proportional (fun N i => ω i / ∑ j ∈ N, ω j) := by
  intro N N₁ hsub i hi
  have h1 : 0 < ∑ j ∈ N₁, ω j := Finset.sum_pos (fun j _ => hpos j) ⟨i, hi⟩
  have h2 : 0 < ∑ j ∈ N, ω j := Finset.sum_pos (fun j _ => hpos j) ⟨i, hsub hi⟩
  simp only
  rw [← Finset.sum_div]
  field_simp

/-- Ceva's condition for weights that come from one weight for each voter. -/
theorem ceva (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a / (a + b)) / (1 - a / (a + b)) * ((b / (b + c)) / (1 - b / (b + c))) *
      ((c / (c + a)) / (1 - c / (c + a))) = 1 := by
  have h1 : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  have h2 : 1 - b / (b + c) = c / (b + c) := by field_simp; ring
  have h3 : 1 - c / (c + a) = a / (c + a) := by field_simp; ring
  rw [h1, h2, h3]
  field_simp

end TwoDirectionsLotteries
