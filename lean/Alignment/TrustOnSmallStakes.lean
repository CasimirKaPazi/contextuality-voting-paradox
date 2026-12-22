module

public import Mathlib

@[expose] public section

/-!
# Trust built on small stakes

The statements of *Trust Built on Small Stakes* (`notes/alignment/trust-on-small-stakes.md`). One side puts
stakes `x k` at the disposal of another, stage by stage. Honouring a stake gives the other `b x`, taking it
gives `c x` and ends the stakes. `d` is the weight of the next stage.

* `odds_after`, `record_silent`, `still_there` (Proposition 1): a record of honoured stakes multiplies the
  odds of one who always honours by `1 / S`, where `S` is the chance that the other kind would have
  honoured them all. If it would have for certain, the record says nothing.
* `wait_step`, `waits_to_the_end`, `takes_at_once`, `sorted_bound` (Proposition 2): when waiting pays, and
  how large a later stake can be if the first one is to tell the two kinds apart.
* `hidden_among_tests`, `hidden_attained`, `stake_bound`, `stake_limit` (Proposition 3): one real stake
  among `n` tests that look like it.
-/

namespace TrustOnSmallStakes

open Finset

/-- The degree to which the other is held to be of the kind that always honours, after a record that the
second kind would have shown with chance `S`. -/
noncomputable def after (p S : ℝ) : ℝ := p / (p + (1 - p) * S)

/-- **Proposition 1.** The odds are multiplied by `1 / S`. -/
theorem odds_after (p S : ℝ) (h0 : 0 < p) (h1 : p < 1) (hS : 0 < S) :
    after p S / (1 - after p S) = p / (1 - p) / S := by
  have hq : 0 < 1 - p := sub_pos.2 h1
  have hD : 0 < p + (1 - p) * S := by positivity
  have e : 1 - after p S = (1 - p) * S / (p + (1 - p) * S) := by
    unfold after; field_simp; ring
  rw [e]
  unfold after
  field_simp

/-- With the chance `h k` of taking at stage `k`, a record that the second kind shows for certain says
nothing. -/
theorem record_silent (p : ℝ) (n : ℕ) (h : ℕ → ℝ) (hh : ∀ k < n, h k = 0) :
    after p (∏ k ∈ range n, (1 - h k)) = p := by
  have : ∏ k ∈ range n, (1 - h k) = 1 :=
    prod_eq_one fun k hk => by rw [hh k (mem_range.1 hk), sub_zero]
  rw [this]; unfold after; ring

/-- If the odds are to grow from `o` to `O`, the second kind is left with chance `o / O`. -/
theorem still_there (o O S : ℝ) (hO : 0 < O) (hS : 0 < S) (h : O = o / S) : S = o / O := by
  rw [eq_div_iff hO.ne', h]; field_simp

/-- What the second kind gets by honouring up to stage `m` and taking there. -/
def takeAt (b c d : ℝ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range m, d ^ k * (b * x k) + d ^ m * (c * x m)

/-- Waiting one stage more changes this by the following. -/
theorem wait_step (b c d : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    takeAt b c d x (m + 1) - takeAt b c d x m = d ^ m * (d * (c * x (m + 1)) - (c - b) * x m) := by
  unfold takeAt; rw [sum_range_succ, pow_succ]; ring

/-- **Proposition 2.** If the stakes grow fast enough, no stage before the last is better for taking. -/
theorem waits_to_the_end (b c d : ℝ) (x : ℕ → ℝ) (N : ℕ) (hd : 0 ≤ d)
    (hg : ∀ m < N, (c - b) * x m ≤ d * (c * x (m + 1))) (m : ℕ) (hm : m ≤ N) :
    takeAt b c d x m ≤ takeAt b c d x N := by
  induction N, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ N _ ih =>
    have h1 := ih fun k hk => hg k (by omega)
    have h2 := mul_nonneg (pow_nonneg hd N) (sub_nonneg.2 (hg N (by omega)))
    linarith [wait_step b c d x N]

/-- If they grow slowly enough, no stage is better than the first. -/
theorem takes_at_once (b c d : ℝ) (x : ℕ → ℝ) (hd : 0 ≤ d)
    (hg : ∀ m, d * (c * x (m + 1)) ≤ (c - b) * x m) (m : ℕ) :
    takeAt b c d x m ≤ takeAt b c d x 0 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have h2 := mul_nonneg (pow_nonneg hd m) (sub_nonneg.2 (hg m))
    linarith [wait_step b c d x m]

/-- If the second kind prefers to take the first stake, no later stake is larger than the first by more
than the patience it lacks. -/
theorem sorted_bound (b c d : ℝ) (x : ℕ → ℝ) (m : ℕ) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (hx : ∀ k, 0 ≤ x k) (h : takeAt b c d x m ≤ takeAt b c d x 0) : x m ≤ x 0 / d ^ m := by
  have h1 : 0 ≤ ∑ k ∈ range m, d ^ k * (b * x k) :=
    sum_nonneg fun k _ => mul_nonneg (pow_nonneg hd.le k) (mul_nonneg hb (hx k))
  unfold takeAt at h
  simp only [range_zero, sum_empty, pow_zero, one_mul, zero_add] at h
  rw [le_div_iff₀ (pow_pos hd m)]
  have : c * (x m * d ^ m) ≤ c * x 0 := by linarith
  exact le_of_mul_le_mul_left this hc

/-- **Proposition 3.** The real stake stands at a place drawn at random among `n + 1` that look alike. The
other takes for the first time at place `j` with chance `t j`. Then it meets the real one with chance at
most `1 / (n + 1)`. -/
theorem hidden_among_tests (n : ℕ) (t : Fin (n + 1) → ℝ) (ht : ∑ j, t j ≤ 1) :
    ∑ j, 1 / ((n : ℝ) + 1) * t j ≤ 1 / (n + 1) := by
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) ht

/-- One who takes somewhere for certain meets it with exactly this chance. -/
theorem hidden_attained (n : ℕ) (t : Fin (n + 1) → ℝ) (ht : ∑ j, t j = 1) :
    ∑ j, 1 / ((n : ℝ) + 1) * t j = 1 / (n + 1) := by
  rw [← mul_sum, ht, mul_one]

/-- The chance of the real stake being taken if it is recognised with chance `r`. -/
noncomputable def met (r : ℝ) (n : ℕ) : ℝ := r + (1 - r) / (n + 1)

/-- With a gain `g` from one who honours, the stake `X` is worth putting exactly up to a bound. -/
theorem stake_bound (p r g X : ℝ) (n : ℕ) (h1 : p < 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ p * g - (1 - p) * met r n * X ↔ X ≤ p / (1 - p) * g / met r n := by
  have hq : 0 < 1 - p := sub_pos.2 h1
  have hm : 0 < met r n := by
    unfold met; have : 0 ≤ (1 - r) / ((n : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
    linarith
  rw [le_div_iff₀ hm, div_mul_eq_mul_div, le_div_iff₀ hq]
  constructor <;> intro h <;> nlinarith

/-- However many tests there are, the bound stays below the one given by recognition alone. -/
theorem stake_limit (p r g : ℝ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p < 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hg : 0 ≤ g) : p / (1 - p) * g / met r n ≤ p / (1 - p) * g / r := by
  have hq : 0 < 1 - p := sub_pos.2 h1
  have : 0 ≤ (1 - r) / ((n : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hr (by unfold met; linarith)

end TrustOnSmallStakes
