module

public import Mathlib

@[expose] public section

/-!
# A poll with a fall-back

The statements of *A Poll with a Fall-back* (`notes/consent/poll-with-fall-back.md`), Section 2.
Every voter `i` values the proposal at `ux i` and the fall-back at `ur i`, and calls exactly when
the fall-back is strictly better. The fall-back is run when at least `t` voters call.

* `callers`, `runs`: the voters who call, and whether the fall-back is run.
* `group_guarded` (Proposition 1): a group of at least `t` voters who all prefer the fall-back
  gets it.
* `stands_few_below` (Proposition 1): if the proposal stands, fewer than `t` voters are below
  what the fall-back gives them.
* `call_sincere`, `no_call_sincere` (Proposition 2): whatever the others do, calling exactly when the
  fall-back is better is at least as good as the other choice, and better when the call decides.
* `majority_offers` (Proposition 3, the comparison behind the table): with two blocs, the larger
  of share `q`, the compromise is at least as good as the fall-back for both exactly when it is
  worth at least `q` to the larger and `1 - q` to the smaller.
-/

namespace PollFallback

open Finset

variable {V : Type*} [Fintype V]

/-- The voters who call: those for whom the fall-back is strictly better. -/
noncomputable def callers (ux ur : V → ℝ) : Finset V := by
  classical exact univ.filter fun i => ux i < ur i

/-- The fall-back is run when at least `t` voters call. -/
def runs (ux ur : V → ℝ) (t : ℕ) : Prop := t ≤ (callers ux ur).card

/-- **Proposition 1.** A group of at least `t` voters who all prefer the fall-back gets it. -/
theorem group_guarded (ux ur : V → ℝ) (t : ℕ) (G : Finset V) (hG : t ≤ G.card)
    (h : ∀ i ∈ G, ux i < ur i) : runs ux ur t := by
  classical
  refine le_trans hG (card_le_card fun i hi => ?_)
  simp [callers, h i hi]

/-- **Proposition 1.** If the proposal stands, fewer than `t` voters are below what the
fall-back gives them. -/
theorem stands_few_below (ux ur : V → ℝ) (t : ℕ) (h : ¬ runs ux ur t) :
    (callers ux ur).card < t := not_le.mp h

/-- What the voters in `C` get by calling: the fall-back if there are at least `t` of them, and the proposal
otherwise. -/
def value (t : ℕ) (x r : ℝ) (C : Finset V) : ℝ := if t ≤ C.card then r else x

omit [Fintype V] in
/-- **Proposition 2 (calls are sincere).** Whatever the others do, a voter who likes the fall-back `r`
better than the proposal `x` does at least as well by calling, and better when the call decides. -/
theorem call_sincere [DecidableEq V] (t : ℕ) {x r : ℝ} (h : x < r) (C : Finset V) (i : V) :
    value t x r (C.erase i) ≤ value t x r (insert i C) ∧
      (value t x r (C.erase i) ≠ value t x r (insert i C) →
        value t x r (C.erase i) < value t x r (insert i C)) := by
  have hc : (C.erase i).card ≤ (insert i C).card :=
    card_le_card ((erase_subset i C).trans (subset_insert i C))
  have hle : value t x r (C.erase i) ≤ value t x r (insert i C) := by
    unfold value
    split_ifs with h1 h2 <;> first | exact le_rfl | exact h.le | exact absurd (h1.trans hc) h2
  exact ⟨hle, fun hne => lt_of_le_of_ne hle hne⟩

omit [Fintype V] in
/-- **Proposition 2**, the other case: a voter who likes the proposal at least as well as the fall-back does at
least as well by not calling, and better when the call decides. -/
theorem no_call_sincere [DecidableEq V] (t : ℕ) {x r : ℝ} (h : r ≤ x) (C : Finset V) (i : V) :
    value t x r (insert i C) ≤ value t x r (C.erase i) ∧
      (value t x r (insert i C) ≠ value t x r (C.erase i) →
        value t x r (insert i C) < value t x r (C.erase i)) := by
  have hc : (C.erase i).card ≤ (insert i C).card :=
    card_le_card ((erase_subset i C).trans (subset_insert i C))
  have hle : value t x r (insert i C) ≤ value t x r (C.erase i) := by
    unfold value
    split_ifs with h1 h2 h2 <;> first | exact le_rfl | exact h | exact absurd (h2.trans hc) h1
  exact ⟨hle, fun hne => lt_of_le_of_ne hle hne⟩

/-- **Proposition 3**, the comparison behind the table. With utilities 1, 0 and `v` for the
larger bloc and 0, 1 and `w` for the smaller, the random ballot is worth `q` and `1 - q`; nobody
calls against the compromise exactly when `q ≤ v` and `1 - q ≤ w`. -/
theorem majority_offers (q v w : ℝ) :
    (¬ v < q * 1 + (1 - q) * 0 ∧ ¬ w < q * 0 + (1 - q) * 1) ↔ q ≤ v ∧ 1 - q ≤ w := by
  simp [not_lt]

end PollFallback
