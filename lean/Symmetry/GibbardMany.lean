/-
  *The Global Form* (`notes/symmetry/global-form.md`), Section 7, "More alternatives": the
  first steps of the reduction of the Gibbard–Satterthwaite theorem for any number of
  alternatives to the degree on triples, and the case of three alternatives in the general
  encoding, taken from the degree of `GlobalFormSP.lean` (`gs`) and not from
  `Strategy/Gibbard73.lean` or Arrow's theorem.

  Setting. Alternatives `α` (a finite type) and voters `ι` (a finite type). A strict ranking is
  an injective function `α → ℕ` (`Rank`), smaller is better. A rule `G` sends profiles to
  alternatives. `SP G`: no voter strictly prefers the outcome of a misreport. `Onto G`: every
  alternative is the outcome at some profile.

  * `one_voter`, `mono`: **step 1**, strategy-proofness gives monotonicity: if y is the outcome
    and no voter lowers y below an alternative that was below it, y is still the outcome.
  * `same_order`: so the outcome depends only on the orders of the rankings.
  * `pareto`, `unanimous`: **step 2**, monotonicity with an alternative x in the range gives
    the Pareto condition, nobody's outcome is y when all prefer x to y; and with `Onto`, a
    profile of one ranking has its top as outcome.
  * `hex`, `order3`: the hexagon of `GlobalFormSP.lean` as rankings of `Fin 3`; every ranking of
    `Fin 3` has the order of one of them.
  * `gs3`: **the Gibbard–Satterthwaite theorem for three alternatives** in this encoding, any
    finite set of voters: a strategy-proof rule onto `Fin 3` is the dictatorship of one voter.
    From `GlobalFormSP.gs` through `hex`, with `unanimous` and `same_order`.

  Not here: steps 3 to 6 of the note (the rule on profiles with a triple on top over fixed
  tails, independence of the tails, equal dictators for triples sharing a pair, and the
  extension to all profiles), so the theorem for four or more alternatives is not reached.
-/

module

public import Mathlib
public import Symmetry.GlobalFormSP

@[expose] public section

open Finset

namespace GibbardMany

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A strict ranking: an injective rank function, smaller is better. -/
abbrev Rank (α : Type*) := {r : α → ℕ // Function.Injective r}

/-- Strategy-proofness. -/
def SP (G : (ι → Rank α) → α) : Prop :=
  ∀ (π : ι → Rank α) (i : ι) (r : Rank α), ¬ (π i).1 (G (Function.update π i r)) < (π i).1 (G π)

/-- Every alternative is an outcome. -/
def Onto (G : (ι → Rank α) → α) : Prop := ∀ x, ∃ π, G π = x

/-- x is the top of the ranking r. -/
def IsTop (r : Rank α) (x : α) : Prop := ∀ y, y ≠ x → r.1 x < r.1 y

variable {G : (ι → Rank α) → α}

/-! ### Step 1: monotonicity -/

/-- One voter changes her ranking without lowering y below anything that was below it. -/
theorem one_voter (hG : SP G) {π : ι → Rank α} {i : ι} {r' : Rank α} {y : α} (hy : G π = y)
    (hm : ∀ z, (π i).1 y < (π i).1 z → r'.1 y < r'.1 z) : G (Function.update π i r') = y := by
  by_contra hx
  have h1 := hG π i r'
  rw [hy] at h1
  have hne : (π i).1 (G (Function.update π i r')) ≠ (π i).1 y := fun e => hx ((π i).2 e)
  have h2 : (π i).1 y < (π i).1 (G (Function.update π i r')) := by omega
  have h3 := hm _ h2
  have h4 := hG (Function.update π i r') i (π i)
  rw [Function.update_idem, Function.update_eq_self, hy, Function.update_self] at h4
  exact h4 h3

/-- **Step 1.** Strategy-proofness gives monotonicity. -/
theorem mono [Fintype ι] (hG : SP G) {π π' : ι → Rank α} {y : α} (hy : G π = y)
    (hm : ∀ i z, (π i).1 y < (π i).1 z → (π' i).1 y < (π' i).1 z) : G π' = y := by
  have key : ∀ S : Finset ι, G (fun i => if i ∈ S then π' i else π i) = y := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hy
    | insert j S hj ih =>
      have e : (fun i => if i ∈ insert j S then π' i else π i) =
          Function.update (fun i => if i ∈ S then π' i else π i) j (π' j) := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [e]
      refine one_voter hG ih fun z hz => ?_
      simp only [hj, ↓reduceIte] at hz
      exact hm j z hz
  simpa using key univ

/-- The outcome depends only on the orders of the rankings. -/
theorem same_order [Fintype ι] (hG : SP G) {π π' : ι → Rank α}
    (h : ∀ i a b, (π i).1 a < (π i).1 b ↔ (π' i).1 a < (π' i).1 b) : G π' = G π :=
  mono hG rfl fun i z hz => (h i _ z).mp hz

/-! ### Step 2: the Pareto condition -/

/-- The ranking r with x moved to the top and y to the second place. -/
def lift (x y : α) (r : Rank α) : Rank α :=
  ⟨fun z => if z = x then 0 else if z = y then 1 else r.1 z + 2, fun a b h => by
    simp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 <;> first | (subst_vars; rfl) | omega | exact r.2 (by omega)⟩

/-- **Step 2.** If x is an outcome somewhere and every voter prefers x to y, y is not the
    outcome. -/
theorem pareto [Fintype ι] (hG : SP G) {x y : α} (hx : ∃ π0, G π0 = x) (hxy : x ≠ y)
    {π : ι → Rank α} (h : ∀ i, (π i).1 x < (π i).1 y) : G π ≠ y := by
  intro hy
  obtain ⟨π0, h0⟩ := hx
  let π2 : ι → Rank α := fun i => lift x y (π i)
  have hA : G π2 = x := mono hG h0 fun i z hz => by
    have hz' : z ≠ x := fun e => by subst e; exact lt_irrefl _ hz
    simp only [π2, lift, hz', ↓reduceIte]
    split_ifs <;> omega
  have hB : G π2 = y := mono hG hy fun i z hz => by
    have hzx : z ≠ x := fun e => by subst e; have := h i; omega
    have hzy : z ≠ y := fun e => by subst e; exact lt_irrefl _ hz
    simp [π2, lift, hzx, hzy, Ne.symm hxy]
  exact hxy (hA.symm.trans hB)

/-- With `Onto`, a profile of one ranking has its top as outcome. -/
theorem unanimous [Fintype ι] (hG : SP G) (hO : Onto G) {π : ι → Rank α} {x : α}
    (h : ∀ i, IsTop (π i) x) : G π = x := by
  by_contra hne
  exact pareto hG (hO x) (Ne.symm hne) (fun i => h i _ hne) rfl

/-! ### Three alternatives: the bridge to the hexagon -/

open GlobalFormSP in
/-- The hexagon position k as a ranking of `Fin 3`. -/
def hex (k : Fin 6) : Rank (Fin 3) :=
  ⟨fun x => rpos k x, by
    have : ∀ k : Fin 6, ∀ a b : Fin 3, rpos k a = rpos k b → a = b := by decide
    exact fun a b h => this k a b h⟩

open GlobalFormSP in
/-- Every ranking of `Fin 3` has the order of a hexagon position. -/
theorem order3 (r : Rank (Fin 3)) :
    ∃ k : Fin 6, ∀ a b, r.1 a < r.1 b ↔ (hex k).1 a < (hex k).1 b := by
  obtain ⟨f, hf⟩ := r
  have i01 : f 0 ≠ f 1 := fun e => absurd (hf e) (by decide)
  have i02 : f 0 ≠ f 2 := fun e => absurd (hf e) (by decide)
  have i12 : f 1 ≠ f 2 := fun e => absurd (hf e) (by decide)
  rcases Nat.lt_or_gt_of_ne i01 with h01 | h01 <;> rcases Nat.lt_or_gt_of_ne i02 with h02 | h02 <;>
    rcases Nat.lt_or_gt_of_ne i12 with h12 | h12
  all_goals first | omega | (refine ⟨0, ?_⟩; intro a b; fin_cases a <;> fin_cases b <;> simp [hex, rpos, posTbl] <;> omega) | (refine ⟨1, ?_⟩; intro a b; fin_cases a <;> fin_cases b <;> simp [hex, rpos, posTbl] <;> omega) | (refine ⟨2, ?_⟩; intro a b; fin_cases a <;> fin_cases b <;> simp [hex, rpos, posTbl] <;> omega) | (refine ⟨3, ?_⟩; intro a b; fin_cases a <;> fin_cases b <;> simp [hex, rpos, posTbl] <;> omega) | (refine ⟨4, ?_⟩; intro a b; fin_cases a <;> fin_cases b <;> simp [hex, rpos, posTbl] <;> omega) | (refine ⟨5, ?_⟩; intro a b; fin_cases a <;> fin_cases b <;> simp [hex, rpos, posTbl] <;> omega)

open GlobalFormSP in
lemma top_hex (k : Fin 6) : IsTop (hex k) (top k) := by
  have : ∀ k : Fin 6, ∀ y : Fin 3, y ≠ top k → rpos k (top k) < rpos k y := by decide
  exact this k

open GlobalFormSP GlobalForm in
/-- **The Gibbard–Satterthwaite theorem for three alternatives**, in the encoding of rankings
    as injective rank functions: a strategy-proof rule onto `Fin 3`, for any finite set of
    voters, is the dictatorship of one voter. From the degree (`GlobalFormSP.gs`). -/
theorem gs3 [Fintype ι] {G : (ι → Rank (Fin 3)) → Fin 3} (hG : SP G) (hO : Onto G) :
    ∃ i, ∀ π x, IsTop (π i) x → G π = x := by
  let H : (ι → Fin 6) → Fin 3 := fun k => G (fun j => hex (k j))
  have hSP : GlobalFormSP.SP H := by
    intro k i r
    have e : (fun j => hex (setS {i} r k j)) = Function.update (fun j => hex (k j)) i (hex r) := by
      funext j
      by_cases h : j = i
      · subst h; simp [setS]
      · simp [setS, h]
    show ¬ rpos (k i) (G (fun j => hex (setS {i} r k j))) < rpos (k i) (G (fun j => hex (k j)))
    rw [e]
    exact hG (fun j => hex (k j)) i (hex r)
  have hU : UnanimousSP H := fun k => unanimous hG hO fun _ => top_hex k
  obtain ⟨i, hi⟩ := gs hSP hU
  refine ⟨i, fun π x hx => ?_⟩
  choose k hk using fun j => order3 (π j)
  have e1 : G π = H k := (same_order hG hk).symm
  rw [e1, hi k]
  by_contra hne
  have h1 := (hk i x (top (k i))).mp (hx _ hne)
  have h2 := top_hex (k i) x (Ne.symm hne)
  exact lt_asymm h1 h2

end GibbardMany
