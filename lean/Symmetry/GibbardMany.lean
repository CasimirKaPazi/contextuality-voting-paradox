/-
  *The Global Form* (`notes/symmetry/global-form.md`), Section 7, "More alternatives": the
  reduction of the Gibbard–Satterthwaite theorem for any finite number of alternatives to the
  degree on triples. The case of three alternatives is taken from the degree of
  `GlobalFormSP.lean` (`gs`), not from `Strategy/Gibbard73.lean` or Arrow's theorem, and
  everything else is derived from it.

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
  * `Decides G S d`: at every profile in which every voter ranks all of S above everything
    outside S, the outcome is the top of voter d.
  * `triple`: **steps 3 and 4**, every triple a, b, c of distinct alternatives has a voter who
    decides on it. The rule on rankings of `Fin 3`, placed on a, b, c over one fixed ranking of
    the rest (`embed`), has its outcome in the triple (`mem_of_above`, from `pareto`), is
    strategy-proof and onto, so `gs3` gives its dictator. Any profile with a, b, c on top has
    the outcome of the profile with the same order on the triple and the fixed tails, by `mono`,
    so this voter decides whatever the tails.
  * `swap_third`: **step 5**, if d decides on p, q, u, then d decides on p, q, v.
    `pair_decides`: hence the voter who decides on one triple decides on some triple containing
    any given pair x, y (at most three replacements of one alternative).
  * `gs`: **step 6, the Gibbard–Satterthwaite theorem for rankings of any finite set of at
    least three alternatives** and any finite set of voters: a strategy-proof rule onto the
    alternatives is the dictatorship of one voter, `∃ i, ∀ π x, IsTop (π i) x → G π = x`. If the
    outcome y differed from the decider's top x, lifting x and y to the first two places (x
    first for the decider, y first for the others) keeps y by `mono`, while the decider decides
    on a triple containing x and y.

  Compared with the outline of the note: step 4 is not a separate statement about changing the
  tails but enters `triple` through `Decides`, which quantifies over all tails; step 5 is used
  only to reach, from one triple, a triple containing a given pair, not to show that all
  triples have the same dictator (which follows, but is not stated). The rule is assumed onto,
  as in `gs3`, rather than unanimous; unanimity is derived (`unanimous`).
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

/-! ### Steps 3 to 6: from triples to all alternatives -/

/-- A ranking of a finite set, used for the places below the ones that matter. -/
noncomputable def base [Fintype α] : Rank α :=
  ⟨fun z => (Fintype.equivFin α z : ℕ), fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)⟩

/-- The ranking r with x, y and w moved to the first three places, in that order. -/
def top3 (x y w : α) (r : Rank α) : Rank α :=
  ⟨fun z => if z = x then 0 else if z = y then 1 else if z = w then 2 else r.1 z + 3, by
    intro a b h
    simp only at h
    split_ifs at h <;> first | (subst_vars; rfl) | omega | exact r.2 (by omega)⟩

lemma top3_top (x y w : α) (r : Rank α) : IsTop (top3 x y w r) x := by
  intro z hz
  simp only [top3, hz, ↓reduceIte]
  split_ifs <;> omega

lemma top3_lt (x y w : α) (r : Rank α) {s z : α} (hs : s = x ∨ s = y ∨ s = w) (hzx : z ≠ x)
    (hzy : z ≠ y) (hzw : z ≠ w) : (top3 x y w r).1 s < (top3 x y w r).1 z := by
  rcases hs with rfl | rfl | rfl <;> simp only [top3, hzx, hzy, hzw, ↓reduceIte] <;>
    first | omega | (split_ifs <;> omega)

/-- Voter d decides on the set S: at every profile in which every voter ranks all of S above
    everything outside S, the outcome is the top of d. -/
def Decides (G : (ι → Rank α) → α) (S : Finset α) (d : ι) : Prop :=
  ∀ π : ι → Rank α, (∀ i, ∀ s ∈ S, ∀ z ∉ S, (π i).1 s < (π i).1 z) →
    ∀ x, IsTop (π d) x → G π = x

/-- If every voter ranks a nonempty set S above the rest, the outcome lies in S. -/
lemma mem_of_above [Fintype ι] (hG : SP G) (hO : Onto G) {S : Finset α} {π : ι → Rank α}
    (hπ : ∀ i, ∀ s ∈ S, ∀ z ∉ S, (π i).1 s < (π i).1 z) {s0 : α} (hs0 : s0 ∈ S) : G π ∈ S := by
  by_contra h
  exact pareto hG (hO s0) (fun e => h (by rw [← e]; exact hs0)) (fun i => hπ i s0 hs0 _ h) rfl

/-- The three alternatives a, b, c as a function of `Fin 3`. -/
def sel (a b c : α) : Fin 3 → α := ![a, b, c]

/-- Back from the triple to `Fin 3`. -/
def back (a b : α) (z : α) : Fin 3 := if z = a then 0 else if z = b then 1 else 2

/-- A ranking of `Fin 3` placed on a, b, c, with the other alternatives below in the order
    of `base`. -/
noncomputable def embed [Fintype α] (a b c : α) (ρ : Rank (Fin 3)) : Rank α :=
  ⟨fun z => if z = a then ρ.1 0 else if z = b then ρ.1 1 else if z = c then ρ.1 2
    else ρ.1 0 + ρ.1 1 + ρ.1 2 + 1 + (base : Rank α).1 z, by
    intro x y h
    have h01 : ρ.1 0 ≠ ρ.1 1 := fun e => absurd (ρ.2 e) (by decide)
    have h02 : ρ.1 0 ≠ ρ.1 2 := fun e => absurd (ρ.2 e) (by decide)
    have h12 : ρ.1 1 ≠ ρ.1 2 := fun e => absurd (ρ.2 e) (by decide)
    simp only at h
    split_ifs at h <;> first | (subst_vars; rfl) | omega | exact (base : Rank α).2 (by omega)⟩

section triple

variable {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

omit [DecidableEq α] in
lemma sel_inj : Function.Injective (sel a b c) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [sel, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

omit hab hac hbc in
lemma sel_mem (k : Fin 3) : sel a b c k ∈ ({a, b, c} : Finset α) := by
  fin_cases k <;> simp [sel]

omit hab hac hbc in
lemma sel_surj {x : α} (hx : x ∈ ({a, b, c} : Finset α)) : ∃ k, sel a b c k = x := by
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

omit hab hac hbc in
lemma sel_back {z : α} (hz : z ∈ ({a, b, c} : Finset α)) : sel a b c (back a b z) = z := by
  simp only [mem_insert, mem_singleton] at hz
  unfold back
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · rcases hz with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rfl

lemma embed_sel [Fintype α] (ρ : Rank (Fin 3)) (k : Fin 3) :
    (embed a b c ρ).1 (sel a b c k) = ρ.1 k := by
  fin_cases k <;> simp [embed, sel, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

omit hab hac hbc in
lemma embed_above [Fintype α] (ρ : Rank (Fin 3)) {s z : α} (hs : s ∈ ({a, b, c} : Finset α))
    (hz : z ∉ ({a, b, c} : Finset α)) : (embed a b c ρ).1 s < (embed a b c ρ).1 z := by
  simp only [mem_insert, mem_singleton, not_or] at hs hz
  obtain ⟨hza, hzb, hzc⟩ := hz
  simp only [embed, hza, hzb, hzc, ↓reduceIte]
  rcases hs with rfl | rfl | rfl <;> simp only [↓reduceIte] <;> first | omega | (split_ifs <;> omega)

lemma embed_top [Fintype α] {ρ : Rank (Fin 3)} {k : Fin 3} (h : IsTop ρ k) :
    IsTop (embed a b c ρ) (sel a b c k) := by
  intro y hy
  by_cases hyT : y ∈ ({a, b, c} : Finset α)
  · obtain ⟨l, rfl⟩ := sel_surj hyT
    rw [embed_sel hab hac hbc, embed_sel hab hac hbc]
    exact h l fun e => hy (e ▸ rfl)
  · exact embed_above ρ (sel_mem k) hyT

end triple

/-- **Steps 3 and 4.** Every triple of alternatives has a voter who decides on it. The rule on
    the profiles that rank a, b, c on top over the fixed tails of `embed` is strategy-proof and
    onto the triple, so by `gs3` it has a dictator; by monotonicity the outcome at any profile
    with a, b, c on top is the outcome over the fixed tails, so the same voter decides whatever
    the tails. -/
theorem triple [Fintype ι] [Fintype α] (hG : SP G) (hO : Onto G) {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∃ d, Decides G {a, b, c} d := by
  have habove : ∀ (ρ : ι → Rank (Fin 3)) i, ∀ s ∈ ({a, b, c} : Finset α),
      ∀ z ∉ ({a, b, c} : Finset α), (embed a b c (ρ i)).1 s < (embed a b c (ρ i)).1 z :=
    fun ρ i _ hs _ hz => embed_above (ρ i) hs hz
  have hin : ∀ ρ : ι → Rank (Fin 3), G (fun i => embed a b c (ρ i)) ∈ ({a, b, c} : Finset α) :=
    fun ρ => mem_of_above hG hO (habove ρ) (s0 := a) (by simp)
  let H : (ι → Rank (Fin 3)) → Fin 3 := fun ρ => back a b (G (fun i => embed a b c (ρ i)))
  have hH : ∀ ρ, sel a b c (H ρ) = G (fun i => embed a b c (ρ i)) := fun ρ => sel_back (hin ρ)
  have hSP : SP H := by
    intro ρ i r
    have e : (fun j => embed a b c (Function.update ρ i r j)) =
        Function.update (fun j => embed a b c (ρ j)) i (embed a b c r) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have := hG (fun j => embed a b c (ρ j)) i (embed a b c r)
    rw [← e, ← hH, ← hH, embed_sel hab hac hbc, embed_sel hab hac hbc] at this
    exact this
  have hOn : Onto H := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m : Fin 6, GlobalFormSP.top m = k := by revert k; decide
    refine ⟨fun _ => hex m, sel_inj hab hac hbc ?_⟩
    rw [hH]
    exact unanimous hG hO fun _ => embed_top hab hac hbc (hm ▸ top_hex m)
  obtain ⟨d, hd⟩ := gs3 hSP hOn
  refine ⟨d, fun π hπ x hx => ?_⟩
  let ρ : ι → Rank (Fin 3) := fun i =>
    ⟨fun k => (π i).1 (sel a b c k), fun k l h => sel_inj hab hac hbc ((π i).2 h)⟩
  have hρ : ∀ i k, (embed a b c (ρ i)).1 (sel a b c k) = (π i).1 (sel a b c k) :=
    fun i k => embed_sel hab hac hbc _ k
  have hy0 := hin ρ
  have e1 : G π = G (fun i => embed a b c (ρ i)) := mono hG rfl fun i z hz => by
    obtain ⟨k, hk⟩ := sel_surj hy0
    by_cases hzT : z ∈ ({a, b, c} : Finset α)
    · obtain ⟨l, rfl⟩ := sel_surj hzT
      rw [← hk, hρ, hρ] at hz
      rw [← hk]
      exact hz
    · exact hπ i _ hy0 z hzT
  have hxT : x ∈ ({a, b, c} : Finset α) := by
    by_contra hxT
    exact lt_asymm (hx a fun e => hxT (e ▸ by simp)) (hπ d a (by simp) x hxT)
  obtain ⟨k, rfl⟩ := sel_surj hxT
  rw [e1, ← hH, hd ρ k fun l hl => ?_]
  show (π d).1 (sel a b c k) < (π d).1 (sel a b c l)
  exact hx _ fun e => hl (sel_inj hab hac hbc e)

/-- **Step 5.** Replacing the third alternative of a triple keeps the voter who decides on it:
    at the profile where the decider ranks p, q, u and everyone else q, p, u on top, the outcome
    is p; moving v into the place of u keeps p by monotonicity, while a different decider of
    p, q, v would give q. -/
theorem swap_third [Fintype ι] [Fintype α] (hG : SP G) (hO : Onto G) {p q u v : α}
    (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u) (hpv : p ≠ v) (hqv : q ≠ v) {d : ι}
    (hd : Decides G {p, q, u} d) : Decides G {p, q, v} d := by
  by_cases huv : u = v
  · subst huv; exact hd
  obtain ⟨d', hd'⟩ := triple hG hO hpq hpv hqv
  suffices h : d' = d by rw [← h]; exact hd'
  by_contra hne
  let P : ι → Rank α := fun i => if i = d then top3 p q u base else top3 q p u base
  let P' : ι → Rank α := fun i => if i = d then top3 p q v base else top3 q p v base
  have hP : G P = p := hd P (fun i s hs z hz => by
    simp only [mem_insert, mem_singleton, not_or] at hs hz
    obtain ⟨hzp, hzq, hzu⟩ := hz
    by_cases hi : i = d
    · simp only [P, hi, ↓reduceIte]; exact top3_lt _ _ _ _ hs hzp hzq hzu
    · simp only [P, hi, ↓reduceIte]
      exact top3_lt _ _ _ _ (by tauto) hzq hzp hzu) p (by simp only [P, ↓reduceIte]; exact top3_top _ _ _ _)
  have hP' : G P' = p := mono hG hP fun i z hz => by
    have hzp : z ≠ p := fun e => by subst e; exact lt_irrefl _ hz
    by_cases hi : i = d
    · simp only [P', hi, ↓reduceIte]; exact top3_top _ _ _ _ z hzp
    · simp only [P, P', hi, ↓reduceIte] at hz ⊢
      have hzq : z ≠ q := fun e => by subst e; simp [top3] at hz
      simp only [top3, hzp, hzq, ↓reduceIte] at hz ⊢
      split_ifs <;> omega
  have hq : G P' = q := hd' P' (fun i s hs z hz => by
    simp only [mem_insert, mem_singleton, not_or] at hs hz
    obtain ⟨hzp, hzq, hzv⟩ := hz
    by_cases hi : i = d
    · simp only [P', hi, ↓reduceIte]; exact top3_lt _ _ _ _ hs hzp hzq hzv
    · simp only [P', hi, ↓reduceIte]
      exact top3_lt _ _ _ _ (by tauto) hzq hzp hzv) q
    (by simp only [P', hne, ↓reduceIte]; exact top3_top _ _ _ _)
  exact hpq (hP'.symm.trans hq)

/-- Every pair of alternatives lies in a triple on which the voter who decides on a, b, c
    decides. -/
theorem pair_decides [Fintype ι] [Fintype α] (hG : SP G) (hO : Onto G) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {d : ι} (hd : Decides G {a, b, c} d) {x y : α}
    (hxy : x ≠ y) : ∃ w, w ≠ x ∧ w ≠ y ∧ Decides G {x, y, w} d := by
  have perm : ∀ {p q r p' q' r' : α} {d : ι}, ({p, q, r} : Finset α) = {p', q', r'} →
      Decides G {p, q, r} d → Decides G {p', q', r'} d := fun e h => e ▸ h
  have H1 : ∀ v, v ≠ a → v ≠ b → Decides G {a, b, v} d := fun v hva hvb =>
    swap_third hG hO hab hac hbc (Ne.symm hva) (Ne.symm hvb) hd
  by_cases hxa : x = a
  · subst hxa
    by_cases hyb : y = b
    · subst hyb; exact ⟨c, Ne.symm hac, Ne.symm hbc, hd⟩
    · exact ⟨b, Ne.symm hab, Ne.symm hyb,
        perm (by ext; simp; tauto) (H1 y (Ne.symm hxy) hyb)⟩
  by_cases hxb : x = b
  · subst hxb
    by_cases hya : y = a
    · subst hya; exact ⟨c, Ne.symm hbc, Ne.symm hac, perm (by ext; simp; tauto) hd⟩
    · exact ⟨a, hab, Ne.symm hya, perm (by ext; simp; tauto) (H1 y hya (Ne.symm hxy))⟩
  have hx := H1 x hxa hxb
  by_cases hya : y = a
  · subst hya; exact ⟨b, Ne.symm hxb, Ne.symm hab, perm (by ext; simp; tauto) hx⟩
  by_cases hyb : y = b
  · subst hyb; exact ⟨a, Ne.symm hxa, hab, perm (by ext; simp; tauto) hx⟩
  have hx' : Decides G {x, a, b} d := perm (by ext; simp; tauto) hx
  have hy := swap_third hG hO hxa hxb hab hxy (Ne.symm hya) hx'
  exact ⟨a, Ne.symm hxa, Ne.symm hya, perm (by ext; simp; tauto) hy⟩

/-- **The Gibbard–Satterthwaite theorem** for rankings of any finite set of at least three
    alternatives and any finite set of voters: a strategy-proof rule onto the alternatives is
    the dictatorship of one voter. **Step 6**: if the outcome y differed from the top x of the
    decider, lifting x and y to the top two places (x first for the decider, y first for the
    others) keeps y by monotonicity, while the decider decides on a triple containing x and y. -/
theorem gs [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (hG : SP G) (hO : Onto G) :
    ∃ i, ∀ π x, IsTop (π i) x → G π = x := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h3
  obtain ⟨d, hd⟩ := triple hG hO hab hac hbc
  refine ⟨d, fun π x hx => ?_⟩
  by_contra hne
  obtain ⟨w, hwx, hwy, hw⟩ := pair_decides hG hO hab hac hbc hd (Ne.symm hne)
  let P : ι → Rank α := fun i => if i = d then top3 x (G π) w base else top3 (G π) x w base
  have hP : G P = G π := mono hG rfl fun i z hz => by
    have hzy : z ≠ G π := fun e => by subst e; exact lt_irrefl _ hz
    by_cases hi : i = d
    · subst hi
      have hzx : z ≠ x := fun e => by subst e; exact lt_asymm hz (hx _ hne)
      simp only [P, top3, hzx, hzy, ↓reduceIte]
      split_ifs <;> omega
    · simp only [P, hi, ↓reduceIte]; exact top3_top _ _ _ _ z hzy
  have hX : G P = x := hw P (fun i s hs z hz => by
    simp only [mem_insert, mem_singleton, not_or] at hs hz
    obtain ⟨hzx, hzy, hzw⟩ := hz
    by_cases hi : i = d
    · simp only [P, hi, ↓reduceIte]; exact top3_lt _ _ _ _ hs hzx hzy hzw
    · simp only [P, hi, ↓reduceIte]
      exact top3_lt _ _ _ _ (by tauto) hzy hzx hzw) x
    (by simp only [P, ↓reduceIte]; exact top3_top _ _ _ _)
  exact hne (hX.symm.trans hP).symm

end GibbardMany
