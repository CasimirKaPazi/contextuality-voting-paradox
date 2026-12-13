/-
  The step from profiles to strengths, for Propositions 19 and 20 of
  *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9): ranked pairs
  and the Schulze method with the voters voting again.

  Setting. Voters ι give every candidate a level (higher is better, equal
  levels for equal ranks); a voter compares u and v by the sign of the
  difference (`cmp`). The strength of a pair is a list: the margin, then
  the comparisons of the voters drawn so far, in turn (`strength`), compared
  in lexicographic order.
  * `strength_dup`, `strength_dups`: a voter drawn after a voter with the
    same comparisons changes no comparison between strengths: lists of equal
    length that differ are decided before the new entry, and lists that are
    equal stay equal, since the new entry repeats an old one. This is the
    note's "entries of a ballot that occurs twice, which change no
    comparison". `strength_dup_mid`: the same for a repeated ballot
    anywhere after its first appearance, so the order of the merged ballots
    without repetitions (`DrawnVoters.newImgs`) gives the same comparisons
    as the merged sequence with them.
  * `beats_congr`, `winner_congr`: the Schulze method depends only on how
    strengths compare: a level can be taken among the strengths
    (`reach_eq_level`). `order_congr`: so does the order of Zavist and
    Tideman for ranked pairs, since two lists sorted strictly by the same
    comparisons with the same members are equal (`eq_of_pairwise`).
    `winner_dups`, `order_dups`: hence the winners and the order of the
    pairs stay as they are while voters with ballots already drawn are
    drawn.
  * `cloneStrengths`: for a profile of p′ in which X is a set of clones for
    every voter (`IsClones`: each outsider above, below or level with all
    clones), and the merged profile with x at the level of one clone
    (`merge`), the lists along the same drawn voters satisfy
    `Schulze.CloneStrengths` exactly.
  * `prop20_profile_outsider`, `prop20_profile_member`: so at every stage
    of drawing, an outsider wins in p′ exactly when it wins in p, and some
    clone wins exactly when x does. `prop19_profile_matching`: the orders of
    the pairs of Zavist and Tideman match (`RankedPairs.matching_zt`), when
    the last ballot of p′ ranks each clone among the outsiders as that of p
    ranks x.

  The two profiles are drawn with the same voters. p′ has at least as many
  different ballots as p, so it may draw on after every ballot of p has
  come up; by `winner_dups` and `order_dups` this changes nothing for p.

  Elsewhere: the probabilities over the drawn voters (`DrawnVoters.lean`),
  the last ballot drawn along the tree of clone sets (`CloneOrder.lean`), and
  the rules that stop when one winner is left (`RankedPairsRule.lean`,
  `SchulzeRule.lean`).
-/

module

public import Mathlib
public import Symmetry.Schulze
public import Symmetry.RankedPairs

@[expose] public section

open Finset

namespace ProfileStrengths

/-! ### Strengths as lists -/

section Lists

variable {α ι : Type*} [Fintype ι]

/-- A voter's comparison of u and v: 1, 0 or −1, from levels (higher is
    better, equal levels for equal ranks). -/
def cmp (b : α → ℤ) (u v : α) : ℤ := Int.sign (b u - b v)

/-- The margin of u over v. -/
def marg (b : ι → α → ℤ) (u v : α) : ℤ := ∑ i, cmp (b i) u v

/-- The strength of the pair (u, v) as a list: the margin, then the
    comparisons of the voters drawn, in turn. -/
def strength (b : ι → α → ℤ) (s : List ι) (u v : α) : List ℤ :=
  marg b u v :: s.map fun i => cmp (b i) u v

lemma cmp_swap (b : α → ℤ) (u v : α) : cmp b v u = -cmp b u v := by
  unfold cmp; rw [← Int.sign_neg, neg_sub]

/-- Two lists of equal length that differ compare as any extensions of
    them do. -/
lemma lt_append_iff {l₁ l₂ : List ℤ} (hlen : l₁.length = l₂.length) (hne : l₁ ≠ l₂)
    (t₁ t₂ : List ℤ) : l₁ ++ t₁ < l₂ ++ t₂ ↔ l₁ < l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons c l₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, List.cons_lt_cons_iff]
      by_cases hac : a = c
      · subst hac
        have : l₁ ≠ l₂ := fun h => hne (by rw [h])
        simp [ih hlen this]
      · simp [hac]

/-- **A ballot that occurs twice changes no comparison.** If the voter j
    has the ballot of a voter already drawn, drawing j as well leaves every
    comparison between strengths as it was. -/
lemma strength_dup (b : ι → α → ℤ) {s : List ι} {i j : ι} (hi : i ∈ s)
    (hj : ∀ u v, cmp (b j) u v = cmp (b i) u v)
    (u v w z : α) :
    strength b (s ++ [j]) u v < strength b (s ++ [j]) w z ↔
      strength b s u v < strength b s w z := by
  have e : ∀ u v, strength b (s ++ [j]) u v = strength b s u v ++ [cmp (b j) u v] := by
    intro u v; simp [strength]
  rw [e, e]
  by_cases hne : strength b s u v = strength b s w z
  · -- equal lists: the comparison of j is that of i, which is in both
    have hci : cmp (b i) u v = cmp (b i) w z := by
      have := congrArg (fun l => l.tail) hne
      simp only [strength, List.tail_cons] at this
      exact List.map_inj_left.1 this i hi
    rw [hne, hj, hj, hci]
    simp only [lt_irrefl]
  · exact lt_append_iff (by simp [strength]) hne _ _

/-- Two strength functions that compare all pairs alike. -/
def SameOrder {S₁ S₂ : Type*} [LT S₁] [LT S₂] (d₁ : α → α → S₁) (d₂ : α → α → S₂) : Prop :=
  ∀ u v w z, d₁ u v < d₁ w z ↔ d₂ u v < d₂ w z

lemma append_lt_append_left (A B B' : List ℤ) : A ++ B < A ++ B' ↔ B < B' := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [ih]

/-- **A ballot that occurs twice, anywhere later.** A voter with the
    comparisons of a voter drawn before, inserted at any later place, changes
    no comparison between strengths. -/
lemma strength_dup_mid (b : ι → α → ℤ) {s₁ s₂ : List ι} {i j : ι} (hi : i ∈ s₁)
    (hj : ∀ u v, cmp (b j) u v = cmp (b i) u v) :
    SameOrder (strength b (s₁ ++ j :: s₂)) (strength b (s₁ ++ s₂)) := by
  intro u v w z
  have e1 : ∀ u v, strength b (s₁ ++ j :: s₂) u v =
      strength b s₁ u v ++ (cmp (b j) u v :: s₂.map fun i => cmp (b i) u v) := by
    intro u v; simp [strength]
  have e2 : ∀ u v, strength b (s₁ ++ s₂) u v =
      strength b s₁ u v ++ s₂.map fun i => cmp (b i) u v := by
    intro u v; simp [strength]
  rw [e1, e1, e2, e2]
  by_cases hne : strength b s₁ u v = strength b s₁ w z
  · have hci : cmp (b i) u v = cmp (b i) w z := by
      have := congrArg (fun l => l.tail) hne
      simp only [strength, List.tail_cons] at this
      exact List.map_inj_left.1 this i hi
    rw [hne, append_lt_append_left, append_lt_append_left, hj, hj, hci,
      List.cons_lt_cons_iff]
    simp
  · rw [lt_append_iff (by simp [strength]) hne, lt_append_iff (by simp [strength]) hne]

/-- **Voters drawn after every ballot has come up change no comparison.** -/
lemma strength_dups (b : ι → α → ℤ) (s : List ι) {t : List ι}
    (ht : ∀ j ∈ t, ∃ i ∈ s, ∀ u v, cmp (b j) u v = cmp (b i) u v) :
    SameOrder (strength b (s ++ t)) (strength b s) := by
  induction t using List.reverseRecOn with
  | nil => intro u v w z; simp
  | append_singleton t j ih =>
    intro u v w z
    obtain ⟨i, hi, hj⟩ := ht j (by simp)
    rw [← List.append_assoc, strength_dup b (List.mem_append_left t hi) hj,
      ih (fun j' hj' => ht j' (by simp [hj'])) u v w z]

end Lists

/-! ### The rules depend only on the comparisons of the strengths -/

section Compare

open Schulze

variable {α : Type*} [Fintype α] {S₁ S₂ : Type*} [LinearOrder S₁] [LinearOrder S₂]

/-- A level can be taken among the strengths. -/
lemma reach_eq_level {d : α → α → S₁} {s : S₁} {u v : α} (h : Reach d s u v) :
    ∃ a b : α, ∀ x y, Reach d s x y ↔ Reach d (d a b) x y := by
  classical
  set T := (univ : Finset (α × α)).filter fun p => s ≤ d p.1 p.2
  have hT : T.Nonempty := by
    obtain ⟨c, hc⟩ : ∃ c, Step d s u c := by
      induction h with
      | single h1 => exact ⟨_, h1⟩
      | tail _ _ ih => exact ih
    exact ⟨(u, c), by simp [T, hc.2]⟩
  obtain ⟨m, hm, hmin⟩ := T.exists_min_image (fun p => d p.1 p.2) hT
  have hsm : s ≤ d m.1 m.2 := by simpa [T] using hm
  have hstep : Step d s = Step d (d m.1 m.2) := by
    funext x y
    simp only [Step, eq_iff_iff]
    refine and_congr_right fun _ =>
      ⟨fun h => hmin (x, y) (by simp [T, h]), fun h => hsm.trans h⟩
  exact ⟨m.1, m.2, fun x y => by unfold Reach; rw [hstep]⟩

omit [Fintype α] in
lemma reach_congr {d₁ : α → α → S₁} {d₂ : α → α → S₂} (h : SameOrder d₁ d₂) (a b : α) :
    Reach d₁ (d₁ a b) = Reach d₂ (d₂ a b) := by
  have : Step d₁ (d₁ a b) = Step d₂ (d₂ a b) := by
    funext x y
    simp only [Step, ← not_lt, h x y a b]
  unfold Reach; rw [this]

lemma beats_of_same {d₁ : α → α → S₁} {d₂ : α → α → S₂} (h : SameOrder d₁ d₂) {u v : α}
    (hb : Beats d₁ u v) : Beats d₂ u v := by
  obtain ⟨s, h1, h2⟩ := hb
  obtain ⟨a, b, hab⟩ := reach_eq_level h1
  refine ⟨d₂ a b, ?_, ?_⟩
  · rw [← reach_congr h]; exact (hab u v).1 h1
  · rw [← reach_congr h]; exact fun h3 => h2 ((hab v u).2 h3)

/-- **Schulze compares only strengths.** Strengths that compare all pairs
    alike have the same relation "beats" and the same winners. -/
theorem beats_congr {d₁ : α → α → S₁} {d₂ : α → α → S₂} (h : SameOrder d₁ d₂) (u v : α) :
    Beats d₁ u v ↔ Beats d₂ u v :=
  ⟨beats_of_same h, beats_of_same fun u v w z => (h u v w z).symm⟩

theorem winner_congr {d₁ : α → α → S₁} {d₂ : α → α → S₂} (h : SameOrder d₁ d₂) (u : α) :
    Winner d₁ u ↔ Winner d₂ u :=
  forall_congr' fun v => not_congr (beats_congr h v u)

end Compare

/-! ### Ranked pairs compares only strengths -/

section RP

open RankedPairs

variable {α : Type*} {S₁ S₂ : Type*} [LinearOrder S₁] [LinearOrder S₂]

/-- Two lists sorted by a strict relation, with the same members, are
    equal. -/
lemma eq_of_pairwise {β : Type*} {r : β → β → Prop} (hasym : ∀ a b, r a b → ¬ r b a) :
    ∀ {l₁ l₂ : List β}, l₁.Pairwise r → l₂.Pairwise r → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], c :: _, _, _, h => by simpa using (h c).2 (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).1 (by simp)
  | a :: t₁, c :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hirr : ∀ x, ¬ r x x := fun x hx => hasym x x hx hx
    have hac : a = c := by
      by_contra hne
      have hc : c ∈ t₁ := ((List.mem_cons.1 ((h c).2 (by simp))).resolve_left (Ne.symm hne))
      have ha : a ∈ t₂ := ((List.mem_cons.1 ((h a).1 (by simp))).resolve_left hne)
      exact hasym _ _ (h₁.1 c hc) (h₂.1 a ha)
    subst hac
    congr 1
    refine eq_of_pairwise hasym h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.1 ((h x).1 (by simp [hx])) with rfl | hx'
      · exact absurd (h₁.1 _ hx) (hirr _)
      · exact hx'
    · rcases List.mem_cons.1 ((h x).2 (by simp [hx])) with rfl | hx'
      · exact absurd (h₂.1 _ hx) (hirr _)
      · exact hx'

lemma ztKey_congr {d₁ : α → α → S₁} {d₂ : α → α → S₂} (h : SameOrder d₁ d₂) (r : α → ℕ)
    (e f : α × α) : ztKey d₁ r e < ztKey d₁ r f ↔ ztKey d₂ r e < ztKey d₂ r f := by
  have heq : d₁ e.1 e.2 = d₁ f.1 f.2 ↔ d₂ e.1 e.2 = d₂ f.1 f.2 := by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt,
      h f.1 f.2 e.1 e.2, h e.1 e.2 f.1 f.2]
  simp only [ztKey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    EmbeddingLike.apply_eq_iff_eq, h f.1 f.2 e.1 e.2, heq]

/-- **Ranked pairs compares only strengths.** Orders sorted strictly by the
    key of Zavist and Tideman, for strengths that compare all pairs alike,
    with the same pairs, are the same order, so they lock the same pairs. -/
theorem order_congr {d₁ : α → α → S₁} {d₂ : α → α → S₂} (h : SameOrder d₁ d₂) (r : α → ℕ)
    {ord₁ ord₂ : List (α × α)} (hs₁ : ord₁.Pairwise fun e f => ztKey d₁ r e < ztKey d₁ r f)
    (hs₂ : ord₂.Pairwise fun e f => ztKey d₂ r e < ztKey d₂ r f)
    (hmem : ∀ e, e ∈ ord₁ ↔ e ∈ ord₂) : ord₁ = ord₂ :=
  eq_of_pairwise (r := fun e f => ztKey d₁ r e < ztKey d₁ r f) (fun _ _ h1 h2 => lt_asymm h1 h2)
    hs₁ (hs₂.imp fun hef => (ztKey_congr h r _ _).2 hef) hmem

end RP

/-! ### Profiles with a set of clones -/

section Clones

open Schulze

variable {O X ι : Type*} [Fintype ι]

/-- X is a set of clones for every voter: each outsider is above all
    clones, below all, or level with all. -/
def IsClones (b : ι → O ⊕ X → ℤ) : Prop :=
  ∀ i u k l, cmp (b i) (.inl u) (.inr k) = cmp (b i) (.inl u) (.inr l)

/-- The merged profile, with x at the level of the clone k₀. -/
def merge (b : ι → O ⊕ X → ℤ) (k₀ : X) : ι → Option O → ℤ := fun i a => b i (lift k₀ a)

/-- **From profiles to strengths.** With the same voters drawn, the lists of
    the clones against every outsider are those of x in the merged
    profile. -/
theorem cloneStrengths {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X) (s : List ι) :
    CloneStrengths (strength (merge b k₀) s) (strength b s) where
  out_out u v := rfl
  out_cl u k := by
    simp only [strength, marg]
    rw [List.map_inj_left.2 fun i _ => hb i u k k₀, sum_congr rfl fun i _ => hb i u k k₀]
    rfl
  cl_out k u := by
    simp only [strength, marg]
    have : ∀ i, cmp (b i) (.inr k) (.inl u) = cmp (b i) (.inr k₀) (.inl u) := fun i => by
      rw [cmp_swap, cmp_swap (b i) (.inl u) (.inr k₀), hb i u k k₀]
    rw [List.map_inj_left.2 fun i _ => this i, sum_congr rfl fun i _ => this i]
    rfl

/-- **Proposition 20 on profiles, outsiders.** At every stage, an outsider is
    a Schulze winner of p′ exactly when it is one of the merged profile. -/
theorem prop20_profile_outsider [Nonempty X] {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X)
    (s : List ι) (u : O) :
    Winner (strength b s) (.inl u : O ⊕ X) ↔ Winner (strength (merge b k₀) s) (some u) :=
  prop20_outsider (cloneStrengths hb k₀ s) u

/-- **Proposition 20 on profiles, clones.** At every stage, some clone is a
    Schulze winner of p′ exactly when x is one of the merged profile. -/
theorem prop20_profile_member [Fintype X] [Nonempty X] {b : ι → O ⊕ X → ℤ} (hb : IsClones b)
    (k₀ : X) (s : List ι) :
    (∃ k : X, Winner (strength b s) (.inr k : O ⊕ X)) ↔ Winner (strength (merge b k₀) s) none :=
  prop20_some_member (cloneStrengths hb k₀ s)

/-- **Proposition 19 on profiles.** With the same voters drawn, the orders of
    Zavist and Tideman of p′ and of the merged profile match, when the last
    ballot of p′ ranks every clone among the outsiders as the last ballot of
    p ranks x. -/
theorem prop19_profile_matching [DecidableEq O] [DecidableEq X] {b : ι → O ⊕ X → ℤ}
    (hb : IsClones b) (k₀ : X) (s : List ι) {r : Option O → ℕ} {r' : O ⊕ X → ℕ}
    (hr : ∀ k a c, r' (lift k a) ≤ r' (lift k c) ↔ r a ≤ r c) (z : List ℤ)
    {ord' : List ((O ⊕ X) × (O ⊕ X))} {ord : List (Option O × Option O)}
    (hmem' : ∀ e, e ∈ ord' ↔ e.1 ≠ e.2 ∧ z < strength b s e.1 e.2)
    (hmem : ∀ e, e ∈ ord ↔ e.1 ≠ e.2 ∧ z < strength (merge b k₀) s e.1 e.2)
    (hs' : ord'.Pairwise fun e f => RankedPairs.ztKey (strength b s) r' e <
      RankedPairs.ztKey (strength b s) r' f)
    (hs : ord.Pairwise fun e f => RankedPairs.ztKey (strength (merge b k₀) s) r e <
      RankedPairs.ztKey (strength (merge b k₀) s) r f) :
    RankedPairs.Matching ord' ord :=
  RankedPairs.matching_zt (cloneStrengths hb k₀ s) hr z hmem' hmem hs' hs

omit [Fintype ι] in
/-- Voters with the same ballot of p′ have the same merged ballot. -/
lemma cmp_merge {b : ι → O ⊕ X → ℤ} (k₀ : X) {i j : ι}
    (h : ∀ u v, cmp (b j) u v = cmp (b i) u v) (a c : Option O) :
    cmp (merge b k₀ j) a c = cmp (merge b k₀ i) a c := h _ _

/-- **Drawing on after every ballot has come up changes no Schulze winner.**
    In particular p, which has fewer ballots than p′, keeps its winners
    while the voters of p′ are still being drawn. -/
theorem winner_dups {α : Type*} [Fintype α] (b : ι → α → ℤ) (s : List ι) {t : List ι}
    (ht : ∀ j ∈ t, ∃ i ∈ s, ∀ u v, cmp (b j) u v = cmp (b i) u v) (a : α) :
    Winner (strength b (s ++ t)) a ↔ Winner (strength b s) a :=
  winner_congr (strength_dups b s ht) a

/-- The same for ranked pairs: the order of the pairs does not change. -/
theorem order_dups {α : Type*} (b : ι → α → ℤ) (s : List ι) {t : List ι}
    (ht : ∀ j ∈ t, ∃ i ∈ s, ∀ u v, cmp (b j) u v = cmp (b i) u v) (r : α → ℕ)
    {ord₁ ord₂ : List (α × α)}
    (hs₁ : ord₁.Pairwise fun e f => RankedPairs.ztKey (strength b (s ++ t)) r e <
      RankedPairs.ztKey (strength b (s ++ t)) r f)
    (hs₂ : ord₂.Pairwise fun e f => RankedPairs.ztKey (strength b s) r e <
      RankedPairs.ztKey (strength b s) r f)
    (hmem : ∀ e, e ∈ ord₁ ↔ e ∈ ord₂) : ord₁ = ord₂ :=
  order_congr (strength_dups b s ht) r hs₁ hs₂ hmem

end Clones

end ProfileStrengths
