/-
  *Electorates and Agendas: Two Directions of Gluing* (`notes/consistency/two-directions.md`): the steps
  of Theorem 1 and Proposition 3 that are not Arrow's theorem.

  * `Rational` (Arrow's choice axiom for one choice function on the subsets of a set of
    alternatives): if some chosen element of B lies in B′ ⊆ B, the choice from B′ is the part
    of the choice from B that lies in B′. `rel_total`, `rel_trans`, `choice_eq_greatest`
    (Step 1 of the proof of Theorem 1, Arrow 1959): the relation "x is chosen from {x, y}" is
    complete and transitive, and the choice from B is the set of its greatest elements.
    `weak_of_full` (Lemma 1, agendas): an alternative that is the only choice from every pair
    with another element of B is the only choice from B.
  * `glue_of_consistent` (Step 3, first half): let every electorate N have a dictator `d N`,
    and let the rule "the first alternative of `d N`" be consistent over disjoint electorates
    for every assignment of first alternatives to the voters. If there are two alternatives,
    the dictator of a union of two disjoint electorates is the dictator of one of them.
  * `first_of_glue`, `before_trans`, `first_unique` (Step 3, second half): then "i is the
    dictator of {i, j}" is transitive, and the dictator of every electorate is its one member
    that is before all its other members. So the dictators come from one order of the voters.
  * `min_glue`, `min_consistent` (the converse): for a linear order of the voters, the first
    present voter is a dictator of this kind, and the rule is consistent.
  * `pair_majority` (Proposition 3): a rule for two alternatives that depends on the numbers
    of voters for each, is faithful, neutral and consistent over disjoint electorates elects
    the alternative with more voters, and both at a tie.

  Not here: Step 2, which is Arrow's theorem (for empirical models it is in `ArrowBase.lean`,
  in another encoding); the frame of profiles on electorates and agendas, which the script
  `scripts/contextuality/two_directions.py` enumerates.
-/

module

public import Mathlib

@[expose] public section

namespace TwoDirections

/-! ### Step 1: a choice function with Arrow's choice axiom -/

section Choice

variable {α : Type*} [DecidableEq α]

/-- Arrow's choice axiom, with choices inside the set and not empty. -/
structure Rational (c : Finset α → Finset α) : Prop where
  sub : ∀ B, c B ⊆ B
  nonempty : ∀ B, B.Nonempty → (c B).Nonempty
  axiom' : ∀ B B', B' ⊆ B → (c B ∩ B').Nonempty → c B' = c B ∩ B'

/-- x is chosen from the pair {x, y}. -/
def Rel (c : Finset α → Finset α) (x y : α) : Prop := x ∈ c {x, y}

theorem rel_total {c : Finset α → Finset α} (h : Rational c) (x y : α) :
    Rel c x y ∨ Rel c y x := by
  obtain ⟨z, hz⟩ := h.nonempty {x, y} ⟨x, by simp⟩
  have := h.sub _ hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · exact Or.inl hz
  · right; unfold Rel; rwa [Finset.pair_comm]

/-- An element chosen from B is chosen from every pair with another element of B. -/
theorem rel_of_mem {c : Finset α → Finset α} (h : Rational c) {B : Finset α} {x y : α}
    (hx : x ∈ c B) (hy : y ∈ B) : Rel c x y := by
  have hsub : ({x, y} : Finset α) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h.sub _ hx
    · exact hy
  have := h.axiom' B {x, y} hsub ⟨x, by simp [hx]⟩
  unfold Rel
  rw [this]; simp [hx]

/-- If y is chosen from B and x is chosen from {x, y}, with x in B, then x is chosen
from B. -/
theorem mem_of_rel {c : Finset α → Finset α} (h : Rational c) {B : Finset α} {x y : α}
    (hy : y ∈ c B) (hx : x ∈ B) (hxy : Rel c x y) : x ∈ c B := by
  have hsub : ({x, y} : Finset α) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact h.sub _ hy
  have := h.axiom' B {x, y} hsub ⟨y, by simp [hy]⟩
  unfold Rel at hxy
  rw [this] at hxy
  exact (Finset.mem_inter.mp hxy).1

theorem rel_trans {c : Finset α → Finset α} (h : Rational c) {x y z : α}
    (hxy : Rel c x y) (hyz : Rel c y z) : Rel c x z := by
  obtain ⟨w, hw⟩ := h.nonempty {x, y, z} ⟨x, by simp⟩
  have hx : x ∈ c {x, y, z} := by
    have := h.sub _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact hw
    · exact mem_of_rel h hw (by simp) hxy
    · exact mem_of_rel h (mem_of_rel h hw (by simp) hyz) (by simp) hxy
  exact rel_of_mem h hx (by simp)

/-- **Step 1.** The choice from B is the set of the greatest elements of B. -/
theorem choice_eq_greatest {c : Finset α → Finset α} (h : Rational c) (B : Finset α) (x : α) :
    x ∈ c B ↔ x ∈ B ∧ ∀ y ∈ B, Rel c x y := by
  constructor
  · intro hx
    exact ⟨h.sub _ hx, fun y hy => rel_of_mem h hx hy⟩
  · rintro ⟨hx, hall⟩
    obtain ⟨w, hw⟩ := h.nonempty B ⟨x, hx⟩
    exact mem_of_rel h hw hx (hall w (h.sub _ hw))

/-- **Lemma 1, agendas.** An alternative that is the only choice from every pair with another
element of B is the only choice from B. -/
theorem weak_of_full {c : Finset α → Finset α} (h : Rational c) {B : Finset α} {x : α}
    (hx : x ∈ B) (hp : ∀ y ∈ B, y ≠ x → c {x, y} = {x}) : c B = {x} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · refine (choice_eq_greatest h B x).mpr ⟨hx, fun y hy => ?_⟩
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨z, hz⟩ := h.nonempty {y, y} ⟨y, by simp⟩
      have := h.sub _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at this
      unfold Rel; rwa [this] at hz
    · unfold Rel; rw [hp y hy hyx]; simp
  · intro z hz
    by_contra hzx
    have h1 := rel_of_mem h hz hx
    unfold Rel at h1
    rw [Finset.pair_comm, hp z (h.sub _ hz) hzx] at h1
    exact hzx (Finset.mem_singleton.mp h1)

end Choice

/-! ### Step 3: from a dictator for every electorate to one order of the voters -/

section Priority

variable {V : Type*} [DecidableEq V]

/-- **Step 3, first half.** If the rule "the first alternative of the dictator of N" is
consistent over disjoint electorates, for every assignment τ of first alternatives, the
dictator of a union is the dictator of one of the parts. -/
theorem glue_of_consistent {A : Type*} [DecidableEq A] (d : Finset V → V) {x y : A}
    (hxy : x ≠ y)
    (hcons : ∀ (τ : V → A) (N₁ N₂ : Finset V), Disjoint N₁ N₂ → N₁.Nonempty → N₂.Nonempty →
      τ (d N₁) = τ (d N₂) → τ (d (N₁ ∪ N₂)) = τ (d N₁))
    (N₁ N₂ : Finset V) (hdis : Disjoint N₁ N₂) (h1 : N₁.Nonempty) (h2 : N₂.Nonempty) :
    d (N₁ ∪ N₂) = d N₁ ∨ d (N₁ ∪ N₂) = d N₂ := by
  by_contra hno
  push Not at hno
  have := hcons (fun i => if i = d N₁ ∨ i = d N₂ then x else y) N₁ N₂ hdis h1 h2 (by simp)
  simp only [hno.1, hno.2, or_self, true_or, ↓reduceIte] at this
  exact hxy this.symm

variable (d : Finset V → V)

/-- **Step 3, second half.** The dictator of N is the dictator of every pair it forms with
another member of N. -/
theorem first_of_glue (hmem : ∀ N : Finset V, N.Nonempty → d N ∈ N)
    (hglue : ∀ N₁ N₂ : Finset V, Disjoint N₁ N₂ → N₁.Nonempty → N₂.Nonempty →
      d (N₁ ∪ N₂) = d N₁ ∨ d (N₁ ∪ N₂) = d N₂)
    {N : Finset V} {j : V} (hj : j ∈ N) : d {d N, j} = d N := by
  have hN : N.Nonempty := ⟨j, hj⟩
  by_cases hjf : j = d N
  · rw [hjf]
    have := hmem {d N, d N} ⟨d N, by simp⟩
    simpa using this
  set R := N \ {d N, j} with hR
  by_cases hRe : R = ∅
  · -- N is the pair
    have hNeq : N = {d N, j} := by
      apply Finset.Subset.antisymm
      · exact Finset.sdiff_eq_empty_iff_subset.mp hRe
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hmem N hN
        · exact hj
    have e : d {d N, j} = d N := by
      conv_lhs => rw [← hNeq]
    exact e
  · have hRn : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRe
    have hdis : Disjoint ({d N, j} : Finset V) R := by
      rw [hR]; exact Finset.disjoint_sdiff
    have hun : ({d N, j} : Finset V) ∪ R = N := by
      rw [hR]
      apply Finset.union_sdiff_of_subset
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hmem N hN
      · exact hj
    have := hglue {d N, j} R hdis ⟨j, by simp⟩ hRn
    rw [hun] at this
    rcases this with h | h
    · exact h.symm
    · exfalso
      have hin := hmem R hRn
      rw [← h, hR] at hin
      simp at hin

/-- "i is the dictator of the pair {i, j}" is transitive. -/
theorem before_trans (hmem : ∀ N : Finset V, N.Nonempty → d N ∈ N)
    (hglue : ∀ N₁ N₂ : Finset V, Disjoint N₁ N₂ → N₁.Nonempty → N₂.Nonempty →
      d (N₁ ∪ N₂) = d N₁ ∨ d (N₁ ∪ N₂) = d N₂)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (h1 : d {i, j} = i) (h2 : d {j, k} = j) :
    d {i, k} = i := by
  have hf := hmem {i, j, k} ⟨i, by simp⟩
  have hi := first_of_glue d hmem hglue (N := {i, j, k}) (j := i) (by simp)
  have hj := first_of_glue d hmem hglue (N := {i, j, k}) (j := j) (by simp)
  have hk := first_of_glue d hmem hglue (N := {i, j, k}) (j := k) (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with h | h | h
  · rw [h] at hk; exact hk
  · rw [h, Finset.pair_comm, h1] at hi; exact absurd hi hij
  · rw [h, Finset.pair_comm, h2] at hj; exact absurd hj hjk

/-- The dictator of N is its only member that is the dictator of every pair it forms with
another member. -/
theorem first_unique (hmem : ∀ N : Finset V, N.Nonempty → d N ∈ N)
    (hglue : ∀ N₁ N₂ : Finset V, Disjoint N₁ N₂ → N₁.Nonempty → N₂.Nonempty →
      d (N₁ ∪ N₂) = d N₁ ∨ d (N₁ ∪ N₂) = d N₂)
    {N : Finset V} {f : V} (hf : f ∈ N) (hall : ∀ j ∈ N, d {f, j} = f) : f = d N := by
  have h1 := first_of_glue d hmem hglue hf
  have h2 := hall (d N) (hmem N ⟨f, hf⟩)
  rw [Finset.pair_comm, h2] at h1
  exact h1

end Priority

/-! ### The converse: an order of the voters -/

section Order

variable {V : Type*} [LinearOrder V]

/-- The first voter of a union is the first voter of one of the parts. -/
theorem min_glue (N₁ N₂ : Finset V) (h1 : N₁.Nonempty) (h2 : N₂.Nonempty) :
    (N₁ ∪ N₂).min' (h1.mono Finset.subset_union_left) = N₁.min' h1 ∨
      (N₁ ∪ N₂).min' (h1.mono Finset.subset_union_left) = N₂.min' h2 := by
  have hm := Finset.min'_mem (N₁ ∪ N₂) (h1.mono Finset.subset_union_left)
  rcases Finset.mem_union.mp hm with h | h
  · left
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.min'_mem _ h1)))
      (Finset.min'_le _ _ h)
  · right
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.min'_mem _ h2)))
      (Finset.min'_le _ _ h)

/-- Following the first present voter is consistent: if the first voters of two electorates
have the same first alternative, the first voter of the union has it. -/
theorem min_consistent {A : Type*} (τ : V → A) (N₁ N₂ : Finset V) (h1 : N₁.Nonempty)
    (h2 : N₂.Nonempty) (h : τ (N₁.min' h1) = τ (N₂.min' h2)) :
    τ ((N₁ ∪ N₂).min' (h1.mono Finset.subset_union_left)) = τ (N₁.min' h1) := by
  rcases min_glue N₁ N₂ h1 h2 with e | e
  · rw [e]
  · rw [e, h]

end Order

/-! ### Proposition 3: two alternatives -/

/-- **Proposition 3.** A rule for two alternatives `true`, `false` that depends on the numbers
k and l of voters for each. If one voter alone elects its alternative, exchanging the
alternatives exchanges the winners, and the rule is consistent over disjoint electorates,
then it elects the alternative with more voters, and both at a tie. -/
theorem pair_majority (c : ℕ → ℕ → Finset Bool)
    (hne : ∀ k l, 0 < k + l → (c k l).Nonempty)
    (hfaith : c 1 0 = {true})
    (hneut : ∀ k l b, b ∈ c k l ↔ (!b) ∈ c l k)
    (hcons : ∀ k l k' l', (c k l ∩ c k' l').Nonempty → c (k + k') (l + l') = c k l ∩ c k' l') :
    ∀ k l, 0 < k + l →
      c k l = if l < k then {true} else if k < l then {false} else Finset.univ := by
  -- all voters for one alternative
  have hk0 : ∀ k, c (k + 1) 0 = {true} := by
    intro k
    induction k with
    | zero => simpa using hfaith
    | succ k ih =>
      have := hcons (k + 1) 0 1 0 (by rw [ih, hfaith]; simp)
      rw [ih, hfaith] at this
      simpa using this
  have h0l : ∀ l, c 0 (l + 1) = {false} := by
    intro l
    ext b
    rw [hneut, hk0]
    cases b <;> simp
  -- ties
  have h11 : c 1 1 = Finset.univ := by
    obtain ⟨b, hb⟩ := hne 1 1 (by norm_num)
    have hb' := (hneut 1 1 b).mp hb
    ext z
    simp only [Finset.mem_univ, iff_true]
    cases b <;> cases z <;> first | exact hb | exact hb'
  have hjj : ∀ j, c (j + 1) (j + 1) = Finset.univ := by
    intro j
    induction j with
    | zero => simpa using h11
    | succ j ih =>
      have := hcons (j + 1) (j + 1) 1 1 (by rw [ih, h11]; simp)
      rw [ih, h11] at this
      simpa using this
  intro k l hkl
  rcases lt_trichotomy l k with h | h | h
  · simp only [h, ↓reduceIte]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using hk0 e
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      have := hcons (j + 1) (j + 1) (e + 1) 0 (by rw [hjj, hk0]; simp)
      rw [hjj, hk0] at this
      have e2 : j + 1 + e + 1 = j + 1 + (e + 1) := by ring
      rw [e2]
      simpa using this
  · subst h
    simp only [lt_irrefl, ↓reduceIte]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    exact hjj j
  · have hn : ¬ l < k := by omega
    simp only [hn, h, ↓reduceIte]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h0l e
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have := hcons (j + 1) (j + 1) 0 (e + 1) (by rw [hjj, h0l]; simp)
      rw [hjj, h0l] at this
      have e2 : j + 1 + e + 1 = j + 1 + (e + 1) := by ring
      rw [e2]
      simpa using this

end TwoDirections
