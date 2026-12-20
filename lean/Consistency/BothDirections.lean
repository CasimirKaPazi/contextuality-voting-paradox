/-
  Rules on electorates and agendas: *Electorates and Agendas* (`notes/consistency/two-directions.md`,
  Sections 1 to 3), Lemma 1, Theorem 1 and Propositions 2 and 4 (a), (b).

  A rule gives every electorate N, agenda B and profile a set of winners in B, and depends on the rankings of
  the voters of N on B only (`Rule`). A ranking is a bijection with `Fin (m + 3)`, so there are at least
  three alternatives.

  * `voters_weak`, `agendas_weak`: Lemma 1, in each direction the full condition implies the weak one.
  * `dictator`: Step 2. With agendas in full and voters weakly, every electorate has a voter whose first
    alternative is the only winner. This is Arrow's theorem (`Consistency/Arrow.lean`), where voters and
    society may be indifferent; a rule for strict rankings is extended to those profiles by breaking ties in
    one fixed order.
  * `prop2`: Proposition 2, with the converse.
  * `theorem1`: Theorem 1. The order of the voters is given by an injective number for each voter, the
    smallest one first.
  * `default_rule`: Proposition 4 (b), unanimity with a default along an order of the alternatives.
-/
module

public import Mathlib
public import Consistency.Arrow
public import Consistency.TwoDirections
public import Consistency.WeightsAcrossElectorates

@[expose] public section

open Finset WeightsAcrossElectorates

namespace BothDirections

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {m : ℕ}

/-- A rule on electorates and agendas. -/
structure Rule (C : Finset V → Finset A → (V → A ≃ Fin (m + 3)) → Finset A) : Prop where
  sub : ∀ N B P, C N B P ⊆ B
  nonempty : ∀ N B P, N.Nonempty → B.Nonempty → (C N B P).Nonempty
  restrict : ∀ N B P P', (∀ i ∈ N, Agree (P i) (P' i) B) → C N B P = C N B P'

section Conditions

variable (C : Finset V → Finset A → (V → A ≃ Fin (m + 3)) → Finset A)

/-- A single voter's first alternative is the only winner. -/
def Faithful : Prop := ∀ i B P x, First (P i) B x → C {i} B P = {x}

/-- The direction of voters in full: consistency. -/
def VotersFull : Prop := ∀ N₁ N₂ B P, N₁.Nonempty → N₂.Nonempty → Disjoint N₁ N₂ →
  (C N₁ B P ∩ C N₂ B P).Nonempty → C (N₁ ∪ N₂) B P = C N₁ B P ∩ C N₂ B P

/-- The direction of voters weakly: unanimity. -/
def VotersWeak : Prop := ∀ N B P x, N.Nonempty → (∀ i ∈ N, C {i} B P = {x}) → C N B P = {x}

/-- The direction of agendas in full: the choice axiom. -/
def AgendasFull : Prop := ∀ N P B B', N.Nonempty → B' ⊆ B → (C N B P ∩ B').Nonempty →
  C N B' P = C N B P ∩ B'

/-- The direction of agendas weakly: the Condorcet principle for the rule's own pairs. -/
def AgendasWeak : Prop := ∀ N P B x, N.Nonempty → x ∈ B → (∀ y ∈ B, y ≠ x → C N {x, y} P = {x}) →
  C N B P = {x}

end Conditions

variable {C : Finset V → Finset A → (V → A ≃ Fin (m + 3)) → Finset A}

/-! ### Lemma 1 -/

omit [Fintype V] [Fintype A] in
/-- **Lemma 1, voters.** -/
theorem voters_weak (h : VotersFull C) : VotersWeak C := by
  intro N B P x hN
  induction hN using Finset.Nonempty.cons_induction with
  | singleton i => exact fun hi => hi i (by simp)
  | cons i N hi hN ih =>
    intro hall
    have h1 : C {i} B P = {x} := hall i (by simp)
    have h2 : C N B P = {x} := ih fun j hj => hall j (by simp [hj])
    have h3 := h {i} N B P (singleton_nonempty i) hN (disjoint_singleton_left.2 hi)
      (by rw [h1, h2, inter_self]; exact singleton_nonempty x)
    rw [cons_eq_insert, insert_eq, h3, h1, h2, inter_self]

omit [Fintype V] [DecidableEq V] [Fintype A] in
/-- At one profile the choices from the agendas satisfy the choice axiom. -/
lemma rational (hC : Rule C) (h : AgendasFull C) {N : Finset V} (hN : N.Nonempty)
    (P : V → A ≃ Fin (m + 3)) : TwoDirections.Rational fun B => C N B P where
  sub B := hC.sub N B P
  nonempty B hB := hC.nonempty N B P hN hB
  axiom' B B' hsub hne := h N P B B' hN hsub hne

omit [Fintype V] [DecidableEq V] [Fintype A] in
/-- **Lemma 1, agendas.** -/
theorem agendas_weak (hC : Rule C) (h : AgendasFull C) : AgendasWeak C :=
  fun _ P _ _ hN hx hp => TwoDirections.weak_of_full (rational hC h hN P) hx hp

/-! ### Step 2: Arrow's theorem -/

section Ties

variable (R₀ : A ≃ Fin (m + 3))

/-- An ordering with ties broken by the ranking R₀. -/
def Broken (q : Arrow.Rel A) (x y : A) : Prop := q x y = true ∨ (q y x = false ∧ R₀ x < R₀ y)

omit [DecidableEq A] in
/-- The broken ordering is a ranking. -/
lemma exists_broken {q : Arrow.Rel A} (hq : Arrow.IsOrdering q) :
    ∃ R : A ≃ Fin (m + 3), ∀ x y, R x < R y ↔ Broken R₀ q x y := by
  classical
  have irr : ∀ x, ¬ Broken R₀ q x x := fun x h => by
    rcases h with h | h
    · rw [Arrow.ord_irrefl hq x] at h; cases h
    · exact lt_irrefl _ h.2
  have tr : ∀ x y z, Broken R₀ q x y → Broken R₀ q y z → Broken R₀ q x z := by
    rintro x y z (h1 | ⟨h1, r1⟩) (h2 | ⟨h2, r2⟩)
    · exact Or.inl (Arrow.ord_trans hq h1 h2)
    · rcases hq.negTrans x z y h1 with h | h
      · exact Or.inl h
      · rw [h2] at h; cases h
    · rcases hq.negTrans y x z h2 with h | h
      · rw [h1] at h; cases h
      · exact Or.inl h
    · refine Or.inr ⟨?_, r1.trans r2⟩
      by_contra h
      rcases hq.negTrans z y x (by simpa using h) with h | h
      · rw [h2] at h; cases h
      · rw [h1] at h; cases h
  have tot : ∀ x y, x ≠ y → Broken R₀ q x y ∨ Broken R₀ q y x := by
    intro x y hxy
    by_cases h1 : q x y = true
    · exact Or.inl (Or.inl h1)
    by_cases h2 : q y x = true
    · exact Or.inr (Or.inl h2)
    rw [Bool.not_eq_true] at h1 h2
    rcases lt_or_gt_of_ne (R₀.injective.ne hxy) with h | h
    · exact Or.inl (Or.inr ⟨h2, h⟩)
    · exact Or.inr (Or.inr ⟨h1, h⟩)
  let L : LinearOrder A :=
    { le := fun x y => x = y ∨ Broken R₀ q x y
      lt := Broken R₀ q
      le_refl := fun x => Or.inl rfl
      le_trans := by
        rintro x y z (rfl | h1) (rfl | h2)
        exacts [Or.inl rfl, Or.inr h2, Or.inr h1, Or.inr (tr _ _ _ h1 h2)]
      lt_iff_le_not_ge := fun x y => by
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · exact irr _ h
          · exact irr _ (tr _ _ _ h h')
        · rintro ⟨rfl | h, h'⟩
          · exact absurd (Or.inl rfl) h'
          · exact h
      le_antisymm := by
        rintro x y (rfl | h1) (h2 | h2)
        · rfl
        · rfl
        · exact h2.symm
        · exact absurd (tr _ _ _ h1 h2) (irr _)
      le_total := fun x y => by
        by_cases h : x = y
        · exact Or.inl (Or.inl h)
        · exact (tot x y h).imp Or.inr Or.inr
      toDecidableLE := Classical.decRel _ }
  have hcard : Fintype.card A = m + 3 := by rw [Fintype.card_congr R₀, Fintype.card_fin]
  let e := Fintype.orderIsoFinOfCardEq A hcard
  exact ⟨e.symm.toEquiv, fun x y => e.symm.lt_iff_lt⟩

open Classical in
/-- The ranking of an ordering with ties broken by R₀. -/
noncomputable def broken (q : Arrow.Rel A) : A ≃ Fin (m + 3) :=
  if h : Arrow.IsOrdering q then (exists_broken R₀ h).choose else R₀

omit [DecidableEq A] in
lemma broken_lt {q : Arrow.Rel A} (hq : Arrow.IsOrdering q) (x y : A) :
    broken R₀ q x < broken R₀ q y ↔ Broken R₀ q x y := by
  unfold broken
  rw [dite_eq_left hq]
  exact (exists_broken R₀ hq).choose_spec x y

/-- A profile of orderings of the voters of N as a profile of rankings. -/
noncomputable def prof (N : Finset V) (Q : {i // i ∈ N} → Arrow.Rel A) (i : V) : A ≃ Fin (m + 3) :=
  if h : i ∈ N then broken R₀ (Q ⟨i, h⟩) else R₀

omit [Fintype V] [DecidableEq A] in
lemma prof_lt {N : Finset V} {Q : {i // i ∈ N} → Arrow.Rel A} (hQ : ∀ i, Arrow.IsOrdering (Q i))
    {i : V} (hi : i ∈ N) (x y : A) :
    prof R₀ N Q i x < prof R₀ N Q i y ↔ Broken R₀ (Q ⟨i, hi⟩) x y := by
  unfold prof
  rw [dite_eq_left hi]
  exact broken_lt R₀ (hQ _) x y

end Ties

omit [Fintype V] in
/-- **Step 2 (Arrow).** With agendas in full and voters weakly, every electorate has a voter whose first
alternative is the only winner. -/
theorem dictator (R₀ : A ≃ Fin (m + 3)) (hC : Rule C) (hf : Faithful C) (hw : VotersWeak C)
    (ha : AgendasFull C) {N : Finset V} (hN : N.Nonempty) :
    ∃ d ∈ N, ∀ B P x, First (P d) B x → C N B P = {x} := by
  classical
  -- society puts x above y if y does not win on the pair
  let f : ({i // i ∈ N} → Arrow.Rel A) → Arrow.Rel A := fun Q x y =>
    decide (y ∉ C N {y, x} (prof R₀ N Q))
  have hfdef : ∀ Q x y, f Q x y = true ↔ y ∉ C N {y, x} (prof R₀ N Q) := fun Q x y => by
    simp only [f, decide_eq_true_eq]
  have hfdef' : ∀ Q x y, f Q x y = false ↔ y ∈ C N {y, x} (prof R₀ N Q) := fun Q x y => by
    simp only [f, decide_eq_false_iff_not, not_not]
  have cond : Arrow.ArrowConditions f :=
    { ordering := fun Q _ => by
        have hr := rational hC ha hN (prof R₀ N Q)
        refine ⟨fun x y h => ?_, fun x y z h => ?_⟩
        · rw [hfdef] at h
          rw [hfdef']
          exact (TwoDirections.rel_total hr x y).resolve_right h
        · rw [hfdef] at h
          rw [hfdef, hfdef]
          by_contra hn
          rw [not_or, not_not, not_not] at hn
          exact h (TwoDirections.rel_trans hr hn.2 hn.1)
      unanimity := fun Q hQ x y h => by
        rw [hfdef]
        have hne : y ≠ x := fun e => by
          obtain ⟨i, hi⟩ := hN
          have := h ⟨i, hi⟩
          rw [e, Arrow.ord_irrefl (hQ _) x] at this; cases this
        have h1 : C N {y, x} (prof R₀ N Q) = {x} := hw N _ _ x hN fun i hi => hf i _ _ x (by
          rw [pair_comm]
          exact (first_pair _ x y).2 ((prof_lt R₀ hQ hi x y).2 (Or.inl (h ⟨i, hi⟩))).le)
        rw [h1, mem_singleton]; exact hne
      pairwise := fun Q Q' hQ hQ' x y h h' => by
        have e : C N {y, x} (prof R₀ N Q) = C N {y, x} (prof R₀ N Q') := hC.restrict _ _ _ _ (by
          intro i hi u hu v hv
          rw [prof_lt R₀ hQ hi, prof_lt R₀ hQ' hi]
          unfold Broken
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · rw [Arrow.ord_irrefl (hQ _), Arrow.ord_irrefl (hQ' _)]
          · rw [h ⟨i, hi⟩, h' ⟨i, hi⟩]
          · rw [h ⟨i, hi⟩, h' ⟨i, hi⟩]
          · rw [Arrow.ord_irrefl (hQ _), Arrow.ord_irrefl (hQ' _)])
        simp only [f, e] }
  let S : Arrow.Setting A {i // i ∈ N} :=
    { allX := (univ : Finset A).toList
      hallX := fun x => by simp
      f := f
      hf := cond
      a := R₀.symm ⟨0, by omega⟩
      b := R₀.symm ⟨1, by omega⟩
      c := R₀.symm ⟨2, by omega⟩
      hab := R₀.symm.injective.ne (by simp)
      hac := R₀.symm.injective.ne (by simp)
      hbc := R₀.symm.injective.ne (by simp) }
  obtain ⟨k, hk⟩ := Arrow.arrow S (univ : Finset {i // i ∈ N}).toList (fun i => by simp)
  refine ⟨k.1, k.2, fun B P x hx => ?_⟩
  let Q : {i // i ∈ N} → Arrow.Rel A := fun i a b => decide (P i.1 a < P i.1 b)
  have hQ : ∀ i, Arrow.IsOrdering (Q i) := fun i =>
    ⟨fun a b h => by
      simp only [Q, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; exact h.not_gt,
     fun a b c h => by
      simp only [Q, decide_eq_true_eq] at h ⊢
      rcases lt_or_ge (P i.1 a) (P i.1 b) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (h1.trans_lt h)⟩
  have hP : ∀ B', C N B' (prof R₀ N Q) = C N B' P := fun B' => hC.restrict _ _ _ _ (by
    intro i hi u _ v _
    rw [prof_lt R₀ hQ hi]
    simp only [Broken, Q, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    refine ⟨fun h => ?_, Or.inl⟩
    rcases h with h | ⟨h, h'⟩
    · exact h
    · refine lt_of_le_of_ne h fun e => ?_
      rw [(P i).injective e] at h'; exact lt_irrefl _ h')
  refine agendas_weak hC ha N P B x hN hx.1 fun y hy hyx => ?_
  have h1 : P k.1 x < P k.1 y := lt_of_le_of_ne (hx.2 y hy) ((P k.1).injective.ne (Ne.symm hyx))
  have h2 : f Q x y = true := hk Q hQ x y (by simp only [Q, decide_eq_true_eq]; exact h1)
  rw [hfdef, hP, pair_comm] at h2
  obtain ⟨w, hw'⟩ := hC.nonempty N {x, y} P hN ⟨x, by simp⟩
  refine eq_singleton_iff_unique_mem.2 ⟨?_, fun u hu => ?_⟩
  · have := hC.sub _ _ _ hw'
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact hw'
    · exact absurd hw' h2
  · have := hC.sub _ _ _ hu
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · rfl
    · exact absurd hu h2

omit [Fintype A] [DecidableEq A] in
lemma exists_first (R : A ≃ Fin (m + 3)) {B : Finset A} (hB : B.Nonempty) : ∃ x, First R B x := by
  obtain ⟨x, hx, h⟩ := exists_min_image B R hB
  exact ⟨x, hx, h⟩

omit [Fintype V] [DecidableEq V] [Fintype A] in
/-- The converse: if every electorate has such a voter, the rule is faithful and satisfies agendas in full and
voters weakly. -/
theorem of_dictators (hC : Rule C) (d : Finset V → V) (hd : ∀ N, N.Nonempty → d N ∈ N ∧
    ∀ B P x, First (P (d N)) B x → C N B P = {x}) :
    Faithful C ∧ VotersWeak C ∧ AgendasFull C := by
  have hf : Faithful C := fun i B P x hx => by
    obtain ⟨h1, h2⟩ := hd {i} (singleton_nonempty i)
    rw [mem_singleton] at h1
    exact h2 B P x (by rw [h1]; exact hx)
  refine ⟨hf, fun N B P x hN h => ?_, fun N P B B' hN hsub hne => ?_⟩
  · obtain ⟨h1, h2⟩ := hd N hN
    have hx := h _ h1
    have hxB : x ∈ B := hC.sub {d N} B P (by rw [hx]; simp)
    obtain ⟨y, hy⟩ := exists_first (P (d N)) ⟨x, hxB⟩
    have : y = x := by
      have := hf _ _ _ _ hy
      rw [hx] at this; exact (singleton_injective this).symm
    rw [h2 B P y hy, this]
  · obtain ⟨-, h2⟩ := hd N hN
    obtain ⟨w, hw⟩ := hne
    rw [mem_inter] at hw
    obtain ⟨y, hy⟩ := exists_first (P (d N)) ⟨w, hsub hw.2⟩
    have e := h2 B P y hy
    have hwy : w = y := by rw [e, mem_singleton] at hw; exact hw.1
    rw [e, h2 B' P y ⟨hwy ▸ hw.2, fun z hz => hy.2 z (hsub hz)⟩, singleton_inter_of_mem (hwy ▸ hw.2)]

omit [Fintype V] in
/-- **Proposition 2.** -/
theorem prop2 [Nonempty V] (R₀ : A ≃ Fin (m + 3)) (hC : Rule C) :
    (Faithful C ∧ VotersWeak C ∧ AgendasFull C) ↔
      ∃ d : Finset V → V, ∀ N, N.Nonempty → d N ∈ N ∧
        ∀ B P x, First (P (d N)) B x → C N B P = {x} := by
  classical
  constructor
  · rintro ⟨hf, hw, ha⟩
    have h : ∀ N : Finset V, ∃ d, N.Nonempty → d ∈ N ∧
        ∀ B P x, First (P d) B x → C N B P = {x} := fun N => by
      by_cases hN : N.Nonempty
      · exact (dictator R₀ hC hf hw ha hN).imp fun _ h _ => h
      · exact ⟨Classical.arbitrary V, fun h => absurd h hN⟩
    choose d hd using h
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact of_dictators hC d hd

/-! ### Theorem 1 -/

/-- **Theorem 1.** A rule is faithful and satisfies both conditions in full exactly when the voters have an order
such that the only winner is always the first alternative of the voter who comes first. -/
theorem theorem1 [Nonempty V] (R₀ : A ≃ Fin (m + 3)) (hC : Rule C) :
    (Faithful C ∧ VotersFull C ∧ AgendasFull C) ↔
      ∃ e : V → ℕ, Function.Injective e ∧ ∀ N B P i x, i ∈ N → (∀ j ∈ N, e i ≤ e j) →
        First (P i) B x → C N B P = {x} := by
  classical
  constructor
  · rintro ⟨hf, hv, ha⟩
    obtain ⟨d, hd⟩ := (prop2 R₀ hC).1 ⟨hf, voters_weak hv, ha⟩
    have hmem : ∀ N : Finset V, N.Nonempty → d N ∈ N := fun N hN => (hd N hN).1
    have hne : (R₀.symm ⟨0, by omega⟩ : A) ≠ R₀.symm ⟨1, by omega⟩ :=
      R₀.symm.injective.ne (by simp)
    have hglue := TwoDirections.glue_of_consistent d hne fun τ N₁ N₂ hdis h1 h2 hτ => by
      have hR : ∀ i, ∃ R : A ≃ Fin (m + 3), R (τ i) = ⟨0, by omega⟩ := fun i =>
        (move R₀ (τ i) _).imp fun _ h => h.1
      choose P hP using hR
      have hfirst : ∀ i, First (P i) univ (τ i) := fun i =>
        ⟨mem_univ _, fun y _ => by rw [hP i]; exact Fin.mk_le_of_le_val (Nat.zero_le _)⟩
      have e1 := (hd N₁ h1).2 univ P _ (hfirst _)
      have e2 := (hd N₂ h2).2 univ P _ (hfirst _)
      have e3 := (hd (N₁ ∪ N₂) (h1.mono subset_union_left)).2 univ P _ (hfirst _)
      have h := hv N₁ N₂ univ P h1 h2 hdis
        (by rw [e1, e2, hτ, inter_self]; exact singleton_nonempty _)
      rw [e1, e2, e3, hτ, inter_self] at h
      rw [hτ]; exact singleton_injective h
    -- i comes before j if i decides for the two
    let before : V → Finset V := fun j => univ.filter fun i => i ≠ j ∧ d {i, j} = i
    have key : ∀ {i j : V}, i ≠ j → d {i, j} = i → (before i).card < (before j).card := by
      intro i j hij h
      refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2
        ⟨i, by simp [before, hij, h], by simp [before]⟩)
      simp only [before, mem_filter, mem_univ, true_and] at hk ⊢
      have hkj : k ≠ j := fun e => by
        subst e
        have := hk.2
        rw [pair_comm, h] at this; exact hij this
      exact ⟨hkj, TwoDirections.before_trans d hmem hglue hk.1 hij hk.2 h⟩
    refine ⟨fun j => (before j).card, fun i j hij => ?_, fun N B P i x hi hmin hx => ?_⟩
    · by_contra hne'
      have := hmem {i, j} ⟨i, by simp⟩
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact absurd hij (key hne' h).ne
      · exact absurd hij (key (Ne.symm hne') (by rw [pair_comm]; exact h)).ne'
    · have hN : N.Nonempty := ⟨i, hi⟩
      have : d N = i := by
        by_contra hne'
        exact absurd (hmin _ (hmem N hN))
          (not_le.2 (key hne' (TwoDirections.first_of_glue d hmem hglue hi)))
      exact (hd N hN).2 B P x (by rw [this]; exact hx)
  · rintro ⟨e, he, h⟩
    have hmin : ∀ N : Finset V, N.Nonempty → ∃ i ∈ N, ∀ j ∈ N, e i ≤ e j := fun N hN =>
      exists_min_image N e hN
    obtain ⟨hf, hw, ha⟩ := (prop2 R₀ hC).2 (by
      have h' : ∀ N : Finset V, ∃ d, N.Nonempty → d ∈ N ∧
          ∀ B P x, First (P d) B x → C N B P = {x} := fun N => by
        by_cases hN : N.Nonempty
        · obtain ⟨i, h1, h2⟩ := hmin N hN
          exact ⟨i, fun _ => ⟨h1, fun B P x hx => h N B P i x h1 h2 hx⟩⟩
        · exact ⟨Classical.arbitrary V, fun h => absurd h hN⟩
      choose d hd using h'
      exact ⟨d, hd⟩)
    refine ⟨hf, fun N₁ N₂ B P h1 h2 _ hne => ?_, ha⟩
    obtain ⟨i, hi, hi'⟩ := hmin N₁ h1
    obtain ⟨j, hj, hj'⟩ := hmin N₂ h2
    obtain ⟨w, hw'⟩ := hne
    rw [mem_inter] at hw'
    have hB : B.Nonempty := ⟨w, hC.sub _ _ _ hw'.1⟩
    obtain ⟨x, hx⟩ := exists_first (P i) hB
    obtain ⟨y, hy⟩ := exists_first (P j) hB
    have e1 := h N₁ B P i x hi hi' hx
    have e2 := h N₂ B P j y hj hj' hy
    have hxy : x = y := by
      rw [e1, e2, mem_singleton, mem_singleton] at hw'
      exact hw'.1.symm.trans hw'.2
    subst hxy
    rw [e1, e2, inter_self]
    rcases le_total (e i) (e j) with hij | hij
    · refine h _ B P i x (mem_union_left _ hi) (fun k hk => ?_) hx
      rcases mem_union.1 hk with hk | hk
      exacts [hi' k hk, hij.trans (hj' k hk)]
    · refine h _ B P j x (mem_union_right _ hj) (fun k hk => ?_) hy
      rcases mem_union.1 hk with hk | hk
      exacts [hij.trans (hi' k hk), hj' k hk]

/-! ### Unanimity with a default (Proposition 4 (b)) -/

section Default

variable (R₀ : A ≃ Fin (m + 3))

/-- The alternatives that every voter prefers to all earlier ones of the agenda. -/
def ahead (N : Finset V) (B : Finset A) (P : V → A ≃ Fin (m + 3)) : Finset A :=
  B.filter fun x => ∀ y ∈ B, R₀ y < R₀ x → ∀ i ∈ N, P i x < P i y

/-- The latest of them is elected. -/
def latest (N : Finset V) (B : Finset A) (P : V → A ≃ Fin (m + 3)) : Finset A :=
  (ahead R₀ N B P).filter fun x => ∀ y ∈ ahead R₀ N B P, R₀ y ≤ R₀ x

lemma latest_eq {N : Finset V} {B : Finset A} {P : V → A ≃ Fin (m + 3)} {x : A}
    (hx : x ∈ ahead R₀ N B P) (h : ∀ y ∈ ahead R₀ N B P, R₀ y ≤ R₀ x) : latest R₀ N B P = {x} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hx, h⟩, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hy
  exact R₀.injective (le_antisymm (h y h1) (h2 x hx))

/-- **Proposition 4 (b).** The rule elects single winners, is faithful, satisfies voters in full and agendas
weakly, and does not change when the voters are permuted. -/
theorem default_rule : Rule (V := V) (latest R₀) ∧
    (∀ (N : Finset V) (B : Finset A) P, B.Nonempty → ∃ x, latest R₀ N B P = {x}) ∧
    Faithful (V := V) (latest R₀) ∧ VotersFull (V := V) (latest R₀) ∧
    AgendasWeak (V := V) (latest R₀) ∧
    ∀ (σ : Equiv.Perm V) (N : Finset V) (B : Finset A) P,
      latest R₀ (N.image σ) B P = latest R₀ N B (P ∘ σ) := by
  have single : ∀ (N : Finset V) (B : Finset A) P, B.Nonempty → ∃ x, latest R₀ N B P = {x} := by
    intro N B P hB
    obtain ⟨y, hy, hmin⟩ := exists_min_image B R₀ hB
    have hne : (ahead R₀ N B P).Nonempty :=
      ⟨y, mem_filter.2 ⟨hy, fun z hz h => absurd h (not_lt.2 (hmin z hz))⟩⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image _ R₀ hne
    exact ⟨x, latest_eq R₀ hx hmax⟩
  refine ⟨⟨fun N B P x hx => (mem_filter.1 (mem_filter.1 hx).1).1, fun N B P _ hB => ?_,
    fun N B P P' h => ?_⟩, single, fun i B P x hx => ?_, fun N₁ N₂ B P _ _ _ hne => ?_,
    fun N P B x hN hx hp => ?_, fun σ N B P => ?_⟩
  · obtain ⟨x, hx⟩ := single N B P hB
    rw [hx]; exact singleton_nonempty x
  · have : ahead R₀ N B P = ahead R₀ N B P' := filter_congr fun x hx =>
      forall₂_congr fun y hy => imp_congr_right fun _ => forall₂_congr fun i hi => h i hi x hx y hy
    unfold latest; rw [this]
  · refine latest_eq R₀ (mem_filter.2 ⟨hx.1, fun y hy h j hj => ?_⟩) fun y hy => ?_
    · rw [mem_singleton.1 hj]
      exact lt_of_le_of_ne (hx.2 y hy) ((P i).injective.ne fun e => by rw [e] at h; exact lt_irrefl _ h)
    · by_contra h
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      exact absurd (h2 x hx.1 (not_le.1 h) i (by simp)) (not_lt.2 (hx.2 y h1))
  · obtain ⟨x, hx⟩ := hne
    rw [mem_inter] at hx
    obtain ⟨u1, m1⟩ := mem_filter.1 hx.1
    obtain ⟨u2, m2⟩ := mem_filter.1 hx.2
    have hU : x ∈ ahead R₀ (N₁ ∪ N₂) B P := mem_filter.2 ⟨(mem_filter.1 u1).1, fun y hy h i hi => by
      rcases mem_union.1 hi with hi | hi
      exacts [(mem_filter.1 u1).2 y hy h i hi, (mem_filter.1 u2).2 y hy h i hi]⟩
    rw [latest_eq R₀ u1 m1, latest_eq R₀ u2 m2, inter_self]
    refine latest_eq R₀ hU fun y hy => m1 y ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1, fun z hz h i hi => h2 z hz h i (mem_union_left _ hi)⟩
  · refine latest_eq R₀ (mem_filter.2 ⟨hx, fun y hy h i hi => ?_⟩) fun y hy => ?_
    · have h1 := hp y hy fun e => by rw [e] at h; exact lt_irrefl _ h
      have h2 : x ∈ latest R₀ N {x, y} P := by rw [h1]; simp
      exact (mem_filter.1 (mem_filter.1 h2).1).2 y (by simp) h i hi
    · by_contra h
      rw [not_le] at h
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      have hne : y ≠ x := fun e => by rw [e] at h; exact lt_irrefl _ h
      have h3 : x ∈ latest R₀ N {x, y} P := by rw [hp y h1 hne]; simp
      refine absurd ((mem_filter.1 h3).2 y (mem_filter.2 ⟨by simp, fun z hz hzy i hi => ?_⟩))
        (not_le.2 h)
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h2 _ hx h i hi
      · exact absurd hzy (lt_irrefl _)
  · have : ahead R₀ (N.image σ) B P = ahead R₀ N B (P ∘ σ) := by
      unfold ahead
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp]
    unfold latest; rw [this]

end Default

end BothDirections
