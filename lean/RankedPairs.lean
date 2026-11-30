/-
  Proposition 19 of *Equality of Voters and Alternatives*
  (`notes/equality-of-voters-and-alternatives.md`, Section 9), condition 2′:
  ranked pairs, on integer margins.

  Setting. Candidates form a finite type α with skew-symmetric margins
  G : α → α → ℤ. Ranked pairs goes through the ordered pairs of different
  candidates in an order (`Admissible`): a list without repetition that
  contains every pair with a positive margin, may contain others, and never
  puts a pair before one with a larger margin. Ties between pairs of equal
  margin are left to the order, so every way of breaking them is covered.
  Going along the list, a pair (u, v) is locked unless the pairs locked
  before it already lead from v to u (`lock`). The winners are the
  candidates with no locked pair against them (`RPWinner`). A strict ranking
  r is an injective map f into ℕ, smaller is better, with margins
  `Schulze.ballot f`.

  * `lock_acyclic`: the locked pairs contain no cycle, so there is a strict
    ranking that contains them (`exists_ranking`).
  * `left_out`: a pair of the order that is not locked has, against it, a
    path of locked pairs, each with a margin at least as large.
  * `prop19_one_ballot`: let r contain the locked pairs of some order. Add
    r as one more ballot. Then in every order for the new margins the
    locked pairs are ranked as in r, they contain every pair ranked as in r
    whose margin was not negative before, and their transitive closure is
    the whole order of r.
  * `prop19_single_winner`: so the first candidate of r is the single
    winner, in every order. One ballot suffices, k = 1.

  Remark on the note's proof. The note says that after r is added "in every
  order the locked pairs are those ranked as in r". This holds when the order
  goes through all ordered pairs. If only pairs with a positive margin are
  ranked, as in Tideman's rule, a pair ranked as in r with a negative margin
  before (a pair (u, v) whose reverse was left out) still has a margin of at
  most zero and is not locked; it then follows from the locked pairs by
  transitivity, since the path that left out its reverse is locked. The
  winner is the same; the theorem covers both readings.

  Not here: condition 1′ of Proposition 19, the strengths as lists, the
  last ballot drawn along the tree of clone sets, the example with seven
  voters, and the rule on profiles.
-/

module

public import Mathlib
public import Schulze

@[expose] public section

namespace RankedPairs

open Relation Schulze

variable {α : Type*}

/-! ### Locking pairs along an order -/

lemma tgMono {r q : α → α → Prop} (h : ∀ a b, r a b → q a b) {x y : α}
    (hxy : TransGen r x y) : TransGen q x y := by
  induction hxy with
  | single hab => exact TransGen.single (h _ _ hab)
  | tail _ hbc ih => exact TransGen.tail ih (h _ _ hbc)

/-- The relation of a list of pairs. -/
def Rel (Lk : List (α × α)) (u v : α) : Prop := (u, v) ∈ Lk

open Classical in
/-- Lock the next pair unless the locked pairs lead back against it. -/
noncomputable def step (Lk : List (α × α)) (p : α × α) : List (α × α) :=
  if TransGen (Rel Lk) p.2 p.1 then Lk else Lk ++ [p]

/-- Lock the pairs of a list in turn, starting from `Lk`. -/
noncomputable def lockAux : List (α × α) → List (α × α) → List (α × α)
  | Lk, [] => Lk
  | Lk, p :: ps => lockAux (step Lk p) ps

/-- The pairs locked along an order. -/
noncomputable def lock (ord : List (α × α)) : List (α × α) := lockAux [] ord

/-- The winners: no locked pair against them. -/
def RPWinner (Lk : List (α × α)) (w : α) : Prop := ∀ u, (u, w) ∉ Lk

lemma lockAux_append (Lk l₁ l₂ : List (α × α)) :
    lockAux Lk (l₁ ++ l₂) = lockAux (lockAux Lk l₁) l₂ := by
  induction l₁ generalizing Lk with
  | nil => rfl
  | cons p ps ih => exact ih _

lemma subset_step (Lk : List (α × α)) (p : α × α) : Lk ⊆ step Lk p := by
  unfold step; split_ifs
  · exact fun _ h => h
  · exact List.subset_append_left _ _

lemma subset_lockAux (Lk l : List (α × α)) : Lk ⊆ lockAux Lk l := by
  induction l generalizing Lk with
  | nil => exact fun _ h => h
  | cons p ps ih => exact fun q hq => ih _ (subset_step Lk p hq)

lemma lockAux_subset (Lk l : List (α × α)) : ∀ q ∈ lockAux Lk l, q ∈ Lk ∨ q ∈ l := by
  induction l generalizing Lk with
  | nil => exact fun q h => Or.inl h
  | cons p ps ih =>
    intro q hq
    rcases ih _ q hq with h | h
    · unfold step at h
      split_ifs at h
      · exact Or.inl h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])

/-- A path that may use one more pair uses it at most as a bridge. -/
lemma transGen_add {R : α → α → Prop} {u v x y : α}
    (h : TransGen (fun a b => R a b ∨ (a = u ∧ b = v)) x y) :
    TransGen R x y ∨ (ReflTransGen R x u ∧ ReflTransGen R v y) := by
  induction h with
  | single hab =>
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact Or.inl (TransGen.single hab)
    · exact Or.inr ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hbc ih =>
    rcases hbc with hbc | ⟨rfl, rfl⟩
    · rcases ih with ih | ⟨h1, h2⟩
      · exact Or.inl (TransGen.tail ih hbc)
      · exact Or.inr ⟨h1, ReflTransGen.tail h2 hbc⟩
    · rcases ih with ih | ⟨h1, -⟩
      · exact Or.inr ⟨ih.to_reflTransGen, ReflTransGen.refl⟩
      · exact Or.inr ⟨h1, ReflTransGen.refl⟩

/-- Locking keeps the locked pairs without a cycle. -/
lemma acyclic_lockAux (Lk l : List (α × α)) (hl : ∀ p ∈ l, p.1 ≠ p.2)
    (hLk : ∀ u, ¬ TransGen (Rel Lk) u u) : ∀ u, ¬ TransGen (Rel (lockAux Lk l)) u u := by
  induction l generalizing Lk with
  | nil => exact hLk
  | cons p ps ih =>
    apply ih _ (fun q hq => hl q (by simp [hq]))
    unfold step
    split_ifs with hp
    · exact hLk
    · intro u hu
      have hu' : TransGen (fun a b => Rel Lk a b ∨ (a = p.1 ∧ b = p.2)) u u := by
        refine tgMono (fun a b hab => ?_) hu
        simp only [Rel, List.mem_append, List.mem_singleton] at hab
        rcases hab with hab | hab
        · exact Or.inl hab
        · exact Or.inr ⟨by rw [← hab], by rw [← hab]⟩
      rcases transGen_add hu' with h | ⟨h1, h2⟩
      · exact hLk u h
      · rcases (h2.trans h1).cases_head with h | ⟨c, hc, hc'⟩
        · exact hl p (by simp) h.symm
        · exact hp (TransGen.head' hc hc')

/-- The locked pairs contain no cycle. -/
theorem lock_acyclic (ord : List (α × α)) (h : ∀ p ∈ ord, p.1 ≠ p.2) (u : α) :
    ¬ TransGen (Rel (lock ord)) u u :=
  acyclic_lockAux [] ord h (fun u hu => by
    obtain ⟨c, -, hc⟩ := TransGen.tail'_iff.1 hu
    simp [Rel] at hc) u

/-! ### Admissible orders -/

/-- An order of the pairs for ranked pairs with margins G. -/
structure Admissible (G : α → α → ℤ) (ord : List (α × α)) : Prop where
  nodup : ord.Nodup
  ne : ∀ p ∈ ord, p.1 ≠ p.2
  pos : ∀ u v, u ≠ v → 0 < G u v → (u, v) ∈ ord
  sorted : ord.Pairwise (fun p q => G q.1 q.2 ≤ G p.1 p.2)

/-- A pair of the order that is not locked has against it a path of locked
    pairs with margins at least as large. -/
theorem left_out {G : α → α → ℤ} {ord : List (α × α)} (hord : Admissible G ord)
    {p : α × α} (hp : p ∈ ord) (hnl : p ∉ lock ord) :
    TransGen (fun a b => (a, b) ∈ lock ord ∧ G p.1 p.2 ≤ G a b) p.2 p.1 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hp
  set Lk0 := lockAux [] pre
  have hfin : lock (pre ++ p :: post) = lockAux (step Lk0 p) post := by
    simp only [lock, lockAux_append]; rfl
  have hpath : TransGen (Rel Lk0) p.2 p.1 := by
    by_contra hno
    apply hnl
    rw [hfin]
    apply subset_lockAux
    simp [step, hno]
  refine tgMono (fun a b hab => ⟨?_, ?_⟩) hpath
  · rw [hfin]; exact subset_lockAux _ _ (subset_step _ _ hab)
  · rcases lockAux_subset [] pre _ hab with h | h
    · simp at h
    · exact (List.pairwise_append.1 hord.sorted).2.2 _ h p (by simp)

/-! ### Condition 2′ -/

variable [Fintype α]

/-- A strict ranking that contains the locked pairs exists. -/
theorem exists_ranking (ord : List (α × α)) (h : ∀ p ∈ ord, p.1 ≠ p.2) :
    ∃ f : α → ℕ, Function.Injective f ∧ ∀ q ∈ lock ord, f q.1 < f q.2 := by
  classical
  set Lk := lock ord
  let desc : α → ℕ := fun u => (Finset.univ.filter (fun w => TransGen (Rel Lk) u w)).card
  have hdesc : ∀ u v, (u, v) ∈ Lk → desc v < desc u := by
    intro u v huv
    apply Finset.card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact TransGen.head huv hw
    · have := hsub (show v ∈ Finset.univ.filter (fun w => TransGen (Rel Lk) u w) by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact TransGen.single huv)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact lock_acyclic ord h v this
  let e := Fintype.equivFin α
  let k : α → Lex (ℤ × ℕ) := fun u => toLex (-(desc u : ℤ), (e u : ℕ))
  have hk : Function.Injective k := by
    intro u v huv
    simp only [k, toLex_inj, Prod.mk.injEq] at huv
    exact e.injective (Fin.ext huv.2)
  refine ⟨rank k, fun u v huv => hk ?_, fun q hq => (rank_lt_iff hk _ _).2 ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd huv ((rank_lt_iff hk u v).2 h').ne
    · exact absurd huv ((rank_lt_iff hk v u).2 h').ne'
  · have := hdesc _ _ hq
    simp only [k, Prod.Lex.toLex_lt_toLex]
    left; omega

variable {G : α → α → ℤ}

omit [Fintype α] in
/-- **Proposition 19, condition 2′.** Let r contain the pairs locked along
    some order. With r added as one more ballot, in every order the locked
    pairs are ranked as in r, contain every pair ranked as in r whose
    margin was not negative, and lead along the whole order of r. -/
theorem prop19_one_ballot (hskew : ∀ u v, G u v = -G v u) {ord : List (α × α)}
    (hord : Admissible G ord) {f : α → ℕ} (hf : Function.Injective f)
    (hr : ∀ q ∈ lock ord, f q.1 < f q.2) {ord' : List (α × α)}
    (hord' : Admissible (G + ballot f) ord') :
    (∀ q ∈ lock ord', f q.1 < f q.2) ∧
    (∀ u v, f u < f v → 0 ≤ G u v → (u, v) ∈ lock ord') ∧
    (∀ u v, f u < f v → TransGen (Rel (lock ord')) u v) := by
  classical
  set G' := G + ballot f
  have hG'r : ∀ u v, f u < f v → G' u v = G u v + 1 := by
    intro u v h; simp [G', ballot, h]
  have hG'n : ∀ u v, f v < f u → G' u v = G u v - 1 := by
    intro u v h
    have : ¬ f u < f v := lt_asymm h
    simp [G', ballot, h, this, sub_eq_add_neg]
  have hne : ∀ u v, f u < f v → u ≠ v := fun u v h e => by subst e; exact lt_irrefl _ h
  -- a pair of larger new margin in the order comes before p
  have hbefore : ∀ pre post (p q : α × α), ord' = pre ++ p :: post → q ∈ ord' →
      G' p.1 p.2 < G' q.1 q.2 → q ∈ pre := by
    intro pre post p q hsplit hq hlt
    rw [hsplit] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hq
    · have hs := hord'.sorted
      rw [hsplit] at hs
      have hs' := (List.pairwise_append.1 hs).2.1
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd hlt (lt_irrefl _)
      · have := List.rel_of_pairwise_cons hs' hq
        omega
  -- the invariant: along the order, exactly the pairs ranked as in r are locked
  have hinv : ∀ pre post, ord' = pre ++ post →
      lockAux [] pre = pre.filter (fun q => f q.1 < f q.2) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil => intro _ _; rfl
    | append_singleton pre p ih =>
      intro post hsplit
      have hsplit' : ord' = pre ++ p :: post := by simpa using hsplit
      rw [lockAux_append, ih (p :: post) hsplit', List.filter_append]
      have hp : p ∈ ord' := by rw [hsplit']; simp
      have hpne := hord'.ne p hp
      simp only [lockAux]
      by_cases hpr : f p.1 < f p.2
      · -- ranked as in r: nothing leads back against it
        have hno : ¬ TransGen (Rel (pre.filter (fun q => f q.1 < f q.2))) p.2 p.1 := by
          intro h
          have : ∀ a b, TransGen (Rel (pre.filter (fun q => f q.1 < f q.2))) a b → f a < f b := by
            intro a b h
            induction h with
            | single h => simp only [Rel, List.mem_filter, decide_eq_true_eq] at h; exact h.2
            | tail _ h ih =>
              simp only [Rel, List.mem_filter, decide_eq_true_eq] at h; exact ih.trans h.2
          exact lt_asymm hpr (this _ _ h)
        simp [step, hno, hpr]
      · -- against r: a path of pairs ranked as in r, locked before it
        have hpr' : f p.2 < f p.1 := by
          rcases lt_trichotomy (f p.1) (f p.2) with h | h | h
          · exact absurd h hpr
          · exact absurd (hf h) hpne
          · exact h
        have hmem : ∀ a b, f a < f b → 0 < G' a b → G' p.1 p.2 < G' a b →
            Rel (pre.filter (fun q => f q.1 < f q.2)) a b := by
          intro a b hab hpos hlt
          have hin : (a, b) ∈ ord' := hord'.pos a b (hne a b hab) hpos
          have := hbefore pre post p (a, b) hsplit' hin hlt
          simp only [Rel, List.mem_filter, decide_eq_true_eq]
          exact ⟨this, hab⟩
        have hyes : TransGen (Rel (pre.filter (fun q => f q.1 < f q.2))) p.2 p.1 := by
          have hGp := hG'n p.1 p.2 hpr'
          by_cases hpos : 1 ≤ G p.1 p.2
          · have hpo : p ∈ ord := hord.pos p.1 p.2 hpne (by omega)
            have hnl : p ∉ lock ord := fun h => hpr (hr p h)
            refine tgMono (fun a b hab => ?_) (left_out hord hpo hnl)
            have hab' := hr _ hab.1
            have := hG'r a b hab'
            exact hmem a b hab' (by omega) (by omega)
          · have := hG'r p.2 p.1 hpr'
            have hs := hskew p.2 p.1
            exact TransGen.single (hmem _ _ hpr' (by omega) (by omega))
        simp [step, hyes, hpr]
  have hfinal : lock ord' = ord'.filter (fun q => f q.1 < f q.2) := hinv ord' [] (by simp)
  have h2 : ∀ u v, f u < f v → 0 ≤ G u v → (u, v) ∈ lock ord' := by
    intro u v huv hG
    have := hG'r u v huv
    rw [hfinal, List.mem_filter]
    exact ⟨hord'.pos u v (hne u v huv) (by omega), by simpa using huv⟩
  refine ⟨fun q hq => ?_, h2, fun u v huv => ?_⟩
  · rw [hfinal, List.mem_filter] at hq
    simpa using hq.2
  · by_cases hG : 0 ≤ G u v
    · exact TransGen.single (h2 u v huv hG)
    · have hs := hskew u v
      have hvo : (v, u) ∈ ord := hord.pos v u (hne u v huv).symm (by omega)
      have hnl : (v, u) ∉ lock ord := fun h => lt_asymm huv (hr _ h)
      refine tgMono (fun a b hab => ?_) (left_out hord hvo hnl)
      exact h2 a b (hr _ hab.1) (by simp only at hab; omega)

omit [Fintype α] in
/-- With r added, the first candidate of r is the single winner, in every
    order of the pairs. -/
theorem prop19_single_winner (hskew : ∀ u v, G u v = -G v u) {ord : List (α × α)}
    (hord : Admissible G ord) {f : α → ℕ} (hf : Function.Injective f)
    (hr : ∀ q ∈ lock ord, f q.1 < f q.2) {ord' : List (α × α)}
    (hord' : Admissible (G + ballot f) ord') (w : α) :
    RPWinner (lock ord') w ↔ ∀ v, f w ≤ f v := by
  obtain ⟨h1, -, h3⟩ := prop19_one_ballot hskew hord hf hr hord'
  constructor
  · intro hw v
    by_contra hlt
    push Not at hlt
    obtain ⟨c, -, hc⟩ := TransGen.tail'_iff.1 (h3 v w hlt)
    exact hw c hc
  · intro hw u hu
    exact absurd (hw u) (not_le.2 (h1 _ hu))

end RankedPairs
