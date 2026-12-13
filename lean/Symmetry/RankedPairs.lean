/-
  Proposition 19 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9): ranked pairs,
  condition 2′ on integer margins and condition 1′ on the orders of the
  pairs.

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

  Condition 1′. The candidates of p are `Option O`, with x = `none`, and
  those of p′ are `O ⊕ X`, with x replaced by a nonempty set of clones X
  (`Schulze.proj`, `Schulze.lift`). A pair of p′ has an image in p (`img`),
  with clones replaced by x; pairs with both ends among the clones are
  inside X (`Inside`). The orders of the pairs of p′ and p match
  (`Matching`) if the order of p′ contains a pair not inside X exactly when
  the order of p contains its image, and of two pairs of p, their lifts by
  the same clone come in the order of the pairs; pairs inside X may come
  anywhere.
  * `prop19_clones`: with matching orders, a pair not inside X is locked in
    p′ exactly when its image is locked in p. The proof is the note's, along
    the order of p′: a path against a pair of p′ maps to one in p, dropping
    the steps inside X (`path_img`), and a path of p lifts with one clone in
    the place of x (`path_lift`).
  * `prop19_winner_outsider`: an outsider is a winner in p′ exactly when it
    is a winner in p.
  * `prop19_winner_member`: a clone wins in p′ only if x wins in p; and if x
    wins in p, some clone wins in p′, since the locked pairs among the
    clones have no cycle.

  * `matching_zt`: the orders of Zavist and Tideman match. With the clones
    having the strengths of x against every outsider (strengths in any
    linear order, so also lists), the last ballot of p′ ranking each clone
    among the outsiders as that of p ranks x, and both orders containing
    the pairs above a threshold sorted strictly by strength, then by the
    higher and then the lower candidate in the last ballot (`ztKey`), the
    orders match (through `matching_of_keys`).

  Remark on the note's proof. An earlier version of the note said that of
  two pairs of p′ that are not inside X and have different images, the one
  that comes first has the image that comes first. With pairs of equal strength ordered by the
  last ballot this fails: with clones a above b in the last ballot and
  outsiders z above y below them, (a, y) comes before (b, z), while (x, z)
  comes before (x, y). On random margins with three or four candidates and
  two clones it failed in about one case in five, while the conclusion,
  that a pair is locked exactly when its image is, held in all. The proof
  uses the order only to lift a path against the image of a pair e′ by the
  clone of e′, and for two lifts by the same clone the order is that of the
  images. `Matching` asks only for this, and the note now says the same.

  Elsewhere: the step from profiles to the strengths of the clones
  (`ProfileStrengths.lean`), the last ballot drawn along the tree of clone
  sets (`CloneOrder.lean`), and the rule on profiles (`RankedPairsRule.lean`).
-/

module

public import Mathlib
public import Symmetry.Schulze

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

/-! ### Condition 1′: clones -/

section Clones

variable {O X : Type*} [DecidableEq O] [DecidableEq X]

/-- The image of a pair of p′ in p: clones become x. -/
def img (e : (O ⊕ X) × (O ⊕ X)) : Option O × Option O := (proj e.1, proj e.2)

/-- A pair with both ends among the clones. -/
def Inside (e : (O ⊕ X) × (O ⊕ X)) : Prop := proj e.1 = none ∧ proj e.2 = none

/-- The pair of p′ with x replaced by the clone k. -/
def liftP (k : X) (q : Option O × Option O) : (O ⊕ X) × (O ⊕ X) := (lift k q.1, lift k q.2)

omit [DecidableEq O] [DecidableEq X] in
lemma img_liftP (k : X) (q : Option O × Option O) : img (liftP k q) = q := by
  simp [img, liftP]

omit [DecidableEq O] [DecidableEq X] in
lemma not_inside_liftP (k : X) {q : Option O × Option O} (hq : q.1 ≠ q.2) :
    ¬ Inside (liftP k q) := by
  rintro ⟨h1, h2⟩
  simp only [liftP, proj_lift] at h1 h2
  exact hq (h1.trans h2.symm)

omit [DecidableEq O] [DecidableEq X] in
/-- A pair not inside the clones has an image with different ends, if its
    ends differ. -/
lemma img_ne {e : (O ⊕ X) × (O ⊕ X)} (hne : e.1 ≠ e.2) (hin : ¬ Inside e) :
    (img e).1 ≠ (img e).2 := by
  rcases e with ⟨u | k, v | l⟩
  · simpa [img, proj] using hne
  · simp [img, proj]
  · simp [img, proj]
  · exact absurd ⟨rfl, rfl⟩ hin

/-- A pair of the order is locked exactly when the pairs locked before it do
    not lead back against it. -/
lemma mem_lock_iff {α : Type*} [DecidableEq α] {ord pre post : List (α × α)} {e : α × α}
    (hnd : ord.Nodup) (h : ord = pre ++ e :: post) :
    e ∈ lock ord ↔ ¬ TransGen (Rel (lockAux [] pre)) e.2 e.1 := by
  subst h
  have hfin : lock (pre ++ e :: post) = lockAux (step (lockAux [] pre) e) post := by
    simp only [lock, lockAux_append]; rfl
  rw [List.nodup_append] at hnd
  have hepre : e ∉ pre := fun h => hnd.2.2 e h e (by simp) rfl
  have hepost : e ∉ post := (List.nodup_cons.1 hnd.2.1).1
  rw [hfin]
  constructor
  · intro he hpath
    rcases lockAux_subset _ post e he with h | h
    · simp only [step, hpath, ↓reduceIte] at h
      rcases lockAux_subset [] pre e h with h | h
      · simp at h
      · exact hepre h
    · exact hepost h
  · intro hno
    apply subset_lockAux
    simp [step, hno]

/-- A pair before e is locked at the end exactly when it is locked by the
    time e comes. -/
lemma mem_lock_pre {α : Type*} [DecidableEq α] {ord pre post : List (α × α)} {q : α × α}
    (hnd : ord.Nodup) (h : ord = pre ++ post) (hq : q ∈ pre) :
    q ∈ lock ord ↔ q ∈ lockAux [] pre := by
  subst h
  rw [lock, lockAux_append]
  constructor
  · intro h'
    rcases lockAux_subset _ post q h' with h | h
    · exact h
    · exact absurd h (List.disjoint_of_nodup_append hnd hq)
  · exact fun h => subset_lockAux _ _ h

/-- In a list without repetition, the members before e are those of smaller
    index. -/
lemma mem_pre_iff_idx {α : Type*} [BEq α] [LawfulBEq α] {l pre post : List α} {e q : α}
    (hnd : l.Nodup) (h : l = pre ++ e :: post) (hq : q ∈ l) :
    q ∈ pre ↔ l.idxOf q < l.idxOf e := by
  subst h
  have hepre : e ∉ pre := fun h' => (List.nodup_append.1 hnd).2.2 e h' e (by simp) rfl
  rw [List.idxOf_append_of_notMem hepre, List.idxOf_cons_self]
  constructor
  · intro h'
    rw [List.idxOf_append_of_mem h']
    simpa using List.idxOf_lt_length_of_mem h'
  · intro h'
    by_contra hn
    rw [List.idxOf_append_of_notMem hn] at h'
    omega

/-- The orders of the pairs of p′ and of p agree: the order of p′ contains a
    pair not inside the clones exactly when the order of p contains its
    image, and of two pairs of p, their lifts by the same clone come in the
    order of the pairs. Pairs inside the clones may come anywhere. -/
structure Matching (ord' : List ((O ⊕ X) × (O ⊕ X))) (ord : List (Option O × Option O)) :
    Prop where
  nodup' : ord'.Nodup
  nodup : ord.Nodup
  ne' : ∀ e ∈ ord', e.1 ≠ e.2
  ne : ∀ e ∈ ord, e.1 ≠ e.2
  mem : ∀ e, ¬ Inside e → e.1 ≠ e.2 → (e ∈ ord' ↔ img e ∈ ord)
  order : ∀ (k : X) (s r : Option O × Option O), s ∈ ord → r ∈ ord → s ≠ r →
    ord'.idxOf (liftP k s) < ord'.idxOf (liftP k r) → ord.idxOf s < ord.idxOf r

omit [DecidableEq O] [DecidableEq X] in
/-- A path of locked pairs of p′ maps to a path of p, dropping the steps
    inside the clones. -/
lemma path_img {L' : List ((O ⊕ X) × (O ⊕ X))} {L : List (Option O × Option O)}
    (hL : ∀ q ∈ L', ¬ Inside q → img q ∈ L) {u v : O ⊕ X} (h : TransGen (Rel L') u v) :
    ReflTransGen (Rel L) (proj u) (proj v) := by
  have step : ∀ a b, Rel L' a b → ReflTransGen (Rel L) (proj a) (proj b) := by
    intro a b hab
    by_cases hin : Inside (a, b)
    · rw [hin.1, hin.2]
    · exact ReflTransGen.single (hL _ hab hin)
  induction h with
  | single hab => exact step _ _ hab
  | tail _ hbc ih => exact ih.trans (step _ _ hbc)

omit [DecidableEq O] [DecidableEq X] in
/-- A path of p lifts to p′, with x as the clone k. -/
lemma path_lift (k : X) {L : List (Option O × Option O)} {L' : List ((O ⊕ X) × (O ⊕ X))}
    (hL : ∀ q ∈ L, liftP k q ∈ L') {a b : Option O} (h : TransGen (Rel L) a b) :
    TransGen (Rel L') (lift k a) (lift k b) := by
  induction h with
  | single hab => exact TransGen.single (hL _ hab)
  | tail _ hbc ih => exact TransGen.tail ih (hL _ hbc)

/-- **Proposition 19, condition 1′.** With orders that match, a pair not
    inside the clones is locked in p′ exactly when its image is locked in
    p. -/
theorem prop19_clones [Nonempty X] {ord' : List ((O ⊕ X) × (O ⊕ X))}
    {ord : List (Option O × Option O)} (hm : Matching ord' ord) :
    ∀ e ∈ ord', ¬ Inside e → (e ∈ lock ord' ↔ img e ∈ lock ord) := by
  -- along the prefixes of the order of p′
  suffices H : ∀ pre post, ord' = pre ++ post →
      ∀ e ∈ pre, ¬ Inside e → (e ∈ lock ord' ↔ img e ∈ lock ord) by
    intro e he hin
    exact H ord' [] (by simp) e he hin
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ _ e he; simp at he
  | append_singleton pre e ih =>
    intro post hsplit q hq hqin
    have hsplit' : ord' = pre ++ e :: post := by simpa using hsplit
    rcases List.mem_append.1 hq with hq | hq
    · exact ih (e :: post) hsplit' q hq hqin
    simp only [List.mem_singleton] at hq
    subst hq
    have ih' := ih (q :: post) hsplit'
    have heo : q ∈ ord' := by rw [hsplit']; simp
    have hne := hm.ne' q heo
    have himg := hm.mem q hqin hne
    have heo' : img q ∈ ord := himg.1 heo
    obtain ⟨pr, po, hpo⟩ := List.append_of_mem heo'
    rw [mem_lock_iff hm.nodup' hsplit', mem_lock_iff hm.nodup hpo]
    constructor
    · -- q locked in p′: its image is locked in p
      intro hno hpath
      apply hno
      -- the clone in q, if there is one
      obtain ⟨k, hk1, hk2⟩ : ∃ k : X, lift k (img q).1 = q.1 ∧ lift k (img q).2 = q.2 := by
        rcases q with ⟨u | k, v | l⟩
        · exact ⟨Classical.arbitrary X, rfl, rfl⟩
        · exact ⟨l, rfl, rfl⟩
        · exact ⟨k, rfl, rfl⟩
        · exact absurd ⟨rfl, rfl⟩ hqin
      have hlift := path_lift k (L' := lockAux [] pre) (fun r hr => ?_) hpath
      · simpa [hk1, hk2] using hlift
      -- each pair of the path, locked before img q, lifts to a pair locked before q
      have hrpr : r ∈ pr := by
        rcases lockAux_subset [] pr r hr with h | h
        · simp at h
        · exact h
      have hro : r ∈ ord := by rw [hpo]; simp [hrpr]
      have hrne := hm.ne r hro
      have hr' : liftP k r ∈ ord' := (hm.mem _ (not_inside_liftP k hrne)
        (by intro h; apply hrne; have := congrArg proj h; simpa [liftP] using this)).2 (by rw [img_liftP]; exact hro)
      have hrq : r ≠ img q := by
        intro h; rw [hpo] at hm; subst h
        exact (List.nodup_append.1 hm.nodup).2.2 _ hrpr _ (by simp) rfl
      have hrpre : liftP k r ∈ pre := by
        rw [mem_pre_iff_idx hm.nodup' hsplit' hr']
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · have hqk : liftP k (img q) = q := Prod.ext hk1 hk2
          have := hm.order k (img q) r heo' hro (fun h => hrq h.symm) (by rw [hqk]; exact hlt)
          have h1 := (mem_pre_iff_idx hm.nodup hpo hro).1 hrpr
          omega
        · have := (List.idxOf_inj hr').1 heq.symm
          rw [← this, img_liftP] at hrq
          exact hrq rfl
      have hlk : liftP k r ∈ lock ord' := by
        rw [ih' _ hrpre (not_inside_liftP k hrne), img_liftP]
        exact (mem_lock_pre hm.nodup hpo hrpr).2 hr
      exact (mem_lock_pre hm.nodup' hsplit' hrpre).1 hlk
    · -- the image locked in p: q is locked in p′
      intro hno hpath
      have hlocked : img q ∈ lock ord := (mem_lock_iff hm.nodup hpo).2 hno
      have hpath' := path_img (L := lock ord) (fun r hr hrin => by
        have hrpre : r ∈ pre := by
          rcases lockAux_subset [] pre r hr with h | h
          · simp at h
          · exact h
        rw [← ih' r hrpre hrin]
        exact (mem_lock_pre hm.nodup' hsplit' hrpre).2 hr) hpath
      have hne' := img_ne hne hqin
      have hcyc : TransGen (Rel (lock ord)) (img q).1 (img q).1 :=
        TransGen.head' hlocked (by simpa [img] using hpath')
      exact lock_acyclic ord hm.ne _ hcyc

/-- **The winners.** With orders that match, an outsider has a locked pair
    against it in p′ exactly when it has one in p. -/
theorem prop19_winner_outsider [Nonempty X] {ord' : List ((O ⊕ X) × (O ⊕ X))}
    {ord : List (Option O × Option O)} (hm : Matching ord' ord) (u : O) :
    RPWinner (lock ord') (.inl u) ↔ RPWinner (lock ord) (some u) := by
  constructor
  · intro h a ha
    have hao : (a, some u) ∈ ord := by
      rcases lockAux_subset [] ord _ ha with h' | h'
      · simp at h'
      · exact h'
    have hne := hm.ne _ hao
    set k := Classical.arbitrary X
    have hin := not_inside_liftP k hne
    have hne' : (liftP k (a, some u)).1 ≠ (liftP k (a, some u)).2 := by
      intro e; apply hne; have := congrArg proj e; simpa [liftP] using this
    have hmem : liftP k (a, some u) ∈ ord' := (hm.mem _ hin hne').2 (by rw [img_liftP]; exact hao)
    apply h (lift k a)
    exact (prop19_clones hm _ hmem hin).2 (by rw [img_liftP]; exact ha)
  · intro h c hc
    have hco : (c, (.inl u : O ⊕ X)) ∈ ord' := by
      rcases lockAux_subset [] ord' _ hc with h' | h'
      · simp at h'
      · exact h'
    have hin : ¬ Inside (c, (.inl u : O ⊕ X)) := fun h' => Option.some_ne_none u h'.2
    exact h (proj c) ((prop19_clones hm _ hco hin).1 hc)

/-- A clone that wins in p′ comes from x winning in p; and if x wins in p,
    some clone wins in p′. -/
theorem prop19_winner_member [Nonempty X] [Finite X] {ord' : List ((O ⊕ X) × (O ⊕ X))}
    {ord : List (Option O × Option O)} (hm : Matching ord' ord) :
    ((∃ k : X, RPWinner (lock ord') (.inr k)) → RPWinner (lock ord) none) ∧
      (RPWinner (lock ord) none → ∃ k : X, RPWinner (lock ord') (.inr k)) := by
  -- a locked pair from an outsider to a clone corresponds to one into x
  have hout : ∀ (a : Option O) (k : X), a ≠ none →
      ((lift k a, (.inr k : O ⊕ X)) ∈ lock ord' ↔ (a, none) ∈ lock ord) := by
    intro a k ha
    have hne : (a, (none : Option O)).1 ≠ (a, none).2 := ha
    have hin := not_inside_liftP k hne
    have hne' : (liftP k (a, none)).1 ≠ (liftP k (a, none)).2 := by
      intro e; apply ha; have := congrArg proj e; simpa [liftP] using this
    constructor
    · intro h
      have hmem : liftP k (a, none) ∈ ord' := by
        rcases lockAux_subset [] ord' _ h with h' | h'
        · simp at h'
        · exact h'
      have := (prop19_clones hm _ hmem hin).1 h
      rwa [img_liftP] at this
    · intro h
      have hao : (a, none) ∈ ord := by
        rcases lockAux_subset [] ord _ h with h' | h'
        · simp at h'
        · exact h'
      have hmem : liftP k (a, none) ∈ ord' := (hm.mem _ hin hne').2 (by rw [img_liftP]; exact hao)
      exact (prop19_clones hm _ hmem hin).2 (by rw [img_liftP]; exact h)
  constructor
  · rintro ⟨k, hk⟩ a ha
    have hne := hm.ne _ (by
      rcases lockAux_subset [] ord _ ha with h' | h'
      · simp at h'
      · exact h')
    exact hk _ ((hout a k hne).2 ha)
  · intro h
    -- among the clones, the locked pairs have no cycle: take a clone with
    -- no locked pair from another clone
    let r : X → X → Prop := fun l k => TransGen (Rel (lock ord')) (.inr l) (.inr k)
    have : IsTrans X r := ⟨fun a b c h1 h2 => TransGen.trans h1 h2⟩
    have : Std.Irrefl r := ⟨fun a h => lock_acyclic ord' hm.ne' _ h⟩
    obtain ⟨k, -, hk⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
      ⟨Classical.arbitrary X, trivial⟩
    refine ⟨k, fun c hc => ?_⟩
    rcases c with u | l
    · exact h (some u) ((hout (some u) k (by simp)).1 hc)
    · exact hk l trivial (TransGen.single hc)

/-! ### The orders of Zavist and Tideman match -/

omit [DecidableEq O] [DecidableEq X] in
/-- In a list sorted strictly by a key, the order of two members is the
    order of their keys. -/
lemma idxOf_lt_iff {α K : Type*} [BEq α] [LawfulBEq α] [LinearOrder K] {κ : α → K} :
    ∀ {l : List α}, l.Pairwise (fun a b => κ a < κ b) → ∀ {a b : α}, a ∈ l → b ∈ l →
      (l.idxOf a < l.idxOf b ↔ κ a < κ b)
  | [], _, _, _, ha, _ => by simp at ha
  | c :: t, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    by_cases hac : a = c <;> by_cases hbc : b = c
    · subst hac hbc; simp
    · subst hac
      have hbt : b ∈ t := (List.mem_cons.1 hb).resolve_left hbc
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hbc)]
      exact ⟨fun _ => h.1 b hbt, fun _ => Nat.succ_pos _⟩
    · subst hbc
      have hat : a ∈ t := (List.mem_cons.1 ha).resolve_left hac
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hac)]
      exact ⟨fun h' => absurd h' (Nat.not_lt_zero _), fun h' => absurd (h.1 a hat)
        (not_lt.2 h'.le)⟩
    · have hat : a ∈ t := (List.mem_cons.1 ha).resolve_left hac
      have hbt : b ∈ t := (List.mem_cons.1 hb).resolve_left hbc
      simp only [List.idxOf_cons_ne _ (Ne.symm hac), List.idxOf_cons_ne _ (Ne.symm hbc),
        Nat.succ_lt_succ_iff]
      exact idxOf_lt_iff h.2 hat hbt

omit [DecidableEq O] [DecidableEq X] in
lemma liftP_ne {k : X} {s : Option O × Option O} (hs : s.1 ≠ s.2) :
    (liftP k s).1 ≠ (liftP k s).2 := by
  intro e; apply hs; have := congrArg proj e; simpa [liftP] using this

/-- **Orders sorted by keys match.** Let the orders of p′ and p contain the
    pairs with different ends that satisfy P′ and P, with P′ at a pair not
    inside the clones, with different ends, as P at its image, and let them be sorted strictly by
    keys κ′ and κ that compare two lifts by the same clone as their images.
    Then the orders match. -/
theorem matching_of_keys {K : Type*} [LinearOrder K] {ord' : List ((O ⊕ X) × (O ⊕ X))}
    {ord : List (Option O × Option O)} (κ' : (O ⊕ X) × (O ⊕ X) → K)
    (κ : Option O × Option O → K) (P' : (O ⊕ X) × (O ⊕ X) → Prop)
    (P : Option O × Option O → Prop) (hmem' : ∀ e, e ∈ ord' ↔ e.1 ≠ e.2 ∧ P' e)
    (hmem : ∀ e, e ∈ ord ↔ e.1 ≠ e.2 ∧ P e)
    (hP : ∀ e, ¬ Inside e → e.1 ≠ e.2 → (P' e ↔ P (img e)))
    (hs' : ord'.Pairwise fun e f => κ' e < κ' f) (hs : ord.Pairwise fun e f => κ e < κ f)
    (hκ : ∀ k s r, s.1 ≠ s.2 → r.1 ≠ r.2 → (κ' (liftP k s) < κ' (liftP k r) ↔ κ s < κ r)) :
    Matching ord' ord where
  nodup' := List.Pairwise.imp (fun h he => by subst he; exact lt_irrefl _ h) hs'
  nodup := List.Pairwise.imp (fun h he => by subst he; exact lt_irrefl _ h) hs
  ne' e he := ((hmem' e).1 he).1
  ne e he := ((hmem e).1 he).1
  mem e hin hne := by
    rw [hmem', hmem, hP e hin hne]
    exact ⟨fun h => ⟨img_ne hne hin, h.2⟩, fun h => ⟨hne, h.2⟩⟩
  order k s r hs1 hr1 _ hlt := by
    have hsn := ((hmem s).1 hs1).1
    have hrn := ((hmem r).1 hr1).1
    have hmemL : ∀ q, q ∈ ord → liftP k q ∈ ord' := fun q hq => by
      have hqn := ((hmem q).1 hq).1
      rw [hmem', hP _ (not_inside_liftP k hqn) (liftP_ne hqn), img_liftP]
      exact ⟨liftP_ne hqn, ((hmem q).1 hq).2⟩
    rw [idxOf_lt_iff hs hs1 hr1, ← hκ k s r hsn hrn]
    exact (idxOf_lt_iff hs' (hmemL s hs1) (hmemL r hr1)).1 hlt

section ZT

variable {S : Type*} [LinearOrder S]

/-- The key of Zavist and Tideman: the larger strength first, then the pair
    whose higher candidate is higher in the last ballot, then the pair whose
    lower candidate is higher. -/
def ztKey {α : Type*} (d : α → α → S) (r : α → ℕ) (e : α × α) : Sᵒᵈ ×ₗ ℕ ×ₗ ℕ :=
  toLex (OrderDual.toDual (d e.1 e.2), toLex (min (r e.1) (r e.2), max (r e.1) (r e.2)))

omit [DecidableEq O] [DecidableEq X] in
lemma min_le_min_iff {α : Type*} {f h : α → ℕ} (hfh : ∀ a b, f a ≤ f b ↔ h a ≤ h b)
    (x y z w : α) : min (f x) (f y) ≤ min (f z) (f w) ↔ min (h x) (h y) ≤ min (h z) (h w) := by
  rcases le_total (f x) (f y) with h1 | h1 <;> rcases le_total (f z) (f w) with h2 | h2 <;>
  · have h1' := (hfh _ _).1 h1
    have h2' := (hfh _ _).1 h2
    simp only [min_eq_left, min_eq_right, h1, h2, h1', h2']
    exact hfh _ _

omit [DecidableEq O] [DecidableEq X] in
lemma max_le_max_iff {α : Type*} {f h : α → ℕ} (hfh : ∀ a b, f a ≤ f b ↔ h a ≤ h b)
    (x y z w : α) : max (f x) (f y) ≤ max (f z) (f w) ↔ max (h x) (h y) ≤ max (h z) (h w) := by
  rcases le_total (f x) (f y) with h1 | h1 <;> rcases le_total (f z) (f w) with h2 | h2 <;>
  · have h1' := (hfh _ _).1 h1
    have h2' := (hfh _ _).1 h2
    simp only [max_eq_left, max_eq_right, h1, h2, h1', h2']
    exact hfh _ _

omit [DecidableEq O] [DecidableEq X] in
/-- Two lifts by the same clone compare under the key of Zavist and Tideman
    as their images do, when the clones have the strengths of x and the last
    ballot of p′ has the clones in the place of x. -/
lemma ztKey_lift {d : Option O → Option O → S} {d' : O ⊕ X → O ⊕ X → S}
    (hd : CloneStrengths d d') {r : Option O → ℕ} {r' : O ⊕ X → ℕ}
    (hr : ∀ k a b, r' (lift k a) ≤ r' (lift k b) ↔ r a ≤ r b) (k : X)
    (s q : Option O × Option O) (hs : s.1 ≠ s.2) (hq : q.1 ≠ q.2) :
    ztKey d' r' (liftP k s) < ztKey d' r' (liftP k q) ↔ ztKey d r s < ztKey d r q := by
  have e1 : d' (lift k s.1) (lift k s.2) = d s.1 s.2 := by
    rw [hd.step (by simpa using hs)]; simp
  have e2 : d' (lift k q.1) (lift k q.2) = d q.1 q.2 := by
    rw [hd.step (by simpa using hq)]; simp
  have hf : ∀ a b, (fun c => r' (lift k c)) a ≤ (fun c => r' (lift k c)) b ↔ r a ≤ r b := hr k
  have m1 := min_le_min_iff hf s.1 s.2 q.1 q.2
  have m2 := min_le_min_iff hf q.1 q.2 s.1 s.2
  have x1 := max_le_max_iff hf s.1 s.2 q.1 q.2
  have x2 := max_le_max_iff hf q.1 q.2 s.1 s.2
  simp only [ztKey, liftP, e1, e2, Prod.Lex.toLex_lt_toLex] at m1 m2 x1 x2 ⊢
  have inner : (min (r' (lift k s.1)) (r' (lift k s.2)) < min (r' (lift k q.1)) (r' (lift k q.2)) ∨
      min (r' (lift k s.1)) (r' (lift k s.2)) = min (r' (lift k q.1)) (r' (lift k q.2)) ∧
        max (r' (lift k s.1)) (r' (lift k s.2)) < max (r' (lift k q.1)) (r' (lift k q.2))) ↔
      (min (r s.1) (r s.2) < min (r q.1) (r q.2) ∨
        min (r s.1) (r s.2) = min (r q.1) (r q.2) ∧ max (r s.1) (r s.2) < max (r q.1) (r q.2)) := by
    generalize min (r' (lift k s.1)) (r' (lift k s.2)) = a1 at *
    generalize min (r' (lift k q.1)) (r' (lift k q.2)) = b1 at *
    generalize max (r' (lift k s.1)) (r' (lift k s.2)) = a2 at *
    generalize max (r' (lift k q.1)) (r' (lift k q.2)) = b2 at *
    generalize min (r s.1) (r s.2) = c1 at *
    generalize min (r q.1) (r q.2) = d1 at *
    generalize max (r s.1) (r s.2) = c2 at *
    generalize max (r q.1) (r q.2) = d2 at *
    omega
  rw [inner]

/-- **Proposition 19, the orders of the pairs match.** Let the clones have
    the strengths of x against every outsider (strengths in any linear
    order, such as lists in lexicographic order), and let the last ballot of
    p′ rank each clone among the outsiders as the last ballot of p ranks x.
    Let both orders contain the pairs with different ends whose strength
    exceeds a threshold z, sorted strictly by the key of Zavist and
    Tideman. Then the orders match, and with them `prop19_clones`,
    `prop19_winner_outsider` and `prop19_winner_member` apply. -/
theorem matching_zt {d : Option O → Option O → S} {d' : O ⊕ X → O ⊕ X → S}
    (hd : CloneStrengths d d') {r : Option O → ℕ} {r' : O ⊕ X → ℕ}
    (hr : ∀ k a b, r' (lift k a) ≤ r' (lift k b) ↔ r a ≤ r b) (z : S)
    {ord' : List ((O ⊕ X) × (O ⊕ X))} {ord : List (Option O × Option O)}
    (hmem' : ∀ e, e ∈ ord' ↔ e.1 ≠ e.2 ∧ z < d' e.1 e.2)
    (hmem : ∀ e, e ∈ ord ↔ e.1 ≠ e.2 ∧ z < d e.1 e.2)
    (hs' : ord'.Pairwise fun e f => ztKey d' r' e < ztKey d' r' f)
    (hs : ord.Pairwise fun e f => ztKey d r e < ztKey d r f) : Matching ord' ord :=
  matching_of_keys (ztKey d' r') (ztKey d r) (fun e => z < d' e.1 e.2) (fun e => z < d e.1 e.2)
    hmem' hmem (fun e hin hne => by
      have := img_ne hne hin
      simp only [img] at this ⊢
      rw [hd.step this]) hs' hs (fun k s q hs hq => ztKey_lift hd hr k s q hs hq)

end ZT

end Clones

end RankedPairs
