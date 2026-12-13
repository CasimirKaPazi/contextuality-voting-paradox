/-
  The tree of clone sets of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 8 and Appendix A,
  Step 3): the three kinds of children, the tree, and the relation between the
  trees of p′ and p. The note takes the kinds from a theorem of Chein, Habib and
  Maurer (1981); here they are proved for the clone sets of rankings.

  Setting as in `CloneSets.lean`: profiles as levels, the nodes are the clone
  sets that no clone set overlaps (`IsStrong`), `IsChild` the nodes just below.

  * `Big`: a union of several, but not all, children that is a clone set, as a
    clone set strictly inside the node that lies in no child.
  * `kinds`: for every node with at least two members, no such set exists, or no
    ballot distinguishes the members, or the children form a line (`IsLine`):
    one ballot ranks the children strictly in this order, and every initial and
    every final part is a clone set. The unions of neighbours are then the
    intersections of the two.
  * The proof does not go through the theorem for arbitrary families. A maximal
    set of this kind leaves out one child (`Big.maximal_compl`). If some ballot
    distinguishes the members, one such child is strictly above all the rest on
    that ballot (`exists_top`). Clone sets that contain it are nested and
    separate any two children (`separate`), so that ballot orders the children.
  * `Dec b S t`: t is the tree of clone sets below the node S, with the kinds of
    `CloneOrder.Kind` (`perm` for the first and third, `line` for the second).
    `exists_dec`: it exists. `Dec.leaves`: its leaves are the members of S.
  * `line_unique`, `dec_unique`: the order of a line is unique up to its
    direction, and the orders drawn along two trees of one profile have the same
    distribution.
  * `collapse` (Step 3 (b) and (c)): from a tree of p′ arises a tree of p with x
    in place of X, and the orders drawn along the two correspond, X
    consecutive. `rel_trees`: so they do for any two trees of p′ and p.
  * `Distinguished`: the assumption on X, that the exception of 1′ does not
    occur. If X is a run in a line with one other child, p has a line of two
    children; no separate case is needed.

  The rules are in `CloneTreeRules.lean`. Not here: the cited theorem for
  arbitrary families of sets.
-/

module

public import Mathlib
public import Symmetry.CloneSets
public import Symmetry.CloneOrder

@[expose] public section

namespace CloneTree

open CloneSets
open ProfileStrengths (cmp)
open CloneOrder (Tr Kind dist leaves E)

variable {α ι : Type*}

/-! ### Children of a node -/

lemma child_nonempty {b : ι → α → ℤ} {S C : Set α} (hS : S.Nontrivial) (hC : IsChild b S C) :
    C.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  obtain ⟨a, ha, c, hc, hac⟩ := hS
  have := hC.2.2 {a} (isStrong_singleton b a) (Set.empty_subset _)
    ⟨Set.singleton_subset_iff.2 ha, fun h => hac (h hc).symm⟩
  exact Set.singleton_ne_empty a this

lemma exists_child' [Finite α] {b : ι → α → ℤ} {S : Set α} (hS : S.Nontrivial) {a : α}
    (ha : a ∈ S) : ∃ C, IsChild b S C ∧ a ∈ C := by
  refine exists_child ⟨Set.singleton_subset_iff.2 ha, fun h => ?_⟩
  obtain ⟨c, hc, d, hd, hcd⟩ := hS
  exact hcd ((h hc).trans (h hd).symm)

/-- A nonempty node strictly inside S lies in a child of S. -/
lemma strong_in_child [Finite α] {b : ι → α → ℤ} {S D : Set α} (hD : IsStrong b D)
    (hDS : D ⊂ S) : ∃ C, IsChild b S C ∧ D ⊆ C := by
  obtain ⟨C, hC, hmax⟩ := (Set.toFinite {A | IsStrong b A ∧ D ⊆ A ∧ A ⊂ S}).exists_maximal
    ⟨D, hD, subset_rfl, hDS⟩
  exact ⟨C, ⟨hC.1, hC.2.2, fun A hA hCA hAS =>
    (hmax ⟨hA, hC.2.1.trans hCA, hAS⟩ hCA).antisymm hCA⟩, hC.2.1⟩

/-! ### The kinds of children -/

/-- A union of several, but not all, children that is a clone set: a clone set
    strictly inside S that lies in no child. -/
def Big (b : ι → α → ℤ) (S U : Set α) : Prop :=
  IsCloneSet b U ∧ U ⊂ S ∧ ∀ C, IsChild b S C → ¬ U ⊆ C

section Kinds

variable [Finite α] {b : ι → α → ℤ} {S : Set α}

/-- Such a set is overlapped by a clone set strictly inside S. -/
lemma Big.overlapped (hS : IsStrong b S) {U : Set α} (hU : Big b S U) :
    ∃ Z, IsCloneSet b Z ∧ Z ⊂ S ∧ Overlap U Z := by
  have hns : ¬ IsStrong b U := fun h => by
    obtain ⟨C, hC, hUC⟩ := strong_in_child h hU.2.1
    exact hU.2.2 C hC hUC
  have : ∃ Z, IsCloneSet b Z ∧ Overlap U Z := by
    by_contra h
    push Not at h
    exact hns ⟨hU.1, h⟩
  obtain ⟨Z, hZ, hov⟩ := this
  refine ⟨Z, hZ, ?_, hov⟩
  obtain ⟨z, hzU, hzZ⟩ := hov.1
  rcases inside_or_aligned hS hZ with h | h | h
  · exact absurd (hU.2.1.subset.trans h) hov.2.1
  · exact ⟨h, fun h' => hov.2.1 (hU.2.1.subset.trans h')⟩
  · exact absurd (hU.2.1.subset hzU) (Set.disjoint_left.1 h hzZ)

/-- A maximal such set leaves out exactly one child. -/
lemma Big.maximal_compl (hS : IsStrong b S) {M : Set α} (hM : Big b S M)
    (hmax : ∀ U, Big b S U → M ⊆ U → U = M) :
    IsChild b S (S \ M) ∧ ∃ Z, Big b S Z ∧ S \ M ⊆ Z := by
  obtain ⟨Z, hZ, hZS, ⟨z, hzM, hzZ⟩, hMZ, hZM⟩ := hM.overlapped hS
  obtain ⟨m, hmM, hmZ⟩ := Set.not_subset.1 hMZ
  obtain ⟨y, hyZ, hyM⟩ := Set.not_subset.1 hZM
  -- a clone set strictly inside S that M meets and does not contain, with M, is S
  have hfill : ∀ K, IsCloneSet b K → K ⊆ S → (M ∩ K).Nonempty → ¬ K ⊆ M → S ⊆ M ∪ K := by
    intro K hK hKS hne hKM
    by_contra h
    obtain ⟨k, hkM, hkK⟩ := hne
    have hb : Big b S (M ∪ K) := ⟨union hM.1 hK hkM hkK,
      ⟨Set.union_subset hM.2.1.subset hKS, h⟩,
      fun C hC hs => hM.2.2 C hC (Set.subset_union_left.trans hs)⟩
    exact hKM (Set.union_eq_left.1 (hmax _ hb Set.subset_union_left))
  have hSMZ := hfill Z hZ hZS.subset ⟨z, hzM, hzZ⟩ hZM
  have hNZ : S \ M ⊆ Z := fun a ha => (hSMZ ha.1).resolve_left ha.2
  have hN : IsCloneSet b (S \ M) := by
    have e : S \ M = Z \ M := Set.Subset.antisymm (fun a ha => ⟨hNZ ha, ha.2⟩)
      fun a ha => ⟨hZS.subset ha.1, ha.2⟩
    rw [e]
    exact diff hZ hM.1 hmM hmZ
  have hyN : y ∈ S \ M := ⟨hZS.subset hyZ, hyM⟩
  have hNS : S \ M ⊂ S := ⟨Set.sdiff_subset, fun h => (h (hM.2.1.subset hzM)).2 hzM⟩
  have hin : ∃ C, IsChild b S C ∧ S \ M ⊆ C := by
    by_contra h
    push Not at h
    obtain ⟨K, hK, hKS, ⟨k, hkN, hkK⟩, hNK, hKN⟩ := Big.overlapped hS ⟨hN, hNS, h⟩
    obtain ⟨l, hlK, hlN⟩ := Set.not_subset.1 hKN
    have hlM : l ∈ M := by
      by_contra h'
      exact hlN ⟨hKS.subset hlK, h'⟩
    have := hfill K hK hKS.subset ⟨l, hlM, hlK⟩ fun h' => hkN.2 (h' hkK)
    exact hNK fun a ha => (this ha.1).resolve_left ha.2
  obtain ⟨C, hC, hNC⟩ := hin
  have hCM : Disjoint M C := by
    rcases inside_or_aligned hC.1 hM.1 with h | h | h
    · exact absurd (h (hNC hyN)) hyM
    · exact absurd h (hM.2.2 C hC)
    · exact h
  have hCN : C = S \ M := Set.Subset.antisymm
    (fun a ha => ⟨hC.2.1.subset ha, fun h => Set.disjoint_left.1 hCM h ha⟩) hNC
  rw [← hCN]
  refine ⟨hC, Z, ⟨hZ, hZS, fun D hD hZD => ?_⟩, hCN ▸ hNZ⟩
  rcases child_eq_or_disjoint hC hD with h | h
  · subst h
    exact Set.disjoint_left.1 hCM hzM (hZD hzZ)
  · exact Set.disjoint_left.1 h (hNC hyN) (hZD hyZ)

lemma Big.exists_maximal {U : Set α} (hU : Big b S U) :
    ∃ M, U ⊆ M ∧ Big b S M ∧ ∀ V, Big b S V → M ⊆ V → V = M := by
  obtain ⟨M, hM, hmax⟩ := (Set.toFinite {V | Big b S V ∧ U ⊆ V}).exists_maximal ⟨U, hU, subset_rfl⟩
  exact ⟨M, hM.2, hM.1, fun V hV hMV => (hmax ⟨hV, hM.2.trans hMV⟩ hMV).antisymm hMV⟩

omit [Finite α] in
lemma cmp_eq {b : ι → α → ℤ} {i : ι} {y a a' : α} (h : cmp (b i) y a = cmp (b i) y a') :
    (b i a < b i y ↔ b i a' < b i y) ∧ (b i y < b i a ↔ b i y < b i a') := by
  simp only [ProfileStrengths.cmp, sgn] at h
  split_ifs at h <;> omega

/-- If there is a union of several, but not all, children that is a clone set,
    and a ballot distinguishes two members of S, then some child is above all the
    rest of S on that ballot, and the rest is a clone set. -/
lemma exists_top (hS : IsStrong b S) (hS2 : S.Nontrivial) {U : Set α} (hU : Big b S U) {i : ι}
    (hi : ∃ a ∈ S, ∃ a' ∈ S, b i a ≠ b i a') :
    ∃ C, IsChild b S C ∧ IsCloneSet b (S \ C) ∧ ∀ c ∈ C, ∀ y ∈ S \ C, b i y < b i c := by
  obtain ⟨M, -, hM, hMmax⟩ := hU.exists_maximal
  obtain ⟨hC, Z, hZ, hCZ⟩ := hM.maximal_compl hS hMmax
  obtain ⟨M', hZM', hM', hM'max⟩ := hZ.exists_maximal
  obtain ⟨hD, -⟩ := hM'.maximal_compl hS hM'max
  have cc : ∀ {N : Set α}, Big b S N → S \ (S \ N) = N := fun hN =>
    Set.sdiff_sdiff_cancel_left hN.2.1.subset
  obtain ⟨c, hc⟩ := child_nonempty hS2 hC
  obtain ⟨d, hd⟩ := child_nonempty hS2 hD
  have hcM' : c ∈ M' := hZM' (hCZ hc)
  have hdM : d ∈ M := by
    by_contra h
    exact hd.2 (hZM' (hCZ ⟨hd.1, h⟩))
  -- a child whose complement N is a clone set, with one strict comparison
  have key : ∀ N, Big b S N → IsChild b S (S \ N) → ∀ c ∈ S \ N, ∀ m ∈ N, b i m < b i c →
      ∀ c' ∈ S \ N, ∀ y ∈ N, b i y < b i c' := by
    intro N hN hCN c hc m hm h c' hc' y hy
    have h1 := (cmp_eq (hN.1 i c hc.2 m hm y hy)).1.1 h
    exact (cmp_eq (hCN.1.1 i y (fun h' => h'.2 hy) c hc c' hc')).2.1 h1
  rcases lt_trichotomy (b i d) (b i c) with h | h | h
  · refine ⟨S \ M, hC, by rw [cc hM]; exact hM.1, fun c' hc' y hy => ?_⟩
    rw [cc hM] at hy
    exact key M hM hC c hc d hdM h c' hc' y hy
  · exfalso
    obtain ⟨a, ha, a', ha', hne⟩ := hi
    have hlev : ∀ x ∈ S, b i x = b i c := by
      intro x hx
      by_cases hxM : x ∈ M
      · have := cmp_eq (hM.1 i c hc.2 d hdM x hxM)
        omega
      · have h2 := cmp_eq (hC.1.1 i d (fun h' => h'.2 hdM) c hc x ⟨hx, hxM⟩)
        omega
    exact hne ((hlev a ha).trans (hlev a' ha').symm)
  · refine ⟨S \ M', hD, by rw [cc hM']; exact hM'.1, fun c' hc' y hy => ?_⟩
    rw [cc hM'] at hy
    exact key M' hM' hD d hd c hcM' h c' hc' y hy

/-- Two members of S in different children are separated by a clone set that
    contains the top child. -/
lemma separate (hS : IsStrong b S) (hS2 : S.Nontrivial) {T : Set α} (hT : IsChild b S T)
    (hTc : IsCloneSet b (S \ T)) {c d : α} (hc : c ∈ S)
    (hcd : ∀ C, IsChild b S C → c ∈ C → d ∉ C) :
    ∃ A, IsCloneSet b A ∧ T ⊆ A ∧ A ⊆ S ∧ (c ∈ A ∧ d ∉ A ∨ d ∈ A ∧ c ∉ A) := by
  by_contra hno
  have hsame : ∀ A, IsCloneSet b A → T ⊆ A → A ⊆ S → (c ∈ A ↔ d ∈ A) := by
    intro A h1 h2 h3
    by_contra h
    exact hno ⟨A, h1, h2, h3, by tauto⟩
  obtain ⟨t, ht⟩ := child_nonempty hS2 hT
  have hcT : c ∉ T := fun h => hcd T hT h ((hsame T hT.1.1 subset_rfl hT.2.1.subset).1 h)
  obtain ⟨P, hP, hPmin⟩ := (Set.toFinite {A | IsCloneSet b A ∧ T ⊆ A ∧ A ⊆ S ∧ c ∈ A}).exists_minimal
    ⟨S, hS.1, hT.2.1.subset, subset_rfl, hc⟩
  obtain ⟨Q, hQ, hQmax⟩ := (Set.toFinite {A | IsCloneSet b A ∧ T ⊆ A ∧ A ⊆ P ∧ c ∉ A}).exists_maximal
    ⟨T, hT.1.1, subset_rfl, hP.2.1, hcT⟩
  -- nothing lies strictly between Q and P
  have hgap : ∀ W, IsCloneSet b W → Q ⊆ W → W ⊆ P → W = Q ∨ W = P := by
    intro W hW hQW hWP
    by_cases hcW : c ∈ W
    · exact Or.inr (hWP.antisymm
        (hPmin ⟨hW, hQ.2.1.trans hQW, hWP.trans hP.2.2.1, hcW⟩ hWP))
    · exact Or.inl ((hQmax ⟨hW, hQ.2.1.trans hQW, hWP, hcW⟩ hQW).antisymm hQW)
  have hSQ : IsCloneSet b (S \ Q) := by
    have e : S \ Q = (S \ T) \ Q := by
      ext a
      simp only [Set.mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1, fun h' => h.2 (hQ.2.1 h')⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [e]
    exact diff hTc hQ.1 (hQ.2.1 ht) fun h => h.2 ht
  have hG : IsCloneSet b (P \ Q) := by
    have e : P \ Q = P ∩ (S \ Q) := by
      ext a
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1, hP.2.2.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e]
    exact inter hP.1 hSQ
  have hcG : c ∈ P \ Q := ⟨hP.2.2.2, hQ.2.2.2⟩
  have hdG : d ∈ P \ Q := ⟨(hsame P hP.1 hP.2.1 hP.2.2.1).1 hcG.1,
    fun h => hcG.2 ((hsame Q hQ.1 hQ.2.1 (hQ.2.2.1.trans hP.2.2.1)).2 h)⟩
  have hbig : Big b S (P \ Q) := ⟨hG,
    ⟨Set.sdiff_subset.trans hP.2.2.1, fun h => (h (hT.2.1.subset ht)).2 (hQ.2.1 ht)⟩,
    fun C hC h => hcd C hC (h hcG) (h hdG)⟩
  obtain ⟨K, hK, hKS, ⟨k, hkG, hkK⟩, hGK, hKG⟩ := hbig.overlapped hS
  obtain ⟨g, hgG, hgK⟩ := Set.not_subset.1 hGK
  obtain ⟨l, hlK, hlG⟩ := Set.not_subset.1 hKG
  by_cases hmeet : ∃ q ∈ Q, q ∈ K
  · obtain ⟨q, hqQ, hqK⟩ := hmeet
    have hW := inter (union hQ.1 hK hqQ hqK) hP.1
    rcases hgap _ hW (fun a ha => ⟨Or.inl ha, hQ.2.2.1 ha⟩) Set.inter_subset_right with e | e
    · exact hkG.2 (e ▸ (⟨Or.inr hkK, hkG.1⟩ : k ∈ (Q ∪ K) ∩ P))
    · exact (e.symm.subset hgG.1).1.elim hgG.2 hgK
  · push Not at hmeet
    have hlP : l ∉ P := fun h => hlG ⟨h, fun h' => hmeet l h' hlK⟩
    have hW := diff hP.1 hK hlK hlP
    rcases hgap _ hW (fun a ha => ⟨hQ.2.2.1 ha, hmeet a ha⟩) Set.sdiff_subset with e | e
    · exact hgG.2 (e ▸ (⟨hgG.1, hgK⟩ : g ∈ P \ K))
    · exact (e.symm.subset hkG.1).2 hkK

end Kinds

/-! ### Lines -/

/-- All of C is above all of D on ballot i. -/
def Above (b : ι → α → ℤ) (i : ι) (C D : Set α) : Prop := ∀ c ∈ C, ∀ d ∈ D, b i d < b i c

/-- The union of a list of sets. -/
def sU (l : List (Set α)) : Set α := {a | ∃ C ∈ l, a ∈ C}

/-- A line: one ballot ranks the children strictly in this order, and every
    initial and every final part is a clone set. -/
def IsLine (b : ι → α → ℤ) (l : List (Set α)) : Prop :=
  (∃ i, l.Pairwise (Above b i)) ∧
    ∀ l₁ l₂, l = l₁ ++ l₂ → IsCloneSet b (sU l₁) ∧ IsCloneSet b (sU l₂)

/-- The list of the children of S. -/
def ChildList (b : ι → α → ℤ) (S : Set α) (l : List (Set α)) : Prop :=
  l.Nodup ∧ ∀ C, C ∈ l ↔ IsChild b S C

lemma exists_childList [Finite α] (b : ι → α → ℤ) (S : Set α) : ∃ l, ChildList b S l := by
  classical
  have hf := Set.toFinite {C | IsChild b S C}
  exact ⟨hf.toFinset.toList, Finset.nodup_toList _, fun C => by simp⟩

lemma sU_children [Finite α] {b : ι → α → ℤ} {S : Set α} (hS : S.Nontrivial) {l : List (Set α)}
    (hl : ChildList b S l) : sU l = S := by
  ext a
  constructor
  · rintro ⟨C, hC, ha⟩
    exact ((hl.2 C).1 hC).2.1.subset ha
  · intro ha
    obtain ⟨C, hC, haC⟩ := exists_child' (b := b) hS ha
    exact ⟨C, (hl.2 C).2 hC, haC⟩

/-- **The kinds of children.** Either no union of several, but not all, children
    is a clone set; or no ballot distinguishes the members of S; or the children
    form a line. -/
theorem kinds [Finite α] {b : ι → α → ℤ} {S : Set α} (hS : IsStrong b S) (hS2 : S.Nontrivial) :
    (∀ U, ¬ Big b S U) ∨ (∀ i, ∀ a ∈ S, ∀ a' ∈ S, b i a = b i a') ∨
      ∃ l, ChildList b S l ∧ IsLine b l := by
  by_cases hU : ∃ U, Big b S U
  swap
  · left; push Not at hU; exact hU
  right
  by_cases hi : ∀ i, ∀ a ∈ S, ∀ a' ∈ S, b i a = b i a'
  · left; exact hi
  right
  push Not at hi
  obtain ⟨i, hi⟩ := hi
  obtain ⟨U, hU⟩ := hU
  obtain ⟨T, hT, hTc, htop⟩ := exists_top hS hS2 hU hi
  obtain ⟨t, ht⟩ := child_nonempty hS2 hT
  -- a clone set with the top child is above the rest of S
  have hup : ∀ A, IsCloneSet b A → T ⊆ A → A ⊆ S → ∀ a ∈ A, ∀ y ∈ S, y ∉ A → b i y < b i a := by
    intro A hA hTA _ a ha y hy hyA
    exact (cmp_eq (hA i y hyA t (hTA ht) a ha)).2.1 (htop t ht y ⟨hy, fun h => hyA (hTA h)⟩)
  -- it contains every child or is disjoint from it
  have hal : ∀ A, IsCloneSet b A → T ⊆ A → ∀ C, IsChild b S C → C ⊆ A ∨ Disjoint A C := by
    intro A hA hTA C hC
    rcases inside_or_aligned hC.1 hA with h | h | h
    · exact Or.inl h
    · have : C = T := (hT.2.2 C hC.1 (hTA.trans h) hC.2.1)
      exact Or.inl (this ▸ hTA)
    · exact Or.inr h
  have hsep : ∀ C D, IsChild b S C → IsChild b S D → C ≠ D →
      ∃ A, IsCloneSet b A ∧ T ⊆ A ∧ A ⊆ S ∧ (C ⊆ A ∧ Disjoint A D ∨ D ⊆ A ∧ Disjoint A C) := by
    intro C D hC hD hne
    obtain ⟨c, hc⟩ := child_nonempty hS2 hC
    obtain ⟨d, hd⟩ := child_nonempty hS2 hD
    have hdis := (child_eq_or_disjoint hC hD).resolve_left hne
    obtain ⟨A, hA, hTA, hAS, h⟩ := separate hS hS2 hT hTc (hC.2.1.subset hc) (d := d)
      fun F hF hcF hdF => by
        rcases child_eq_or_disjoint hC hF with e | e
        · exact Set.disjoint_left.1 hdis (e ▸ hdF) hd
        · exact Set.disjoint_left.1 e hc hcF
    refine ⟨A, hA, hTA, hAS, h.imp (fun h => ?_) fun h => ?_⟩
    · exact ⟨(hal A hA hTA C hC).resolve_right fun h' => Set.disjoint_left.1 h' h.1 hc,
        (hal A hA hTA D hD).resolve_left fun h' => h.2 (h' hd)⟩
    · exact ⟨(hal A hA hTA D hD).resolve_right fun h' => Set.disjoint_left.1 h' h.1 hd,
        (hal A hA hTA C hC).resolve_left fun h' => h.2 (h' hc)⟩
  have hab : ∀ A, IsCloneSet b A → T ⊆ A → A ⊆ S → ∀ C D, D ⊆ S → C ⊆ A → Disjoint A D →
      Above b i C D := fun A hA hTA hAS C D hD h1 h2 c hc d hd =>
    hup A hA hTA hAS c (h1 hc) d (hD hd) fun h => Set.disjoint_left.1 h2 h hd
  -- sort the children by a member's level
  classical
  let key : Set α → ℤ := fun C => if h : C.Nonempty then b i h.some else 0
  have hkey : ∀ C, IsChild b S C → ∃ c ∈ C, key C = b i c := fun C hC =>
    ⟨(child_nonempty hS2 hC).some, (child_nonempty hS2 hC).some_mem,
      dite_eq_left (child_nonempty hS2 hC)⟩
  let r : Set α → Set α → Prop := fun C D => key D ≤ key C
  have : Std.Total r := ⟨fun C D => le_total _ _⟩
  have : IsTrans _ r := ⟨fun C D F h1 h2 => le_trans (show key F ≤ key D from h2) h1⟩
  obtain ⟨l₀, hl₀⟩ := exists_childList b S
  let l := l₀.insertionSort r
  have hperm : l.Perm l₀ := List.perm_insertionSort r l₀
  have hl : ChildList b S l := ⟨hperm.nodup_iff.2 hl₀.1, fun C => hperm.mem_iff.trans (hl₀.2 C)⟩
  have hpw : l.Pairwise (Above b i) := by
    have h1 : l.Pairwise r := List.pairwise_insertionSort r l₀
    refine (h1.and hl.1).imp_of_mem fun {C D} hC hD h => ?_
    have hC' := (hl.2 C).1 hC
    have hD' := (hl.2 D).1 hD
    obtain ⟨A, hA, hTA, hAS, h2 | h2⟩ := hsep C D hC' hD' h.2
    · exact hab A hA hTA hAS C D hD'.2.1.subset h2.1 h2.2
    · exfalso
      have h3 := hab A hA hTA hAS D C hC'.2.1.subset h2.1 h2.2
      obtain ⟨c, hc, ec⟩ := hkey C hC'
      obtain ⟨d, hd, ed⟩ := hkey D hD'
      have h4 := h3 d hd c hc
      have h5 : key D ≤ key C := h.1
      omega
  refine ⟨l, hl, ⟨i, hpw⟩, fun l₁ l₂ e => ?_⟩
  have hfull : sU l = S := sU_children hS2 hl
  have hempty : IsCloneSet b (∅ : Set α) := fun _ _ _ a ha => absurd ha (Set.notMem_empty a)
  have hnil : sU ([] : List (Set α)) = ∅ := by ext a; simp [sU]
  rcases l₁.eq_nil_or_concat' with rfl | ⟨l₁', C, rfl⟩
  · rw [List.nil_append] at e
    rw [← e, hfull, hnil]
    exact ⟨hempty, hS.1⟩
  rcases l₂ with _ | ⟨D, l₂'⟩
  · rw [List.append_nil] at e
    rw [← e, hfull, hnil]
    exact ⟨hS.1, hempty⟩
  have hCl : C ∈ l := by rw [e]; simp
  have hDl : D ∈ l := by rw [e]; simp
  have hC := (hl.2 C).1 hCl
  have hD := (hl.2 D).1 hDl
  rw [e] at hpw
  have hpw' := List.pairwise_append.1 hpw
  have hCD : Above b i C D := hpw'.2.2 C (by simp) D (by simp)
  obtain ⟨c, hc⟩ := child_nonempty hS2 hC
  obtain ⟨d, hd⟩ := child_nonempty hS2 hD
  have hne : C ≠ D := fun h => lt_irrefl _ (hCD c hc c (h ▸ hc))
  obtain ⟨A, hA, hTA, hAS, h2 | h2⟩ := hsep C D hC hD hne
  swap
  · exact absurd (hab A hA hTA hAS D C hC.2.1.subset h2.1 h2.2 d hd c hc)
      (hCD c hc d hd).not_gt
  -- A is the union of the initial part
  have h1 : ∀ F ∈ l₁' ++ [C], F ⊆ A := by
    intro F hF
    have hF' := (hl.2 F).1 (by rw [e]; exact List.mem_append_left _ hF)
    rcases hal A hA hTA F hF' with h | h
    · exact h
    · exfalso
      rcases List.mem_append.1 hF with hF1 | hF1
      · obtain ⟨f, hf⟩ := child_nonempty hS2 hF'
        have h3 := (List.pairwise_append.1 hpw'.1).2.2 F hF1 C (by simp) f hf c hc
        exact absurd (hab A hA hTA hAS C F hF'.2.1.subset h2.1 h c hc f hf) h3.not_gt
      · rw [List.mem_singleton] at hF1
        subst hF1
        exact Set.disjoint_left.1 h (h2.1 hc) hc
  have h4 : ∀ F ∈ D :: l₂', Disjoint A F := by
    intro F hF
    have hF' := (hl.2 F).1 (by rw [e]; exact List.mem_append_right _ hF)
    rcases hal A hA hTA F hF' with h | h
    · exfalso
      rcases List.mem_cons.1 hF with rfl | hF1
      · exact Set.disjoint_left.1 h2.2 (h hd) hd
      · obtain ⟨f, hf⟩ := child_nonempty hS2 hF'
        have h3 := (List.pairwise_cons.1 hpw'.2.1).1 F hF1 d hd f hf
        exact absurd (hab A hA hTA hAS F D hD.2.1.subset h h2.2 f hf d hd) h3.not_gt
    · exact h
  have e1 : sU (l₁' ++ [C]) = A := by
    ext a
    constructor
    · rintro ⟨F, hF, ha⟩; exact h1 F hF ha
    · intro ha
      have : a ∈ sU l := hfull ▸ hAS ha
      obtain ⟨F, hF, haF⟩ := this
      rw [e] at hF
      rcases List.mem_append.1 hF with h | h
      · exact ⟨F, h, haF⟩
      · exact absurd haF (Set.disjoint_left.1 (h4 F h) ha)
  have e2 : sU (D :: l₂') = (S \ T) \ A := by
    ext a
    constructor
    · rintro ⟨F, hF, ha⟩
      have hF' := (hl.2 F).1 (by rw [e]; exact List.mem_append_right _ hF)
      have haA : a ∉ A := fun h => Set.disjoint_left.1 (h4 F hF) h ha
      exact ⟨⟨hF'.2.1.subset ha, fun h => haA (hTA h)⟩, haA⟩
    · rintro ⟨⟨ha, -⟩, haA⟩
      have : a ∈ sU l := hfull ▸ ha
      obtain ⟨F, hF, haF⟩ := this
      rw [e] at hF
      rcases List.mem_append.1 hF with h | h
      · exact absurd (h1 F h haF) haA
      · exact ⟨F, h, haF⟩
  rw [e1, e2]
  exact ⟨hA, diff hTc hA (hTA ht) fun h => h.2 ht⟩

/-! ### The decomposition tree -/

/-- The condition on the kind of a node with members S and children l. -/
def KindOk (b : ι → α → ℤ) (S : Set α) (l : List (Set α)) : Kind → Prop
  | .perm => (∀ U, ¬ Big b S U) ∨ ∀ i, ∀ a ∈ S, ∀ a' ∈ S, b i a = b i a'
  | .line => IsLine b l

/-- **The tree of clone sets**: `Dec b S t` says that t is the tree of clone sets
    of the profile b below the node S. -/
inductive Dec (b : ι → α → ℤ) : Set α → Tr α → Prop
  | leaf (a : α) : Dec b {a} (.leaf a)
  | node (S : Set α) (k : Kind) (zs : List (Set α × Tr α)) (hS : IsStrong b S)
      (hS2 : S.Nontrivial) (hl : ChildList b S (zs.map Prod.fst))
      (hk : KindOk b S (zs.map Prod.fst) k) (h : ∀ z ∈ zs, Dec b z.1 z.2) :
      Dec b S (.node k (zs.map Prod.snd))

/-- The inversion of `Dec`. -/
lemma Dec.inv {b : ι → α → ℤ} {S : Set α} {t : Tr α} (h : Dec b S t) :
    (∃ a, S = {a} ∧ t = .leaf a) ∨ ∃ (k : Kind) (zs : List (Set α × Tr α)), IsStrong b S ∧ S.Nontrivial ∧
      ChildList b S (zs.map Prod.fst) ∧ KindOk b S (zs.map Prod.fst) k ∧
      (∀ z ∈ zs, Dec b z.1 z.2) ∧ t = .node k (zs.map Prod.snd) := by
  cases h with
  | leaf a => exact Or.inl ⟨a, rfl, rfl⟩
  | node _ k zs hS hS2 hl hk h => exact Or.inr ⟨k, zs, hS, hS2, hl, hk, h, rfl⟩

/-- **The tree exists**, below every nonempty node. -/
theorem exists_dec [Finite α] (b : ι → α → ℤ) (S : Set α) (hS : IsStrong b S)
    (hne : S.Nonempty) : ∃ t, Dec b S t := by
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    by_cases hS2 : S.Nontrivial
    swap
    · rw [Set.not_nontrivial_iff] at hS2
      obtain ⟨a, ha⟩ := hne
      rw [hS2.eq_singleton_of_mem ha]
      exact ⟨_, .leaf a⟩
    have hch : ∀ C, ∃ t, IsChild b S C → Dec b C t := fun C => by
      by_cases hC : IsChild b S C
      · obtain ⟨t, ht⟩ := ih C hC.2.1 hC.1 (child_nonempty hS2 hC)
        exact ⟨t, fun _ => ht⟩
      · by_cases hα : ∃ t : Tr α, True
        · exact ⟨hα.choose, fun h => absurd h hC⟩
        · exact absurd ⟨.leaf hne.some, trivial⟩ hα
    choose f hf using hch
    have mk : ∀ k l, ChildList b S l → KindOk b S l k → ∃ t, Dec b S t := by
      intro k l hl hk
      have e : (l.map fun C => (C, f C)).map Prod.fst = l := by
        rw [List.map_map]; exact List.map_id l
      refine ⟨_, .node S k (l.map fun C => (C, f C)) hS hS2 (e.symm ▸ hl) (e.symm ▸ hk) ?_⟩
      intro z hz
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hz
      exact hf C ((hl.2 C).1 hC)
    rcases kinds hS hS2 with h | h | ⟨l, hl, hline⟩
    · obtain ⟨l, hl⟩ := exists_childList b S
      exact mk .perm l hl (Or.inl h)
    · obtain ⟨l, hl⟩ := exists_childList b S
      exact mk .perm l hl (Or.inr h)
    · exact mk .line l hl hline

lemma childList_disjoint {b : ι → α → ℤ} {S : Set α} {l : List (Set α)} (hl : ChildList b S l) :
    l.Pairwise Disjoint :=
  hl.1.imp_of_mem fun hC hD hne =>
    (child_eq_or_disjoint ((hl.2 _).1 hC) ((hl.2 _).1 hD)).resolve_left hne

/-- The leaves of the tree below S are the members of S, each once. -/
theorem Dec.leaves [Finite α] {b : ι → α → ℤ} {S : Set α} {t : Tr α} (h : Dec b S t) :
    (leaves t).Nodup ∧ ∀ a, a ∈ leaves t ↔ a ∈ S := by
  induction h with
  | leaf a => simp [CloneOrder.leaves]
  | node S k zs hS hS2 hl hk h ih =>
    rw [CloneOrder.leaves_node]
    have hd := childList_disjoint hl
    rw [List.pairwise_map] at hd
    constructor
    · rw [List.nodup_flatMap]
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
        exact (ih z hz).1
      · rw [List.pairwise_map]
        refine hd.imp_of_mem fun {z z'} hz hz' hzz => ?_
        intro a ha ha'
        exact Set.disjoint_left.1 hzz (((ih z hz).2 a).1 ha) (((ih z' hz').2 a).1 ha')
    · intro a
      rw [← sU_children hS2 hl, List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, ha⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
        exact ⟨z.1, List.mem_map_of_mem hz, ((ih z hz).2 a).1 ha⟩
      · rintro ⟨C, hC, ha⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hC
        exact ⟨z.2, List.mem_map_of_mem hz, ((ih z hz).2 a).2 ha⟩

/-- The distributions of a node with children zs, of either kind. -/
noncomputable def permD' (zs : List (Set α × Tr α)) : CloneOrder.Dist α :=
  CloneOrder.permD (zs.map (dist ∘ Prod.snd))

noncomputable def lineD' (zs : List (Set α × Tr α)) : CloneOrder.Dist α :=
  CloneOrder.lineD (zs.map (dist ∘ Prod.snd))

/-! ### The distribution along the tree does not depend on the choices -/

section Same

open CloneOrder (seqD permD lineD)

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

variable (M) in
/-- Two distributions give every function the same expectation. -/
def Same (d e : CloneOrder.Dist α) : Prop := ∀ g : List α → M, E d g = E e g

lemma same_seqD {β : Type*} {f f' : β → CloneOrder.Dist α} :
    ∀ l : List β, (∀ x ∈ l, Same M (f x) (f' x)) → Same M (seqD (l.map f)) (seqD (l.map f'))
  | [], _ => fun _ => rfl
  | x :: l, h => fun g => by
    rw [List.map_cons, List.map_cons, CloneOrder.E_seqD_cons, CloneOrder.E_seqD_cons,
      h x (by simp)]
    congr 1
    funext a
    exact same_seqD l (fun y hy => h y (by simp [hy])) _

lemma same_permD {β : Type*} {f f' : β → CloneOrder.Dist α} {l : List β}
    (h : ∀ x ∈ l, Same M (f x) (f' x)) : Same M (permD (l.map f)) (permD (l.map f')) := fun g => by
  rw [CloneOrder.permD_map, CloneOrder.permD_map, CloneOrder.E_flatMap, CloneOrder.E_flatMap]
  congr 1
  refine List.map_congr_left fun σ hσ => ?_
  rw [CloneOrder.E_scale, CloneOrder.E_scale,
    same_seqD σ fun x hx => h x ((List.mem_permutations.1 hσ).subset hx)]

lemma same_lineD {β : Type*} {f f' : β → CloneOrder.Dist α} {l : List β}
    (h : ∀ x ∈ l, Same M (f x) (f' x)) : Same M (lineD (l.map f)) (lineD (l.map f')) := fun g => by
  rw [lineD, lineD, CloneOrder.E_append, CloneOrder.E_append, ← List.map_reverse,
    ← List.map_reverse]
  simp only [CloneOrder.E_scale]
  rw [same_seqD l h, same_seqD l.reverse fun x hx => h x (List.mem_reverse.1 hx)]

lemma perm_permD {ds ds' : List (CloneOrder.Dist α)} (h : ds.Perm ds') : Same M (permD ds) (permD ds') :=
  fun g => by
    rw [permD, permD, CloneOrder.E_flatMap, CloneOrder.E_flatMap, h.length_eq]
    exact (h.permutations.map _).sum_eq

lemma reverse_lineD (ds : List (CloneOrder.Dist α)) : Same M (lineD ds.reverse) (lineD ds) := fun g => by
  rw [lineD, lineD, List.reverse_reverse, CloneOrder.E_append, CloneOrder.E_append, add_comm]

end Same

section Lists

variable {A B : Type*}

lemma perm_lift : ∀ (l : List A) (zs : List (A × B)), l.Perm (zs.map Prod.fst) →
    ∃ zs' : List (A × B), zs'.Perm zs ∧ zs'.map Prod.fst = l
  | [], zs, h => by
    have : zs = [] := by simpa using h.symm.eq_nil
    exact ⟨[], by rw [this], rfl⟩
  | a :: l, zs, h => by
    have ha : a ∈ zs.map Prod.fst := h.subset (by simp)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hz
    have h' : l.Perm ((u ++ v).map Prod.fst) := by
      refine List.Perm.cons_inv (a := z.1) (h.trans ?_)
      rw [List.map_append, List.map_cons, List.map_append]
      exact List.perm_middle
    obtain ⟨zs', hp, he⟩ := perm_lift l (u ++ v) h'
    exact ⟨z :: zs', (hp.cons z).trans List.perm_middle.symm, by rw [List.map_cons, he]⟩

lemma zip_lift : ∀ zs zs' : List (A × B), zs.map Prod.fst = zs'.map Prod.fst →
    ∃ ws : List (A × B × B), zs = ws.map (fun w => (w.1, w.2.1)) ∧
      zs' = ws.map fun w => (w.1, w.2.2)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, x) :: zs, (a', y) :: zs', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨ws, rfl, rfl⟩ := zip_lift zs zs' h
    exact ⟨(a, x, y) :: ws, rfl, rfl⟩

end Lists

/-- The order of a line is unique up to its direction. -/
lemma line_unique {b : ι → α → ℤ} {l l' : List (Set α)} (hl : IsLine b l) (hl' : IsLine b l')
    (hp : l.Perm l') (hne : ∀ C ∈ l, C.Nonempty) (hd : l.Pairwise Disjoint) :
    l' = l ∨ l' = l.reverse := by
  obtain ⟨i, hi⟩ := hl'.1
  rcases l with _ | ⟨C, r⟩
  · left; exact hp.symm.eq_nil
  obtain ⟨c, hc⟩ := hne C (by simp)
  have hanti : ∀ D F, D ∈ l' → F ∈ l' → Above b i D F → Above b i F D → D = F := by
    intro D F hD hF h1 h2
    obtain ⟨d, hd⟩ := hne D (hp.symm.subset hD)
    obtain ⟨f, hf⟩ := hne F (hp.symm.subset hF)
    exact absurd (h1 d hd f hf) (h2 f hf d hd).not_gt
  -- on ballot i the first child of l is above all others or below all others
  have hC : (∀ y ∈ sU r, b i y < b i c) ∨ ∀ y ∈ sU r, b i c < b i y := by
    by_cases hr : ∃ y ∈ sU r, b i y < b i c
    · left
      obtain ⟨y, hy, hyc⟩ := hr
      intro y' hy'
      have hcr : c ∉ sU r := fun ⟨D, hD, hcD⟩ =>
        Set.disjoint_left.1 ((List.pairwise_cons.1 hd).1 D hD) hc hcD
      have := (hl.2 [C] r rfl).2 i c hcr y hy y' hy'
      exact (cmp_eq this).1.1 hyc
    · right
      push Not at hr
      intro y hy
      refine lt_of_le_of_ne (hr y hy) fun e => ?_
      obtain ⟨D, hD, hyD⟩ := hy
      have hCD : C ≠ D := fun h =>
        Set.disjoint_left.1 ((List.pairwise_cons.1 hd).1 D hD) hc (h ▸ hc)
      have hs : Std.Symm fun C D : Set α => C ≠ D → Above b i C D ∨ Above b i D C :=
        ⟨fun _ _ h hne => (h hne.symm).symm⟩
      have h1 := List.Pairwise.forall_of_forall (R := fun C D => C ≠ D → Above b i C D ∨ Above b i D C)
        (fun _ _ h => absurd rfl h) (hi.imp fun h _ => Or.inl h) (hp.subset (by simp : C ∈ C :: r))
        (hp.subset (List.mem_cons_of_mem C hD)) hCD
      rcases h1 with h | h
      · exact (h c hc y hyD).ne e.symm
      · exact (h y hyD c hc).ne e
  -- later children compare with earlier ones as with the first
  have hsplit : ∀ m n (hm : m < (C :: r).length) (hn : n < (C :: r).length), m < n →
      ∀ x ∈ (C :: r)[m], ∀ y ∈ (C :: r)[n], cmp (b i) y c = cmp (b i) y x ∧ y ∈ sU r := by
    intro m n hm hn hmn x hx y hy
    have e : C :: r = (C :: r).take (m + 1) ++ (C :: r).drop (m + 1) :=
      (List.take_append_drop _ _).symm
    have hyd : (C :: r)[n] ∈ (C :: r).drop (m + 1) := by
      rw [List.mem_drop_iff_getElem]
      exact ⟨n - (m + 1), by omega, by congr 1; omega⟩
    have hxt : (C :: r)[m] ∈ (C :: r).take (m + 1) := by
      rw [List.mem_take_iff_getElem]
      exact ⟨m, by omega, rfl⟩
    have hyn : y ∉ sU ((C :: r).take (m + 1)) := by
      rintro ⟨D, hD, hyD⟩
      have hd' := hd
      rw [e] at hd'
      exact Set.disjoint_left.1 ((List.pairwise_append.1 hd').2.2 D hD _ hyd) hyD hy
    refine ⟨(hl.2 _ _ e).1 i y hyn c ⟨C, by simp, hc⟩ x ⟨_, hxt, hx⟩, ⟨_, ?_, hy⟩⟩
    rw [List.drop_succ_cons] at hyd
    exact List.mem_of_mem_drop hyd
  rcases hC with hC | hC
  · left
    have h1 : (C :: r).Pairwise (Above b i) := by
      rw [List.pairwise_iff_getElem]
      intro m n hm hn hmn x hx y hy
      obtain ⟨h2, h3⟩ := hsplit m n hm hn hmn x hx y hy
      exact (cmp_eq h2).2.1 (hC y h3)
    exact (hp.symm.eq_of_pairwise (fun D F hD hF => hanti D F hD (hp.subset hF)) hi h1)
  · right
    have h1 : (C :: r).reverse.Pairwise (Above b i) := by
      rw [List.pairwise_reverse, List.pairwise_iff_getElem]
      intro m n hm hn hmn y hy x hx
      obtain ⟨h2, h3⟩ := hsplit m n hm hn hmn x hx y hy
      exact (cmp_eq h2).1.1 (hC y h3)
    exact ((hp.symm.trans (List.reverse_perm _).symm).eq_of_pairwise
      (fun D F hD hF => hanti D F hD (hp.subset (List.mem_reverse.1 hF))) hi h1)

/-- A line that is also of the first or third kind has two children. -/
lemma line_two [Finite α] {b : ι → α → ℤ} {S : Set α} (hS2 : S.Nontrivial) {l l' : List (Set α)}
    (hl : ChildList b S l) (hline : IsLine b l) (hperm : KindOk b S l' .perm) :
    ∃ C D, l = [C, D] := by
  have hne : ∀ C ∈ l, C.Nonempty := fun C hC => child_nonempty hS2 ((hl.2 C).1 hC)
  have hU := sU_children hS2 hl
  rcases l with _ | ⟨C, _ | ⟨D, _ | ⟨F, r⟩⟩⟩
  · obtain ⟨a, ha⟩ := hS2.nonempty
    rw [← hU] at ha
    obtain ⟨C, hC, -⟩ := ha
    simp at hC
  · exfalso
    have hC := (hl.2 C).1 (by simp)
    refine hC.2.1.2 fun a ha => ?_
    rw [← hU] at ha
    obtain ⟨D, hD, haD⟩ := ha
    rw [List.mem_singleton] at hD
    exact hD ▸ haD
  · exact ⟨C, D, rfl⟩
  · exfalso
    obtain ⟨c, hc⟩ := hne C (by simp)
    obtain ⟨d, hd⟩ := hne D (by simp)
    obtain ⟨f, hf⟩ := hne F (by simp)
    have hC := (hl.2 C).1 (by simp)
    have hD := (hl.2 D).1 (by simp)
    have hF := (hl.2 F).1 (by simp)
    have hdis := childList_disjoint hl
    simp only [List.pairwise_cons] at hdis
    rcases hperm with h | h
    · refine h (sU [C, D]) ⟨(hline.2 [C, D] (F :: r) rfl).1, ⟨?_, fun h' => ?_⟩, fun B hB h' => ?_⟩
      · rw [← hU]
        rintro a ⟨B, hB, ha⟩
        exact ⟨B, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hB ⊢; tauto, ha⟩
      · obtain ⟨B, hB, hfB⟩ := h' (hF.2.1.subset hf)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact Set.disjoint_left.1 (hdis.1 F (by simp)) hfB hf
        · exact Set.disjoint_left.1 (hdis.2.1 F (by simp)) hfB hf
      · have h1 : c ∈ B := h' ⟨C, by simp, hc⟩
        have h2 : d ∈ B := h' ⟨D, by simp, hd⟩
        rcases child_eq_or_disjoint hC hB with rfl | e
        · exact Set.disjoint_left.1 (hdis.1 D (by simp)) h2 hd
        · exact Set.disjoint_left.1 e hc h1
    · obtain ⟨i, hi⟩ := hline.1
      exact ((List.pairwise_cons.1 hi).1 D (by simp) c hc d hd).ne
        (h i d (hD.2.1.subset hd) c (hC.2.1.subset hc))

section Unique

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- A line of two children, or any node of the first or third kind, draws like
    `perm`. -/
lemma as_perm [Finite α] {b : ι → α → ℤ} {S : Set α} (hS2 : S.Nontrivial) {k : Kind}
    {zs : List (Set α × Tr α)} (hl : ChildList b S (zs.map Prod.fst))
    (hk : KindOk b S (zs.map Prod.fst) k) {l' : List (Set α)} (hp : KindOk b S l' .perm) :
    Same M (dist (.node k (zs.map Prod.snd))) (dist (.node .perm (zs.map Prod.snd))) := by
  cases k with
  | perm => exact fun _ => rfl
  | line =>
    obtain ⟨C, D, e⟩ := line_two hS2 hl hk hp
    rcases zs with _ | ⟨z, _ | ⟨z', _ | ⟨z'', r⟩⟩⟩
    · simp at e
    · simp at e
    · exact fun g => (CloneOrder.E_two z.2 z'.2 g).symm
    · simp at e

/-- **The orders drawn along two trees of the same profile have the same
    distribution.** -/
theorem dec_unique [Finite α] {b : ι → α → ℤ} {S : Set α} {t : Tr α} (h : Dec b S t) :
    ∀ t', Dec b S t' → Same M (dist t) (dist t') := by
  induction h with
  | leaf a =>
    intro t' h'
    rcases h'.inv with ⟨a', e, rfl⟩ | ⟨k, zs, -, hS2, -⟩
    · rw [Set.singleton_eq_singleton_iff] at e
      subst e
      exact fun _ => rfl
    · exact absurd hS2 (Set.not_nontrivial_singleton)
  | node S k zs hS hS2 hl hk h ih =>
    intro t' h'
    rcases h'.inv with ⟨a', rfl, rfl⟩ | ⟨k', zs', -, -, hl', hk', h'', rfl⟩
    · exact absurd hS2 (Set.not_nontrivial_singleton)
    have hp : (zs.map Prod.fst).Perm (zs'.map Prod.fst) :=
      (List.perm_ext_iff_of_nodup hl.1 hl'.1).2 fun C => (hl.2 C).trans (hl'.2 C).symm
    -- two lists with the same sets in the same order
    have hpt : ∀ zs₂ : List (Set α × Tr α), zs₂.Perm zs' → zs₂.map Prod.fst = zs.map Prod.fst →
        Same M (permD' zs) (permD' zs₂) ∧ Same M (lineD' zs) (lineD' zs₂) := by
      intro zs₂ hp₂ he
      obtain ⟨ws, e1, e2⟩ := zip_lift zs zs₂ he.symm
      have hw : ∀ w ∈ ws, Same M (dist w.2.1) (dist w.2.2) := fun w hw =>
        ih (w.1, w.2.1) (by rw [e1]; exact List.mem_map_of_mem (f := fun w => (w.1, w.2.1)) hw) w.2.2
          (h'' (w.1, w.2.2) (hp₂.subset (by
            rw [e2]; exact List.mem_map_of_mem (f := fun w => (w.1, w.2.2)) hw)))
      simp only [permD', lineD']
      rw [e1, e2]
      simp only [List.map_map]
      exact ⟨same_permD hw, same_lineD hw⟩
    by_cases hperm : KindOk b S (zs.map Prod.fst) .perm
    · intro g
      rw [as_perm hS2 hl hk hperm g, as_perm hS2 hl' hk' hperm g]
      obtain ⟨zs₂, hp₂, he⟩ := perm_lift (zs.map Prod.fst) zs' hp
      rw [CloneOrder.dist_perm, CloneOrder.dist_perm]
      have h1 := (hpt zs₂ hp₂ he).1 g
      simp only [permD'] at h1
      rw [List.map_map, List.map_map]
      exact h1.trans (perm_permD (hp₂.map _) g)
    · cases k with
      | perm => exact absurd hk hperm
      | line =>
      cases k' with
      | perm => exact absurd hk' hperm
      | line =>
        intro g
        rw [CloneOrder.dist_line, CloneOrder.dist_line, List.map_map, List.map_map]
        rcases line_unique hk hk' hp (fun C hC => child_nonempty hS2 ((hl.2 C).1 hC))
          (childList_disjoint hl) with e | e
        · exact (hpt zs' (List.Perm.refl _) e).2 g
        · have h1 := (hpt zs'.reverse (List.reverse_perm _) (by
            rw [List.map_reverse, e, List.reverse_reverse])).2 g
          simp only [lineD'] at h1
          rw [List.map_reverse] at h1
          exact h1.trans (reverse_lineD _ g)

end Unique

/-! ### Step 3 (b) and (c): the tree of p from the tree of p′ -/

section Collapse

open Schulze (proj lift)
open ProfileStrengths (IsClones merge)
open CloneOrder (Rel seqD permD lineD)

variable {O X : Type*} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The exception of condition 1′ does not occur: X is a single candidate, or no
    outsider is level with all of X on every ballot. -/
def Distinguished (b : ι → O ⊕ X → ℤ) : Prop :=
  Subsingleton X ∨ ∀ v : O, ∃ i, ∃ k : X, b i (.inl v) ≠ b i (.inr k)

lemma rel_permD {β : Type*} {Xs : List (O ⊕ X)} {f' : β → CloneOrder.Dist (O ⊕ X)}
    {f : β → CloneOrder.Dist (Option O)} {L : β → List (Option O)} {l : List β}
    (h : ∀ x ∈ l, Rel M Xs (f' x) (f x) (L x)) :
    Rel M Xs (permD (l.map f')) (permD (l.map f)) (l.flatMap L) := by
  rw [CloneOrder.permD_map, CloneOrder.permD_map]
  refine CloneOrder.rel_flatMap _ fun σ hσ => ?_
  have hσ' := List.mem_permutations.1 hσ
  refine Rel.scale (Rel.perm ?_ (hσ'.flatMap_right L)) _
  have := CloneOrder.rel_seqD (M := M) (Xs := Xs) (fun x => [f' x]) f L σ
    fun x hx => CloneOrder.rel_single (h x (hσ'.subset hx))
  rwa [CloneOrder.flatMap_single] at this

/-- A line whose children come in groups, each group standing for one child. -/
lemma rel_lineD {β : Type*} {Xs : List (O ⊕ X)} {f' : β → List (CloneOrder.Dist (O ⊕ X))}
    {f : β → CloneOrder.Dist (Option O)} {L : β → List (Option O)} {l : List β}
    (h : ∀ x ∈ l, Rel M Xs (seqD (f' x)) (f x) (L x))
    (h' : ∀ x ∈ l, Rel M Xs (seqD (f' x).reverse) (f x) (L x)) :
    Rel M Xs (lineD (l.flatMap f')) (lineD (l.map f)) (l.flatMap L) := by
  rw [lineD, lineD]
  refine Rel.append (Rel.scale (CloneOrder.rel_seqD f' f L l h) _) (Rel.scale ?_ _)
  rw [List.reverse_flatMap, ← List.map_reverse]
  exact Rel.perm (CloneOrder.rel_seqD (fun x => (f' x).reverse) f L l.reverse
    fun x hx => h' x (List.mem_reverse.1 hx)) ((List.reverse_perm l).flatMap_right L)

variable {b : ι → O ⊕ X → ℤ}

lemma preimage_nonempty [Nonempty X] {C : Set (Option O)} (h : C.Nonempty) :
    (proj ⁻¹' C : Set (O ⊕ X)).Nonempty := h.preimage proj_surj

lemma strong_merge [Nonempty X] (hb : IsClones b) (k₀ : X) {C : Set (Option O)}
    (h : IsStrong b (proj ⁻¹' C)) : IsStrong (merge b k₀) C := by
  by_cases hC : C = {none}
  · rw [hC]; exact isStrong_singleton _ _
  · exact (strong_replace hb k₀ hC).1 h

/-- A child of p′ that is a preimage is a child of p. -/
lemma child_merge [Nonempty X] (hb : IsClones b) (k₀ : X) {S C : Set (Option O)}
    (hne : C.Nonempty) (h : IsChild b (proj ⁻¹' S) (proj ⁻¹' C)) :
    IsChild (merge b k₀) S C := by
  have hsub : ∀ A B : Set (Option O), (proj ⁻¹' A : Set (O ⊕ X)) ⊆ proj ⁻¹' B ↔ A ⊆ B := fun A B =>
    Set.preimage_subset_preimage_iff fun _ _ => proj_surj _
  refine ⟨strong_merge hb k₀ h.1, ⟨(hsub _ _).1 h.2.1.subset, fun h' =>
    h.2.1.2 ((hsub _ _).2 h')⟩, fun D hD hCD hDS => ?_⟩
  by_cases hDn : D = {none}
  · subst hDn
    exact ((Set.subset_singleton_iff_eq.1 hCD).resolve_left hne.ne_empty).symm
  · have := h.2.2 (proj ⁻¹' D) ((strong_replace hb k₀ hDn).2 hD) ((hsub _ _).2 hCD)
      ⟨(hsub _ _).2 hDS.subset, fun h' => hDS.2 ((hsub _ _).1 h')⟩
    exact Set.preimage_injective.2 proj_surj this

/-- The comparisons of a merged ballot, read at the lift. -/
lemma merge_level (k₀ : X) (i : ι) (a : Option O) : merge b k₀ i a = b i (lift k₀ a) := rfl

lemma above_merge (k₀ : X) {i : ι} {A B : Set (O ⊕ X)} {C D : Set (Option O)}
    (hC : proj ⁻¹' C = A) (hD : proj ⁻¹' D = B) (h : Above b i A B) :
    Above (merge b k₀) i C D := by
  subst hC hD
  intro c hc d hd
  exact h (lift k₀ c) (by simpa using hc) (lift k₀ d) (by simpa using hd)

/-- **The line of p.** When the children of a line of p′ come in groups whose
    unions are preimages, the images form a line of p. -/
lemma line_merge (hb : IsClones b) (k₀ : X) {β : Type*} (Gs : List β)
    (sets : β → List (Set (O ⊕ X))) (im : β → Set (Option O))
    (him : ∀ G ∈ Gs, proj ⁻¹' (im G) = sU (sets G)) (h : IsLine b (Gs.flatMap sets)) :
    IsLine (merge b k₀) (Gs.map im) := by
  have hU : ∀ Hs : List β, (∀ G ∈ Hs, G ∈ Gs) →
      proj ⁻¹' (sU (Hs.map im)) = sU (Hs.flatMap sets) := by
    intro Hs hHs
    ext a
    simp only [sU, Set.mem_preimage, Set.mem_ofPred_eq, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, ha⟩
      have : a ∈ sU (sets G) := him G (hHs G hG) ▸ ha
      obtain ⟨C, hC, haC⟩ := this
      exact ⟨C, ⟨G, hG, hC⟩, haC⟩
    · rintro ⟨C, ⟨G, hG, hC⟩, haC⟩
      have h1 : a ∈ sU (sets G) := ⟨C, hC, haC⟩
      rw [← him G (hHs G hG)] at h1
      exact ⟨im G, ⟨G, hG, rfl⟩, h1⟩
  constructor
  · obtain ⟨i, hi⟩ := h.1
    refine ⟨i, ?_⟩
    rw [List.pairwise_map]
    rw [List.pairwise_flatMap] at hi
    refine hi.2.imp_of_mem fun {G G'} hG hG' hGG => ?_
    refine above_merge k₀ (him G hG) (him G' hG') ?_
    rintro c ⟨C, hC, hc⟩ d ⟨D, hD, hd⟩
    exact hGG C hC D hD c hc d hd
  · intro l₁ l₂ e
    obtain ⟨G₁, G₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    have h1 := h.2 (G₁.flatMap sets) (G₂.flatMap sets) List.flatMap_append
    rw [← hU G₁ fun G hG => List.mem_append_left _ hG,
      ← hU G₂ fun G hG => List.mem_append_right _ hG] at h1
    exact ⟨(replace hb k₀ _).1 h1.1, (replace hb k₀ _).1 h1.2⟩

/-- A list on which a property holds at two places only if it holds between them
    splits into three parts. -/
lemma split_three {A : Type*} (P : A → Prop) : ∀ l : List A,
    (∀ u x v y w z r, l = u ++ x :: v ++ y :: w ++ z :: r → P x → P z → P y) →
    ∃ l₁ l₂ l₃, l = l₁ ++ l₂ ++ l₃ ∧ (∀ x ∈ l₁, ¬ P x) ∧ (∀ x ∈ l₂, P x) ∧ ∀ x ∈ l₃, ¬ P x
  | [], _ => ⟨[], [], [], rfl, by simp, by simp, by simp⟩
  | a :: l, h => by
    obtain ⟨l₁, l₂, l₃, rfl, h1, h2, h3⟩ := split_three P l fun u x v y w z r e =>
      h (a :: u) x v y w z r (by rw [e]; simp)
    by_cases ha : P a
    · rcases l₂ with _ | ⟨z, l₂⟩
      · refine ⟨[], [a], l₁ ++ l₃, by simp, by simp, by simpa using ha, fun x hx => ?_⟩
        exact (List.mem_append.1 hx).elim (h1 x) (h3 x)
      · rcases l₁ with _ | ⟨y, l₁⟩
        · refine ⟨[], a :: z :: l₂, l₃, by simp, by simp, fun x hx => ?_, h3⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ha
          · exact h2 x hx
        · exact absurd (h [] a [] y l₁ z (l₂ ++ l₃) (by simp) ha (h2 z (by simp)))
            (h1 y (by simp))
    · refine ⟨a :: l₁, l₂, l₃, by simp, fun x hx => ?_, h2, h3⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact h1 x hx

/-- The children of p from a list of sets that are children and cover S. -/
lemma childList_of {α : Type*} {b : ι → α → ℤ} {S : Set α} (hS : S.Nontrivial) {l : List (Set α)}
    (hn : l.Pairwise Disjoint) (hc : ∀ C ∈ l, IsChild b S C) (hU : ∀ a ∈ S, a ∈ sU l) :
    ChildList b S l := by
  refine ⟨hn.imp_of_mem fun {C D} hC _ hd e => ?_, fun C => ⟨hc C, fun hC => ?_⟩⟩
  · subst e
    obtain ⟨c, h⟩ := child_nonempty hS (hc C hC)
    exact Set.disjoint_left.1 hd h h
  · obtain ⟨c, h⟩ := child_nonempty hS hC
    obtain ⟨D, hD, hcD⟩ := hU c (hC.2.1.subset h)
    rcases child_eq_or_disjoint hC (hc D hD) with e | e
    · exact e ▸ hD
    · exact absurd hcD (Set.disjoint_left.1 e h)

variable [Finite O] [Fintype X]

/-- **Step 3 (b) and (c).** From the tree of p′ below a node that contains X or
    is disjoint from it arises a tree of p below the node with x in place of X,
    and the orders drawn along the two correspond, with X consecutive. -/
theorem collapse [Nonempty X] (hb : IsClones b) (k₀ : X) (hdis : Distinguished b)
    {S' : Set (O ⊕ X)} {t' : Tr (O ⊕ X)} (h : Dec b S' t') :
    ∀ S : Set (Option O), S' = proj ⁻¹' S → S.Nonempty →
      ∃ t, Dec (merge b k₀) S t ∧ Rel M (CloneOrder.Xs O X) (dist t') (dist t) (leaves t) := by
  have hXs : ∀ a : O ⊕ X, a ∈ CloneOrder.Xs O X ↔ a ∈ (proj ⁻¹' {none} : Set (O ⊕ X)) := by
    intro a
    rcases a with v | k <;> simp [CloneOrder.Xs, proj]
  have hXsn : (CloneOrder.Xs O X).Nodup :=
    (Finset.nodup_toList _).map Sum.inr_injective
  -- the node X itself
  have hblock : ∀ {t' : Tr (O ⊕ X)}, Dec b (proj ⁻¹' {none}) t' →
      ∃ t, Dec (merge b k₀) {none} t ∧
        Rel M (CloneOrder.Xs O X) (dist t') (dist t) (leaves t) := by
    intro t' ht
    have hl := ht.leaves
    have hp : (leaves t').Perm (CloneOrder.Xs O X) :=
      (List.perm_ext_iff_of_nodup hl.1 hXsn).2 fun a => (hl.2 a).trans (hXs a).symm
    refine ⟨.leaf none, .leaf none, ?_⟩
    have h1 := CloneOrder.rel_block (M := M) (R := [t']) (Xs := CloneOrder.Xs O X) (by simpa using hp)
    intro g' g H
    have h2 := h1 g' g H
    rw [List.map_singleton, CloneOrder.E_seqD_single] at h2
    exact h2
  induction h with
  | leaf a =>
    intro S hS hne
    by_cases hSn : S = {none}
    · subst hSn
      exact hblock (hS ▸ Dec.leaf a)
    · obtain ⟨y, hy⟩ := hne
      have hall : ∀ y ∈ S, lift k₀ y = a := fun y hy => by
        have : lift k₀ y ∈ (proj ⁻¹' S : Set (O ⊕ X)) := by simpa using hy
        rw [← hS] at this
        exact this
      have hS1 : S = {y} := by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨hy, fun z hz => ?_⟩
        have := congrArg proj ((hall z hz).trans (hall y hy).symm)
        simpa using this
      rcases y with _ | v
      · exact absurd hS1 hSn
      · have ha : a = .inl v := (hall _ hy).symm
        subst ha hS1
        refine ⟨_, .leaf (some v), fun g' g H => ?_⟩
        simp only [CloneOrder.dist, E, List.map_singleton, List.sum_singleton, one_smul]
        exact H _ _ (.out v .nil) (List.Perm.refl _)
  | node S' k zs hS' hS2' hl hk hdec ih =>
    intro S hS hne
    by_cases hSn : S = {none}
    · subst hSn
      exact hblock (hS ▸ Dec.node S' k zs hS' hS2' hl hk hdec)
    subst hS
    have hSs : IsStrong (merge b k₀) S := strong_merge hb k₀ hS'
    have hS2 : S.Nontrivial := by
      by_contra h
      rw [Set.not_nontrivial_iff] at h
      obtain ⟨y, hy⟩ := hne
      rw [h.eq_singleton_of_mem hy] at hSn hS2'
      rcases y with _ | v
      · exact hSn rfl
      · obtain ⟨c, hc, d, hd, hcd⟩ := hS2'
        rcases c with c | c <;> rcases d with d | d <;> simp [proj] at hc hd
        exact hcd (by rw [hc, hd])
    have hXc : IsCloneSet b (proj ⁻¹' {none}) :=
      (replace hb k₀ {none}).2 (isCloneSet_singleton _ none)
    have hchild : ∀ z ∈ zs, IsChild b (proj ⁻¹' S) z.1 := fun z hz =>
      (hl.2 z.1).1 (List.mem_map_of_mem hz)
    have hzne : ∀ z ∈ zs, z.1.Nonempty := fun z hz => child_nonempty hS2' (hchild z hz)
    have hzd : zs.Pairwise fun z z' => Disjoint z.1 z'.1 := List.pairwise_map.1 (childList_disjoint hl)
    -- the image of a child, and the tree below it
    let im : Set (O ⊕ X) × Tr (O ⊕ X) → Set (Option O) := fun z => proj '' z.1
    have him : ∀ z : Set (O ⊕ X) × Tr (O ⊕ X), (proj ⁻¹' {none} ⊆ z.1 ∨
        Disjoint (proj ⁻¹' {none}) z.1) → proj ⁻¹' (im z) = z.1 := by
      intro z hz
      refine preimage_image ?_
      rcases hz with h | h
      · exact Or.inl fun k => h (show proj (.inr k : O ⊕ X) ∈ ({none} : Set (Option O)) from rfl)
      · exact Or.inr fun k hk => Set.disjoint_left.1 h
          (show proj (.inr k : O ⊕ X) ∈ ({none} : Set (Option O)) from rfl) hk
    have htr : ∀ z, ∃ t, z ∈ zs → proj ⁻¹' (im z) = z.1 → Dec (merge b k₀) (im z) t ∧
        Rel M (CloneOrder.Xs O X) (dist z.2) (dist t) (leaves t) := fun z => by
      by_cases hz : z ∈ zs ∧ proj ⁻¹' (im z) = z.1
      · obtain ⟨t, ht⟩ := ih z hz.1 (im z) hz.2.symm ((hzne z hz.1).image _)
        exact ⟨t, fun _ _ => ht⟩
      · exact ⟨.leaf none, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
    choose f hf using htr
    have hcim : ∀ z ∈ zs, proj ⁻¹' (im z) = z.1 → IsChild (merge b k₀) S (im z) := fun z hz he =>
      child_merge hb k₀ ((hzne z hz).image _) (he.symm ▸ hchild z hz)
    have hdim : ∀ A B : Set (Option O), Disjoint (proj ⁻¹' A : Set (O ⊕ X)) (proj ⁻¹' B) →
        Disjoint A B := by
      intro A B h
      rw [Set.disjoint_left] at h ⊢
      intro a ha hb'
      exact h (a := lift k₀ a) (by simpa using ha) (by simpa using hb')
    have hcovS : ∀ a ∈ S, ∃ z ∈ zs, lift k₀ a ∈ z.1 := by
      intro a ha
      have h1 : lift k₀ a ∈ (proj ⁻¹' S : Set (O ⊕ X)) := by simpa using ha
      rw [← sU_children hS2' hl] at h1
      obtain ⟨C, hC, haC⟩ := h1
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hC
      exact ⟨z, hz, haC⟩
    by_cases hal : ∀ z ∈ zs, proj ⁻¹' {none} ⊆ z.1 ∨ Disjoint (proj ⁻¹' {none}) z.1
    · -- no child lies strictly inside X: the same tree
      have hl' : ChildList (merge b k₀) S ((zs.map fun z => (im z, f z)).map Prod.fst) := by
        rw [List.map_map]
        refine childList_of hS2 ?_ ?_ ?_
        · rw [List.pairwise_map]
          refine hzd.imp_of_mem fun {z z'} hz hz' h => hdim _ _ ?_
          show Disjoint (proj ⁻¹' (im z) : Set (O ⊕ X)) (proj ⁻¹' (im z'))
          rw [him z (hal z hz), him z' (hal z' hz')]
          exact h
        · intro C hC
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hC
          exact hcim z hz (him z (hal z hz))
        · intro a ha
          obtain ⟨z, hz, haz⟩ := hcovS a ha
          exact ⟨im z, List.mem_map.2 ⟨z, hz, rfl⟩, ⟨_, haz, Schulze.proj_lift _ a⟩⟩
      have hD : ∀ w ∈ zs.map fun z => (im z, f z), Dec (merge b k₀) w.1 w.2 := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
        exact (hf z hz (him z (hal z hz))).1
      have hR : ∀ z ∈ zs, Rel M (CloneOrder.Xs O X) (dist z.2) (dist (f z)) (leaves (f z)) :=
        fun z hz => (hf z hz (him z (hal z hz))).2
      refine ⟨_, .node S k (zs.map fun z => (im z, f z)) hSs hS2 hl' ?_ hD, ?_⟩
      · cases k with
        | perm =>
          rcases hk with h | h
          · left
            intro U hU
            refine h (proj ⁻¹' U) ⟨(replace hb k₀ U).2 hU.1, ?_, fun C hC hUC => ?_⟩
            · exact ⟨Set.preimage_mono hU.2.1.subset, fun h' => hU.2.1.2
                ((Set.preimage_subset_preimage_iff fun _ _ => proj_surj _).1 h')⟩
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((hl.2 C).2 hC)
              have he := him z (hal z hz)
              rw [← he] at hUC
              exact hU.2.2 _ (hcim z hz he)
                ((Set.preimage_subset_preimage_iff fun _ _ => proj_surj _).1 hUC)
          · right
            intro i a ha a' ha'
            exact h i _ (by simpa using ha) _ (by simpa using ha')
        | line =>
          show IsLine _ _
          rw [List.map_map]
          refine line_merge hb k₀ zs (fun z => [z.1]) im (fun z hz => ?_) ?_
          · rw [him z (hal z hz)]
            ext a; simp [sU]
          · rw [CloneOrder.flatMap_single]; exact hk
      · rw [CloneOrder.leaves_node]
        cases k with
        | perm =>
          have h1 := rel_permD (f' := fun z : Set (O ⊕ X) × Tr (O ⊕ X) => dist z.2)
            (f := fun z => dist (f z)) (L := fun z => leaves (f z)) hR
          rw [CloneOrder.dist_perm, CloneOrder.dist_perm]
          simpa only [List.map_map, List.flatMap_map, Function.comp_def] using h1
        | line =>
          have h1 := rel_lineD (f' := fun z : Set (O ⊕ X) × Tr (O ⊕ X) => [dist z.2])
            (f := fun z => dist (f z)) (L := fun z => leaves (f z))
            (fun z hz => CloneOrder.rel_single (hR z hz))
            (fun z hz => CloneOrder.rel_single (hR z hz))
          rw [CloneOrder.flatMap_single] at h1
          rw [CloneOrder.dist_line, CloneOrder.dist_line]
          simpa only [List.map_map, List.flatMap_map, Function.comp_def] using h1
    -- some child lies strictly inside X, so X is a run in a line
    push Not at hal
    obtain ⟨z₀, hz₀, hn1, hn2⟩ := hal
    have hz₀X : z₀.1 ⊆ proj ⁻¹' {none} := by
      rcases inside_or_aligned (hchild z₀ hz₀).1 hXc with h | h | h
      · exact h
      · exact absurd h hn1
      · exact absurd h hn2
    have hnone : none ∈ S := by
      obtain ⟨a, ha⟩ := hzne z₀ hz₀
      have h1 : proj a = none := hz₀X ha
      have h2 : proj a ∈ S := (hchild z₀ hz₀).2.1.subset ha
      rwa [h1] at h2
    have hXS : (proj ⁻¹' {none} : Set (O ⊕ X)) ⊂ proj ⁻¹' S := by
      refine ⟨Set.preimage_mono (Set.singleton_subset_iff.2 hnone), fun h => hSn ?_⟩
      exact ((Set.preimage_subset_preimage_iff fun _ _ => proj_surj _).1 h).antisymm
        (Set.singleton_subset_iff.2 hnone)
    have hnoch : ∀ C, IsChild b (proj ⁻¹' S) C → ¬ (proj ⁻¹' {none} : Set (O ⊕ X)) ⊆ C := by
      intro C hC h
      have : C = z₀.1 := (hchild z₀ hz₀).2.2 C hC.1 (hz₀X.trans h) hC.2.1
      exact hn1 (this ▸ h)
    have hbig : Big b (proj ⁻¹' S) (proj ⁻¹' {none}) := ⟨hXc, hXS, hnoch⟩
    have hline : k = .line := by
      cases k with
      | line => rfl
      | perm =>
        exfalso
        rcases hk with h | h
        · exact h _ hbig
        · obtain ⟨c, hcS, hcX⟩ := Set.exists_of_ssubset hXS
          rcases c with v | l
          · rcases hdis with hs | hs
            · refine hn1 fun a ha => ?_
              obtain ⟨a₀, ha₀⟩ := hzne z₀ hz₀
              have h0 := hz₀X ha₀
              rcases a with a | a
              · simp [proj] at ha
              rcases a₀ with a₀ | a₀
              · simp [proj] at h0
              rw [Subsingleton.elim a a₀]
              exact ha₀
            · obtain ⟨i, l, hil⟩ := hs v
              exact hil (h i _ hcS _ (hXS.subset
                (show proj (.inr l : O ⊕ X) ∈ ({none} : Set (Option O)) from rfl)))
          · exact hcX rfl
    subst hline
    have hin : ∀ z ∈ zs, z.1 ⊆ proj ⁻¹' {none} ∨ Disjoint (proj ⁻¹' {none}) z.1 := by
      intro z hz
      rcases inside_or_aligned (hchild z hz).1 hXc with h | h | h
      · exact Or.inl h
      · exact absurd h (hnoch _ (hchild z hz))
      · exact Or.inr h
    obtain ⟨i, hi⟩ := hk.1
    rw [List.pairwise_map] at hi
    obtain ⟨z₁, R, z₃, e, h1, h2, h3⟩ := split_three
      (fun z : Set (O ⊕ X) × Tr (O ⊕ X) => z.1 ⊆ proj ⁻¹' {none}) zs (by
        intro u x v y w z r e hx hz
        by_contra hy
        have hyz : y ∈ zs := by rw [e]; simp
        have hxz : x ∈ zs := by rw [e]; simp
        have hzz : z ∈ zs := by rw [e]; simp
        have hyd := (hin y hyz).resolve_left hy
        obtain ⟨p, hp⟩ := hzne x hxz
        obtain ⟨q, hq⟩ := hzne y hyz
        obtain ⟨s, hs⟩ := hzne z hzz
        rw [e] at hi
        simp only [List.append_assoc, List.cons_append] at hi
        have hi2 := (List.pairwise_append.1 hi).2.1
        have hxy := (List.pairwise_cons.1 hi2).1 y (by simp) p hp q hq
        have hyz' := (List.pairwise_cons.1 (List.pairwise_append.1
          (List.pairwise_cons.1 hi2).2).2.1).1 z (by simp) q hq s hs
        have := cmp_eq (hXc i q (fun h => Set.disjoint_left.1 hyd h hq) p (hx hp) s (hz hs))
        omega)
    have hout : ∀ z ∈ z₁ ++ z₃, z ∈ zs ∧ Disjoint (proj ⁻¹' {none}) z.1 := by
      intro z hz
      rcases List.mem_append.1 hz with h | h
      · have hzz : z ∈ zs := by rw [e]; simp [h]
        exact ⟨hzz, (hin z hzz).resolve_left (h1 z h)⟩
      · have hzz : z ∈ zs := by rw [e]; simp [h]
        exact ⟨hzz, (hin z hzz).resolve_left (h3 z h)⟩
    have hRU : sU (R.map Prod.fst) = proj ⁻¹' {none} := by
      ext a
      constructor
      · rintro ⟨C, hC, ha⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hC
        exact h2 z hz ha
      · intro ha
        have h4 : a ∈ sU (zs.map Prod.fst) := by rw [sU_children hS2' hl]; exact hXS.subset ha
        obtain ⟨C, hC, haC⟩ := h4
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hC
        refine ⟨z.1, List.mem_map_of_mem ?_, haC⟩
        rw [e] at hz
        rcases List.mem_append.1 hz with h | h
        · rcases List.mem_append.1 h with h | h
          · exact absurd haC (Set.disjoint_left.1 (hout z (by simp [h])).2 ha)
          · exact h
        · exact absurd haC (Set.disjoint_left.1 (hout z (by simp [h])).2 ha)
    -- the groups: the run R, and the other children one by one
    let Gs : List (List (Set (O ⊕ X) × Tr (O ⊕ X)) × Set (Option O) × Tr (Option O)) :=
      z₁.map (fun z => ([z], im z, f z)) ++ ([(R, {none}, .leaf none)] ++
        z₃.map fun z => ([z], im z, f z))
    have hGs : ∀ G ∈ Gs, G = (R, {none}, .leaf none) ∨ ∃ z ∈ z₁ ++ z₃, G = ([z], im z, f z) := by
      intro G hG
      simp only [Gs, List.mem_append, List.mem_map, List.mem_singleton] at hG
      rcases hG with ⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩
      · exact Or.inr ⟨z, by simp [hz], rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, by simp [hz], rfl⟩
    have hflat : Gs.flatMap (fun G => G.1) = zs := by
      rw [e]
      simp only [Gs, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      rw [CloneOrder.flatMap_single (fun z => z), CloneOrder.flatMap_single (fun z => z)]
      simp
    have himG : ∀ G ∈ Gs, proj ⁻¹' G.2.1 = sU (G.1.map Prod.fst) := by
      intro G hG
      rcases hGs G hG with rfl | ⟨z, hz, rfl⟩
      · exact hRU.symm
      · show proj ⁻¹' (im z) = _
        rw [him z (Or.inr (hout z hz).2)]
        ext a; simp [sU]
    have hflat2 : Gs.flatMap (fun G => G.1.map Prod.fst) = zs.map Prod.fst := by
      rw [← hflat, List.map_flatMap]
    have hlineG : IsLine (merge b k₀) (Gs.map fun G => G.2.1) :=
      line_merge hb k₀ Gs (fun G => G.1.map Prod.fst) (fun G => G.2.1) himG (hflat2 ▸ hk)
    have hnoneC : IsChild (merge b k₀) S {none} := by
      refine ⟨isStrong_singleton _ _, ⟨Set.singleton_subset_iff.2 hnone, fun h =>
        hSn (h.antisymm (Set.singleton_subset_iff.2 hnone))⟩, fun D hD hnD hDS => ?_⟩
      by_contra hne'
      have h5 := (strong_replace hb k₀ hne').2 hD
      obtain ⟨C, hC, hDC⟩ := strong_in_child h5 (S := proj ⁻¹' S)
        ⟨Set.preimage_mono hDS.subset, fun h' => hDS.2
          ((Set.preimage_subset_preimage_iff fun _ _ => proj_surj _).1 h')⟩
      exact hnoch C hC ((Set.preimage_mono hnD).trans hDC)
    have hlG : ChildList (merge b k₀) S ((Gs.map fun G => G.2).map Prod.fst) := by
      rw [List.map_map]
      refine childList_of hS2 ?_ ?_ ?_
      · have hd1 : (Gs.flatMap fun G => G.1.map Prod.fst).Pairwise Disjoint :=
          hflat2 ▸ childList_disjoint hl
        rw [List.pairwise_flatMap] at hd1
        rw [List.pairwise_map]
        refine hd1.2.imp_of_mem fun {G G'} hG hG' h => hdim _ _ ?_
        show Disjoint (proj ⁻¹' G.2.1 : Set (O ⊕ X)) (proj ⁻¹' G'.2.1)
        rw [himG G hG, himG G' hG', Set.disjoint_left]
        rintro a ⟨C, hC, ha⟩ ⟨D, hD, ha'⟩
        exact Set.disjoint_left.1 (h C hC D hD) ha ha'
      · intro C hC
        obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hC
        rcases hGs G hG with rfl | ⟨z, hz, rfl⟩
        · exact hnoneC
        · exact hcim z (hout z hz).1 (him z (Or.inr (hout z hz).2))
      · intro a ha
        have h4 : lift k₀ a ∈ sU (Gs.flatMap fun G => G.1.map Prod.fst) := by
          rw [hflat2, sU_children hS2' hl]
          simpa using ha
        obtain ⟨C, hC, haC⟩ := h4
        obtain ⟨G, hG, hCG⟩ := List.mem_flatMap.1 hC
        refine ⟨G.2.1, List.mem_map.2 ⟨G, hG, rfl⟩, ?_⟩
        have h5 : lift k₀ a ∈ proj ⁻¹' G.2.1 := by rw [himG G hG]; exact ⟨C, hCG, haC⟩
        simpa using h5
    refine ⟨_, .node S .line (Gs.map fun G => G.2) hSs hS2 hlG ?_ ?_, ?_⟩
    · show IsLine _ _
      rw [List.map_map]
      exact hlineG
    · intro w hw
      obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hw
      rcases hGs G hG with rfl | ⟨z, hz, rfl⟩
      · exact .leaf none
      · exact (hf z (hout z hz).1 (him z (Or.inr (hout z hz).2))).1
    · rw [CloneOrder.leaves_node, CloneOrder.dist_line, CloneOrder.dist_line, List.map_map,
        List.map_map, List.map_map, List.flatMap_map]
      have hRp : (((R.map Prod.snd).flatMap leaves)).Perm (CloneOrder.Xs O X) := by
        have hRz : ∀ z ∈ R, z ∈ zs := fun z hz => by rw [e]; simp [hz]
        have hRd : R.Pairwise fun z z' => Disjoint z.1 z'.1 := by
          rw [e] at hzd
          exact (List.pairwise_append.1 (List.pairwise_append.1 hzd).1).2.1
        refine (List.perm_ext_iff_of_nodup ?_ hXsn).2 fun a => ?_
        · rw [List.nodup_flatMap]
          refine ⟨fun t ht => ?_, ?_⟩
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
            exact (hdec z (hRz z hz)).leaves.1
          · rw [List.pairwise_map]
            refine hRd.imp_of_mem fun {z z'} hz hz' hzz a ha ha' => ?_
            exact Set.disjoint_left.1 hzz (((hdec z (hRz z hz)).leaves.2 a).1 ha)
              (((hdec z' (hRz z' hz')).leaves.2 a).1 ha')
        · rw [hXs, ← hRU, List.mem_flatMap]
          constructor
          · rintro ⟨t, ht, ha⟩
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
            exact ⟨z.1, List.mem_map_of_mem hz, ((hdec z (hRz z hz)).leaves.2 a).1 ha⟩
          · rintro ⟨C, hC, ha⟩
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hC
            exact ⟨z.2, List.mem_map_of_mem hz, ((hdec z (hRz z hz)).leaves.2 a).2 ha⟩
      have e1 : zs.map (CloneOrder.dist ∘ Prod.snd) =
          Gs.flatMap fun G => G.1.map (CloneOrder.dist ∘ Prod.snd) := by
        rw [← hflat, List.map_flatMap]
      rw [e1]
      suffices h : Rel M (CloneOrder.Xs O X)
          (lineD (Gs.flatMap fun G => G.1.map (CloneOrder.dist ∘ Prod.snd)))
          (lineD (Gs.map fun G => CloneOrder.dist G.2.2))
          (Gs.flatMap fun G => CloneOrder.leaves G.2.2) by
        simpa only [List.map_map, List.flatMap_map, Function.comp_def] using h
      refine rel_lineD (M := M) (Xs := CloneOrder.Xs O X)
        (f' := fun G : List (Set (O ⊕ X) × Tr (O ⊕ X)) × Set (Option O) × Tr (Option O) =>
          G.1.map (CloneOrder.dist ∘ Prod.snd))
        (f := fun G => CloneOrder.dist G.2.2) (L := fun G => CloneOrder.leaves G.2.2)
        (l := Gs) (fun G hG => ?_) fun G hG => ?_
      · rcases hGs G hG with rfl | ⟨z, hz, rfl⟩
        · have := CloneOrder.rel_block (M := M) hRp
          rw [List.map_map] at this
          exact this
        · exact CloneOrder.rel_single (hf z (hout z hz).1 (him z (Or.inr (hout z hz).2))).2
      · rcases hGs G hG with rfl | ⟨z, hz, rfl⟩
        · have := CloneOrder.rel_block (M := M) (R := (R.map Prod.snd).reverse)
            (((List.reverse_perm _).flatMap_right leaves).trans hRp)
          rw [List.map_reverse, List.map_map] at this
          exact this
        · exact CloneOrder.rel_single (hf z (hout z hz).1 (him z (Or.inr (hout z hz).2))).2

/-- **The trees of p′ and p.** For any tree of clone sets of p′ and any of the
    merged profile p, the orders drawn along them correspond, with the same
    weights and X consecutive in the place of x. -/
theorem rel_trees [Nonempty X] (hb : IsClones b) (k₀ : X) (hdis : Distinguished b)
    {t' : Tr (O ⊕ X)} {t : Tr (Option O)} (h' : Dec b Set.univ t')
    (h : Dec (merge b k₀) Set.univ t) :
    Rel M (CloneOrder.Xs O X) (dist t') (dist t) (leaves t) := by
  obtain ⟨t₀, h₀, hR⟩ := collapse (M := M) hb k₀ hdis h' Set.univ Set.preimage_univ.symm
    Set.univ_nonempty
  have hp : (leaves t₀).Perm (leaves t) :=
    (List.perm_ext_iff_of_nodup h₀.leaves.1 h.leaves.1).2 fun a =>
      (h₀.leaves.2 a).trans (h.leaves.2 a).symm
  intro g' g H
  rw [hR.perm hp g' g H]
  exact dec_unique h₀ t h g

end Collapse

end CloneTree
