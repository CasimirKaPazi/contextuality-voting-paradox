/-
  Clone sets of a profile with equal ranks, from *Equality of Voters and
  Alternatives* (`notes/equality-of-voters-and-alternatives.md`, Section 6
  and Appendix A, Step 3): the closure properties behind the tree of clone
  sets.

  Setting. Voters ι give every candidate a level (higher is better), and a
  voter compares by the sign of the difference (`ProfileStrengths.cmp`). A
  set A is a clone set (`IsCloneSet`) if on every ballot every candidate
  outside A compares alike with all members of A. Single candidates and the
  set of all candidates are clone sets.
  * `union`, `inter`, `diff`: Step 3 (a). The union of two clone sets that
    meet is one; the intersection of any two is one; and A ∖ B is one as
    soon as B has a member outside A. So for overlapping clone sets the
    union, the intersection and both differences are clone sets. The proof
    of `diff` is the note's, with z the candidate inside both and w one in
    B outside A.
  * `third_kind`: the remark of Section 6 on the third kind of node. If A,
    B and C are disjoint and the union of any two is a clone set, a member
    of one and a member of another are level on every ballot; so with three
    or more children of this kind no ballot distinguishes the candidates of
    the node.
  * `replace`, `preimage_image`: Step 3 (b), first sentence. With X a set of
    clones in p′ (`ProfileStrengths.IsClones`) and the merged profile p, a
    set of candidates of p′ that contains X or is disjoint from it is the
    preimage of a set Y of candidates of p, and it is a clone set of p′
    exactly when Y is one of p (through `cmp_proj`).

  * `IsStrong`: the nodes of the tree, clone sets that no clone set
    overlaps (`Overlap`). `isStrong_singleton`, `isStrong_univ`,
    `nested_or_disjoint`: the single candidates and the set of all are
    nodes, and two nodes are nested or disjoint, so the nodes form a tree
    under inclusion. `IsChild`, `child_eq_or_disjoint`, `exists_child`:
    the children of a node (the nodes just below it) are disjoint and
    cover it, with the single candidates as leaves (for finitely many
    candidates).
  * `overlap_aligned`: Step 3 (b), overlapping sets. If a clone set
    overlaps a set Y other than X that contains the clone set X or is
    disjoint from it, then so does one that contains X or is disjoint from
    it: the clone set itself, its union with X, or its difference with X.
    X need not be nonempty here.
  * `strong_replace`: hence a set Y of candidates of p other than the
    single x is a node of the tree of p exactly when the set with X in
    place of x is a node of the tree of p′. With `inside_or_aligned`,
    every node of p′ lies inside X, contains it or is disjoint from it.
  * `union_of_children`: Step 3 (c), first part. A nonempty clone set
    that is not a node is a union of several, but not all, children of the
    smallest node that contains it.

  Not here: the three kinds of children (Chein, Habib and Maurer 1981),
  which the theorem cited in the note gives, the rest of Step 3 (b) on the
  kinds and of (c), and the order drawn along the tree.
-/

module

public import Mathlib
public import ProfileStrengths

@[expose] public section

namespace CloneSets

open ProfileStrengths (cmp cmp_swap)

variable {α ι : Type*}

/-- A is a set of clones of the profile b: on every ballot, every candidate
    outside A compares alike with all members of A. -/
def IsCloneSet (b : ι → α → ℤ) (A : Set α) : Prop :=
  ∀ i, ∀ y ∉ A, ∀ a ∈ A, ∀ a' ∈ A, cmp (b i) y a = cmp (b i) y a'

lemma isCloneSet_singleton (b : ι → α → ℤ) (a : α) : IsCloneSet b {a} := by
  intro i y _ u hu v hv
  rw [Set.mem_singleton_iff] at hu hv
  rw [hu, hv]

lemma isCloneSet_univ (b : ι → α → ℤ) : IsCloneSet b Set.univ :=
  fun _ y hy => absurd (Set.mem_univ y) hy

/-! ### Step 3 (a): closure -/

/-- The union of two clone sets that meet is a clone set. -/
theorem union {b : ι → α → ℤ} {A B : Set α} (hA : IsCloneSet b A) (hB : IsCloneSet b B)
    {z : α} (hzA : z ∈ A) (hzB : z ∈ B) : IsCloneSet b (A ∪ B) := by
  intro i y hy
  rw [Set.mem_union, not_or] at hy
  have h : ∀ a ∈ A ∪ B, cmp (b i) y a = cmp (b i) y z := by
    rintro a (ha | ha)
    · exact hA i y hy.1 a ha z hzA
    · exact hB i y hy.2 a ha z hzB
  intro a ha a' ha'
  rw [h a ha, h a' ha']

/-- The intersection of two clone sets is a clone set. -/
theorem inter {b : ι → α → ℤ} {A B : Set α} (hA : IsCloneSet b A) (hB : IsCloneSet b B) :
    IsCloneSet b (A ∩ B) := by
  intro i y hy a ha a' ha'
  by_cases hyA : y ∈ A
  · have hyB : y ∉ B := fun h => hy ⟨hyA, h⟩
    exact hB i y hyB a ha.2 a' ha'.2
  · exact hA i y hyA a ha.1 a' ha'.1

/-- **The difference.** If A and B are clone sets and B has a member outside
    A, then A ∖ B is a clone set. -/
theorem diff {b : ι → α → ℤ} {A B : Set α} (hA : IsCloneSet b A) (hB : IsCloneSet b B)
    {w : α} (hwB : w ∈ B) (hwA : w ∉ A) : IsCloneSet b (A \ B) := by
  intro i y hy u hu u' hu'
  by_cases hyA : y ∉ A
  · exact hA i y hyA u hu.1 u' hu'.1
  push Not at hyA
  have hyB : y ∈ B := by by_contra h; exact hy ⟨hyA, h⟩
  -- y and w lie in B, and u lies outside B; w lies outside A
  have key : ∀ v ∈ A \ B, cmp (b i) y v = cmp (b i) w y := by
    intro v hv
    have h1 : cmp (b i) v y = cmp (b i) v w := hB i v hv.2 y hyB w hwB
    have h2 : cmp (b i) w v = cmp (b i) w y := hA i w hwA v hv.1 y hyA
    rw [cmp_swap, h1, ← cmp_swap, h2]
  rw [key u hu, key u' hu']

/-! ### The third kind -/

lemma sgn (x y : ℤ) : Int.sign (x - y) = if x < y then -1 else if x = y then 0 else 1 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · subst h2; simp
  · exact Int.sign_eq_one_of_pos (by omega)

/-- **Three children whose unions are clone sets.** If A, B and C are
    disjoint and the union of any two of them is a clone set, then a member
    of one and a member of another are level on every ballot. -/
theorem third_kind {b : ι → α → ℤ} {A B C : Set α} (hAB : IsCloneSet b (A ∪ B))
    (hBC : IsCloneSet b (B ∪ C)) (hAC : IsCloneSet b (A ∪ C)) (hdAB : Disjoint A B)
    (hdBC : Disjoint B C) (hdAC : Disjoint A C) {a c' : α} (ha : a ∈ A) (hb : c' ∈ B)
    {c : α} (hc : c ∈ C) (i : ι) : b i a = b i c' := by
  have hcAB : c ∉ A ∪ B := fun h => h.elim (fun h => Set.disjoint_left.1 hdAC h hc)
    (fun h => Set.disjoint_left.1 hdBC h hc)
  have haBC : a ∉ B ∪ C := fun h => h.elim (fun h => Set.disjoint_left.1 hdAB ha h)
    (fun h => Set.disjoint_left.1 hdAC ha h)
  have hbAC : c' ∉ A ∪ C := fun h => h.elim (fun h => Set.disjoint_left.1 hdAB h hb)
    (fun h => Set.disjoint_left.1 hdBC hb h)
  have e1 := hAB i c hcAB a (Or.inl ha) c' (Or.inr hb)
  have e2 := hBC i a haBC c' (Or.inl hb) c (Or.inr hc)
  have e3 := hAC i c' hbAC a (Or.inl ha) c (Or.inr hc)
  simp only [ProfileStrengths.cmp, sgn] at e1 e2 e3
  split_ifs at e1 e2 e3 <;> omega


/-! ### Strong clone sets: the nodes of the tree -/

section Strong

/-- Two sets overlap: they meet and neither contains the other. -/
def Overlap (A B : Set α) : Prop := (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

lemma Overlap.symm {A B : Set α} (h : Overlap A B) : Overlap B A :=
  ⟨Set.inter_comm A B ▸ h.1, h.2.2, h.2.1⟩

/-- A strong clone set, a node of the tree of clone sets: a clone set that
    no clone set overlaps. -/
def IsStrong (b : ι → α → ℤ) (A : Set α) : Prop :=
  IsCloneSet b A ∧ ∀ Z, IsCloneSet b Z → ¬ Overlap A Z

lemma isStrong_singleton (b : ι → α → ℤ) (a : α) : IsStrong b {a} :=
  ⟨isCloneSet_singleton b a, fun _ _ h => by
    obtain ⟨c, hc1, hc2⟩ := h.1
    rw [Set.mem_singleton_iff] at hc1
    subst hc1
    exact h.2.1 (Set.singleton_subset_iff.2 hc2)⟩

lemma isStrong_univ (b : ι → α → ℤ) : IsStrong b Set.univ :=
  ⟨isCloneSet_univ b, fun _ _ h => h.2.2 (Set.subset_univ _)⟩

/-- **The nodes form a tree under inclusion**: two strong clone sets are
    nested or disjoint. -/
lemma nested_or_disjoint {b : ι → α → ℤ} {A B : Set α} (hA : IsStrong b A)
    (hB : IsStrong b B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  by_contra h
  simp only [not_or, Set.not_disjoint_iff_nonempty_inter] at h
  exact hA.2 B hB.1 ⟨h.2.2, h.1, h.2.1⟩

/-- A child of a node A: a strong clone set strictly inside A, with no
    strong clone set strictly between it and A. -/
def IsChild (b : ι → α → ℤ) (A C : Set α) : Prop :=
  IsStrong b C ∧ C ⊂ A ∧ ∀ D, IsStrong b D → C ⊆ D → D ⊂ A → D = C

/-- Two children of a node are equal or disjoint. -/
lemma child_eq_or_disjoint {b : ι → α → ℤ} {A C D : Set α} (hC : IsChild b A C)
    (hD : IsChild b A D) : C = D ∨ Disjoint C D := by
  rcases nested_or_disjoint hC.1 hD.1 with h | h | h
  · exact Or.inl (hC.2.2 D hD.1 h hD.2.1).symm
  · exact Or.inl (hD.2.2 C hC.1 h hC.2.1)
  · exact Or.inr h

/-- **The children cover the node**: every member of a node with more than
    one member lies in a child (the singletons are strong). So the
    children of a node partition it, and the single candidates are the
    leaves. -/
lemma exists_child [Finite α] {b : ι → α → ℤ} {A : Set α} {a : α} (hA : {a} ⊂ A) :
    ∃ C, IsChild b A C ∧ a ∈ C := by
  set S := {D : Set α | IsStrong b D ∧ a ∈ D ∧ D ⊂ A}
  have hne : S.Nonempty := ⟨{a}, isStrong_singleton b a, rfl, hA⟩
  obtain ⟨C, hC, hmax⟩ := (Set.toFinite S).exists_maximal hne
  refine ⟨C, ⟨hC.1, hC.2.2, fun D hD hCD hDA => ?_⟩, hC.2.1⟩
  exact (hmax ⟨hD, hCD hC.2.1, hDA⟩ hCD).antisymm hCD

/-- A strong clone set does not overlap a clone set X: it lies inside X,
    contains it, or is disjoint from it. -/
lemma inside_or_aligned {b : ι → α → ℤ} {A X : Set α} (hA : IsStrong b A)
    (hX : IsCloneSet b X) : A ⊆ X ∨ X ⊆ A ∨ Disjoint X A := by
  by_contra h
  simp only [not_or, Set.not_disjoint_iff_nonempty_inter] at h
  exact hA.2 X hX ⟨Set.inter_comm X A ▸ h.2.2, h.1, h.2.1⟩

/-- **Step 3 (b), overlapping sets.** Let X be a nonempty clone set and Y a
    set other than X that contains X or is disjoint from it. If a clone set
    overlaps Y, so does one that contains X or is disjoint from it: the
    clone set itself, or its union with X, or its difference with X. -/
theorem overlap_aligned {b : ι → α → ℤ} {X Y Z : Set α} (hX : IsCloneSet b X)
    (hY : X ⊆ Y ∨ Disjoint X Y) (hYX : Y ≠ X) (hZ : IsCloneSet b Z)
    (hov : Overlap Y Z) :
    ∃ W, IsCloneSet b W ∧ (X ⊆ W ∨ Disjoint X W) ∧ Overlap Y W := by
  by_cases hal : X ⊆ Z ∨ Disjoint X Z
  · exact ⟨Z, hZ, hal, hov⟩
  simp only [not_or, Set.not_disjoint_iff] at hal
  obtain ⟨hXZ, z, hzX, hzZ⟩ := hal
  obtain ⟨w, hwX, hwZ⟩ := Set.not_subset.1 hXZ
  have hU := union hZ hX hzZ hzX
  have hD := diff hZ hX hwX hwZ
  obtain ⟨⟨c, hcY, hcZ⟩, hYZ, hZY⟩ := hov
  obtain ⟨y, hyY, hyZ⟩ := Set.not_subset.1 hYZ
  obtain ⟨e, heZ, heY⟩ := Set.not_subset.1 hZY
  rcases hY with hXY | hdis
  · by_cases hYU : Y ⊆ Z ∪ X
    · -- the difference overlaps Y
      obtain ⟨y', hy'Y, hy'X⟩ : ∃ y' ∈ Y, y' ∉ X := by
        by_contra h
        push Not at h
        exact hYX (Set.Subset.antisymm h hXY)
      have hy'Z : y' ∈ Z := (hYU hy'Y).resolve_right hy'X
      refine ⟨Z \ X, hD, Or.inr Set.disjoint_sdiff_right, ⟨y', hy'Y, hy'Z, hy'X⟩,
        fun h => (h (hXY hzX)).2 hzX, fun h => heY (h ⟨heZ, fun he => heY (hXY he)⟩)⟩
    · exact ⟨Z ∪ X, hU, Or.inl Set.subset_union_right, ⟨z, hXY hzX, Or.inr hzX⟩, hYU,
        fun h => heY (h (Or.inl heZ))⟩
  · have hzY : z ∉ Y := Set.disjoint_left.1 hdis hzX
    refine ⟨Z ∪ X, hU, Or.inl Set.subset_union_right, ⟨c, hcY, Or.inl hcZ⟩, fun h => ?_,
      fun h => hzY (h (Or.inr hzX))⟩
    rcases h hyY with h' | h'
    · exact hyZ h'
    · exact Set.disjoint_left.1 hdis h' hyY

/-- **Step 3 (c), X not a node.** A nonempty clone set X that is not a node
    is a union of several, but not all, children of a node: the smallest
    node A containing it. Every child of A lies inside X or is disjoint from
    it, X is covered by the children inside it, two of them differ, and
    some child is disjoint from X. -/
theorem union_of_children [Finite α] {b : ι → α → ℤ} {X : Set α} (hX : IsCloneSet b X)
    (hXne : X.Nonempty) (hns : ¬ IsStrong b X) :
    ∃ A, IsStrong b A ∧ X ⊂ A ∧ (∀ C, IsChild b A C → C ⊆ X ∨ Disjoint C X) ∧
      (∀ a ∈ X, ∃ C, IsChild b A C ∧ a ∈ C ∧ C ⊆ X) ∧
      (∃ C₁ C₂, IsChild b A C₁ ∧ IsChild b A C₂ ∧ C₁ ≠ C₂ ∧ C₁ ⊆ X ∧ C₂ ⊆ X) ∧
      ∃ C, IsChild b A C ∧ Disjoint C X := by
  set S := {A : Set α | IsStrong b A ∧ X ⊆ A}
  obtain ⟨A, hA, hmin⟩ := (Set.toFinite S).exists_minimal ⟨Set.univ, isStrong_univ b,
    Set.subset_univ X⟩
  have hXA : X ⊂ A := LE.le.ssubset_of_ne hA.2 fun e => hns (e ▸ hA.1)
  have hal : ∀ C, IsChild b A C → C ⊆ X ∨ Disjoint C X := by
    intro C hC
    rcases inside_or_aligned hC.1 hX with h | h | h
    · exact Or.inl h
    · exact absurd (hmin ⟨hC.1, h⟩ hC.2.1.subset) (not_subset_of_ssubset hC.2.1)
    · exact Or.inr h.symm
  have hsing : ∀ a ∈ A, {a} ⊂ A := by
    intro a ha
    refine LE.le.ssubset_of_ne (Set.singleton_subset_iff.2 ha) fun e => ?_
    obtain ⟨c, hc⟩ := hXne
    obtain ⟨d, hdA, hdX⟩ := Set.exists_of_ssubset hXA
    have h1 : c = a := by rw [← Set.mem_singleton_iff, e]; exact hXA.subset hc
    have h2 : d = a := by rw [← Set.mem_singleton_iff, e]; exact hdA
    exact hdX (h2 ▸ h1 ▸ hc)
  have hcov : ∀ a ∈ X, ∃ C, IsChild b A C ∧ a ∈ C ∧ C ⊆ X := by
    intro a ha
    obtain ⟨C, hC, haC⟩ := exists_child (b := b) (hsing a (hXA.subset ha))
    rcases hal C hC with h | h
    · exact ⟨C, hC, haC, h⟩
    · exact absurd ha (Set.disjoint_left.1 h haC)
  refine ⟨A, hA.1, hXA, hal, hcov, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hXne
    obtain ⟨C₁, hC₁, haC₁, hC₁X⟩ := hcov a ha
    have : ¬ X ⊆ C₁ := fun h => hns (Set.Subset.antisymm h hC₁X ▸ hC₁.1)
    obtain ⟨a', ha'X, ha'C⟩ := Set.not_subset.1 this
    obtain ⟨C₂, hC₂, ha'C₂, hC₂X⟩ := hcov a' ha'X
    exact ⟨C₁, C₂, hC₁, hC₂, fun e => ha'C (e ▸ ha'C₂), hC₁X, hC₂X⟩
  · obtain ⟨d, hdA, hdX⟩ := Set.exists_of_ssubset hXA
    obtain ⟨C, hC, hdC⟩ := exists_child (b := b) (hsing d hdA)
    rcases hal C hC with h | h
    · exact absurd (h hdC) hdX
    · exact ⟨C, hC, h⟩

end Strong

/-! ### Step 3 (b): replacing X by x -/

section Replace

open Schulze (proj lift)
open ProfileStrengths (IsClones merge)

variable {O X : Type*}

/-- A comparison between candidates of p′ that do not both lie in X is the
    comparison of their merges. -/
lemma cmp_proj {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X) (i : ι) {u v : O ⊕ X}
    (h : proj u ≠ proj v) : cmp (b i) u v = cmp (merge b k₀ i) (proj u) (proj v) := by
  rcases u with u | k <;> rcases v with v | l
  · rfl
  · exact hb i u l k₀
  · show cmp (b i) (.inr k) (.inl v) = cmp (b i) (.inr k₀) (.inl v)
    rw [cmp_swap, cmp_swap (b i) (.inl v) (.inr k₀), hb i v k k₀]
  · exact absurd rfl h

/-- **Step 3 (b).** A set of candidates of p′ that contains X or is disjoint
    from it, the preimage of a set Y of candidates of p, is a clone set of p′
    exactly when Y is a clone set of p. -/
theorem replace {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X) (Y : Set (Option O)) :
    IsCloneSet b (proj ⁻¹' Y) ↔ IsCloneSet (merge b k₀) Y := by
  constructor
  · intro h i y hy a ha a' ha'
    exact h i (lift k₀ y) (by simpa using hy) (lift k₀ a) (by simpa using ha)
      (lift k₀ a') (by simpa using ha')
  · intro h i y hy a ha a' ha'
    simp only [Set.mem_preimage] at hy ha ha'
    rw [cmp_proj hb k₀ i (u := y) (v := a) (fun e => hy (e ▸ ha)),
      cmp_proj hb k₀ i (u := y) (v := a') (fun e => hy (e ▸ ha'))]
    exact h i _ hy _ ha _ ha'

/-- Every set that contains X or is disjoint from it is such a preimage. -/
lemma preimage_image {Y' : Set (O ⊕ X)}
    (hY : (∀ k, (.inr k : O ⊕ X) ∈ Y') ∨ ∀ k, (.inr k : O ⊕ X) ∉ Y') :
    proj ⁻¹' (proj '' Y') = Y' := by
  ext c
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨d, hd, hdc⟩
    rcases c with u | k <;> rcases d with v | l
    · simp [proj] at hdc; rw [← hdc]; exact hd
    · simp [proj] at hdc
    · simp [proj] at hdc
    · rcases hY with hY | hY
      · exact hY k
      · exact absurd hd (hY l)
  · intro hc; exact ⟨c, hc, rfl⟩

lemma proj_surj [Nonempty X] : Function.Surjective (proj : O ⊕ X → Option O) :=
  fun a => ⟨lift (Classical.arbitrary X) a, Schulze.proj_lift _ a⟩

/-- Preimages under the merge overlap exactly when the sets do. -/
lemma overlap_preimage [Nonempty X] (A B : Set (Option O)) :
    Overlap (proj ⁻¹' A : Set (O ⊕ X)) (proj ⁻¹' B) ↔ Overlap A B := by
  have hr : ∀ C : Set (Option O), C ⊆ Set.range (proj : O ⊕ X → Option O) := fun C _ _ =>
    proj_surj _
  simp only [Overlap, ← Set.preimage_inter, proj_surj.nonempty_preimage,
    Set.preimage_subset_preimage_iff (hr _)]

/-- **Step 3 (b), the nodes.** Let X be a set of clones in p′ and p the
    merged profile. A set Y of candidates of p other than the single x is a
    node of the tree of p (a strong clone set) exactly when its preimage,
    with X in place of x, is a node of the tree of p′. With
    `inside_or_aligned`, every node of the tree of p′ lies inside X or is
    such a preimage (or X itself), so the nodes of the tree of p are x and
    the sets with x in place of X of the nodes of p′ that contain X or are
    disjoint from it. -/
theorem strong_replace [Nonempty X] {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X)
    {Y : Set (Option O)} (hY : Y ≠ {none}) :
    IsStrong b (proj ⁻¹' Y) ↔ IsStrong (merge b k₀) Y := by
  have hX : IsCloneSet b (proj ⁻¹' {none}) :=
    (replace hb k₀ {none}).2 (isCloneSet_singleton _ none)
  constructor
  · intro h
    refine ⟨(replace hb k₀ Y).1 h.1, fun Z hZ hov => h.2 (proj ⁻¹' Z) ((replace hb k₀ Z).2 hZ)
      ((overlap_preimage Y Z).2 hov)⟩
  · intro h
    refine ⟨(replace hb k₀ Y).2 h.1, fun Z' hZ' hov => ?_⟩
    have hal : (proj ⁻¹' {none} : Set (O ⊕ X)) ⊆ proj ⁻¹' Y ∨
        Disjoint (proj ⁻¹' {none} : Set (O ⊕ X)) (proj ⁻¹' Y) := by
      by_cases hn : none ∈ Y
      · exact Or.inl (Set.preimage_mono (Set.singleton_subset_iff.2 hn))
      · exact Or.inr (Set.disjoint_singleton_left.2 hn |>.preimage proj)
    have hYX : proj ⁻¹' Y ≠ (proj ⁻¹' {none} : Set (O ⊕ X)) := fun e =>
      hY (Set.preimage_injective.2 proj_surj e)
    obtain ⟨W, hW, hWal, hWov⟩ := overlap_aligned hX hal hYX hZ' hov
    have hWe : proj ⁻¹' (proj '' W) = W := by
      refine preimage_image ?_
      rcases hWal with hs | hd
      · exact Or.inl fun k => hs (show proj (.inr k : O ⊕ X) ∈ ({none} : Set (Option O)) from rfl)
      · exact Or.inr fun k hk => Set.disjoint_left.1 hd
          (show proj (.inr k : O ⊕ X) ∈ ({none} : Set (Option O)) from rfl) hk
    rw [← hWe] at hW hWov
    exact h.2 _ ((replace hb k₀ _).1 hW) ((overlap_preimage Y _).1 hWov)

end Replace

end CloneSets
