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

  Not here: the decomposition tree itself (Chein, Habib and Maurer 1981),
  the rest of Step 3 (b) on overlapping sets and (c), and the order drawn
  along the tree.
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

end Replace

end CloneSets
