/-
  The strong Pareto condition against Savage's postulates, for members who order the
  consequences alike: *A Table of Conflicts by Level and Exit* (`notes/consistency/table-of-conflicts.md`,
  Section 3.5, "Members who order all consequences alike").

  Setting. Finitely many states `S`, any set `X` of consequences, acts `S → X`. A member
  (`Member`) has weights on the states and utilities of the consequences; its expected utility
  is `EU`. Members are indexed by `ι`, and a list `L` of indices says who is considered and in
  which order. The members of `L` order the consequences alike (`Alike`) if whenever one of
  them puts x strictly below y, all do.

  The lexicographic observer (`LexR L m`) compares two acts by the expected utility of the
  first member of `L`, where that is equal by the second, and so on.

  An observer in the sense of `ParetoActs.lean`, for any states, consequences and members
  (`Observer`): a complete and transitive relation with the consequence of P3 for indifferent
  consequences, Savage's P4 and the strong Pareto condition.

  Results.
  * `lex_observer`: if the members order the consequences alike and their weights are not
    negative, the lexicographic observer is an observer. Further, it satisfies Savage's P2
    (`lex_p2`), P3 for every event that is not null to it (`lex_p3`, with `Null`), Pareto
    indifference (`lex_pareto_indifference`), the weak Pareto condition (`lex_weak_pareto`), P5
    unless the members are indifferent between all consequences (`lex_p5`), and P7 in both
    directions (`lex_p7`), since among the consequences of an act on an event one is best and one
    worst for all members.
  * `no_observer`: two members, an event A that the first finds as likely as its complement
    and the second more likely, an event A′ with the members exchanged, a pair of consequences
    that both order alike and a pair that they order oppositely: no observer. This is the
    proposition of Section 3.5 for any states and consequences; `ParetoActs.no_observer` is an
    instance with four states.
  * `observer_iff_alike`: for two members with such events, neither indifferent between any
    two consequences, and some pair of consequences that both order alike, an observer exists
    exactly when they order all consequences alike.

  That the lexicographic observer fails Savage's P6 where the beliefs differ is in
  `Consistency/DivisibilityFails.lean`. Not here: state spaces that are not finite.
-/

module

public import Mathlib

@[expose] public section

namespace ParetoAlike

variable {S X ι : Type*} [Fintype S] [DecidableEq S]

/-- A member: weights on the states and utilities of the consequences. -/
structure Member (S X : Type*) where
  p : S → ℝ
  u : X → ℝ

/-- Expected utility, up to the factor of the total weight. -/
def EU (m : Member S X) (f : S → X) : ℝ := ∑ s, m.p s * m.u (f s)

/-- The weight of an event. -/
def Member.P (m : Member S X) (E : Finset S) : ℝ := ∑ s ∈ E, m.p s

/-- The constant act. -/
def const (x : X) : S → X := fun _ => x

/-- x on the event E, the act f elsewhere. -/
def mix (x : X) (E : Finset S) (f : S → X) : S → X := fun s => if s ∈ E then x else f s

/-! ### Expected utilities of the acts that occur -/

omit [DecidableEq S] in
theorem EU_const (m : Member S X) (x : X) :
    EU m (const x) = m.P Finset.univ * m.u x := by
  simp [EU, const, Member.P, Finset.sum_mul]

theorem EU_mix_sub (m : Member S X) (x y : X) (E : Finset S) (f : S → X) :
    EU m (mix x E f) - EU m (mix y E f) = m.P E * (m.u x - m.u y) := by
  unfold EU Member.P
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (· ∈ E)]
  have h1 : ∑ s ∈ Finset.univ.filter (· ∈ E),
      (m.p s * m.u (mix x E f s) - m.p s * m.u (mix y E f s)) =
      ∑ s ∈ E, m.p s * (m.u x - m.u y) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp [mix, hs, mul_sub]
  have h2 : ∑ s ∈ Finset.univ.filter (fun s => ¬ s ∈ E),
      (m.p s * m.u (mix x E f s) - m.p s * m.u (mix y E f s)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have : s ∉ E := (Finset.mem_filter.mp hs).2
    simp [mix, this]
  rw [h1, h2, add_zero]

theorem EU_mix_const (m : Member S X) (x y : X) (E : Finset S) :
    EU m (mix x E (const y)) = m.P E * (m.u x - m.u y) + m.P Finset.univ * m.u y := by
  have h := EU_mix_sub m x y E (const y)
  have e : mix y E (const y) = (const y : S → X) := by
    funext s; simp [mix, const]
  rw [e, EU_const] at h
  linarith

theorem EU_bets_sub (m : Member S X) (x y : X) (E F : Finset S) :
    EU m (mix x E (const y)) - EU m (mix x F (const y)) =
      (m.P E - m.P F) * (m.u x - m.u y) := by
  rw [EU_mix_const, EU_mix_const]; ring

omit [DecidableEq S] in
theorem EU_const_sub (m : Member S X) (x y : X) :
    EU m (const x) - EU m (const y) = m.P Finset.univ * (m.u x - m.u y) := by
  rw [EU_const, EU_const]; ring

theorem P_compl (m : Member S X) (E : Finset S) : m.P E + m.P Eᶜ = m.P Finset.univ := by
  unfold Member.P
  rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]

omit [Fintype S] [DecidableEq S] in
theorem P_nonneg {m : Member S X} (h : ∀ s, 0 ≤ m.p s) (E : Finset S) : 0 ≤ m.P E :=
  Finset.sum_nonneg fun s _ => h s

omit [DecidableEq S] in
theorem P_le_univ {m : Member S X} (h : ∀ s, 0 ≤ m.p s) (E : Finset S) :
    m.P E ≤ m.P Finset.univ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun s _ _ => h s

/-! ### The lexicographic comparison -/

/-- A list of differences is lexicographically non-negative: the first that is not zero is
positive, or all are zero. -/
def LexNonneg : List ι → (ι → ℝ) → Prop
  | [], _ => True
  | i :: L, d => 0 < d i ∨ (d i = 0 ∧ LexNonneg L d)

theorem lex_total (L : List ι) (d : ι → ℝ) : LexNonneg L d ∨ LexNonneg L (fun i => - d i) := by
  induction L with
  | nil => exact Or.inl trivial
  | cons i L ih =>
    rcases lt_trichotomy (d i) 0 with h | h | h
    · exact Or.inr (Or.inl (by linarith))
    · rcases ih with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨by simp [h], h'⟩)
    · exact Or.inl (Or.inl h)

theorem lex_add (L : List ι) (d e : ι → ℝ) (hd : LexNonneg L d) (he : LexNonneg L e) :
    LexNonneg L (fun i => d i + e i) := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    rcases hd with hd | ⟨hd, hd'⟩
    · rcases he with he | ⟨he, _⟩
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · rcases he with he | ⟨he, he'⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, ih hd' he'⟩

theorem lex_congr (L : List ι) (d e : ι → ℝ) (h : ∀ i ∈ L, d i = e i) :
    LexNonneg L d ↔ LexNonneg L e := by
  induction L with
  | nil => exact Iff.rfl
  | cons i L ih =>
    have hi := h i (by simp)
    have := ih fun j hj => h j (by simp [hj])
    simp only [LexNonneg, hi, this]

theorem lex_of_nonneg (L : List ι) (d : ι → ℝ) (h : ∀ i ∈ L, 0 ≤ d i) : LexNonneg L d := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    rcases (h i (by simp)).lt_or_eq with hi | hi
    · exact Or.inl hi
    · exact Or.inr ⟨hi.symm, ih fun j hj => h j (by simp [hj])⟩

theorem lex_neg_iff_zero (L : List ι) (d : ι → ℝ) (h : ∀ i ∈ L, 0 ≤ d i) :
    LexNonneg L (fun i => - d i) ↔ ∀ i ∈ L, d i = 0 := by
  induction L with
  | nil => simp [LexNonneg]
  | cons i L ih =>
    have hi := h i (by simp)
    have := ih fun j hj => h j (by simp [hj])
    simp only [LexNonneg, this, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro (h' | ⟨h', h''⟩)
      · linarith
      · exact ⟨by linarith, h''⟩
    · rintro ⟨h', h''⟩
      exact Or.inr ⟨by linarith, h''⟩

/-- Multiplying every difference by a positive factor changes nothing. -/
theorem lex_scale (L : List ι) (c d : ι → ℝ) (hc : ∀ i ∈ L, 0 < c i) :
    LexNonneg L (fun i => d i * c i) ↔ LexNonneg L d := by
  induction L with
  | nil => exact Iff.rfl
  | cons i L ih =>
    have hi := hc i (by simp)
    have := ih fun j hj => hc j (by simp [hj])
    simp only [LexNonneg, this]
    have h1 : 0 < d i * c i ↔ 0 < d i := by
      constructor
      · intro h; exact (pos_iff_pos_of_mul_pos h).mpr hi
      · intro h; exact mul_pos h hi
    have h2 : d i * c i = 0 ↔ d i = 0 := by
      simp [hi.ne']
    rw [h1, h2]

/-! ### Observers -/

/-- The lexicographic observer: f is at least as good as g. -/
def LexR (L : List ι) (m : ι → Member S X) (f g : S → X) : Prop :=
  LexNonneg L (fun i => EU (m i) f - EU (m i) g)

/-- The members of `L` order the consequences alike. -/
def Alike (L : List ι) (m : ι → Member S X) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, ∀ x y, (m i).u x < (m i).u y → (m j).u x < (m j).u y

/-- An observer's relation on the acts, as in `ParetoActs.lean`: complete, transitive, with
the consequence of P3 for indifferent consequences, P4 and the strong Pareto condition for
the members of `L`. -/
structure Observer (L : List ι) (m : ι → Member S X) (R : (S → X) → (S → X) → Prop) :
    Prop where
  total : ∀ f g, R f g ∨ R g f
  trans : ∀ f g h, R f g → R g h → R f h
  p3 : ∀ (x y : X) (E : Finset S) (f : S → X), R (const x) (const y) → R (const y) (const x) →
    R (mix x E f) (mix y E f)
  p4 : ∀ (x y x' y' : X) (E F : Finset S), ¬ R (const y) (const x) → ¬ R (const y') (const x') →
    (R (mix x E (const y)) (mix x F (const y)) ↔ R (mix x' E (const y')) (mix x' F (const y')))
  pareto : ∀ f g, (∀ i ∈ L, EU (m i) g ≤ EU (m i) f) → (∃ i ∈ L, EU (m i) g < EU (m i) f) →
    R f g ∧ ¬ R g f

/-- An event is null to a relation if acts that agree outside it are never told apart. -/
def Null (R : (S → X) → (S → X) → Prop) (E : Finset S) : Prop :=
  ∀ f g : S → X, (∀ s, s ∉ E → f s = g s) → R f g

omit [DecidableEq S] in
theorem lexR_total (L : List ι) (m : ι → Member S X) (f g : S → X) :
    LexR L m f g ∨ LexR L m g f := by
  rcases lex_total L (fun i => EU (m i) f - EU (m i) g) with h | h
  · exact Or.inl h
  · exact Or.inr ((lex_congr L _ _ fun i _ => by ring).mp h)

omit [DecidableEq S] in
theorem lexR_trans (L : List ι) (m : ι → Member S X) (f g h : S → X)
    (h1 : LexR L m f g) (h2 : LexR L m g h) : LexR L m f h :=
  (lex_congr L _ _ fun i _ => by ring).mp (lex_add L _ _ h1 h2)

omit [DecidableEq S] in
/-- The strong Pareto condition. -/
theorem lex_pareto (L : List ι) (m : ι → Member S X) (f g : S → X)
    (h : ∀ i ∈ L, EU (m i) g ≤ EU (m i) f) (hs : ∃ i ∈ L, EU (m i) g < EU (m i) f) :
    LexR L m f g ∧ ¬ LexR L m g f := by
  refine ⟨lex_of_nonneg L _ fun i hi => sub_nonneg.mpr (h i hi), fun hgf => ?_⟩
  obtain ⟨i, hi, hlt⟩ := hs
  have := (lex_neg_iff_zero L (fun i => EU (m i) f - EU (m i) g)
    fun i hi => sub_nonneg.mpr (h i hi)).mp
    ((lex_congr L _ _ fun i _ => by ring).mp hgf) i hi
  linarith

omit [DecidableEq S] in
/-- Pareto indifference. -/
theorem lex_pareto_indifference (L : List ι) (m : ι → Member S X) (f g : S → X)
    (h : ∀ i ∈ L, EU (m i) f = EU (m i) g) : LexR L m f g :=
  lex_of_nonneg L _ fun i hi => (sub_nonneg.mpr (h i hi).ge)

omit [DecidableEq S] in
/-- **P2.** If f and g agree outside E, and f′, g′ agree outside E and are f, g on E, the
lexicographic observer compares f′ with g′ as f with g. -/
theorem lex_p2 (L : List ι) (m : ι → Member S X) (E : Finset S) (f g f' g' : S → X)
    (hE : ∀ s ∈ E, f s = f' s ∧ g s = g' s) (hc : ∀ s, s ∉ E → f s = g s ∧ f' s = g' s) :
    LexR L m f g ↔ LexR L m f' g' := by
  refine lex_congr L _ _ fun i _ => ?_
  unfold EU
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ E
  · rw [(hE s hs).1, (hE s hs).2]
  · rw [(hc s hs).1, (hc s hs).2]; ring

omit [Fintype S] [DecidableEq S] in
/-- Where the members order x and y alike, they all put x below y, or all are indifferent, or
all put x above y. -/
theorem alike_cases {L : List ι} {m : ι → Member S X} (h : Alike L m) (x y : X) :
    (∀ i ∈ L, (m i).u x < (m i).u y) ∨ (∀ i ∈ L, (m i).u x = (m i).u y) ∨
      (∀ i ∈ L, (m i).u y < (m i).u x) := by
  by_cases h1 : ∃ i ∈ L, (m i).u x < (m i).u y
  · obtain ⟨i, hi, hlt⟩ := h1
    exact Or.inl fun j hj => h i hi j hj x y hlt
  by_cases h2 : ∃ i ∈ L, (m i).u y < (m i).u x
  · obtain ⟨i, hi, hlt⟩ := h2
    exact Or.inr (Or.inr fun j hj => h i hi j hj y x hlt)
  · push Not at h1 h2
    exact Or.inr (Or.inl fun i hi => le_antisymm (h2 i hi) (h1 i hi))

omit [DecidableEq S] in
/-- If the lexicographic observer finds x strictly better than y, every member does. -/
theorem strict_of_lex_strict {L : List ι} {m : ι → Member S X} (h : Alike L m)
    (hp : ∀ i ∈ L, ∀ s, 0 ≤ (m i).p s) {x y : X}
    (hxy : ¬ LexR L m (const y : S → X) (const x)) : ∀ i ∈ L, (m i).u y < (m i).u x := by
  rcases alike_cases h x y with h1 | h1 | h1
  · exact absurd (lex_of_nonneg L _ fun i hi => by
      rw [EU_const_sub]
      exact mul_nonneg (P_nonneg (hp i hi) _) (sub_nonneg.mpr (h1 i hi).le)) hxy
  · exact absurd (lex_of_nonneg L _ fun i hi => by
      rw [EU_const_sub, h1 i hi]; simp) hxy
  · exact h1

/-- **P4.** Which of two events the lexicographic observer would sooner bet on does not depend
on the prizes. -/
theorem lex_p4 {L : List ι} {m : ι → Member S X} (h : Alike L m)
    (hp : ∀ i ∈ L, ∀ s, 0 ≤ (m i).p s) (x y x' y' : X) (E F : Finset S)
    (hxy : ¬ LexR L m (const y : S → X) (const x))
    (hxy' : ¬ LexR L m (const y' : S → X) (const x')) :
    (LexR L m (mix x E (const y)) (mix x F (const y)) ↔
      LexR L m (mix x' E (const y')) (mix x' F (const y'))) := by
  have key : ∀ x y : X, ¬ LexR L m (const y : S → X) (const x) →
      (LexR L m (mix x E (const y)) (mix x F (const y)) ↔
        LexNonneg L (fun i => (m i).P E - (m i).P F)) := by
    intro x y hxy
    have hs := strict_of_lex_strict h hp hxy
    unfold LexR
    rw [lex_congr L _ (fun i => ((m i).P E - (m i).P F) * ((m i).u x - (m i).u y))
      fun i _ => EU_bets_sub (m i) x y E F]
    exact lex_scale L (fun i => (m i).u x - (m i).u y) _ fun i hi => sub_pos.mpr (hs i hi)
  rw [key x y hxy, key x' y' hxy']

/-- **P3.** On an event that is not null to the lexicographic observer, replacing x by y
compares as x and y do. -/
theorem lex_p3 {L : List ι} {m : ι → Member S X} (h : Alike L m)
    (hp : ∀ i ∈ L, ∀ s, 0 ≤ (m i).p s) (x y : X) (E : Finset S) (f : S → X)
    (hE : ¬ Null (LexR L m) E) :
    LexR L m (mix x E f) (mix y E f) ↔ LexR L m (const x : S → X) (const y) := by
  -- some member gives E positive weight
  have hpos : ∃ i ∈ L, 0 < (m i).P E := by
    by_contra hno
    push Not at hno
    refine hE fun f g hfg => lex_of_nonneg L _ fun i hi => ?_
    have hz : ∀ s ∈ E, (m i).p s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hp i hi s).mp
        (le_antisymm (hno i hi) (P_nonneg (hp i hi) E))
    have : EU (m i) f = EU (m i) g := by
      unfold EU
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ E
      · rw [hz s hs]; ring
      · rw [hfg s hs]
    rw [this, sub_self]
  have e1 : LexR L m (mix x E f) (mix y E f) ↔
      LexNonneg L (fun i => (m i).P E * ((m i).u x - (m i).u y)) :=
    lex_congr L _ _ fun i _ => EU_mix_sub (m i) x y E f
  have e2 : LexR L m (const x : S → X) (const y) ↔
      LexNonneg L (fun i => (m i).P Finset.univ * ((m i).u x - (m i).u y)) :=
    lex_congr L _ _ fun i _ => EU_const_sub (m i) x y
  rw [e1, e2]
  rcases alike_cases h x y with h1 | h1 | h1
  · -- all put x below y: neither holds
    obtain ⟨i, hi, hi'⟩ := hpos
    have n1 : ¬ LexNonneg L (fun i => (m i).P E * ((m i).u x - (m i).u y)) := by
      intro hn
      have := (lex_neg_iff_zero L (fun i => (m i).P E * ((m i).u y - (m i).u x))
        fun j hj => mul_nonneg (P_nonneg (hp j hj) _) (sub_nonneg.mpr (h1 j hj).le)).mp
        ((lex_congr L _ _ fun i _ => by ring).mp hn) i hi
      have := mul_pos hi' (sub_pos.mpr (h1 i hi))
      linarith
    have n2 : ¬ LexNonneg L (fun i => (m i).P Finset.univ * ((m i).u x - (m i).u y)) := by
      intro hn
      have := (lex_neg_iff_zero L (fun i => (m i).P Finset.univ * ((m i).u y - (m i).u x))
        fun j hj => mul_nonneg (P_nonneg (hp j hj) _) (sub_nonneg.mpr (h1 j hj).le)).mp
        ((lex_congr L _ _ fun i _ => by ring).mp hn) i hi
      have := mul_pos (lt_of_lt_of_le hi' (P_le_univ (hp i hi) E)) (sub_pos.mpr (h1 i hi))
      linarith
    exact iff_of_false n1 n2
  · exact iff_of_true (lex_of_nonneg L _ fun i hi => by rw [h1 i hi]; simp)
      (lex_of_nonneg L _ fun i hi => by rw [h1 i hi]; simp)
  · exact iff_of_true
      (lex_of_nonneg L _ fun i hi =>
        mul_nonneg (P_nonneg (hp i hi) _) (sub_nonneg.mpr (h1 i hi).le))
      (lex_of_nonneg L _ fun i hi =>
        mul_nonneg (P_nonneg (hp i hi) _) (sub_nonneg.mpr (h1 i hi).le))

/-- **Tastes alike: the lexicographic observer.** If the members order the consequences alike
and no weight is negative, the relation that follows the first member, then the second, and so
on, is complete and transitive and satisfies P4, the consequence of P3 for indifferent
consequences and the strong Pareto condition. -/
theorem lex_observer {L : List ι} {m : ι → Member S X} (h : Alike L m)
    (hp : ∀ i ∈ L, ∀ s, 0 ≤ (m i).p s) : Observer L m (LexR L m) where
  total := lexR_total L m
  trans := lexR_trans L m
  p3 := by
    intro x y E f hxy hyx
    refine (lex_congr L _ _ fun i _ => EU_mix_sub (m i) x y E f).mpr ?_
    rcases alike_cases h x y with h1 | h1 | h1
    · -- all put x below y, so every member's total weight is zero where it matters
      have hz := (lex_neg_iff_zero L (fun i => (m i).P Finset.univ * ((m i).u y - (m i).u x))
        fun j hj => mul_nonneg (P_nonneg (hp j hj) _) (sub_nonneg.mpr (h1 j hj).le)).mp
        ((lex_congr L _ _ fun i _ => by rw [EU_const_sub]; ring).mp hxy)
      refine lex_of_nonneg L _ fun i hi => ?_
      have hu : (m i).P Finset.univ = 0 := by
        rcases mul_eq_zero.mp (hz i hi) with h0 | h0
        · exact h0
        · have := h1 i hi; linarith
      have hE : (m i).P E = 0 :=
        le_antisymm (hu ▸ P_le_univ (hp i hi) E) (P_nonneg (hp i hi) E)
      rw [hE, zero_mul]
    · exact lex_of_nonneg L _ fun i hi => by rw [h1 i hi]; simp
    · exact lex_of_nonneg L _ fun i hi =>
        mul_nonneg (P_nonneg (hp i hi) _) (sub_nonneg.mpr (h1 i hi).le)
  p4 := fun x y x' y' E F hxy hxy' => lex_p4 h hp x y x' y' E F hxy hxy'
  pareto := lex_pareto L m

/-! ### P5, P7 and the weak Pareto condition -/

omit [DecidableEq S] in
/-- The weak Pareto condition. -/
theorem lex_weak_pareto {L : List ι} (hL : L ≠ []) (m : ι → Member S X) (f g : S → X)
    (h : ∀ i ∈ L, EU (m i) g < EU (m i) f) : LexR L m f g ∧ ¬ LexR L m g f :=
  lex_pareto L m f g (fun i hi => (h i hi).le)
    ⟨L.head hL, List.head_mem hL, h _ (List.head_mem hL)⟩

omit [DecidableEq S] in
/-- **P5.** Unless the members are indifferent between all consequences, the lexicographic observer
prefers some consequence to another. -/
theorem lex_p5 {L : List ι} {m : ι → Member S X} (h : Alike L m)
    (hp : ∀ i ∈ L, ∀ s, 0 ≤ (m i).p s) {i : ι} (hi : i ∈ L) (hT : 0 < (m i).P Finset.univ)
    {x y : X} (hxy : (m i).u y < (m i).u x) :
    LexR L m (const x : S → X) (const y) ∧ ¬ LexR L m (const y : S → X) (const x) := by
  have hd : ∀ j, EU (m j) (const x : S → X) - EU (m j) (const y) =
      (m j).P Finset.univ * ((m j).u x - (m j).u y) := fun j => EU_const_sub (m j) x y
  refine lex_pareto L m _ _ (fun j hj => ?_) ⟨i, hi, ?_⟩
  · have := mul_nonneg (P_nonneg (hp j hj) Finset.univ) (sub_nonneg.mpr (h i hi j hj y x hxy).le)
    linarith [hd j]
  · have := mul_pos hT (sub_pos.mpr hxy)
    linarith [hd i]

/-- The act g on the event E, the act h elsewhere. -/
def on (g : S → X) (E : Finset S) (h : S → X) : S → X := fun s => if s ∈ E then g s else h s

/-- If all members find the consequence x at least as good as everything g gives on E, each finds x
on E at least as good as g on E. -/
theorem EU_on_le {m : Member S X} (hp : ∀ s, 0 ≤ m.p s) {g : S → X} {E : Finset S} {x : X}
    (hx : ∀ s ∈ E, m.u (g s) ≤ m.u x) (h : S → X) : EU m (on g E h) ≤ EU m (mix x E h) := by
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hp s)
  unfold on mix
  split_ifs with hs
  · exact hx s hs
  · exact le_rfl

/-- The same downwards. -/
theorem EU_le_on {m : Member S X} (hp : ∀ s, 0 ≤ m.p s) {g : S → X} {E : Finset S} {x : X}
    (hx : ∀ s ∈ E, m.u x ≤ m.u (g s)) (h : S → X) : EU m (mix x E h) ≤ EU m (on g E h) := by
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hp s)
  unfold on mix
  split_ifs with hs
  · exact hx s hs
  · exact le_rfl

omit [Fintype S] [DecidableEq S] in
/-- Among the consequences of g on E one is best for all members who order the consequences alike. -/
theorem exists_best {L : List ι} {m : ι → Member S X} (h : Alike L m) (g : S → X) {E : Finset S}
    (hE : E.Nonempty) : ∃ s ∈ E, ∀ i ∈ L, ∀ t ∈ E, (m i).u (g t) ≤ (m i).u (g s) := by
  rcases L with _ | ⟨i, L⟩
  · obtain ⟨s, hs⟩ := hE
    exact ⟨s, hs, by simp⟩
  · obtain ⟨s, hs, hmax⟩ := E.exists_max_image (fun s => (m i).u (g s)) hE
    refine ⟨s, hs, fun j hj t ht => ?_⟩
    by_contra hlt
    exact absurd (hmax t ht) (not_le.2 (h j hj i (by simp) _ _ (not_le.1 hlt)))

omit [Fintype S] [DecidableEq S] in
/-- And one is worst for all. -/
theorem exists_worst {L : List ι} {m : ι → Member S X} (h : Alike L m) (g : S → X) {E : Finset S}
    (hE : E.Nonempty) : ∃ s ∈ E, ∀ i ∈ L, ∀ t ∈ E, (m i).u (g s) ≤ (m i).u (g t) := by
  rcases L with _ | ⟨i, L⟩
  · obtain ⟨s, hs⟩ := hE
    exact ⟨s, hs, by simp⟩
  · obtain ⟨s, hs, hmin⟩ := E.exists_min_image (fun s => (m i).u (g s)) hE
    refine ⟨s, hs, fun j hj t ht => ?_⟩
    by_contra hlt
    exact absurd (hmin t ht) (not_le.2 (h j hj i (by simp) _ _ (not_le.1 hlt)))

/-- **P7.** If f is, given E, at least as good as every consequence that g takes on E, it is at least as
good as g given E; and in the same way downwards. By P2 the act h outside E does not matter. -/
theorem lex_p7 {L : List ι} {m : ι → Member S X} (h : Alike L m)
    (hp : ∀ i ∈ L, ∀ s, 0 ≤ (m i).p s) (f g k : S → X) (E : Finset S) :
    ((∀ s ∈ E, LexR L m (on f E k) (mix (g s) E k)) → LexR L m (on f E k) (on g E k)) ∧
      ((∀ s ∈ E, LexR L m (mix (g s) E k) (on f E k)) → LexR L m (on g E k) (on f E k)) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have e : on f ∅ k = on g ∅ k := by funext s; simp [on]
    rw [e]
    have := lex_pareto_indifference L m (on g ∅ k) (on g ∅ k) fun _ _ => rfl
    exact ⟨fun _ => this, fun _ => this⟩
  · constructor
    · intro hf
      obtain ⟨s, hs, hb⟩ := exists_best h g hE
      exact lexR_trans L m _ _ _ (hf s hs)
        (lex_of_nonneg L _ fun i hi => sub_nonneg.2 (EU_on_le (hp i hi) (hb i hi) k))
    · intro hf
      obtain ⟨s, hs, hb⟩ := exists_worst h g hE
      exact lexR_trans L m _ _ _
        (lex_of_nonneg L _ fun i hi => sub_nonneg.2 (EU_le_on (hp i hi) (hb i hi) k)) (hf s hs)

/-! ### A pair ordered oppositely -/

/-- **No observer.** Two members i and j with weights that are not negative; an event A that i
finds as likely as its complement and j finds more likely, and an event A′ that j finds as
likely as its complement and i more likely; consequences x, y with x better for both, and
b, c with b better for i and c better for j. Then no relation is an observer. -/
theorem no_observer {m : ι → Member S X} {i j : ι} {R : (S → X) → (S → X) → Prop}
    (h : Observer [i, j] m R)
    (hpi : ∀ s, 0 ≤ (m i).p s) (hpj : ∀ s, 0 ≤ (m j).p s) (A A' : Finset S)
    (hA : (m i).P A = (m i).P Aᶜ) (hA2 : (m j).P Aᶜ < (m j).P A)
    (hA' : (m j).P A' = (m j).P A'ᶜ) (hA'2 : (m i).P A'ᶜ < (m i).P A')
    (x y b c : X) (hxi : (m i).u y < (m i).u x) (hxj : (m j).u y < (m j).u x)
    (hbi : (m i).u c < (m i).u b) (hbj : (m j).u b < (m j).u c) : False := by
  -- the total weights are positive
  have hTi : 0 < (m i).P Finset.univ := by
    have := P_compl (m i) A'; have := P_nonneg hpi A'ᶜ; linarith
  have hTj : 0 < (m j).P Finset.univ := by
    have := P_compl (m j) A; have := P_nonneg hpj Aᶜ; linarith
  -- a helper for the Pareto condition on two members
  have par : ∀ f g, EU (m i) g ≤ EU (m i) f → EU (m j) g ≤ EU (m j) f →
      (EU (m i) g < EU (m i) f ∨ EU (m j) g < EU (m j) f) → R f g ∧ ¬ R g f := by
    intro f g h1 h2 h3
    refine h.pareto f g (by simp [h1, h2]) ?_
    rcases h3 with h3 | h3
    · exact ⟨i, by simp, h3⟩
    · exact ⟨j, by simp, h3⟩
  -- the comparisons fixed by the Pareto condition
  have xy := par (const x) (const y)
    (by have := EU_const_sub (m i) (S := S) x y; nlinarith)
    (by have := EU_const_sub (m j) (S := S) x y; nlinarith)
    (Or.inl (by have := EU_const_sub (m i) (S := S) x y; nlinarith))
  have hxA := par (mix x A (const y)) (mix x Aᶜ (const y))
    (by have := EU_bets_sub (m i) x y A Aᶜ; rw [hA, sub_self, zero_mul] at this; linarith)
    (by have := EU_bets_sub (m j) x y A Aᶜ; nlinarith)
    (Or.inr (by have := EU_bets_sub (m j) x y A Aᶜ; nlinarith))
  have hbc := par (mix b Aᶜ (const c)) (mix b A (const c))
    (by have := EU_bets_sub (m i) b c Aᶜ A; rw [hA, sub_self, zero_mul] at this; linarith)
    (by have := EU_bets_sub (m j) b c Aᶜ A; nlinarith)
    (Or.inr (by have := EU_bets_sub (m j) b c Aᶜ A; nlinarith))
  have hxA' := par (mix x A' (const y)) (mix x A'ᶜ (const y))
    (by have := EU_bets_sub (m i) x y A' A'ᶜ; nlinarith)
    (by have := EU_bets_sub (m j) x y A' A'ᶜ; rw [hA', sub_self, zero_mul] at this; linarith)
    (Or.inl (by have := EU_bets_sub (m i) x y A' A'ᶜ; nlinarith))
  have hbc' := par (mix b A' (const c)) (mix b A'ᶜ (const c))
    (by have := EU_bets_sub (m i) b c A' A'ᶜ; nlinarith)
    (by have := EU_bets_sub (m j) b c A' A'ᶜ; rw [hA', sub_self, zero_mul] at this; linarith)
    (Or.inl (by have := EU_bets_sub (m i) b c A' A'ᶜ; nlinarith))
  by_cases h1 : R (const c) (const b)
  · by_cases h2 : R (const b) (const c)
    · -- b and c indifferent
      have e1 := h.p3 b c A (const c) h2 h1
      have e2 := h.p3 c b Aᶜ (const c) h1 h2
      have e3 : mix c A (const c) = mix c Aᶜ (const c : S → X) := by
        funext s; simp [mix, const]
      rw [e3] at e1
      exact hbc.2 (h.trans _ _ _ e1 e2)
    · -- c better than b: P4 on A′, with the pair c, b
      have := (h.p4 x y c b A' A'ᶜ xy.2 h2).mp hxA'.1
      have e1 : mix c A' (const b) = mix b A'ᶜ (const c : S → X) := by
        funext s; by_cases hs : s ∈ A' <;> simp [mix, const, hs]
      have e2 : mix c A'ᶜ (const b) = mix b A' (const c : S → X) := by
        funext s; by_cases hs : s ∈ A' <;> simp [mix, const, hs]
      rw [e1, e2] at this
      exact hbc'.2 this
  · -- b better than c: P4 on A
    exact hbc.2 ((h.p4 x y b c A Aᶜ xy.2 h1).mp hxA.1)

/-- **Alike or not.** Two members with such events A and A′, neither indifferent between any
two consequences, and some pair of consequences that both order alike: an observer exists
exactly when they order all consequences alike. -/
theorem observer_iff_alike {m : ι → Member S X} {i j : ι}
    (hpi : ∀ s, 0 ≤ (m i).p s) (hpj : ∀ s, 0 ≤ (m j).p s) (A A' : Finset S)
    (hA : (m i).P A = (m i).P Aᶜ) (hA2 : (m j).P Aᶜ < (m j).P A)
    (hA' : (m j).P A' = (m j).P A'ᶜ) (hA'2 : (m i).P A'ᶜ < (m i).P A')
    (hui : Function.Injective (m i).u) (huj : Function.Injective (m j).u)
    (x y : X) (hxi : (m i).u y < (m i).u x) (hxj : (m j).u y < (m j).u x) :
    (∃ R, Observer [i, j] m R) ↔ Alike [i, j] m := by
  constructor
  · rintro ⟨R, hR⟩
    by_contra hna
    -- a pair that the two order oppositely
    have hopp : ∃ b c, (m i).u c < (m i).u b ∧ (m j).u b < (m j).u c := by
      unfold Alike at hna
      push Not at hna
      obtain ⟨k, hk, l, hl, b, c, hlt, hnl⟩ := hna
      have hne : b ≠ c := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hl
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
      · exact absurd hlt (not_lt.mpr hnl)
      · exact ⟨c, b, hlt, lt_of_le_of_ne hnl fun e => hne (huj e).symm⟩
      · exact ⟨b, c, lt_of_le_of_ne hnl fun e => hne (hui e).symm, hlt⟩
      · exact absurd hlt (not_lt.mpr hnl)
    obtain ⟨b, c, hbi, hbj⟩ := hopp
    exact no_observer hR hpi hpj A A' hA hA2 hA' hA'2 x y b c hxi hxj hbi hbj
  · intro ha
    exact ⟨LexR [i, j] m, lex_observer ha (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact hpi
      · exact hpj)⟩

end ParetoAlike
