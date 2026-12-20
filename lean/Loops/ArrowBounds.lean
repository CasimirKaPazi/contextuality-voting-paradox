module

public import Mathlib
public import Loops.ArrowAlike

@[expose] public section

/-!
# Arrow's scenario as a system of bounds, for any number of voters

Propositions 19 (b) and 20 of *More than Loops* (`notes/loops/more-than-loops.md`, Section 8e). Three alternatives
`0, 1, 2`, the pairs taken round the loop, `i` against `i + 1`, and a finite set of voters. The result on a pair depends
on the set `A` of voters who rank `i` above `i + 1`: `val i A`, one for all voters and minus one for none. The bound of a
profile is that the three values add up to between minus one and one (`Bounds`).

* `Height`: a function `w` on sets of voters with `w ∅ = 0`, `w Aᶜ = 1 - w A`, monotone, and subadditive on disjoint sets.
* `bounds_iff`: **the solutions of the bounds are the functions `2 w - 1` for such a `w`, the same on every pair.**
* `two_voters`: for two voters these are exactly the mixtures of the two dictators (Proposition 20).
* `three_voters`: for three voters they are exactly the mixtures of the three dictators and the rule of ties, which has
  the value 0 on every pair on which the voters disagree (Proposition 20).
* `tie_height`, `tie_not_mixture`: for any number of voters and every set `T` of at least three of them the rule of ties
  among `T` is a solution and no mixture of dictators, so from four voters on there is more than one further solution.
* `third_height`: every way to call one side of each division the larger one, so that a side stays larger when voters join
  it, gives a solution with the heights one third and two thirds. `third_not_mixture`: for four voters, with the majority
  among three of them as the larger side, it is no mixture of rules of ties, dictators included.
* `whole`: a solution with whole values is a dictator, so Arrow's theorem for three alternatives follows.
* `alike_bounds`, `alike_half`, `share_height`: if `w` depends on the number of voters only, then `1 / n ≤ w A ≤ 1 - 1 / n`
  for every set other than none and all, so that the value for all but one is at most `(n - 2) / n`, and this is reached;
  and at least half of the voters have a value of at least 0 (Proposition 19 (b), for every `n`).
-/

namespace ArrowBounds

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The voters who rank `i` above `i + 1`. -/
def side (r : ι → Equiv.Perm (Fin 3)) (i : Fin 3) : Finset ι := {v | r v i < r v (i + 1)}

/-- Values that meet the bounds of all profiles. -/
structure Bounds (val : Fin 3 → Finset ι → ℝ) : Prop where
  all : ∀ i, val i univ = 1
  none : ∀ i, val i ∅ = -1
  le : ∀ r : ι → Equiv.Perm (Fin 3), ∑ i, val i (side r i) ≤ 1
  ge : ∀ r : ι → Equiv.Perm (Fin 3), -1 ≤ ∑ i, val i (side r i)

/-- The heights of sets of voters. -/
structure Height (w : Finset ι → ℝ) : Prop where
  empty : w ∅ = 0
  compl : ∀ A, w Aᶜ = 1 - w A
  mono : ∀ A B, A ⊆ B → w A ≤ w B
  sub : ∀ A B, Disjoint A B → w (A ∪ B) ≤ w A + w B

/-- Three sets are the sides of a profile if every voter is in one of them and none in all three. -/
theorem exists_profile (A : Fin 3 → Finset ι) (h1 : ∀ v, ∃ i, v ∈ A i) (h2 : ∀ v, ∃ i, v ∉ A i) :
    ∃ r : ι → Equiv.Perm (Fin 3), ∀ i, side r i = A i := by
  have key : ∀ v, ∃ σ : Equiv.Perm (Fin 3), ∀ i, decide (σ i < σ (i + 1)) = decide (v ∈ A i) := fun v => by
    refine ArrowAlike.exists_ranking (fun i => decide (v ∈ A i)) ?_
    rintro ⟨a, b⟩
    obtain ⟨i, hi⟩ := h1 v
    obtain ⟨j, hj⟩ := h2 v
    have e : ∀ i j : Fin 3, decide (v ∈ A i) = decide (v ∈ A j) := by
      have c : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      intro i j
      rcases c i with rfl | rfl | rfl <;> rcases c j with rfl | rfl | rfl <;> simp_all
    have := e i j
    simp [hi, hj] at this
  choose r hr using key
  refine ⟨r, fun i => ?_⟩
  ext v
  simpa [side] using hr v i

omit [DecidableEq ι] in
/-- In a profile every voter is on some side and no voter on all. -/
lemma side_cover (r : ι → Equiv.Perm (Fin 3)) (v : ι) : (∃ i, v ∈ side r i) ∧ ∃ i, v ∉ side r i := by
  have : ∀ σ : Equiv.Perm (Fin 3), (∃ i, σ i < σ (i + 1)) ∧ ∃ i, ¬ σ i < σ (i + 1) := by decide
  simpa [side] using this (r v)

/-! ### The bounds and the heights -/

lemma three {val : Fin 3 → Finset ι → ℝ} (h : Bounds val) (A : Fin 3 → Finset ι) (h1 : ∀ v, ∃ i, v ∈ A i)
    (h2 : ∀ v, ∃ i, v ∉ A i) : -1 ≤ ∑ i, val i (A i) ∧ ∑ i, val i (A i) ≤ 1 := by
  obtain ⟨r, hr⟩ := exists_profile A h1 h2
  have a := h.ge r
  have b := h.le r
  simp only [hr] at a b
  exact ⟨a, b⟩

/-- The sum over the pairs, started at `i`. -/
lemma sum_from (i : Fin 3) (f : Fin 3 → ℝ) : ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

lemma ne_from : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide

/-- If all agree on one pair, disjoint sets on the two others have values that add up to at most 0. -/
lemma disj_le {val : Fin 3 → Finset ι → ℝ} (h : Bounds val) (i : Fin 3) {A B : Finset ι} (hAB : Disjoint A B) :
    val i A + val (i + 1) B ≤ 0 := by
  obtain ⟨n1, n2, n3⟩ := ne_from i
  have := (three h (fun j => if j = i then A else if j = i + 1 then B else univ)
    (fun v => ⟨i + 2, by simp [n2, n3]⟩) (fun v => by
      by_cases hv : v ∈ A
      · exact ⟨i + 1, by simpa [n1] using disjoint_left.1 hAB hv⟩
      · exact ⟨i, by simpa using hv⟩)).2
  rw [sum_from i] at this
  simp only [ite_true, n1, n2, n3, ite_false, h.all] at this
  linarith

lemma cover_ge {val : Fin 3 → Finset ι → ℝ} (h : Bounds val) (i : Fin 3) {A B : Finset ι} (hAB : ∀ v, v ∈ A ∨ v ∈ B) :
    0 ≤ val i A + val (i + 1) B := by
  obtain ⟨n1, n2, n3⟩ := ne_from i
  have := (three h (fun j => if j = i then A else if j = i + 1 then B else ∅)
    (fun v => by
      rcases hAB v with hv | hv
      · exact ⟨i, by simpa using hv⟩
      · exact ⟨i + 1, by simpa [n1] using hv⟩) (fun v => ⟨i + 2, by simp [n2, n3]⟩)).1
  rw [sum_from i] at this
  simp only [ite_true, n1, n2, n3, ite_false, h.none] at this
  linarith

lemma turn {val : Fin 3 → Finset ι → ℝ} (h : Bounds val) (i : Fin 3) (A : Finset ι) : val (i + 1) Aᶜ = -val i A := by
  have a := disj_le h i (disjoint_compl_right (a := A))
  have b := cover_ge h i (A := A) (B := Aᶜ) fun v => by simpa using em (v ∈ A)
  linarith

/-- The value is the same on every pair, and turns its sign with the side. -/
lemma same {val : Fin 3 → Finset ι → ℝ} (h : Bounds val) (i : Fin 3) (A : Finset ι) :
    val i A = val 0 A ∧ val i Aᶜ = -val i A := by
  have two : ∀ i A, val (i + 1 + 1) A = val i A := fun i A => by
    have a := turn h (i + 1) Aᶜ
    rw [compl_compl, turn h i A, neg_neg] at a
    exact a
  have e2 : ∀ A, val 2 A = val 0 A := fun A => two 0 A
  have e1 : ∀ A, val 1 A = val 0 A := fun A => by
    have : val 1 A = val 2 A := (two 2 A)
    rw [this, e2]
  have e : ∀ i A, val i A = val 0 A := fun i A => by
    have c : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases c i with rfl | rfl | rfl
    exacts [rfl, e1 A, e2 A]
  refine ⟨e i A, ?_⟩
  have := turn h 0 A
  rw [e i Aᶜ, e i A, ← this]
  exact (e1 Aᶜ).symm

/-- Three sets that cover all voters have heights that add up to at least 1. -/
lemma Height.cover {w : Finset ι → ℝ} (h : Height w) (A B C : Finset ι) (hc : A ∪ B ∪ C = univ) :
    1 ≤ w A + w B + w C := by
  have u : w univ = 1 := by have := h.compl ∅; rw [compl_empty, h.empty] at this; linarith
  have a := h.sub A (B \ A) disjoint_sdiff
  have b := h.sub (A ∪ B) (C \ (A ∪ B)) disjoint_sdiff
  rw [union_sdiff_self_eq_union] at a b
  rw [hc, u] at b
  have c := h.mono _ _ (sdiff_subset : B \ A ⊆ B)
  have d := h.mono _ _ (sdiff_subset : C \ (A ∪ B) ⊆ C)
  linarith

/-- **The solutions of the bounds**, for any finite set of voters. -/
theorem bounds_iff (val : Fin 3 → Finset ι → ℝ) :
    Bounds val ↔ ∃ w, Height w ∧ ∀ i A, val i A = 2 * w A - 1 := by
  constructor
  · intro h
    refine ⟨fun A => (1 + val 0 A) / 2, ⟨?_, fun A => ?_, fun A B hAB => ?_, fun A B hAB => ?_⟩, fun i A => ?_⟩
    · simp [h.none]
    · rw [(same h 0 A).2]; ring
    · have a := disj_le h 0 (A := A) (B := Bᶜ) (disjoint_compl_right_iff.2 hAB)
      rw [(same h (0 + 1) Bᶜ).1, (same h 0 B).2] at a
      linarith
    · -- the three sets A, B and the rest are a partition of the voters
      have a := (three h ![A, B, (A ∪ B)ᶜ] (fun v => by
          by_cases h1 : v ∈ A
          · exact ⟨0, h1⟩
          by_cases h2 : v ∈ B
          · exact ⟨1, h2⟩
          · exact ⟨2, by simp [h1, h2]⟩) (fun v => by
          by_cases h1 : v ∈ A
          · exact ⟨1, disjoint_left.1 hAB h1⟩
          · exact ⟨0, h1⟩)).1
      rw [Fin.sum_univ_three] at a
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a
      rw [(same h 1 B).1, (same h 2 _).2, (same h 2 _).1] at a
      linarith
    · rw [(same h i A).1]; ring
  · rintro ⟨w, h, hv⟩
    have u : w univ = 1 := by have := h.compl ∅; rw [compl_empty, h.empty] at this; linarith
    refine ⟨fun i => by rw [hv, u]; norm_num, fun i => by rw [hv, h.empty]; norm_num, fun r => ?_, fun r => ?_⟩ <;>
      rw [Fin.sum_univ_three, hv, hv, hv]
    · have := h.cover (side r 0)ᶜ (side r 1)ᶜ (side r 2)ᶜ (by
        ext v
        obtain ⟨i, hi⟩ := (side_cover r v).2
        have c : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases c i with rfl | rfl | rfl <;> simp [hi])
      rw [h.compl, h.compl, h.compl] at this
      linarith
    · have := h.cover (side r 0) (side r 1) (side r 2) (by
        ext v
        obtain ⟨i, hi⟩ := (side_cover r v).1
        have c : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases c i with rfl | rfl | rfl <;> simp [hi])
      linarith

/-! ### Rules of ties, dictators and mixtures -/

/-- The rule of ties among the voters of `T`: 1 if all of them are in `A`, 0 if none is, and one half otherwise. For one
voter it is the dictator. -/
noncomputable def tie (T A : Finset ι) : ℝ := if T ⊆ A then 1 else if Disjoint T A then 0 else 1 / 2

theorem tie_height {T : Finset ι} (hT : T.Nonempty) : Height (tie T) := by
  have no : ∀ A, T ⊆ A → ¬ Disjoint T A := fun A h1 h2 => by
    obtain ⟨t, ht⟩ := hT
    exact disjoint_left.1 h2 ht (h1 ht)
  have b : ∀ A, 0 ≤ tie T A := fun A => by unfold tie; split_ifs <;> norm_num
  have half : ∀ A, ¬ Disjoint T A → 1 / 2 ≤ tie T A := fun A h => by unfold tie; split_ifs <;> norm_num
  refine ⟨?_, fun A => ?_, fun A B hAB => ?_, fun A B _ => ?_⟩
  · have : ¬ T ⊆ ∅ := fun h => no ∅ h (disjoint_empty_right T)
    simp [tie, this]
  · have e1 : T ⊆ Aᶜ ↔ Disjoint T A := subset_compl_iff_disjoint_right
    have e2 : Disjoint T Aᶜ ↔ T ⊆ A := disjoint_compl_right_iff
    unfold tie
    simp only [e1, e2]
    by_cases h1 : T ⊆ A
    · simp [h1, no A h1]
    · by_cases h2 : Disjoint T A <;> simp [h1, h2]
      norm_num
  · by_cases h1 : T ⊆ B
    · have : tie T B = 1 := by simp [tie, h1]
      rw [this]; unfold tie; split_ifs <;> norm_num
    · have h2 : ¬ T ⊆ A := fun h => h1 (h.trans hAB)
      by_cases h3 : Disjoint T A
      · have : tie T A = 0 := by simp [tie, h2, h3]
        rw [this]; exact b B
      · have : tie T A = 1 / 2 := by simp [tie, h2, h3]
        rw [this]; exact half B fun h => h3 (h.mono_right hAB)
  · by_cases h1 : Disjoint T A
    · have : tie T (A ∪ B) = tie T B := by
        have e1 : T ⊆ A ∪ B ↔ T ⊆ B :=
          ⟨fun h t ht => (mem_union.1 (h ht)).resolve_left (disjoint_left.1 h1 ht), fun h => h.trans subset_union_right⟩
        have e2 : Disjoint T (A ∪ B) ↔ Disjoint T B := by rw [disjoint_union_right]; exact ⟨And.right, fun h => ⟨h1, h⟩⟩
        simp only [tie, e1, e2]
      rw [this]; linarith [b A]
    by_cases h2 : Disjoint T B
    · have : tie T (A ∪ B) = tie T A := by
        have e1 : T ⊆ A ∪ B ↔ T ⊆ A :=
          ⟨fun h t ht => (mem_union.1 (h ht)).resolve_right (disjoint_left.1 h2 ht), fun h => h.trans subset_union_left⟩
        have e2 : Disjoint T (A ∪ B) ↔ Disjoint T A := by rw [disjoint_union_right]; exact ⟨And.left, fun h => ⟨h, h2⟩⟩
        simp only [tie, e1, e2]
      rw [this]; linarith [b B]
    · have : tie T (A ∪ B) ≤ 1 := by unfold tie; split_ifs <;> norm_num
      linarith [half A h1, half B h2]

/-- A mixture of solutions is a solution. -/
theorem mix_height {J : Type*} [Fintype J] {p : J → ℝ} {w : J → Finset ι → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hw : ∀ j, Height (w j)) : Height fun A => ∑ j, p j * w j A where
  empty := by simp [(hw _).empty]
  compl A := by simp [(hw _).compl, mul_sub, h1]
  mono A B h := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((hw j).mono A B h) (h0 j)
  sub A B h := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((hw j).sub A B h) (h0 j)

omit [Fintype ι] in
lemma tie_single (i : ι) (A : Finset ι) : tie {i} A = if i ∈ A then 1 else 0 := by
  unfold tie
  by_cases h : i ∈ A <;> simp [h]

/-- The mixture of dictators with the weights `p`. -/
lemma mix_dict (p : ι → ℝ) (A : Finset ι) : ∑ i, p i * tie {i} A = ∑ i ∈ A, p i := by
  simp [tie_single]

/-! ### Two and three voters -/

/-- **Proposition 20, two voters**: the solutions are exactly the mixtures of the two dictators. -/
theorem two_voters (w : Finset (Fin 2) → ℝ) :
    Height w ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ A, w A = ∑ i, p i * tie {i} A := by
  constructor
  · intro h
    have c := h.compl {0}
    rw [(by decide : ({0} : Finset (Fin 2))ᶜ = {1})] at c
    have u := h.compl ∅
    rw [h.empty, (by decide : (∅ : Finset (Fin 2))ᶜ = {0, 1})] at u
    have pos : ∀ i : Fin 2, 0 ≤ w {i} := fun i => by have := h.mono ∅ {i} (empty_subset _); rwa [h.empty] at this
    refine ⟨fun i => w {i}, pos, by rw [Fin.sum_univ_two]; linarith, fun A => ?_⟩
    rw [mix_dict]
    have all : ∀ A : Finset (Fin 2), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} := by decide
    rcases all A with rfl | rfl | rfl | rfl
    · simp [h.empty]
    · simp
    · simp
    · rw [sum_pair (by decide)]; linarith
  · rintro ⟨p, h0, h1, hw⟩
    rw [funext hw]
    exact mix_height h0 h1 fun i => tie_height (singleton_nonempty i)

/-- **Proposition 20, three voters**: the solutions are exactly the mixtures of the three dictators and the rule of
ties. -/
theorem three_voters (w : Finset (Fin 3) → ℝ) :
    Height w ↔ ∃ (p : Fin 3 → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧ 0 ≤ t ∧ ∑ i, p i + t = 1 ∧
      ∀ A, w A = ∑ i, p i * tie {i} A + t * tie univ A := by
  constructor
  · intro h
    have c0 := h.compl {0}
    have c1 := h.compl {1}
    have c2 := h.compl {2}
    rw [(by decide : ({0} : Finset (Fin 3))ᶜ = {1, 2})] at c0
    rw [(by decide : ({1} : Finset (Fin 3))ᶜ = {0, 2})] at c1
    rw [(by decide : ({2} : Finset (Fin 3))ᶜ = {0, 1})] at c2
    have m0 := h.mono {1} {0, 1} (by decide)
    have m0' := h.mono {0} {0, 1} (by decide)
    have m1 := h.mono {0} {0, 2} (by decide)
    have s := h.cover {0} {1} {2} (by decide)
    -- the weight of a dictator is what the two others leave, the rest goes to the ties
    refine ⟨![1 - w {1} - w {2}, 1 - w {0} - w {2}, 1 - w {0} - w {1}], 2 * (w {0} + w {1} + w {2} - 1), fun i => ?_,
      by linarith, by simp [Fin.sum_univ_three]; ring, fun A => ?_⟩
    · have c : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases c i with rfl | rfl | rfl <;> simp <;> linarith
    · rw [mix_dict]
      have all : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {1, 2} ∨ A = {0, 2} ∨ A = {0, 1} ∨
          A = univ := by decide
      have u := h.compl ∅
      rw [h.empty, compl_empty] at u
      have t1 : ∀ A : Finset (Fin 3), ¬ univ ⊆ A → ¬ Disjoint univ A → tie univ A = 1 / 2 := fun A a b => by
        simp only [tie, a, b, ite_false]
      rcases all A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [(tie_height univ_nonempty).empty, h.empty]; simp
      · rw [t1 _ (by decide) (by decide)]; simp; ring
      · rw [t1 _ (by decide) (by decide)]; simp; ring
      · rw [t1 _ (by decide) (by decide)]; simp; ring
      · rw [t1 _ (by decide) (by decide), sum_pair (by decide), c0]; simp; ring
      · rw [t1 _ (by decide) (by decide), sum_pair (by decide), c1]; simp; ring
      · rw [t1 _ (by decide) (by decide), sum_pair (by decide), c2]; simp; ring
      · have : tie (univ : Finset (Fin 3)) univ = 1 := by simp [tie]
        rw [this, u, Fin.sum_univ_three]; simp; ring
  · rintro ⟨p, t, h0, ht, h1, hw⟩
    have := mix_height (J := Option (Fin 3)) (p := fun j => j.elim t p)
      (w := fun j => j.elim (tie univ) fun i => tie {i}) (fun j => by cases j <;> simp [ht, h0])
      (by rw [Fintype.sum_option]; simp only [Option.elim]; linarith)
      (fun j => by
        cases j with
        | none => exact tie_height univ_nonempty
        | some i => exact tie_height (singleton_nonempty i))
    convert this using 2 with A
    rw [hw, Fintype.sum_option]
    simp only [Option.elim]
    ring

/-! ### Any number of voters -/

/-- A rule of ties among three or more voters is no mixture of dictators. -/
theorem tie_not_mixture {T : Finset ι} (hT : 3 ≤ #T) :
    ¬ ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ A, tie T A = ∑ i, p i * tie {i} A := by
  rintro ⟨p, h0, h1, h⟩
  have e : ∀ i ∈ T, p i = 1 / 2 := fun i hi => by
    have := h {i}
    rw [mix_dict, sum_singleton] at this
    rw [← this, tie, ite_eq_right, ite_eq_right]
    · simpa using hi
    · intro hs
      have := card_le_card hs
      rw [card_singleton] at this
      omega
  have a : ∑ i ∈ T, p i ≤ 1 := h1 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => h0 i
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul] at a
  have : (3 : ℝ) ≤ #T := by exact_mod_cast hT
  linarith

/-- The rule in thirds: `L` says which side of a division is the larger one. -/
noncomputable def third (L : Finset ι → Prop) [DecidablePred L] (A : Finset ι) : ℝ :=
  if A = ∅ then 0 else if A = univ then 1 else if L A then 2 / 3 else 1 / 3

theorem third_height [Nonempty ι] {L : Finset ι → Prop} [DecidablePred L] (hc : ∀ A, L Aᶜ ↔ ¬ L A)
    (hm : ∀ A B, A ⊆ B → L A → L B) : Height (third L) := by
  have ne : (univ : Finset ι) ≠ ∅ := univ_nonempty.ne_empty
  have low : ∀ A, A ≠ ∅ → 1 / 3 ≤ third L A := fun A h => by
    unfold third; rw [ite_eq_right h]; split_ifs <;> norm_num
  have up : ∀ A, A ≠ univ → third L A ≤ 2 / 3 := fun A h => by
    unfold third; split_ifs <;> norm_num
  have e0 : third L ∅ = 0 := by simp [third]
  have e1 : third L univ = 1 := by simp [third, ne]
  have hC : ∀ A, third L Aᶜ = 1 - third L A := fun A => by
    by_cases h0 : A = ∅
    · rw [h0, compl_empty, e0, e1]; norm_num
    by_cases h1 : A = univ
    · rw [h1, compl_univ, e0, e1]; norm_num
    have h2 : Aᶜ ≠ ∅ := fun h => h1 ((compl_eq_empty_iff A).1 h)
    have h3 : Aᶜ ≠ univ := fun h => h0 ((compl_eq_univ_iff A).1 h)
    simp only [third, h0, h1, h2, h3, ite_false, hc]
    by_cases hL : L A <;> simp [hL] <;> norm_num
  refine ⟨e0, hC, fun A B h => ?_, fun A B h => ?_⟩
  · by_cases h0 : A = ∅
    · rw [h0, e0]; unfold third; split_ifs <;> norm_num
    by_cases h1 : B = univ
    · rw [h1, e1]; unfold third; split_ifs <;> norm_num
    have h2 : B ≠ ∅ := fun e => h0 (subset_empty.1 (e ▸ h))
    have h3 : A ≠ univ := fun e => h1 (univ_subset_iff.1 (e ▸ h))
    simp only [third, h0, h1, h2, h3, ite_false]
    by_cases hL : L A
    · simp [hL, hm A B h hL]
    · rw [ite_eq_right hL]; split_ifs <;> norm_num
  · by_cases h0 : A = ∅
    · rw [h0, e0, empty_union, zero_add]
    by_cases h1 : B = ∅
    · rw [h1, e0, union_empty, add_zero]
    by_cases h2 : A ∪ B = univ
    · have : B = Aᶜ := by
        ext v
        have a : v ∈ A ∪ B := h2 ▸ mem_univ v
        have b : v ∈ A → v ∉ B := fun hv => disjoint_left.1 h hv
        rw [mem_union] at a
        rw [mem_compl]
        tauto
      rw [h2, e1, this, hC]; linarith
    · linarith [low A h0, low B h1, up _ h2]

/-- Twice the rule of ties, as a whole number. -/
def tie2 (T A : Finset ι) : ℕ := if T ⊆ A then 2 else if Disjoint T A then 0 else 1

omit [Fintype ι] in
lemma tie_eq (T A : Finset ι) : tie T A = (tie2 T A : ℝ) / 2 := by
  unfold tie tie2; split_ifs <;> norm_num

/-- For four voters the rule in thirds with the majority among the voters 1, 2, 3 is no mixture of rules of ties. -/
theorem third_not_mixture : ¬ ∃ p : Finset (Fin 4) → ℝ, (∀ T, 0 ≤ p T) ∧ p ∅ = 0 ∧ ∑ T, p T = 1 ∧
    ∀ A, third (fun A : Finset (Fin 4) => 2 ≤ #(A ∩ {1, 2, 3})) A = ∑ T, p T * tie T A := by
  rintro ⟨p, h0, he, h1, h⟩
  -- every rule of ties gives this sum at least one half, the rule in thirds one third
  have key : ∀ T : Finset (Fin 4), T ≠ ∅ → 3 * tie2 T {0} + tie2 T {1} + tie2 T {2} + tie2 T {3} + 1 ≤
      2 * (tie2 T {0, 1} + tie2 T {0, 2} + tie2 T {0, 3}) + tie2 T {0} := by decide
  have a : ∑ T, p T * (1 / 2) ≤ ∑ T, p T * (2 * (tie T {0, 1} + tie T {0, 2} + tie T {0, 3}) + tie T {0} -
      (3 * tie T {0} + tie T {1} + tie T {2} + tie T {3})) := by
    refine sum_le_sum fun T _ => ?_
    by_cases hT : T = ∅
    · rw [hT, he]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (h0 T)
      have k : (3 * tie2 T {0} + tie2 T {1} + tie2 T {2} + tie2 T {3} + 1 : ℝ) ≤
          2 * (tie2 T {0, 1} + tie2 T {0, 2} + tie2 T {0, 3}) + tie2 T {0} := by exact_mod_cast key T hT
      simp only [tie_eq]
      linarith
  rw [← sum_mul, h1] at a
  set w := third (fun A : Finset (Fin 4) => 2 ≤ #(A ∩ {1, 2, 3})) with hw
  have b : ∑ T, p T * (2 * (tie T {0, 1} + tie T {0, 2} + tie T {0, 3}) + tie T {0} -
      (3 * tie T {0} + tie T {1} + tie T {2} + tie T {3})) =
      2 * (w {0, 1} + w {0, 2} + w {0, 3}) + w {0} - (3 * w {0} + w {1} + w {2} + w {3}) := by
    simp only [h, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by ring
  have v : ∀ A ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))), w A = 1 / 3 := by
    intro A hA
    have c : ∀ A ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))),
        A ≠ ∅ ∧ A ≠ univ ∧ ¬ 2 ≤ #(A ∩ {1, 2, 3}) := by decide
    obtain ⟨c1, c2, c3⟩ := c A hA
    rw [hw, third, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
  rw [b, v {0} (by decide), v {1} (by decide), v {2} (by decide), v {3} (by decide), v {0, 1} (by decide),
    v {0, 2} (by decide), v {0, 3} (by decide)] at a
  norm_num at a

/-- A set has at most the heights of its members together. -/
lemma Height.sum {w : Finset ι → ℝ} (h : Height w) (A : Finset ι) : w A ≤ ∑ i ∈ A, w {i} := by
  induction A using Finset.induction_on with
  | empty => simp [h.empty]
  | insert a s ha ih =>
    rw [sum_insert ha, insert_eq]
    linarith [h.sub {a} s (by simpa using ha)]

/-- **Arrow's theorem for three alternatives from the bounds**: a solution with whole values is a dictator. -/
theorem whole {w : Finset ι → ℝ} (h : Height w) (hw : ∀ A, w A = 0 ∨ w A = 1) : ∃ i, ∀ A, w A = tie {i} A := by
  have u : w univ = 1 := by have := h.compl ∅; rw [compl_empty, h.empty] at this; linarith
  obtain ⟨i, hi⟩ : ∃ i, w {i} = 1 := by
    by_contra hn
    push Not at hn
    have := h.sum univ
    rw [sum_eq_zero fun i _ => (hw {i}).resolve_right (hn i), u] at this
    linarith
  refine ⟨i, fun A => ?_⟩
  have up : ∀ A, i ∈ A → w A = 1 := fun A hA => by
    have := h.mono {i} A (by simpa using hA)
    rcases hw A with h0 | h0 <;> linarith
  rw [tie_single]
  split_ifs with hA
  · exact up A hA
  · have := up Aᶜ (by simpa using hA)
    rw [h.compl] at this
    linarith

/-- **Proposition 19 (b)**, voters treated alike: no set other than none and all has a value below `1 / n` or above
`1 - 1 / n`. -/
theorem alike_bounds {w : Finset ι → ℝ} (h : Height w) {f : ℕ → ℝ} (hf : ∀ A, w A = f #A) {A : Finset ι}
    (h0 : A.Nonempty) (h1 : A ≠ univ) : 1 / (Fintype.card ι : ℝ) ≤ w A ∧ w A ≤ 1 - 1 / (Fintype.card ι : ℝ) := by
  have u : w univ = 1 := by have := h.compl ∅; rw [compl_empty, h.empty] at this; linarith
  have low : ∀ A : Finset ι, A.Nonempty → 1 / (Fintype.card ι : ℝ) ≤ w A := fun A hA => by
    obtain ⟨i, hi⟩ := hA
    have n0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have a := h.sum univ
    simp only [hf {_}, card_singleton, sum_const, card_univ, nsmul_eq_mul, u] at a
    have b := h.mono {i} A (by simpa using hi)
    rw [hf {i}, card_singleton] at b
    exact ((div_le_iff₀' n0).2 a).trans b
  refine ⟨low A h0, ?_⟩
  have := low Aᶜ (by rw [nonempty_iff_ne_empty, ne_eq, compl_eq_empty_iff]; exact h1)
  rw [h.compl] at this
  linarith

/-- At least half of the voters have at least the height one half. -/
theorem alike_half {w : Finset ι → ℝ} (h : Height w) {f : ℕ → ℝ} (hf : ∀ A, w A = f #A) {A : Finset ι}
    (hA : Fintype.card ι ≤ 2 * #A) : 1 / 2 ≤ w A := by
  have c : #Aᶜ ≤ #A := by rw [card_compl]; omega
  obtain ⟨B, hB, e⟩ := exists_subset_card_eq c
  have a := h.mono B A hB
  rw [hf B, e, ← hf Aᶜ, h.compl] at a
  linarith

/-- The bound is reached: the share of the voters is a solution, the even mixture of all dictators. -/
theorem share_height [Nonempty ι] : Height fun A : Finset ι => (#A : ℝ) / Fintype.card ι := by
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := mix_height (p := fun _ : ι => 1 / (Fintype.card ι : ℝ)) (w := fun i => tie {i}) (fun _ => by positivity)
    (by simp [n0]) fun i => tie_height (singleton_nonempty i)
  convert this using 2 with A
  rw [mix_dict (fun _ => 1 / (Fintype.card ι : ℝ)), sum_const, nsmul_eq_mul]
  ring

end ArrowBounds
