/-
  "Above" in full with finite lotteries: *Where the Fixed Point Goes*
  (`notes/loops/where-the-fixed-point-goes.md`, Section 5b), Propositions 6 and 7. A finite lottery is
  a `LineLottery.Share`, additive for finitely many pieces only.

  * `common`: finitely many sets of share 1 have an intersection of share 1. `no_cycle`:
    **Proposition 6 (b)**. No finite lottery over assignments of whole numbers to n ≥ 1 variables
    gives every statement "x_i is above x_{i+1}" round the loop the share 1.
  * `ofUltra`: the share with the values 0 and 1 of an ultrafilter. `near U`: the pair (x, y) drawn
    with y near U first and then x near U and above it.
  * `near_above`, `near_fst`, `near_snd`: if U contains all numbers above each number, x is above
    y with share 1, and both x and y have the share of U, so the same pair in every context is
    a model in which every context is certain.
  * `prop6a`: **Proposition 6 (a)**. One finite lottery over assignments agrees with this model on
    all questions about the values of single variables, asked together in any context.
  * `free_no_share`: **Proposition 7** for the free group. On the words in two or more letters no
    finite lottery is left in place by the multiplications with two of them.

  Difference from the note: in (a) the lottery over assignments gives all variables one value, drawn
  near U. The note draws them one after the other, each above the one before, and so has every
  context but the last right in full as well, which the statement does not ask for.
-/
module

public import Mathlib
public import Loops.LineLottery

@[expose] public section

open Filter

namespace LineEnd

open LineLottery

/-! ### Proposition 6 (b) -/

section Common

variable {X : Type*}

lemma inter_one (μ : Share X) {A B : Set X} (hA : μ.val A = 1) (hB : μ.val B = 1) :
    μ.val (A ∩ B) = 1 := by
  have h1 := μ.compl A
  have h2 := μ.compl B
  have h3 := μ.compl (A ∩ B)
  have h4 : μ.val (A ∩ B)ᶜ ≤ μ.val Aᶜ + μ.val (Bᶜ \ Aᶜ) := by
    rw [← μ.add _ _ Set.disjoint_sdiff_right]
    refine μ.mono ?_
    rw [Set.union_sdiff_self, Set.compl_inter]
  have h5 := μ.mono (Set.sdiff_subset : Bᶜ \ Aᶜ ⊆ Bᶜ)
  have h6 := μ.nonneg (A ∩ B)ᶜ
  linarith

/-- Finitely many sets of share 1 have points in common. -/
theorem common (μ : Share X) {ι : Type*} (s : Finset ι) (A : ι → Set X)
    (h : ∀ i ∈ s, μ.val (A i) = 1) : μ.val (⋂ i ∈ s, A i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using μ.univ
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact inter_one μ (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Proposition 6 (b).** -/
theorem no_cycle (n : ℕ) [NeZero n] :
    ¬∃ μ : Share (ZMod n → ℤ), ∀ i, μ.val {a | a (i + 1) < a i} = 1 := by
  rintro ⟨μ, h⟩
  have h1 := common μ Finset.univ (fun i : ZMod n => {a | a (i + 1) < a i}) fun i _ => h i
  obtain ⟨a, ha⟩ : (⋂ i ∈ (Finset.univ : Finset (ZMod n)),
      {a : ZMod n → ℤ | a (i + 1) < a i}).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    rw [h0, μ.empty] at h1
    exact zero_ne_one h1
  simp only [Finset.mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_ofPred_eq] at ha
  have h2 : ∑ i, a (i + 1) < ∑ i, a i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ha i
  have h3 : ∑ i, a (i + 1) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) a
  exact absurd h3 h2.ne

end Common

/-! ### Proposition 6 (a) -/

section Near

open Classical in
/-- The share with the values 0 and 1 that an ultrafilter gives. -/
noncomputable def ofUltra {X : Type*} (U : Ultrafilter X) : Share X where
  val A := if A ∈ U then 1 else 0
  nonneg A := by split_ifs <;> norm_num
  univ := by
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact Filter.univ_mem (f := (U : Filter X))
  add A B h := by
    have hor : A ∪ B ∈ U ↔ A ∈ U ∨ B ∈ U := Ultrafilter.union_mem_iff
    have hnot : ¬(A ∈ U ∧ B ∈ U) := fun ⟨ha, hb⟩ => by
      have := inter_mem ha hb
      rw [h.inter_eq] at this
      exact U.neBot.ne (empty_mem_iff_bot.1 this)
    by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> simp_all

lemma ofUltra_congr {X Y : Type*} {U : Ultrafilter X} {W : Ultrafilter Y} {A : Set X} {B : Set Y}
    (h : A ∈ U ↔ B ∈ W) : (ofUltra U).val A = (ofUltra W).val B := by
  unfold ofUltra
  dsimp only
  split_ifs with a b b
  · rfl
  · exact absurd (h.1 a) b
  · exact absurd (h.2 b) a
  · rfl

/-- Draw y near U, then x near U: the pairs (x, y). -/
noncomputable def near (U : Ultrafilter ℤ) : Ultrafilter (ℤ × ℤ) :=
  U.bind fun y => U.map fun x => (x, y)

lemma mem_near (U : Ultrafilter ℤ) (S : Set (ℤ × ℤ)) :
    S ∈ near U ↔ {y | {x | (x, y) ∈ S} ∈ U} ∈ U := Iff.rfl

/-- An ultrafilter that contains all numbers above each number. -/
lemma exists_top : ∃ U : Ultrafilter ℤ, ∀ y, {x | y < x} ∈ U :=
  ⟨Ultrafilter.of atTop, fun y => Ultrafilter.of_le atTop (Ioi_mem_atTop y)⟩

variable {U : Ultrafilter ℤ}

/-- x is above y with share 1. -/
theorem near_above (hU : ∀ y, {x | y < x} ∈ U) : (ofUltra (near U)).val {q | q.2 < q.1} = 1 := by
  have : {q : ℤ × ℤ | q.2 < q.1} ∈ near U := by
    rw [mem_near]
    exact univ_mem' fun y => hU y
  simp [ofUltra, this]

lemma near_rect (A B : Set ℤ) : A ×ˢ B ∈ near U ↔ A ∈ U ∧ B ∈ U := by
  rw [mem_near]
  by_cases hA : A ∈ U
  · have : {y | {x | (x, y) ∈ A ×ˢ B} ∈ U} = B := by
      ext y
      by_cases hy : y ∈ B <;> simp [hy, hA]
    rw [this]; simp [hA]
  · have : {y | {x | (x, y) ∈ A ×ˢ B} ∈ U} = ∅ := by
      ext y
      by_cases hy : y ∈ B <;> simp [hy, hA]
    rw [this]; simp [hA]

theorem near_fst (A : Set ℤ) : (ofUltra (near U)).val {q | q.1 ∈ A} = (ofUltra U).val A := by
  have : {q : ℤ × ℤ | q.1 ∈ A} = A ×ˢ Set.univ := by ext; simp
  rw [this]
  exact ofUltra_congr ((near_rect A _).trans (and_iff_left (Filter.univ_mem (f := (U : Filter ℤ)))))

theorem near_snd (A : Set ℤ) : (ofUltra (near U)).val {q | q.2 ∈ A} = (ofUltra U).val A := by
  have : {q : ℤ × ℤ | q.2 ∈ A} = Set.univ ×ˢ A := by ext; simp
  rw [this]
  exact ofUltra_congr ((near_rect _ A).trans (and_iff_right (Filter.univ_mem (f := (U : Filter ℤ)))))

/-- **Proposition 6 (a).** A model `e`, one finite lottery on pairs for every context, in which every
context is certain, and a finite lottery over assignments that agrees with it on all questions
about the values of single variables, asked together in any context. -/
theorem prop6a (n : ℕ) : ∃ (e : Share (ℤ × ℤ)) (μ : Share (ZMod n → ℤ)),
    e.val {q | q.2 < q.1} = 1 ∧ (∀ A : Set ℤ, e.val {q | q.1 ∈ A} = e.val {q | q.2 ∈ A}) ∧
      ∀ (i : ZMod n) (A B : Set ℤ), μ.val {a | a i ∈ A ∧ a (i + 1) ∈ B} = e.val (A ×ˢ B) := by
  obtain ⟨U, hU⟩ := exists_top
  refine ⟨ofUltra (near U), (ofUltra U).push fun x _ => x, near_above hU, fun A => ?_,
    fun i A B => ?_⟩
  · rw [near_fst, near_snd]
  · have : (fun (x : ℤ) (_ : ZMod n) => x) ⁻¹' {a | a i ∈ A ∧ a (i + 1) ∈ B} = A ∩ B := by
      ext; simp
    change (ofUltra U).val ((fun (x : ℤ) (_ : ZMod n) => x) ⁻¹' {a | a i ∈ A ∧ a (i + 1) ∈ B}) = _
    rw [this]
    exact ofUltra_congr ((Filter.inter_mem_iff (f := (U : Filter ℤ))).trans (near_rect A B).symm)

end Near

/-! ### Proposition 7: the free group -/

section Free

open FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Multiplying by a letter carries the words that begin with its inverse onto all words that do not
begin with it. -/
theorem carries (a : α) : Equiv.mulLeft (FreeGroup.of a) '' startsWith (a, false) =
    (startsWith (a, true))ᶜ := by
  have hi : (mk [(a, false)] : FreeGroup α) = (FreeGroup.of a)⁻¹ := by
    simp [FreeGroup.of, inv_mk, invRev]
  ext y
  simp only [Set.mem_image, Equiv.coe_mulLeft, Set.mem_compl_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ hy
    simp only [startsWith, Set.mem_ofPred_eq] at hx hy
    obtain ⟨l, hl⟩ : ∃ l, (FreeGroup.of a * x).toWord = (a, true) :: l := by
      cases h : (FreeGroup.of a * x).toWord with
      | nil => simp [h] at hy
      | cons c l => simp [h] at hy; exact ⟨l, by rw [hy]⟩
    have hred : IsReduced ((a, true) :: l) := hl ▸ isReduced_toWord
    have hlr : IsReduced l := hred.infix ⟨[(a, true)], [], by simp⟩
    have hx' : x = mk l := by
      have h1 : FreeGroup.of a * x = FreeGroup.of a * mk l := by
        conv_lhs => rw [← mk_toWord (x := FreeGroup.of a * x), hl]
        simp [FreeGroup.of, mul_mk]
      exact mul_left_cancel h1
    rw [hx', toWord_mk, hlr.reduce_eq] at hx
    cases l with
    | nil => simp at hx
    | cons c l =>
      simp only [List.length_cons, Nat.zero_lt_succ, getElem?_pos, List.getElem_cons_zero,
        Option.some.injEq] at hx
      subst hx
      have := (isReduced_cons_cons.1 hred).1 rfl
      simp at this
  · intro hy
    refine ⟨(FreeGroup.of a)⁻¹ * y, ?_, by simp⟩
    rw [← hi]
    exact startsWith_mk_mul (w := (a, false)) y (by simpa using hy)

/-- **Proposition 7.** -/
theorem free_no_share {a b : α} (hab : a ≠ b) :
    ¬∃ μ : Share (FreeGroup α), (∀ S, μ.val ((FreeGroup.of a * ·) '' S) = μ.val S) ∧
      ∀ S, μ.val ((FreeGroup.of b * ·) '' S) = μ.val S := by
  have h := no_share (Equiv.mulLeft (FreeGroup.of a)) (Equiv.mulLeft (FreeGroup.of b))
    (A := startsWith (a, true)) (A' := startsWith (a, false)) (B := startsWith (b, true))
    (B' := startsWith (b, false)) (by simp) (by simp)
    (by simp [hab]) (carries a) (carries b)
  simpa only [Equiv.coe_mulLeft] using h

end Free

end LineEnd
