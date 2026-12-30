module

public import Mathlib

@[expose] public section

/-!
# Agency and the should

The statements of *Agency and the Should* (`notes/alignment/agency-and-the-should.md`).

An answer to the question who counts is given by how what I do depends on what everyone wants:
`act : (Someone → Want) → Action`. `good w a` says how good the action `a` is by the want `w`. The *weight* of
what someone wants is how much more I do for something when they come to want it. Someone counts if what they
want has weight in some situation. There is a line between two if it makes a difference when they change places,
and then one of them is put before the other: what they want has more weight than the same would have if the
other wanted it in their place. So a line is drawn by leaving someone out, and also by letting them count for
less. Only values by the same want are compared, so no scale between persons is needed.

* `line_iff` (Section 2): it makes a difference when two change places exactly if one of them is put before the
  other. `contrary_is_not_to_count`: doing the opposite of what is wanted lets nobody count.
* `unheard`, `counts_through` (Proposition 1): what someone who does not count wants has no weight; where what
  someone wants makes no difference by itself, they count through another who counts and wants the same.
* `three_ways` (Proposition 2): nobody counts, a line is drawn, or everyone counts and there is no line.
* `left_out_only_if_shown`, `everyone_counts` (Proposition 3): whoever draws no line without a justification
  leaves someone out only where it has been shown that others should be put before them.
  `egoist_is_consistent`, `inert_is_consistent`: neither condition can be dropped.
* `mine_shows_nothing` (Proposition 4): "it is mine" is no justification if a justification holds whoever gives
  it and does not support the opposite line as well. `relative_mine_is_consistent`: without the first of these
  conditions it can be one.
* `from_the_boundary`, `stays_if_nothing_is_heard`, `ridge_moves`, `heard_together`, `against_each_other`
  (Proposition 5): from the boundary it goes toward what is heard; what is heard moves the ridge; if everyone
  asks that only they count, together they ask that everyone count as far as they are heard.
* `majority_of_three` (Section 9): a majority draws no line between voters, and what one voter wants has no
  weight where the two others agree.
* `even_mixture`, `even_draw` (Proposition 6): if what someone wants has the same weight, whoever they are and
  whatever the others want, one of them is drawn and gets their way. `no_line_of_same`: this contains that no
  line is drawn.

What is owed where others do not do the same is in `EqualShares.lean`.
-/

namespace AgencyAndTheShould

open Function

/-! ### Who counts -/

section answers

variable {Someone Want Action : Type*} [DecidableEq Someone]

/-- The weight of what `i` wants: how much more I do for something when `i` comes to want it, while the others
go on wanting what they want. -/
def weight (good : Want → Action → ℝ) (act : (Someone → Want) → Action) (i : Someone)
    (wants : Someone → Want) (something : Want) : ℝ :=
  good something (act (update wants i something)) - good something (act wants)

/-- Someone counts if what they want has weight in some situation. -/
def Counts (good : Want → Action → ℝ) (act : (Someone → Want) → Action) (i : Someone) : Prop :=
  ∃ wants something, 0 < weight good act i wants something

/-- There is a line between two if in some situation it makes a difference, for something that someone might
want, when they change places, each wanting what the other wanted. -/
def LineBetween (good : Want → Action → ℝ) (act : (Someone → Want) → Action) (i j : Someone) : Prop :=
  ∃ wants something, good something (act (wants ∘ Equiv.swap i j)) ≠ good something (act wants)

/-- `i` is put before `j` if in some situation what `i` wants has more weight than the same would have if the
two had changed places and `j` wanted it. -/
def PutBefore (good : Want → Action → ℝ) (act : (Someone → Want) → Action) (i j : Someone) : Prop :=
  ∃ wants something,
    weight good act j (wants ∘ Equiv.swap i j) something < weight good act i wants something

variable {good : Want → Action → ℝ} {act : (Someone → Want) → Action} {i j : Someone}

/-- If `i` comes to want something and then the two change places, this is as if they had changed places and
`j` had come to want it. -/
theorem update_swap (wants : Someone → Want) (something : Want) :
    update (wants ∘ Equiv.swap i j) j something = update wants i something ∘ Equiv.swap i j := by
  rw [update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]

/-- **Section 2.** It makes a difference when two change places exactly if one of them is put before the
other. -/
theorem line_iff : LineBetween good act i j ↔ PutBefore good act i j ∨ PutBefore good act j i := by
  constructor
  · intro line
    by_contra neither
    rw [not_or] at neither
    obtain ⟨notBefore, notAfter⟩ := neither
    -- in every situation what they want has the same weight once they have changed places
    have same : ∀ wants something,
        weight good act j (wants ∘ Equiv.swap i j) something = weight good act i wants something := by
      intro wants something
      refine le_antisymm (not_lt.1 fun h => notAfter ⟨wants ∘ Equiv.swap i j, something, ?_⟩)
        (not_lt.1 fun h => notBefore ⟨wants, something, h⟩)
      have back : (wants ∘ Equiv.swap i j) ∘ Equiv.swap j i = wants := by
        funext k
        simp only [comp_apply, Equiv.swap_comm j i, Equiv.swap_apply_self]
      rw [back]
      exact h
    obtain ⟨wants, something, differs⟩ := line
    apply differs
    -- so the difference made by changing places stays the same when first `i` and then `j` comes to want
    -- `something`, and there it is zero, since both want the same
    have first := same wants something
    have second := same (update wants i something ∘ Equiv.swap i j) something
    have back : (update wants i something ∘ Equiv.swap i j) ∘ Equiv.swap i j = update wants i something := by
      funext k
      simp only [comp_apply, Equiv.swap_apply_self]
    have both : update (update wants i something ∘ Equiv.swap i j) i something =
        update (update wants i something) j something := by
      funext k
      by_cases hi : k = i
      · subst hi
        by_cases hj : k = j
        · subst hj; simp only [update_self]
        · simp only [update_self, update_of_ne hj]
      · by_cases hj : k = j
        · subst hj
          simp only [update_self, update_of_ne hi, comp_apply, Equiv.swap_apply_right]
        · simp only [update_of_ne hi, update_of_ne hj, comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
    unfold weight at first second
    rw [update_swap] at first
    rw [back, both] at second
    linarith
  · intro before
    by_contra noLine
    have same : ∀ wants something,
        good something (act (wants ∘ Equiv.swap i j)) = good something (act wants) := by
      intro wants something
      by_contra h
      exact noLine ⟨wants, something, h⟩
    rcases before with ⟨wants, something, more⟩ | ⟨wants, something, more⟩
    · unfold weight at more
      rw [update_swap, same, same] at more
      exact lt_irrefl _ more
    · unfold weight at more
      rw [update_swap, Equiv.swap_comm j i, same, same] at more
      exact lt_irrefl _ more

/-- **Proposition 1, item 1.** What someone who does not count wants has no weight, and so neither has their
wanting to count. -/
theorem unheard (leftOut : ¬ Counts good act i) (wants : Someone → Want) (something : Want) :
    weight good act i wants something ≤ 0 :=
  not_lt.1 fun h => leftOut ⟨wants, something, h⟩

/-- **Proposition 1, item 2.** Let `i` count, and let what `j` wants make no difference by itself. If `i` wants
what `j` wants, then `j` counts through `i`. -/
theorem counts_through (different : i ≠ j) (counts : Counts good act i)
    (alone : ∀ wants own, act (update wants j own) = act wants) :
    Counts good (fun wants => act (update wants i (wants j))) j := by
  obtain ⟨wants, something, helps⟩ := counts
  refine ⟨update wants j (wants i), something, ?_⟩
  have through : ∀ own, act (update (update wants j own) i own) = act (update wants i own) := by
    intro own
    rw [update_comm different.symm, alone]
  unfold weight at helps ⊢
  simp only [update_idem, update_self, through, update_eq_self]
  exact helps

/-- If someone counts and is not put before another, the other counts as well. -/
theorem counts_of_not_before (notBefore : ¬ PutBefore good act i j) (counts : Counts good act i) :
    Counts good act j := by
  obtain ⟨wants, something, helps⟩ := counts
  exact ⟨wants ∘ Equiv.swap i j, something,
    helps.trans_le (not_lt.1 fun h => notBefore ⟨wants, something, h⟩)⟩

/-- **Proposition 2.** There are three ways to answer, and no fourth. -/
theorem three_ways (good : Want → Action → ℝ) (act : (Someone → Want) → Action) :
    (∀ i, ¬ Counts good act i) ∨ (∃ i j, LineBetween good act i j) ∨
      ((∀ i, Counts good act i) ∧ ∀ i j, ¬ LineBetween good act i j) := by
  by_cases somebody : ∃ i, Counts good act i
  · by_cases line : ∃ i j, LineBetween good act i j
    · exact Or.inr (Or.inl line)
    · obtain ⟨i, counts⟩ := somebody
      have noLine : ∀ i j, ¬ LineBetween good act i j := fun i j h => line ⟨i, j, h⟩
      exact Or.inr (Or.inr
        ⟨fun j => counts_of_not_before (fun h => noLine i j (line_iff.2 (Or.inl h))) counts, noLine⟩)
  · exact Or.inl fun i counts => somebody ⟨i, counts⟩

/-- Somebody counts: what is done follows from what somebody wants. -/
def ActsForReasons (good : Want → Action → ℝ) (act : (Someone → Want) → Action) : Prop :=
  ∃ i, Counts good act i

/-- No line without a justification of it. `shown i j`: it has been shown that `i` should be put before `j`. -/
def AsksOpenly (good : Want → Action → ℝ) (shown : Someone → Someone → Prop)
    (act : (Someone → Want) → Action) : Prop :=
  ∀ i j, PutBefore good act i j → shown i j

variable {shown : Someone → Someone → Prop}

/-- **Proposition 3**, the default: whoever asks openly leaves someone out only where it has been shown that
everyone who counts should be put before them. -/
theorem left_out_only_if_shown (openly : AsksOpenly good shown act) (counts : Counts good act i)
    (leftOut : ¬ Counts good act j) : shown i j :=
  openly i j (by_contra fun h => leftOut (counts_of_not_before h counts))

/-- **Proposition 3.** As long as nothing has been shown, whoever acts for reasons and asks openly lets
everyone count, and nobody for less. -/
theorem everyone_counts (nothingShown : ∀ i j, ¬ shown i j) (reasons : ActsForReasons good act)
    (openly : AsksOpenly good shown act) :
    (∀ i, Counts good act i) ∧ ∀ i j, ¬ LineBetween good act i j := by
  have notBefore : ∀ i j, ¬ PutBefore good act i j := fun i j h => nothingShown i j (openly i j h)
  obtain ⟨i, counts⟩ := reasons
  exact ⟨fun j => counts_of_not_before (notBefore i j) counts,
    fun i j line => (line_iff.1 line).elim (notBefore i j) (notBefore j i)⟩

end answers

/-! ### Examples -/

section examples

/-- For the examples: an action is good by a want if it is what is wanted. -/
def gets {Want : Type*} [DecidableEq Want] (want action : Want) : ℝ := if action = want then 1 else 0

/-- Then what someone wants has weight exactly where they get something by coming to want it. -/
theorem weight_gets_pos {Someone Want : Type*} [DecidableEq Someone] [DecidableEq Want]
    (act : (Someone → Want) → Want) (i : Someone) (wants : Someone → Want) (something : Want) :
    0 < weight gets act i wants something ↔
      act (update wants i something) = something ∧ act wants ≠ something := by
  unfold weight gets
  by_cases h : act (update wants i something) = something <;> by_cases h' : act wants = something <;>
    simp [h, h']

/-- **Proposition 3**, asking openly cannot be dropped. `true` is me and `false` is somebody else: whoever does
what they themselves want acts for reasons, leaves the other out and does not contradict themselves. -/
theorem egoist_is_consistent :
    ∃ act : (Bool → Bool) → Bool, ActsForReasons gets act ∧ ¬ Counts gets act false := by
  refine ⟨fun wants => wants true, ⟨true, fun _ => false, true, ?_⟩, ?_⟩
  · rw [weight_gets_pos]; simp
  · rintro ⟨wants, something, helps⟩
    rw [weight_gets_pos] at helps
    exact helps.2 helps.1

/-- **Proposition 3**, acting for reasons cannot be dropped: whoever does the same whatever anyone wants draws
no line, and nobody counts. -/
theorem inert_is_consistent (shown : Bool → Bool → Prop) :
    ∃ act : (Bool → Bool) → Bool, AsksOpenly gets shown act ∧ ∀ i, ¬ Counts gets act i := by
  refine ⟨fun _ => true, ?_, ?_⟩
  · rintro i j ⟨wants, something, more⟩
    exact absurd more (by unfold weight; simp)
  · rintro i ⟨wants, something, helps⟩
    exact absurd helps (by unfold weight; simp)

/-- Three voters decide by majority. -/
def majorityOfThree (wants : Fin 3 → Bool) : Bool :=
  (wants 0 && wants 1) || (wants 1 && wants 2) || (wants 0 && wants 2)

/-- **Section 2.** Someone who does the opposite of what the majority wants draws no line, and what each one
wants makes a difference. But it is a difference against them, and nobody counts. -/
theorem contrary_is_not_to_count :
    (∀ i j, ¬ LineBetween gets (fun wants => !majorityOfThree wants) i j) ∧
      (∀ i, ∃ wants other, (!majorityOfThree (update wants i other)) ≠ !majorityOfThree wants) ∧
        ∀ i, ¬ Counts gets (fun wants => !majorityOfThree wants) i := by
  have places : ∀ i j wants, majorityOfThree (wants ∘ Equiv.swap i j) = majorityOfThree wants := by
    unfold majorityOfThree; decide
  have against : ∀ i wants something, (!majorityOfThree (update wants i something)) = something →
      (!majorityOfThree wants) = something := by
    unfold majorityOfThree; decide
  refine ⟨?_, by unfold majorityOfThree; decide, ?_⟩
  · rintro i j ⟨wants, something, differs⟩
    exact differs (by simp only [places])
  · rintro i ⟨wants, something, helps⟩
    rw [weight_gets_pos] at helps
    exact helps.2 (against i wants something helps.1)

/-- **Section 9.** A majority draws no line between voters and lets each of them count. Still, where the first
two agree, what the third one wants has no weight. -/
theorem majority_of_three :
    (∀ i j, ¬ LineBetween gets majorityOfThree i j) ∧ (∀ i, Counts gets majorityOfThree i) ∧
      ∀ wants something, wants 0 = wants 1 → weight gets majorityOfThree 2 wants something = 0 := by
  have places : ∀ i j wants, majorityOfThree (wants ∘ Equiv.swap i j) = majorityOfThree wants := by
    unfold majorityOfThree; decide
  have decides : ∀ i, ∃ wants something, majorityOfThree (update wants i something) = something ∧
      majorityOfThree wants ≠ something := by
    unfold majorityOfThree; decide
  have third : ∀ wants something, wants 0 = wants 1 →
      majorityOfThree (update wants 2 something) = majorityOfThree wants := by
    unfold majorityOfThree; decide
  refine ⟨?_, fun i => ?_, fun wants something agree => ?_⟩
  · rintro i j ⟨wants, something, differs⟩
    exact differs (by rw [places])
  · obtain ⟨wants, something, helps⟩ := decides i
    exact ⟨wants, something, (weight_gets_pos _ _ _ _).2 helps⟩
  · unfold weight
    rw [third wants something agree, sub_self]

end examples

/-! ### "It is mine" -/

section mine

variable {Someone : Type*}

/-- **Proposition 4.** `shown speaker i j`: by what `speaker` says it is shown that `i` should be put before
`j`. If this holds whoever says it, and never for a line and its opposite, and if "it is mine" shows it for
everyone who says so, then there is only one. -/
theorem mine_shows_nothing (shown : Someone → Someone → Someone → Prop)
    (whoeverSaysIt : ∀ speaker other i j, shown speaker i j → shown other i j)
    (oneWay : ∀ speaker i j, shown speaker i j → ¬ shown speaker j i)
    (mine : ∀ i j, i ≠ j → shown i i j) (i j : Someone) : i = j := by
  by_contra different
  exact oneWay i i j (mine i j different) (whoeverSaysIt j i j i (mine j i (Ne.symm different)))

/-- Without the condition that it holds whoever says it, "it is mine" can be a justification for everyone, each
for their own line. This is the position that for everyone their own wants count. -/
theorem relative_mine_is_consistent :
    ∃ shown : Someone → Someone → Someone → Prop,
      (∀ speaker i j, shown speaker i j → ¬ shown speaker j i) ∧ ∀ i j, i ≠ j → shown i i j :=
  ⟨fun speaker i j => i = speaker ∧ j ≠ speaker, fun _ _ _ h h' => h.2 h'.1, fun _ _ h => ⟨rfl, h.symm⟩⟩

end mine

/-! ### On the boundary -/

section boundary

variable {Someone : Type*}

/-- One round of considering near the boundary `b`. An answer gives the share with which each one counts. A
step away from the boundary comes back `c` times as large, and a share `ε` of what comes out is what is heard,
`g`. -/
def oneRound (c ε : ℝ) (b g x : Someone → ℝ) : Someone → ℝ :=
  fun i => ε * g i + (1 - ε) * (b i + c * (x i - b i))

/-- If nothing is heard, whoever stands on the boundary stays there. -/
theorem stays_if_nothing_is_heard (c : ℝ) (b g : Someone → ℝ) : oneRound c 0 b g b = b := by
  funext i
  unfold oneRound
  ring

/-- **Proposition 5, item 1.** Whoever starts on the boundary goes toward what is heard, however small the share
`ε` is, and on a ridge as on level ground: the part of the way from `b` to `g` that they have gone is positive
from the first round on, and it never shrinks. -/
theorem from_the_boundary {c ε : ℝ} (c_nonneg : 0 ≤ c) (heard : 0 < ε) (ε_le : ε ≤ 1) (b g : Someone → ℝ) :
    ∃ part : ℕ → ℝ, 0 < part 1 ∧ Monotone part ∧
      ∀ rounds i, (oneRound c ε b g)^[rounds] b i = b i + part rounds * (g i - b i) := by
  refine ⟨fun rounds => ε * ∑ round ∈ Finset.range rounds, ((1 - ε) * c) ^ round, by simpa using heard,
    monotone_nat_of_le_succ fun rounds => ?_, fun rounds i => ?_⟩
  · have more : 0 ≤ ((1 - ε) * c) ^ rounds := pow_nonneg (mul_nonneg (sub_nonneg.2 ε_le) c_nonneg) _
    rw [Finset.sum_range_succ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right more) heard.le
  · induction rounds with
    | zero => simp
    | succ rounds ih =>
      beta_reduce at ih ⊢
      rw [iterate_succ_apply', oneRound, ih, Finset.sum_range_succ', Finset.sum_congr rfl fun round _ =>
        pow_succ' ((1 - ε) * c) round, ← Finset.mul_sum]
      ring

/-- **Proposition 5, item 2.** What is heard moves the ridge from `b` to `r`. In every round the distance from
there is multiplied by `(1 - ε) c`. If this is more than 1, the ridge has moved away from `g`, and every start
leaves it behind. On level ground, `c = 1`, the point `r` is `g` itself, and the distance shrinks. -/
theorem ridge_moves (c ε : ℝ) (b g r : Someone → ℝ) (notOne : (1 - ε) * c ≠ 1)
    (moved : ∀ i, r i = b i - ε / ((1 - ε) * c - 1) * (g i - b i)) (x : Someone → ℝ) (rounds : ℕ)
    (i : Someone) :
    (oneRound c ε b g)^[rounds] x i - r i = ((1 - ε) * c) ^ rounds * (x i - r i) := by
  have steep : (1 - ε) * c - 1 ≠ 0 := sub_ne_zero.2 notOne
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    have next : ∀ y : Someone → ℝ, oneRound c ε b g y i - r i = (1 - ε) * c * (y i - r i) := by
      intro y
      rw [oneRound, moved]
      field_simp
      ring
    rw [iterate_succ_apply', next, ih, pow_succ']
    ring

variable [Fintype Someone] [DecidableEq Someone]

/-- The request "only I count": all of the weight for the one who speaks. -/
def onlyMe (speaker i : Someone) : ℝ := if i = speaker then 1 else 0

/-- **Proposition 5, item 3.** Let several be heard, `speaker` with the share `heard speaker`, and let each of
them ask that only they count. Taken together, everyone counts as far as they are heard. -/
theorem heard_together (heard : Someone → ℝ) (i : Someone) :
    ∑ speaker, heard speaker * onlyMe speaker i = heard i := by
  unfold onlyMe
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Each of these requests is the request that everyone count alike, with a part added in which the speaker is
put before the others. If all are heard alike, these parts add up to nothing. -/
theorem against_each_other (i : Someone) :
    ∑ speaker, (onlyMe speaker i - 1 / Fintype.card Someone) = 0 := by
  have : Nonempty Someone := ⟨i⟩
  have card_ne : (Fintype.card Someone : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have together := heard_together (fun _ => 1) i
  simp only [one_mul] at together
  rw [Finset.sum_sub_distrib, together, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel card_ne, sub_self]

end boundary

/-! ### The same weight -/

section draw

variable {Someone Want : Type*} [Fintype Someone] [DecidableEq Someone]

/-- Where what I do is left to chance, how good it is by a want is the chance that this is done. -/
def chanceOf (want : Want) (chances : Want → ℝ) : ℝ := chances want

/-- What someone wants has the same weight, whoever they are and whatever the others want: if `i` in one
situation and `j` in another want the same, and come to want the same other thing, this adds the same to its
chance. -/
def SameWeight (act : (Someone → Want) → Want → ℝ) : Prop :=
  ∀ (i j : Someone) (wants wants' : Someone → Want) (something : Want), wants i = wants' j →
    weight chanceOf act i wants something = weight chanceOf act j wants' something

omit [Fintype Someone] in
/-- This contains that no line is drawn. -/
theorem no_line_of_same {act : (Someone → Want) → Want → ℝ} (same : SameWeight act) (i j : Someone) :
    ¬ LineBetween chanceOf act i j := by
  have notBefore : ∀ i j, ¬ PutBefore chanceOf act i j := by
    rintro i j ⟨wants, something, more⟩
    refine absurd (same j i (wants ∘ Equiv.swap i j) wants something ?_) (ne_of_lt more)
    rw [comp_apply, Equiv.swap_apply_right]
  exact fun line => (line_iff.1 line).elim (notBefore i j) (notBefore j i)

/-- Then what I do is the even mixture of what I would do if all wanted what the first wants, what the second
wants, and so on. -/
theorem even_mixture {act : (Someone → Want) → Want → ℝ} (same : SameWeight act)
    (wants : Someone → Want) (x : Want) :
    Fintype.card Someone * act wants x = ∑ i, act (fun _ => wants i) x := by
  rcases isEmpty_or_nonempty Someone with empty | ⟨⟨someone⟩⟩
  · rw [Fintype.card_eq_zero, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
  -- everyone wants `x` at first, and one after the other comes to want what they want in the end; `loss w` is
  -- what this takes from the chance of `x` if it is `w`
  let loss : Want → ℝ := fun w => act (fun _ => x) x - act (update (fun _ => x) someone w) x
  have steps : ∀ (goal : Someone → Want) (changed : Finset Someone),
      act (fun k => if k ∈ changed then goal k else x) x =
        act (fun _ => x) x - ∑ i ∈ changed, loss (goal i) := by
    intro goal changed
    induction changed using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false, Finset.sum_empty, sub_zero]
    | insert i changed fresh ih =>
      set before : Someone → Want := fun k => if k ∈ changed then goal k else x with before_def
      have next : (fun k => if k ∈ insert i changed then goal k else x) = update before i (goal i) := by
        funext k
        by_cases h : k = i
        · subst h
          simp only [Finset.mem_insert_self, ite_true, update_self]
        · simp only [before_def, Finset.mem_insert, h, false_or, ne_eq, not_false_eq_true, update_of_ne]
      -- the step back, from `goal i` to `x`, adds the same to the chance of `x` for `i` here and for
      -- `someone` at the start
      have back := same i someone (update before i (goal i)) (update (fun _ => x) someone (goal i)) x
        (by rw [update_self, update_self])
      have here : update before i x = before := by
        rw [show x = before i by simp only [before_def, fresh, ite_false], update_eq_self]
      have start : update (fun _ : Someone => x) someone x = fun _ => x := update_eq_self _ _
      unfold weight chanceOf at back
      rw [update_idem, update_idem, here, start] at back
      rw [next, Finset.sum_insert fresh]
      linarith
  have all : ∀ goal : Someone → Want, act goal x = act (fun _ => x) x - ∑ i, loss (goal i) := by
    intro goal
    have h := steps goal Finset.univ
    simp only [Finset.mem_univ, ite_true] at h
    exact h
  have one : ∀ w, act (fun _ => w) x = act (fun _ => x) x - Fintype.card Someone * loss w := by
    intro w
    rw [all fun _ => w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => one (wants i), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, all wants, mul_sub]

/-- **Proposition 6.** If moreover what all want is done where all want the same, then everyone gets their way
with chance 1/n: the chance of an outcome is the part of the n who want it. -/
theorem even_draw [Nonempty Someone] [DecidableEq Want] {act : (Someone → Want) → Want → ℝ}
    (same : SameWeight act) (unanimous : ∀ w x, act (fun _ => w) x = if w = x then 1 else 0)
    (wants : Someone → Want) (x : Want) :
    act wants x = (Finset.univ.filter fun i => wants i = x).card / Fintype.card Someone := by
  have card_ne : (Fintype.card Someone : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have mixture := even_mixture same wants x
  rw [Finset.sum_congr rfl fun i _ => unanimous (wants i) x, Finset.sum_boole] at mixture
  rw [eq_div_iff card_ne, mul_comm, mixture]

end draw

end AgencyAndTheShould
