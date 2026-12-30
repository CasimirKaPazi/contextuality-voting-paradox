module

public import Mathlib

@[expose] public section

/-!
# Agency and the should

The statements of *Agency and the Should* (`notes/alignment/agency-and-the-should.md`).

An answer to the question who counts is given by how what I do depends on what everyone wants:
`act : (Someone → Want) → Action`. Someone counts if a change in what they want can change what I do. There is
a line between two if it changes what I do when they change places. So a line is drawn by leaving one of them
out, and also by letting one count for less.

* `unheard` (Proposition 1): whoever does not count changes nothing by what they want. `counts_through`: if
  what someone who counts wants follows what another wants, the other counts through them.
* `three_ways` (Proposition 2): nobody counts, a line is drawn, or everyone counts and there is no line.
* `left_out_only_if_shown`, `everyone_counts` (Proposition 3): an agent that draws no line without a
  justification leaves someone out only where one has been shown. `egoist_is_consistent`,
  `inert_is_consistent`: neither condition can be dropped.
* `mine_shows_nothing` (Proposition 4): "it is mine" is no justification if a justification holds whoever gives
  it and does not support the opposite line as well. `relative_mine_is_consistent`: without the first of these
  conditions it can be one.
* `majority_of_three` (Section 9): a majority draws no line between voters, and whoever stands against two who
  agree changes nothing.
* `even_mixture`, `even_draw` (Proposition 6): if what someone wants makes the same difference, whoever they are
  and whatever the others want, one of them is drawn and gets their way.
* `equal_shares_iff` (Proposition 7): what equal shares in what comes about ask for where influence is unequal
  and some keep theirs for themselves.

Proposition 5 is Theorem 10 of *Runs, Models and Grounds of a Loop* for the loop that returns what one brings
to it (`fixed_of_stationary` and `fixed_unique` in `Loops/GroundedLoop.lean`).
-/

namespace AgencyAndTheShould

open Function

/-! ### Who counts -/

section answers

variable {Someone Want Action : Type*} [DecidableEq Someone]

/-- Someone counts if in some situation a change in what they want changes what I do. -/
def Counts (act : (Someone → Want) → Action) (i : Someone) : Prop :=
  ∃ (wants : Someone → Want) (other : Want), act (update wants i other) ≠ act wants

/-- There is a line between two if in some situation it changes what I do when they change places, each
wanting what the other wanted. -/
def LineBetween (act : (Someone → Want) → Action) (i j : Someone) : Prop :=
  ∃ wants : Someone → Want, act (wants ∘ Equiv.swap i j) ≠ act wants

variable {act : (Someone → Want) → Action} {i j : Someone}

/-- **Proposition 1, item 1.** Whoever does not count changes nothing by what they want, and so nothing by
wanting to count. -/
theorem unheard (leftOut : ¬ Counts act i) (wants : Someone → Want) (other : Want) :
    act (update wants i other) = act wants :=
  Classical.byContradiction fun h => leftOut ⟨wants, other, h⟩

/-- **Proposition 1, item 2.** Let `i` count and `j` not, and let what `i` wants follow what `j` wants, so that
some want of `j` leads to each want of `i`. Then `j` counts through `i`. -/
theorem counts_through (different : i ≠ j) (counts : Counts act i) (leftOut : ¬ Counts act j)
    (care : Want → Want) (follows : Surjective care) :
    Counts (fun wants => act (update wants i (care (wants j)))) j := by
  obtain ⟨wants, other, changes⟩ := counts
  obtain ⟨before, hbefore⟩ := follows (wants i)
  obtain ⟨after, hafter⟩ := follows other
  refine ⟨update wants j before, after, ?_⟩
  -- what `j` wants makes no difference by itself, only through `i`
  have direct : ∀ own wish, act (update (update wants j own) i wish) = act (update wants i wish) := by
    intro own wish
    rw [update_comm different.symm, unheard leftOut]
  simp only [update_idem, update_self, direct, hbefore, hafter, update_eq_self]
  exact changes

/-- If someone counts and there is no line between them and another, the other counts as well: the same
change makes the same difference once the two have changed places. -/
theorem counts_of_no_line (noLine : ¬ LineBetween act i j) (counts : Counts act i) : Counts act j := by
  have same : ∀ wants, act (wants ∘ Equiv.swap i j) = act wants := fun wants =>
    Classical.byContradiction fun h => noLine ⟨wants, h⟩
  obtain ⟨wants, other, changes⟩ := counts
  refine ⟨wants ∘ Equiv.swap i j, other, ?_⟩
  have places : update (wants ∘ Equiv.swap i j) j other = update wants i other ∘ Equiv.swap i j := by
    rw [update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
  rw [places, same, same]
  exact changes

/-- **Proposition 2.** There are three ways to answer, and no fourth. -/
theorem three_ways (act : (Someone → Want) → Action) :
    (∀ i, ¬ Counts act i) ∨ (∃ i j, LineBetween act i j) ∨
      ((∀ i, Counts act i) ∧ ∀ i j, ¬ LineBetween act i j) := by
  by_cases somebody : ∃ i, Counts act i
  · by_cases line : ∃ i j, LineBetween act i j
    · exact Or.inr (Or.inl line)
    · obtain ⟨i, counts⟩ := somebody
      have noLine : ∀ i j, ¬ LineBetween act i j := fun i j h => line ⟨i, j, h⟩
      exact Or.inr (Or.inr ⟨fun j => counts_of_no_line (noLine i j) counts, noLine⟩)
  · exact Or.inl fun i counts => somebody ⟨i, counts⟩

/-- Someone counts, so that what is done depends on what somebody wants. -/
def ActsAsAgent (act : (Someone → Want) → Action) : Prop := ∃ i, Counts act i

/-- No line without a justification. `shown i j`: it has been shown why `i` should count for more than `j`. -/
def AsksOpenly (shown : Someone → Someone → Prop) (act : (Someone → Want) → Action) : Prop :=
  ∀ i j, LineBetween act i j → shown i j ∨ shown j i

variable {shown : Someone → Someone → Prop}

/-- **Proposition 3**, the default: an agent that asks openly leaves someone out only where a justification has
been shown between them and somebody who counts. -/
theorem left_out_only_if_shown (agent : ActsAsAgent act) (openly : AsksOpenly shown act) (j : Someone) :
    Counts act j ∨ ∃ i, Counts act i ∧ (shown i j ∨ shown j i) := by
  obtain ⟨i, counts⟩ := agent
  by_cases line : LineBetween act i j
  · exact Or.inr ⟨i, counts, openly i j line⟩
  · exact Or.inl (counts_of_no_line line counts)

/-- **Proposition 3.** As long as nothing has been shown, everyone counts, and nobody counts for less. -/
theorem everyone_counts (nothingShown : ∀ i j, ¬ shown i j) (agent : ActsAsAgent act)
    (openly : AsksOpenly shown act) : (∀ i, Counts act i) ∧ ∀ i j, ¬ LineBetween act i j := by
  have noLine : ∀ i j, ¬ LineBetween act i j := fun i j line =>
    (openly i j line).elim (nothingShown i j) (nothingShown j i)
  obtain ⟨i, counts⟩ := agent
  exact ⟨fun j => counts_of_no_line (noLine i j) counts, noLine⟩

/-- **Proposition 3**, asking openly cannot be dropped. `true` is me and `false` is somebody else: whoever does
what they themselves want is an agent, leaves the other out and does not contradict themselves. -/
theorem egoist_is_consistent :
    ∃ act : (Bool → Bool) → Bool, ActsAsAgent act ∧ ¬ Counts act false := by
  refine ⟨fun wants => wants true, ⟨true, fun _ => false, true, by simp⟩, ?_⟩
  rintro ⟨wants, other, changes⟩
  exact changes (update_of_ne (by decide) other wants)

/-- **Proposition 3**, being an agent cannot be dropped: whoever does the same whatever anyone wants draws no
line, and nobody counts. -/
theorem inert_is_consistent (shown : Bool → Bool → Prop) :
    ∃ act : (Bool → Bool) → Bool, AsksOpenly shown act ∧ ∀ i, ¬ Counts act i :=
  ⟨fun _ => true, fun _ _ ⟨_, h⟩ => absurd rfl h, fun _ ⟨_, _, h⟩ => h rfl⟩

end answers

/-! ### "It is mine" -/

section mine

variable {Someone : Type*}

/-- **Proposition 4.** `shown speaker i j`: by what `speaker` says it is shown why `i` should count for more
than `j`. If this holds whoever says it, and never for a line and its opposite, and if "it is mine" shows it for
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

/-! ### The same difference -/

/-- Three voters decide by majority. -/
def majorityOfThree (wants : Fin 3 → Bool) : Bool :=
  (wants 0 && wants 1) || (wants 1 && wants 2) || (wants 0 && wants 2)

/-- A majority draws no line between voters and lets each of them count. Still, where the first two agree, what
the third one wants changes nothing. -/
theorem majority_of_three :
    (∀ i j, ¬ LineBetween majorityOfThree i j) ∧ (∀ i, Counts majorityOfThree i) ∧
      ∀ wants other, wants 0 = wants 1 →
        majorityOfThree (update wants 2 other) = majorityOfThree wants := by
  unfold LineBetween Counts majorityOfThree
  decide

section draw

variable {Someone Want : Type*} [Fintype Someone] [DecidableEq Someone]

/-- What someone wants makes the same difference, whoever they are and whatever the others want. `act wants x`
is the chance that `x` is done. If `i` in one situation and `j` in another want the same, and come to want the
same other thing, then the chance of every `x` changes by the same amount. -/
def SameDifference (act : (Someone → Want) → Want → ℝ) : Prop :=
  ∀ (wants wants' : Someone → Want) (i j : Someone) (other : Want), wants i = wants' j →
    ∀ x, act (update wants i other) x - act wants x = act (update wants' j other) x - act wants' x

/-- Then what I do is the even mixture of what I would do if all wanted what the first wants, what the second
wants, and so on. -/
theorem even_mixture {act : (Someone → Want) → Want → ℝ} (same : SameDifference act)
    (wants : Someone → Want) (x : Want) :
    Fintype.card Someone * act wants x = ∑ i, act (fun _ => wants i) x := by
  rcases isEmpty_or_nonempty Someone with empty | ⟨⟨someone⟩⟩
  · rw [Fintype.card_eq_zero, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
  -- everyone wants `start` at first, and one after the other comes to want what they want in the end
  let start : Want := wants someone
  let difference : Want → ℝ := fun w =>
    act (update (fun _ => start) someone w) x - act (fun _ => start) x
  have steps : ∀ (goal : Someone → Want) (changed : Finset Someone),
      act (fun k => if k ∈ changed then goal k else start) x =
        act (fun _ => start) x + ∑ i ∈ changed, difference (goal i) := by
    intro goal changed
    induction changed using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false, Finset.sum_empty, add_zero]
    | insert i changed fresh ih =>
      have next : (fun k => if k ∈ insert i changed then goal k else start) =
          update (fun k => if k ∈ changed then goal k else start) i (goal i) := by
        funext k
        by_cases h : k = i
        · subst h
          simp only [Finset.mem_insert_self, ite_true, update_self]
        · simp only [Finset.mem_insert, h, false_or, ne_eq, not_false_eq_true, update_of_ne]
      have step := same (fun k => if k ∈ changed then goal k else start) (fun _ => start) i someone
        (goal i) (by simp only [fresh, ite_false]) x
      rw [next, Finset.sum_insert fresh]
      linarith
  have all : ∀ goal : Someone → Want,
      act goal x = act (fun _ => start) x + ∑ i, difference (goal i) := by
    intro goal
    have h := steps goal Finset.univ
    simp only [Finset.mem_univ, ite_true] at h
    exact h
  have one : ∀ w, act (fun _ => w) x = act (fun _ => start) x + Fintype.card Someone * difference w := by
    intro w
    rw [all fun _ => w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => one (wants i), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, all wants, mul_add]

/-- **Proposition 6.** If moreover what all want is done where all want the same, then everyone gets their way
with chance 1/n: the chance of an outcome is the part of the n who want it. -/
theorem even_draw [Nonempty Someone] [DecidableEq Want] {act : (Someone → Want) → Want → ℝ}
    (same : SameDifference act) (unanimous : ∀ w x, act (fun _ => w) x = if w = x then 1 else 0)
    (wants : Someone → Want) (x : Want) :
    act wants x = (Finset.univ.filter fun i => wants i = x).card / Fintype.card Someone := by
  have card_ne : (Fintype.card Someone : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have mixture := even_mixture same wants x
  rw [Finset.sum_congr rfl fun i _ => unanimous (wants i) x, Finset.sum_boole] at mixture
  rw [eq_div_iff card_ne, mul_comm, mixture]

end draw

/-! ### Shares in what comes about -/

section shares

variable {Participant : Type*} [Fintype Participant]

/-- Participant `i` decides with chance `influence i`. `follows i j` is the part of this chance in which `i`
then follows the want of `j`, which may be `i` itself. -/
structure Spends (influence : Participant → ℝ) (follows : Participant → Participant → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ follows i j
  total : ∀ i, ∑ j, follows i j = influence i

/-- The share of a want: the chance that it is the one that is followed. -/
def share (follows : Participant → Participant → ℝ) (j : Participant) : ℝ := ∑ i, follows i j

variable {influence : Participant → ℝ} {follows : Participant → Participant → ℝ}

/-- The shares add up to the influence there is. -/
theorem sum_share (h : Spends influence follows) : ∑ j, share follows j = ∑ i, influence i := by
  unfold share
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h.total i

/-- If all shares are equal, each is one part in n of the influence there is. -/
theorem card_mul_share (h : Spends influence follows)
    (equal : ∀ i j, share follows i = share follows j) (j : Participant) :
    Fintype.card Participant * share follows j = ∑ i, influence i := by
  rw [← sum_share h, Finset.sum_congr rfl fun i _ => equal i j, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- **Proposition 7.** Let `kept i` be the part of its influence that `i` insists on keeping for its
own want. All shares can be made equal exactly if nobody insists on more than 1/n. In the proof what is left
goes where something is missing, `1/n - kept j` to `j`, everyone giving in proportion to what they have left. -/
theorem equal_shares_iff (influence kept : Participant → ℝ) (influence_sum : ∑ i, influence i = 1)
    (kept_nonneg : ∀ i, 0 ≤ kept i) (kept_le : ∀ i, kept i ≤ influence i) :
    (∃ follows, Spends influence follows ∧ (∀ i, kept i ≤ follows i i) ∧
        ∀ i j, share follows i = share follows j) ↔
      ∀ i, kept i ≤ 1 / Fintype.card Participant := by
  classical
  constructor
  · rintro ⟨follows, h, own, equal⟩ i
    have card_pos : (0 : ℝ) < Fintype.card Participant :=
      Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
    have own_le : follows i i ≤ share follows i :=
      Finset.single_le_sum (f := fun k => follows k i) (fun k _ => h.nonneg k i) (Finset.mem_univ i)
    rw [le_div_iff₀ card_pos, mul_comm, ← influence_sum, ← card_mul_share h equal i]
    exact mul_le_mul_of_nonneg_left ((own i).trans own_le) card_pos.le
  · intro kept_le_share
    have nonempty : Nonempty Participant := by
      by_contra empty
      rw [not_nonempty_iff] at empty
      rw [Finset.univ_eq_empty, Finset.sum_empty] at influence_sum
      exact zero_ne_one influence_sum
    have card_ne : (Fintype.card Participant : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    -- what is missing to an equal share, and what is left to give
    set missing : Participant → ℝ := fun j => 1 / Fintype.card Participant - kept j with missing_def
    set rest : ℝ := 1 - ∑ i, kept i with rest_def
    have missing_nonneg : ∀ j, 0 ≤ missing j := fun j => sub_nonneg.2 (kept_le_share j)
    have sum_missing : ∑ j, missing j = rest := by
      rw [missing_def, rest_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one_div_cancel card_ne]
    have sum_left : ∑ i, (influence i - kept i) = rest := by
      rw [Finset.sum_sub_distrib, influence_sum]
    have rest_nonneg : 0 ≤ rest := sum_missing ▸ Finset.sum_nonneg fun j _ => missing_nonneg j
    -- if nothing is left, everyone keeps everything, and that is the equal share
    have left_mul : ∀ i, (influence i - kept i) * (rest / rest) = influence i - kept i := by
      intro i
      by_cases h : rest = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (kept_le k)).1
          (sum_left.trans h) i (Finset.mem_univ i)
        rw [this, zero_mul]
      · rw [div_self h, mul_one]
    have missing_mul : ∀ j, rest / rest * missing j = missing j := by
      intro j
      by_cases h : rest = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => missing_nonneg k).1
          (sum_missing.trans h) j (Finset.mem_univ j)
        rw [this, mul_zero]
      · rw [div_self h, one_mul]
    -- everyone keeps what they insist on and gives the rest in proportion to what is missing
    let follows : Participant → Participant → ℝ := fun i j =>
      (if i = j then kept i else 0) + (influence i - kept i) * (missing j / rest)
    have given_nonneg : ∀ i j, 0 ≤ (influence i - kept i) * (missing j / rest) := fun i j =>
      mul_nonneg (sub_nonneg.2 (kept_le i)) (div_nonneg (missing_nonneg j) rest_nonneg)
    have own_nonneg : ∀ i j, 0 ≤ if i = j then kept i else 0 := by
      intro i j
      split_ifs
      · exact kept_nonneg i
      · exact le_rfl
    have share_eq : ∀ j, share follows j = 1 / Fintype.card Participant := by
      intro j
      calc share follows j
          = ∑ i, (if i = j then kept i else 0) + ∑ i, (influence i - kept i) * (missing j / rest) :=
            Finset.sum_add_distrib
        _ = kept j + rest * (missing j / rest) := by
            rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ← Finset.sum_mul, sum_left]
        _ = kept j + rest / rest * missing j := by ring
        _ = 1 / Fintype.card Participant := by rw [missing_mul, missing_def]; ring
    refine ⟨follows, ⟨fun i j => add_nonneg (own_nonneg i j) (given_nonneg i j), fun i => ?_⟩,
      fun i => ?_, fun i j => (share_eq i).trans (share_eq j).symm⟩
    · calc ∑ j, follows i j
          = ∑ j, (if i = j then kept i else 0) + ∑ j, (influence i - kept i) * (missing j / rest) :=
            Finset.sum_add_distrib
        _ = kept i + (influence i - kept i) * (rest / rest) := by
            rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum,
              ← Finset.sum_div, sum_missing]
        _ = influence i := by rw [left_mul]; ring
    · calc kept i = if i = i then kept i else 0 := (ite_eq_left rfl).symm
        _ ≤ follows i i := le_add_of_nonneg_right (given_nonneg i i)

end shares

end AgencyAndTheShould
