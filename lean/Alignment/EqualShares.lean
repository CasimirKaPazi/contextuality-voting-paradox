module

public import Mathlib

@[expose] public section

/-!
# Equal shares under unequal influence

The statements of *Equal Shares under Unequal Influence*
(`notes/alignment/equal-shares-unequal-influence.md`).

Participant `i` decides with chance `influence i` and then follows its own want or, out of regard, another's.
The *share* of a want is the chance that it is followed. `kept i` is the part of its influence that `i` keeps for
its own want, whatever the others do.

* `can_be_brought_about` (Proposition 1): shares that add up to the influence there is can be brought about
  exactly if nobody's share is smaller than what they keep. `equal_shares_iff`: all shares can be made equal
  exactly if nobody keeps more than 1/n.
* `level_exists`, `level_unique` (Proposition 2): if something is left to give, there is exactly one level at which
  the larger of `kept i` and the level, taken for every `i`, add up to the influence there is.
  `level_can_be_brought_about`: these shares can be brought about. `nothing_lifts_the_least`: no others make the
  smallest share larger.
-/

namespace EqualShares

variable {Participant : Type*} [Fintype Participant]

/-! ### What can be brought about -/

/-- Participant `i` decides with chance `influence i`. `follows i j` is the part of this chance in which `i`
then follows the want of `j`, which may be `i` itself. -/
structure Spends (influence : Participant → ℝ) (follows : Participant → Participant → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ follows i j
  total : ∀ i, ∑ j, follows i j = influence i

/-- The share of a want: the chance that it is the one that is followed. -/
def share (follows : Participant → Participant → ℝ) (j : Participant) : ℝ := ∑ i, follows i j

/-- The shares `target` can be brought about if there is a way to spend the influence that leads to them, while
everyone keeps for their own want what they keep. -/
def CanBeBroughtAbout (influence kept target : Participant → ℝ) : Prop :=
  ∃ follows, Spends influence follows ∧ (∀ i, kept i ≤ follows i i) ∧ ∀ j, share follows j = target j

variable {influence kept target : Participant → ℝ} {follows : Participant → Participant → ℝ}

/-- The shares add up to the influence there is. -/
theorem sum_share (h : Spends influence follows) : ∑ j, share follows j = ∑ i, influence i := by
  unfold share
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h.total i

/-- Nobody's share is smaller than what they keep. -/
theorem kept_le_target (possible : CanBeBroughtAbout influence kept target) (i : Participant) :
    kept i ≤ target i := by
  obtain ⟨follows, h, own, reached⟩ := possible
  rw [← reached i]
  exact (own i).trans
    (Finset.single_le_sum (f := fun k => follows k i) (fun k _ => h.nonneg k i) (Finset.mem_univ i))

/-- **Proposition 1.** Shares that add up to the influence there is can be brought about exactly if nobody's
share is smaller than what they keep. In the proof what is left goes where something is missing, everyone giving
in proportion to what they have left. -/
theorem can_be_brought_about (kept_nonneg : ∀ i, 0 ≤ kept i) (kept_le : ∀ i, kept i ≤ influence i)
    (sum_target : ∑ j, target j = ∑ i, influence i) :
    CanBeBroughtAbout influence kept target ↔ ∀ i, kept i ≤ target i := by
  classical
  refine ⟨kept_le_target, fun enough => ?_⟩
  -- what is missing to the shares, and what is left to give, are the same in all
  set missing : Participant → ℝ := fun j => target j - kept j with missing_def
  set rest : ℝ := ∑ i, influence i - ∑ i, kept i with rest_def
  have missing_nonneg : ∀ j, 0 ≤ missing j := fun j => sub_nonneg.2 (enough j)
  have sum_missing : ∑ j, missing j = rest := by
    rw [missing_def, rest_def, Finset.sum_sub_distrib, sum_target]
  have sum_left : ∑ i, (influence i - kept i) = rest := by rw [Finset.sum_sub_distrib]
  have rest_nonneg : 0 ≤ rest := sum_missing ▸ Finset.sum_nonneg fun j _ => missing_nonneg j
  -- if nothing is left, everyone keeps everything, and nothing is missing either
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
  -- everyone keeps what they keep and gives the rest in proportion to what is missing
  let follows : Participant → Participant → ℝ := fun i j =>
    (if i = j then kept i else 0) + (influence i - kept i) * (missing j / rest)
  have given_nonneg : ∀ i j, 0 ≤ (influence i - kept i) * (missing j / rest) := fun i j =>
    mul_nonneg (sub_nonneg.2 (kept_le i)) (div_nonneg (missing_nonneg j) rest_nonneg)
  have own_nonneg : ∀ i j, 0 ≤ if i = j then kept i else 0 := by
    intro i j
    split_ifs
    · exact kept_nonneg i
    · exact le_rfl
  refine ⟨follows, ⟨fun i j => add_nonneg (own_nonneg i j) (given_nonneg i j), fun i => ?_⟩, fun i => ?_,
    fun j => ?_⟩
  · calc ∑ j, follows i j
        = ∑ j, (if i = j then kept i else 0) + ∑ j, (influence i - kept i) * (missing j / rest) :=
          Finset.sum_add_distrib
      _ = kept i + (influence i - kept i) * (rest / rest) := by
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum, ← Finset.sum_div,
            sum_missing]
      _ = influence i := by rw [left_mul]; ring
  · calc kept i = if i = i then kept i else 0 := (ite_eq_left rfl).symm
      _ ≤ follows i i := le_add_of_nonneg_right (given_nonneg i i)
  · calc share follows j
        = ∑ i, (if i = j then kept i else 0) + ∑ i, (influence i - kept i) * (missing j / rest) :=
          Finset.sum_add_distrib
      _ = kept j + rest * (missing j / rest) := by
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ← Finset.sum_mul, sum_left]
      _ = kept j + rest / rest * missing j := by ring
      _ = target j := by rw [missing_mul, missing_def]; ring

/-- **Proposition 1, equal shares.** All shares can be made equal exactly if nobody keeps more than 1/n. -/
theorem equal_shares_iff (influence_sum : ∑ i, influence i = 1) (kept_nonneg : ∀ i, 0 ≤ kept i)
    (kept_le : ∀ i, kept i ≤ influence i) :
    (∃ follows, Spends influence follows ∧ (∀ i, kept i ≤ follows i i) ∧
        ∀ i j, share follows i = share follows j) ↔
      ∀ i, kept i ≤ 1 / Fintype.card Participant := by
  have nonempty : Nonempty Participant := by
    by_contra empty
    rw [not_nonempty_iff] at empty
    rw [Finset.univ_eq_empty, Finset.sum_empty] at influence_sum
    exact zero_ne_one influence_sum
  have card_ne : (Fintype.card Participant : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have sum_equal : ∑ _j : Participant, (1 / Fintype.card Participant : ℝ) = ∑ i, influence i := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel card_ne, influence_sum]
  rw [← can_be_brought_about kept_nonneg kept_le sum_equal]
  constructor
  · rintro ⟨follows, h, own, equal⟩
    refine ⟨follows, h, own, fun j => ?_⟩
    rw [eq_div_iff card_ne, mul_comm, ← influence_sum, ← sum_share h, Finset.sum_congr rfl fun i _ => equal i j,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rintro ⟨follows, h, own, reached⟩
    exact ⟨follows, h, own, fun i j => (reached i).trans (reached j).symm⟩

/-! ### Levelling from below -/

/-- Whoever keeps less than `level` is lifted to it. -/
def lifted (kept : Participant → ℝ) (level : ℝ) (i : Participant) : ℝ := max (kept i) level

/-- **Proposition 2, existence.** Whatever is left to give, there is a level that uses it up. In the proof a group
`top` keeps what it keeps and the others divide the rest evenly, and the group is chosen so that this gives them
the least. Then nobody is in the wrong part: moving anyone would give the others less. -/
theorem level_exists [Nonempty Participant] (kept : Participant → ℝ) (total : ℝ)
    (sum_kept : ∑ i, kept i ≤ total) : ∃ level, ∑ i, lifted kept level i = total := by
  classical
  -- `part top` is what each of the others gets if those in `top` keep what they keep
  let size : Finset Participant → ℝ := fun top => Fintype.card Participant - top.card
  let part : Finset Participant → ℝ := fun top => (total - ∑ i ∈ top, kept i) / size top
  have size_pos : ∀ top : Finset Participant, top ≠ Finset.univ → 0 < size top := by
    intro top proper
    exact sub_pos.2 (Nat.cast_lt.2 (Finset.card_lt_univ_of_notMem
      (not_forall.1 fun all => proper (Finset.eq_univ_iff_forall.2 all)).choose_spec))
  obtain ⟨top, proper, least⟩ := Finset.exists_min_image
    (Finset.univ.filter fun top : Finset Participant => top ≠ Finset.univ) part
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.univ_nonempty.ne_empty.symm⟩⟩
  replace proper : top ≠ Finset.univ := (Finset.mem_filter.1 proper).2
  replace least : ∀ other : Finset Participant, other ≠ Finset.univ → part top ≤ part other := fun other h =>
    least other (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have uses_up : part top * size top = total - ∑ i ∈ top, kept i := div_mul_cancel₀ _ (size_pos top proper).ne'
  have inside : ∀ i ∈ top, part top ≤ kept i := by
    intro i mem
    have proper' : top.erase i ≠ Finset.univ := fun h => Finset.notMem_erase i top (h ▸ Finset.mem_univ i)
    have size_eq : size (top.erase i) = size top + 1 := by
      have := Finset.card_erase_add_one mem
      simp only [size, ← this, Nat.cast_add, Nat.cast_one]
      ring
    have sum_eq := Finset.sum_erase_add top kept mem
    have h := least _ proper'
    rw [le_div_iff₀ (size_pos _ proper'), size_eq] at h
    linarith
  have outside : ∀ i ∉ top, kept i ≤ part top := by
    intro i notMem
    have size_eq : size (insert i top) = size top - 1 := by
      simp only [size, Finset.card_insert_of_notMem notMem, Nat.cast_add, Nat.cast_one]
      ring
    have sum_eq := Finset.sum_insert (f := kept) notMem
    by_cases all : insert i top = Finset.univ
    · have one : size top = 1 := by
        have : size (insert i top) = 0 := by simp only [size, all, Finset.card_univ, sub_self]
        linarith
      rw [all] at sum_eq
      rw [one, mul_one] at uses_up
      linarith
    · have h := least _ all
      rw [le_div_iff₀ (size_pos _ all), size_eq, sum_eq] at h
      linarith
  refine ⟨part top, ?_⟩
  unfold lifted
  rw [← Finset.sum_add_sum_compl top, Finset.sum_congr rfl fun i mem => max_eq_left (inside i mem),
    Finset.sum_congr rfl fun i mem => max_eq_right (outside i (Finset.mem_compl.1 mem)), Finset.sum_const,
    Finset.card_compl, nsmul_eq_mul, Nat.cast_sub (Finset.card_le_univ top), mul_comm]
  linarith

/-- If something is left to give, somebody is lifted. -/
theorem somebody_is_lifted {total level : ℝ} (left : ∑ i, kept i < total)
    (uses_up : ∑ i, lifted kept level i = total) : ∃ i, kept i < level := by
  by_contra nobody
  refine left.ne ?_
  rw [← uses_up]
  exact Finset.sum_congr rfl fun i _ => (max_eq_left (not_lt.1 fun h => nobody ⟨i, h⟩)).symm

/-- **Proposition 2, uniqueness.** If something is left to give, there is only one such level. -/
theorem level_unique {total level level' : ℝ} (left : ∑ i, kept i < total)
    (uses_up : ∑ i, lifted kept level i = total) (uses_up' : ∑ i, lifted kept level' i = total) :
    level = level' := by
  -- a higher level would use up more
  have higher : ∀ {low high : ℝ}, low < high → ∑ i, lifted kept low i = total →
      ∑ i, lifted kept high i ≠ total := by
    intro low high lower uses_up_low
    obtain ⟨i, below⟩ := somebody_is_lifted left uses_up_low
    have more : lifted kept low i < lifted kept high i := by
      unfold lifted
      rw [max_eq_right below.le, max_eq_right (below.trans lower).le]
      exact lower
    exact (uses_up_low ▸ Finset.sum_lt_sum (fun k _ => max_le_max le_rfl lower.le)
      ⟨i, Finset.mem_univ i, more⟩).ne'
  rcases lt_trichotomy level level' with h | h | h
  · exact absurd uses_up' (higher h uses_up)
  · exact h
  · exact absurd uses_up (higher h uses_up')

/-- **Proposition 2.** The shares lifted to this level can be brought about. -/
theorem level_can_be_brought_about (kept_nonneg : ∀ i, 0 ≤ kept i) (kept_le : ∀ i, kept i ≤ influence i)
    {level : ℝ} (uses_up : ∑ i, lifted kept level i = ∑ i, influence i) :
    CanBeBroughtAbout influence kept (lifted kept level) :=
  (can_be_brought_about kept_nonneg kept_le uses_up).2 fun _ => le_max_left _ _

/-- **Proposition 2.** Whatever is brought about, somebody's share is not above the level. So no other way to
spend the influence makes the smallest share larger. -/
theorem nothing_lifts_the_least {level : ℝ} (left : ∑ i, kept i < ∑ i, influence i)
    (uses_up : ∑ i, lifted kept level i = ∑ i, influence i)
    (possible : CanBeBroughtAbout influence kept target) : ∃ j, target j ≤ level := by
  by_contra nobody
  have above : ∀ j, level < target j := fun j => not_le.1 fun h => nobody ⟨j, h⟩
  obtain ⟨i, below⟩ := somebody_is_lifted left uses_up
  have more : ∑ j, lifted kept level j < ∑ j, target j :=
    Finset.sum_lt_sum (fun j _ => max_le (kept_le_target possible j) (above j).le)
      ⟨i, Finset.mem_univ i, by rw [lifted, max_eq_right below.le]; exact above i⟩
  obtain ⟨follows, h, _, reached⟩ := possible
  rw [uses_up, ← sum_share h, Finset.sum_congr rfl fun j _ => reached j] at more
  exact lt_irrefl _ more

end EqualShares
