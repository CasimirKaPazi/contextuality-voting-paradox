module

public import Mathlib
public import Strategy.TiesOfThree

@[expose] public section

/-!
# Play with memory under the rule of the mean

The statements of *The Rule of the Mean with Memory*
(`notes/strategy/strategic-information/mean-with-memory.md`), for three candidates.

The voters are given by shares: `f z`, `l z` and `k z` are the shares that rank `z` first, last, and in
the middle and above the mean of the others; `s x y` is the share that prefers `x` to `y`. The
tallies, if `z` is last in the poll, are the column `z` of `A`.

* `form_identity` (Proposition 2): on vectors with sum zero the quadratic form of `A` is
  `∑ z, ξ z ^ 2 * (l z + k z - 1/2)`.
* `ends_unique` (Proposition 3 (a)): if the form is positive there, there is at most one lottery over
  the last candidate that lies on the least tallies only.
* `gap_rate` (Proposition 3 (b)): the rate of change of the gap along the play is at most minus the
  gap, if the form is not negative.
* `liked_middle`, `disliked_middle` (Corollary 4): the form is positive if every middle candidate is
  above the mean and nobody is ranked first by a majority; it is never positive if none is.
* `only_end` (Proposition 5): in an electorate of six camps with a Condorcet winner the only end is
  the poll with that candidate last, for the matrix of tallies given as numbers.
* `winner_leads` (Proposition 6): a Condorcet winner leads at some end if one of the two others is
  approved by at most half of the voters when it is last, as arithmetic on four numbers.

From the voters (weights `p v`, utilities `u v`, the rule of the mean as `TiesOfThree.Approves`;
the matrix of tallies `T`, the shares `sh`, `fS`, `lS`, `kS` read off the utilities):

* `T_diag`, `T_off`, `sh_pair`, `sh_both`, `T_eq_A`: for strict utilities and weights of sum one the
  matrix of tallies is `A` with the diagonal `f z + k z` and `B_z = 1 + f_z - l_z`; `form_tallies`
  is Proposition 2 with these derived and not assumed.
* `tallies_six`, `only_end_six` (Proposition 5): the replies of the six camps give the matrix of
  `only_end`, and the majorities 210 to 190 and 214 to 186; the end is then the sure `c`.
* `half_of_no_middle` (Proposition 6, the last sentence): if no voter who ranks `c` last likes her
  middle candidate better than the mean, the tally of `a` or of `b` when last is at most one half;
  `winner_leads_tallies` is Proposition 6 with the tallies of the voters.
* `rests_condorcet`, `rests_cycle` (Corollary 4 (2), "a poll then rests"): if no voter likes her
  middle candidate better than the mean, some poll rests unless certain shares tie, both with a
  Condorcet winner and in a majority cycle, for any rankings. The note refers the cycle to
  Proposition 4 of *Ties of Three*, which is about three camps; the argument by a chain of
  inequalities covers every cycle.

The existence of an end and the passage from the rate to the limit (Proposition 3) are in
`Strategy/MeanMemoryPlay.lean`.
-/

namespace MeanMemory

open Finset

/-- The quadratic form and the bilinear form of a matrix. -/
def form {X : Type*} [Fintype X] (A : X → X → ℝ) (p q : X → ℝ) : ℝ := ∑ x, ∑ y, p x * A x y * q y

/-- The tallies when `z` is last. -/
def A (k f : Fin 3 → ℝ) (s : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![f 0 + k 0, s 0 2, s 0 1], ![s 1 2, f 1 + k 1, s 1 0], ![s 2 1, s 2 0, f 2 + k 2]]

/-- **Proposition 2.** The hypotheses say that two shares against each other add up to one, and that
the shares of `z` against the two others add up to `1 + f z - l z`. -/
theorem form_identity {k f l : Fin 3 → ℝ} {s : Fin 3 → Fin 3 → ℝ}
    (h01 : s 0 1 + s 1 0 = 1) (h02 : s 0 2 + s 2 0 = 1) (h12 : s 1 2 + s 2 1 = 1)
    (b0 : s 0 1 + s 0 2 = 1 + f 0 - l 0) (b1 : s 1 0 + s 1 2 = 1 + f 1 - l 1)
    (b2 : s 2 0 + s 2 1 = 1 + f 2 - l 2) {ξ : Fin 3 → ℝ} (h : ∑ z, ξ z = 0) :
    form (A k f s) ξ ξ = ∑ z, ξ z ^ 2 * (l z + k z - 1 / 2) := by
  simp only [form, A, Fin.sum_univ_three] at h ⊢
  have e2 : ξ 2 = -ξ 0 - ξ 1 := by linarith
  have l0 : l 0 = 1 + f 0 - (s 0 1 + s 0 2) := by linarith
  have l1 : l 1 = 1 + f 1 - (s 1 0 + s 1 2) := by linarith
  have l2 : l 2 = 1 + f 2 - (s 2 0 + s 2 1) := by linarith
  have s10 : s 1 0 = 1 - s 0 1 := by linarith
  have s20 : s 2 0 = 1 - s 0 2 := by linarith
  have s21 : s 2 1 = 1 - s 1 2 := by linarith
  simp only [l0, l1, l2, s10, s20, s21, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `q` is an end of the play: a lottery over the last candidate such that no lottery has lower
tallies on average against `q`. -/
def End {X : Type*} [Fintype X] (B : X → X → ℝ) (q : X → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1 ∧
    ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → form B q q ≤ form B p q

theorem form_sub {X : Type*} [Fintype X] (B : X → X → ℝ) (p q : X → ℝ) :
    form B (fun x => p x - q x) (fun x => p x - q x)
      = form B p p - form B p q - form B q p + form B q q := by
  simp only [form, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- **Proposition 3 (a).** -/
theorem ends_unique {X : Type*} [Fintype X] {B : X → X → ℝ}
    (hpos : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → ξ ≠ 0 → 0 < form B ξ ξ) {p q : X → ℝ} (hp : End B p)
    (hq : End B q) : p = q := by
  by_contra hne
  have h1 := hp.2.2 q hq.1 hq.2.1
  have h2 := hq.2.2 p hp.1 hp.2.1
  have h3 := hpos (fun x => p x - q x) (by rw [sum_sub_distrib, hp.2.1, hq.2.1, sub_self])
    (fun h => hne (funext fun x => sub_eq_zero.1 (congrFun h x)))
  rw [form_sub] at h3
  linarith

/-- **Proposition 3 (b).** While the pure lottery `e` is on the last candidate, the play moves by
`q' = e - q`, and the gap `V = form q q - form e q` changes at the rate
`form q' q + form q q' - form e q'`, which is at most `-V`. -/
theorem gap_rate {X : Type*} [Fintype X] {B : X → X → ℝ}
    (hnn : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → 0 ≤ form B ξ ξ) {e q : X → ℝ} (he : ∑ x, e x = 1)
    (hq : ∑ x, q x = 1) :
    form B (fun x => e x - q x) q + form B q (fun x => e x - q x)
      - form B e (fun x => e x - q x) ≤ -(form B q q - form B e q) := by
  have h := hnn (fun x => e x - q x) (by rw [sum_sub_distrib, he, hq, sub_self])
  rw [form_sub] at h
  have e1 : form B (fun x => e x - q x) q = form B e q - form B q q := by
    simp only [form, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have e2 : ∀ p, form B p (fun x => e x - q x) = form B p e - form B p q := fun p => by
    simp only [form, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e1, e2, e2]
  linarith

/-- **Corollary 4 (a).** If all middle candidates are above the mean (`f + l + k = 1`) and nobody is
first for half of the voters, the coefficients are positive. -/
theorem liked_middle {f l k : Fin 3 → ℝ} (h : ∀ z, f z + l z + k z = 1) (hf : ∀ z, f z < 1 / 2)
    (z : Fin 3) : 0 < l z + k z - 1 / 2 := by
  have := h z; have := hf z; linarith

/-- **Corollary 4 (b).** If no middle candidate is above the mean, the coefficients add up to a
negative number, and the form is negative for some vector with sum zero. -/
theorem disliked_middle {l : Fin 3 → ℝ} (hl : ∑ z, l z = 1) :
    ∃ ξ : Fin 3 → ℝ, ∑ z, ξ z = 0 ∧ ∑ z, ξ z ^ 2 * (l z - 1 / 2) < 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon ![1, -1, 0] (by simp [Fin.sum_univ_three])
  have h2 := hcon ![1, 0, -1] (by simp [Fin.sum_univ_three])
  have h3 := hcon ![0, 1, -1] (by simp [Fin.sum_univ_three])
  simp [Fin.sum_univ_three] at h1 h2 h3 hl
  linarith

/-- **Proposition 5.** In the electorate of six camps the tallies of `c`, `x`, `y`, when `c`, `x`, `y`
is last, are the columns of the matrix below. A lottery `q` over the last candidate that lies on the
least tallies only is the sure `c`: the poll with the Condorcet winner last is the only end. -/
theorem only_end {qc qx qy : ℝ} (hc : 0 ≤ qc) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (h1 : qc + qx + qy = 1)
    (ex : 0 < qx → 208 * qc + 274 * qx + 190 * qy ≤ 160 * qc + 214 * qx + 210 * qy ∧
      208 * qc + 274 * qx + 190 * qy ≤ 192 * qc + 186 * qx + 262 * qy)
    (ey : 0 < qy → 192 * qc + 186 * qx + 262 * qy ≤ 160 * qc + 214 * qx + 210 * qy) :
    qc = 1 ∧ qx = 0 ∧ qy = 0 := by
  have hx0 : qx = 0 := by
    by_contra h
    have hpos : 0 < qx := lt_of_le_of_ne hx (Ne.symm h)
    obtain ⟨e1, _⟩ := ex hpos
    have hypos : 0 < qy := by linarith
    have := ey hypos
    linarith
  have hy0 : qy = 0 := by
    by_contra h
    have hpos : 0 < qy := lt_of_le_of_ne hy (Ne.symm h)
    have := ey hpos
    linarith
  exact ⟨by linarith, hx0, hy0⟩

/-- **Proposition 6.** Let `c` beat `a` and `b`: the shares `sa`, `sb` that prefer `a`, `b` to `c` are
below one half. Let `Ma`, `Mb` be the tallies of `a` and `b` when they are last. If `Ma` is at most one
half, some lottery over `a` and `b` as the last candidate lies on the least tallies only, and `c`
leads there. -/
theorem winner_leads {sa sb Ma Mb : ℝ} (ha : sa < 1 / 2) (hb : sb < 1 / 2) (hM : Ma ≤ 1 / 2) :
    ∃ qa qb : ℝ, 0 ≤ qa ∧ 0 ≤ qb ∧ qa + qb = 1 ∧
      (0 < qa → qa * Ma + qb * sa ≤ qa * sb + qb * Mb) ∧
      (0 < qb → qa * sb + qb * Mb ≤ qa * Ma + qb * sa) ∧
      qa * Ma + qb * sa < qa * (1 - sb) + qb * (1 - sa) ∧
      qa * sb + qb * Mb < qa * (1 - sb) + qb * (1 - sa) := by
  rcases le_or_gt Mb sa with h1 | h1
  · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by norm_num, by intro; linarith,
      by linarith, by linarith⟩
  rcases le_or_gt Ma sb with h2 | h2
  · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by intro; linarith, by norm_num,
      by linarith, by linarith⟩
  have hD : 0 < (Mb - sa) + (Ma - sb) := by linarith
  obtain ⟨qa, qb, hqa, hqb, hsum, heq⟩ : ∃ qa qb : ℝ, 0 ≤ qa ∧ 0 ≤ qb ∧ qa + qb = 1 ∧
      qa * Ma + qb * sa = qa * sb + qb * Mb := by
    refine ⟨(Mb - sa) / ((Mb - sa) + (Ma - sb)), (Ma - sb) / ((Mb - sa) + (Ma - sb)),
      div_nonneg (by linarith) hD.le, div_nonneg (by linarith) hD.le, ?_, ?_⟩
    · rw [← add_div]; exact div_self hD.ne'
    · field_simp; ring
  have e1 : qa * Ma ≤ qa * (1 / 2) := mul_le_mul_of_nonneg_left hM hqa
  have e2 : qb * sa ≤ qb * (1 / 2) := mul_le_mul_of_nonneg_left ha.le hqb
  have e3 : 0 < qa * (1 / 2 - sb) + qb * (1 / 2 - sa) := by
    rcases hqa.lt_or_eq with h | h
    · have := mul_pos h (sub_pos.2 hb)
      have := mul_nonneg hqb (sub_nonneg.2 ha.le)
      linarith
    · have hq : qb = 1 := by linarith
      rw [← h, hq]; linarith
  refine ⟨qa, qb, hqa, hqb, hsum, fun _ => heq.le, fun _ => heq.ge, ?_, ?_⟩ <;> nlinarith

/-! ### The tallies from the voters

The voters are now given by weights `p v` and utilities `u v` as in `TiesOfThree` (`Approves`,
`tally`): with `z` last, each of the two first gets the voters who prefer it to the other, and `z`
those who like it better than the mean of the two others. -/

section Voters

open TiesOfThree Classical

variable {V : Type*} [Fintype V] (p : V → ℝ) (u : V → Fin 3 → ℝ)

/-- The matrix of tallies: the entry `(x, z)` is the tally of `x` when `z` is last. -/
noncomputable def T : Fin 3 → Fin 3 → ℝ := fun x z => tally p u z x

/-- The share that prefers `x` to `y`. -/
noncomputable def sh (x y : Fin 3) : ℝ := share p u fun w => w y < w x
/-- The share that ranks `z` first. -/
noncomputable def fS (z : Fin 3) : ℝ := share p u fun w => Top w z
/-- The share that ranks `z` last. -/
noncomputable def lS (z : Fin 3) : ℝ := share p u fun w => Bot w z
/-- The share that has `z` in the middle and likes it better than the mean of the others. -/
noncomputable def kS (z : Fin 3) : ℝ := share p u fun w => Mid w z ∧ Above w z

lemma pt_pair {a b k : ℝ} (h : a ≠ b) :
    (if b < a then k else 0) + (if a < b then k else 0) = k := by
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', not_lt.mpr h'.le]
  · simp [h', not_lt.mpr h'.le]

lemma pt_beats {a b c k : ℝ} (hb : a ≠ b) (hc : a ≠ c) :
    (if b < a then k else 0) + (if c < a then k else 0)
      = k + (if b < a ∧ c < a then k else 0) - (if a < b ∧ a < c then k else 0) := by
  rcases lt_or_gt_of_ne hb with h1 | h1 <;> rcases lt_or_gt_of_ne hc with h2 | h2 <;>
    simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]

lemma pt_diag {a b c k : ℝ} (hb : a ≠ b) (hc : a ≠ c) :
    (if b + c < 2 * a then k else 0) = (if b < a ∧ c < a then k else 0) +
      (if (¬(b < a ∧ c < a) ∧ ¬(a < b ∧ a < c)) ∧ b + c < 2 * a then k else 0) := by
  rcases lt_or_gt_of_ne hb with h1 | h1 <;> rcases lt_or_gt_of_ne hc with h2 | h2
  · have : ¬ b + c < 2 * a := by linarith
    simp [h1, h2, this, not_lt.mpr h1.le, not_lt.mpr h2.le]
  · simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
  · simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
  · have : b + c < 2 * a := by linarith
    simp [h1, h2, this, not_lt.mpr h1.le, not_lt.mpr h2.le]

/-- Strict utilities: no voter is indifferent between two candidates. -/
def Strict : Prop := ∀ v, Function.Injective (u v)

variable {p u}

lemma o1_ne (z : Fin 3) : o1 z ≠ z := by fin_cases z <;> decide
lemma o2_ne (z : Fin 3) : o2 z ≠ z := by fin_cases z <;> decide

/-- The diagonal: a candidate last is approved by those who rank it first and by those who have it
in the middle and like it better than the mean. -/
theorem T_diag (hs : Strict u) (z : Fin 3) : T p u z z = fS p u z + kS p u z := by
  unfold T tally fS kS share
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h := pt_diag (k := p v) (fun e => o1_ne z (hs v e.symm)) (fun e => o2_ne z (hs v e.symm))
    (a := u v z) (b := u v (o1 z)) (c := u v (o2 z))
  convert h using 2
  · simp [Approves, Above]
  · simp only [TiesOfThree.Top]; congr
  · simp [TiesOfThree.Top, TiesOfThree.Bot, Mid, Above]

theorem T_off {x z : Fin 3} (h : x ≠ z) : T p u x z = sh p u x (oth x z) := by
  simp [T, tally, sh, Approves, h]

/-- Two shares against each other add up to one. -/
theorem sh_pair (hs : Strict u) (hp1 : ∑ v, p v = 1) {x y : Fin 3} (h : x ≠ y) :
    sh p u x y + sh p u y x = 1 := by
  unfold sh share
  rw [← sum_add_distrib, ← hp1]
  exact sum_congr rfl fun v _ => pt_pair (fun e => h (hs v e))

/-- A candidate beats both others for those who rank it first and one for those who have it in
the middle: `B_z = 1 + f_z - l_z`. -/
theorem sh_both (hs : Strict u) (hp1 : ∑ v, p v = 1) (z : Fin 3) :
    sh p u z (o1 z) + sh p u z (o2 z) = 1 + fS p u z - lS p u z := by
  unfold sh fS lS share
  rw [← sum_add_distrib, ← hp1, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold TiesOfThree.Top TiesOfThree.Bot
  beta_reduce
  convert pt_beats (k := p v) (fun e => o1_ne z (hs v e.symm)) (fun e => o2_ne z (hs v e.symm))

/-- The matrix of tallies of the voters is the matrix `A` of the shares. -/
theorem T_eq_A (hs : Strict u) : T p u = A (kS p u) (fS p u) (sh p u) := by
  funext x z
  fin_cases x <;> fin_cases z <;>
    first
    | (rw [T_diag hs]; simp [A])
    | (rw [T_off (by decide)]; simp [A, oth])

/-- **Proposition 2, from the voters.** For strict utilities and weights of sum one, on vectors
with sum zero the quadratic form of the matrix of tallies is `∑ z, ξ z ^ 2 * (l z + k z - 1/2)`. -/
theorem form_tallies (hs : Strict u) (hp1 : ∑ v, p v = 1) {ξ : Fin 3 → ℝ} (h : ∑ z, ξ z = 0) :
    form (T p u) ξ ξ = ∑ z, ξ z ^ 2 * (lS p u z + kS p u z - 1 / 2) := by
  rw [T_eq_A hs]
  have b := sh_both hs hp1
  exact form_identity (sh_pair hs hp1 (by decide)) (sh_pair hs hp1 (by decide))
    (sh_pair hs hp1 (by decide)) (b 0) (b 1) (b 2) h

end Voters

/-! ### Proposition 5: the electorate of six camps -/

/-- The six camps of Proposition 5, by their numbers of voters. -/
def p5 : Fin 6 → ℝ := ![84, 76, 70, 66, 54, 50]
/-- Their utilities for `c = 0`, `x = 1`, `y = 2`. -/
noncomputable def u5 : Fin 6 → Fin 3 → ℝ :=
  ![![1, 3 / 4, 0], ![1, 0, 3 / 4], ![9 / 10, 1, 24 / 25], ![9 / 10, 24 / 25, 1], ![2 / 5, 1, 0],
    ![2 / 5, 0, 1]]

/-- **Proposition 5, the tallies.** The replies of the six camps by the rule of the mean give the
matrix of `only_end` (rows `c`, `x`, `y`; the column is the candidate last), and `c` beats `x` by
210 to 190 and `y` by 214 to 186. -/
theorem tallies_six :
    T p5 u5 = ![![160, 214, 210], ![208, 274, 190], ![192, 186, 262]] ∧
      sh p5 u5 0 1 = 210 ∧ sh p5 u5 1 0 = 190 ∧ sh p5 u5 0 2 = 214 ∧ sh p5 u5 2 0 = 186 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext x z
    fin_cases x <;> fin_cases z <;>
      norm_num [T, TiesOfThree.tally, TiesOfThree.share, TiesOfThree.Approves, TiesOfThree.Above,
        TiesOfThree.oth, TiesOfThree.o1, TiesOfThree.o2, Fin.sum_univ_six, p5, u5]
  all_goals norm_num [sh, TiesOfThree.share, Fin.sum_univ_six, p5, u5]

/-- **Proposition 5, from the electorate.** A lottery over the last candidate that lies on the
least tallies of the six camps only is the sure `c`. -/
theorem only_end_six {q : Fin 3 → ℝ} (h0 : ∀ z, 0 ≤ q z) (h1 : ∑ z, q z = 1)
    (hend : ∀ z, 0 < q z → ∀ x, ∑ y, T p5 u5 z y * q y ≤ ∑ y, T p5 u5 x y * q y) :
    q 0 = 1 ∧ q 1 = 0 ∧ q 2 = 0 := by
  have hT := tallies_six.1
  simp only [hT, Fin.sum_univ_three] at hend h1
  refine only_end (h0 0) (h0 1) (h0 2) h1 (fun hx => ⟨?_, ?_⟩) (fun hy => ?_)
  · have := hend 1 hx 0; simp at this; linarith
  · have := hend 1 hx 2; simp at this; linarith
  · have := hend 2 hy 0; simp at this; linarith

/-! ### Proposition 6, the last sentence, and Corollary 4 (2) -/

section Consequences

open TiesOfThree Classical

variable {V : Type*} [Fintype V] {p : V → ℝ} {u : V → Fin 3 → ℝ}

lemma share_le {P Q : (Fin 3 → ℝ) → Prop} (hp : ∀ v, 0 ≤ p v) (h : ∀ v, P (u v) → Q (u v)) :
    share p u P ≤ share p u Q :=
  sum_le_sum fun v _ => by
    by_cases hP : P (u v)
    · simp [hP, h v hP]
    · by_cases hQ : Q (u v) <;> simp [hP, hQ, hp v]

/-- A voter who ranks `z` first prefers it to `x`. -/
lemma top_pref {w : Fin 3 → ℝ} {z x : Fin 3} (hxz : x ≠ z) (h : Top w z) : w x < w z := by
  obtain ⟨h1, h2⟩ := h
  fin_cases z <;> fin_cases x <;> simp_all [o1, o2]

/-- **Proposition 6, the last sentence.** Let no voter who ranks `c = 0` last like her middle
candidate better than the mean. Then the tally of `a = 1` when it is last, or that of `b = 2`, is
at most one half. -/
theorem half_of_no_middle (hs : Strict u) (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hmid : ∀ v, TiesOfThree.Bot (u v) 0 → ∀ z, Mid (u v) z → ¬Above (u v) z) :
    T p u 1 1 ≤ 1 / 2 ∨ T p u 2 2 ≤ 1 / 2 := by
  have key : T p u 1 1 + T p u 2 2 ≤ 1 := by
    unfold T tally share
    rw [← sum_add_distrib, ← hp1]
    refine sum_le_sum fun v _ => ?_
    simp only [Approves, ite_true]
    by_cases h1 : Above (u v) 1 <;> by_cases h2 : Above (u v) 2 <;> simp only [h1, h2, ite_true,
      ite_false, add_zero, zero_add, le_refl, hp v]
    · exfalso
      simp only [Above, o1, o2, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val] at h1 h2
      have hb : TiesOfThree.Bot (u v) 0 := by
        simp only [TiesOfThree.Bot, o1, o2, Fin.isValue, Matrix.cons_val_zero]; constructor <;> linarith
      have h12 : u v 1 ≠ u v 2 := fun e => absurd (hs v e) (by decide)
      rcases lt_or_gt_of_ne h12 with h | h
      · refine hmid v hb 1 ⟨?_, ?_⟩ ?_
        · rintro ⟨-, t⟩; simp [o2] at t; linarith
        · rintro ⟨t, -⟩; simp [o1] at t; linarith
        · simpa [Above, o1, o2] using h1
      · refine hmid v hb 2 ⟨?_, ?_⟩ ?_
        · rintro ⟨-, t⟩; simp [o2] at t; linarith
        · rintro ⟨t, -⟩; simp [o1] at t; linarith
        · simpa [Above, o1, o2] using h2
  by_contra h
  push Not at h
  linarith [h.1, h.2]

/-- **Proposition 6 with the tallies.** Let `c = 0` beat `a = 1` and `b = 2`, and let the tally of
`a` or of `b` when it is last be at most one half. Then there is an end at which `c` leads: a
lottery `qa`, `qb` over `a` and `b` as the last candidate that lies on the least tallies only, with
the tally of `c` above both. -/
theorem winner_leads_tallies (hs : Strict u) (hp1 : ∑ v, p v = 1)
    (ha : sh p u 1 0 < 1 / 2) (hb : sh p u 2 0 < 1 / 2) (hM : T p u 1 1 ≤ 1 / 2 ∨ T p u 2 2 ≤ 1 / 2) :
    ∃ qa qb : ℝ, 0 ≤ qa ∧ 0 ≤ qb ∧ qa + qb = 1 ∧
      (0 < qa → qa * T p u 1 1 + qb * T p u 1 2 ≤ qa * T p u 2 1 + qb * T p u 2 2) ∧
      (0 < qb → qa * T p u 2 1 + qb * T p u 2 2 ≤ qa * T p u 1 1 + qb * T p u 1 2) ∧
      qa * T p u 1 1 + qb * T p u 1 2 < qa * T p u 0 1 + qb * T p u 0 2 ∧
      qa * T p u 2 1 + qb * T p u 2 2 < qa * T p u 0 1 + qb * T p u 0 2 := by
  -- the tallies off the diagonal are shares against the third
  have e12 : T p u 1 2 = sh p u 1 0 := T_off (by decide)
  have e21 : T p u 2 1 = sh p u 2 0 := T_off (by decide)
  have e01 : T p u 0 1 = sh p u 0 2 := T_off (by decide)
  have e02 : T p u 0 2 = sh p u 0 1 := T_off (by decide)
  have s02 : sh p u 0 2 = 1 - sh p u 2 0 := by linarith [sh_pair hs hp1 (x := 0) (y := 2) (by decide)]
  have s01 : sh p u 0 1 = 1 - sh p u 1 0 := by linarith [sh_pair hs hp1 (x := 0) (y := 1) (by decide)]
  rw [e12, e21, e01, e02, s02, s01]
  rcases hM with hM | hM
  · exact winner_leads ha hb hM
  · obtain ⟨qb, qa, h0b, h0a, hs1, c1, c2, c3, c4⟩ := winner_leads (Mb := T p u 1 1) hb ha hM
    exact ⟨qa, qb, h0a, h0b, by linarith, fun h => by linarith [c2 h], fun h => by linarith [c1 h],
      by linarith, by linarith⟩

/-- **Corollary 4 (2), a poll rests.** If no voter likes her middle candidate better than the
mean, and `a = 0` beats `b = 1` and `c = 2`, the poll (a, b, c) or the poll (a, c, b) rests, unless
the tallies tie: the share that ranks `c` first, the share that prefers `b` to `a`, the share that
ranks `b` first and the share that prefers `c` to `a` are then all equal. -/
theorem rests_condorcet (hs : Strict u) (hp : ∀ v, 0 ≤ p v)
    (hmid : ∀ v z, Mid (u v) z → ¬Above (u v) z)
    (hab : sh p u 1 0 < sh p u 0 1) (hac : sh p u 2 0 < sh p u 0 2) :
    Rests p u 0 1 2 ∨ Rests p u 0 2 1 ∨
      (fS p u 2 = sh p u 1 0 ∧ sh p u 1 0 = fS p u 1 ∧ fS p u 1 = sh p u 2 0) := by
  have hk : ∀ z, kS p u z = 0 := fun z =>
    sum_eq_zero fun v _ => ite_eq_right fun h => hmid v z h.1 h.2
  have d : ∀ z, tally p u z z = fS p u z := fun z => by
    have := T_diag (p := p) hs z; rw [hk, add_zero] at this; exact this
  have off : ∀ x z, x ≠ z → tally p u z x = sh p u x (oth x z) := fun x z h => T_off h
  have fb : fS p u 1 ≤ sh p u 1 0 := share_le hp fun v h => top_pref (by decide) h
  have fc : fS p u 2 ≤ sh p u 2 0 := share_le hp fun v h => top_pref (by decide) h
  unfold Rests
  rw [d, d, off 0 2 (by decide), off 1 2 (by decide), off 0 1 (by decide), off 2 1 (by decide)]
  simp only [oth, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases r1 : fS p u 2 < sh p u 1 0
  · exact Or.inl ⟨hab, r1⟩
  by_cases r2 : fS p u 1 < sh p u 2 0
  · exact Or.inr (Or.inl ⟨hac, r2⟩)
  push Not at r1 r2
  exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)

/-- **Corollary 4 (2), a poll rests, for a majority cycle.** If no voter likes her middle candidate
better than the mean, and `a = 0` beats `b = 1`, `b` beats `c = 2` and `c` beats `a`, one of the
polls (a, b, c), (b, c, a), (c, a, b) rests, unless the shares of first places and the shares
against the leaders tie. Any rankings are allowed, not only the three camps of a cycle. -/
theorem rests_cycle (hs : Strict u) (hp : ∀ v, 0 ≤ p v)
    (hmid : ∀ v z, Mid (u v) z → ¬Above (u v) z)
    (hab : sh p u 1 0 < sh p u 0 1) (hbc : sh p u 2 1 < sh p u 1 2) (hca : sh p u 0 2 < sh p u 2 0) :
    Rests p u 0 1 2 ∨ Rests p u 1 2 0 ∨ Rests p u 2 0 1 ∨
      (fS p u 2 = sh p u 1 0 ∧ fS p u 0 = sh p u 2 1 ∧ fS p u 1 = sh p u 0 2 ∧
        fS p u 2 = fS p u 0 ∧ fS p u 0 = fS p u 1) := by
  have hk : ∀ z, kS p u z = 0 := fun z =>
    sum_eq_zero fun v _ => ite_eq_right fun h => hmid v z h.1 h.2
  have d : ∀ z, tally p u z z = fS p u z := fun z => by
    have := T_diag (p := p) hs z; rw [hk, add_zero] at this; exact this
  have off : ∀ x z, x ≠ z → tally p u z x = sh p u x (oth x z) := fun x z h => T_off h
  have f0 : fS p u 0 ≤ sh p u 0 2 := share_le hp fun v h => top_pref (by decide) h
  have f1 : fS p u 1 ≤ sh p u 1 0 := share_le hp fun v h => top_pref (by decide) h
  have f2 : fS p u 2 ≤ sh p u 2 1 := share_le hp fun v h => top_pref (by decide) h
  unfold Rests
  rw [d, d, d, off 0 2 (by decide), off 1 2 (by decide), off 1 0 (by decide), off 2 0 (by decide),
    off 2 1 (by decide), off 0 1 (by decide)]
  simp only [oth, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases r1 : fS p u 2 < sh p u 1 0
  · exact Or.inl ⟨hab, r1⟩
  by_cases r2 : fS p u 0 < sh p u 2 1
  · exact Or.inr (Or.inl ⟨hbc, r2⟩)
  by_cases r3 : fS p u 1 < sh p u 0 2
  · exact Or.inr (Or.inr (Or.inl ⟨hca, r3⟩))
  push Not at r1 r2 r3
  exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))

end Consequences

end MeanMemory
