module

public import Mathlib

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
  the poll with that candidate last. The matrix of tallies is given as numbers; that it is the
  matrix of the electorate is in the script.
* `winner_leads` (Proposition 6): a Condorcet winner leads at some end if one of the two others is
  approved by at most half of the voters when it is last.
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

end MeanMemory
