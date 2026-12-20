/-
  Two blocs in a poll with a fall-back: *A Poll with a Fall-back*
  (`notes/consent/poll-with-fall-back.md`, Section 3, Proposition 3).

  Options a, b, c are 0, 1, 2. The larger bloc, with share q > 1/2, values them at 1, 0, v, the smaller one at
  0, 1, w. Each bloc hands in a ranking (a permutation that gives each option its place). The proposal
  is the maximal lottery of the two rankings; a bloc calls when its endowment, q or 1 − q, is strictly
  better; and the random ballot is run when the share of the callers reaches τ (`result`, `none` for the
  random ballot). A pair of rankings is at rest if neither bloc does better with another (`AtRest`).

  * `proposal`: the maximal lottery is the sure top option of the larger bloc's ranking.
  * `below`: if the smaller bloc is below the threshold, the result at rest is a.
  * `compromise`: if it reaches the threshold and v > q, w ≥ 1 − q, the result at rest is c.
  * `lot`: if it reaches the threshold and v < q or w < 1 − q, the result is the random ballot, whatever the
    rankings.
  * `indifferent`: for v = q and w ≥ 1 − q the larger bloc is indifferent; every pair is at rest, and the
    result is c or the random ballot.
  * `sincere`: with sincere rankings the result is a below the threshold and the random ballot otherwise.
-/
module

public import Mathlib
public import Symmetry.ClonesMaximal

@[expose] public section

open Finset ClonesMaximal

namespace PollTwoBlocs

/-! ### The poll -/

section Poll

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- What a ranking says about x against y; R x is the place of x. -/
def rel (R : X ≃ Fin n) (x y : X) : ℝ := if R x < R y then 1 else if R y < R x then -1 else 0

/-- The margins of two blocs with shares q and 1 − q. -/
noncomputable def margin (q : ℝ) (R R' : X ≃ Fin n) (x y : X) : ℝ :=
  q * rel R x y + (1 - q) * rel R' x y

/-- **The larger bloc decides the poll**: the maximal lottery is its top option for certain. -/
theorem proposal {q : ℝ} (hq : 1 / 2 < q) (h1 : q ≤ 1) (R R' : X ≃ Fin n) {t : X}
    (ht : ∀ y, y ≠ t → R t < R y) (π : X → ℝ) :
    IsMaxL (margin q R R') π ↔ π = Pi.single t 1 := by
  have hs : ∀ (P : X ≃ Fin n) x y, rel P x y = -rel P y x ∧ rel P x y ≤ 1 := fun P x y => by
    unfold rel
    rcases lt_trichotomy (P x) (P y) with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  have hneg : ∀ y, y ≠ t → margin q R R' y t < 0 := fun y hy => by
    have e : rel R y t = -1 := by simp [rel, ht y hy, (ht y hy).not_gt]
    unfold margin
    rw [e]
    nlinarith [(hs R' y t).2]
  have hself : margin q R R' t t = 0 := by simp [margin, rel]
  constructor
  · rintro ⟨h0, hsum, hmax⟩
    have hz : ∀ y, y ≠ t → π y = 0 := fun y hy => by
      by_contra hne
      have hy0 : 0 < π y := lt_of_le_of_ne (h0 y) (Ne.symm hne)
      have : ∑ x, π x * margin q R R' x t < 0 := by
        refine sum_neg' (fun x _ => ?_) ⟨y, mem_univ y, mul_neg_of_pos_of_neg hy0 (hneg y hy)⟩
        by_cases hx : x = t
        · rw [hx, hself, mul_zero]
        · exact mul_nonpos_of_nonneg_of_nonpos (h0 x) (hneg x hx).le
      exact absurd (hmax t) (not_le.2 this)
    funext y
    by_cases hy : y = t
    · subst hy
      rw [Pi.single_eq_same, ← hsum]
      exact (sum_eq_single y (fun x _ hx => hz x hx) (by simp)).symm
    · rw [hz y hy, Pi.single_eq_of_ne hy]
  · rintro rfl
    refine ⟨fun a => ?_, by simp, fun y => ?_⟩
    · by_cases h : a = t
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · rw [sum_eq_single t (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_mul]) (by simp),
        Pi.single_eq_same, one_mul]
      by_cases hy : y = t
      · rw [hy, hself]
      · have e : margin q R R' t y = -margin q R R' y t := by
          unfold margin; rw [(hs R t y).1, (hs R' t y).1]; ring
        rw [e]; linarith [hneg y hy]

end Poll

/-! ### The calls and the table -/

/-- The top option of a ranking. -/
def top (R : Fin 3 ≃ Fin 3) : Fin 3 := R.symm 0

lemma top_lt (R : Fin 3 ≃ Fin 3) (y : Fin 3) (hy : y ≠ top R) : R (top R) < R y := by
  have h : R (top R) = 0 := R.apply_symm_apply 0
  rw [h]
  refine Fin.pos_iff_ne_zero.2 fun h2 => hy ?_
  rw [top, ← h2, R.symm_apply_apply]

lemma exists_top (t : Fin 3) : ∃ R : Fin 3 ≃ Fin 3, top R = t :=
  ⟨Equiv.swap t 0, by simp [top]⟩

/-- The utilities of the larger and of the smaller bloc. -/
def large (v : ℝ) : Fin 3 → ℝ := ![1, 0, v]
def small (w : ℝ) : Fin 3 → ℝ := ![0, 1, w]

section Table

variable (q v w τ : ℝ)

open Classical in
/-- The share of the voters who call against the proposal x. -/
noncomputable def share (x : Fin 3) : ℝ :=
  (if large v x < q then q else 0) + (if small w x < 1 - q then 1 - q else 0)

open Classical in
/-- The result of a pair of rankings: the proposal, or `none` for the random ballot. -/
noncomputable def result (R _R' : Fin 3 ≃ Fin 3) : Option (Fin 3) :=
  if τ ≤ share q v w (top R) then none else some (top R)

/-- What a result is worth to the two blocs. -/
def worth1 (o : Option (Fin 3)) : ℝ := o.elim q (large v)
def worth2 (o : Option (Fin 3)) : ℝ := o.elim (1 - q) (small w)

/-- Neither bloc does better with another ranking. -/
def AtRest (R R' : Fin 3 ≃ Fin 3) : Prop :=
  (∀ P, worth1 q v (result q v w τ P R') ≤ worth1 q v (result q v w τ R R')) ∧
    ∀ P, worth2 q w (result q v w τ R P) ≤ worth2 q w (result q v w τ R R')

end Table

variable {q v w τ : ℝ}

/-- The value that the larger bloc's top option leads to decides what is at rest. -/
lemma rest_iff (R R' : Fin 3 ≃ Fin 3) : AtRest q v w τ R R' ↔
    ∀ P, worth1 q v (result q v w τ P R') ≤ worth1 q v (result q v w τ R R') :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => le_rfl⟩⟩

lemma fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

section Rows

variable (hq : 1 / 2 < q) (h1 : q < 1)
include hq h1

omit hq in
lemma share_a : share q v w 0 = 1 - q := by
  have h2 : ¬ (1 : ℝ) < q := not_lt.2 h1.le
  simp [share, large, small, h1, h2]

lemma share_b : share q v w 1 = q := by
  have : ¬ (1 : ℝ) < 1 - q := by linarith
  have h0 : 0 < q := by linarith
  simp [share, large, small, h0, this]

omit hq in
/-- **The first row.** If the smaller bloc is below the threshold, what is at rest is a. -/
theorem below (hv : v < 1) (hτ : 1 - q < τ) (R R' : Fin 3 ≃ Fin 3) :
    AtRest q v w τ R R' ↔ result q v w τ R R' = some 0 := by
  have ha : ∀ P, top P = 0 → result q v w τ P R' = some 0 := fun P hP => by
    unfold result; rw [hP, share_a h1, ite_eq_right (not_le.2 hτ)]
  obtain ⟨A, hA⟩ := exists_top 0
  have hle : ∀ o, worth1 q v o ≤ 1 := fun o => by
    rcases o with _ | x
    · exact h1.le
    · rcases fin3 x with rfl | rfl | rfl <;> simp [worth1, large, hv.le]
  rw [rest_iff]
  constructor
  · intro h
    have h2 := h A
    rw [ha A hA] at h2
    have h3 : (1 : ℝ) ≤ worth1 q v (result q v w τ R R') := h2
    rcases ho : result q v w τ R R' with _ | x
    · rw [ho] at h3; exact absurd h3 (not_le.2 h1)
    · rw [ho] at h3
      rcases fin3 x with rfl | rfl | rfl
      · rfl
      · exact absurd h3 (by norm_num [worth1, large])
      · exact absurd h3 (not_le.2 hv)
  · intro h P
    rw [h]; exact hle _

variable (hτ : τ ≤ 1 - q)
include hτ

lemma off {P : Fin 3 ≃ Fin 3} (h : top P ≠ 2) (R' : Fin 3 ≃ Fin 3) : result q v w τ P R' = none := by
  unfold result
  rcases fin3 (top P) with e | e | e
  · rw [e, share_a h1, ite_eq_left hτ]
  · rw [e, share_b hq h1, ite_eq_left (by linarith)]
  · exact absurd e h

omit hq h1 hτ in
lemma stands (hτ0 : 0 < τ) (hv : q ≤ v) (hw : 1 - q ≤ w) {P : Fin 3 ≃ Fin 3} (h : top P = 2)
    (R' : Fin 3 ≃ Fin 3) : result q v w τ P R' = some 2 := by
  have : share q v w 2 = 0 := by
    have e1 : large v 2 = v := rfl
    have e2 : small w 2 = w := rfl
    unfold share
    rw [e1, e2, ite_eq_right (not_lt.2 hv), ite_eq_right (not_lt.2 hw), add_zero]
  unfold result
  rw [h, this, ite_eq_right (not_le.2 hτ0)]

/-- **The second row.** If the smaller bloc reaches the threshold, and the compromise is better than the lot for
the larger bloc and at least as good for the smaller one, what is at rest is c. -/
theorem compromise (hτ0 : 0 < τ) (hv : q < v) (hw : 1 - q ≤ w) (R R' : Fin 3 ≃ Fin 3) :
    AtRest q v w τ R R' ↔ result q v w τ R R' = some 2 := by
  rw [rest_iff]
  by_cases h : top R = 2
  · rw [stands hτ0 hv.le hw h]
    refine iff_of_true (fun P => ?_) rfl
    by_cases hP : top P = 2
    · rw [stands hτ0 hv.le hw hP]
    · rw [off hq h1 hτ hP]; exact hv.le
  · rw [off hq h1 hτ h]
    refine iff_of_false (fun hall => ?_) (by simp)
    obtain ⟨C, hC⟩ := exists_top 2
    have := hall C
    rw [stands hτ0 hv.le hw hC] at this
    exact absurd this (not_le.2 hv)

/-- **The third row.** If the smaller bloc reaches the threshold and the compromise is worse than the lot for one
of the blocs, the random ballot is run, whatever the rankings. -/
theorem lot (h : v < q ∨ w < 1 - q) (R R' : Fin 3 ≃ Fin 3) :
    result q v w τ R R' = none ∧ AtRest q v w τ R R' := by
  have key : ∀ P, result q v w τ P R' = none := fun P => by
    by_cases hP : top P = 2
    · have : 1 - q ≤ share q v w 2 := by
        have e1 : large v 2 = v := rfl
        have e2 : small w 2 = w := rfl
        unfold share
        rw [e1, e2]
        rcases h with h | h
        · rw [ite_eq_left h]; split_ifs <;> linarith
        · rw [ite_eq_left h]; split_ifs <;> linarith
      unfold result
      rw [hP, ite_eq_left (hτ.trans this)]
    · exact off hq h1 hτ hP R'
  exact ⟨key R, (rest_iff R R').2 fun P => by rw [key P, key R]⟩

/-- **The boundary** v = q: the larger bloc is indifferent between the compromise and the lot, every pair of
rankings is at rest, and the result is one or the other. -/
theorem indifferent (hτ0 : 0 < τ) (hv : v = q) (hw : 1 - q ≤ w) (R R' : Fin 3 ≃ Fin 3) :
    AtRest q v w τ R R' ∧ result q v w τ R R' = if top R = 2 then some 2 else none := by
  have key : ∀ P, result q v w τ P R' = if top P = 2 then some 2 else none := fun P => by
    split_ifs with hP
    · exact stands hτ0 hv.ge hw hP R'
    · exact off hq h1 hτ hP R'
  have e : ∀ P, worth1 q v (result q v w τ P R') = q := fun P => by
    rw [key]; split_ifs
    · exact hv
    · rfl
  exact ⟨(rest_iff R R').2 fun P => by rw [e, e], key R⟩

omit hτ hq in
open Classical in
/-- **Sincere rankings**: the result is a below the threshold and the random ballot otherwise. -/
theorem sincere (R R' : Fin 3 ≃ Fin 3) (hR : top R = 0) :
    result q v w τ R R' = if τ ≤ 1 - q then none else some 0 := by
  unfold result; rw [hR, share_a h1]

end Rows

end PollTwoBlocs
