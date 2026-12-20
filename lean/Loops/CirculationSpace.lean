/-
  *The Maximal Lottery as a Model of a Loop* (`notes/loops/maximal-lottery-as-model.md`), Section 3: how
  many circulations there are, and the example of five candidates.

  With no margin zero among k candidates every pair has one direction, and a flow on the majorities is
  the same as a skew-symmetric function of two candidates, its value counted negatively against the
  majority. It is a circulation when what passes at every candidate adds up to zero.

  * `finrank_circ`: the circulations among n + 1 candidates form a space of dimension n(n − 1)/2, that is
    (k − 1)(k − 2)/2 for k candidates: a circulation is fixed by its values among the candidates other
    than one, and these are arbitrary.
  * `five_max`, `five_current`, `five_two`, `five_six`: five candidates on a circle, each beating the next
    two by the same margin. The uniform lottery is maximal, its current is the same on all ten
    majorities, and it is the pentagon plus the pentagram and also half the pentagon plus half of each of
    the five cycles of three.
-/
module

public import Mathlib
public import Loops.LotteryChannel

@[expose] public section

open Finset ClonesMaximal LotteryChannel

namespace CirculationSpace

/-! ### The dimension -/

/-- The circulations: skew-symmetric, and nothing is left over at any candidate. -/
def circulations (C : Type*) [Fintype C] : Submodule ℝ (C → C → ℝ) where
  carrier := {c | (∀ x y, c x y = -c y x) ∧ ∀ y, ∑ x, c x y = 0}
  add_mem' {a b} ha hb := ⟨fun x y => by simp only [Pi.add_apply, ha.1 x y, hb.1 x y]; ring,
    fun y => by simp [sum_add_distrib, ha.2 y, hb.2 y]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
  smul_mem' r a ha := ⟨fun x y => by simp only [Pi.smul_apply, smul_eq_mul, ha.1 x y]; ring,
    fun y => by simp [← mul_sum, ha.2 y]⟩

/-- The values of a circulation among the candidates other than the first, each pair once. -/
def inner (n : ℕ) : circulations (Fin (n + 1)) →ₗ[ℝ] ((j : Fin n) × Fin j.val → ℝ) where
  toFun c := fun p => c.1 p.1.succ (p.2.castLE p.1.2.le).succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The skew-symmetric function with the given values below the diagonal. -/
def fill {n : ℕ} (f : (j : Fin n) × Fin j.val → ℝ) (j i : Fin n) : ℝ :=
  if h : i.val < j.val then f ⟨j, ⟨i, h⟩⟩ else if h : j.val < i.val then -f ⟨i, ⟨j, h⟩⟩ else 0

lemma fill_skew {n : ℕ} (f : (j : Fin n) × Fin j.val → ℝ) (j i : Fin n) :
    fill f j i = -fill f i j := by
  unfold fill
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [dite_eq_left h, dite_eq_right (not_lt.2 h.le), dite_eq_left h, neg_neg]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), neg_zero]
  · rw [dite_eq_right (not_lt.2 h.le), dite_eq_left h, dite_eq_left h]

lemma inner_injective (n : ℕ) : Function.Injective (inner n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨c, hs, h0⟩ := c
  have hlt : ∀ j i : Fin n, i.val < j.val → c j.succ i.succ = 0 := fun j i h =>
    congrFun hc ⟨j, ⟨i, h⟩⟩
  have hii : ∀ j i : Fin n, c j.succ i.succ = 0 := fun j i => by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hlt j i h
    · have := hs j.succ i.succ
      rw [Fin.ext h] at this ⊢
      linarith
    · rw [hs, hlt i j h, neg_zero]
  have h0i : ∀ i : Fin n, c 0 i.succ = 0 := fun i => by
    have := h0 i.succ
    rw [Fin.sum_univ_succ] at this
    simpa [hii] using this
  refine Subtype.ext (funext fun x => funext fun y => ?_)
  change c x y = 0
  refine Fin.cases ?_ (fun j => ?_) x <;> refine Fin.cases ?_ (fun i => ?_) y
  · have := hs 0 0; linarith
  · exact h0i i
  · rw [hs, h0i, neg_zero]
  · exact hii j i

lemma inner_surjective (n : ℕ) : Function.Surjective (inner n) := by
  intro f
  let c : Fin (n + 1) → Fin (n + 1) → ℝ := fun x y =>
    Fin.cases (Fin.cases 0 (fun i => -∑ j, fill f j i) y)
      (fun j => Fin.cases (∑ i, fill f i j) (fun i => fill f j i) y) x
  have hdouble : ∑ j, ∑ i, fill f i j = 0 := by
    have h1 : ∑ j, ∑ i, fill f i j = ∑ j, ∑ i, fill f j i := sum_comm
    have h2 : ∑ j, ∑ i, fill f j i = -∑ j, ∑ i, fill f i j := by
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => fill_skew f j i
    linarith
  have hc : c ∈ circulations (Fin (n + 1)) := by
    constructor
    · intro x y
      refine Fin.cases ?_ (fun j => ?_) x <;> refine Fin.cases ?_ (fun i => ?_) y
      · simp [c]
      · simp [c]
      · simp [c]
      · exact fill_skew f j i
    · intro y
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => ?_) y
      · simpa [c] using hdouble
      · simp [c]
  refine ⟨⟨c, hc⟩, funext fun ⟨j, i⟩ => ?_⟩
  change fill f j (i.castLE j.2.le) = f ⟨j, i⟩
  unfold fill
  rw [dite_eq_left (show (i.castLE j.2.le).val < j.val from i.2)]
  rfl

/-- **The dimension of the space of circulations** among n + 1 candidates. -/
theorem finrank_circ (n : ℕ) :
    Module.finrank ℝ (circulations (Fin (n + 1))) = n * (n - 1) / 2 := by
  rw [(LinearEquiv.ofBijective (inner n) ⟨inner_injective n, inner_surjective n⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]

/-! ### Five candidates on a circle -/

/-- y beats x: x is one or two places after y. -/
def Beats (y x : Fin 5) : Prop := x = y + 1 ∨ x = y + 2

instance (y x : Fin 5) : Decidable (Beats y x) := by unfold Beats; infer_instance

/-- The margin of y over x. -/
noncomputable def five (m : ℝ) (y x : Fin 5) : ℝ :=
  if Beats y x then m else if Beats x y then -m else 0

lemma five_skew (m : ℝ) : Skew (five m) := by
  intro x y
  have h : ¬ (Beats x y ∧ Beats y x) := by revert x y; decide
  unfold five
  by_cases h1 : Beats x y
  · have h2 : ¬ Beats y x := fun h2 => h ⟨h1, h2⟩
    simp [h1, h2]
  · by_cases h2 : Beats y x <;> simp [h1, h2]

/-- The uniform lottery is maximal. -/
theorem five_max (m : ℝ) : IsMaxL (five m) fun _ => 1 / 5 := by
  refine ⟨fun _ => by norm_num, by norm_num, fun b => le_of_eq ?_⟩
  rw [← mul_sum, Fin.sum_univ_five]
  fin_cases b <;> simp [five, Beats]

/-- Its current is the same on all ten majorities. -/
theorem five_current {m : ℝ} (hm : 0 ≤ m) (x y : Fin 5) :
    current (five m) (fun _ => 1 / 5) x y = if Beats y x then m / 25 else 0 := by
  unfold current five
  split_ifs
  · rw [max_eq_left hm]; ring
  · rw [max_eq_right (by linarith)]; ring
  · simp

/-- The steps of a cycle, as numbers. -/
def stepN (l : List (Fin 5)) (x y : Fin 5) : ℕ := if x ∈ l ∧ l.formPerm x = y then 1 else 0

lemma around_eq (l : List (Fin 5)) (x y : Fin 5) : around l x y = (stepN l x y : ℝ) := by
  unfold around stepN; split_ifs <;> simp

/-- The pentagon and the pentagram, each candidate passing to the one that beats it. -/
def pentagon : List (Fin 5) := [4, 3, 2, 1, 0]
def pentagram : List (Fin 5) := [4, 2, 0, 3, 1]

/-- The five cycles of three. -/
def triangle (i : Fin 5) : List (Fin 5) := [i, i + 3, i + 1]

lemma two_count : ∀ x y, stepN pentagon x y + stepN pentagram x y = if Beats y x then 1 else 0 := by
  decide

lemma six_count : ∀ x y, stepN pentagon x y + ∑ i, stepN (triangle i) x y =
    if Beats y x then 2 else 0 := by decide

/-- **The current as the pentagon plus the pentagram.** -/
theorem five_two {m : ℝ} (hm : 0 ≤ m) (x y : Fin 5) :
    current (five m) (fun _ => 1 / 5) x y =
      m / 25 * around pentagon x y + m / 25 * around pentagram x y := by
  rw [five_current hm, around_eq, around_eq, ← mul_add]
  have := congrArg (Nat.cast : ℕ → ℝ) (two_count x y)
  push_cast at this
  rw [this]
  split_ifs <;> simp

/-- **The same current as half the pentagon plus half of each cycle of three.** -/
theorem five_six {m : ℝ} (hm : 0 ≤ m) (x y : Fin 5) :
    current (five m) (fun _ => 1 / 5) x y =
      m / 50 * around pentagon x y + ∑ i, m / 50 * around (triangle i) x y := by
  simp only [five_current hm, around_eq, ← mul_sum, ← mul_add]
  have := congrArg (Nat.cast : ℕ → ℝ) (six_count x y)
  push_cast at this
  rw [this]
  split_ifs <;> ring

end CirculationSpace
