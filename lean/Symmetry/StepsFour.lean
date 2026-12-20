/-
  Four alternatives: a local map of the rankings that moves every ranking by at most one step is the identity. From it
  `NearIdentity.lean` gets the same for every number of alternatives from four on, and with it Corollary 12, Lemma 15
  and Theorem 16 of *Equivariant Obstructions* (`notes/symmetry/equivariant-obstructions.md`).

  The 24 rankings are numbered (`tab`). A set of rankings is a number with one binary digit for each. `ball i` is the
  set of the rankings within one step of the i-th, `grow m` the set of those within one step of a member of m. What is
  known about a map f is a list D of sets with f(i) in D_i. Since f is local, f(i) is also within one step of a member
  of D_j for every neighbour j of i (`round_sound`). Starting with "f(i) is within one step of i" and "f(0) is the
  neighbour j of 0", a few rounds leave some ranking without a value (`refute`), which the kernel checks.
-/
module

public import Mathlib
public import Symmetry.Permutohedron

@[expose] public section

open Finset

namespace Permutohedron

namespace Four

def perms : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- The number of the inverse. -/
def invs : List (Fin 24) := [0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def vec (i : Fin 24) (x : Fin 4) : Fin 4 := (perms.getD i []).getD x 0

/-- The i-th ranking. -/
def tab (i : Fin 24) : Rk 4 where
  toFun := vec i
  invFun := vec (invs.getD i 0)
  left_inv := by revert i; decide +kernel
  right_inv := by revert i; decide +kernel

lemma tab_bij : Function.Bijective tab := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => ?_, ?_⟩
  · have h1 : ∀ i j : Fin 24, (∀ x, vec i x = vec j x) → i = j := by decide +kernel
    exact h1 i j fun x => congrArg (fun r : Rk 4 => r x) h
  · rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]; rfl

/-- The sets of the rankings within one step. -/
def balls : List ℕ :=
  [71, 139, 277, 554, 1076, 2104, 4289, 8386,
   17668, 35336, 66832, 133664, 282688, 565376, 1069312, 2138624,
   4391936, 8587264, 1839104, 2891776, 5521408, 11042816, 13697024, 14811136]

def ball (i : ℕ) : ℕ := balls.getD i 0

lemma ball_spec : ∀ i j : Fin 24, dist (tab i) (tab j) ≤ 1 → (ball i).testBit j = true := by decide +kernel

/-- The rankings within one step of a member of m numbered below k. -/
def growTo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => if m.testBit k then growTo k m ||| ball k else growTo k m

lemma growTo_spec {m i j : ℕ} (hm : m.testBit i = true) (hj : (ball i).testBit j = true) :
    ∀ k, i < k → (growTo k m).testBit j = true := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    unfold growTo
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
    · split_ifs
      · rw [Nat.testBit_or, ih h1, Bool.true_or]
      · exact ih h1
    · subst h1
      rw [ite_eq_left hm, Nat.testBit_or, hj, Bool.or_true]

def grow (m : ℕ) : ℕ := growTo 24 m

/-- The neighbours of each ranking. -/
def nbrs : List (List (Fin 24)) :=
  [[1, 2, 6], [0, 3, 7], [0, 4, 8], [1, 5, 9], [2, 5, 10], [3, 4, 11],
   [0, 7, 12], [1, 6, 13], [2, 10, 14], [3, 11, 15], [4, 8, 16], [5, 9, 17],
   [6, 14, 18], [7, 15, 19], [8, 12, 20], [9, 13, 21], [10, 17, 22], [11, 16, 23],
   [12, 19, 20], [13, 18, 21], [14, 18, 22], [15, 19, 23], [16, 20, 23], [17, 21, 22]]

lemma nbrs_spec : ∀ i : Fin 24, ∀ j ∈ nbrs.getD i [], dist (tab i) (tab j) ≤ 1 := by decide +kernel

/-- One set after the conditions from the neighbours. -/
def meet (G : List ℕ) (nb : List (Fin 24)) (m : ℕ) : ℕ := nb.foldl (fun a j => a &&& G.getD j 0) m

/-- All sets after one round. -/
def round (D : List ℕ) : List ℕ := List.zipWith (meet (D.map grow)) nbrs D

/-- D holds for f. -/
def Holds (f : Fin 24 → Fin 24) (D : List ℕ) : Prop := D.length = 24 ∧ ∀ i : Fin 24, (D.getD i 0).testBit (f i) = true

lemma meet_spec {G : List ℕ} {v : ℕ} : ∀ (nb : List (Fin 24)) (m : ℕ), m.testBit v = true →
    (∀ j ∈ nb, (G.getD j 0).testBit v = true) → (meet G nb m).testBit v = true := by
  intro nb
  induction nb with
  | nil => exact fun m h _ => h
  | cons a nb ih =>
    intro m h hG
    refine ih _ ?_ fun j hj => hG j (List.mem_cons_of_mem _ hj)
    rw [Nat.testBit_and, h, hG a List.mem_cons_self]; rfl

lemma round_sound {f : Fin 24 → Fin 24} (hf : ∀ i j, dist (tab i) (tab j) ≤ 1 → dist (tab (f i)) (tab (f j)) ≤ 1)
    {D : List ℕ} (hD : Holds f D) : Holds f (round D) := by
  obtain ⟨hl, h⟩ := hD
  have hn : nbrs.length = 24 := rfl
  refine ⟨by simp [round, hl, hn], fun i => ?_⟩
  have e : (round D).getD i 0 = meet (D.map grow) (nbrs.getD i []) (D.getD i 0) := by
    have h1 : (i : ℕ) < (round D).length := by simp [round, hl, hn]
    have h2 : (i : ℕ) < nbrs.length := by rw [hn]; exact i.2
    have h3 : (i : ℕ) < D.length := by rw [hl]; exact i.2
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3]
    simp [round]
  rw [e]
  refine meet_spec _ _ (h i) fun j hj => ?_
  have h3 : (j : ℕ) < D.length := by rw [hl]; exact j.2
  have e2 : (D.map grow).getD j 0 = grow (D.getD j 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa using h3), List.getD_eq_getElem _ _ h3, List.getElem_map]
  rw [e2]
  refine growTo_spec (h j) (ball_spec _ _ ?_) 24 (f j).2
  rw [dist_symm]
  exact hf i j (nbrs_spec i j hj)

/-- What is known at the start, if f(0) = j. -/
def start (j : Fin 24) : List ℕ := 2 ^ (j : ℕ) :: balls.tail

/-- After eight rounds some ranking has no value left. -/
lemma refute : ∀ j : Fin 24, j ≠ 0 → (ball 0).testBit j = true → (round^[8] (start j)).any (· == 0) = true := by
  decide +kernel

lemma index {f : Fin 24 → Fin 24} (hf : ∀ i j, dist (tab i) (tab j) ≤ 1 → dist (tab (f i)) (tab (f j)) ≤ 1)
    (hn : ∀ i, dist (tab i) (tab (f i)) ≤ 1) : f 0 = 0 := by
  by_contra hne
  have h0 : Holds f (start (f 0)) := by
    refine ⟨rfl, fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      show (2 ^ (f 0 : ℕ)).testBit (f 0) = true
      simp
    · have : (start (f 0)).getD i 0 = ball i := by
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        rfl
      rw [this]; exact ball_spec i _ (hn i)
  have h1 : ∀ k, Holds f (round^[k] (start (f 0))) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => rw [Function.iterate_succ_apply']; exact round_sound hf ih
  obtain ⟨m, hm, hm0⟩ := List.any_eq_true.1 (refute (f 0) hne (ball_spec 0 _ (hn 0)))
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  have h2 := (h1 8).2 ⟨i, by rw [← (h1 8).1]; exact hi⟩
  rw [List.getD_eq_getElem _ _ hi, e, beq_iff_eq.1 hm0] at h2
  simp at h2

end Four

/-- A local map of the rankings of four alternatives that moves every ranking by at most one step leaves the ranking 1
in place. -/
theorem four_fixes {f : Rk 4 → Rk 4} (hf : Local1 f) (hn : ∀ r, dist r (f r) ≤ 1) : f 1 = 1 := by
  let e := Equiv.ofBijective Four.tab Four.tab_bij
  have he : ∀ r, Four.tab (e.symm r) = r := e.apply_symm_apply
  have h1 : Four.tab 0 = 1 := by decide +kernel
  have h := Four.index (f := fun i => e.symm (f (Four.tab i)))
    (fun i j h => by simp only [he]; exact hf _ _ h) fun i => by simp only [he]; exact hn _
  have h2 := congrArg Four.tab h
  simp only [he, h1] at h2
  exact h2

end Permutohedron
