/-
  *The Global Form* (`notes/symmetry/global-form.md`), Section 7, "More alternatives": the Gibbard–Satterthwaite theorem
  for rankings with ties, from the theorem for strict rankings (`GibbardMany.lean`, `gs`), and so from the degree on
  triples.

  A ranking with ties is any function `α → ℕ`, smaller is better. A rule sends profiles of them to alternatives.

  * `keep`: if y is the outcome, and some voters change to strict rankings with y on top, y is still the outcome.
  * `gs_ties`: a strategy-proof rule onto a finite set of at least three alternatives has a voter i such that the outcome
    is always among the best alternatives of i. On strict rankings i is the dictator by `gs`. If at some profile i
    preferred y to the outcome z, the others could change to rankings with z on top without changing the outcome, and
    then i would get y by a strict ranking with y on top.
  * `gs_ties_top`: so an alternative that i ranks strictly above all others is the outcome.
  * `second`: the theorem says no more than this. Which of the best alternatives of i is taken may depend on the other
    voters: the rule that lets a second voter choose among the best of the first is strategy-proof (`second_sp`) and onto
    (`second_onto`).
-/
module

public import Mathlib
public import Symmetry.GibbardMany

@[expose] public section

open Finset

namespace GibbardTies

open GibbardMany

variable {α ι : Type*} [DecidableEq ι]

/-- Strategy-proofness for rankings with ties. -/
def SPT (G : (ι → α → ℕ) → α) : Prop :=
  ∀ (u : ι → α → ℕ) (i : ι) (r : α → ℕ), ¬ u i (G (Function.update u i r)) < u i (G u)

variable {G : (ι → α → ℕ) → α}

/-- The outcome y stays when voters change to strict rankings with y on top. -/
lemma keep (hG : SPT G) {u : ι → α → ℕ} {y : α} (hy : G u = y) (r : Rank α) (hr : IsTop r y) (s : Finset ι) :
    G (fun j => if j ∈ s then r.1 else u j) = y := by
  induction s using Finset.induction_on with
  | empty => simpa using hy
  | insert a s ha ih =>
    by_contra hne
    have h := hG (fun j => if j ∈ insert a s then r.1 else u j) a (u a)
    have e : Function.update (fun j => if j ∈ insert a s then r.1 else u j) a (u a) =
        fun j => if j ∈ s then r.1 else u j := by
      funext j
      by_cases hj : j = a
      · subst hj; simp [ha]
      · simp [hj]
    rw [e, ih] at h
    simp only [mem_insert_self, ite_true] at h
    exact h (hr _ hne)

/-- A strict ranking with x on top. -/
lemma exists_top [Finite α] (x : α) : ∃ r : Rank α, IsTop r x := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨⟨fun z => if z = x then 0 else (e z).val + 1, fun a b h => ?_⟩, fun y hy => by simp [hy]⟩
  by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] at h ⊢
  exact e.injective (Fin.ext h)

/-- **The Gibbard–Satterthwaite theorem for rankings with ties**: the outcome of a strategy-proof rule onto at least
three alternatives is always among the best alternatives of one voter. -/
theorem gs_ties [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (hG : SPT G) (hO : ∀ x, ∃ u, G u = x) :
    ∃ i, ∀ (u : ι → α → ℕ) (y : α), u i (G u) ≤ u i y := by
  classical
  obtain ⟨i, hi⟩ := gs (G := fun π : ι → Rank α => G fun j => (π j).1) h3
    (fun π i r => by
      have e : (fun j => (Function.update π i r j).1) = Function.update (fun j => (π j).1) i r.1 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have := hG (fun j => (π j).1) i r.1
      rwa [← e] at this)
    (fun x => by
      obtain ⟨u, hu⟩ := hO x
      obtain ⟨r, hr⟩ := exists_top x
      exact ⟨fun _ => r, by simpa using keep hG hu r hr univ⟩)
  refine ⟨i, fun u y => not_lt.1 fun hlt => ?_⟩
  obtain ⟨r, hr⟩ := exists_top (G u)
  obtain ⟨q, hq⟩ := exists_top y
  have h1 := keep hG rfl r hr (univ.erase i)
  have h2 := hG (fun j => if j ∈ univ.erase i then r.1 else u j) i q.1
  have e : Function.update (fun j => if j ∈ univ.erase i then r.1 else u j) i q.1 =
      fun j => (if j = i then q else r).1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h4 : G (fun j => (if j = i then q else r).1) = y := hi (fun j => if j = i then q else r) y (by simpa using hq)
  rw [h1, e, h4] at h2
  simp only [mem_erase, ne_eq, not_true_eq_false, false_and, ite_false] at h2
  exact h2 hlt

/-- An alternative that this voter ranks strictly above all others is the outcome. -/
theorem gs_ties_top [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (hG : SPT G) (hO : ∀ x, ∃ u, G u = x) :
    ∃ i, ∀ (u : ι → α → ℕ) (x : α), (∀ y, y ≠ x → u i x < u i y) → G u = x := by
  obtain ⟨i, hi⟩ := gs_ties h3 hG hO
  refine ⟨i, fun u x hx => ?_⟩
  by_contra hne
  exact absurd (hi u x) (not_le.2 (hx _ hne))

/-! ### The choice among the best is free -/

/-- The best alternatives of a ranking. -/
def Best (r : α → ℕ) (x : α) : Prop := ∀ y, r x ≤ r y

lemma exists_second [Finite α] [Nonempty α] (r q : α → ℕ) : ∃ x, Best r x ∧ ∀ y, Best r y → q x ≤ q y := by
  obtain ⟨a, ha⟩ := Finite.exists_min r
  obtain ⟨x, hx, h⟩ := Set.exists_min_image {x | Best r x} q (Set.toFinite _) ⟨a, ha⟩
  exact ⟨x, hx, h⟩

/-- The second voter chooses among the best alternatives of the first. -/
noncomputable def second [Finite α] [Nonempty α] (u : Fin 2 → α → ℕ) : α := (exists_second (u 0) (u 1)).choose

theorem second_sp [Finite α] [Nonempty α] : SPT (second (α := α)) := by
  intro u i r
  rw [not_lt]
  have h := (exists_second (u 0) (u 1)).choose_spec
  fin_cases i
  · exact h.1 _
  · have h' := (exists_second (Function.update u 1 r 0) (Function.update u 1 r 1)).choose_spec.1
    rw [Function.update_of_ne (by decide)] at h'
    exact h.2 _ h'

theorem second_onto [Finite α] [Nonempty α] (x : α) : ∃ u, second (α := α) u = x := by
  obtain ⟨r, hr⟩ := exists_top x
  refine ⟨fun _ => r.1, ?_⟩
  by_contra hne
  exact absurd ((exists_second r.1 r.1).choose_spec.1 x) (not_le.2 (hr _ hne))

/-- With the first voter indifferent the outcome follows the second voter. -/
theorem second_follows [Finite α] [Nonempty α] (q : Rank α) (x : α) (hx : IsTop q x) :
    second (fun j : Fin 2 => if j = 0 then fun _ => 0 else q.1) = x := by
  by_contra hne
  exact absurd ((exists_second (fun _ : α => 0) q.1).choose_spec.2 x fun _ => le_rfl) (not_le.2 (hx _ hne))

end GibbardTies
