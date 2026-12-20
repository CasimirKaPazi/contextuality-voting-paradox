/-
  *A Table of Conflicts by Level and Exit* (`notes/consistency/table-of-conflicts.md`, Section 3.3): the
  star of eleven populations as a scenario.

  The variables are a population at the centre and ten others (`popOf`), five states each; a value is an
  apportionment of ten seats. The contexts are the pairs of the centre with each of the others. A
  local assignment is admissible if its apportionments are within quota and show no population paradox
  with each other.

  * `carry`: in an empirical model, a local assignment of positive probability in one context has one
    of positive probability in every other context that agrees with it on the shared variables.
  * `star_level1`: the scenario has no empirical model, by `Apportionment.star`.
-/
module

public import Mathlib
public import Consistency.Scenarios
public import Consistency.Apportionment

@[expose] public section

open Finset

namespace StarScenario

open Scenarios Apportionment

/-- A local assignment of positive probability has a partner in every other context. -/
lemma carry {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    {T : Scenario V O} {e : Finset V → Loc V O → ℝ} (h : Model T e) {c c' : Finset V}
    (hc : c ∈ T.ctx) (hc' : c' ∈ T.ctx) {ρ : Loc V O} (hρ : e c ρ ≠ 0) :
    ∃ ρ', e c' ρ' ≠ 0 ∧ restr (c ∩ c') ρ' = restr (c ∩ c') ρ := by
  by_contra hn
  push Not at hn
  have h1 := h.compat c hc c' hc' (restr (c ∩ c') ρ)
  have h2 : marg (e c') (c ∩ c') (restr (c ∩ c') ρ) = 0 :=
    sum_eq_zero fun ρ' hρ' => by
      by_contra h3
      exact hn ρ' h3 (mem_filter.1 hρ').2
  have h3 : e c ρ ≤ marg (e c) (c ∩ c') (restr (c ∩ c') ρ) :=
    single_le_sum (f := e c) (fun ρ' _ => h.nonneg c ρ') (mem_filter.2 ⟨mem_univ ρ, rfl⟩)
  have h4 := lt_of_le_of_ne (h.nonneg c ρ) (Ne.symm hρ)
  linarith

/-- The ten populations around the centre. -/
def leaf : Fin 10 → Fin 5 → ℕ :=
  ![popB 1, popB 2, popB 3, popB 4, popC 1 2, popC 1 3, popC 1 4, popC 2 3, popC 2 4, popC 3 4]

lemma leaf_B : ∀ m : Fin 5, m ≠ 0 → ∃ l, leaf l = popB m := by decide

lemma leaf_C : ∀ j k : Fin 5, j ≠ 0 → k ≠ 0 → j ≠ k → ∃ l, leaf l = popC j k := by decide

/-- The eleven populations are different. -/
lemma leaf_injective : Function.Injective leaf ∧ ∀ l, leaf l ≠ popA := by
  unfold Function.Injective; decide

/-- The population of a variable. -/
def popOf : Option (Fin 10) → Fin 5 → ℕ
  | none => popA
  | some l => leaf l

/-- The seats of the five states. -/
def seats (a : Fin 5 → Fin 11) : Fin 5 → ℕ := fun i => a i

/-- The scenario. -/
def star11 : Scenario (Option (Fin 10)) (Fin 5 → Fin 11) where
  ctx := univ.image fun l => {none, some l}
  adm c ρ := (∀ v ∈ c, ∀ a, ρ v = some a → Quota 10 (popOf v) (seats a)) ∧
    ∀ v ∈ c, ∀ w ∈ c, ∀ a b, ρ v = some a → ρ w = some b →
      ∀ i j, ¬ Paradox (popOf v) (seats a) (popOf w) (seats b) i j

/-- **The star is at level 1**: it has no empirical model. -/
theorem star_level1 : Level1 star11 := by
  rintro ⟨e, h⟩
  have hc : ∀ l, ({none, some l} : Finset (Option (Fin 10))) ∈ star11.ctx := fun l =>
    mem_image.2 ⟨l, mem_univ l, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, e {none, some 0} ρ ≠ 0 := by
    by_contra hn
    push Not at hn
    have := h.total _ (hc 0)
    rw [sum_eq_zero fun ρ _ => hn ρ] at this
    exact zero_ne_one this
  obtain ⟨⟨hq, -⟩, f, hf⟩ := h.supp _ (hc 0) ρ hρ
  have ha : ρ none = some (f none) := by rw [hf]; simp [ofGlobal]
  have main : ∀ l, ¬ ∀ b, Quota 10 (leaf l) b →
      ∃ i j, Paradox popA (seats (f none)) (leaf l) b i j := by
    intro l hl
    obtain ⟨ρ', h1, h2⟩ := carry h (hc 0) (hc l) hρ
    obtain ⟨⟨hq', hp'⟩, g, hg⟩ := h.supp _ (hc l) ρ' h1
    have hn : ρ' none = some (f none) := by
      have := congrFun h2 none
      simp only [restr, mem_inter, mem_insert, true_or, and_self, ite_true] at this
      rw [this, ha]
    have hs : ρ' (some l) = some (g (some l)) := by rw [hg]; simp [ofGlobal]
    obtain ⟨i, j, hij⟩ := hl _ (hq' (some l) (by simp) _ hs)
    exact hp' none (by simp) (some l) (by simp) _ _ hn hs i j hij
  rcases star (hq none (by simp) _ ha) with ⟨m, hm, hb⟩ | ⟨j, k, hj, hk, hjk, hb⟩
  · obtain ⟨l, hl⟩ := leaf_B m hm
    exact main l (by rw [hl]; exact hb)
  · obtain ⟨l, hl⟩ := leaf_C j k hj hk hjk
    exact main l (by rw [hl]; exact hb)

end StarScenario
