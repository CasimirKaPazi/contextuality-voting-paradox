/-
  *Where Strategic Reports Can Rest* (`notes/alignment/where-strategy-rests.md`), the third example of
  Section 4 under the maximal lottery.

  * `three_voters`: with three voters and three candidates, the maximal lottery of reports without a
    Condorcet winner is the uniform lottery. The weights are odd and positive, and their sum is at
    most three, since no report adds to all of them.
  * `ex3_rest_maximal`: for v ≤ 1/2 the sincere reports abc, bca, cab are at rest against all
    coalitions under the maximal lottery, with the uniform lottery as outcome.
-/
module

public import Alignment.MaximalRest
public import Alignment.RestExamples

@[expose] public section

open Finset ReportsRest ClonesMaximal MaximalRest RestExamples

namespace CycleRest

/-- The contributions of one report add up to at most one. -/
lemma contrib_sum {o : ℤ} (ho : o = 1 ∨ o = -1) (r : Rk (Fin 3)) : ∑ y, contrib o r y ≤ 1 := by
  have h := contrib_nonconst ho r 1
  have h0 := contrib_pm ho r 0
  have h1 := contrib_pm ho r 1
  have h2 := contrib_pm ho r 2
  rw [Fin.sum_univ_three]
  by_contra hc
  refine h fun y => ?_
  fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- **The maximal lottery of three reports without a Condorcet winner is uniform.** -/
theorem three_voters {F : (Fin 3 → Rk (Fin 3)) → Fin 3 → ℝ} (hF : ∀ R, IsMaxL (G R) (F R))
    {R : Fin 3 → Rk (Fin 3)} (h : ∀ x, ¬ CW R x) : F R = unif := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  obtain ⟨o, ho, hw⟩ := cycle_of_noCW hodd R h
  have hs : ∑ y, wt o R y ≤ 3 := by
    simp only [wt_eq]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => contrib_sum ho (R i)).trans (by simp)
  have h1 : ∀ y, wt o R y = 1 := by
    have := hw 0; have := hw 1; have := hw 2
    rw [Fin.sum_univ_three] at hs
    intro y
    fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  rw [F_cycle hodd hF hw]
  funext y
  simp only [wlot, h1, unif]
  norm_num

/-- **The third example under the maximal lottery.** -/
theorem ex3_rest_maximal {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1/2)
    {F : (Fin 3 → Rk (Fin 3)) → Lot (Fin 3)} (hF : ∀ R, IsMaxL (G R) (F R).1) :
    F R3 = unifL ∧ AtRest (better (u3 v)) F (Fintype.card (Fin 3)) R3 := by
  refine ex3_rest hv0 hv (fun R x hx => Subtype.ext ?_) fun R h => Subtype.ext ?_
  · exact condCons (F := fun R => (F R).1) (by decide) hF R x hx
  · exact three_voters (F := fun R => (F R).1) hF h

end CycleRest
