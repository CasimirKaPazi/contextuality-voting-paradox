/-
  *Consent across Levels of Delegation* (`notes/consent/consent-across-levels.md`), Proposition 7, with
  lotteries over finitely many outcomes: groups that settle before the wider agreement.

  The fallback of the whole is the mixture of the groups' results by their shares
  (`ConsentFloors.fallback`).

  * `settle_one`: **item 1**. When one group changes its result, what a participant holds changes by the
    share of the group times the difference for that participant, whatever the other groups have done;
    `settle_raises`: so it does not fall for those who weakly prefer the new result.
  * `pareto_above`: **item 2**. Whatever the groups have adopted, some lottery that everyone weakly prefers
    to the fallback is Pareto optimal: no lottery is as good for everyone and better for someone.
  * `example_holdings`: **item 3**, the example with its utilities and lotteries: a member holds 1/4 if both
    groups wait, 2/5 if only the own group settles, 0 if only the other does, and 3/20 if both do.
  * `no_harm`: **item 4**. If no group's result is worse for a participant than its random ballot, the
    participant holds at least the endowment.
-/
module

public import Mathlib
public import Consent.ConsentFloors

@[expose] public section

open Finset

namespace SettlingEarly

open CoreDraw (avg eu)
open CoreCriterion (rb eu_rb)
open ConsentLevels (members share share_nonneg avg_groups)
open ConsentFloors (fallback eu_fallback)

variable {V G X : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Fintype X]

omit [DecidableEq V] in
/-- **Item 1.** One group changes its result from R c to L. -/
theorem settle_one (g : V → G) (R : G → X → ℝ) (c : G) (L u : X → ℝ) :
    eu (fallback g (Function.update R c L)) u =
      eu (fallback g R) u + share g c * (eu L u - eu (R c) u) := by
  rw [eu_fallback, eu_fallback, ← add_sum_erase _ _ (mem_univ c),
    ← add_sum_erase (a := c) univ (fun c => share g c * eu (R c) u) (mem_univ c),
    Function.update_self, sum_congr rfl fun d hd => by
      rw [Function.update_of_ne (ne_of_mem_erase hd)]]
  ring

omit [DecidableEq V] in
/-- Those who weakly prefer what their group adopts hold at least as much as before. -/
theorem settle_raises (g : V → G) (R : G → X → ℝ) (c : G) {L u : X → ℝ} (h : eu (R c) u ≤ eu L u) :
    eu (fallback g R) u ≤ eu (fallback g (Function.update R c L)) u := by
  rw [settle_one]
  linarith [mul_nonneg (share_nonneg g c) (sub_nonneg.2 h)]

omit [Fintype X] in
lemma isClosed_iInter_of {J : Type} {P : J → (X → ℝ) → Prop} (h : ∀ j, IsClosed {p | P j p}) :
    IsClosed {p : X → ℝ | ∀ j, P j p} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

/-- **Item 2.** Among the lotteries that everyone weakly prefers to F, one that maximises the sum of the
utilities is Pareto optimal among all lotteries. -/
theorem pareto_above {W : Type} [Fintype W] (U : W → X → ℝ) {F : X → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (h1 : ∑ x, F x = 1) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ (∀ i, eu F (U i) ≤ eu p (U i)) ∧
      ∀ q : X → ℝ, (∀ x, 0 ≤ q x) → ∑ x, q x = 1 → (∀ i, eu p (U i) ≤ eu q (U i)) →
        ∀ i, eu q (U i) = eu p (U i) := by
  have hc : ∀ i, Continuous fun p : X → ℝ => eu p (U i) := fun i => by unfold eu; fun_prop
  let K : Set (X → ℝ) := {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ ∀ i, eu F (U i) ≤ eu p (U i)}
  have c1 : IsClosed {p : X → ℝ | ∀ x, 0 ≤ p x} :=
    isClosed_iInter_of (P := fun x p => 0 ≤ p x) fun x =>
      isClosed_le continuous_const (continuous_apply x)
  have c2 : IsClosed {p : X → ℝ | ∑ x, p x = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have c3 : IsClosed {p : X → ℝ | ∀ i, eu F (U i) ≤ eu p (U i)} :=
    isClosed_iInter_of (P := fun i p => eu F (U i) ≤ eu p (U i)) fun i =>
      isClosed_le continuous_const (hc i)
  have hclosed : IsClosed K := c1.inter (c2.inter c3)
  have hK : IsCompact K := IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := 1)) hclosed
    fun p hp => ⟨hp.1, fun x =>
      (single_le_sum (fun y _ => hp.1 y) (mem_univ x)).trans hp.2.1.le⟩
  have hsum : Continuous fun p : X → ℝ => ∑ i, eu p (U i) := by unfold eu; fun_prop
  obtain ⟨p, ⟨hp0, hp1, hpF'⟩, hmax⟩ := hK.exists_isMaxOn ⟨F, h0, h1, fun i => le_rfl⟩
    hsum.continuousOn
  refine ⟨p, hp0, hp1, hpF', fun q hq0 hq1 hq i => ?_⟩
  have hqK : q ∈ K := ⟨hq0, hq1, fun i => (hpF' i).trans (hq i)⟩
  have hle : ∑ i, eu q (U i) ≤ ∑ i, eu p (U i) := isMaxOn_iff.1 hmax q hqK
  have heq := le_antisymm (sum_le_sum fun i _ => hq i) hle
  exact ((sum_eq_sum_iff_of_le fun i _ => hq i).1 heq i (mem_univ i)).symm

omit [DecidableEq V] in
/-- **Item 4.** If every group's result is at least as good for u as the group's random ballot, the
fallback is worth at least the random ballot of the whole. -/
theorem no_harm [DecidableEq X] (ideal : V → X) (g : V → G) (L : G → X → ℝ) (u : X → ℝ)
    (h : ∀ c, eu (rb ideal (members g c)) u ≤ eu (L c) u) :
    avg univ (fun k => u (ideal k)) ≤ eu (fallback g L) u := by
  rw [avg_groups g, eu_fallback]
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (share_nonneg g c)
  rw [← eu_rb]; exact h c

/-! ### Item 3, the example -/

/-- Four participants in two groups of two. -/
def grp : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The outcomes are the four ideals and a compromise for each group. The own ideal is worth 1 and the
others' 0; a compromise is worth 4/5 to the members of its group and −1/2 to the others. -/
noncomputable def util (i : Fin 4) : Fin 4 ⊕ Fin 2 → ℝ
  | .inl j => if j = i then 1 else 0
  | .inr c => if grp i = c then 4 / 5 else -1 / 2

/-- The result of group c: its compromise if it settles, its random ballot if it waits. -/
noncomputable def res (s : Fin 2 → Bool) (c : Fin 2) : Fin 4 ⊕ Fin 2 → ℝ :=
  if s c then fun x => if x = .inr c then 1 else 0 else rb Sum.inl (members grp c)

lemma card_grp : ∀ c, (members grp c).card = 2 := by unfold members grp; decide

lemma eu_res (s : Fin 2 → Bool) (c : Fin 2) (i : Fin 4) : eu (res s c) (util i) =
    if grp i = c then (if s c then 4 / 5 else 1 / 2) else (if s c then -1 / 2 else 0) := by
  unfold res
  cases s c
  · simp only [Bool.false_eq_true, ite_false]
    rw [eu_rb, avg, card_grp c]
    simp only [members, sum_filter, Fin.sum_univ_four, util]
    fin_cases i <;> fin_cases c <;> simp [grp]
  · simp only [ite_true]
    simp [eu, util]

/-- What participant i holds, by whether the own group and the other group settle. -/
theorem example_holdings (s : Fin 2 → Bool) (i : Fin 4) :
    eu (fallback grp (res s)) (util i) =
      if s (grp i) then (if s (grp i + 1) then 3 / 20 else 2 / 5)
      else if s (grp i + 1) then 0 else 1 / 4 := by
  have hsh : ∀ c, share grp c = 1 / 2 := fun c => by
    unfold share; rw [card_grp, Fintype.card_fin]; norm_num
  rw [eu_fallback, Fin.sum_univ_two, hsh, hsh, eu_res, eu_res]
  have key : ∀ c : Fin 2, (1 / 2 : ℝ) * (if c = 0 then (if s 0 then 4 / 5 else 1 / 2)
      else (if s 0 then -1 / 2 else 0)) + 1 / 2 * (if c = 1 then (if s 1 then 4 / 5 else 1 / 2)
      else (if s 1 then -1 / 2 else 0)) =
      if s c then (if s (c + 1) then 3 / 20 else 2 / 5) else if s (c + 1) then 0 else 1 / 4 := by
    intro c
    fin_cases c
    · cases h0 : s 0 <;> cases h1 : s 1 <;> simp [h0, h1] <;> norm_num
    · have e : (1 : Fin 2) + 1 = 0 := rfl
      cases h0 : s 0 <;> cases h1 : s 1 <;> simp [h0, h1, e] <;> norm_num
  exact key (grp i)

end SettlingEarly
