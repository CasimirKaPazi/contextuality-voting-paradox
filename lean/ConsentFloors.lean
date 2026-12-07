module

public import Mathlib
public import ConsentLevels
public import CoreCriterion

@[expose] public section

/-!
# The floors of Proposition 5 with lotteries

*Consent across Levels of Delegation* (`notes/consent-across-levels.md`), Proposition 5, items 1
to 3, with lotteries over finitely many outcomes. `ConsentLevels.lean` states the proposition for
values under one utility, with the losses of the groups as given numbers; here the groups' results
are lotteries, and the losses are the largest losses of *CORE and the Formal Results*, Section 3b,
attained by `CoreCriterion.exists_worst`.

The setting: participants `V`, a division into groups `g : V → G` with `members g c` the members
of group `c` and `share g c` its share; outcomes `X`, utilities `U`, ideals `ideal`, random
ballots `rb` and expected utility `eu` as in `CoreDraw.lean` and `CoreCriterion.lean`. A
participant `i` who refuses everything fixes the result of the own group to its random ballot, and
since `i` refuses at the second stage too, the outcome is the fallback of the second stage
(`fallback`), the mixture of the groups' results (`result`) by their shares. A group of one enacts
its member's ideal, its random ballot; a group of two or more without `i` adopts some lottery.

* `floor_any` (**Proposition 5 (1)**, the value): against any lotteries of the other groups `i`'s
  value is at least the sum, by the shares, of `i`'s endowment in the own group and in the groups
  of one, and of the value of `i`'s worst outcome `x₀` for the other groups; and adopting `x₀`
  attains it. Written out, this sum is the note's
  `(n_G / n) e_i(G) + (1/n) Σ_j u_i(a_j) + (n − n_G − k) w_i / n`.
* `floor_rational` (**Proposition 5 (2)**): if every group of two or more without `i` adopts a
  lottery its members accept, `i`'s value is at least `e_i(V) − Σ (n_G / n) δ(G, i)`, with
  `δ(G, i)` the largest loss (`delta`, a minimum by `worst`); and adopting worst lotteries attains
  it.
* `endowment_iff` (**Proposition 5 (3)**): every participant keeps the endowment against
  individually rational others under every division exactly when no group of two or more can
  harm an outsider at one step (`CoreCriterion.CannotHarm`); the converse with the division into
  the harmful group and single participants.

Differences from the note.

* *That i can secure no more* (items 1 and 2) is shown for the behaviour that attains the bound
  against `i`'s refusal. The note's further step, that the others can refuse wherever `i` is
  present so that accepting does not help `i`, is not formalised: `i`'s other strategies are not
  modelled.
* *Groups of one* have no loss: they enact their member's ideal. The note's "a group of one harms
  nobody" holds in this sense; with the note's definition of δ read literally, a single
  participant indifferent between the ideal and another outcome would have a loss (as in
  `CoreCriterion.lean`, part 2 (a)).

Not here: Proposition 5 (4), the average over divisions.
-/

open Finset

namespace ConsentFloors

open CoreDraw (avg eu)
open CoreCriterion (rb eu_rb rb_nonneg rb_sum Acceptable exists_worst CannotHarm)
open ConsentLevels (members share share_nonneg avg_groups floor_ge floor_eq endowment_kept
  harm_below)

variable {V G X : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Fintype X]
  [DecidableEq X]

/-! ### The two-level procedure, seen by a participant who refuses -/

/-- The result of group `c` when participant `i` refuses everything: a group of two or more
without `i` adopts the lottery `L c`; `i`'s own group and every group of one fall back on their
random ballot (a single participant's is the ideal). -/
noncomputable def result (ideal : V → X) (g : V → G) (i : V) (L : G → X → ℝ) (c : G) : X → ℝ :=
  if i ∉ members g c ∧ 2 ≤ (members g c).card then L c else rb ideal (members g c)

/-- The fallback of the second stage: the mixture of the groups' results by their shares. Since
`i` refuses at the second stage as well, it is what is enacted. -/
noncomputable def fallback (g : V → G) (R : G → X → ℝ) : X → ℝ :=
  fun x => ∑ c, share g c * R c x

omit [DecidableEq V] [DecidableEq X] in
lemma eu_fallback (g : V → G) (R : G → X → ℝ) (u : X → ℝ) :
    eu (fallback g R) u = ∑ c, share g c * eu (R c) u := by
  unfold eu fallback
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring

omit [Fintype G] in
lemma eu_result_other (ideal : V → X) (g : V → G) (i : V) (L : G → X → ℝ) (c : G)
    (h : ¬ (i ∉ members g c ∧ 2 ≤ (members g c).card)) (u : X → ℝ) :
    eu (result ideal g i L c) u = avg (members g c) (fun k => u (ideal k)) := by
  unfold result
  split_ifs
  exact eu_rb ideal _ u

omit [Fintype G] [Fintype X] in
lemma result_pos (ideal : V → X) (g : V → G) (i : V) (L : G → X → ℝ) (c : G)
    (h : i ∉ members g c ∧ 2 ≤ (members g c).card) : result ideal g i L c = L c := by
  unfold result
  split_ifs
  rfl

/-! ### The largest loss of a group, as a minimum -/

/-- A lottery worst for `u` among those the members of `S` accept (`CoreCriterion.exists_worst`);
the random ballot for the empty group. -/
noncomputable def worst (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (u : X → ℝ) : X → ℝ :=
  if h : S.Nonempty then Classical.choose (exists_worst U ideal S h u) else rb ideal S

/-- The largest loss `δ(S, u)` that a lottery the members of `S` accept can cause `u`, relative
to the random ballot over `S`. -/
noncomputable def delta (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (u : X → ℝ) : ℝ :=
  avg S (fun k => u (ideal k)) - eu (worst U ideal S u) u

omit [Fintype V] [DecidableEq V] in
lemma worst_spec (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty)
    (u : X → ℝ) : Acceptable U ideal S (worst U ideal S u) ∧
      ∀ L, Acceptable U ideal S L → eu (worst U ideal S u) u ≤ eu L u := by
  simp only [worst, hS, dite_true]
  exact Classical.choose_spec (exists_worst U ideal S hS u)

omit [Fintype V] [DecidableEq V] in
lemma acceptable_rb (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty) :
    Acceptable U ideal S (rb ideal S) :=
  ⟨rb_nonneg ideal S, rb_sum ideal S hS, fun m _ => by rw [eu_rb]⟩

omit [Fintype V] [DecidableEq V] in
lemma delta_nonneg (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty)
    (u : X → ℝ) : 0 ≤ delta U ideal S u := by
  have := (worst_spec U ideal S hS u).2 _ (acceptable_rb U ideal S hS)
  rw [eu_rb] at this
  unfold delta; linarith

omit [Fintype V] [DecidableEq V] in
lemma le_of_acceptable (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty)
    (u : X → ℝ) (L : X → ℝ) (hL : Acceptable U ideal S L) :
    avg S (fun k => u (ideal k)) - delta U ideal S u ≤ eu L u := by
  have := (worst_spec U ideal S hS u).2 L hL
  unfold delta; linarith

/-! ### Proposition 5 -/

/-- **Proposition 5 (1), the value.** Let `i` refuse everything and let the other groups of two or
more adopt any lotteries. Then `i`'s value is at least the sum over the groups, by their shares,
of the random ballot for `i`'s own group and for groups of one, and of the value `w` of `i`'s
worst outcome for the other groups; and the others attain it by adopting that worst outcome. -/
theorem floor_any (U : V → X → ℝ) (ideal : V → X) (g : V → G) (i : V) (x₀ : X)
    (hx₀ : ∀ x, U i x₀ ≤ U i x) :
    (∀ L : G → X → ℝ, (∀ c x, 0 ≤ L c x) → (∀ c, ∑ x, L c x = 1) →
      ∑ c, share g c * (if i ∉ members g c ∧ 2 ≤ (members g c).card then U i x₀
          else avg (members g c) (fun k => U i (ideal k)))
        ≤ eu (fallback g (result ideal g i L)) (U i)) ∧
    eu (fallback g (result ideal g i (fun _ x => if x = x₀ then 1 else 0))) (U i)
      = ∑ c, share g c * (if i ∉ members g c ∧ 2 ≤ (members g c).card then U i x₀
          else avg (members g c) (fun k => U i (ideal k))) := by
  classical
  refine ⟨fun L hL0 hL1 => ?_, ?_⟩
  · rw [eu_fallback]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (share_nonneg g c)
    split_ifs with h
    · rw [result_pos ideal g i L c h]
      calc U i x₀ = ∑ x, L c x * U i x₀ := by rw [← Finset.sum_mul, hL1 c, one_mul]
        _ ≤ eu (L c) (U i) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx₀ x)
          (hL0 c x)
    · rw [eu_result_other ideal g i L c h]
  · rw [eu_fallback]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · simp [result, h, eu]
    · rw [eu_result_other ideal g i _ c h]

/-- **Proposition 5 (2).** Let `i` refuse everything, and let every group of two or more without
`i` adopt a lottery its members accept. Then `i`'s value is at least the endowment less the
largest losses `δ(G, i)` of those groups weighted by their shares; and the groups attain it by
adopting lotteries worst for `i`. -/
theorem floor_rational (U : V → X → ℝ) (ideal : V → X) (g : V → G) (i : V) :
    (∀ L : G → X → ℝ, (∀ c, i ∉ members g c → 2 ≤ (members g c).card →
        Acceptable U ideal (members g c) (L c)) →
      avg univ (fun k => U i (ideal k))
          - ∑ c, share g c * (if i ∉ members g c ∧ 2 ≤ (members g c).card
              then delta U ideal (members g c) (U i) else 0)
        ≤ eu (fallback g (result ideal g i L)) (U i)) ∧
    (∀ c, i ∉ members g c → 2 ≤ (members g c).card →
      Acceptable U ideal (members g c) (worst U ideal (members g c) (U i))) ∧
    eu (fallback g (result ideal g i fun c => worst U ideal (members g c) (U i))) (U i)
      = avg univ (fun k => U i (ideal k))
          - ∑ c, share g c * (if i ∉ members g c ∧ 2 ≤ (members g c).card
              then delta U ideal (members g c) (U i) else 0) := by
  have hne : ∀ c, 2 ≤ (members g c).card → (members g c).Nonempty := fun c h =>
    Finset.card_pos.1 (by omega)
  refine ⟨fun L hL => ?_, fun c hi h2 => (worst_spec U ideal _ (hne c h2) (U i)).1, ?_⟩
  · rw [eu_fallback]
    refine floor_ge g _ _ _ fun c _ => ?_
    by_cases h : i ∉ members g c ∧ 2 ≤ (members g c).card
    · simp only [h, not_false_eq_true, and_self, ite_true, result_pos ideal g i L c h]
      exact le_of_acceptable U ideal _ (hne c h.2) (U i) (L c) (hL c h.1 h.2)
    · rw [eu_result_other ideal g i L c h]
      simp only [h, ite_false, sub_zero, le_refl]
  · rw [eu_fallback]
    refine floor_eq g _ _ _ fun c _ => ?_
    by_cases h : i ∉ members g c ∧ 2 ≤ (members g c).card
    · simp only [h, not_false_eq_true, and_self, ite_true, result_pos ideal g i _ c h, delta]
      ring
    · rw [eu_result_other ideal g i _ c h]
      simp only [h, ite_false, sub_zero]

/-- **Proposition 5 (3).** Every participant keeps the endowment against individually rational
others under every division into groups exactly when no group of two or more can harm an outsider
at one step. Divisions are labelled by the participants (`g : V → V`); the converse uses the
division into the harmful group and single participants. -/
theorem endowment_iff (U : V → X → ℝ) (ideal : V → X) :
    (∀ (g : V → V) (i : V) (L : V → X → ℝ), (∀ c, i ∉ members g c → 2 ≤ (members g c).card →
        Acceptable U ideal (members g c) (L c)) →
      avg univ (fun k => U i (ideal k)) ≤ eu (fallback g (result ideal g i L)) (U i)) ↔
    ∀ S : Finset V, 2 ≤ S.card → ∀ j ∉ S, CannotHarm U ideal S (U j) := by
  constructor
  · intro h S hS j hj
    by_contra hn
    simp only [CannotHarm, not_forall, not_le] at hn
    obtain ⟨L₀, hL0, hL1, hpref, hlt⟩ := hn
    obtain ⟨s₀, hs₀⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    -- the division into `S` and single participants
    let g : V → V := fun v => if v ∈ S then s₀ else v
    have hmS : members g s₀ = S := by
      ext v; by_cases hv : v ∈ S
      · simp [members, g, hv]
      · simp only [members, g, hv, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hv (h ▸ hs₀), False.elim⟩
    have hmo : ∀ c, c ≠ s₀ → (members g c).Nonempty → members g c = {c} := by
      intro c hc ⟨v, hv⟩
      simp only [members, g, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hvS : v ∈ S
      · simp [hvS] at hv; exact absurd hv.symm hc
      · simp only [hvS, ite_false] at hv
        subst hv
        ext w; by_cases hw : w ∈ S
        · simp only [members, g, hw, ite_true, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          exact ⟨fun h => absurd h.symm hc, fun h => absurd (h ▸ hw) hvS⟩
        · simp [members, g, hw]
    have := h g j (fun _ => L₀) (fun c hj' h2 => by
      by_cases hc : c = s₀
      · subst hc; rw [hmS] at h2 ⊢; exact ⟨hL0, hL1, hpref⟩
      · have := hmo c hc (Finset.card_pos.1 (by omega)); rw [this] at h2; simp at h2)
    rw [eu_fallback] at this
    have hV : Nonempty V := ⟨j⟩
    refine absurd this (not_le.2 (harm_below g _ _ s₀ (by rw [hmS]; exact ⟨s₀, hs₀⟩) ?_ ?_))
    · rw [result_pos ideal g j _ s₀ (by rw [hmS]; exact ⟨hj, hS⟩), hmS]
      exact hlt
    · intro c hc hne
      exact eu_result_other ideal g j _ c (by rw [hmo c hc hne]; simp) (U j)
  · intro h g i L hL
    rw [eu_fallback]
    refine endowment_kept g _ _ fun c hc => ?_
    by_cases hg : i ∉ members g c ∧ 2 ≤ (members g c).card
    · rw [result_pos ideal g i L c hg]
      obtain ⟨hL0, hL1, hp⟩ := hL c hg.1 hg.2
      exact h _ hg.2 i hg.1 (L c) hL0 hL1 hp
    · rw [eu_result_other ideal g i L c hg]

end ConsentFloors
