module

public import Mathlib
public import Consent.ConsentLevels
public import Consent.CoreCriterion

@[expose] public section

/-!
# The floors of Proposition 5 with lotteries

*Consent across Levels of Delegation* (`notes/consent/consent-across-levels.md`), Proposition 5, with lotteries over finitely many outcomes. `ConsentLevels.lean` states the proposition for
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

* *That i can secure no more* is shown for item 1 in `no_more`: the others refuse wherever `i` is
  present, and then it makes no difference what `i` accepts. For item 2 it is shown for the
  behaviour that attains the bound against `i`'s refusal.
* *Groups of one* have no loss: they enact their member's ideal. The note's "a group of one harms
  nobody" holds in this sense; with the note's definition of δ read literally, a single
  participant indifferent between the ideal and another outcome would have a loss (as in
  `CoreCriterion.lean`, part 2 (a)).
* `floor_average` (**Proposition 5 (4)**): averaged over the divisions into groups of size
  `s ≥ 2`, the floor is the endowment less `Σ δ(S, i) / C(n, s)` over the sets `S` of size `s`
  without `i`. The count is `avg_divisions`, for any function of the groups: a permutation of the
  participants carries the divisions in which one set is a given group onto those in which another
  set of the same size is (`card_fiber_eq`, with `Finset.exists_equiv_extend_of_card_eq`), so each
  set of size `s` is that group in a share `1 / C(n, s)` of the divisions. Divisions are labelled
  (`divisions`, maps to `Fin q`); since each unlabelled division has the same number of labellings,
  the uniform draw is the same.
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

/-- What group `c` ends with: the proposal if every member accepts it, the random ballot otherwise. -/
noncomputable def first (ideal : V → X) (g : V → G) (prop : G → X → ℝ) (acc : V → Prop)
    (c : G) : X → ℝ := by
  classical
  exact if ∀ k ∈ members g c, acc k then prop c else rb ideal (members g c)

/-- What is enacted: the proposal M of the second stage if everyone accepts it, the fallback otherwise. -/
noncomputable def second (g : V → G) (R : G → X → ℝ) (M : X → ℝ) (acc : V → Prop) : X → ℝ := by
  classical
  exact if ∀ k, acc k then M else fallback g R

/-- **Proposition 5 (1), "and no more".** Let the other members of `i`'s group refuse, the other groups of
two or more adopt `i`'s worst outcome, groups of one enact their member's ideal, and everyone else
refuse at the second stage. Then `i`'s value is the bound of `floor_any`, whatever is proposed to `i`
and whether `i` accepts or refuses at either stage. -/
theorem no_more (U : V → X → ℝ) (ideal : V → X) (g : V → G) (i : V) (x₀ : X)
    (prop : G → X → ℝ) (M : X → ℝ) (acc acc' : V → Prop) (hn : ∃ j, j ≠ i)
    (h1 : ∀ k, k ≠ i → g k = g i → ¬ acc k) (h2 : ∀ k, k ≠ i → ¬ acc' k)
    (h3 : ∀ c, i ∉ members g c → 2 ≤ (members g c).card →
      (∀ k ∈ members g c, acc k) ∧ prop c = fun x => if x = x₀ then 1 else 0)
    (h4 : ∀ c, (members g c).card = 1 → prop c = rb ideal (members g c)) :
    eu (second g (first ideal g prop acc) M acc') (U i)
      = ∑ c, share g c * (if i ∉ members g c ∧ 2 ≤ (members g c).card then U i x₀
          else avg (members g c) (fun k => U i (ideal k))) := by
  classical
  obtain ⟨j, hj⟩ := hn
  unfold second
  rw [ite_eq_right fun h => h2 j hj (h j), eu_fallback]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : i ∉ members g c ∧ 2 ≤ (members g c).card
  · obtain ⟨ha, hp⟩ := h3 c h.1 h.2
    unfold first
    rw [ite_eq_left h, ite_eq_left ha, hp]
    simp [eu]
  rw [ite_eq_right h]
  rcases Nat.eq_zero_or_pos (members g c).card with h0 | h0
  · simp [share, h0]
  congr 1
  rw [← eu_rb]
  congr 1
  unfold first
  split_ifs with ha
  · rcases Nat.lt_or_ge (members g c).card 2 with hc | hc
    · exact h4 c (by omega)
    · -- `i`'s own group has another member, who refuses
      have hi : i ∈ members g c := by by_contra hi; exact h ⟨hi, hc⟩
      obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne (by omega : 1 < (members g c).card) i
      have e1 : g k = c := by simpa [members] using hk
      have e2 : g i = c := by simpa [members] using hi
      exact absurd (ha k hk) (h1 k hki (e1.trans e2.symm))
  · rfl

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

/-! ### Proposition 5 (4): a division drawn at random -/

section Divisions

omit [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]

/-- The divisions into `q` labelled groups of size `s`. Drawing one uniformly is drawing an
unlabelled division uniformly, since each has the same number `q!` of labellings. -/
noncomputable def divisions (q s : ℕ) : Finset (V → Fin q) :=
  univ.filter fun g => ∀ c, (members g c).card = s

/-- A permutation carrying one set onto another of the same size. -/
lemma exists_perm_image (S S' : Finset V) (h : S.card = S'.card) :
    ∃ π : Equiv.Perm V, S.image π = S' := by
  classical
  obtain ⟨e⟩ : Nonempty (S ≃ S') := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, h]
  let f : V → V := fun v => if hv : v ∈ S then (e ⟨v, hv⟩ : V) else v
  have hinj : Set.InjOn f S := fun a ha b hb hab => by
    simp only [f, Finset.mem_coe.1 ha, Finset.mem_coe.1 hb, dite_true] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := univ) (by simp)
    (Finset.subset_univ _) hinj
  let π : Equiv.Perm V := g.trans (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _)
  have hπ : ∀ v ∈ S, π v ∈ S' := fun v hv => by
    simp only [π, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, hg v hv, f, hv, dite_true]
    exact (e ⟨v, hv⟩).2
  refine ⟨π, Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact hπ v hv
  · rw [Finset.card_image_of_injective _ π.injective, h]

lemma members_comp {q : ℕ} (g : V → Fin q) (π : Equiv.Perm V) (c : Fin q) :
    members (g ∘ π.symm) c = (members g c).image π := by
  ext v
  simp only [members, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    Finset.mem_image]
  exact ⟨fun h => ⟨π.symm v, h, by simp⟩, fun ⟨w, hw, hwv⟩ => by rw [← hwv]; simpa using hw⟩

/-- Every set of size `s` is the group labelled `c` in the same number of divisions. -/
lemma card_fiber_eq {q s : ℕ} (c : Fin q) (S S' : Finset V) (hS : S.card = S'.card) :
    ((divisions (V := V) q s).filter fun g => members g c = S).card
      = ((divisions (V := V) q s).filter fun g => members g c = S').card := by
  obtain ⟨π, hπ⟩ := exists_perm_image S S' hS
  refine Finset.card_nbij' (fun g => g ∘ π.symm) (fun g => g ∘ π) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [divisions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨fun d => ?_, ?_⟩
    · rw [members_comp, Finset.card_image_of_injective _ π.injective, hg.1 d]
    · rw [members_comp, hg.2, hπ]
  · intro g hg
    simp only [divisions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have e : g ∘ π = g ∘ π.symm.symm := rfl
    refine ⟨fun d => ?_, ?_⟩
    · rw [e, members_comp, Finset.card_image_of_injective _ π.symm.injective, hg.1 d]
    · rw [e, members_comp, hg.2, ← hπ, Finset.image_image]
      simp
  · intro g _; funext v; simp
  · intro g _; funext v; simp

/-- In a division drawn uniformly, the group labelled `c` is each set of size `s` with probability
`1 / C(n, s)`. -/
lemma card_fiber {q s : ℕ} (c : Fin q) (S : Finset V) (hS : S.card = s) :
    (((divisions (V := V) q s).filter fun g => members g c = S).card : ℝ)
      = ((divisions (V := V) q s).card : ℝ) / ((Fintype.card V).choose s : ℝ) := by
  have hsum : ∑ T ∈ (univ : Finset V).powersetCard s,
      ((divisions (V := V) q s).filter fun g => members g c = T).card
        = (divisions (V := V) q s).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun g => members g c)
      (t := (univ : Finset V).powersetCard s)]
    intro g hg
    simp only [divisions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hg c⟩
  have hconst : ∀ T ∈ (univ : Finset V).powersetCard s,
      ((divisions (V := V) q s).filter fun g => members g c = T).card
        = ((divisions (V := V) q s).filter fun g => members g c = S).card := fun T hT =>
    card_fiber_eq c T S (by rw [(Finset.mem_powersetCard.1 hT).2, hS])
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, smul_eq_mul] at hsum
  have hC : 0 < (Fintype.card V).choose s := by
    rcases Nat.eq_zero_or_pos ((Fintype.card V).choose s) with h0 | h0
    · rw [h0, zero_mul] at hsum
      have : (Fintype.card V).choose s ≠ 0 := by
        rw [Nat.choose_ne_zero_iff, ← Finset.card_univ, ← hS]
        exact Finset.card_le_univ S
      exact absurd h0 this
    · exact h0
  rw [eq_div_iff (by exact_mod_cast hC.ne'), mul_comm]
  exact_mod_cast hsum

/-- **Proposition 5 (4), the count.** Averaged over the divisions into `q` groups of size `s`, the
sum over the groups without `i`, each weighted by its share, of any function `δ` of the group is
the sum of `δ` over the sets of size `s` without `i`, divided by `C(n, s)`. -/
theorem avg_divisions {q s : ℕ} (hn : Fintype.card V = q * s) (hB : (divisions (V := V) q s).Nonempty)
    (δ : Finset V → ℝ) (i : V) :
    ((divisions (V := V) q s).card : ℝ)⁻¹ * ∑ g ∈ divisions q s,
        ∑ c, (if i ∉ members g c then share g c * δ (members g c) else 0)
      = (∑ S ∈ (univ.powersetCard s).filter (fun S => i ∉ S), δ S)
          / ((Fintype.card V).choose s : ℝ) := by
  classical
  set B := divisions (V := V) q s
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hn0 : (0 : ℝ) < Fintype.card V := by
    obtain ⟨g, -⟩ := hB
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  -- the share of every group of a division is `s / n`
  let F : Finset V → ℝ := fun S => if i ∉ S then (s : ℝ) / Fintype.card V * δ S else 0
  have hterm : ∀ g ∈ B, ∀ c, (if i ∉ members g c then share g c * δ (members g c) else 0)
      = F (members g c) := fun g hg c => by
    simp only [B, divisions, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [F, share, hg c]
  rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun c _ => hterm g hg c,
    Finset.sum_comm]
  have hc : ∀ c : Fin q, ∑ g ∈ B, F (members g c)
      = (B.card : ℝ) / (Fintype.card V).choose s * ∑ S ∈ (univ : Finset V).powersetCard s, F S := by
    intro c
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g => members g c)
      (t := (univ : Finset V).powersetCard s) (fun g hg => by
        simp only [B, divisions, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hg c⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
      nsmul_eq_mul, card_fiber c S (Finset.mem_powersetCard.1 hS).2]
  rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hF : ∑ S ∈ (univ : Finset V).powersetCard s, F S
      = (s : ℝ) / Fintype.card V * ∑ S ∈ (univ.powersetCard s).filter (fun S => i ∉ S), δ S := by
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by simp only [F]; split_ifs <;> simp
  rw [hF]
  have hqs : (q : ℝ) * s = Fintype.card V := by exact_mod_cast hn.symm
  field_simp
  rw [← hqs]

end Divisions

/-- **Proposition 5 (4).** For groups of size `s ≥ 2`, the floor of `floor_rational` averaged over
the divisions into groups of size `s` is the endowment less the largest losses `δ(S, i)` of the
sets of size `s` without `i`, summed and divided by `C(n, s)`. -/
theorem floor_average {q s : ℕ} (hs : 2 ≤ s) (hn : Fintype.card V = q * s)
    (hB : (divisions (V := V) q s).Nonempty) (U : V → X → ℝ) (ideal : V → X) (i : V) :
    ((divisions (V := V) q s).card : ℝ)⁻¹ * ∑ g ∈ divisions q s,
        (avg univ (fun k => U i (ideal k))
          - ∑ c, share g c * (if i ∉ members g c ∧ 2 ≤ (members g c).card
              then delta U ideal (members g c) (U i) else 0))
      = avg univ (fun k => U i (ideal k))
        - (∑ S ∈ (univ.powersetCard s).filter (fun S => i ∉ S), delta U ideal S (U i))
          / ((Fintype.card V).choose s : ℝ) := by
  rw [← avg_divisions hn hB (fun S => delta U ideal S (U i)) i, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hB.card_pos.ne'), one_mul]
  congr 2
  refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun c _ => ?_
  simp only [divisions, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  by_cases hi : i ∈ members g c
  · simp [hi]
  · simp [hi, hg c, hs]

end ConsentFloors
