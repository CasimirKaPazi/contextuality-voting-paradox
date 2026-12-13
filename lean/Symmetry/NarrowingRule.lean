/-
  Condition 1′ of Proposition 11 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 8 and Appendix
  A): maximal lotteries on rankings with equal ranks, with ties broken by
  voters drawn in turn and then by a strict order of the candidates, are
  independent of clones, assembled from Steps 1, 2 and 4.

  Setting. As in `Narrowing.lean`: ballots are lists of classes, the
  candidates of p are `Option O` with x = `none`, those of p′ are `O ⊕ X`.
  `rule` draws the voters with `DrawnVoters.E` (the ballots D with weights
  w, read as lists of classes by `bal`), narrows the set F of lotteries by
  each in turn (`Narrowing.narrowSeq`), and then by an order drawn from the
  orders ρ i with weights π i; a strict order leaves one lottery
  (`narrowL_strict`, `pick`).
  * `narrowSeq_newImgs`: the voters of p′ whose ballot of p has come up
    already can be dropped (from `Narrowing.narrowSeq_dup`).
  * `clones_rule`: for compact nonempty sets F of lotteries of p and E of
    divisions, the rule for p′ starting from F ⊗ E, merged, is the rule for
    p starting from F. The voters of p′ become those of p by a map m, each
    ballot of the form of Step 1 (`Narrowing.Form`), and a ballot of p gets
    the total weight of the ballots of p′ that merge to it. The proof puts
    together `DrawnVoters.E_clones`, `Narrowing.step2_seq` and
    `Narrowing.step4`.
  * `prop11_clones`: the same for maximal lotteries, F and E the maximal
    lotteries of p and of the clones among themselves, with margins as in
    `ClonesMaximal.CloneMargins` (`Narrowing.maxSet_tensor`).

  The order enters as hypotheses: the orders of p′ go to those of p by a
  map n that keeps X consecutive and puts x in its place, with the weight
  of an order of p the total weight of the orders of p′ that go to it, and
  the orders of p are strict. That the order drawn along the tree of clone
  sets has this property is Step 3 (c). Likewise the margins G, G′ and H
  are taken with `CloneMargins` rather than computed from the ballots, and
  that the ballots of p′ have X together (`Form`) is the hypothesis that X
  is a set of clones in this encoding.

  Not here: condition 2′ (Proposition 9, `MaximalLotteries.prop9`) and the
  decomposition tree itself (Chein, Habib and Maurer 1981), which the note
  takes from the literature.
-/

module

public import Mathlib
public import Symmetry.Narrowing
public import Symmetry.DrawnVoters

@[expose] public section

open Finset

namespace NarrowingRule

open Narrowing
open ClonesMaximal (merge)

/-! ### The rule -/

section Rule

variable {C : Type*}

/-- The lottery left by a set: its member if it has one (after a strict
    order there is exactly one). -/
noncomputable def pick (T : Set (C → ℝ)) : C → ℝ := by
  classical exact if h : T.Nonempty then h.some else 0

lemma pick_mem {T : Set (C → ℝ)} (h : T.Nonempty) : pick T ∈ T := by
  classical
  simp only [pick, h, ↓reduceDIte]
  exact h.some_mem

/-- After narrowing by a ballot, the total of each of its classes is
    constant. -/
lemma tot_const {K : Finset C} :
    ∀ {L : List (Finset C)}, K ∈ L → ∀ (S : Set (C → ℝ)), ∀ q ∈ narrowL L S,
      ∀ q' ∈ narrowL L S, tot K q = tot K q'
  | K' :: L, hK, S, q, hq, q', hq' => by
    have hsub := narrowL_subset L (N (tot K') S)
    rcases List.mem_cons.1 hK with rfl | hK
    · have h1 := (hsub hq).2 q' (hsub hq').1
      have h2 := (hsub hq').2 q (hsub hq).1
      linarith
    · exact tot_const hK _ q hq q' hq'

/-- A strict order (every candidate a class of its own) leaves at most one
    lottery. -/
lemma narrowL_strict {L : List (Finset C)} (hL : ∀ c, {c} ∈ L) (S : Set (C → ℝ)) :
    (narrowL L S).Subsingleton := by
  intro q hq q' hq'
  funext c
  have := tot_const (hL c) S q hq q' hq'
  simpa [tot] using this

variable {β ι : Type*} [DecidableEq β]

/-- **The rule of Proposition 11**, for a set F of lotteries (the maximal
    lotteries): the voters are drawn in turn (`DrawnVoters.E`, with the
    weights w of the ballots D, read as lists of classes by `bal`), each
    narrows the set, and then an order drawn with the weights π from the
    orders ρ narrows it to one lottery. -/
noncomputable def rule (w : β → ℝ) (D : Finset β) (bal : β → List (Finset C))
    (F : Set (C → ℝ)) (I : Finset ι) (π : ι → ℝ) (ρ : ι → List (Finset C)) : C → ℝ :=
  DrawnVoters.E w D fun s => ∑ i ∈ I, π i • pick (narrowL (ρ i) (narrowSeq (s.map bal) F))

omit [DecidableEq β] in
/-- Ballots whose image has come up change nothing, so the voters of p′
    may be replaced by the new images (`DrawnVoters.newImgs`). -/
lemma narrowSeq_newImgs {γ : Type*} [DecidableEq γ] (m : β → γ) (bal : γ → List (Finset C)) :
    ∀ (s : List β) (T : Finset γ) (pre : List (List (Finset C))), (∀ c ∈ T, bal c ∈ pre) →
      ∀ F : Set (C → ℝ), narrowSeq (pre ++ s.map (bal ∘ m)) F =
        narrowSeq (pre ++ (DrawnVoters.newImgs m T s).map bal) F
  | [], _, _, _, _ => by simp [DrawnVoters.newImgs]
  | b :: s, T, pre, hT, F => by
    by_cases hb : m b ∈ T
    · simp only [List.map_cons, DrawnVoters.newImgs, hb, ↓reduceIte, Function.comp]
      rw [narrowSeq_dup (hT _ hb)]
      exact narrowSeq_newImgs m bal s T pre hT F
    · simp only [List.map_cons, DrawnVoters.newImgs, hb, ↓reduceIte, Function.comp]
      have := narrowSeq_newImgs m bal s (insert (m b) T) (pre ++ [bal (m b)]) (by
        intro c hc
        rcases mem_insert.1 hc with rfl | hc
        · simp
        · simp [hT c hc]) F
      simpa [Function.comp] using this

omit [DecidableEq β] in
lemma narrowSeq_compact (rs : List (List (Finset C))) {S : Set (C → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) : IsCompact (narrowSeq rs S) ∧ (narrowSeq rs S).Nonempty := by
  induction rs generalizing S with
  | nil => exact ⟨hS, hne⟩
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := narrowL_compact r hS hne
    exact ih h1 h2

end Rule

/-! ### Condition 1′ -/

section Clones

variable {O X : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X]

/-- The merge as a linear map. -/
def mergeL : (O ⊕ X → ℝ) →ₗ[ℝ] (Option O → ℝ) where
  toFun := merge
  map_add' q q' := by
    funext a; cases a <;> simp [merge, sum_add_distrib]
  map_smul' c q := by
    funext a; cases a <;> simp [merge, mul_sum]

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- The merge of the lottery left for p′ is the lottery left for p. -/
lemma merge_pick {T' : Set (O ⊕ X → ℝ)} {T : Set (Option O → ℝ)} (h : merge '' T' = T)
    (hT : T.Nonempty) (hsub : T.Subsingleton) : merge (pick T') = pick T := by
  have hT' : T'.Nonempty := by
    obtain ⟨t, ht⟩ := hT; rw [← h] at ht; obtain ⟨q, hq, -⟩ := ht; exact ⟨q, hq⟩
  exact hsub (h ▸ Set.mem_image_of_mem merge (pick_mem hT')) (pick_mem hT)

variable {β γ ι ι' : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq ι]

omit [DecidableEq X] in
/-- **Condition 1′ of Proposition 11** (Appendix A), for any compact
    nonempty sets of lotteries F of p and E of divisions (for maximal
    lotteries, `prop11_clones`). The ballots β of p′ (weights w on D, lists
    of classes `bal'`) become the ballots γ of p by m (lists of classes
    `bal`, the weight of a ballot of p being the total of those that merge
    to it), each of the form of Step 1 with the restriction `rX` to X. The
    orders ρ' of p′ (weights π' on I') become the orders ρ of p (weights π
    on I) by n, keeping X consecutive, and every order of p is strict
    (Step 3 (c), taken here as these hypotheses). Then the lottery of the
    rule for p′ starting from F ⊗ E, merged, is the lottery of the rule
    for p starting from F. -/
theorem clones_rule {F : Set (Option O → ℝ)} {E : Set (X → ℝ)} (hF : IsCompact F)
    (hFne : F.Nonempty) (hF0 : ∀ s ∈ F, 0 ≤ s none) (hE : IsCompact E) (hEne : E.Nonempty)
    (hEd : Narrowing.Div E)
    (w : β → ℝ) {D : Finset β} (hpos : ∀ b ∈ D, 0 < w b)
    (bal' : β → List (Finset (O ⊕ X))) (bal : γ → List (Finset (Option O))) (m : β → γ)
    (rX : β → List (Finset X)) (hform : ∀ b, Form (bal' b) (bal (m b)) (rX b))
    (I' : Finset ι') (π' : ι' → ℝ) (ρ' : ι' → List (Finset (O ⊕ X)))
    (I : Finset ι) (π : ι → ℝ) (ρ : ι → List (Finset (Option O))) (n : ι' → ι)
    (hn : ∀ i' ∈ I', n i' ∈ I) (hπ : ∀ i ∈ I, π i = ∑ i' ∈ I'.filter (fun i' => n i' = i), π' i')
    (hρ : ∀ i' ∈ I', ∃ (A B : List (Finset (Option O))) (Ks : List (Finset X)),
      (∀ k, ∃ K ∈ Ks, k ∈ K) ∧ ρ' i' = A.map pre ++ Ks.map img ++ B.map pre ∧
        ρ (n i') = A ++ [{none}] ++ B)
    (hstrict : ∀ i ∈ I, ∀ c, {c} ∈ ρ i) :
    merge (rule w D bal' (tensor F E) I' π' ρ') =
      rule (fun c => ∑ b ∈ D.filter (fun b => m b = c), w b) (D.image m) bal F I π ρ := by
  show mergeL _ = _
  unfold rule
  refine DrawnVoters.E_clones m w hpos mergeL _ _ fun s => ?_
  -- the voters: Step 2, and the ballots whose image has come up
  set S := narrowSeq (s.map (bal ∘ m)) F
  set E' := narrowSeq (s.map rX) E
  have hseq : narrowSeq (s.map bal') (tensor F E) = tensor S E' := by
    have := step2_seq (s.map fun b => (bal' b, bal (m b), rX b))
      (fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        exact hform b) hF hFne hF0 hE hEne hEd
    rw [List.map_map, List.map_map, List.map_map] at this
    exact this
  have hS : narrowSeq ((DrawnVoters.newImgs m ∅ s).map bal) F = S := by
    have := narrowSeq_newImgs m bal s ∅ [] (by simp) F
    simpa using this.symm
  have hSc := narrowSeq_compact (s.map (bal ∘ m)) hF hFne
  have hEc := narrowSeq_compact (s.map rX) hE hEne
  rw [hS, map_sum]
  have hterm : ∀ i' ∈ I', mergeL (π' i' • pick (narrowL (ρ' i')
      (narrowSeq (s.map bal') (tensor F E)))) = π' i' • pick (narrowL (ρ (n i')) S) := by
    intro i' hi'
    obtain ⟨A, B, Ks, hcov, h1, h2⟩ := hρ i' hi'
    rw [map_smul, hseq, h1, h2]
    congr 1
    have h4 := step4 A B hcov hSc.1 hSc.2 (fun q hq => hF0 q (narrowSeq_subset _ F hq)) hEc.1
      hEc.2 (fun e he => hEd e (narrowSeq_subset _ E he))
    rw [← h2] at h4 ⊢
    exact merge_pick h4 (narrowL_compact _ hSc.1 hSc.2).2
      (narrowL_strict (hstrict _ (hn i' hi')) S)
  rw [sum_congr rfl hterm, ← sum_fiberwise_of_maps_to hn]
  refine sum_congr rfl fun i hi => ?_
  rw [hπ i hi, sum_smul]
  refine sum_congr rfl fun i' hi' => ?_
  rw [(mem_filter.1 hi').2]

omit [DecidableEq X] in
/-- **Condition 1′ of Proposition 11 for maximal lotteries**: with margins
    as in `ClonesMaximal.CloneMargins` (for profiles, the margins of p′
    restricted to X are H), the lottery of the rule for p′, merged, is the
    lottery of the rule for p, under the hypotheses of `clones_rule` on the
    ballots and the orders. -/
theorem prop11_clones [Nonempty X] {G : Option O → Option O → ℝ}
    {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ} (hG : ClonesMaximal.Skew G)
    (hH : ClonesMaximal.Skew H) (hc : ClonesMaximal.CloneMargins G G' H)
    (w : β → ℝ) {D : Finset β} (hpos : ∀ b ∈ D, 0 < w b)
    (bal' : β → List (Finset (O ⊕ X))) (bal : γ → List (Finset (Option O))) (m : β → γ)
    (rX : β → List (Finset X)) (hform : ∀ b, Form (bal' b) (bal (m b)) (rX b))
    (I' : Finset ι') (π' : ι' → ℝ) (ρ' : ι' → List (Finset (O ⊕ X)))
    (I : Finset ι) (π : ι → ℝ) (ρ : ι → List (Finset (Option O))) (n : ι' → ι)
    (hn : ∀ i' ∈ I', n i' ∈ I) (hπ : ∀ i ∈ I, π i = ∑ i' ∈ I'.filter (fun i' => n i' = i), π' i')
    (hρ : ∀ i' ∈ I', ∃ (A B : List (Finset (Option O))) (Ks : List (Finset X)),
      (∀ k, ∃ K ∈ Ks, k ∈ K) ∧
      ρ' i' = A.map pre ++ Ks.map img ++ B.map pre ∧ ρ (n i') = A ++ [{none}] ++ B)
    (hstrict : ∀ i ∈ I, ∀ c, {c} ∈ ρ i) :
    merge (rule w D bal' (MaximalLotteries.maxSet G') I' π' ρ') =
      rule (fun c => ∑ b ∈ D.filter (fun b => m b = c), w b) (D.image m) bal
        (MaximalLotteries.maxSet G) I π ρ := by
  rw [maxSet_tensor hG hH hc]
  obtain ⟨f, hf⟩ := MaximalLotteries.exists_maxL hG
  obtain ⟨e, he⟩ := MaximalLotteries.exists_maxL hH
  exact clones_rule (MaximalLotteries.isCompact_maxSet G) ⟨f, hf⟩ (fun s hs => hs.1 none)
    (MaximalLotteries.isCompact_maxSet H) ⟨e, he⟩ (fun e he => ⟨he.1, he.2.1⟩) w hpos bal' bal
    m rX hform I' π' ρ' I π ρ n hn hπ hρ hstrict

end Clones

end NarrowingRule
