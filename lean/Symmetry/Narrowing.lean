/-
  Steps 1 and 4 of Appendix A of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`): narrowing sets of
  lotteries by ballots with equal ranks, with a set of clones.

  Setting. A ballot is given by its classes from the top (a list of finite
  sets). Narrowing a set of lotteries by it keeps those with the largest
  total for the first class (`N`, `tot`), among them those with the largest
  for the second, and so on (`narrowL`). The candidates of p are `Option O`,
  with x = `none`; those of p′ are `O ⊕ X`. For a set S of lotteries of p
  and a set E of divisions of the share of x among the clones (`Div`),
  S ⊗ E (`tensor`) is the set of lotteries of p′ whose merge lies in S and
  whose restriction to X is the probability of x times a member of E.
  * `maxSet_tensor`: the maximal lotteries of p′ are F ⊗ D, F those of p and
    D those of the clones among themselves, from the Lemma of Section 4
    (`ClonesMaximal.lemma_clones`).
  * `narrow_join`: Step 1 for a ballot whose classes do not split X (X in
    one class, possibly with outsiders, `pre`): every class total of p′ is
    a class total of p at the merge, and only S is narrowed
    (`N_tensor_merge`).
  * `step1`: Step 1 for a ballot in which X fills consecutive classes that
    contain no outsider (`img`): narrowing S ⊗ E gives the narrowing of S by
    the ballot with x alone in their place, ⊗ the narrowing of E by the
    classes of X. The proof is the note's (`N_tensor_clone`, `narrow_run`):
    the total of a class of clones is the probability of x times the share
    of the class; if the largest share is zero the class narrows nothing,
    if the largest probability of x is zero the division does not matter,
    and otherwise the class narrows both. Since the classes cover X, some
    class has a positive share in every division, so the merge ends up
    narrowed by x (`narrow_run_cover`).
  * `step1_form`, `step2_seq`: both forms of a ballot together (`Form`),
    and Step 2 along one sequence of voters: the set for p′ is S ⊗ E, with
    S the set for p after the same voters. The distribution over the
    sequences is `DrawnVoters.E_clones`.
  * `narrowL_stable`, `narrowSeq_dup`: narrowing again by a ballot that has
    already come up changes nothing, so the voters of p′ whose ballot of p
    has already come up can be dropped (as `DrawnVoters.newImgs` does).
  * `step4`: Step 4. A strict order of p′ with X consecutive is such a
    ballot, and the lotteries it leaves for p′ merge to those that the order
    with x in place of X leaves for p (`merge_image_tensor`).

  The sets are taken compact and nonempty, as the maximal lotteries are
  (`MaximalLotteries.isCompact_maxSet`), so that every narrowing has a
  largest total.

  Elsewhere: the tree of clone sets and the order drawn along it (Step 3
  (c), `CloneOrder.lean`, `CloneTree.lean`); the assembly of condition 1′ is in `NarrowingRule.lean`.
-/

module

public import Mathlib
public import Symmetry.MaximalLotteries

@[expose] public section

open Finset

namespace Narrowing

open ClonesMaximal (merge)
open MaximalLotteries (compose merge_compose)
open Schulze (proj)

/-! ### Narrowing a set of lotteries -/

section Narrow

variable {β : Type*}

/-- The members of S at which ℓ is largest. -/
def N (ℓ : (β → ℝ) → ℝ) (S : Set (β → ℝ)) : Set (β → ℝ) := {q | q ∈ S ∧ ∀ q' ∈ S, ℓ q' ≤ ℓ q}

/-- The total of a class. -/
def tot (C : Finset β) (q : β → ℝ) : ℝ := ∑ c ∈ C, q c

/-- Narrowing by a ballot given by its classes, from the top: the largest
    total for the first class, among those the largest for the second, and
    so on. -/
def narrowL (L : List (Finset β)) (S : Set (β → ℝ)) : Set (β → ℝ) :=
  L.foldl (fun S C => N (tot C) S) S

lemma narrowL_append (L₁ L₂ : List (Finset β)) (T : Set (β → ℝ)) :
    narrowL (L₁ ++ L₂) T = narrowL L₂ (narrowL L₁ T) := List.foldl_append

lemma N_subset (ℓ : (β → ℝ) → ℝ) (S : Set (β → ℝ)) : N ℓ S ⊆ S := fun _ h => h.1

lemma N_idem (ℓ : (β → ℝ) → ℝ) (S : Set (β → ℝ)) : N ℓ (N ℓ S) = N ℓ S := by
  ext q
  constructor
  · rintro ⟨h1, _⟩; exact h1
  · intro h; exact ⟨h, fun q' hq' => h.2 q' hq'.1⟩

lemma continuous_tot (C : Finset β) : Continuous (tot C) :=
  continuous_finsetSum _ fun c _ => continuous_apply c

/-- Narrowing keeps a nonempty compact set nonempty and compact. -/
lemma N_compact {ℓ : (β → ℝ) → ℝ} (hℓ : Continuous ℓ) {S : Set (β → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) : IsCompact (N ℓ S) ∧ (N ℓ S).Nonempty := by
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn hne hℓ.continuousOn
  have hN : N ℓ S = S ∩ {p | ℓ q ≤ ℓ p} := by
    ext p
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, h q hq⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, fun q' hq' => (hmax hq').trans h⟩
  refine ⟨?_, ⟨q, hq, fun q' hq' => hmax hq'⟩⟩
  rw [hN]
  exact hS.inter_right (isClosed_le continuous_const hℓ)

lemma narrowL_compact (L : List (Finset β)) {S : Set (β → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) : IsCompact (narrowL L S) ∧ (narrowL L S).Nonempty := by
  induction L generalizing S with
  | nil => exact ⟨hS, hne⟩
  | cons C L ih =>
    obtain ⟨h1, h2⟩ := N_compact (continuous_tot C) hS hne
    exact ih h1 h2

lemma narrowL_subset (L : List (Finset β)) (S : Set (β → ℝ)) : narrowL L S ⊆ S := by
  induction L generalizing S with
  | nil => exact subset_rfl
  | cons C L ih => exact (ih _).trans (N_subset _ _)

/-- **Narrowing again changes nothing.** After narrowing by a ballot, every
    class total of the ballot is constant on the set and on its subsets, so
    narrowing a subset by the same ballot again leaves it as it is. -/
lemma narrowL_stable (r : List (Finset β)) :
    ∀ {S T : Set (β → ℝ)}, T ⊆ narrowL r S → narrowL r T = T := by
  induction r with
  | nil => intro S T _; rfl
  | cons C r ih =>
    intro S T hT
    have hTN : T ⊆ N (tot C) S := hT.trans (narrowL_subset r _)
    have hN : N (tot C) T = T := by
      ext q; constructor
      · exact fun h => h.1
      · intro hq
        refine ⟨hq, fun q' hq' => ?_⟩
        have h1 := (hTN hq').2 q (hTN hq).1
        have h2 := (hTN hq).2 q' (hTN hq').1
        linarith
    show narrowL r (N (tot C) T) = T
    rw [hN]
    exact ih hT

/-- Narrowing by voters in turn. -/
def narrowSeq (rs : List (List (Finset β))) (S : Set (β → ℝ)) : Set (β → ℝ) :=
  rs.foldl (fun S r => narrowL r S) S

lemma narrowSeq_subset (rs : List (List (Finset β))) (S : Set (β → ℝ)) :
    narrowSeq rs S ⊆ S := by
  induction rs generalizing S with
  | nil => exact subset_rfl
  | cons r rs ih => exact (ih _).trans (narrowL_subset r S)

lemma narrowSeq_append (rs₁ rs₂ : List (List (Finset β))) (S : Set (β → ℝ)) :
    narrowSeq (rs₁ ++ rs₂) S = narrowSeq rs₂ (narrowSeq rs₁ S) := List.foldl_append

/-- After a ballot has come up, the set lies inside its narrowing. -/
lemma narrowSeq_sub_of_mem {r : List (Finset β)} :
    ∀ {rs : List (List (Finset β))}, r ∈ rs → ∀ S : Set (β → ℝ),
      ∃ S' : Set (β → ℝ), narrowSeq rs S ⊆ narrowL r S'
  | r' :: rs, h, S => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨S, narrowSeq_subset rs _⟩
    · exact narrowSeq_sub_of_mem h _

/-- **A ballot that comes up again changes nothing.** -/
theorem narrowSeq_dup {r : List (Finset β)} {rs₁ : List (List (Finset β))} (hr : r ∈ rs₁)
    (rs₂ : List (List (Finset β))) (S : Set (β → ℝ)) :
    narrowSeq (rs₁ ++ r :: rs₂) S = narrowSeq (rs₁ ++ rs₂) S := by
  rw [narrowSeq_append, narrowSeq_append]
  obtain ⟨S', hS'⟩ := narrowSeq_sub_of_mem hr S
  show narrowSeq rs₂ (narrowL r (narrowSeq rs₁ S)) = _
  rw [narrowL_stable r hS']

end Narrow

/-! ### Sets of lotteries with clones -/

section Clones

variable {O X : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X]

/-- S ⊗ E: the lotteries whose merge lies in S and whose restriction to the
    clones is the probability of x times a member of E. -/
def tensor (S : Set (Option O → ℝ)) (E : Set (X → ℝ)) : Set (O ⊕ X → ℝ) :=
  {q | merge q ∈ S ∧ ∃ e ∈ E, ∀ k, q (.inr k) = merge q none * e k}

/-- The divisions of the share of x: nonnegative and adding up to one. -/
def Div (E : Set (X → ℝ)) : Prop := ∀ e ∈ E, (∀ k, 0 ≤ e k) ∧ ∑ k, e k = 1

/-- A class of p with x in place of the clones, as a class of p′. -/
def pre (C : Finset (Option O)) : Finset (O ⊕ X) := univ.filter fun c => proj c ∈ C

/-- A class of clones, as a class of p′. -/
def img (K : Finset X) : Finset (O ⊕ X) := K.map ⟨Sum.inr, Sum.inr_injective⟩

omit [DecidableEq X] in
lemma merge_fiber (q : O ⊕ X → ℝ) (a : Option O) :
    merge q a = ∑ c ∈ univ.filter (fun c => proj c = a), q c := by
  rw [sum_filter, Fintype.sum_sum_type]
  cases a with
  | none => simp [merge, proj]
  | some u => simp [merge, proj]

omit [DecidableEq X] in
lemma tot_pre (C : Finset (Option O)) (q : O ⊕ X → ℝ) :
    tot (pre C) q = tot C (merge q) := by
  unfold tot
  rw [← sum_fiberwise_of_maps_to (s := pre C) (g := proj) (t := C)
    (fun c hc => (mem_filter.1 hc).2)]
  refine sum_congr rfl fun a ha => ?_
  rw [merge_fiber]
  congr 1
  ext c
  simp only [pre, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h ▸ ha, h⟩

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
lemma compose_mem {S : Set (Option O → ℝ)} {E : Set (X → ℝ)} (hE : Div E) {s : Option O → ℝ}
    (hs : s ∈ S) {e : X → ℝ} (he : e ∈ E) : compose s e ∈ tensor S E := by
  refine ⟨by rw [merge_compose s (hE e he).2]; exact hs, e, he, fun k => ?_⟩
  rw [merge_compose s (hE e he).2]; rfl

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- **Step 1, a class that does not split X.** If the total of a class of p′
    is the total of a class of p at the merge, narrowing S ⊗ E narrows S
    only. -/
theorem N_tensor_merge (ℓ : (Option O → ℝ) → ℝ) {S : Set (Option O → ℝ)} {E : Set (X → ℝ)}
    (hE : Div E) (hEne : E.Nonempty) :
    N (fun q => ℓ (merge q)) (tensor S E) = tensor (N ℓ S) E := by
  obtain ⟨e₀, he₀⟩ := hEne
  ext q
  constructor
  · rintro ⟨⟨hqS, hqE⟩, hmax⟩
    refine ⟨⟨hqS, fun s hs => ?_⟩, hqE⟩
    have := hmax _ (compose_mem hE hs he₀)
    simpa [merge_compose s (hE e₀ he₀).2] using this
  · rintro ⟨⟨hqS, hmax⟩, hqE⟩
    exact ⟨⟨hqS, hqE⟩, fun q' hq' => hmax _ hq'.1⟩

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- The total of a class of clones is the probability of x times the share
    of the class in the division. -/
lemma tot_img (K : Finset X) {q : O ⊕ X → ℝ} {e : X → ℝ}
    (he : ∀ k, q (.inr k) = merge q none * e k) : tot (img K) q = merge q none * tot K e := by
  simp only [tot, img, sum_map, Function.Embedding.coeFn_mk, he, mul_sum]

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- **Step 1, one class of clones.** Narrowing S ⊗ E by a class K of clones
    narrows the division by K, and narrows the merge by x, unless the
    largest share of K is zero, in which case the merge stays and every
    remaining division gives K nothing. -/
theorem N_tensor_clone (K : Finset X) {S : Set (Option O → ℝ)} {E : Set (X → ℝ)}
    (hS : IsCompact S) (hSne : S.Nonempty) (hS0 : ∀ s ∈ S, 0 ≤ s none) (hE : IsCompact E)
    (hEne : E.Nonempty) (hEd : Div E) :
    ∃ T, (T = N (tot {none}) S ∨ (T = S ∧ ∀ e ∈ N (tot K) E, tot K e = 0)) ∧
      N (tot (img K)) (tensor S E) = tensor T (N (tot K) E) := by
  have hx : ∀ s : Option O → ℝ, tot {none} s = s none := fun s => by simp [tot]
  obtain ⟨s₀, hs₀, hsmax⟩ := hS.exists_isMaxOn hSne (continuous_apply none).continuousOn
  obtain ⟨e₀, he₀, hemax⟩ := hE.exists_isMaxOn hEne (continuous_tot K).continuousOn
  set M := s₀ none
  set m := tot K e₀
  have hK0 : ∀ e ∈ E, 0 ≤ tot K e := fun e he => sum_nonneg fun k _ => (hEd e he).1 k
  have hNEne : (N (tot K) E).Nonempty := (N_compact (continuous_tot K) hE hEne).2
  -- the value of a member of S ⊗ E
  have hval : ∀ q ∈ tensor S E, ∃ e ∈ E, tot (img K) q = merge q none * tot K e ∧
      0 ≤ merge q none ∧ merge q none ≤ M ∧ 0 ≤ tot K e ∧ tot K e ≤ m := by
    rintro q ⟨hqS, e, he, hqe⟩
    exact ⟨e, he, tot_img K hqe, hS0 _ hqS, hsmax hqS, hK0 e he, hemax he⟩
  have hM0 : 0 ≤ M := hS0 s₀ hs₀
  have hm0 : 0 ≤ m := hK0 e₀ he₀
  rcases eq_or_lt_of_le hm0 with hm | hm
  · -- the class gets nothing from any division
    have hz : ∀ e ∈ E, tot K e = 0 := fun e he => le_antisymm (hm ▸ hemax he) (hK0 e he)
    have hNE : N (tot K) E = E := by
      ext e; constructor
      · exact fun h => h.1
      · intro he; exact ⟨he, fun e' he' => by rw [hz e he, hz e' he']⟩
    refine ⟨S, Or.inr ⟨rfl, fun e he => hz e he.1⟩, ?_⟩
    rw [hNE]
    ext q; constructor
    · exact fun h => h.1
    · intro hq
      refine ⟨hq, fun q' hq' => ?_⟩
      obtain ⟨e, he, h1, -⟩ := hval q hq
      obtain ⟨e', he', h1', -⟩ := hval q' hq'
      rw [h1, h1', hz e he, hz e' he']
      simp
  rcases eq_or_lt_of_le hM0 with hM | hM
  · -- x gets nothing: the merge is not narrowed, and the division does not matter
    have hz : ∀ s ∈ S, s none = 0 := fun s hs => le_antisymm (hM ▸ hsmax hs) (hS0 s hs)
    have hNS : N (tot {none}) S = S := by
      ext s; constructor
      · exact fun h => h.1
      · intro hs; exact ⟨hs, fun s' hs' => by rw [hx, hx, hz s hs, hz s' hs']⟩
    refine ⟨N (tot {none}) S, Or.inl rfl, ?_⟩
    rw [hNS]
    obtain ⟨e₁, he₁⟩ := hNEne
    ext q; constructor
    · rintro ⟨⟨hqS, e, -, hqe⟩, -⟩
      exact ⟨hqS, e₁, he₁, fun k => by rw [hqe k, hz _ hqS, zero_mul, zero_mul]⟩
    · rintro ⟨hqS, e, -, hqe⟩
      have hq : q ∈ tensor S E :=
        ⟨hqS, e₀, he₀, fun k => by rw [hqe k, hz _ hqS, zero_mul, zero_mul]⟩
      refine ⟨hq, fun q' hq' => ?_⟩
      obtain ⟨e', -, h1', -⟩ := hval q' hq'
      obtain ⟨e'', -, h1'', -⟩ := hval q hq
      rw [h1', h1'', hz _ hq'.1, hz _ hqS]
      simp
  · -- both narrow
    refine ⟨N (tot {none}) S, Or.inl rfl, ?_⟩
    have hbest : compose s₀ e₀ ∈ tensor S E := compose_mem hEd hs₀ he₀
    have hbv : tot (img K) (compose s₀ e₀) = M * m := by
      obtain ⟨e, -, h, -⟩ := hval _ hbest
      rw [tot_img K (e := e₀) (fun k => by rw [merge_compose s₀ (hEd e₀ he₀).2]; rfl),
        merge_compose s₀ (hEd e₀ he₀).2]
    ext q; constructor
    · rintro ⟨hq, hqmax⟩
      obtain ⟨hqS, e, he, hqe⟩ := hq
      have hge := hqmax _ hbest
      rw [hbv, tot_img K hqe] at hge
      have a0 := hS0 _ hqS
      have aM : merge q none ≤ M := hsmax hqS
      have b0 := hK0 e he
      have bm : tot K e ≤ m := hemax he
      have haM : merge q none = M := by nlinarith
      have hbm : tot K e = m := by nlinarith
      exact ⟨⟨hqS, fun s hs => by rw [hx, hx, haM]; exact hsmax hs⟩, e,
        ⟨he, fun e' he' => by rw [hbm]; exact hemax he'⟩, hqe⟩
    · rintro ⟨⟨hqS, hqmax⟩, e, ⟨he, hemax'⟩, hqe⟩
      have hq : q ∈ tensor S E := ⟨hqS, e, he, hqe⟩
      refine ⟨hq, fun q' hq' => ?_⟩
      obtain ⟨e', -, h1', a0, aM, b0, bm⟩ := hval q' hq'
      have haM : merge q none = M := le_antisymm (hsmax hqS) (by
        have := hqmax s₀ hs₀; rwa [hx, hx] at this)
      have hbm : tot K e = m := le_antisymm (hemax he) (hemax' e₀ he₀)
      rw [h1', tot_img K hqe, haM, hbm]
      exact mul_le_mul aM bm b0 hM0

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- Along a run of classes of clones. -/
theorem narrow_run (Ks : List (Finset X)) :
    ∀ {S : Set (Option O → ℝ)} {E : Set (X → ℝ)}, IsCompact S → S.Nonempty →
      (∀ s ∈ S, 0 ≤ s none) → IsCompact E → E.Nonempty → Div E →
      ∃ T, (T = N (tot {none}) S ∨ (T = S ∧ ∀ e ∈ narrowL Ks E, ∀ K ∈ Ks, tot K e = 0)) ∧
        narrowL (Ks.map img) (tensor S E) = tensor T (narrowL Ks E) := by
  induction Ks with
  | nil => intro S E _ _ _ _ _ _; exact ⟨S, Or.inr ⟨rfl, fun _ _ _ h => by simp at h⟩, rfl⟩
  | cons K Ks ih =>
    intro S E hS hSne hS0 hE hEne hEd
    obtain ⟨T₁, hT₁, h₁⟩ := N_tensor_clone K hS hSne hS0 hE hEne hEd
    have hNx := N_compact (continuous_tot {none}) hS hSne
    have hT₁c : IsCompact T₁ ∧ T₁.Nonempty ∧ T₁ ⊆ S := by
      rcases hT₁ with rfl | ⟨rfl, -⟩
      · exact ⟨hNx.1, hNx.2, N_subset _ _⟩
      · exact ⟨hS, hSne, subset_rfl⟩
    have hNK := N_compact (continuous_tot K) hE hEne
    obtain ⟨T', hT', h'⟩ := ih hT₁c.1 hT₁c.2.1 (fun s hs => hS0 s (hT₁c.2.2 hs)) hNK.1 hNK.2
      (fun e he => hEd e he.1)
    refine ⟨T', ?_, ?_⟩
    · rcases hT₁ with rfl | ⟨rfl, hz⟩
      · left
        rcases hT' with rfl | ⟨rfl, -⟩
        · exact N_idem _ _
        · rfl
      · rcases hT' with rfl | ⟨rfl, hz'⟩
        · left; rfl
        · right
          refine ⟨rfl, fun e he K' hK' => ?_⟩
          rcases List.mem_cons.1 hK' with rfl | hK'
          · exact hz e (narrowL_subset Ks _ he)
          · exact hz' e he K' hK'
    · show narrowL (Ks.map img) (N (tot (img K)) (tensor S E)) = _
      rw [h₁, h']
      rfl

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- When the classes cover all clones, the merge is narrowed by x. -/
theorem narrow_run_cover {Ks : List (Finset X)} (hcov : ∀ k, ∃ K ∈ Ks, k ∈ K)
    {S : Set (Option O → ℝ)} {E : Set (X → ℝ)} (hS : IsCompact S) (hSne : S.Nonempty)
    (hS0 : ∀ s ∈ S, 0 ≤ s none) (hE : IsCompact E) (hEne : E.Nonempty) (hEd : Div E) :
    narrowL (Ks.map img) (tensor S E) = tensor (N (tot {none}) S) (narrowL Ks E) := by
  obtain ⟨T, hT, h⟩ := narrow_run Ks hS hSne hS0 hE hEne hEd
  rcases hT with rfl | ⟨rfl, hz⟩
  · exact h
  · exfalso
    obtain ⟨e, he⟩ := (narrowL_compact Ks hE hEne).2
    have heE := narrowL_subset Ks E he
    have h0 : ∀ k, e k = 0 := by
      intro k
      obtain ⟨K, hK, hk⟩ := hcov k
      have hsum := hz e he K hK
      have := (sum_eq_zero_iff_of_nonneg fun k _ => (hEd e heE).1 k).1 hsum k hk
      exact this
    have := (hEd e heE).2
    simp [h0] at this

omit [DecidableEq X] in
/-- Classes that do not split the clones narrow the merge only. -/
theorem narrow_join (A : List (Finset (Option O))) {E : Set (X → ℝ)} (hEne : E.Nonempty)
    (hEd : Div E) : ∀ S : Set (Option O → ℝ),
      narrowL (A.map pre) (tensor S E) = tensor (narrowL A S) E := by
  induction A with
  | nil => intro S; rfl
  | cons C A ih =>
    intro S
    show narrowL (A.map pre) (N (tot (pre C)) (tensor S E)) = _
    have : tot (pre C) = fun q : O ⊕ X → ℝ => tot C (merge q) := funext (tot_pre C)
    rw [this, N_tensor_merge _ hEd hEne, ih]
    rfl

omit [DecidableEq X] in
/-- **Step 1 of Appendix A.** Let the ballot of p′ have the classes A above
    the clones, then the clones in the classes Ks (covering X, no
    outsider), then B; the ballot of p has x alone in their place. Then
    narrowing S ⊗ E by the ballot of p′ gives the narrowing of S by the
    ballot of p, ⊗ the narrowing of E by the ballot restricted to X. -/
theorem step1 (A B : List (Finset (Option O))) {Ks : List (Finset X)}
    (hcov : ∀ k, ∃ K ∈ Ks, k ∈ K) {S : Set (Option O → ℝ)} {E : Set (X → ℝ)}
    (hS : IsCompact S) (hSne : S.Nonempty) (hS0 : ∀ s ∈ S, 0 ≤ s none) (hE : IsCompact E)
    (hEne : E.Nonempty) (hEd : Div E) :
    narrowL (A.map pre ++ Ks.map img ++ B.map pre) (tensor S E) =
      tensor (narrowL (A ++ [{none}] ++ B) S) (narrowL Ks E) := by
  have hA := narrowL_compact A hS hSne
  have hEK := narrowL_compact Ks hE hEne
  rw [narrowL_append, narrowL_append, narrow_join A hEne hEd, narrow_run_cover hcov hA.1 hA.2
    (fun s hs => hS0 s (narrowL_subset A S hs)) hE hEne hEd,
    narrow_join B hEK.2 (fun e he => hEd e (narrowL_subset Ks E he)), narrowL_append,
    narrowL_append]
  rfl

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- The merges of S ⊗ E are S, for E nonempty. -/
lemma merge_image_tensor {S : Set (Option O → ℝ)} {E : Set (X → ℝ)} (hEne : E.Nonempty)
    (hEd : Div E) : merge '' tensor S E = S := by
  obtain ⟨e, he⟩ := hEne
  ext s; constructor
  · rintro ⟨q, hq, rfl⟩; exact hq.1
  · intro hs; exact ⟨compose s e, compose_mem hEd hs he, merge_compose s (hEd e he).2⟩

omit [DecidableEq X] in
/-- **Step 4 of Appendix A.** A strict order of p′ in which X is consecutive
    is a ballot of the kind of `step1`, with single clones as classes. The
    lotteries it leaves for p′ merge to those that the order with x in place
    of X leaves for p. -/
theorem step4 (A B : List (Finset (Option O))) {Ks : List (Finset X)}
    (hcov : ∀ k, ∃ K ∈ Ks, k ∈ K) {S : Set (Option O → ℝ)} {E : Set (X → ℝ)}
    (hS : IsCompact S) (hSne : S.Nonempty) (hS0 : ∀ s ∈ S, 0 ≤ s none) (hE : IsCompact E)
    (hEne : E.Nonempty) (hEd : Div E) :
    merge '' narrowL (A.map pre ++ Ks.map img ++ B.map pre) (tensor S E) =
      narrowL (A ++ [{none}] ++ B) S := by
  rw [step1 A B hcov hS hSne hS0 hE hEne hEd]
  exact merge_image_tensor (narrowL_compact Ks hE hEne).2
    (fun e he => hEd e (narrowL_subset Ks E he))

omit [DecidableEq O] [DecidableEq X] in
/-- **The maximal lotteries of p′ are F ⊗ D** (Appendix A, from the Lemma of
    Section 4): F the maximal lotteries of p, D those of the clones among
    themselves. -/
theorem maxSet_tensor [Nonempty X] {G : Option O → Option O → ℝ}
    {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ} (hG : ClonesMaximal.Skew G)
    (hH : ClonesMaximal.Skew H) (hc : ClonesMaximal.CloneMargins G G' H) :
    MaximalLotteries.maxSet G' =
      tensor (MaximalLotteries.maxSet G) (MaximalLotteries.maxSet H) := by
  ext q
  constructor
  · intro hq
    have hnn : ∀ a, 0 ≤ q a := hq.1
    obtain ⟨hm, hd⟩ := (ClonesMaximal.lemma_clones hG hH hc hnn).1 hq
    refine ⟨hm, ?_⟩
    have hs : merge q none = ∑ k, q (.inr k) := rfl
    rcases eq_or_lt_of_le (sum_nonneg fun k _ => hnn (.inr k) : 0 ≤ ∑ k, q (.inr k)) with h0 | hpos
    · obtain ⟨e, he⟩ := MaximalLotteries.exists_maxL hH
      refine ⟨e, he, fun k => ?_⟩
      have := (sum_eq_zero_iff_of_nonneg fun k _ => hnn (.inr k)).1 h0.symm k (mem_univ k)
      rw [this, hs, ← h0, zero_mul]
    · refine ⟨ClonesMaximal.division q, hd hpos, fun k => ?_⟩
      rw [hs]
      simp only [ClonesMaximal.division]
      field_simp
  · rintro ⟨hm, e, he, hqe⟩
    have hx0 : 0 ≤ merge q none := hm.1 none
    have hnn : ∀ a, 0 ≤ q a := by
      intro a; cases a with
      | inl u => exact hm.1 (some u)
      | inr k => rw [hqe k]; exact mul_nonneg hx0 (he.1 k)
    refine (ClonesMaximal.lemma_clones hG hH hc hnn).2 ⟨hm, fun hpos => ?_⟩
    have : ClonesMaximal.division q = e := by
      funext k
      simp only [ClonesMaximal.division]
      have hs : ∑ l, q (.inr l) = merge q none := rfl
      rw [hqe k, hs]
      have : merge q none ≠ 0 := by rw [← hs]; exact hpos.ne'
      field_simp
    rw [this]; exact he

/-- A ballot r′ of p′, the ballot r of p with x in place of the clones, and
    the classes rX of r′ restricted to X: either X lies in one class of r′,
    or X fills consecutive classes of r′ that contain no outsider. -/
def Form (r' : List (Finset (O ⊕ X))) (r : List (Finset (Option O))) (rX : List (Finset X)) :
    Prop :=
  (r' = r.map pre ∧ rX = []) ∨
    ∃ A B Ks, (∀ k, ∃ K ∈ Ks, k ∈ K) ∧ r' = A.map pre ++ Ks.map img ++ B.map pre ∧
      r = A ++ [{none}] ++ B ∧ rX = Ks

omit [DecidableEq X] in
/-- **Step 1**, for both forms of a ballot. -/
theorem step1_form {r' : List (Finset (O ⊕ X))} {r : List (Finset (Option O))}
    {rX : List (Finset X)} (hf : Form r' r rX) {S : Set (Option O → ℝ)} {E : Set (X → ℝ)}
    (hS : IsCompact S) (hSne : S.Nonempty) (hS0 : ∀ s ∈ S, 0 ≤ s none) (hE : IsCompact E)
    (hEne : E.Nonempty) (hEd : Div E) :
    narrowL r' (tensor S E) = tensor (narrowL r S) (narrowL rX E) := by
  rcases hf with ⟨rfl, rfl⟩ | ⟨A, B, Ks, hcov, rfl, rfl, rfl⟩
  · exact narrow_join r hEne hEd S
  · exact step1 A B hcov hS hSne hS0 hE hEne hEd


omit [DecidableEq X] in
/-- **Step 2, along one sequence of voters.** After any sequence of voters
    the set for p′ is S ⊗ E, with S the set for p after the same voters with
    x in place of the clones, and E the divisions narrowed by their ballots
    restricted to X. -/
theorem step2_seq (ws : List (List (Finset (O ⊕ X)) × List (Finset (Option O)) × List (Finset X)))
    (hws : ∀ w ∈ ws, Form w.1 w.2.1 w.2.2) :
    ∀ {S : Set (Option O → ℝ)} {E : Set (X → ℝ)}, IsCompact S → S.Nonempty →
      (∀ s ∈ S, 0 ≤ s none) → IsCompact E → E.Nonempty → Div E →
      narrowSeq (ws.map (·.1)) (tensor S E) =
        tensor (narrowSeq (ws.map (·.2.1)) S) (narrowSeq (ws.map (·.2.2)) E) := by
  induction ws with
  | nil => intro S E _ _ _ _ _ _; rfl
  | cons w ws ih =>
    intro S E hS hSne hS0 hE hEne hEd
    have h1 := step1_form (hws w (by simp)) hS hSne hS0 hE hEne hEd
    have hS' := narrowL_compact w.2.1 hS hSne
    have hE' := narrowL_compact w.2.2 hE hEne
    show narrowSeq (ws.map (·.1)) (narrowL w.1 (tensor S E)) =
      tensor (narrowSeq (ws.map (·.2.1)) (narrowL w.2.1 S))
        (narrowSeq (ws.map (·.2.2)) (narrowL w.2.2 E))
    rw [h1]
    exact ih (fun w' hw' => hws w' (by simp [hw'])) hS'.1 hS'.2
      (fun s hs => hS0 s (narrowL_subset _ S hs)) hE'.1 hE'.2
      (fun e he => hEd e (narrowL_subset _ E he))

end Clones

end Narrowing
