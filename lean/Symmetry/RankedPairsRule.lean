/-
  Proposition 19 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9): ranked pairs
  with the voters voting again, as a lottery, and condition 1′ for it with
  the last ballot drawn along the tree of clone sets.

  Setting. Voters ι give levels to the candidates (`ProfileStrengths`). The
  rule (`rpRule`), as the note and its script
  (`scripts/symmetry/equality_votes_again_rules.py`, `ranked_pairs_again`)
  define it: the voters are drawn in turn, then an order of the candidates
  is drawn along the tree of clone sets (`CloneOrder.dist`) and votes as
  one more voter. The strength of a pair is the margin, then the
  comparisons of the voters drawn, then that of the order (`strengthL`).
  The pairs above zero are sorted by strength, then as Zavist and Tideman
  order tied pairs by the order: by the higher candidate of the pair, then
  by the lower (`ordOf`, `RankedPairs.ztKey`).
  * `winner_unique`, `exists_winner`, `rpOut_eq`: since the order is
    strict, one of the two pairs of any two candidates is above zero
    (`tot_ordOf`, `zeros_lt_or_neg`), and the locked pairs have exactly one
    winner. The keys of the pairs are distinct (`pairwise_ordOfL`).
  * `rp_step`: one draw. With the same voters drawn and the order of p′
    the order of p with the clones in a run in the place of x, the strengths
    of p′ and p are as in `Schulze.CloneStrengths` (the last entry too,
    `idxOf_lt_iff_of_sublist`), the orders of the pairs match
    (`RankedPairs.matching_zt`), and the winner of p′ merges to that of p
    (`RankedPairs.prop19_winner_outsider`, `prop19_winner_member`).
  * `prop19_rule`: condition 1′ for the rule, with the tree of p′ arising
    from that of p as in Step 3 (c) (`CloneOrder.rel_xp`).

  The voters are drawn all, each once, in a uniformly random order
  (`DrawnVoters.E` with weight one per voter), so that p′ and p are drawn
  with the same voters. The note draws ballots until each has come up;
  the order of first appearances of the ballots is the same
  (`DrawnVoters.E_lump`), and a ballot that comes up again changes no
  comparison of strengths (`ProfileStrengths.strength_dup_mid`).
  `rpRule_eq_ballots` states the equality of the two forms: the rule in the
  note's form (`rpRuleC`) draws the ballots of the profile, each with the
  number of its voters as weight, until each has come up, along the
  strengths `strengthC`. A ballot that comes up again changes no comparison
  (`strengthC_dup`, `strengthC_newImgs`) and no sign of a strength
  (`zeros_lt_iff`), so the order of the pairs is the same (`ordOf_congr`).
  As in `CloneOrder.lean`, the relation of the two trees is a hypothesis here;
  `CloneTreeRules.prop19` is the statement without it.

  `shape` collects the facts about one draw that the Schulze method uses as
  well (`SchulzeRule.lean`).

  Condition 2′.
  * `admissible_ordOf`: the order of the pairs of the rule is admissible for
    the margins (`RankedPairs.Admissible`), since the margin heads the
    lists.
  * `rp_settled_step`, `rp_settled`: if the margins are those of G with a
    strict ballot r added, where r contains the pairs locked along some
    admissible order of G, the first candidate of r wins at every draw of
    voters and every last ballot (`RankedPairs.prop19_single_winner`), so
    the lottery is all on it, whatever the tree.
  * `prop19_two_prime`: for every profile there is such an r, and the
    profile with r, and with any profile of zero margins added (reversal
    pairs, or nothing), elects the first candidate of r with probability
    one. So the profile with r is settled, with k = 1. A profile of zero
    margins is more general than a set of reversal pairs; the tree is any
    tree with every candidate once, as it may change with the ballots that
    occur.
-/

module

public import Mathlib
public import Symmetry.ProfileStrengths
public import Symmetry.CloneOrder

@[expose] public section

open Finset

namespace RankedPairsRule

open RankedPairs (lock RPWinner ztKey)
open ProfileStrengths (cmp marg strength)

/-! ### A unique winner -/

section Winner

variable {α : Type*}

/-- A pair of the order is locked, or a path of locked pairs leads
    against it. -/
lemma locked_or_path (ord : List (α × α)) {p : α × α} (hp : p ∈ ord) :
    p ∈ lock ord ∨ Relation.TransGen (RankedPairs.Rel (lock ord)) p.2 p.1 := by
  classical
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hp
  have hfin : lock (pre ++ p :: post) = RankedPairs.lockAux
      (RankedPairs.step (RankedPairs.lockAux [] pre) p) post := by
    simp only [lock, RankedPairs.lockAux_append]; rfl
  rw [hfin]
  by_cases hpath : Relation.TransGen (RankedPairs.Rel (RankedPairs.lockAux [] pre)) p.2 p.1
  · right
    exact RankedPairs.tgMono (fun a b hab => RankedPairs.subset_lockAux _ _
      (RankedPairs.subset_step _ _ hab)) hpath
  · left
    apply RankedPairs.subset_lockAux
    simp [RankedPairs.step, hpath]

/-- **One winner.** If the order contains one of the two pairs of any two
    candidates, there is at most one winner. -/
lemma winner_unique {ord : List (α × α)} (htot : ∀ u v, u ≠ v → (u, v) ∈ ord ∨ (v, u) ∈ ord)
    {u v : α} (hu : RPWinner (lock ord) u) (hv : RPWinner (lock ord) v) : u = v := by
  by_contra huv
  have key : ∀ a b, RPWinner (lock ord) a → RPWinner (lock ord) b → (a, b) ∈ ord → False := by
    intro a b ha hb hab
    rcases locked_or_path ord hab with h | h
    · exact hb a h
    · obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.1 h
      exact ha c hc
  rcases htot u v huv with h | h
  · exact key u v hu hv h
  · exact key v u hv hu h

/-- A winner exists, as the locked pairs contain no cycle. -/
lemma exists_winner [Fintype α] [Nonempty α] {ord : List (α × α)} (hne : ∀ p ∈ ord, p.1 ≠ p.2) :
    ∃ w, RPWinner (lock ord) w := by
  obtain ⟨f, -, hf⟩ := RankedPairs.exists_ranking ord hne
  obtain ⟨w, -, hw⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨w, fun u hu => absurd (hw u (Finset.mem_univ u)) (not_le.2 (hf _ hu))⟩

variable [DecidableEq α]

/-- The winner as a lottery: all on the winner (if there is one; then it is
    the only one, by `winner_unique`). -/
noncomputable def winVec (Lk : List (α × α)) : α → ℝ := by
  classical
  exact if h : ∃ w, RPWinner Lk w then Pi.single h.choose 1 else 0

lemma winVec_eq {Lk : List (α × α)} {w : α} (hw : RPWinner Lk w)
    (huniq : ∀ v, RPWinner Lk v → v = w) : winVec Lk = Pi.single w 1 := by
  classical
  have h : ∃ w, RPWinner Lk w := ⟨w, hw⟩
  simp only [winVec, h, ↓reduceDIte]
  rw [huniq _ h.choose_spec]

end Winner

/-! ### Orders as lists -/

section Lists

variable {α : Type*} [DecidableEq α]

lemma idxOf_lt_of_sublist : ∀ {l : List α} {x y : α}, l.Nodup → [x, y].Sublist l →
    l.idxOf x < l.idxOf y
  | h :: l, x, y, hnd, hs => by
    have hh := (List.nodup_cons.1 hnd).1
    cases hs with
    | cons _ hs =>
      have hx : x ≠ h := fun e => hh (e ▸ hs.subset (by simp))
      have hy : y ≠ h := fun e => hh (e ▸ hs.subset (by simp))
      rw [List.idxOf_cons_ne _ (Ne.symm hx), List.idxOf_cons_ne _ (Ne.symm hy)]
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist (List.nodup_cons.1 hnd).2 hs)
    | cons_cons _ hs =>
      have hy : y ≠ h := fun e => hh (e ▸ hs.subset (by simp))
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hy)]
      exact Nat.succ_pos _

lemma sublist_pair : ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l → x ≠ y →
    [x, y].Sublist l ∨ [y, x].Sublist l
  | h :: l, x, y, hx, hy, hxy => by
    classical
    by_cases hxh : x = h
    · subst hxh
      have : y ∈ l := (List.mem_cons.1 hy).resolve_left (Ne.symm hxy)
      left; exact List.Sublist.cons_cons _ (List.singleton_sublist.2 this)
    by_cases hyh : y = h
    · subst hyh
      have : x ∈ l := (List.mem_cons.1 hx).resolve_left hxy
      right; exact List.Sublist.cons_cons _ (List.singleton_sublist.2 this)
    rcases sublist_pair ((List.mem_cons.1 hx).resolve_left hxh)
      ((List.mem_cons.1 hy).resolve_left hyh) hxy with h' | h'
    · left; exact h'.cons _
    · right; exact h'.cons _

/-- Positions in a list without repetitions keep their order in a list that
    contains it (with an injective renaming) as a sublist. -/
lemma idxOf_lt_iff_of_sublist {β : Type*} [DecidableEq β] {l : List α} {l' : List β}
    (f : α → β) (hnd : l.Nodup) (hnd' : l'.Nodup)
    (hs : (l.map f).Sublist l') {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    l'.idxOf (f x) < l'.idxOf (f y) ↔ l.idxOf x < l.idxOf y := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hsub : ∀ a b, [a, b].Sublist l → [f a, f b].Sublist l' := fun a b h =>
    (by simpa using h.map f : [f a, f b].Sublist (l.map f)).trans hs
  rcases sublist_pair hx hy hxy with h | h
  · exact iff_of_true (idxOf_lt_of_sublist hnd' (hsub _ _ h)) (idxOf_lt_of_sublist hnd h)
  · exact iff_of_false (not_lt.2 (idxOf_lt_of_sublist hnd' (hsub _ _ h)).le)
      (not_lt.2 (idxOf_lt_of_sublist hnd h).le)

/-- A list of integers that is not all zeros is above the zeros, or its
    negation is. -/
lemma zeros_lt_or_neg : ∀ L : List ℤ, L ≠ List.replicate L.length 0 →
    List.replicate L.length 0 < L ∨ List.replicate L.length 0 < L.map Neg.neg
  | [], h => absurd rfl h
  | a :: L, h => by
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.cons_lt_cons_iff]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · right; left; omega
    · have : L ≠ List.replicate L.length 0 := fun e => h (by rw [List.length_cons,
        List.replicate_succ, ← e])
      rcases zeros_lt_or_neg L this with h' | h'
      · left; right; exact ⟨rfl, h'⟩
      · right; right; exact ⟨by simp, by simpa using h'⟩
    · left; left; exact ha

lemma eq_zeros_of_neg : ∀ L : List ℤ, L.map Neg.neg = L → L = List.replicate L.length 0
  | [], _ => rfl
  | a :: L, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ha : a = 0 := by omega
    rw [List.length_cons, List.replicate_succ, ha]
    exact congrArg _ (eq_zeros_of_neg L h.2)

end Lists

/-! ### The strengths with the last ballot, and the order of the pairs -/

section Order

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- The levels of an order (earlier is higher). -/
def lev (o : List α) (a : α) : ℤ := -(o.idxOf a : ℤ)

/-- The positions in an order, as Zavist and Tideman use them. -/
def pos (o : List α) (a : α) : ℕ := o.idxOf a

/-- **The strength of a pair** with the voters voting again: the margin,
    the comparisons of the voters drawn, and last that of the order. -/
def strengthL (b : ι → α → ℤ) (s : List ι) (o : List α) (u v : α) : List ℤ :=
  strength b s u v ++ [cmp (lev o) u v]

omit [Fintype α] in
lemma pos_inj {o : List α} (hall : ∀ c, c ∈ o) {a c : α} (h : pos o a = pos o c) : a = c :=
  (List.idxOf_inj (hall a)).1 h

/-- All zeros, the length of the strengths. -/
def zeroL (s : List ι) : List ℤ := List.replicate (s.length + 2) 0

omit [Fintype α] in
lemma length_strengthL (b : ι → α → ℤ) (s : List ι) (o : List α) (u v : α) :
    (strengthL b s o u v).length = s.length + 2 := by
  simp [strengthL, strength]

omit [Fintype α] in
lemma strengthL_swap (b : ι → α → ℤ) (s : List ι) (o : List α) (u v : α) :
    strengthL b s o v u = (strengthL b s o u v).map Neg.neg := by
  simp only [strengthL, strength, marg, List.map_append, List.map_cons, List.map_map,
    List.map_nil, Function.comp_def, ProfileStrengths.cmp_swap _ u v, Finset.sum_neg_distrib]

/-- The pairs above zero, sorted by strength, then by the higher of the two
    candidates in the order, then by the lower. -/
noncomputable def ordOf {S : Type*} [LinearOrder S] (d : α → α → S) (z : S) (r : α → ℕ) :
    List (α × α) :=
  ((univ.filter fun e : α × α => e.1 ≠ e.2 ∧ z < d e.1 e.2).toList).mergeSort
    fun e f => decide (ztKey d r e ≤ ztKey d r f)

lemma mem_ordOf {S : Type*} [LinearOrder S] (d : α → α → S) (z : S) (r : α → ℕ) (e : α × α) :
    e ∈ ordOf d z r ↔ e.1 ≠ e.2 ∧ z < d e.1 e.2 := by
  simp [ordOf, List.mem_mergeSort]

lemma pairwise_ordOf {S : Type*} [LinearOrder S] (d : α → α → S) (z : S) (r : α → ℕ)
    (hinj : ∀ e ∈ ordOf d z r, ∀ f ∈ ordOf d z r, ztKey d r e = ztKey d r f → e = f) :
    (ordOf d z r).Pairwise fun e f => ztKey d r e < ztKey d r f := by
  have hle := List.pairwise_mergeSort (le := fun e f => decide (ztKey d r e ≤ ztKey d r f))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by simpa using le_total _ _)
    ((univ.filter fun e : α × α => e.1 ≠ e.2 ∧ z < d e.1 e.2).toList)
  have hnd : (ordOf d z r).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  refine (hle.and hnd).imp_of_mem fun {e f} he hf h => ?_
  simp only [decide_eq_true_eq] at h
  exact lt_of_le_of_ne h.1 fun h' => h.2 (hinj e he f hf h')

variable (b : ι → α → ℤ) (s : List ι) {o : List α}

/-- Distinct candidates differ in the last entry, so one of their two
    pairs is in the order. -/
lemma tot_ordOf (hall : ∀ c, c ∈ o) {u v : α} (huv : u ≠ v) :
    (u, v) ∈ ordOf (strengthL b s o) (zeroL s) (pos o) ∨
      (v, u) ∈ ordOf (strengthL b s o) (zeroL s) (pos o) := by
  have hne : strengthL b s o u v ≠ List.replicate (strengthL b s o u v).length 0 := by
    intro h
    have : ProfileStrengths.cmp (lev o) u v = 0 := by
      have hm : ProfileStrengths.cmp (lev o) u v ∈ strengthL b s o u v := by simp [strengthL]
      rw [h] at hm
      exact List.eq_of_mem_replicate hm
    simp only [ProfileStrengths.cmp, lev, Int.sign_eq_zero_iff_zero, sub_eq_zero, neg_inj,
      Nat.cast_inj] at this
    exact huv ((List.idxOf_inj (hall u)).1 this)
  rw [mem_ordOf, mem_ordOf]
  rcases zeros_lt_or_neg _ hne with h | h
  · left; rw [length_strengthL] at h; exact ⟨huv, h⟩
  · right; rw [length_strengthL, ← strengthL_swap] at h; exact ⟨Ne.symm huv, h⟩

/-- The keys of the pairs in the order are distinct. -/
lemma pairwise_ordOfL (hall : ∀ c, c ∈ o) :
    (ordOf (strengthL b s o) (zeroL s) (pos o)).Pairwise
      fun e f => ztKey (strengthL b s o) (pos o) e < ztKey (strengthL b s o) (pos o) f := by
  refine pairwise_ordOf _ _ _ fun e he f hf hk => ?_
  have hpinj : ∀ a c, pos o a = pos o c → a = c := fun a c h => (List.idxOf_inj (hall a)).1 h
  simp only [ztKey, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at hk
  obtain ⟨hd, hmin, hmax⟩ := hk
  rw [mem_ordOf] at he hf
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only at *
  have hne : pos o e1 ≠ pos o e2 := fun h => he.1 (hpinj _ _ h)
  have : (pos o e1 = pos o f1 ∧ pos o e2 = pos o f2) ∨
      (pos o e1 = pos o f2 ∧ pos o e2 = pos o f1) := by omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hpinj _ _ h1, hpinj _ _ h2]
  · exfalso
    rw [hpinj _ _ h1, hpinj _ _ h2, strengthL_swap] at hd
    have h0 := eq_zeros_of_neg _ hd
    rw [length_strengthL] at h0
    have := hf.2
    rw [h0] at this
    exact lt_irrefl _ this

/-- **One draw of ranked pairs**: the winner along the voters s and the
    order o, as a lottery. -/
noncomputable def rpOut (b : ι → α → ℤ) (s : List ι) (o : List α) : α → ℝ :=
  winVec (lock (ordOf (strengthL b s o) (zeroL s) (pos o)))

/-- With every candidate once in the order, the lottery of one draw is all
    on the single winner. -/
lemma rpOut_eq [Nonempty α] (hall : ∀ c, c ∈ o) :
    ∃ w, RPWinner (lock (ordOf (strengthL b s o) (zeroL s) (pos o))) w ∧
      rpOut b s o = Pi.single w 1 := by
  obtain ⟨w, hw⟩ := exists_winner (ord := ordOf (strengthL b s o) (zeroL s) (pos o))
    fun p hp => ((mem_ordOf _ _ _ p).1 hp).1
  exact ⟨w, hw, winVec_eq hw fun v hv => winner_unique
    (fun u v huv => tot_ordOf b s hall huv) hv hw⟩

end Order

/-! ### Condition 1′ -/

section Clones

open Schulze (lift proj)
open CloneOrder

variable {O X ι : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X] [Fintype ι]

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
/-- The orders that correspond (`CloneOrder.Corr`), with o a permutation of
    the candidates of p, have the clones in a run in the place of x. -/
lemma corr_shape {L : List (Option O)} (hnd : L.Nodup) (hall : ∀ c, c ∈ L)
    {o' : List (O ⊕ X)} {o : List (Option O)} (hc : Corr (Xs O X) o' o) (hp : o.Perm L) :
    ∃ (A B : List O) (K : List X), K.Perm (Finset.univ : Finset X).toList ∧
      o = A.map some ++ none :: B.map some ∧ o' = A.map .inl ++ K.map .inr ++ B.map .inl := by
  have hnd' : o.Nodup := hp.nodup_iff.2 hnd
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (hp.mem_iff.2 (hall none))
  have hA : none ∉ A := fun h => (List.nodup_append.1 hnd').2.2 none h none List.mem_cons_self rfl
  have hB : none ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
  obtain ⟨A₀, B₀, K, hK, rfl, rfl, rfl⟩ := corr_split hB A o' hA hc
  obtain ⟨K', rfl⟩ := exists_inr K fun a ha => by
    have := hK.subset ha
    simp only [Xs, List.mem_map] at this
    obtain ⟨k, -, rfl⟩ := this
    exact ⟨k, rfl⟩
  refine ⟨A₀, B₀, K', ?_, rfl, rfl⟩
  have hK' : (K'.map Sum.inr).Perm ((Finset.univ : Finset X).toList.map Sum.inr) := hK
  refine (List.perm_ext_iff_of_nodup ((hK'.nodup_iff.2 ((Finset.nodup_toList _).map
    Sum.inr_injective)).of_map _) (Finset.nodup_toList _)).2 fun k => ?_
  have := hK'.mem_iff (a := Sum.inr k)
  simp only [List.mem_map, Sum.inr.injEq, exists_eq_right] at this
  rw [this]

omit [Fintype O] in
/-- **One draw, the strengths.** With the same voters drawn, and the order
    of p′ the order of p with the clones in a run in the place of x, the
    order of p′ has every candidate once, keeps the order of p with any
    clone in the place of x, and the strengths with the last ballot are as
    in `Schulze.CloneStrengths`. -/
theorem shape {b : ι → O ⊕ X → ℤ} (hb : ProfileStrengths.IsClones b) (k₀ : X)
    (s : List ι) (A B : List O) (K : List X) (hK : K.Perm (Finset.univ : Finset X).toList)
    (hnd : (A.map some ++ none :: B.map some).Nodup)
    (hall : ∀ c, c ∈ A.map some ++ none :: B.map some) :
    let o := A.map some ++ none :: B.map some
    let o' := A.map (Sum.inl : O → O ⊕ X) ++ K.map .inr ++ B.map .inl
    o'.Nodup ∧ (∀ c, c ∈ o') ∧
      (∀ k a c, pos o' (lift k a) < pos o' (lift k c) ↔ pos o a < pos o c) ∧
      Schulze.CloneStrengths (strengthL (ProfileStrengths.merge b k₀) s o)
        (strengthL b s o') := by
  intro o o'
  have hKnd : K.Nodup := hK.nodup_iff.2 (Finset.nodup_toList _)
  have hKall : ∀ k, k ∈ K := fun k => hK.mem_iff.2 (by simp)
  -- o′ has every candidate once
  have hall' : ∀ c, c ∈ o' := by
    intro c
    rcases c with u | k
    · have := hall (some u)
      simp only [List.mem_append, List.mem_map, List.mem_cons] at this
      simp only [o', List.mem_append, List.mem_map]
      rcases this with ⟨a, ha, h⟩ | h | ⟨a, ha, h⟩
      · left; left; exact ⟨a, ha, by simp at h; rw [h]⟩
      · simp at h
      · right; exact ⟨a, ha, by simp at h; rw [h]⟩
    · simp [o', hKall k]
  have hnd' : o'.Nodup := by
    obtain ⟨hA, hB', hAB⟩ := List.nodup_append.1 hnd
    have hAn : A.Nodup := hA.of_map _
    have hBn : B.Nodup := (List.nodup_cons.1 hB').2.of_map _
    have hdis : ∀ u ∈ A, u ∉ B := fun u hu hv =>
      hAB (some u) (List.mem_map_of_mem hu) (some u) (List.mem_cons_of_mem _
        (List.mem_map_of_mem hv)) rfl
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hAn.map Sum.inl_injective, hKnd.map Sum.inr_injective, ?_⟩,
      hBn.map Sum.inl_injective, ?_⟩
    · intro x hx y hy
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      simp
    · intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        intro h
        rw [Sum.inl_injective h] at hu
        exact hdis v hu hv
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
        simp
  -- the order of p′ keeps the order of p, with any clone in the place of x
  have hsub : ∀ k, (o.map (lift k)).Sublist o' := by
    intro k
    have e1 : o.map (lift k) = A.map Sum.inl ++ ([Sum.inr k] ++ B.map Sum.inl) := by
      simp [o, Function.comp_def, lift]
    have e2 : o' = A.map Sum.inl ++ (K.map Sum.inr ++ B.map Sum.inl) := by simp [o']
    rw [e1, e2]
    exact (List.Sublist.refl _).append ((List.singleton_sublist.2
      (List.mem_map_of_mem (hKall k))).append (List.Sublist.refl _))
  have hlift : ∀ k a c, pos o' (lift k a) < pos o' (lift k c) ↔ pos o a < pos o c :=
    fun k a c => idxOf_lt_iff_of_sublist (lift k) hnd hnd' (hsub k) (hall a) (hall c)
  have hcmp : ∀ k a c, cmp (lev o') (lift k a) (lift k c) = cmp (lev o) a c := by
    intro k a c
    show Int.sign (-(pos o' (lift k a) : ℤ) - -(pos o' (lift k c) : ℤ)) =
      Int.sign (-(pos o a : ℤ) - -(pos o c : ℤ))
    rcases lt_trichotomy (pos o a) (pos o c) with h | h | h
    · have h' := (hlift k a c).2 h
      rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
    · rw [pos_inj hall h]; simp
    · have h' := (hlift k c a).2 h
      rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
  have hc := ProfileStrengths.cloneStrengths hb k₀ s
  have hd : Schulze.CloneStrengths (strengthL (ProfileStrengths.merge b k₀) s o)
      (strengthL b s o') :=
    { out_out := fun u v => by
        simp only [strengthL]
        rw [hc.out_out u v]
        exact congrArg (fun z => _ ++ [z]) (hcmp k₀ (some u) (some v))
      out_cl := fun u k => by
        simp only [strengthL]
        rw [hc.out_cl u k]
        exact congrArg (fun z => _ ++ [z]) (hcmp k (some u) none)
      cl_out := fun k u => by
        simp only [strengthL]
        rw [hc.cl_out k u]
        exact congrArg (fun z => _ ++ [z]) (hcmp k none (some u)) }
  exact ⟨hnd', hall', hlift, hd⟩

/-- **One draw, condition 1′.** With the same voters drawn, and the order
    of p′ the order of p with the clones in a run in the place of x, the
    winner of p′ merges to the winner of p. -/
theorem rp_step [Nonempty X] {b : ι → O ⊕ X → ℤ} (hb : ProfileStrengths.IsClones b) (k₀ : X)
    (s : List ι) (A B : List O) (K : List X) (hK : K.Perm (Finset.univ : Finset X).toList)
    (hnd : (A.map some ++ none :: B.map some).Nodup)
    (hall : ∀ c, c ∈ A.map some ++ none :: B.map some) :
    ClonesMaximal.merge (rpOut b s (A.map .inl ++ K.map .inr ++ B.map .inl)) =
      rpOut (ProfileStrengths.merge b k₀) s (A.map some ++ none :: B.map some) := by
  set o := A.map some ++ none :: B.map some
  set o' := A.map (Sum.inl : O → O ⊕ X) ++ K.map .inr ++ B.map .inl
  obtain ⟨-, hall', hlift, hd⟩ := shape hb k₀ s A B K hK hnd hall
  have hr : ∀ k a c, pos o' (lift k a) ≤ pos o' (lift k c) ↔ pos o a ≤ pos o c := by
    intro k a c
    simp only [← not_lt]
    exact not_congr (hlift k c a)
  have hm := RankedPairs.matching_zt hd hr (zeroL s) (fun e => mem_ordOf _ _ _ e)
    (fun e => mem_ordOf _ _ _ e) (pairwise_ordOfL b s hall')
    (pairwise_ordOfL (ProfileStrengths.merge b k₀) s hall)
  obtain ⟨w', hw', h1⟩ := rpOut_eq b s hall'
  obtain ⟨w, hw, h2⟩ := rpOut_eq (ProfileStrengths.merge b k₀) s hall
  rw [h1, h2]
  have huniq := fun v (hv : RPWinner (lock (ordOf (strengthL (ProfileStrengths.merge b k₀) s o)
      (zeroL s) (pos o))) v) =>
    winner_unique (fun u v huv => tot_ordOf (ProfileStrengths.merge b k₀) s hall huv) hv hw
  rcases w' with u | k
  · rw [← huniq _ ((RankedPairs.prop19_winner_outsider hm u).1 hw')]
    funext a; cases a <;> simp [ClonesMaximal.merge, Pi.single_apply]
  · rw [← huniq _ ((RankedPairs.prop19_winner_member hm).1 ⟨k, hw'⟩)]
    funext a; cases a <;> simp [ClonesMaximal.merge, Pi.single_apply]

/-- **Ranked pairs with the voters voting again** (Section 9): every voter
    is drawn, in a uniformly random order, then the last ballot is an order
    drawn along the tree t; the winner, as a lottery, averaged. -/
noncomputable def rpRule {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (b : ι → α → ℤ) (t : Tr α) : α → ℝ :=
  DrawnVoters.E (fun _ => (1 : ℝ)) univ fun s => CloneOrder.E (dist t) fun o => rpOut b s o

/-- **Proposition 19, condition 1′.** Let X be a set of clones in the
    profile b of p′ (`ProfileStrengths.IsClones`), p the merged profile,
    t the tree of p with every candidate once, and the tree of p′ arising
    from it as in Step 3 (c) of Appendix A (`CloneOrder.xp`). Then the
    lottery of ranked pairs for p′, merged, is that for p. -/
theorem prop19_rule [Nonempty X] [DecidableEq ι] {b : ι → O ⊕ X → ℤ}
    (hb : ProfileStrengths.IsClones b) (k₀ : X) (t : Tr (Option O)) (hnd : (leaves t).Nodup)
    (hall : ∀ c, c ∈ leaves t) (blk : Tr (O ⊕ X)) (R : List (Tr (O ⊕ X)))
    (hblk : (leaves blk).Perm (Xs O X)) (hR : (R.flatMap leaves).Perm (Xs O X)) :
    ClonesMaximal.merge (rpRule b (xp blk R t)) = rpRule (ProfileStrengths.merge b k₀) t := by
  show NarrowingRule.mergeL _ = _
  unfold rpRule
  rw [DrawnVoters.E_map]
  congr 1
  funext s
  rw [CloneOrder.E_lin]
  refine rel_xp blk R hblk hR t _ _ fun o' o hc hp => ?_
  obtain ⟨A, B, K, hK, rfl, rfl⟩ := corr_shape hnd hall hc hp
  exact rp_step hb k₀ s A B K hK (hp.nodup_iff.2 hnd) fun c => hp.mem_iff.2 (hall c)

end Clones

/-! ### Condition 2′ -/

section Settled

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

open RankedPairs (Admissible)

omit [Fintype α] [DecidableEq α] in
/-- A strict ranking f (smaller is better) as levels: its comparisons are
    the margins `Schulze.ballot f`. -/
lemma cmp_ballot (f : α → ℕ) (u v : α) :
    ProfileStrengths.cmp (fun a => -(f a : ℤ)) u v = Schulze.ballot f u v := by
  unfold ProfileStrengths.cmp Schulze.ballot
  simp only
  split_ifs with h h'
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : f u = f v := by omega
    simp [this]

omit [Fintype α] [DecidableEq α] in
/-- The margins of two profiles together add up. -/
lemma marg_sum {κ : Type*} [Fintype κ] (b : ι → α → ℤ) (q : κ → α → ℤ) (u v : α) :
    marg (Sum.elim b q) u v = marg b u v + marg q u v := by
  simp [marg, Fintype.sum_sum_type]

omit [Fintype α] [DecidableEq α] in
lemma marg_swap (b : ι → α → ℤ) (u v : α) : marg b u v = -marg b v u := by
  simp [marg, ProfileStrengths.cmp_swap _ u v, Finset.sum_neg_distrib]

omit [Fintype α] in
lemma strengthL_cons (b : ι → α → ℤ) (s : List ι) (o : List α) (u v : α) :
    strengthL b s o u v =
      marg b u v :: (s.map (fun i => cmp (b i) u v) ++ [cmp (lev o) u v]) := rfl

/-- The order of the pairs of the rule is admissible for the margins: it
    goes through every pair with a positive margin and puts no pair before
    one with a larger margin, since the margin heads the lists. -/
lemma admissible_ordOf (b : ι → α → ℤ) (s : List ι) {o : List α} (hall : ∀ c, c ∈ o) :
    Admissible (marg b) (ordOf (strengthL b s o) (zeroL s) (pos o)) where
  nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  ne p hp := ((mem_ordOf _ _ _ p).1 hp).1
  pos u v huv h := by
    rw [mem_ordOf]
    refine ⟨huv, ?_⟩
    rw [strengthL_cons, zeroL, List.replicate_succ]
    exact List.cons_lt_cons_iff.2 (Or.inl h)
  sorted := (pairwise_ordOfL b s hall).imp fun {e f} h => by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : strengthL b s o e.1 e.2 < strengthL b s o f.1 f.2 := by
      rw [strengthL_cons, strengthL_cons]
      exact List.cons_lt_cons_iff.2 (Or.inl hlt)
    have h2 : ztKey (strengthL b s o) (pos o) f < ztKey (strengthL b s o) (pos o) e :=
      Prod.Lex.toLex_lt_toLex.2 (Or.inl (OrderDual.toDual_lt_toDual.2 h1))
    exact lt_asymm h h2

/-- **One draw, condition 2′.** Let r (the injective f) contain the pairs
    locked along an admissible order of the margins G, and let the profile
    b have the margins of G with r added. Then at every draw of voters and
    every last ballot, the first candidate of r wins
    (`RankedPairs.prop19_single_winner`). -/
theorem rp_settled_step {G : α → α → ℤ} (hskew : ∀ u v, G u v = -G v u)
    {ord : List (α × α)} (hord : Admissible G ord) {f : α → ℕ} (hf : Function.Injective f)
    (hr : ∀ q ∈ lock ord, f q.1 < f q.2) (b : ι → α → ℤ)
    (hb : ∀ u v, marg b u v = G u v + Schulze.ballot f u v) (s : List ι) {o : List α}
    (hall : ∀ c, c ∈ o) {w : α} (hw : ∀ v, f w ≤ f v) : rpOut b s o = Pi.single w 1 := by
  have : Nonempty α := ⟨w⟩
  have hm : marg b = G + Schulze.ballot f := funext fun u => funext fun v => hb u v
  have hadm := admissible_ordOf b s hall
  rw [hm] at hadm
  have hW := (RankedPairs.prop19_single_winner hskew hord hf hr hadm w).2 hw
  obtain ⟨w', hw', he⟩ := rpOut_eq b s hall
  rw [he, winner_unique (fun u v huv => tot_ordOf b s hall huv) hw' hW]

/-- **The rule, condition 2′.** Under the same hypotheses, the lottery of
    ranked pairs with the voters voting again is all on the first candidate
    of r, for every tree with every candidate once. -/
theorem rp_settled [DecidableEq ι] {G : α → α → ℤ} (hskew : ∀ u v, G u v = -G v u)
    {ord : List (α × α)} (hord : Admissible G ord) {f : α → ℕ} (hf : Function.Injective f)
    (hr : ∀ q ∈ lock ord, f q.1 < f q.2) (b : ι → α → ℤ)
    (hb : ∀ u v, marg b u v = G u v + Schulze.ballot f u v) (t : CloneOrder.Tr α)
    (hall : ∀ c, c ∈ CloneOrder.leaves t) {w : α} (hw : ∀ v, f w ≤ f v) :
    rpRule b t = Pi.single w 1 := by
  have key : ∀ s, CloneOrder.E (CloneOrder.dist t) (fun o => rpOut b s o) = Pi.single w 1 := by
    intro s
    rw [CloneOrder.E_congr (h := fun _ => Pi.single w 1) fun p hp =>
      rp_settled_step hskew hord hf hr b hb s
        (fun c => ((CloneOrder.supp_dist t p hp).mem_iff).2 (hall c)) hw,
      CloneOrder.E_const, CloneOrder.mass_dist, one_smul]
  unfold rpRule
  simp only [key]
  exact DrawnVoters.E_const _ _ _ fun _ _ => one_pos

/-- **Proposition 19, condition 2′, on profiles.** For every profile b there
    is a strict ballot r such that b with r, and with any profile q of zero
    margins (reversal pairs, or nothing) added, elects the first candidate
    of r with probability one, whatever the tree. So b with r is settled,
    with k = 1. -/
theorem prop19_two_prime [DecidableEq ι] [Nonempty α] (b : ι → α → ℤ) :
    ∃ (f : α → ℕ) (w : α), Function.Injective f ∧ (∀ v, f w ≤ f v) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (q : κ → α → ℤ), (∀ u v, marg q u v = 0) →
        ∀ t : CloneOrder.Tr α, (∀ c, c ∈ CloneOrder.leaves t) →
          rpRule (Sum.elim (Sum.elim b fun (_ : Unit) a => -(f a : ℤ)) q) t =
            Pi.single w 1 := by
  set ord := ordOf (strengthL b [] univ.toList) (zeroL ([] : List ι)) (pos univ.toList)
  have hord : Admissible (marg b) ord := admissible_ordOf b [] fun c => by simp
  obtain ⟨f, hf, hr⟩ := RankedPairs.exists_ranking ord hord.ne
  obtain ⟨w, -, hw⟩ := Finset.exists_min_image univ f univ_nonempty
  refine ⟨f, w, hf, fun v => hw v (mem_univ v), fun κ _ _ q hq t hall => ?_⟩
  refine rp_settled (marg_swap b) hord hf hr _ (fun u v => ?_) t hall
    fun v => hw v (mem_univ v)
  rw [marg_sum, marg_sum, hq, add_zero]
  simp [marg, cmp_ballot]

end Settled

/-! ### Ballots drawn until each has come up -/

section Ballots

variable {α : Type*} [Fintype α] [DecidableEq α]

open ProfileStrengths (SameOrder)

/-- A list compares with zeros as with its negation. -/
lemma zeros_lt_iff : ∀ L : List ℤ, List.replicate L.length 0 < L ↔ L.map Neg.neg < L
  | [] => by simp
  | a :: L => by
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.cons_lt_cons_iff,
      zeros_lt_iff L]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · left; omega
      · right; simpa using h
    · rintro (h | ⟨h1, h⟩)
      · left; omega
      · right; exact ⟨by omega, h⟩

omit [Fintype α] [DecidableEq α] in
lemma sameOrder_trans {S₁ S₂ S₃ : Type*} [LT S₁] [LT S₂] [LT S₃] {d₁ : α → α → S₁}
    {d₂ : α → α → S₂} {d₃ : α → α → S₃} (h₁ : SameOrder d₁ d₂) (h₂ : SameOrder d₂ d₃) :
    SameOrder d₁ d₃ := fun u v w z => (h₁ u v w z).trans (h₂ u v w z)

/-- **Ranked pairs compares only strengths**, with the pairs above zero:
    for strengths that compare all pairs alike and change sign with the
    pair, the orders of the pairs are the same. -/
lemma ordOf_congr {d₁ d₂ : α → α → List ℤ} (h : SameOrder d₁ d₂)
    (hs₁ : ∀ u v, d₁ v u = (d₁ u v).map Neg.neg) (hs₂ : ∀ u v, d₂ v u = (d₂ u v).map Neg.neg)
    {z₁ z₂ : List ℤ} (hz₁ : ∀ u v, z₁ = List.replicate (d₁ u v).length 0)
    (hz₂ : ∀ u v, z₂ = List.replicate (d₂ u v).length 0) (r : α → ℕ) :
    ordOf d₁ z₁ r = ordOf d₂ z₂ r := by
  have hp : ∀ e : α × α, (e.1 ≠ e.2 ∧ z₁ < d₁ e.1 e.2) = (e.1 ≠ e.2 ∧ z₂ < d₂ e.1 e.2) := by
    intro e
    refine propext (and_congr_right' ?_)
    rw [hz₁ e.1 e.2, hz₂ e.1 e.2, zeros_lt_iff, zeros_lt_iff, ← hs₁, ← hs₂]
    exact h _ _ _ _
  have hk : ∀ e f, (ztKey d₁ r e ≤ ztKey d₁ r f) = (ztKey d₂ r e ≤ ztKey d₂ r f) := by
    intro e f
    rw [← not_lt, ← not_lt, ProfileStrengths.ztKey_congr h]
  unfold ordOf
  simp only [hp, hk]
  congr

/-- The strengths along a list of ballots (levels): the margins G, the
    comparisons of the ballots in turn, and that of the order o. -/
def strengthC (G : α → α → ℤ) (cs : List (α → ℤ)) (o : List α) (u v : α) : List ℤ :=
  G u v :: (cs ++ [lev o]).map fun c => cmp c u v

omit [Fintype α] in
lemma strengthL_eq {ι : Type*} [Fintype ι] (b : ι → α → ℤ) (s : List ι) (o : List α) :
    strengthL b s o = strengthC (marg b) (s.map b) o := by
  funext u v
  simp [strengthL, strength, strengthC, Function.comp_def]

omit [Fintype α] in
lemma length_strengthC (G : α → α → ℤ) (cs : List (α → ℤ)) (o : List α) (u v : α) :
    (strengthC G cs o u v).length = cs.length + 2 := by
  simp [strengthC]

omit [Fintype α] in
lemma strengthC_swap {G : α → α → ℤ} (hG : ∀ u v, G u v = -G v u) (cs : List (α → ℤ))
    (o : List α) (u v : α) : strengthC G cs o v u = (strengthC G cs o u v).map Neg.neg := by
  simp only [strengthC, List.map_cons, List.map_map, Function.comp_def,
    ProfileStrengths.cmp_swap _ u v, hG v u]

omit [Fintype α] in
/-- A ballot that comes up again, after its first appearance, changes no
    comparison. -/
lemma strengthC_dup (G : α → α → ℤ) {P : List (α → ℤ)} {c : α → ℤ} (hc : c ∈ P)
    (Q : List (α → ℤ)) (o : List α) :
    SameOrder (strengthC G (P ++ c :: Q) o) (strengthC G (P ++ Q) o) := by
  intro u v w z
  have e1 : ∀ u v, strengthC G (P ++ c :: Q) o u v = (G u v :: P.map fun c => cmp c u v) ++
      (cmp c u v :: (Q ++ [lev o]).map fun c => cmp c u v) := by
    intro u v; simp [strengthC]
  have e2 : ∀ u v, strengthC G (P ++ Q) o u v = (G u v :: P.map fun c => cmp c u v) ++
      ((Q ++ [lev o]).map fun c => cmp c u v) := by
    intro u v; simp [strengthC]
  rw [e1, e1, e2, e2]
  by_cases hne : (G u v :: P.map fun c => cmp c u v) = (G w z :: P.map fun c => cmp c w z)
  · have hci : cmp c u v = cmp c w z := List.map_inj_left.1 (List.cons.inj hne).2 c hc
    rw [hne, ProfileStrengths.append_lt_append_left, ProfileStrengths.append_lt_append_left,
      hci, List.cons_lt_cons_iff]
    simp
  · rw [ProfileStrengths.lt_append_iff (by simp) hne, ProfileStrengths.lt_append_iff (by simp) hne]

omit [DecidableEq α] in
lemma newImgs_map {ι : Type*} [DecidableEq ι] (m : ι → α → ℤ) :
    ∀ (S : Finset (α → ℤ)) (s : List ι),
      DrawnVoters.newImgs m S s = DrawnVoters.newImgs id S (s.map m)
  | _, [] => rfl
  | S, i :: s => by
    simp only [DrawnVoters.newImgs, List.map_cons, id]
    split_ifs
    · exact newImgs_map m S s
    · rw [newImgs_map m _ s]

/-- **Only the first appearances count.** After the ballots P, the
    strengths along the ballots cs compare as those along the ballots of cs
    not yet seen, each at its first appearance (`DrawnVoters.newImgs`). -/
lemma strengthC_newImgs (G : α → α → ℤ) (o : List α) :
    ∀ (cs P : List (α → ℤ)), SameOrder (strengthC G (P ++ cs) o)
      (strengthC G (P ++ DrawnVoters.newImgs id P.toFinset cs) o)
  | [], P => fun _ _ _ _ => by simp [DrawnVoters.newImgs]
  | c :: cs, P => by
    simp only [DrawnVoters.newImgs, id]
    split_ifs with hc
    · exact sameOrder_trans (strengthC_dup G (List.mem_toFinset.1 hc) cs o)
        (strengthC_newImgs G o cs P)
    · have h := strengthC_newImgs G o cs (P ++ [c])
      have e : (P ++ [c]).toFinset = insert c P.toFinset := by
        ext a; simp
      rw [e] at h
      simpa using h

/-- **One draw of ranked pairs along ballots**: margins G, the ballots cs
    in turn, then the order o. -/
noncomputable def rpOutC (G : α → α → ℤ) (cs : List (α → ℤ)) (o : List α) : α → ℝ :=
  winVec (lock (ordOf (strengthC G cs o) (List.replicate (cs.length + 2) 0) (pos o)))

/-- One draw along the voters gives what the draw along the new ballots
    gives. -/
lemma rpOut_eq_newImgs {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → α → ℤ) (s : List ι)
    (o : List α) : rpOut b s o = rpOutC (marg b) (DrawnVoters.newImgs b ∅ s) o := by
  unfold rpOut rpOutC
  rw [strengthL_eq, newImgs_map]
  have h := strengthC_newImgs (marg b) o (s.map b) []
  simp only [List.nil_append, List.toFinset_nil] at h
  rw [ordOf_congr h (strengthC_swap (marg_swap b) _ o) (strengthC_swap (marg_swap b) _ o)
    (fun u v => by rw [length_strengthC, List.length_map]; rfl)
    (fun u v => by rw [length_strengthC])]

/-- **Ranked pairs with the voters voting again, in the note's form**: the
    ballots D, with the numbers of their voters w as weights, are drawn
    until each has come up, the order of their first appearances counting,
    then the last ballot is an order drawn along the tree t. -/
noncomputable def rpRuleC (G : α → α → ℤ) (w : (α → ℤ) → ℝ) (D : Finset (α → ℤ))
    (t : CloneOrder.Tr α) : α → ℝ :=
  DrawnVoters.E w D fun cs => CloneOrder.E (CloneOrder.dist t) fun o => rpOutC G cs o

/-- **The two forms of the rule agree.** Drawing every voter once in a
    uniformly random order gives the lottery of drawing the ballots of the
    profile, each with the number of its voters as weight, until each has
    come up (`DrawnVoters.E_lump`): a ballot that comes up again changes no
    comparison and no sign of a strength. -/
theorem rpRule_eq_ballots {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → α → ℤ)
    (t : CloneOrder.Tr α) :
    rpRule b t = rpRuleC (marg b) (fun c => ((univ.filter fun i => b i = c).card : ℝ))
      (univ.image b) t := by
  unfold rpRule rpRuleC
  simp only [rpOut_eq_newImgs b]
  rw [DrawnVoters.E_lump b (fun _ => (1 : ℝ)) (fun c => ((univ.filter fun i => b i = c).card : ℝ))
    (fun cs => CloneOrder.E (CloneOrder.dist t) fun o => rpOutC (marg b) cs o) univ ∅
    (fun _ _ => one_pos) (fun c _ => by simp)]
  simp

end Ballots

end RankedPairsRule
