/-
  Proposition 20 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9): the Schulze
  method with the voters voting again, as a lottery, and condition 1′ for
  it with the last ballot drawn along the tree of clone sets.

  Setting as in `RankedPairsRule.lean`. The note draws ballots until a
  single winner is left; when every ballot has come up, an order drawn
  along the tree of clone sets votes last, and of the winners that remain
  the one highest in it is elected (the script
  `scripts/symmetry/equality_votes_again_rules.py`, `schulze_again`).
  * `beats_refine`, `single_refine`: when the lists are extended, a
    stronger path stays stronger, so a single winner stays the single
    winner ("a single winner remains the single winner at later stages,
    since the lists are only extended"). `beats_all`: a single winner beats
    every other candidate.
  * `schOut`: one draw, as the winner highest in the order among the
    winners after all voters and the order (`topW`). `schOut_of_single`: if
    some stage of the drawing has a single winner, this is that winner; so
    stopping at a single winner, as the note does, gives the same lottery.
  * `sch_step`: one draw, condition 1′: the winner of p′ highest in its
    order merges to that of p (`Schulze.prop20_outsider`,
    `prop20_some_member`, and the order of p′ keeps that of p with any
    clone in the place of x, `RankedPairsRule.shape`).
  * `prop20_rule`: condition 1′ for the rule, with the tree of p′ arising
    from that of p as in Step 3 (c) (`CloneOrder.rel_xp`).

  As in `RankedPairsRule.lean`, the voters are drawn all, each once, in a
  uniformly random order, and the relation of the two trees is a
  hypothesis here (`CloneTreeRules.prop20` is the statement without it).
  `schRule_eq_ballots`: this is the rule in the note's form
  (`schRuleC`), with the ballots drawn until each has come up, since the
  winners depend only on how the strengths compare (`topW_congr`).

  Condition 2′.
  * `sch_settled_step`, `sch_settled`: if a is the single winner on the
    margins, it is the single winner before any voter is drawn, and so it
    is elected at every draw and every last ballot (`schOut_of_single`).
  * `prop20_two_prime`: for every profile and each of its winners a there
    is a strict ballot r with a first such that the profile with r, and
    with any profile of zero margins added (reversal pairs, or nothing),
    elects a with probability one, whatever the tree
    (`Schulze.prop20_single_winner`). So the profile with r is settled,
    with k = 1.
-/

module

public import Mathlib
public import Symmetry.RankedPairsRule

@[expose] public section

open Finset Relation

namespace SchulzeRule

open Schulze (Step Reach Beats Winner)
open RankedPairsRule (pos strengthL)
open ProfileStrengths (strength)

/-! ### Single winners and longer lists -/

section Refine

variable {α S S' : Type*} [LinearOrder S] [LinearOrder S']

/-- d′ refines d: what is stronger in d stays stronger in d′. -/
def Refines (d : α → α → S) (d' : α → α → S') : Prop :=
  ∀ x y p q, d x y < d p q → d' x y < d' p q

/-- A path at level s in d is a path in d′ at the level of one of its
    steps, which has strength at least s in d. -/
lemma reach_refine {d : α → α → S} (d' : α → α → S') {s : S} {a g : α}
    (h : Reach d s a g) : ∃ x y, s ≤ d x y ∧ Reach d' (d' x y) a g := by
  induction h with
  | single h => exact ⟨_, _, h.2, TransGen.single ⟨h.1, le_rfl⟩⟩
  | @tail b c _ hbc ih =>
    obtain ⟨x, y, hs, hr⟩ := ih
    by_cases hle : d' x y ≤ d' b c
    · exact ⟨x, y, hs, TransGen.tail hr ⟨hbc.1, hle⟩⟩
    · exact ⟨b, c, hbc.2, TransGen.tail (Schulze.reach_mono (le_of_lt (not_le.1 hle)) hr)
        ⟨hbc.1, le_rfl⟩⟩

/-- **A stronger path stays stronger** when the lists are extended. -/
lemma beats_refine {d : α → α → S} {d' : α → α → S'} (hr : Refines d d') {a g : α}
    (h : Beats d a g) : Beats d' a g := by
  obtain ⟨s, h1, h2⟩ := h
  obtain ⟨x, y, hs, hxy⟩ := reach_refine d' h1
  refine ⟨d' x y, hxy, fun hb => h2 ?_⟩
  refine RankedPairs.tgMono (fun p q (hpq : Step d' (d' x y) p q) => ?_) hb
  refine ⟨hpq.1, ?_⟩
  by_contra hlt
  exact absurd hpq.2 (not_le.2 (hr p q x y (lt_of_lt_of_le (not_le.1 hlt) hs)))

/-- A single winner beats every other candidate. -/
lemma beats_all [Fintype α] {d : α → α → S} {a : α} (ha : ∀ c, Winner d c ↔ c = a) {g : α}
    (hg : g ≠ a) : Beats d a g := by
  classical
  have : ¬ Winner d g := fun h => hg ((ha g).1 h)
  simp only [Winner, not_forall, not_not] at this
  obtain ⟨v, hv⟩ := this
  obtain ⟨h, hT, hmax⟩ := Schulze.exists_unbeaten d (univ.filter fun v => Beats d v g)
    ⟨v, by simpa using hv⟩
  have hhg : Beats d h g := by simpa using hT
  have hw : Winner d h := fun v hvh =>
    hmax v (by simpa using Schulze.beats_trans hvh hhg) hvh
  rw [(ha h).1 hw] at hhg
  exact hhg

lemma single_of_beats {d : α → α → S} {a : α} (h : ∀ g, g ≠ a → Beats d a g) (c : α) :
    Winner d c ↔ c = a := by
  constructor
  · intro hc
    by_contra hca
    exact hc a (h c hca)
  · rintro rfl v hv
    by_cases hva : v = c
    · subst hva; exact Schulze.beats_irrefl d v hv
    · exact Schulze.beats_irrefl d _ (Schulze.beats_trans (h v hva) hv)

/-- **A single winner stays the single winner** when the lists are
    extended. -/
theorem single_refine [Fintype α] {d : α → α → S} {d' : α → α → S'} (hr : Refines d d')
    {a : α} (ha : ∀ c, Winner d c ↔ c = a) (c : α) : Winner d' c ↔ c = a :=
  single_of_beats (fun _ hg => beats_refine hr (beats_all ha hg)) c

lemma exists_winner [Fintype α] [Nonempty α] (d : α → α → S) : ∃ a, Winner d a := by
  obtain ⟨u, -, hu⟩ := Schulze.exists_unbeaten d univ univ_nonempty
  exact ⟨u, fun v => hu v (mem_univ v)⟩

end Refine

/-! ### The winner highest in the order -/

section Top

variable {α S : Type*} [Fintype α] [DecidableEq α] [LinearOrder S]

/-- The winner highest in the order o, as a lottery. -/
noncomputable def topW (o : List α) (d : α → α → S) : α → ℝ := by
  classical
  exact if h : ∃ a, Winner d a ∧ ∀ c, Winner d c → pos o a ≤ pos o c then Pi.single h.choose 1
    else 0

lemma topW_eq {o : List α} (hall : ∀ c, c ∈ o) {d : α → α → S} {a : α} (ha : Winner d a)
    (hmin : ∀ c, Winner d c → pos o a ≤ pos o c) : topW o d = Pi.single a 1 := by
  classical
  have h : ∃ a, Winner d a ∧ ∀ c, Winner d c → pos o a ≤ pos o c := ⟨a, ha, hmin⟩
  simp only [topW, h, ↓reduceDIte]
  have := h.choose_spec
  rw [RankedPairsRule.pos_inj hall (le_antisymm (this.2 a ha) (hmin _ this.1))]

lemma exists_top [Nonempty α] (o : List α) (d : α → α → S) :
    ∃ a, Winner d a ∧ ∀ c, Winner d c → pos o a ≤ pos o c := by
  classical
  obtain ⟨w, hw⟩ := exists_winner d
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (univ.filter fun c => Winner d c) (pos o)
    ⟨w, by simpa using hw⟩
  exact ⟨a, by simpa using ha, fun c hc => hmin c (by simpa using hc)⟩

end Top

/-! ### The rule -/

section Rule

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- **One draw of the Schulze method with the voters voting again**: the
    winner highest in the order o among the winners after the voters s and
    the order. -/
noncomputable def schOut (b : ι → α → ℤ) (s : List ι) (o : List α) : α → ℝ :=
  topW o (strengthL b s o)

omit [Fintype α] in
/-- The lists after all voters and the order extend those of every earlier
    stage. -/
lemma refines_take (b : ι → α → ℤ) (s : List ι) (o : List α) (i : ℕ) :
    Refines (strength b (s.take i)) (strengthL b s o) := by
  intro x y p q h
  have e : ∀ u v, strengthL b s o u v = strength b (s.take i) u v ++
      ((s.drop i).map (fun j => ProfileStrengths.cmp (b j) u v) ++
        [ProfileStrengths.cmp (RankedPairsRule.lev o) u v]) := by
    intro u v
    simp only [strengthL, ProfileStrengths.strength, List.cons_append, List.map_take,
      List.map_drop, ← List.append_assoc, List.take_append_drop]
  rw [e, e, ProfileStrengths.lt_append_iff (by simp [ProfileStrengths.strength]) (ne_of_lt h)]
  exact h

/-- **Stopping at a single winner changes nothing**: if some stage of the
    drawing has a single winner, the lottery of the draw is all on it. -/
theorem schOut_of_single (b : ι → α → ℤ) (s : List ι) {o : List α} (hall : ∀ c, c ∈ o)
    (i : ℕ) {a : α} (ha : ∀ c, Winner (strength b (s.take i)) c ↔ c = a) :
    schOut b s o = Pi.single a 1 := by
  have h := single_refine (refines_take b s o i) ha
  exact topW_eq hall ((h a).2 rfl) fun c hc => by rw [(h c).1 hc]

/-- **The Schulze method with the voters voting again** (Section 9): every
    voter is drawn, in a uniformly random order, then the last ballot is an
    order drawn along the tree t. -/
noncomputable def schRule [DecidableEq ι] (b : ι → α → ℤ) (t : CloneOrder.Tr α) : α → ℝ :=
  DrawnVoters.E (fun _ => (1 : ℝ)) univ fun s =>
    CloneOrder.E (CloneOrder.dist t) fun o => schOut b s o

end Rule

/-! ### Condition 1′ -/

section Clones

open Schulze (lift proj)
open CloneOrder

variable {O X ι : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X] [Fintype ι]

omit [Fintype O] in
lemma merge_single (w : O ⊕ X) :
    ClonesMaximal.merge (Pi.single w (1 : ℝ)) = Pi.single (proj w) 1 := by
  funext a
  rcases w with u | k <;> cases a <;> simp [ClonesMaximal.merge, Pi.single_apply, proj]

omit [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X] in
lemma lift_proj (k₀ : X) (w : O ⊕ X) :
    w = lift (match w with | .inr k => k | .inl _ => k₀) (proj w) := by
  rcases w with u | k <;> rfl

/-- **One draw, condition 1′.** With the same voters drawn, and the order
    of p′ the order of p with the clones in a run in the place of x, the
    winner of p′ highest in its order merges to that of p. -/
theorem sch_step [Nonempty X] {b : ι → O ⊕ X → ℤ} (hb : ProfileStrengths.IsClones b) (k₀ : X)
    (s : List ι) (A B : List O) (K : List X) (hK : K.Perm (Finset.univ : Finset X).toList)
    (hnd : (A.map some ++ none :: B.map some).Nodup)
    (hall : ∀ c, c ∈ A.map some ++ none :: B.map some) :
    ClonesMaximal.merge (schOut b s (A.map .inl ++ K.map .inr ++ B.map .inl)) =
      schOut (ProfileStrengths.merge b k₀) s (A.map some ++ none :: B.map some) := by
  set o := A.map some ++ none :: B.map some
  set o' := A.map (Sum.inl : O → O ⊕ X) ++ K.map .inr ++ B.map .inl
  obtain ⟨-, hall', hlift, hd⟩ := RankedPairsRule.shape hb k₀ s A B K hK hnd hall
  have hle : ∀ k a c, pos o' (lift k a) ≤ pos o' (lift k c) ↔ pos o a ≤ pos o c := by
    intro k a c
    simp only [← not_lt]
    exact not_congr (hlift k c a)
  obtain ⟨w', hw', hmin'⟩ := exists_top o' (strengthL b s o')
  unfold schOut
  rw [topW_eq hall' hw' hmin', merge_single]
  refine (topW_eq hall ?_ fun c hc => ?_).symm
  · rcases w' with u | k
    · exact (Schulze.prop20_outsider hd u).1 hw'
    · exact (Schulze.prop20_some_member hd).1 ⟨k, hw'⟩
  · set k₁ := match w' with | .inr k => k | .inl _ => k₀
    have hw1 := lift_proj k₀ w'
    rcases c with _ | v
    · obtain ⟨k, hk⟩ := (Schulze.prop20_some_member hd).2 hc
      rcases w' with u | k'
      · have := hmin' _ hk
        exact (hle k (some u) none).1 this
      · exact le_rfl
    · have hv := (Schulze.prop20_outsider hd v).2 hc
      have := hmin' _ hv
      rw [hw1, show (Sum.inl v : O ⊕ X) = lift k₁ (some v) from rfl] at this
      exact (hle k₁ _ _).1 this

/-- **Proposition 20, condition 1′.** Let X be a set of clones in the
    profile b of p′ (`ProfileStrengths.IsClones`), p the merged profile,
    t the tree of p with every candidate once, and the tree of p′ arising
    from it as in Step 3 (c) of Appendix A (`CloneOrder.xp`). Then the
    lottery of the Schulze method with the voters voting again for p′,
    merged, is that for p. -/
theorem prop20_rule [Nonempty X] [DecidableEq ι] {b : ι → O ⊕ X → ℤ}
    (hb : ProfileStrengths.IsClones b) (k₀ : X) (t : Tr (Option O)) (hnd : (leaves t).Nodup)
    (hall : ∀ c, c ∈ leaves t) (blk : Tr (O ⊕ X)) (R : List (Tr (O ⊕ X)))
    (hblk : (leaves blk).Perm (Xs O X)) (hR : (R.flatMap leaves).Perm (Xs O X)) :
    ClonesMaximal.merge (schRule b (xp blk R t)) = schRule (ProfileStrengths.merge b k₀) t := by
  show NarrowingRule.mergeL _ = _
  unfold schRule
  rw [DrawnVoters.E_map]
  congr 1
  funext s
  rw [CloneOrder.E_lin]
  refine rel_xp blk R hblk hR t _ _ fun o' o hc hp => ?_
  obtain ⟨A, B, K, hK, rfl, rfl⟩ := RankedPairsRule.corr_shape hnd hall hc hp
  exact sch_step hb k₀ s A B K hK (hp.nodup_iff.2 hnd) fun c => hp.mem_iff.2 (hall c)

end Clones

/-! ### Condition 2′ -/

section Settled

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

open ProfileStrengths (marg)
open CloneOrder (Tr leaves)

/-- **One draw, condition 2′.** If a is the single winner for the margins
    of the profile b, it is elected at every draw of voters and every last
    ballot: it is the single winner at the stage before any voter is drawn
    (`schOut_of_single`). -/
theorem sch_settled_step {a : α} (b : ι → α → ℤ) (ha : ∀ c, Winner (marg b) c ↔ c = a)
    (s : List ι) {o : List α} (hall : ∀ c, c ∈ o) : schOut b s o = Pi.single a 1 := by
  refine schOut_of_single b s hall 0 fun c => ?_
  rw [← ha c]
  refine ProfileStrengths.winner_congr (fun u v w z => ?_) c
  simp [strength, List.cons_lt_cons_iff]

/-- **The rule, condition 2′.** Then the lottery of the Schulze method with
    the voters voting again is all on a, for every tree with every
    candidate once. -/
theorem sch_settled [DecidableEq ι] {a : α} (b : ι → α → ℤ)
    (ha : ∀ c, Winner (marg b) c ↔ c = a) (t : Tr α) (hall : ∀ c, c ∈ leaves t) :
    schRule b t = Pi.single a 1 := by
  have key : ∀ s, CloneOrder.E (CloneOrder.dist t) (fun o => schOut b s o) =
      Pi.single a 1 := by
    intro s
    rw [CloneOrder.E_congr (h := fun _ => Pi.single a 1) fun p hp =>
      sch_settled_step b ha s fun c => ((CloneOrder.supp_dist t p hp).mem_iff).2 (hall c),
      CloneOrder.E_const, CloneOrder.mass_dist, one_smul]
  unfold schRule
  simp only [key]
  exact DrawnVoters.E_const _ _ _ fun _ _ => one_pos

/-- **Proposition 20, condition 2′, on profiles.** For every profile b and
    each of its winners a there is a strict ballot r with a first such that
    b with r, and with any profile q of zero margins (reversal pairs, or
    nothing) added, elects a with probability one, whatever the tree
    (`Schulze.prop20_single_winner`). So b with r is settled, with k = 1. -/
theorem prop20_two_prime [DecidableEq ι] (b : ι → α → ℤ) {a : α} (ha : Winner (marg b) a) :
    ∃ f : α → ℕ, Function.Injective f ∧ (∀ v, v ≠ a → f a < f v) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (q : κ → α → ℤ), (∀ u v, marg q u v = 0) →
        ∀ t : Tr α, (∀ c, c ∈ leaves t) →
          schRule (Sum.elim (Sum.elim b fun (_ : Unit) c => -(f c : ℤ)) q) t =
            Pi.single a 1 := by
  obtain ⟨f, hf, hfa, hw⟩ := Schulze.prop20_single_winner ha
  refine ⟨f, hf, hfa, fun κ _ _ q hq t hall => sch_settled _ (fun c => ?_) t hall⟩
  have hm : marg (Sum.elim (Sum.elim b fun (_ : Unit) c => -(f c : ℤ)) q) =
      marg b + Schulze.ballot f := by
    funext u v
    rw [RankedPairsRule.marg_sum, RankedPairsRule.marg_sum, hq, add_zero]
    simp [marg, RankedPairsRule.cmp_ballot]
  rw [hm]
  exact hw c

end Settled

/-! ### Ballots drawn until each has come up -/

section Ballots

variable {α : Type*} [Fintype α] [DecidableEq α]

open RankedPairsRule (strengthC)
open ProfileStrengths (marg SameOrder)

/-- The top winner depends only on how the strengths compare. -/
lemma topW_congr {S₁ S₂ : Type*} [LinearOrder S₁] [LinearOrder S₂] {d₁ : α → α → S₁}
    {d₂ : α → α → S₂} (h : SameOrder d₁ d₂) (o : List α) : topW o d₁ = topW o d₂ := by
  have hw : Winner d₁ = Winner d₂ := funext fun a =>
    propext (ProfileStrengths.winner_congr h a)
  unfold topW
  rw [hw]

/-- **One draw of the Schulze method along ballots**: margins G, the
    ballots cs in turn, then the order o; the winner highest in o. -/
noncomputable def schOutC (G : α → α → ℤ) (cs : List (α → ℤ)) (o : List α) : α → ℝ :=
  topW o (strengthC G cs o)

lemma schOut_eq_newImgs {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → α → ℤ)
    (s : List ι) (o : List α) :
    schOut b s o = schOutC (marg b) (DrawnVoters.newImgs b ∅ s) o := by
  unfold schOut schOutC
  rw [RankedPairsRule.strengthL_eq, RankedPairsRule.newImgs_map]
  have h := RankedPairsRule.strengthC_newImgs (marg b) o (s.map b) []
  simp only [List.nil_append, List.toFinset_nil] at h
  exact topW_congr h o

/-- **The Schulze method with the voters voting again, in the note's
    form**: the ballots D, with the numbers of their voters w as weights,
    are drawn until each has come up, then the last ballot is an order
    drawn along the tree t. (Stopping at a single winner changes nothing,
    `schOut_of_single`.) -/
noncomputable def schRuleC (G : α → α → ℤ) (w : (α → ℤ) → ℝ) (D : Finset (α → ℤ))
    (t : CloneOrder.Tr α) : α → ℝ :=
  DrawnVoters.E w D fun cs => CloneOrder.E (CloneOrder.dist t) fun o => schOutC G cs o

/-- **The two forms of the rule agree** (`DrawnVoters.E_lump`): a ballot
    that comes up again changes no comparison of strengths. -/
theorem schRule_eq_ballots {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → α → ℤ)
    (t : CloneOrder.Tr α) :
    schRule b t = schRuleC (marg b) (fun c => ((univ.filter fun i => b i = c).card : ℝ))
      (univ.image b) t := by
  unfold schRule schRuleC
  simp only [schOut_eq_newImgs b]
  rw [DrawnVoters.E_lump b (fun _ => (1 : ℝ)) (fun c => ((univ.filter fun i => b i = c).card : ℝ))
    (fun cs => CloneOrder.E (CloneOrder.dist t) fun o => schOutC (marg b) cs o) univ ∅
    (fun _ _ => one_pos) (fun c _ => by simp)]
  simp

end Ballots

end SchulzeRule
