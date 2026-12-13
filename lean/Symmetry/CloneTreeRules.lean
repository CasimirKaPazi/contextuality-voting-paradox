/-
  Condition 1′ of Propositions 11, 19 and 20 of *Equality of Voters and
  Alternatives* (`notes/symmetry/equality-of-voters-and-alternatives.md`, Sections 8
  and 9, Appendix A), without a hypothesis on the trees of clone sets.

  Setting. A profile b gives every voter i and candidate a level b i a (higher
  is better, equal levels are equal ranks). X is a set of clones in the profile
  b of p′ (`ProfileStrengths.IsClones`), `ProfileStrengths.merge b k₀` the
  profile of p. The exception of 1′ is excluded by `CloneTree.Distinguished`: X
  is a single candidate, or no outsider is level with all of X on every ballot.

  * `treeOf`: the tree of clone sets of a profile, some tree with
    `CloneTree.Dec`. By `CloneTree.dec_unique` the orders drawn along it have
    the same distribution whichever is taken.
  * `prop19`, `prop20`: ranked pairs and the Schulze method with the voters
    voting again and the last ballot drawn along the tree, as the rules
    `RankedPairsRule.rpRule` and `SchulzeRule.schRule`.
  * `classes`, `form_classes`: the classes of a ballot given by levels, and that
    a ballot of p′ has one of the two forms of Step 1 (`Narrowing.Form`).
  * `mlRule`, `prop11`: the rule of Proposition 11 for a profile with positive
    weights of the voters. Margins, ballots and tree all come from the profile.
  * `mlRule_eq_ballots`: drawing every voter once gives the note's form, in which
    the ballots are drawn by their shares until each has come up. For the other
    two rules this is `rpRule_eq_ballots` and `schRule_eq_ballots`.
-/

module

public import Mathlib
public import Symmetry.CloneTree
public import Symmetry.RankedPairsRule
public import Symmetry.SchulzeRule

@[expose] public section

open Finset

namespace CloneTreeRules

open CloneTree (Dec Distinguished exists_dec dec_unique rel_trees)
open CloneOrder (Tr leaves Xs ruleT)
open ProfileStrengths (cmp IsClones merge)

/-! ### The tree of a profile -/

section Tree

variable {α ι : Type*} [Finite α] [Nonempty α]

/-- A tree of clone sets of the profile b. -/
noncomputable def treeOf (b : ι → α → ℤ) : Tr α :=
  (exists_dec b Set.univ (CloneSets.isStrong_univ b) Set.univ_nonempty).choose

lemma dec_treeOf (b : ι → α → ℤ) : Dec b Set.univ (treeOf b) :=
  (exists_dec b Set.univ (CloneSets.isStrong_univ b) Set.univ_nonempty).choose_spec

lemma leaves_treeOf (b : ι → α → ℤ) : (leaves (treeOf b)).Nodup ∧ ∀ c, c ∈ leaves (treeOf b) :=
  ⟨(dec_treeOf b).leaves.1, fun c => ((dec_treeOf b).leaves.2 c).2 (Set.mem_univ c)⟩

end Tree

/-! ### Propositions 19 and 20 -/

section Compare

variable {O X ι : Type*} [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype ι] [DecidableEq ι]

/-- **Proposition 19, condition 1′.** Ranked pairs with the voters voting again
    and the last ballot drawn along the tree of clone sets. -/
theorem prop19 {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X) (hdis : Distinguished b) :
    ClonesMaximal.merge (RankedPairsRule.rpRule b (treeOf b)) =
      RankedPairsRule.rpRule (merge b k₀) (treeOf (merge b k₀)) := by
  obtain ⟨hnd, hall⟩ := leaves_treeOf (merge b k₀)
  show NarrowingRule.mergeL _ = _
  unfold RankedPairsRule.rpRule
  rw [DrawnVoters.E_map]
  congr 1
  funext s
  rw [CloneOrder.E_lin]
  refine rel_trees hb k₀ hdis (dec_treeOf b) (dec_treeOf _) _ _ fun o' o hc hp => ?_
  obtain ⟨A, B, K, hK, rfl, rfl⟩ := RankedPairsRule.corr_shape hnd hall hc hp
  exact RankedPairsRule.rp_step hb k₀ s A B K hK (hp.nodup_iff.2 hnd)
    fun c => hp.mem_iff.2 (hall c)

/-- **Proposition 20, condition 1′.** The Schulze method with the voters voting
    again and the last ballot drawn along the tree of clone sets. -/
theorem prop20 {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X) (hdis : Distinguished b) :
    ClonesMaximal.merge (SchulzeRule.schRule b (treeOf b)) =
      SchulzeRule.schRule (merge b k₀) (treeOf (merge b k₀)) := by
  obtain ⟨hnd, hall⟩ := leaves_treeOf (merge b k₀)
  show NarrowingRule.mergeL _ = _
  unfold SchulzeRule.schRule
  rw [DrawnVoters.E_map]
  congr 1
  funext s
  rw [CloneOrder.E_lin]
  refine rel_trees hb k₀ hdis (dec_treeOf b) (dec_treeOf _) _ _ fun o' o hc hp => ?_
  obtain ⟨A, B, K, hK, rfl, rfl⟩ := RankedPairsRule.corr_shape hnd hall hc hp
  exact SchulzeRule.sch_step hb k₀ s A B K hK (hp.nodup_iff.2 hnd) fun c => hp.mem_iff.2 (hall c)

end Compare

/-! ### The classes of a ballot given by levels -/

section Classes

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The classes of the levels vs. -/
def cls (f : α → ℤ) (vs : List ℤ) : List (Finset α) := vs.map fun v => univ.filter fun a => f a = v

/-- The classes of a ballot, from the top. -/
def classes (f : α → ℤ) : List (Finset α) := cls f ((univ.image f).sort (· ≥ ·))

/-- A descending list with the same members is the sorted list. -/
lemma sort_eq {s : Finset ℤ} {l : List ℤ} (hl : l.Pairwise (· > ·)) (hm : ∀ v, v ∈ l ↔ v ∈ s) :
    s.sort (· ≥ ·) = l := by
  have h1 : (s.sort (· ≥ ·)).Perm l := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hl.imp fun h => h.ne')).2 fun v => ?_
    rw [Finset.mem_sort, hm]
  exact h1.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) (Finset.pairwise_sort _ _)
    (hl.imp fun h => le_of_lt h)

variable {O X : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X]

open Narrowing (pre img Form)
open Schulze (proj)

omit [DecidableEq X] in
/-- **The form of a ballot of p′** (Step 1): if every outsider compares alike with
    all clones, either X lies in one class, or X fills consecutive classes
    without outsiders. -/
theorem form_classes (f : O ⊕ X → ℤ) (k₀ : X)
    (hf : ∀ u k l, cmp f (.inl u) (.inr k) = cmp f (.inl u) (.inr l)) :
    ∃ rX, Form (classes f) (classes fun a => f (Schulze.lift k₀ a)) rX := by
  set g : Option O → ℤ := fun a => f (Schulze.lift k₀ a)
  have hgs : ∀ u, g (some u) = f (.inl u) := fun _ => rfl
  have hgn : g none = f (.inr k₀) := rfl
  by_cases hX : ∀ k, f (.inr k) = f (.inr k₀)
  · -- X in one class
    refine ⟨[], Or.inl ⟨?_, rfl⟩⟩
    have hfg : ∀ a, f a = g (proj a) := by
      rintro (u | k)
      · rfl
      · exact hX k
    have him : univ.image f = univ.image g := by
      ext v
      simp only [Finset.mem_image, mem_univ, true_and]
      exact ⟨fun ⟨a, h⟩ => ⟨proj a, (hfg a).symm.trans h⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩
    unfold classes cls
    rw [him, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    ext a
    simp [pre, hfg]
  · push Not at hX
    obtain ⟨k₁, hk₁⟩ := hX
    -- an outsider is above all clones or below all clones
    have hout : ∀ u, (∀ k, f (.inr k) < f (.inl u)) ∨ ∀ k, f (.inl u) < f (.inr k) := by
      intro u
      have h1 := fun k => CloneTree.cmp_eq (b := fun _ : Unit => f) (i := ()) (hf u k₀ k)
      have h2 := h1 k₁
      rcases lt_trichotomy (f (.inr k₀)) (f (.inl u)) with h | h | h
      · exact Or.inl fun k => (h1 k).1.1 h
      · exfalso; omega
      · exact Or.inr fun k => (h1 k).2.1 h
    let Hi : Finset ℤ := (univ.image fun u => f (.inl u)).filter fun v => f (.inr k₀) < v
    let Lo : Finset ℤ := (univ.image fun u => f (.inl u)).filter fun v => v < f (.inr k₀)
    let Md : Finset ℤ := univ.image fun k : X => f (.inr k)
    have hHi : ∀ v, v ∈ Hi ↔ ∃ u, f (.inl u) = v ∧ ∀ k, f (.inr k) < v := by
      intro v
      simp only [Hi, Finset.mem_filter, Finset.mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨u, rfl⟩, h⟩
        exact ⟨u, rfl, (hout u).resolve_right fun h' => lt_asymm h (h' k₀)⟩
      · rintro ⟨u, rfl, h⟩; exact ⟨⟨u, rfl⟩, h k₀⟩
    have hLo : ∀ v, v ∈ Lo ↔ ∃ u, f (.inl u) = v ∧ ∀ k, v < f (.inr k) := by
      intro v
      simp only [Lo, Finset.mem_filter, Finset.mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨u, rfl⟩, h⟩
        exact ⟨u, rfl, (hout u).resolve_left fun h' => lt_asymm h (h' k₀)⟩
      · rintro ⟨u, rfl, h⟩; exact ⟨⟨u, rfl⟩, h k₀⟩
    have hMd : ∀ v, v ∈ Md ↔ ∃ k, f (.inr k) = v := by
      intro v; simp [Md]
    have hsort : ∀ s : Finset ℤ, (s.sort (· ≥ ·)).Pairwise (· > ·) := fun s =>
      ((Finset.pairwise_sort s (· ≥ ·)).and (Finset.sort_nodup s (· ≥ ·))).imp
        fun h => lt_of_le_of_ne h.1 h.2.symm
    have e1 : (univ.image f).sort (· ≥ ·) =
        Hi.sort (· ≥ ·) ++ Md.sort (· ≥ ·) ++ Lo.sort (· ≥ ·) := by
      refine sort_eq ?_ fun v => ?_
      · rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hsort _, hsort _, fun a ha c hc => ?_⟩, hsort _, fun a ha c hc => ?_⟩
        · rw [Finset.mem_sort] at ha hc
          obtain ⟨u, rfl, h⟩ := (hHi a).1 ha
          obtain ⟨k, rfl⟩ := (hMd c).1 hc
          exact h k
        · rw [Finset.mem_sort] at hc
          obtain ⟨u, rfl, h⟩ := (hLo c).1 hc
          rcases List.mem_append.1 ha with ha | ha
          · rw [Finset.mem_sort] at ha
            obtain ⟨u', rfl, h'⟩ := (hHi a).1 ha
            exact (h k₀).trans (h' k₀)
          · rw [Finset.mem_sort] at ha
            obtain ⟨k, rfl⟩ := (hMd a).1 ha
            exact h k
      · simp only [List.mem_append, Finset.mem_sort, hHi, hMd, hLo, Finset.mem_image, mem_univ,
          true_and]
        constructor
        · rintro ((⟨u, h, -⟩ | ⟨k, h⟩) | ⟨u, h, -⟩)
          exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
        · rintro ⟨u | k, rfl⟩
          · rcases hout u with h | h
            · exact Or.inl (Or.inl ⟨u, rfl, h⟩)
            · exact Or.inr ⟨u, rfl, h⟩
          · exact Or.inl (Or.inr ⟨k, rfl⟩)
    have e2 : (univ.image g).sort (· ≥ ·) =
        Hi.sort (· ≥ ·) ++ [f (.inr k₀)] ++ Lo.sort (· ≥ ·) := by
      refine sort_eq ?_ fun v => ?_
      · rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hsort _, List.pairwise_singleton _ _, fun a ha c hc => ?_⟩, hsort _,
          fun a ha c hc => ?_⟩
        · rw [Finset.mem_sort] at ha
          rw [List.mem_singleton] at hc
          obtain ⟨u, rfl, h⟩ := (hHi a).1 ha
          exact hc ▸ h k₀
        · rw [Finset.mem_sort] at hc
          obtain ⟨u, rfl, h⟩ := (hLo c).1 hc
          rcases List.mem_append.1 ha with ha | ha
          · rw [Finset.mem_sort] at ha
            obtain ⟨u', rfl, h'⟩ := (hHi a).1 ha
            exact (h k₀).trans (h' k₀)
          · rw [List.mem_singleton] at ha
            exact ha ▸ h k₀
      · simp only [List.mem_append, Finset.mem_sort, hHi, hLo, Finset.mem_image, mem_univ,
          true_and, List.mem_singleton]
        constructor
        · rintro ((⟨u, h, -⟩ | h) | ⟨u, h, -⟩)
          exacts [⟨some u, h⟩, ⟨none, h.symm⟩, ⟨some u, h⟩]
        · rintro ⟨_ | u, rfl⟩
          · exact Or.inl (Or.inr rfl)
          · rcases hout u with h | h
            · exact Or.inl (Or.inl ⟨u, rfl, h⟩)
            · exact Or.inr ⟨u, rfl, h⟩
    refine ⟨(Md.sort (· ≥ ·)).map fun v => univ.filter fun k => f (.inr k) = v, Or.inr
      ⟨cls g (Hi.sort (· ≥ ·)), cls g (Lo.sort (· ≥ ·)), _, fun k => ?_, ?_, ?_, rfl⟩⟩
    · refine ⟨_, List.mem_map.2 ⟨f (.inr k), ?_, rfl⟩, by simp⟩
      rw [Finset.mem_sort]; exact (hMd _).2 ⟨k, rfl⟩
    · -- a class without clones is a class of p
      have hpre : ∀ v, (∀ k, f (.inr k) ≠ v) →
          (univ.filter fun a => f a = v) = pre (univ.filter fun a => g a = v) := by
        intro v hv
        ext a
        rcases a with u | k
        · simp [pre, proj, hgs]
        · simp [pre, proj, hgn, hv]
      unfold classes cls
      rw [e1, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
      congr 1
      · congr 1
        · refine List.map_congr_left fun v hv => hpre v fun k hk => ?_
          rw [Finset.mem_sort] at hv
          obtain ⟨u, -, h⟩ := (hHi v).1 hv
          exact (h k).ne hk
        · refine List.map_congr_left fun v hv => ?_
          rw [Finset.mem_sort] at hv
          obtain ⟨k, hk⟩ := (hMd v).1 hv
          ext a
          rcases a with u | l
          · have : f (.inl u) ≠ v := fun h => by
              rcases hout u with h' | h'
              · exact (h' k).ne (hk.trans h.symm)
              · exact (h' k).ne (h.trans hk.symm)
            simp [img, this]
          · simp [img]
      · refine List.map_congr_left fun v hv => hpre v fun k hk => ?_
        rw [Finset.mem_sort] at hv
        obtain ⟨u, -, h⟩ := (hLo v).1 hv
        exact (h k).ne' hk
    · have hn : (univ.filter fun a => g a = f (.inr k₀)) = {none} := by
        ext a
        rcases a with _ | u
        · simp [hgn]
        · have : f (.inl u) ≠ f (.inr k₀) := by
            rcases hout u with h | h
            · exact (h k₀).ne'
            · exact (h k₀).ne
          simp [hgs, this]
      unfold classes cls
      rw [e2, List.map_append, List.map_append, List.map_singleton, hn]

end Classes

/-! ### Proposition 11 -/

section Maximal

/-- The margins of a profile with weights. -/
noncomputable def margW {α ι : Type*} [Fintype ι] (w : ι → ℝ) (b : ι → α → ℤ) (x y : α) : ℝ :=
  ∑ i, w i * (cmp (b i) x y : ℝ)

/-- **The rule of Proposition 11** for a profile with weights: the maximal
    lotteries, narrowed by the voters drawn in turn and then by an order drawn
    along the tree of clone sets. -/
noncomputable def mlRule {α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype ι]
    [DecidableEq ι] (w : ι → ℝ) (b : ι → α → ℤ) : α → ℝ :=
  ruleT w univ (fun i => classes (b i)) (MaximalLotteries.maxSet (margW w b)) (treeOf b)

lemma margW_skew {α ι : Type*} [Fintype ι] (w : ι → ℝ) (b : ι → α → ℤ) :
    ClonesMaximal.Skew (margW w b) := fun x y => by
  unfold margW
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ProfileStrengths.cmp_swap]
  push_cast; ring

variable {O X ι : Type*} [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype ι] [DecidableEq ι]

/-- **Proposition 11, condition 1′**, without a hypothesis on the trees. -/
theorem prop11 (w : ι → ℝ) (hw : ∀ i, 0 < w i) {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X)
    (hdis : Distinguished b) :
    ClonesMaximal.merge (mlRule w b) = mlRule w (merge b k₀) := by
  have hc : ClonesMaximal.CloneMargins (margW w (merge b k₀)) (margW w b)
      (margW w fun i k => b i (.inr k)) := by
    refine ⟨fun u v => rfl, fun u k => ?_, fun k u => ?_, fun k l => rfl⟩
    · exact sum_congr rfl fun i _ => by rw [hb i u k k₀]; rfl
    · refine sum_congr rfl fun i _ => ?_
      rw [ProfileStrengths.cmp_swap (b i), hb i u k k₀, ← ProfileStrengths.cmp_swap]
      rfl
  choose rX hform using fun i => form_classes (b i) k₀ (hb i)
  obtain ⟨hnd, hall⟩ := leaves_treeOf (merge b k₀)
  have hG := margW_skew w (merge b k₀)
  have hH := margW_skew w fun i k => b i (.inr k : O ⊕ X)
  obtain ⟨f, hf⟩ := MaximalLotteries.exists_maxL hG
  obtain ⟨e, he⟩ := MaximalLotteries.exists_maxL hH
  have h := CloneOrder.clones_ruleR (MaximalLotteries.isCompact_maxSet _) ⟨f, hf⟩
    (fun s hs => hs.1 none) (MaximalLotteries.isCompact_maxSet _) ⟨e, he⟩
    (fun e he => ⟨he.1, he.2.1⟩) w (D := univ) (fun i _ => hw i) (fun i => classes (b i))
    (fun i => classes (merge b k₀ i)) id rX hform (treeOf (merge b k₀)) hnd hall (treeOf b)
    (rel_trees hb k₀ hdis (dec_treeOf b) (dec_treeOf _))
  rw [← Narrowing.maxSet_tensor hG hH hc] at h
  have e1 : (fun c => ∑ i ∈ univ.filter (fun i : ι => id i = c), w i) = w := by
    funext c
    simp [Finset.filter_eq']
  rw [e1, Finset.image_id] at h
  exact h

/-- The rule in the form of the note: the ballots of the profile are drawn, each
    with the weight of its voters, until each has come up. -/
theorem mlRule_eq_ballots {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (b : ι → α → ℤ) :
    mlRule w b = ruleT (fun c => ∑ i ∈ univ.filter (fun i => b i = c), w i) (univ.image b) classes
      (MaximalLotteries.maxSet (margW w b)) (treeOf b) := by
  unfold mlRule ruleT
  refine DrawnVoters.E_clones b w (fun i _ => hw i)
    (LinearMap.id : (α → ℝ) →ₗ[ℝ] (α → ℝ)) _ _ fun s => ?_
  have h := NarrowingRule.narrowSeq_newImgs b (classes (α := α)) s ∅ [] (by simp)
    (MaximalLotteries.maxSet (margW w b))
  simp only [List.nil_append] at h
  simp only [LinearMap.id_apply]
  rw [← h]
  rfl

end Maximal

end CloneTreeRules
