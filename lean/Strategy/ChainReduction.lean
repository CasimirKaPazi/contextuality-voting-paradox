/-
  The reduction of the chain conjecture to at most seven outcomes, from
  *The rational diagonal on totally tight game forms*
  (`notes/strategy/rational-diagonal-totally-tight.md`, Section 7, "Towards a proof of
  the conjecture", "Merging outcomes" and "Reduction"), in the frame of
  `Chain.lean`: outcomes are positions `Fin (n + 2)`, with the top a = 0, the
  bottom c = `Fin.last (n + 1)` and the middle outcomes 1, …, n.

  If all four configurations of the chain fail, each tested player has a
  strict Nash strategy, a *safe line* (`Safe1`, `Safe2`): r₁ and s₂ in the
  opposed game, r₃ in i's twin game, s₄ in o's twin game. Their critical
  outcomes are the opponent's choice against them: the worst outcome (for P)
  of r₁ and r₃, the best of s₂ and s₄.
  * `saddle`: r₁ and s₂ have the same critical outcome v, and it is a middle
    outcome.
  * Fact 1 (`fact1`): the worst outcome of r₃ is at or below v, the best of
    s₄ at or above it.
  * Facts 3 and 4 (`fact3`, `fact4`): if s₄ does not hold a, its best outcome
    is not v; if r₃ does not hold c, its worst outcome is not v.
  * `safe1_merge`: merging outcomes by a map that is monotone for both
    players' orders keeps a line safe, provided no cell of the line other
    than those holding its critical outcome is merged with it. This covers
    both merging rules of the note.
  * `choose_merge`: with at least six middle outcomes there are two adjacent
    middle outcomes whose merge keeps all four lines safe (pure arithmetic on
    the positions of the critical outcomes).
  * `reduce_step`: so a counterexample with k ≥ 8 outcomes gives one with
    k − 1, by the merge `mergeAt`.
  * `reduction`: for any class of forms closed under merging outcomes, the
    chain for at most seven outcomes gives the chain for every number of
    outcomes. `reduction_tt`: for totally tight forms. `prop5'`: with the
    chain for totally tight forms with at most seven outcomes as the one
    hypothesis, which is what the structure theorem and the two searches
    give, every non-dictatorial totally tight form with at least three
    outcomes, all occurring, admits a rational diagonal.
  * `reduction_tree`, `prop5'_tree`: the same for games of perfect
    information (`GameTree.lean`). Relabelling leaves and exchanging the
    players give the normal forms of the merged tree and of the transposed
    form (`nf_relabel`, `nf_swap`), so normal forms of trees are a class
    closed under merging; the hypothesis is the chain for trees with at most
    seven outcomes, which the search over trees gives, and no structure
    theorem enters.

  Fact 2 of the note (no α together with γ), the only step that uses total
  tightness, is not needed: the case it excludes has the single critical
  middle outcome v and so at most five outcomes. The reduction therefore
  holds for every form, and for every class closed under merging outcomes,
  among them games of perfect information.
-/

module

public import Mathlib
public import Strategy.Chain
public import Strategy.GameTree

@[expose] public section

namespace ChainReduction

open NonTight TwoPlayer Chain

variable {A B : Type}

/-! ### Safe lines -/

/-- A safe row: every best reply of player 2 keeps it a best reply. -/
def Safe1 {Y : Type} (g : A → B → Y) (u v : Y → ℕ) (r : A) : Prop :=
  ∀ s, BR2 g v r s → BR1 g u r s

lemma not_works1 {Y : Type} {g : A → B → Y} {u v : Y → ℕ} :
    ¬ Works1 g u v ↔ ∃ r, Safe1 g u v r := by
  simp only [Works1, Safe1, not_forall, not_exists, not_and, not_not]

lemma not_works2 {Y : Type} {g : A → B → Y} {u v : Y → ℕ} :
    ¬ Works2 g u v ↔ ∃ s, Safe1 (transpose g) v u s := by
  simp only [Works2, Safe1, not_forall, not_exists, not_and, not_not]
  rfl

/-- **Merging keeps a line safe.** -/
lemma safe1_merge {Y Y' : Type} {g : A → B → Y} {u v : Y → ℕ} {u' v' : Y' → ℕ} (f : Y → Y')
    (hu : ∀ z w, u z ≤ u w → u' (f z) ≤ u' (f w)) (hv : ∀ z w, v z ≤ v w → v' (f z) ≤ v' (f w))
    (hv' : Injective v') {r : A} (hr : Safe1 g u v r) {y : Y} (hy : ∃ s, g r s = y)
    (hmax : ∀ s, v (g r s) ≤ v y) (hfib : ∀ s, f (g r s) = f y → g r s = y) :
    Safe1 (fun r s => f (g r s)) u' v' r := by
  intro s hs
  obtain ⟨s0, hs0⟩ := hy
  have h1 : v' (f (g r s0)) ≤ v' (f (g r s)) := hs s0
  rw [hs0] at h1
  have h2 := hv _ _ (hmax s)
  have heq : g r s = y := hfib s (hv' _ _ (le_antisymm h2 h1))
  have hbr : BR2 g v r s := fun s' => heq ▸ hmax s'
  intro r'
  exact hu _ _ (hr s hbr r')

/-! ### Best replies on positions -/

variable {n : ℕ}

lemma br1_uP {g : A → B → Fin (n + 2)} {r : A} {s : B} :
    BR1 g (uP n) r s ↔ ∀ r', g r s ≤ g r' s := by
  unfold BR1 uP
  refine forall_congr' fun r' => ?_
  have := (g r s).isLt; have := (g r' s).isLt
  rw [Fin.le_def]; omega

lemma br2_uR {g : A → B → Fin (n + 2)} {r : A} {s : B} :
    BR2 g (uR n) r s ↔ ∀ s', g r s' ≤ g r s := by
  unfold BR2 uR
  exact forall_congr' fun s' => Fin.le_def.symm

lemma exists_rowMax [Nonempty B] (g : A → B → Fin (n + 2)) (r : A) :
    ∃ y, (∃ s, g r s = y) ∧ ∀ s, g r s ≤ y := by
  classical
  obtain ⟨s0⟩ := ‹Nonempty B›
  let S := Finset.univ.filter fun z => ∃ s, g r s = z
  have hS : S.Nonempty := ⟨g r s0, by simp [S]⟩
  refine ⟨S.max' hS, by simpa [S] using S.max'_mem hS, fun s => S.le_max' _ (by simp [S])⟩

lemma exists_colMin [Nonempty A] (g : A → B → Fin (n + 2)) (s : B) :
    ∃ y, (∃ r, g r s = y) ∧ ∀ r, y ≤ g r s := by
  classical
  obtain ⟨r0⟩ := ‹Nonempty A›
  let S := Finset.univ.filter fun z => ∃ r, g r s = z
  have hS : S.Nonempty := ⟨g r0 s, by simp [S]⟩
  refine ⟨S.min' hS, by simpa [S] using S.min'_mem hS, fun r => S.min'_le _ (by simp [S])⟩

/-! ### The facts on positions -/

section Facts

variable {g : A → B → Fin (n + 2)} {r₁ r₃ : A} {s₂ s₄ : B} {y₁ y₂ y₃ y₄ : Fin (n + 2)}
  (S₁ : Safe1 g (uP n) (uR n) r₁) (S₂ : Safe1 (transpose g) (uR n) (uP n) s₂)
  (S₃ : Safe1 g (uPs n) (uR n) r₃) (S₄ : Safe1 (transpose g) (uRs n) (uP n) s₄)
  (Y₁ : (∃ s, g r₁ s = y₁) ∧ ∀ s, g r₁ s ≤ y₁) (Y₂ : (∃ r, g r s₂ = y₂) ∧ ∀ r, y₂ ≤ g r s₂)
  (Y₃ : (∃ s, g r₃ s = y₃) ∧ ∀ s, g r₃ s ≤ y₃) (Y₄ : (∃ r, g r s₄ = y₄) ∧ ∀ r, y₄ ≤ g r s₄)

include S₁ Y₁ in
/-- The column where r₁ meets its critical outcome has it as its best. -/
lemma col_of_r₁ : ∃ s, ∀ r, y₁ ≤ g r s := by
  obtain ⟨⟨s, hs⟩, hmax⟩ := Y₁
  refine ⟨s, fun r => ?_⟩
  have := br1_uP.mp (S₁ s (br2_uR.mpr fun s' => hs ▸ hmax s')) r
  rwa [hs] at this

include S₂ Y₂ in
/-- The row where s₂ meets its critical outcome has it as its worst. -/
lemma row_of_s₂ : ∃ r, ∀ s, g r s ≤ y₂ := by
  obtain ⟨⟨r, hr⟩, hmin⟩ := Y₂
  refine ⟨r, fun s => ?_⟩
  have h := S₂ r (show BR2 (transpose g) (uP n) s₂ r from
    (br1_uP (g := g)).mpr fun r' => hr ▸ hmin r')
  have := (br2_uR (g := g)).mp h s
  rwa [hr] at this

include S₁ S₂ Y₁ Y₂ in
/-- **The saddle value.** -/
lemma saddle : y₁ = y₂ := by
  obtain ⟨s, hs⟩ := col_of_r₁ S₁ Y₁
  obtain ⟨r, hr⟩ := row_of_s₂ S₂ Y₂
  exact le_antisymm ((hs r).trans (hr s)) ((Y₂.2 r₁).trans (Y₁.2 s₂))

include Y₁ in
lemma v_ne_top (h1a : ¬ ∃ r, ∀ s, g r s = 0) : y₁ ≠ 0 := by
  rintro rfl
  exact h1a ⟨r₁, fun s => le_antisymm (Y₁.2 s) (Fin.zero_le _)⟩

include Y₂ in
lemma v_ne_bot (h2c : ¬ ∃ s, ∀ r, g r s = Fin.last (n + 1)) : y₂ ≠ Fin.last (n + 1) := by
  rintro rfl
  exact h2c ⟨s₂, fun r => le_antisymm (Fin.le_last _) (Y₂.2 r)⟩

include S₁ S₂ Y₁ Y₂ Y₃ Y₄ in
/-- **Fact 1.** -/
lemma fact1 : y₁ ≤ y₃ ∧ y₄ ≤ y₁ := by
  obtain ⟨s, hs⟩ := col_of_r₁ S₁ Y₁
  obtain ⟨r, hr⟩ := row_of_s₂ S₂ Y₂
  rw [← saddle S₁ S₂ Y₁ Y₂] at hr
  exact ⟨(hs r₃).trans (Y₃.2 s), (Y₄.2 r).trans (hr s₄)⟩

include S₁ S₄ Y₁ Y₄ in
/-- **Fact 3.** If s₄ does not hold a, its best outcome is not v. -/
lemma fact3 (honto : ∀ x, ∃ r s, g r s = x) (hvl : y₁ ≠ Fin.last (n + 1)) (h4 : y₄ ≠ 0) :
    y₄ ≠ y₁ := by
  intro hv
  -- the common cell of r₁ and s₄ is v
  have hw : g r₁ s₄ = y₁ := le_antisymm (Y₁.2 s₄) (hv ▸ Y₄.2 r₁)
  have hbr : BR1 g (uP n) r₁ s₄ := br1_uP.mpr fun r' => hw ▸ hv ▸ Y₄.2 r'
  have h := S₄ r₁ hbr
  -- so r₁ is constant v
  have hconst : ∀ s, g r₁ s = y₁ := fun s => by
    have h1 : uRs n (g r₁ s) ≤ uRs n (g r₁ s₄) := h s
    have h2 := Y₁.2 s
    unfold uRs at h1
    rw [hw] at h1
    have : (y₁ : ℕ) < n + 1 := by
      have := Fin.val_lt_last hvl; omega
    rw [Fin.le_def] at h2
    apply Fin.ext
    split_ifs at h1 <;> omega
  -- then every column has v as its best for player 1: a does not occur
  obtain ⟨r, s, h0⟩ := honto 0
  have := br1_uP.mp (S₁ s (br2_uR.mpr fun s' => by rw [hconst s', hconst s])) r
  rw [hconst s, h0] at this
  exact h4 (hv.trans (le_antisymm this (Fin.zero_le _)))

include S₂ S₃ Y₂ Y₃ in
/-- **Fact 4.** If r₃ does not hold c, its worst outcome is not v. -/
lemma fact4 (honto : ∀ x, ∃ r s, g r s = x) (h3 : y₃ ≠ Fin.last (n + 1)) (hv0 : y₂ ≠ 0) :
    y₃ ≠ y₂ := by
  intro hv
  have hw : g r₃ s₂ = y₂ := le_antisymm (hv ▸ Y₃.2 s₂) (Y₂.2 r₃)
  have hbr : BR2 g (uR n) r₃ s₂ := br2_uR.mpr fun s' => hw ▸ hv ▸ Y₃.2 s'
  have h := S₃ s₂ hbr
  -- so s₂ is constant v
  have hconst : ∀ r, g r s₂ = y₂ := fun r => by
    have h1 : uPs n (g r s₂) ≤ uPs n (g r₃ s₂) := h r
    have h2 := Y₂.2 r
    unfold uPs at h1
    rw [hw] at h1
    have : (y₂ : ℕ) ≠ 0 := fun e => hv0 (Fin.ext e)
    rw [Fin.le_def] at h2
    apply Fin.ext
    split_ifs at h1 <;> omega
  -- then every row has v as its worst for player 2: c does not occur
  obtain ⟨r, s, hc⟩ := honto (Fin.last (n + 1))
  have := (br2_uR (g := g)).mp (S₂ r (show BR2 (transpose g) (uP n) s₂ r from
    (br1_uP (g := g)).mpr fun r' => by rw [hconst r', hconst r])) s
  rw [hconst r, hc] at this
  exact h3 (hv.trans (le_antisymm (Fin.le_last _) this))

end Facts

/-! ### Merging two adjacent middle outcomes -/

/-- Merge the positions t and t + 1 of `Fin (m + 3)` into t of `Fin (m + 2)`. -/
def mergeAt (m t : ℕ) (ht : t + 1 ≤ m + 1) (z : Fin (m + 3)) : Fin (m + 2) :=
  ⟨if z.val ≤ t then z.val else z.val - 1, by have := z.isLt; split_ifs <;> omega⟩

section Merge

variable {m t : ℕ} (ht : t + 1 ≤ m + 1) (ht1 : 1 ≤ t)

lemma mergeAt_val (z : Fin (m + 3)) :
    (mergeAt m t ht z).val = if z.val ≤ t then z.val else z.val - 1 := rfl

lemma mergeAt_eq {z y : Fin (m + 3)} (h : mergeAt m t ht z = mergeAt m t ht y) :
    z = y ∨ (z.val = t ∧ y.val = t + 1) ∨ (z.val = t + 1 ∧ y.val = t) := by
  have := congrArg Fin.val h
  rw [mergeAt_val, mergeAt_val] at this
  by_cases hzy : z = y
  · exact Or.inl hzy
  · have : z.val ≠ y.val := fun e => hzy (Fin.ext e)
    split_ifs at * <;> omega

lemma mergeAt_surj : Function.Surjective (mergeAt m t ht) := by
  intro w
  by_cases hw : w.val ≤ t
  · exact ⟨⟨w.val, by omega⟩, Fin.ext (by rw [mergeAt_val]; simp [hw])⟩
  · exact ⟨⟨w.val + 1, by omega⟩, Fin.ext (by rw [mergeAt_val]; simp; omega)⟩

include ht1 in
lemma mergeAt_zero (z : Fin (m + 3)) : mergeAt m t ht z = 0 ↔ z = 0 := by
  constructor <;> intro h
  · have hv := congrArg Fin.val h
    rw [mergeAt_val, Fin.val_zero] at hv
    apply Fin.ext; rw [Fin.val_zero]; split_ifs at hv <;> omega
  · subst h; apply Fin.ext; rw [mergeAt_val, Fin.val_zero, Fin.val_zero]; simp

lemma mergeAt_last (z : Fin (m + 3)) :
    mergeAt m t ht z = Fin.last (m + 1) ↔ z = Fin.last (m + 2) := by
  constructor <;> intro h
  · have hv := congrArg Fin.val h
    rw [mergeAt_val, Fin.val_last] at hv
    have hz := z.isLt
    apply Fin.ext; rw [Fin.val_last]; split_ifs at hv <;> omega
  · subst h; apply Fin.ext; rw [mergeAt_val, Fin.val_last, Fin.val_last]; split_ifs <;> omega

lemma mono_uP (z w : Fin (m + 3)) (h : uP (m + 1) z ≤ uP (m + 1) w) :
    uP m (mergeAt m t ht z) ≤ uP m (mergeAt m t ht w) := by
  unfold uP at *; rw [mergeAt_val, mergeAt_val]
  have := z.isLt; have := w.isLt; split_ifs <;> omega

lemma mono_uR (z w : Fin (m + 3)) (h : uR (m + 1) z ≤ uR (m + 1) w) :
    uR m (mergeAt m t ht z) ≤ uR m (mergeAt m t ht w) := by
  unfold uR at *; rw [mergeAt_val, mergeAt_val]
  split_ifs <;> omega

include ht1 in
lemma mono_uPs (z w : Fin (m + 3)) (h : uPs (m + 1) z ≤ uPs (m + 1) w) :
    uPs m (mergeAt m t ht z) ≤ uPs m (mergeAt m t ht w) := by
  unfold uPs at *; rw [mergeAt_val, mergeAt_val]
  have := z.isLt; have := w.isLt; split_ifs at * <;> omega

lemma mono_uRs (z w : Fin (m + 3)) (h : uRs (m + 1) z ≤ uRs (m + 1) w) :
    uRs m (mergeAt m t ht z) ≤ uRs m (mergeAt m t ht w) := by
  unfold uRs at *; rw [mergeAt_val, mergeAt_val]
  have := z.isLt; have := w.isLt; split_ifs at * <;> omega

end Merge

/-- **Where to merge.** With at least six middle outcomes, positions of the
    critical outcomes as given by the facts leave two adjacent middle
    outcomes t, t + 1 whose merge keeps every safe line safe: v is neither,
    the worst outcome y₃ of r₃ is neither or is t, and the best outcome y₄ of
    s₄ is neither or is t + 1. -/
lemma choose_merge {m v y₃ y₄ : ℕ} (hm : 5 ≤ m) (hv1 : 1 ≤ v) (hv2 : v ≤ m + 1) (h3 : v ≤ y₃)
    (h3' : y₃ ≤ m + 2) (h3v : y₃ ≠ m + 2 → y₃ ≠ v) (h4 : y₄ ≤ v) (h4v : y₄ ≠ 0 → y₄ ≠ v) :
    ∃ t, 1 ≤ t ∧ t + 1 ≤ m + 1 ∧ v ≠ t ∧ v ≠ t + 1 ∧ (y₃ ≠ t ∧ y₃ ≠ t + 1 ∨ y₃ = t) ∧
      (y₄ ≠ t ∧ y₄ ≠ t + 1 ∨ y₄ = t + 1) := by
  by_cases a : 2 ≤ y₄
  · exact ⟨y₄ - 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  by_cases b : y₃ ≤ m
  · exact ⟨y₃, by omega, by omega, by omega, by omega, by omega, by omega⟩
  by_cases c : 4 ≤ v
  · exact ⟨2, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨v + 1, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **The step of the reduction.** A counterexample to the chain with
    k = m + 3 ≥ 8 outcomes gives one with k − 1 outcomes, by merging two
    adjacent middle outcomes. -/
theorem reduce_step {m : ℕ} (hm : 5 ≤ m) {g : A → B → Fin (m + 3)}
    (honto : ∀ x, ∃ r s, g r s = x) (h1a : ¬ ∃ r, ∀ s, g r s = 0)
    (h2c : ¬ ∃ s, ∀ r, g r s = Fin.last (m + 2)) (hfail : ¬ ChainWorks (m + 1) g) :
    ∃ (t : ℕ) (ht : t + 1 ≤ m + 1), 1 ≤ t ∧ ¬ ChainWorks m fun r s => mergeAt m t ht (g r s) := by
  obtain ⟨r0, s0, -⟩ := honto 0
  have : Nonempty A := ⟨r0⟩
  have : Nonempty B := ⟨s0⟩
  simp only [ChainWorks, not_or] at hfail
  obtain ⟨f1, f2, f3, f4⟩ := hfail
  obtain ⟨r₁, S₁⟩ := not_works1.mp f1
  obtain ⟨s₂, S₂⟩ := not_works2.mp f2
  obtain ⟨r₃, S₃⟩ := not_works1.mp f3
  obtain ⟨s₄, S₄⟩ := not_works2.mp f4
  obtain ⟨y₁, Y₁⟩ := exists_rowMax g r₁
  obtain ⟨y₂, Y₂⟩ := exists_colMin g s₂
  obtain ⟨y₃, Y₃⟩ := exists_rowMax g r₃
  obtain ⟨y₄, Y₄⟩ := exists_colMin g s₄
  have hs := saddle S₁ S₂ Y₁ Y₂
  have hv0 := v_ne_top Y₁ h1a
  have hvl := v_ne_bot Y₂ h2c
  obtain ⟨f13, f14⟩ := fact1 S₁ S₂ Y₁ Y₂ Y₃ Y₄
  have f3' := fact3 S₁ S₄ Y₁ Y₄ honto (hs ▸ hvl)
  have f4' := fact4 S₂ S₃ Y₂ Y₃ honto
  -- positions as numbers
  have hv0' : (y₁ : ℕ) ≠ 0 := fun e => hv0 (Fin.ext e)
  have hvl' : (y₁ : ℕ) ≠ m + 2 := fun e => hvl (hs ▸ Fin.ext e)
  have hy₁ := y₁.isLt
  have hy₃ := y₃.isLt
  have h3v : (y₃ : ℕ) ≠ m + 2 → (y₃ : ℕ) ≠ y₁ := fun h e =>
    f4' (fun e' => h (by rw [e']; rfl)) (hs ▸ hv0) ((Fin.ext e).trans hs)
  have h4v : (y₄ : ℕ) ≠ 0 → (y₄ : ℕ) ≠ y₁ := fun h e =>
    f3' (fun e' => h (by rw [e']; rfl)) (Fin.ext e)
  have hs' : (y₂ : ℕ) = y₁ := congrArg Fin.val hs.symm
  rw [Fin.le_def] at f13 f14
  obtain ⟨t, ht1, ht, hvt, hvt1, h3t, h4t⟩ :=
    choose_merge (v := y₁) (y₃ := y₃) (y₄ := y₄) hm (by omega) (by omega) f13 (by omega) h3v f14 h4v
  refine ⟨t, ht, ht1, ?_⟩
  have Y₁' : ∀ s, (g r₁ s : ℕ) ≤ y₁ := fun s => Y₁.2 s
  have Y₂' : ∀ r, (y₂ : ℕ) ≤ g r s₂ := fun r => Y₂.2 r
  have Y₃' : ∀ s, (g r₃ s : ℕ) ≤ y₃ := fun s => Y₃.2 s
  have Y₄' : ∀ r, (y₄ : ℕ) ≤ g r s₄ := fun r => Y₄.2 r
  simp only [ChainWorks, not_or]
  refine ⟨not_works1.mpr ⟨r₁, ?_⟩, not_works2.mpr ⟨s₂, ?_⟩, not_works1.mpr ⟨r₃, ?_⟩,
    not_works2.mpr ⟨s₄, ?_⟩⟩
  · refine safe1_merge (mergeAt m t ht) (mono_uP ht) (mono_uR ht) (uR_inj m) S₁ Y₁.1
      (fun s => Y₁.2 s) fun s h => ?_
    rcases mergeAt_eq ht h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact e
    · omega
    · omega
  · refine safe1_merge (g := transpose g) (mergeAt m t ht) (mono_uR ht) (mono_uP ht) (uP_inj m)
      S₂ Y₂.1 (fun r => ?_) fun r h => ?_
    · show m + 1 + 1 - (g r s₂ : ℕ) ≤ m + 1 + 1 - (y₂ : ℕ)
      have := Y₂' r; omega
    · rcases mergeAt_eq ht h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact e
      · omega
      · omega
  · refine safe1_merge (mergeAt m t ht) (mono_uPs ht ht1) (mono_uR ht) (uR_inj m) S₃ Y₃.1
      (fun s => Y₃.2 s) fun s h => ?_
    rcases mergeAt_eq ht h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact e
    · omega
    · have := Y₃' s; omega
  · refine safe1_merge (g := transpose g) (mergeAt m t ht) (mono_uRs ht) (mono_uP ht) (uP_inj m)
      S₄ Y₄.1 (fun r => ?_) fun r h => ?_
    · show m + 1 + 1 - (g r s₄ : ℕ) ≤ m + 1 + 1 - (y₄ : ℕ)
      have := Y₄' r; omega
    · rcases mergeAt_eq ht h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact e
      · have := Y₄' r; simp only [transpose] at e1; omega
      · omega

/-! ### The reduction -/

/-- **The reduction.** For a class of forms closed under merging two adjacent
    middle outcomes, the chain for at most seven outcomes gives the chain for
    every number of outcomes. -/
theorem reduction (C : (n : ℕ) → (A → B → Fin (n + 2)) → Prop)
    (hC : ∀ m t (ht : t + 1 ≤ m + 1) (g : A → B → Fin (m + 3)), C (m + 1) g →
      C m fun r s => mergeAt m t ht (g r s))
    (base : ∀ n, n ≤ 5 → ∀ g, C n g → ChainHyp g) : ∀ n g, C n g → ChainHyp g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg
    by_cases hn : n ≤ 5
    · exact base n hn g hg
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro honto h1a h2c
    by_contra hfail
    obtain ⟨t, ht, ht1, hnw⟩ := reduce_step (by omega) honto h1a h2c hfail
    apply hnw
    refine ih m (by omega) _ (hC m t ht g hg) (fun w => ?_) (fun ⟨r, hr⟩ => h1a ⟨r, fun s => ?_⟩)
      (fun ⟨s, hs⟩ => h2c ⟨s, fun r => ?_⟩)
    · obtain ⟨z, rfl⟩ := mergeAt_surj ht w
      obtain ⟨r, s, h⟩ := honto z
      exact ⟨r, s, by rw [h]⟩
    · exact (mergeAt_zero ht ht1 _).mp (hr s)
    · exact (mergeAt_last ht _).mp (hs r)

lemma tt_comp {Y Y' : Type} {g : A → B → Y} (hT : TotallyTight.IsTotallyTight g) (f : Y → Y') :
    TotallyTight.IsTotallyTight fun r s => f (g r s) := by
  intro r r₀ s₀ s
  rcases hT r r₀ s₀ s with h | h | h | h
  · exact Or.inl (congrArg f h)
  · exact Or.inr (Or.inl (congrArg f h))
  · exact Or.inr (Or.inr (Or.inl (congrArg f h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg f h)))

lemma tt_transpose {Y : Type} {g : A → B → Y} (hT : TotallyTight.IsTotallyTight g) :
    TotallyTight.IsTotallyTight (transpose g) := by
  intro s s₀ r₀ r
  rcases hT r₀ r s s₀ with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **The reduction for totally tight forms.** -/
theorem reduction_tt
    (base : ∀ n, n ≤ 5 → ∀ g : A → B → Fin (n + 2), TotallyTight.IsTotallyTight g → ChainHyp g) :
    ∀ n (g : A → B → Fin (n + 2)), TotallyTight.IsTotallyTight g → ChainHyp g :=
  reduction (fun _ g => TotallyTight.IsTotallyTight g) (fun _ _ _ _ hg => tt_comp hg _) base

/-- **Proposition 5′ for totally tight forms, from the chain for at most seven
    outcomes.** The hypothesis is what the structure theorem of Boros,
    Gurvich, Makino and Papp and the two exact searches of the note give. The
    conclusion includes the kind of the opponent's order (`KindDiagonal1`). -/
theorem prop5'
    (H : ∀ (A B : Type) (n : ℕ), n ≤ 5 → ∀ g : A → B → Fin (n + 2),
      TotallyTight.IsTotallyTight g → ChainHyp g)
    {X : Type} [Fintype X] [DecidableEq X] {g : A → B → X} (hT : TotallyTight.IsTotallyTight g)
    (three : ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z) (honto : ∀ x, ∃ r s, g r s = x)
    (hnd1 : ¬ ∀ x, ∃ r, ∀ s, g r s = x) (hnd2 : ¬ ∀ x, ∃ s, ∀ r, g r s = x) :
    KindDiagonal1 g ∨ KindDiagonal2 g :=
  theorem_of_chain_kind (fun n e => reduction_tt (H A B) n _ (tt_comp hT e))
    (fun n e => reduction_tt (H B A) n _ (tt_comp (tt_transpose hT) e)) three honto hnd1 hnd2

/-! ### Games of perfect information -/

section Trees

/-- Relabel the leaves of a tree. -/
def relabel {Y Y' : Type} (f : Y → Y') : GameTree.Tree Y → GameTree.Tree Y'
  | .leaf x => .leaf (f x)
  | .node b n ch => .node b n fun i => relabel f (ch i)

/-- Exchange the players of a tree. -/
def swapT {Y : Type} : GameTree.Tree Y → GameTree.Tree Y
  | .leaf x => .leaf x
  | .node b n ch => .node (!b) n fun i => swapT (ch i)

lemma play_relabel {Y Y' : Type} (f : Y → Y') (T : GameTree.Tree Y) :
    ∀ q r s, GameTree.play (relabel f T) q r s = f (GameTree.play T q r s) := by
  induction T with
  | leaf x => intro q r s; rfl
  | node b n ch ih =>
    intro q r s
    cases b
    · exact ih _ _ r s
    · exact ih _ _ r s

lemma play_swap {Y : Type} (T : GameTree.Tree Y) : ∀ q r s, GameTree.play (swapT T) q r s = GameTree.play T q s r := by
  induction T with
  | leaf x => intro q r s; rfl
  | node b n ch ih =>
    intro q r s
    cases b
    · exact ih _ _ r s
    · exact ih _ _ r s

lemma nf_relabel {Y Y' : Type} (f : Y → Y') (T : GameTree.Tree Y) :
    GameTree.nf (relabel f T) = fun r s => f (GameTree.nf T r s) := by
  funext r s; exact play_relabel f T [] r s

lemma nf_swap {Y : Type} (T : GameTree.Tree Y) : GameTree.nf (swapT T) = transpose (GameTree.nf T) := by
  funext s r; exact play_swap T [] s r

/-- **The reduction for games of perfect information.** -/
theorem reduction_tree
    (base : ∀ n, n ≤ 5 → ∀ T : GameTree.Tree (Fin (n + 2)), ChainHyp (GameTree.nf T)) :
    ∀ n (T : GameTree.Tree (Fin (n + 2))), ChainHyp (GameTree.nf T) := by
  intro n T
  refine reduction (fun _ g => ∃ T, g = GameTree.nf T) (fun m t ht g ⟨T, hT⟩ => ⟨relabel (mergeAt m t ht) T, ?_⟩)
    (fun n hn g ⟨T, hT⟩ => hT ▸ base n hn T) n _ ⟨T, rfl⟩
  rw [nf_relabel, hT]

/-- **Proposition 5′ for games of perfect information, from the chain for at
    most seven outcomes.** The hypothesis is what the exact search over game
    trees of the note gives; no structure theorem enters. -/
theorem prop5'_tree
    (H : ∀ n, n ≤ 5 → ∀ T : GameTree.Tree (Fin (n + 2)), ChainHyp (GameTree.nf T))
    {X : Type} [Fintype X] [DecidableEq X] (T : GameTree.Tree X)
    (three : ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z) (honto : ∀ x, ∃ r s, GameTree.nf T r s = x)
    (hnd1 : ¬ ∀ x, ∃ r, ∀ s, GameTree.nf T r s = x) (hnd2 : ¬ ∀ x, ∃ s, ∀ r, GameTree.nf T r s = x) :
    KindDiagonal1 (GameTree.nf T) ∨ KindDiagonal2 (GameTree.nf T) := by
  refine theorem_of_chain_kind (fun n e => ?_) (fun n e => ?_) three honto hnd1 hnd2
  · have := reduction_tree H n (relabel e T)
    rwa [nf_relabel] at this
  · have := reduction_tree H n (relabel e (swapT T))
    rwa [nf_relabel, nf_swap] at this

end Trees

end ChainReduction
