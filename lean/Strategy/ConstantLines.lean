/-
  Constant lines: *The rational diagonal on totally tight game forms*
  (`notes/strategy/rational-diagonal-totally-tight.md`), Sections 7 and 8.

  Setting as in `TwoPlayer.lean`: player 1 chooses rows, strict preferences are injective utilities,
  `Chain.Works1 g u v` says that player 1 works with the order u against the order v of player 2,
  and `Chain.Works2 g u v` the same of player 2. `addRow g x` is g with a new row that is constant x;
  a new column is the same on the transpose. The outcomes of X are the ones that count as present.

  * `survives1`, `survives2`: **Survival** (Section 8). A working configuration of player 1 whose top
    occurs and is not x survives the row x. A working configuration of player 2 survives if x is
    among the two lowest outcomes of the opponent's order u.
  * `base_A`, `base_B`: **the base cases**. With at most two outcomes before and x new, or with player 2
    a dictator before, player 1 works with the reverse after the row x.
  * `chain_tops`: the chain lemma for three outcomes with the tops: if player 1 does not force a and
    player 2 does not force c, some player works, with a on top for player 1 and c on top for
    player 2.
  * `position`, `absorbed`: **the position lemma for three outcomes**. If the form is non-dictatorial
    before and after the row x, some player works with an order u of player 1 whose top is not x.
    So some configuration works before and after the row.
  * `recomb_reduced`, `recomb_tree_reduced`: removing repeated lines keeps (R), so games of perfect
    information have it in the normal form without repeated lines as well.

  Fact 2 of the reduction in Section 7 is `TotallyTight.F3`, which holds for any number of outcomes.
  Open in the note: the position lemma for four and more outcomes.
-/
module

public import Mathlib
public import Strategy.Chain
public import Strategy.GameTree

@[expose] public section

namespace ConstantLines

open NonTight TwoPlayer ThreeOutcomes TotallyTight Chain

variable {A B X : Type}

/-- g with a new row that is constant x. -/
def addRow (g : A → B → X) (x : X) : Option A → B → X
  | none, _ => x
  | some a, b => g a b

/-- t is the top of the order u. -/
def Top (u : X → ℕ) (t : X) : Prop := ∀ x, x ≠ t → u x < u t

/-! ### Survival -/

/-- A working configuration of player 1 survives a constant row x if its top occurs and is not x. -/
theorem survives1 {g : A → B → X} {u v : X → ℕ} {x t : X} (h : Works1 g u v) (ht : Top u t)
    (hx : x ≠ t) (hocc : ∃ a b, g a b = t) : Works1 (addRow g x) u v := by
  rintro (_ | a)
  · obtain ⟨a, b, hab⟩ := hocc
    refine ⟨b, fun _ => Nat.le_refl _, fun hb => ?_⟩
    have := hb (some a)
    simp only [addRow, hab] at this
    exact absurd (ht x hx) (Nat.not_lt.2 this)
  · obtain ⟨b, h1, h2⟩ := h a
    exact ⟨b, h1, fun hb => h2 fun a' => hb (some a')⟩

/-- The other direction: player 1 works after the row only if x is not the top. -/
theorem survives1_only {g : A → B → X} {u v : X → ℕ} {x : X} (h : Works1 (addRow g x) u v) :
    ¬Top u x := by
  intro ht
  obtain ⟨b, -, hb⟩ := h none
  refine hb fun a' => ?_
  by_cases he : addRow g x a' b = x
  · rw [he]; exact Nat.le_refl _
  · exact (ht _ he).le

/-- A working configuration of player 2 survives a constant row x if x is among the two lowest
    outcomes of the opponent's order u. -/
theorem survives2 {g : A → B → X} {u v : X → ℕ} {x c : X} (hk : Rev v u ∨ Rot v u) (hc : Top v c)
    (h : Works2 g u v) (hx : ∀ y, u y < u x → ∀ z, z ≠ y → u y < u z) :
    Works2 (addRow g x) u v := by
  intro b
  obtain ⟨a, h1, h2⟩ := h b
  refine ⟨some a, ?_, fun hb => h2 hb⟩
  rintro (_ | a')
  · -- otherwise the favourite is the lowest outcome of u, which is player 2's top
    by_contra hlt
    have hlow := hx _ (Nat.not_le.1 hlt)
    have hyc : g a b = c := by
      by_contra hne
      exact Nat.lt_asymm (hlow c fun h => hne h.symm) (top_is_bottom hk hc _ hne)
    refine h2 fun b' => ?_
    by_cases he : g a b' = c
    · rw [he, hyc]
    · rw [hyc]; exact (hc _ he).le
  · exact h1 a'

/-! ### The base cases -/

/-- **(A)** The form has the two outcomes t and w, player 1 does not force t, and x is new. With the
    order (t, x, w) against its reverse player 1 works after the row x. -/
theorem base_A {g : A → B → X} {u v : X → ℕ} {t w x : X} (hg : ∀ a b, g a b = t ∨ g a b = w)
    (hocc : ∃ a b, g a b = t) (hnf : ¬∃ a, ∀ b, g a b = t) (h1 : u w < u x) (h2 : u x < u t)
    (hr : Rev u v) : Works1 (addRow g x) u v := by
  rintro (_ | a)
  · obtain ⟨a, b, hab⟩ := hocc
    refine ⟨b, fun _ => Nat.le_refl _, fun hb => ?_⟩
    have := hb (some a)
    simp only [addRow, hab] at this
    omega
  · obtain ⟨b, hb⟩ : ∃ b, g a b = w := by
      by_contra hno
      push Not at hno
      exact hnf ⟨a, fun b => (hg a b).resolve_right (hno b)⟩
    have h3 : v t < v w := (hr w t).1 (by omega)
    refine ⟨b, fun b' => ?_, fun hb' => ?_⟩
    · simp only [addRow, hb]
      rcases hg a b' with e | e <;> rw [e]
      exact h3.le
    · have := hb' none
      simp only [addRow, hb] at this
      omega

/-- **(B)** Player 2 forces the top t and the bottom w of an order that has x strictly between them.
    Then player 1 works with this order against its reverse after the row x. -/
theorem base_B {g : A → B → X} {u v : X → ℕ} {t w x : X} (ht : ∃ b, ∀ a, g a b = t)
    (hw : ∃ b, ∀ a, g a b = w) (hne : Nonempty A) (hlow : ∀ y, y ≠ w → u w < u y)
    (h1 : x ≠ w) (h2 : u x < u t) (hr : Rev u v) : Works1 (addRow g x) u v := by
  rintro (_ | a)
  · obtain ⟨b, hb⟩ := ht
    obtain ⟨a⟩ := hne
    refine ⟨b, fun _ => Nat.le_refl _, fun hb' => ?_⟩
    have := hb' (some a)
    simp only [addRow, hb] at this
    omega
  · obtain ⟨b, hb⟩ := hw
    refine ⟨b, fun b' => ?_, fun hb' => ?_⟩
    · simp only [addRow, hb]
      by_cases e : g a b' = w
      · rw [e]
      · exact ((hr w _).1 (hlow _ e)).le
    · have := hb' none
      simp only [addRow, hb] at this
      exact absurd (hlow x h1) (Nat.not_lt.2 this)

/-! ### Three outcomes -/

section Three

variable [DecidableEq X]

lemma ord3_top {p q z : X} (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hcov : ∀ t, t = p ∨ t = q ∨ t = z) : Top (ord3 p q z) p := by
  intro x hx
  rcases ord3_cases hpq hpz hqz hcov x with ⟨e, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
  · exact absurd e hx
  · rw [hv, (ord3_val hpq hpz hqz).1]; omega
  · rw [hv, (ord3_val hpq hpz hqz).1]; omega

/-- Some player works, with the top a for player 1 and the top c for player 2. -/
def TopsWork (g : A → B → X) (a c : X) : Prop :=
  ∃ u v : X → ℕ, Injective u ∧ Injective v ∧ Top u a ∧ Top v c ∧
    (((Rev u v ∨ Rot u v) ∧ Works1 g u v) ∨ ((Rev v u ∨ Rot v u) ∧ Works2 g u v))

omit [DecidableEq X] in
lemma topsWork_transpose {g : A → B → X} {a c : X} (h : TopsWork (transpose g) a c) :
    TopsWork g c a := by
  obtain ⟨u, v, hu, hv, h1, h2, h | h⟩ := h
  · exact ⟨v, u, hv, hu, h2, h1, Or.inr h⟩
  · exact ⟨v, u, hv, hu, h2, h1, Or.inl h⟩

/-- **The chain lemma with the tops.** -/
theorem chain_tops {g : A → B → X} (hR : Recomb g) {a c e : X} (hac : a ≠ c) (hae : a ≠ e)
    (hce : c ≠ e) (hcov : ∀ x, x = a ∨ x = c ∨ x = e) (ha : ∃ r s, g r s = a)
    (hc : ∃ r s, g r s = c) (h1a : ¬ ∃ r, ∀ s, g r s = a) (h2c : ¬ ∃ s, ∀ r, g r s = c) :
    TopsWork g a c := by
  have cov1 : ∀ x, x = a ∨ x = e ∨ x = c := fun x => by
    rcases hcov x with h | h | h <;> tauto
  have cov3 : ∀ x, x = c ∨ x = a ∨ x = e := fun x => by
    rcases hcov x with h | h | h <;> tauto
  have cov4 : ∀ x, x = c ∨ x = e ∨ x = a := fun x => by
    rcases hcov x with h | h | h <;> tauto
  by_cases h1 : ∀ r, (∀ s, g r s = a ∨ g r s = e) → (∃ s, g r s = e) →
      ∃ s, g r s = e ∧ ∃ r', g r' s = a
  · exact ⟨ord3 a e c, ord3 c e a, ord3_inj hae hac hce.symm cov1,
      ord3_inj hce hac.symm hae.symm cov4, ord3_top hae hac hce.symm cov1,
      ord3_top hce hac.symm hae.symm cov4, Or.inl ⟨Or.inl (ord3_rev hae hac hce.symm cov1),
        works_rev_at hae hac hce.symm cov1 h2c h1a h1⟩⟩
  have f2 := (F2 hac.symm hae ha).resolve_left h1
  by_cases h2 : ∀ s, (∃ r, g r s = a) → ∃ r, g r s = a ∧ ∃ s', g r s' = c
  · exact ⟨ord3 a e c, ord3 c a e, ord3_inj hae hac hce.symm cov1,
      ord3_inj hac.symm hce hae cov3, ord3_top hae hac hce.symm cov1,
      ord3_top hac.symm hce hae cov3, Or.inr ⟨Or.inr (ord3_rot hac.symm hce hae cov3),
        works_rot_at hac hae hce hcov h2c h2 f2⟩⟩
  have f3 := (F3 hR (v := a) (w := c)).resolve_right h2
  by_cases h3 : ∀ r, (∀ s, g r s = a ∨ g r s = e) → (∃ s, g r s = e) →
      ∃ s, g r s = e ∧ ∃ r', g r' s ≠ e
  · exact ⟨ord3 a c e, ord3 c e a, ord3_inj hac hae hce hcov,
      ord3_inj hce hac.symm hae.symm cov4, ord3_top hac hae hce hcov,
      ord3_top hce hac.symm hae.symm cov4, Or.inl ⟨Or.inr (ord3_rot hac hae hce hcov),
        works_rot_at (g := transpose g) hac.symm hce hae cov3 h1a f3 h3⟩⟩
  obtain ⟨r0, s0, h0⟩ := hc
  have f4 := (F2 (g := transpose g) hac hce ⟨s0, r0, h0⟩).resolve_right h3
  exact ⟨ord3 a e c, ord3 c e a, ord3_inj hae hac hce.symm cov1,
    ord3_inj hce hac.symm hae.symm cov4, ord3_top hae hac hce.symm cov1,
    ord3_top hce hac.symm hae.symm cov4, Or.inr ⟨Or.inl (ord3_rev hce hac.symm hae.symm cov4),
      works_rev_at (g := transpose g) hce hac.symm hae.symm cov4 h1a h2c f4⟩⟩

/-- **The position lemma for three outcomes**, for a row x of player 1. Player 2 is no dictator before
    the row, and player 1 is none after it. -/
theorem position {g : A → B → X} (hR : Recomb g) {a b x : X} (hab : a ≠ b) (hax : a ≠ x)
    (hbx : b ≠ x) (hcov : ∀ y, y = a ∨ y = b ∨ y = x) (honto : ∀ y, ∃ r s, g r s = y)
    (hnd1 : ¬ ∀ y, ∃ r, ∀ s, addRow g x r s = y) (hnd2 : ¬ ∀ y, ∃ s, ∀ r, g r s = y) :
    ∃ t c, t ≠ x ∧ TopsWork g t c := by
  -- an outcome other than x that player 1 does not force
  obtain ⟨t, o, htx, hto, hox, hc, h1t⟩ : ∃ t o, t ≠ x ∧ t ≠ o ∧ o ≠ x ∧
      (∀ y, y = t ∨ y = o ∨ y = x) ∧ ¬∃ r, ∀ s, g r s = t := by
    by_contra hno
    push Not at hno
    obtain ⟨ra, ha⟩ := hno a b hax hab hbx hcov
    obtain ⟨rb, hb⟩ := hno b a hbx hab.symm hax fun y => by rcases hcov y with h | h | h <;> tauto
    refine hnd1 fun y => ?_
    rcases hcov y with rfl | rfl | rfl
    · exact ⟨some ra, ha⟩
    · exact ⟨some rb, hb⟩
    · exact ⟨none, fun _ => rfl⟩
  have hc' : ∀ y, y = t ∨ y = x ∨ y = o := fun y => by rcases hc y with h | h | h <;> tauto
  by_cases h2o : ∃ s, ∀ r, g r s = o
  · by_cases h2x : ∃ s, ∀ r, g r s = x
    · -- player 2 forces both others, so player 1 forces nothing and player 2 not t
      have h2t : ¬∃ s, ∀ r, g r s = t := fun h => hnd2 fun y => by
        rcases hc y with rfl | rfl | rfl <;> assumption
      have h1o : ¬∃ r, ∀ s, g r s = o := by
        rintro ⟨r, hr⟩
        obtain ⟨s, hs⟩ := h2x
        exact hox ((hr s).symm.trans (hs r))
      obtain ⟨r0, s0, e0⟩ := honto t
      obtain ⟨r1, s1, e1⟩ := honto o
      exact ⟨o, t, hox, topsWork_transpose (chain_tops (recomb_transpose hR) hto htx hox hc
        ⟨s0, r0, e0⟩ ⟨s1, r1, e1⟩ h2t h1o)⟩
    · exact ⟨t, x, htx, chain_tops hR htx hto hox.symm hc' (honto t) (honto x) h1t h2x⟩
  · exact ⟨t, o, htx, chain_tops hR hto htx hox hc (honto t) (honto o) h1t h2o⟩

/-- So some configuration works before and after the row x. -/
theorem absorbed {g : A → B → X} (hR : Recomb g) {a b x : X} (hab : a ≠ b) (hax : a ≠ x)
    (hbx : b ≠ x) (hcov : ∀ y, y = a ∨ y = b ∨ y = x) (honto : ∀ y, ∃ r s, g r s = y)
    (hnd1 : ¬ ∀ y, ∃ r, ∀ s, addRow g x r s = y) (hnd2 : ¬ ∀ y, ∃ s, ∀ r, g r s = y) :
    ∃ u v : X → ℕ, Injective u ∧ Injective v ∧
      (((Rev u v ∨ Rot u v) ∧ Works1 g u v ∧ Works1 (addRow g x) u v) ∨
        ((Rev v u ∨ Rot v u) ∧ Works2 g u v ∧ Works2 (addRow g x) u v)) := by
  obtain ⟨t, c, htx, u, v, hu, hv, h1, h2, ⟨hk, h⟩ | ⟨hk, h⟩⟩ :=
    position hR hab hax hbx hcov honto hnd1 hnd2
  · exact ⟨u, v, hu, hv, Or.inl ⟨hk, h, survives1 h h1 htx.symm (honto t)⟩⟩
  · refine ⟨u, v, hu, hv, Or.inr ⟨hk, h, survives2 hk h2 h fun y hy z hz => ?_⟩⟩
    -- y lies below x, which is not the top, so it is the lowest of the three
    have h3 := h1 x htx.symm
    have hyx : y ≠ x := fun h => by subst h; exact Nat.lt_irrefl _ hy
    have hyt : y ≠ t := fun h => by subst h; exact Nat.lt_asymm hy h3
    have hz' : z = t ∨ z = x := by
      rcases hcov t with rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl <;>
        rcases hcov z with rfl | rfl | rfl <;> tauto
    rcases hz' with rfl | rfl
    · exact hy.trans h3
    · exact hy

end Three

/-! ### Repeated lines -/

/-- Removing repeated lines keeps (R): the rows i and the columns j are kept, and every line is equal
    to one that is kept. -/
theorem recomb_reduced {A' B' : Type} {g : A → B → X} (h : Recomb g) (i : A' → A) (j : B' → B)
    (hi : ∀ r, ∃ r', ∀ s, g (i r') s = g r s) (hj : ∀ s, ∃ s', ∀ r, g r (j s') = g r s) :
    Recomb fun r s => g (i r) (j s) := by
  intro r s₀ r₀ s
  rcases h (i r) (j s₀) (i r₀) (j s) with ⟨r', h1, h2⟩ | ⟨s', h1, h2⟩
  · obtain ⟨q, hq⟩ := hi r'
    exact Or.inl ⟨q, (hq _).trans h1, (hq _).trans h2⟩
  · obtain ⟨q, hq⟩ := hj s'
    exact Or.inr ⟨q, (hq _).trans h1, (hq _).trans h2⟩

/-- Games of perfect information have (R) also without their repeated lines. -/
theorem recomb_tree_reduced {A' B' : Type} (T : GameTree.Tree X) (i : A' → _) (j : B' → _)
    (hi : ∀ r, ∃ r', ∀ s, GameTree.nf T (i r') s = GameTree.nf T r s)
    (hj : ∀ s, ∃ s', ∀ r, GameTree.nf T r (j s') = GameTree.nf T r s) :
    Recomb fun r s => GameTree.nf T (i r) (j s) :=
  recomb_reduced (GameTree.recomb T) i j hi hj

end ConstantLines
