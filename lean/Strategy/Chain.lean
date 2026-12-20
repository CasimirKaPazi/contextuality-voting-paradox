/-
  The chain conjecture of *The rational diagonal on totally tight game forms*
  (`notes/strategy/rational-diagonal-totally-tight.md`, Section 7), stated for any
  number of outcomes, and the step from it to the theorem of Section 1.

  Setting as in `NonTight.lean` and `TwoPlayer.lean`: rows are player 1's
  strategies, columns player 2's, and strict preferences are injective
  utilities in ℕ. An order P of k = n + 2 outcomes is a bijection to the
  positions `Fin (n + 2)`, as in the note's renaming P = (0, 1, …, k − 1):
  position 0 is the top a, `Fin.last (n + 1)` the bottom c, the others are
  the middle outcomes. On positions the four orders of the chain are
  * `uP`: P, smaller positions better;
  * `uR`: rev P;
  * `uPs`: P*, the top kept and the rest reversed: 0, then larger positions;
  * `uRs`: (rev P)*: the bottom on top, then smaller positions.

  * `Works1 g u v`: player 1, with utility u against player 2's v, works:
    every row is refuted by some best reply of player 2. `Works2` is the same
    for player 2. They are the bodies of `RationalDiagonal1` and
    `RationalDiagonal2`.
  * `ChainWorks n g`: on a form with outcomes in positions, one of
      (1, P, rev P), (2, rev P, P), (1, P*, rev P), (2, (rev P)*, P)
    works, each written as (tested player, its order, the opponent's order).
  * `ChainHyp g`: the chain for the identity order, with player 1 as i: if
    every outcome occurs, player 1 does not force the top and player 2 does
    not force the bottom, the chain works. `ChainFor g`: the same for every
    order of the outcomes of g (`ChainHyp` of g read in positions).
  * `theorem_of_chain`: the theorem of Section 1 from the chain, for any
    finite set of at least three outcomes: if the chain holds for g and for
    its transpose (player 2 as i), every non-dictatorial form in which all
    outcomes occur admits a rational diagonal for some player, under a
    configuration of the chain. The proof is the note's, as for three
    outcomes (`TotallyTight.three_outcomes`).
    `theorem_of_chain_kind` includes the kind of the opponent's order
    (`TwoPlayer.KindDiagonal1`): the reverse, or the top moved to the bottom.
  * `two_outcomes`: the hypothesis of three outcomes is needed. The stopping
    game `stop2` (player 1 stops with y or passes, player 2 then chooses x
    or y) is totally tight and non-dictatorial, and neither player has a
    rational diagonal.

  With three outcomes the chain is `TotallyTight.chain_kind`, whose
  configurations are those listed here for P = (a, e, c). The reduction of
  the chain to at most seven outcomes is in `ChainReduction.lean`.
-/

module

public import Mathlib
public import Strategy.TwoPlayer
public import Strategy.TotallyTight

@[expose] public section

namespace Chain

open NonTight TwoPlayer

variable {A B X : Type}

/-! ### The four orders on positions -/

/-- P: smaller positions are better. -/
def uP (n : ℕ) (z : Fin (n + 2)) : ℕ := n + 1 - z.val

/-- rev P: larger positions are better. -/
def uR (n : ℕ) (z : Fin (n + 2)) : ℕ := z.val

/-- P*: the top, then larger positions. -/
def uPs (n : ℕ) (z : Fin (n + 2)) : ℕ := if z.val = 0 then n + 2 else z.val

/-- (rev P)*: the bottom, then smaller positions. -/
def uRs (n : ℕ) (z : Fin (n + 2)) : ℕ := if z.val = n + 1 then n + 2 else n + 1 - z.val

lemma uP_inj (n : ℕ) : Injective (uP n) := fun x y h => by
  unfold uP at h; have := x.isLt; have := y.isLt; exact Fin.ext (by omega)

lemma uR_inj (n : ℕ) : Injective (uR n) := fun _ _ h => Fin.ext h

lemma uPs_inj (n : ℕ) : Injective (uPs n) := fun x y h => by
  unfold uPs at h; have := x.isLt; have := y.isLt; exact Fin.ext (by split_ifs at h <;> omega)

lemma uRs_inj (n : ℕ) : Injective (uRs n) := fun x y h => by
  unfold uRs at h; have := x.isLt; have := y.isLt; exact Fin.ext (by split_ifs at h <;> omega)

lemma inj_comp {u : Fin (n + 2) → ℕ} (hu : Injective u) (e : X ≃ Fin (n + 2)) :
    Injective fun x => u (e x) := fun _ _ h => e.injective (hu _ _ h)

/-! ### Configurations -/

/-- Player 1 works under (u, v): every row is refuted. -/
def Works1 {Y : Type} (g : A → B → Y) (u v : Y → ℕ) : Prop := ∀ r, ∃ s, BR2 g v r s ∧ ¬ BR1 g u r s

/-- Player 2 works under (u, v): every column is refuted. -/
def Works2 {Y : Type} (g : A → B → Y) (u v : Y → ℕ) : Prop := ∀ s, ∃ r, BR1 g u r s ∧ ¬ BR2 g v r s

/-- The four configurations of the chain, on positions. -/
def ChainWorks (n : ℕ) (g : A → B → Fin (n + 2)) : Prop :=
  Works1 g (uP n) (uR n) ∨ Works2 g (uP n) (uR n) ∨
    Works1 g (uPs n) (uR n) ∨ Works2 g (uP n) (uRs n)

/-- The chain for the order of the positions, with player 1 as i. -/
def ChainHyp {n : ℕ} (g : A → B → Fin (n + 2)) : Prop :=
  (∀ x, ∃ r s, g r s = x) → (¬ ∃ r, ∀ s, g r s = 0) → (¬ ∃ s, ∀ r, g r s = Fin.last (n + 1)) →
    ChainWorks n g

/-- **The chain conjecture** for g, with player 1 as i: for every order of the
    outcomes, given as positions. -/
def ChainFor (g : A → B → X) : Prop :=
  ∀ (n : ℕ) (e : X ≃ Fin (n + 2)), ChainHyp fun r s => e (g r s)

/-! ### The theorem from the chain -/

/-- An order with a given top and bottom. -/
lemma exists_order [Fintype X] [DecidableEq X] {n : ℕ} (hcard : Fintype.card X = n + 2) {a c : X}
    (hac : a ≠ c) : ∃ e : X ≃ Fin (n + 2), e a = 0 ∧ e c = Fin.last (n + 1) := by
  let e0 : X ≃ Fin (n + 2) := (Fintype.equivFin X).trans (finCongr hcard)
  let e1 : X ≃ Fin (n + 2) := e0.trans (Equiv.swap (e0 a) 0)
  have h1a : e1 a = 0 := by simp [e1]
  have h1c : e1 c ≠ 0 := fun h => hac (e1.injective (h1a.trans h.symm))
  have hl : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h => by
    have := congrArg Fin.val h; simp at this
  refine ⟨e1.trans (Equiv.swap (e1 c) (Fin.last (n + 1))), ?_, by simp⟩
  simp only [Equiv.trans_apply, h1a]
  exact Equiv.swap_apply_of_ne_of_ne h1c.symm hl

/-- rev P is the reverse of P, and P of rev P. -/
lemma rev_P {n : ℕ} (e : X ≃ Fin (n + 2)) : Rev (fun x => uP n (e x)) fun x => uR n (e x) := by
  intro x y
  have := (e x).isLt; have := (e y).isLt
  simp only [uP, uR]; omega

lemma rev_R {n : ℕ} (e : X ≃ Fin (n + 2)) : Rev (fun x => uR n (e x)) fun x => uP n (e x) := by
  intro x y
  have := (e x).isLt; have := (e y).isLt
  simp only [uP, uR]; omega

/-- rev P is P* with its top moved to the bottom. -/
lemma rot_Ps {n : ℕ} (e : X ≃ Fin (n + 2)) : Rot (fun x => uPs n (e x)) fun x => uR n (e x) := by
  have h0 : ∀ x, x ≠ e.symm 0 → (e x).val ≠ 0 := fun x hx h =>
    hx (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
  have ht : (e (e.symm 0)).val = 0 := by simp
  refine ⟨e.symm 0, fun x hx => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · have := h0 x hx; have := (e x).isLt
    simp only [uPs, ht]; split_ifs <;> omega
  · have := h0 x hx
    simp only [uR, ht]; omega
  · have := h0 x hx; have := h0 y hy
    simp only [uPs, uR]; split_ifs <;> omega

/-- P is (rev P)* with its top moved to the bottom. -/
lemma rot_Rs {n : ℕ} (e : X ≃ Fin (n + 2)) : Rot (fun x => uRs n (e x)) fun x => uP n (e x) := by
  have h0 : ∀ x, x ≠ e.symm (Fin.last (n + 1)) → (e x).val ≠ n + 1 := fun x hx h =>
    hx (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
  have ht : (e (e.symm (Fin.last (n + 1)))).val = n + 1 := by simp
  refine ⟨e.symm (Fin.last (n + 1)), fun x hx => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · have := h0 x hx; have := (e x).isLt
    simp only [uRs, ht]; split_ifs <;> omega
  · have := h0 x hx; have := (e x).isLt
    simp only [uP, ht]; omega
  · have := h0 x hx; have := h0 y hy; have := (e x).isLt; have := (e y).isLt
    simp only [uRs, uP]; split_ifs <;> omega

/-- **The theorem of Section 1, from the chain.** With finitely many outcomes,
    at least three, all occurring, if the chain holds for g with either
    player as i, a non-dictatorial form admits a rational diagonal for some
    player, at which the opponent's order is the reverse of that player's, or
    that player's with the top moved to the bottom. -/
theorem theorem_of_chain_kind [Fintype X] [DecidableEq X] {g : A → B → X}
    (h1 : ChainFor g) (h2 : ChainFor (transpose g))
    (three : ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z) (honto : ∀ x, ∃ r s, g r s = x)
    (hnd1 : ¬ ∀ x, ∃ r, ∀ s, g r s = x) (hnd2 : ¬ ∀ x, ∃ s, ∀ r, g r s = x) :
    KindDiagonal1 g ∨ KindDiagonal2 g := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := three
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card X = n + 2 := by
    have : 2 < Fintype.card X := by
      have : ({x, y, z} : Finset X).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
      have := Finset.card_le_univ ({x, y, z} : Finset X)
      omega
    exact ⟨Fintype.card X - 2, by omega⟩
  have honto' : ∀ (e : X ≃ Fin (n + 2)) (w : Fin (n + 2)), ∃ r s, e (g r s) = w := fun e w => by
    obtain ⟨r, s, h⟩ := honto (e.symm w)
    exact ⟨r, s, by rw [h, Equiv.apply_symm_apply]⟩
  have honto'' : ∀ (e : X ≃ Fin (n + 2)) (w : Fin (n + 2)), ∃ s r, e (g r s) = w := fun e w => by
    obtain ⟨r, s, h⟩ := honto' e w
    exact ⟨s, r, h⟩
  push Not at hnd1 hnd2
  obtain ⟨a, ha⟩ := hnd1
  have h1a : ¬ ∃ r, ∀ s, g r s = a := by push Not; exact ha
  by_cases hc : ∃ c, c ≠ a ∧ ¬ ∃ s, ∀ r, g r s = c
  · -- player 1 as i, with top a and bottom c
    obtain ⟨c, hca, h2c⟩ := hc
    obtain ⟨e, hea, hec⟩ := exists_order hn hca.symm
    have hw := h1 n e (honto' e)
      (fun ⟨r, hr⟩ => h1a ⟨r, fun s => e.injective ((hr s).trans hea.symm)⟩)
      (fun ⟨s, hs⟩ => h2c ⟨s, fun r => e.injective ((hs r).trans hec.symm)⟩)
    rcases hw with h | h | h | h
    · exact Or.inl ⟨_, _, (inj_comp (uP_inj n) e), (inj_comp (uR_inj n) e), Or.inl (rev_P e), h⟩
    · exact Or.inr ⟨_, _, (inj_comp (uP_inj n) e), (inj_comp (uR_inj n) e), Or.inl (rev_R e), h⟩
    · exact Or.inl ⟨_, _, (inj_comp (uPs_inj n) e), (inj_comp (uR_inj n) e), Or.inr (rot_Ps e), h⟩
    · exact Or.inr ⟨_, _, (inj_comp (uP_inj n) e), (inj_comp (uRs_inj n) e), Or.inr (rot_Rs e), h⟩
  · -- player 2 forces every outcome but a; then player 1 forces nothing
    push Not at hc
    obtain ⟨a', ha'⟩ := hnd2
    have h2a : ¬ ∃ s, ∀ r, g r s = a' := by push Not; exact ha'
    have ha'a : a' = a := by
      by_contra hne
      exact h2a (hc a' hne)
    subst ha'a
    obtain ⟨u, w, hua, hwa, huw⟩ : ∃ u w, u ≠ a' ∧ w ≠ a' ∧ u ≠ w := by
      by_cases hx : x = a'
      · exact ⟨y, z, fun h => hxy (hx.trans h.symm), fun h => hxz (hx.trans h.symm), hyz⟩
      by_cases hy : y = a'
      · exact ⟨x, z, hx, fun h => hyz (hy.trans h.symm), hxz⟩
      · exact ⟨x, y, hx, hy, hxy⟩
    obtain ⟨su, hsu⟩ := hc u hua
    obtain ⟨sw, hsw⟩ := hc w hwa
    have h1u : ¬ ∃ r, ∀ s, g r s = u := by
      rintro ⟨r, hr⟩
      exact huw ((hr sw).symm.trans (hsw r))
    -- player 2 as i, with top a and bottom u
    obtain ⟨e, hea, heu⟩ := exists_order hn hua.symm
    have hw := h2 n e (honto'' e)
      (fun ⟨s, hs⟩ => h2a ⟨s, fun r => e.injective ((hs r).trans hea.symm)⟩)
      (fun ⟨r, hr⟩ => h1u ⟨r, fun s => e.injective ((hr s).trans heu.symm)⟩)
    rcases hw with h | h | h | h
    · exact Or.inr ⟨_, _, (inj_comp (uR_inj n) e), (inj_comp (uP_inj n) e), Or.inl (rev_P e), h⟩
    · exact Or.inl ⟨_, _, (inj_comp (uR_inj n) e), (inj_comp (uP_inj n) e), Or.inl (rev_R e), h⟩
    · exact Or.inr ⟨_, _, (inj_comp (uR_inj n) e), (inj_comp (uPs_inj n) e), Or.inr (rot_Ps e), h⟩
    · exact Or.inl ⟨_, _, (inj_comp (uRs_inj n) e), (inj_comp (uP_inj n) e), Or.inr (rot_Rs e), h⟩

/-- The same without the kind of the opponent's order. -/
theorem theorem_of_chain [Fintype X] [DecidableEq X] {g : A → B → X}
    (h1 : ChainFor g) (h2 : ChainFor (transpose g))
    (three : ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z) (honto : ∀ x, ∃ r s, g r s = x)
    (hnd1 : ¬ ∀ x, ∃ r, ∀ s, g r s = x) (hnd2 : ¬ ∀ x, ∃ s, ∀ r, g r s = x) :
    RationalDiagonal1 g ∨ RationalDiagonal2 g :=
  (theorem_of_chain_kind h1 h2 three honto hnd1 hnd2).imp KindDiagonal1.rd KindDiagonal2.rd

/-! ### Two outcomes are not enough -/

/-- The stopping game in which player 1 stops with y or passes, and player 2
    then chooses x or y; x = `true`, y = `false`. -/
def stop2 : Bool → Bool → Bool := fun r s => r && s

lemma stop2_transpose : transpose stop2 = stop2 := by
  funext s r
  simp [transpose, stop2, Bool.and_comm]

lemma not_rd1_stop2 : ¬ RationalDiagonal1 stop2 := by
  rintro ⟨u, v, hu, -, h⟩
  have hne : u true ≠ u false := fun e => absurd (hu _ _ e) (by decide)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- y is better for player 1: the row that stops is always a best reply
    obtain ⟨b, -, hb⟩ := h false
    apply hb
    intro a'
    cases a' <;> cases b <;> simp [stop2]
    omega
  · -- x is better: the row that passes is always a best reply
    obtain ⟨b, -, hb⟩ := h true
    apply hb
    intro a'
    cases a' <;> cases b <;> simp [stop2]
    omega

/-- **With two outcomes the theorem fails.** The stopping game `stop2` is
    totally tight and non-dictatorial, and neither player has a rational
    diagonal. -/
theorem two_outcomes :
    TotallyTight.IsTotallyTight stop2 ∧ (¬ ∀ x, ∃ r, ∀ s, stop2 r s = x) ∧
      (¬ ∀ x, ∃ s, ∀ r, stop2 r s = x) ∧
      ¬ RationalDiagonal1 stop2 ∧ ¬ RationalDiagonal2 stop2 := by
  refine ⟨by unfold TotallyTight.IsTotallyTight stop2; decide, fun h => ?_, fun h => ?_,
    not_rd1_stop2, ?_⟩
  · obtain ⟨r, hr⟩ := h true
    have := hr false
    cases r <;> simp [stop2] at this
  · obtain ⟨s, hs⟩ := h true
    have := hs false
    cases s <;> simp [stop2] at this
  · rw [rd2_iff, stop2_transpose]
    exact not_rd1_stop2

end Chain
