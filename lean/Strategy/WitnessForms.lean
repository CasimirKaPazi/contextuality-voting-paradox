/-
  A check that does not depend on the size: *A tight form without a rational diagonal*
  (`notes/strategy/tight-form-without-rational-diagonal.md`, Section 5b), in the frame of `TwoPlayer.lean`.

  A list of configurations is given by preferences (u p, v p) for player 1, p in a finite set P, and
  (u' q, v' q) for player 2, q in a finite set Q. A configuration works on a form if no line of its player
  is a strict Nash strategy under it. If none works, every configuration has a *witness*, a line that is
  a strict Nash strategy (`Witnessed`; with no witness column constant, no witness row constant t, and
  every outcome occurring).

  * `restrict`: a form with witnesses has a subform with witnesses of at most |P| + 2|Q| + |X| rows
    and |Q| + 2|P| + |X| columns. Kept are the witnesses, for each witness line a cell with the
    opponent's favourite and one with another outcome (or with an outcome other than t), and a cell for
    each outcome.
  * `check`: so if no form of that size has witnesses, some configuration of the list works on every
    form on which every outcome occurs, player 2 forces no outcome and player 1 does not force t.

  Not here: the finite question itself, which the script `no_veto_witnesses.py` answers with a SAT solver.
-/
module

public import Mathlib
public import Strategy.TwoPlayer

@[expose] public section

open Finset NonTight TwoPlayer

namespace WitnessForms

variable {X P Q : Type} [Fintype X] [Fintype P] [Fintype Q]

/-- Every configuration of the list has a witness. -/
def Witnessed {A B : Type} (t : X) (u v : P → X → ℕ) (u' v' : Q → X → ℕ) (g : A → B → X) : Prop :=
  ∃ (r : P → A) (s : Q → B), (∀ p, StrictNash1 g (u p) (v p) (r p)) ∧
    (∀ q, StrictNash2 g (u' q) (v' q) (s q)) ∧ (∀ q, ∃ a a', g a (s q) ≠ g a' (s q)) ∧
    (∀ p, ∃ b, g (r p) b ≠ t) ∧ ∀ x, ∃ a b, g a b = x

/-- On a line some cell is best for a given utility, as there are finitely many outcomes. -/
lemma exists_best {C : Type} (f : C → X) (w : X → ℕ) (c₀ : C) : ∃ c, ∀ c', w (f c') ≤ w (f c) := by
  classical
  obtain ⟨y, hy, hmax⟩ := exists_max_image (univ.filter fun x => ∃ c, f c = x) w
    ⟨f c₀, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hy hmax
  obtain ⟨c, rfl⟩ := hy
  exact ⟨c, fun c' => hmax _ ⟨c', rfl⟩⟩

/-- **The subform.** -/
theorem restrict {A B : Type} {t : X} {u v : P → X → ℕ} {u' v' : Q → X → ℕ} {g : A → B → X}
    (h : Witnessed t u v u' v' g) : ∃ (A₀ : Finset A) (B₀ : Finset B),
      A₀.card ≤ Fintype.card P + 2 * Fintype.card Q + Fintype.card X ∧
      B₀.card ≤ Fintype.card Q + 2 * Fintype.card P + Fintype.card X ∧
      Witnessed t u v u' v' fun (a : A₀) (b : B₀) => g a b := by
  classical
  obtain ⟨r, s, hr, hs, hc, ht, hx⟩ := h
  -- the opponent's favourite in each witness line, and a second cell
  choose bt hbt using ht
  choose bf hbf using fun p => exists_best (fun b => g (r p) b) (v p) (bt p)
  choose a₁ a₂ ha using hc
  choose af haf using fun q => exists_best (fun a => g a (s q)) (u' q) (a₁ q)
  have hao : ∀ q, ∃ a, g a (s q) ≠ g (af q) (s q) := fun q => by
    by_contra hn
    push Not at hn
    exact ha q ((hn _).trans (hn _).symm)
  choose ao hao using hao
  choose ax bx hab using hx
  let A₀ : Finset A := univ.image r ∪ (univ.image af ∪ univ.image ao) ∪ univ.image ax
  let B₀ : Finset B := univ.image s ∪ (univ.image bf ∪ univ.image bt) ∪ univ.image bx
  have hrA : ∀ p, r p ∈ A₀ := fun p => by simp [A₀]
  have hafA : ∀ q, af q ∈ A₀ := fun q => by simp [A₀]
  have haoA : ∀ q, ao q ∈ A₀ := fun q => by simp [A₀]
  have haxA : ∀ x, ax x ∈ A₀ := fun x => by simp [A₀]
  have hsB : ∀ q, s q ∈ B₀ := fun q => by simp [B₀]
  have hbfB : ∀ p, bf p ∈ B₀ := fun p => by simp [B₀]
  have hbtB : ∀ p, bt p ∈ B₀ := fun p => by simp [B₀]
  have hbxB : ∀ x, bx x ∈ B₀ := fun x => by simp [B₀]
  have card4 : ∀ {C I J : Type} [Fintype I] [Fintype J] [DecidableEq C] (f : I → C) (f₁ f₂ : J → C)
      (f₃ : X → C), (univ.image f ∪ (univ.image f₁ ∪ univ.image f₂) ∪ univ.image f₃).card ≤
        Fintype.card I + 2 * Fintype.card J + Fintype.card X := by
    intro C I J _ _ _ f f₁ f₂ f₃
    have c0 := card_image_le (s := univ) (f := f)
    have c1 := card_image_le (s := univ) (f := f₁)
    have c2 := card_image_le (s := univ) (f := f₂)
    have c3 := card_image_le (s := univ) (f := f₃)
    have d1 := card_union_le (univ.image f ∪ (univ.image f₁ ∪ univ.image f₂)) (univ.image f₃)
    have d2 := card_union_le (univ.image f) (univ.image f₁ ∪ univ.image f₂)
    have d3 := card_union_le (univ.image f₁) (univ.image f₂)
    simp only [card_univ] at c0 c1 c2 c3
    omega
  refine ⟨A₀, B₀, card4 r af ao ax, card4 s bf bt bx, fun p => ⟨r p, hrA p⟩,
    fun q => ⟨s q, hsB q⟩, fun p b hb a => ?_, fun q a ha b => ?_, fun q => ?_, fun p => ?_,
    fun x => ?_⟩
  · -- a best reply in the subform is one in the form, since the favourite is kept
    refine hr p b (fun b' => ?_) a
    exact (hbf p b').trans (hb ⟨bf p, hbfB p⟩)
  · refine hs q a (fun a' => ?_) b
    exact (haf q a').trans (ha ⟨af q, hafA q⟩)
  · exact ⟨⟨ao q, haoA q⟩, ⟨af q, hafA q⟩, hao q⟩
  · exact ⟨⟨bt p, hbtB p⟩, hbt p⟩
  · exact ⟨⟨ax x, haxA x⟩, ⟨bx x, hbxB x⟩, hab x⟩

/-- **A check that does not depend on the size.** If no form with at most |P| + 2|Q| + |X| rows and
|Q| + 2|P| + |X| columns has a witness for every configuration of the list, then on every form on which every
outcome occurs, no column is constant and no row is constant t, some configuration works. -/
theorem check {t : X} {u v : P → X → ℕ} {u' v' : Q → X → ℕ}
    (hfin : ∀ (A B : Type) [Fintype A] [Fintype B] (g : A → B → X),
      Fintype.card A ≤ Fintype.card P + 2 * Fintype.card Q + Fintype.card X →
      Fintype.card B ≤ Fintype.card Q + 2 * Fintype.card P + Fintype.card X →
      ¬ Witnessed t u v u' v' g)
    {A B : Type} (g : A → B → X) (hx : ∀ x, ∃ a b, g a b = x)
    (hc : ∀ b, ∃ a a', g a b ≠ g a' b) (hr : ∀ a, ∃ b, g a b ≠ t) :
    (∃ p, ∀ a, ¬ StrictNash1 g (u p) (v p) a) ∨ ∃ q, ∀ b, ¬ StrictNash2 g (u' q) (v' q) b := by
  by_contra hn
  push Not at hn
  choose r hr' using hn.1
  choose s hs' using hn.2
  obtain ⟨A₀, B₀, hA, hB, hW⟩ := restrict (t := t) (g := g)
    ⟨r, s, hr', hs', fun q => hc (s q), fun p => hr (r p), hx⟩
  exact hfin A₀ B₀ _ (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe]) hW

end WitnessForms
