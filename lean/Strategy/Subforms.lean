/-
  The lemma on subforms of the working note *A tight form without a rational diagonal*
  (`notes/strategy/tight-form-without-rational-diagonal.md`, Section 3), in the frame of `TwoPlayer.lean`.

  A subform keeps all of player 1's strategies and the columns in the image of a map ι : B′ → B
  (`sub`). The lemma asks for two kinds of kept columns: for each pair of strict preferences a
  column that is a strict Nash strategy of player 2 in the whole form, and for each row and each
  outcome the row holds a column where it holds it.

  * `strictNash1_sub`: a strict Nash row of the whole form is one of the subform, when every
    outcome of every row is held in a kept column;
  * `strictNash2_sub`: a kept strict Nash column of the whole form is one of the subform;
  * `lemma_subforms`: **the lemma**: if player 1 has no rational diagonal in the whole form, then
    on the subform neither player has one.

  The proof here is by best replies rather than by refutation: the rows of the subform hold the
  same outcomes as before, so player 2's best replies in the subform are best replies in the
  whole form, and player 1's best replies to a kept column are the same in both. Each half uses
  only one of the two conditions: player 1's side the covering of outcomes, player 2's side the
  kept strict Nash columns. The two transfers (`strictNash1_sub`, `strictNash2_sub`) hold for any
  utilities, strict or not.

  Not here: the bound it feeds (with three outcomes every example has at least six strategies
  for each player), which rests on a SAT computation for forms of 5 × 51.
-/

module

public import Strategy.TwoPlayer

@[expose] public section

open NonTight TwoPlayer

namespace Subforms

variable {A B B' X : Type}

/-- The subform keeping all rows and the columns `ι b′`. -/
def sub (g : A → B → X) (ι : B' → B) : A → B' → X := fun a b' => g a (ι b')

/-- Player 1's best replies to a kept column are the same in the subform. -/
theorem br1_sub (g : A → B → X) (ι : B' → B) (u : X → ℕ) (a : A) (b' : B') :
    BR1 (sub g ι) u a b' ↔ BR1 g u a (ι b') := Iff.rfl

/-- A best reply of player 2 in the subform is one in the whole form, when every outcome of the
row is held in a kept column. -/
theorem br2_of_sub (g : A → B → X) (ι : B' → B) (v : X → ℕ) {a : A} {b' : B'}
    (hcov : ∀ b, ∃ b'', g a (ι b'') = g a b) (h : BR2 (sub g ι) v a b') : BR2 g v a (ι b') := by
  intro b
  obtain ⟨b'', hb''⟩ := hcov b
  rw [← hb'']
  exact h b''

/-- A best reply of player 2 in the whole form at a kept column is one in the subform. -/
theorem br2_sub_of (g : A → B → X) (ι : B' → B) (v : X → ℕ) {a : A} {b' : B'}
    (h : BR2 g v a (ι b')) : BR2 (sub g ι) v a b' :=
  fun b'' => h (ι b'')

/-- A strict Nash row of the whole form is one of the subform. -/
theorem strictNash1_sub (g : A → B → X) (ι : B' → B) (u v : X → ℕ) {a : A}
    (hcov : ∀ b, ∃ b'', g a (ι b'') = g a b) (h : StrictNash1 g u v a) :
    StrictNash1 (sub g ι) u v a :=
  fun _ hb => h _ (br2_of_sub g ι v hcov hb)

/-- A kept strict Nash column of the whole form is one of the subform. -/
theorem strictNash2_sub (g : A → B → X) (ι : B' → B) (u v : X → ℕ) {b' : B'}
    (h : StrictNash2 g u v (ι b')) : StrictNash2 (sub g ι) u v b' :=
  fun a ha => br2_sub_of g ι v (h a ha)

/-- **The lemma on subforms**: let player 1 have no rational diagonal in `g`. Keep all rows and
the columns `ι b′`, among them, for every pair of strict preferences, a strict Nash strategy of
player 2, and for each row and each outcome it holds a column where it holds it. Then on the
subform neither player has a rational diagonal. -/
theorem lemma_subforms (g : A → B → X) (ι : B' → B) (hg : ¬ RationalDiagonal1 g)
    (hnash : ∀ u v : X → ℕ, Injective u → Injective v → ∃ b', StrictNash2 g u v (ι b'))
    (hcov : ∀ a b, ∃ b', g a (ι b') = g a b) :
    ¬ RationalDiagonal1 (sub g ι) ∧ ¬ RationalDiagonal2 (sub g ι) := by
  refine ⟨?_, ?_⟩
  · rw [not_rd1_iff] at hg ⊢
    intro u v hu hv
    obtain ⟨a, ha⟩ := hg u v hu hv
    exact ⟨a, strictNash1_sub g ι u v (hcov a) ha⟩
  · rw [not_rd2_iff]
    intro u v hu hv
    obtain ⟨b', hb'⟩ := hnash u v hu hv
    exact ⟨b', strictNash2_sub g ι u v hb'⟩

end Subforms
