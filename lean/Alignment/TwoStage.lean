/-
  Two-stage procedures and the barrier against rational opponents: the propositions of
  Section 7a of *What Cannot Be Defined from Inside* (`notes/alignment/undefinability.md`).

  Setting. Two players. A first stage `h : S₁ → S₂ → J` selects one of the second stages
  `g j : A → B → X`, both players seeing which. A strategy of player 1 is a pair (s, t) of a
  first-stage strategy and a plan t j for every second stage; likewise (u, w) for player 2.
  `comp h g` is the whole as one game form, `red h g t w` the first stage with every second
  stage replaced by the outcome of the plans t and w in it. Best replies (`BR1`, `BR2`) and
  strict Nash strategies (`StrictNash1`: a strategy that is a best reply to every best reply
  to it) are those of `NonTight.lean` and `TwoPlayer.lean`; player 1 admits a rational
  diagonal at given preferences exactly when it has no strict Nash strategy.

  Rational after every result. Player 2's (u, w) is `SRat` against (s, t) if every w j is a
  best reply to t j in the second stage j and u is a best reply to s in the reduced first
  stage; (s, t) is `SRight` against (u, w) if the same holds for player 1; `SStrict` says that
  (s, t) is right against every such reply.
  * `sStrict_iff`: (s, t) is `SStrict` exactly when every t j is a strict Nash strategy of its
    second stage and s is one of the reduced first stage, for every choice of best replies w.
    So the barrier is there exactly when some second stage has it or the reduced first stage
    has it.
  * `value_unique`: with a strict preference of player 2 all its best replies to a strategy
    give the same outcome, so the reduced first stage does not depend on the choice of w.

  Rational in the play that occurs: strict Nash strategies of `comp h g`.
  * `one_chooses`: if player 1 alone selects the second stage, (j, t) is a strict Nash
    strategy of the whole exactly when t j is one of the stage j and, for every best reply to
    it, player 1 does at least as well as in any cell of any other second stage.
  * `two_chooses`: if player 2 alone selects, t is one exactly when t j is a best reply to b
    for every stage j and reply b that player 2 likes at least as much as anything it can
    reach in any second stage against t.

  Not here: the counts for the procedure in which one player vetoes and the other picks, and
  the comparison on random forms (`scripts/strategy/two_stage_diagonal.py`).
-/

module

public import Strategy.TwoPlayer

@[expose] public section

namespace TwoStage

open NonTight TwoPlayer

variable {S₁ S₂ J A B X : Type}

/-- The whole procedure as one game form. -/
def comp (h : S₁ → S₂ → J) (g : J → A → B → X) : S₁ × (J → A) → S₂ × (J → B) → X :=
  fun p q => g (h p.1 q.1) (p.2 (h p.1 q.1)) (q.2 (h p.1 q.1))

/-- The first stage with every second stage replaced by the outcome of the plans t and w. -/
def red (h : S₁ → S₂ → J) (g : J → A → B → X) (t : J → A) (w : J → B) : S₁ → S₂ → X :=
  fun s u => g (h s u) (t (h s u)) (w (h s u))

/-! ### Rational after every result of the first stage -/

/-- Player 2's reply is a best reply in every second stage and in the reduced first stage. -/
def SRat (h : S₁ → S₂ → J) (g : J → A → B → X) (v : X → Nat) (p : S₁ × (J → A))
    (q : S₂ × (J → B)) : Prop :=
  (∀ j, BR2 (g j) v (p.2 j) (q.2 j)) ∧ BR2 (red h g p.2 q.2) v p.1 q.1

/-- Player 1's strategy is a best reply in every second stage and in the reduced first stage. -/
def SRight (h : S₁ → S₂ → J) (g : J → A → B → X) (u : X → Nat) (p : S₁ × (J → A))
    (q : S₂ × (J → B)) : Prop :=
  (∀ j, BR1 (g j) u (p.2 j) (q.2 j)) ∧ BR1 (red h g p.2 q.2) u p.1 q.1

/-- Right against every reply that is rational after every result. -/
def SStrict (h : S₁ → S₂ → J) (g : J → A → B → X) (u v : X → Nat) (p : S₁ × (J → A)) : Prop :=
  ∀ q, SRat h g v p q → SRight h g u p q

/-- A best reply of player 2 exists when it has finitely many strategies and at least one. -/
lemma exists_br2 [Finite B] [Nonempty B] (g : A → B → X) (v : X → Nat) (a : A) :
    ∃ b, BR2 g v a b := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b => v (g a b))
  exact ⟨b, hb⟩

/-- **After every result.** A strategy is right against every reply that is rational after
every result exactly when each of its plans is a strict Nash strategy of its second stage and
its first part is one of the reduced first stage. -/
theorem sStrict_iff [DecidableEq J] [Finite B] [Nonempty B] [Finite S₂] [Nonempty S₂]
    (h : S₁ → S₂ → J) (g : J → A → B → X) (u v : X → Nat) (s : S₁) (t : J → A) :
    SStrict h g u v (s, t) ↔
      (∀ j, StrictNash1 (g j) u v (t j)) ∧
      ∀ w, (∀ j, BR2 (g j) v (t j) (w j)) → StrictNash1 (red h g t w) u v s := by
  constructor
  · intro hs
    refine ⟨fun j b hb => ?_, fun w hw u₂ hu => (hs (u₂, w) ⟨hw, hu⟩).2⟩
    choose w₀ hw₀ using fun j => exists_br2 (g j) v (t j)
    have hw : ∀ j', BR2 (g j') v (t j') (Function.update w₀ j b j') := by
      intro j'
      by_cases hj : j' = j
      · subst hj; simpa using hb
      · simpa [Function.update_of_ne hj] using hw₀ j'
    obtain ⟨u₂, hu₂⟩ := exists_br2 (red h g t (Function.update w₀ j b)) v s
    have := (hs (u₂, Function.update w₀ j b) ⟨hw, hu₂⟩).1 j
    simpa using this
  · rintro ⟨h1, h2⟩ ⟨u₂, w⟩ ⟨hw, hu⟩
    exact ⟨fun j => h1 j _ (hw j), h2 w hw u₂ hu⟩

/-- With a strict preference of player 2, all its best replies give the same outcome. -/
lemma value_unique (g : A → B → X) (v : X → Nat) (hv : Injective v) {a : A} {b b' : B}
    (hb : BR2 g v a b) (hb' : BR2 g v a b') : g a b = g a b' :=
  hv _ _ (le_antisymm (hb' b) (hb b'))

/-! ### Rational in the play that occurs -/

/-- **Player 1 selects the second stage.** The strategy (j, t) is a strict Nash strategy of
the whole exactly when t j is one of the stage j and, against every best reply to it, no cell
of any other second stage is better for player 1. -/
theorem one_chooses [DecidableEq J] [Nonempty S₂] (g : J → A → B → X) (u v : X → Nat) (j : J)
    (t : J → A) :
    StrictNash1 (comp (fun (j : J) (_ : S₂) => j) g) u v (j, t) ↔
      StrictNash1 (g j) u v (t j) ∧
      ∀ b, BR2 (g j) v (t j) b → ∀ j', j' ≠ j → ∀ a' b', u (g j' a' b') ≤ u (g j (t j) b) := by
  obtain ⟨u₀⟩ := ‹Nonempty S₂›
  constructor
  · intro hs
    have key : ∀ w : J → B, BR2 (g j) v (t j) (w j) →
        ∀ p : J × (J → A), u (g p.1 (p.2 p.1) (w p.1)) ≤ u (g j (t j) (w j)) := by
      intro w hw p
      have hbr : BR2 (comp (fun (j : J) (_ : S₂) => j) g) v (j, t) (u₀, w) := fun q => hw (q.2 j)
      exact hs (u₀, w) hbr p
    refine ⟨fun b hb a' => ?_, fun b hb j' hj a' b' => ?_⟩
    · have := key (fun _ => b) hb (j, fun _ => a')
      simpa using this
    · have := key (Function.update (fun _ => b) j' b') (by simpa [Function.update_of_ne hj.symm] using hb)
        (j', fun _ => a')
      simpa [Function.update_of_ne hj.symm] using this
  · rintro ⟨h1, h2⟩ ⟨u₂, w⟩ hbr ⟨j', t'⟩
    have hw : BR2 (g j) v (t j) (w j) := fun b' => by
      have := hbr (u₂, Function.update w j b')
      simpa [comp] using this
    by_cases hj : j' = j
    · subst hj
      exact h1 _ hw (t' j')
    · exact h2 _ hw j' hj _ _

/-- **Player 2 selects the second stage.** The plan t is a strict Nash strategy of the whole
exactly when t j is a best reply to b wherever (j, b) is as good for player 2 as anything it
can reach against t. -/
theorem two_chooses [DecidableEq J] [Nonempty S₁] (g : J → A → B → X) (u v : X → Nat) (s : S₁)
    (t : J → A) :
    StrictNash1 (comp (fun (_ : S₁) (j : J) => j) g) u v (s, t) ↔
      ∀ j b, (∀ j' b', v (g j' (t j') b') ≤ v (g j (t j) b)) →
        ∀ a', u (g j a' b) ≤ u (g j (t j) b) := by
  constructor
  · intro hs j b hmax a'
    have hbr : BR2 (comp (fun (_ : S₁) (j : J) => j) g) v (s, t) (j, fun _ => b) :=
      fun q => hmax q.1 (q.2 q.1)
    have := hs (j, fun _ => b) hbr (s, Function.update t j a')
    simpa [comp] using this
  · rintro hc ⟨j, w⟩ hbr ⟨s', t'⟩
    have hmax : ∀ j' b', v (g j' (t j') b') ≤ v (g j (t j) (w j)) := fun j' b' => by
      have := hbr (j', fun _ => b')
      simpa [comp] using this
    exact hc j (w j) hmax (t' j)

end TwoStage
