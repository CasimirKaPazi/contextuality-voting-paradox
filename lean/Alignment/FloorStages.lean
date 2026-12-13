/-
  *A Floor at Every Stage of a Decision* (`notes/alignment/floor-at-every-stage.md`), Theorem 1
  and Proposition 2, for finite trees.

  A staged procedure (`Proc I X`) is a tree whose every history carries a state, a vector over
  the finite set `X` of alternatives (a lottery in the note; nothing here uses that the entries
  are non-negative or sum to 1), valued by a utility `u` through `CoreDraw.eu`. A history is
  * final;
  * chance: finitely many successors, drawn with probabilities `p` (`WF` asks that they are
    non-negative);
  * move: every participant `i` chooses an action from a type `Act i` of any size, and the
    actions together give the successor.
  Every play is finite, since the tree is an inductive type; the note allows infinite plays, and
  its theorem is stated for bounded stops, which on a finite tree is every stop.

  A strategy of participant `i` (`Strat`) chooses an action at every move history, depending on
  everything that has happened. The others and the stop act together as one adversary (`Adv`):
  at every history it decides whether to stop, and at a move history it fixes the others'
  actions before seeing `i`'s; both may depend on the whole history, chance outcomes included.
  `value` is the expected utility of the state at the stop. Participant `i` **has the floor** at a
  history for `u` (`HasFloor`) if some strategy makes this value at least the utility of the
  present state against every adversary.

  * `FairChance`: at a chance history the state is the weighted average of the successors'
    states. `Safe`: at a move history the participant has an action after which the next state
    is at least as good, whatever the others choose.
  * `theorem1`: **Theorem 1**: for a procedure with non-negative probabilities, every participant
    has the floor at every history for every utility exactly when chance is fair and every
    participant has safe actions at every history. The direction from the two conditions is a
    backward induction with the same strategy at every history (`floor_of_safe`); the other
    stops after one step (`fair_of_floor`, `safe_of_floor`). That direction needs at least one
    participant: fair chance follows from the floor of any single participant for all utilities,
    and with no participants the floor says nothing. The non-negative probabilities are used
    only in the direction from the two conditions.
  * `consent`: **Proposition 2**: if every participant plays a safe action for their own utility,
    every participant weakly prefers the next state.

  Not here: Proposition 3 (convergence along infinite plays) needs martingale convergence and is
  not a target; Proposition 4 applies Theorem 1 to CORE's two variants, which are not encoded as
  staged procedures (the fair call is `CoreDraw.fair_call`).
-/

module

public import Consent.CoreDraw

@[expose] public section

open Finset CoreDraw

namespace FloorStages

variable {I X : Type}

/-- A staged procedure: a finite tree with a state at every history. -/
inductive Proc (I X : Type) : Type 1
  | final (x : X → ℝ)
  | chance (x : X → ℝ) (n : ℕ) (p : Fin n → ℝ) (t : Fin n → Proc I X)
  | move (x : X → ℝ) (Act : I → Type) (t : ((i : I) → Act i) → Proc I X)

namespace Proc

/-- The state at the root. -/
def state : Proc I X → X → ℝ
  | final x => x
  | chance x _ _ _ => x
  | move x _ _ => x

/-- The histories of a procedure, as subtrees (the procedure itself included). -/
inductive Sub : Proc I X → Proc I X → Prop
  | refl (t : Proc I X) : Sub t t
  | chance {s : Proc I X} (x : X → ℝ) (n : ℕ) (p : Fin n → ℝ) (t : Fin n → Proc I X) (j : Fin n) :
      Sub s (t j) → Sub s (chance x n p t)
  | move {s : Proc I X} (x : X → ℝ) (Act : I → Type) (t : ((i : I) → Act i) → Proc I X)
      (b : (i : I) → Act i) : Sub s (t b) → Sub s (move x Act t)

/-- Non-negative probabilities at every chance history. -/
def WF : Proc I X → Prop
  | final _ => True
  | chance _ _ p t => (∀ j, 0 ≤ p j) ∧ ∀ j, WF (t j)
  | move _ _ t => ∀ b, WF (t b)

/-- Fair chance at the root: the state is the weighted average of the successors' states. -/
def FairChance : Proc I X → Prop
  | chance x _ p t => ∀ a, x a = ∑ j, p j * (t j).state a
  | _ => True

/-- Safe actions at the root: participant `i` has an action after which the next state is at
least as good by `u`, whatever the others choose. -/
def Safe [Fintype X] (i : I) (u : X → ℝ) : Proc I X → Prop
  | move x Act t => ∃ a : Act i, ∀ b : (k : I) → Act k, b i = a → eu x u ≤ eu (t b).state u
  | _ => True

/-- A strategy of participant `i`: an action at every move history, after any history. -/
def Strat (i : I) : Proc I X → Type
  | final _ => PUnit
  | chance _ _ _ t => (j : Fin _) → Strat i (t j)
  | move _ Act t => Act i × ((b : (k : I) → Act k) → Strat i (t b))

/-- The others and the stop, as one adversary: `none` stops at this history; otherwise, at a
move history, the others' actions (the entry for `i` is ignored) and the adversary after each
profile of actions, and at a chance history the adversary after each draw. -/
def Adv : Proc I X → Type
  | final _ => PUnit
  | chance _ _ _ t => Option ((j : Fin _) → Adv (t j))
  | move _ Act t => Option (((k : I) → Act k) × ((b : (k : I) → Act k) → Adv (t b)))

variable [DecidableEq I] [Fintype X]

/-- The expected utility of the state at the stop. -/
noncomputable def value (i : I) (u : X → ℝ) : (t : Proc I X) → Strat i t → Adv t → ℝ
  | final x, _, _ => eu x u
  | chance x _ _ _, _, none => eu x u
  | chance _ _ p t, σ, some α => ∑ j, p j * value i u (t j) (σ j) (α j)
  | move x _ _, _, none => eu x u
  | move _ _ t, σ, some α => value i u (t (Function.update α.1 i σ.1)) (σ.2 _) (α.2 _)

/-- Participant `i` has the floor at the root for the utility `u`. -/
def HasFloor (i : I) (u : X → ℝ) (t : Proc I X) : Prop :=
  ∃ σ : Strat i t, ∀ α : Adv t, eu t.state u ≤ value i u t σ α

/-- The adversary that stops at once. -/
def stopNow : (t : Proc I X) → Adv t
  | final _ => PUnit.unit
  | chance _ _ _ _ => none
  | move _ _ _ => none

lemma value_stopNow (i : I) (u : X → ℝ) (t : Proc I X) (σ : Strat i t) :
    value i u t σ (stopNow t) = eu t.state u := by
  cases t <;> rfl

omit [DecidableEq I] [Fintype X] in
lemma sub_chance {s : Proc I X} {x n p t} {j : Fin n} (h : Sub s (t j)) :
    Sub s (chance x n p t) := Sub.chance x n p t j h

omit [DecidableEq I] [Fintype X] in
lemma sub_move {s : Proc I X} {x Act t} {b : (k : I) → Act k} (h : Sub s (t b)) :
    Sub s (move x Act t) := Sub.move x Act t b h

omit [DecidableEq I] [Fintype X] in
lemma sub_trans {r s t : Proc I X} (h1 : Sub r s) (h2 : Sub s t) : Sub r t := by
  induction h2 with
  | refl => exact h1
  | chance x n p t j _ ih => exact Sub.chance x n p t j (ih)
  | move x Act t b _ ih => exact Sub.move x Act t b (ih)

omit [DecidableEq I] [Fintype X] in
lemma wf_sub {s t : Proc I X} (hw : WF t) (h : Sub s t) : WF s := by
  induction h with
  | refl => exact hw
  | chance x n p t j _ ih => exact ih (hw.2 j)
  | move x Act t b _ ih => exact ih (hw b)

/-! ### Linearity of the expected utility -/

lemma eu_avg {n : ℕ} (p : Fin n → ℝ) (y : Fin n → X → ℝ) (u : X → ℝ) :
    eu (fun a => ∑ j, p j * y j a) u = ∑ j, p j * eu (y j) u := by
  unfold eu
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

lemma eu_neg (x u : X → ℝ) : eu x (-u) = -eu x u := by
  unfold eu; simp [sum_neg_distrib]

lemma eu_single [DecidableEq X] (x : X → ℝ) (a : X) : eu x (fun b => if b = a then 1 else 0) = x a := by
  unfold eu; simp

/-! ### Theorem 1 -/

/-- From the floor at a chance history for every utility, fair chance there. -/
theorem fair_of_floor [DecidableEq X] (i : I) {t : Proc I X} (h : ∀ u, HasFloor i u t) :
    FairChance t := by
  cases t with
  | final x => trivial
  | move x Act t => trivial
  | chance x n p t =>
    have key : ∀ u, eu x u ≤ ∑ j, p j * eu (t j).state u := by
      intro u
      obtain ⟨σ, hσ⟩ := h u
      have := hσ (some fun j => stopNow (t j))
      simpa [value, value_stopNow, state] using this
    intro a
    have h1 := key (fun b => if b = a then 1 else 0)
    have h2 := key (-fun b => if b = a then 1 else 0)
    simp only [eu_neg, mul_neg, sum_neg_distrib, neg_le_neg_iff] at h2
    simp only [eu_single] at h1 h2
    linarith

/-- From the floor at a move history, a safe action there. -/
theorem safe_of_floor (i : I) (u : X → ℝ) {t : Proc I X} (h : HasFloor i u t) : Safe i u t := by
  cases t with
  | final x => simp [Safe]
  | chance x n p t => simp [Safe]
  | move x Act t =>
    obtain ⟨σ, hσ⟩ := h
    refine ⟨σ.1, fun b hb => ?_⟩
    have := hσ (some (b, fun b' => stopNow (t b')))
    have hu : Function.update b i σ.1 = b := by rw [← hb]; exact Function.update_eq_self i b
    simp only [value, value_stopNow, state] at this
    rwa [hu] at this

/-- From fair chance and safe actions at every history, the floor at the root: playing a safe
action at every move history. -/
theorem floor_of_safe (i : I) (u : X → ℝ) :
    ∀ t : Proc I X, WF t → (∀ s, Sub s t → FairChance s ∧ Safe i u s) → HasFloor i u t
  | final x, _, _ => ⟨PUnit.unit, fun _ => le_rfl⟩
  | chance x n p t, hw, h => by
    have hc : ∀ j, HasFloor i u (t j) := fun j =>
      floor_of_safe i u (t j) (hw.2 j) (fun s hs => h s (sub_chance hs))
    choose σ hσ using hc
    refine ⟨σ, fun α => ?_⟩
    cases α with
    | none => exact le_rfl
    | some α =>
      have hf : FairChance (chance x n p t) := (h _ (Sub.refl _)).1
      have hx : x = fun a => ∑ j, p j * (t j).state a := funext hf
      simp only [value, state]
      rw [hx, eu_avg]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hσ j (α j)) (hw.1 j))
  | move x Act t, hw, h => by
    obtain ⟨a, ha⟩ := (h _ (Sub.refl _)).2
    have hc : ∀ b, HasFloor i u (t b) := fun b =>
      floor_of_safe i u (t b) (hw b) (fun s hs => h s (sub_move hs))
    choose σ hσ using hc
    refine ⟨(a, σ), fun α => ?_⟩
    cases α with
    | none => exact le_rfl
    | some α =>
      simp only [value, state]
      exact (ha _ (by simp)).trans (hσ _ _)

/-- **Theorem 1**: a staged procedure with non-negative probabilities gives a floor at every
stage, to every participant for every utility, exactly when chance is fair and every participant
has safe actions at every history. -/
theorem theorem1 [DecidableEq X] [Nonempty I] (t : Proc I X) (hw : WF t) :
    (∀ s, Sub s t → ∀ i u, HasFloor i u s) ↔
      ∀ s, Sub s t → FairChance s ∧ ∀ i u, Safe i u s := by
  constructor
  · intro h s hs
    exact ⟨fair_of_floor (Classical.arbitrary I) (fun u => h s hs _ u),
      fun i u => safe_of_floor i u (h s hs i u)⟩
  · intro h s hs i u
    exact floor_of_safe i u s (wf_sub hw hs) (fun s' hs' => ⟨(h s' (sub_trans hs' hs)).1,
      (h s' (sub_trans hs' hs)).2 i u⟩)

omit [DecidableEq I] in
/-- **Proposition 2 (consent)**: if at a move history every participant plays a safe action for
their own utility, every participant weakly prefers the next state. -/
theorem consent {x : X → ℝ} {Act : I → Type} {t : ((k : I) → Act k) → Proc I X}
    (u : I → X → ℝ) (a : (k : I) → Act k)
    (ha : ∀ k, ∀ b : (k : I) → Act k, b k = a k → eu x (u k) ≤ eu (t b).state (u k)) (k : I) :
    eu x (u k) ≤ eu (t a).state (u k) :=
  ha k a rfl

end Proc

end FloorStages
