/-
  The strong Pareto condition against Savage's postulates on finitely many acts: the statement
  behind the placement of Mongin's impossibility (1995, Proposition 7) at level 1 in *A Table of
  Conflicts by Level and Exit* (`notes/consistency/table-of-conflicts.md`, Section 3.5).

  Setting. Four states, three consequences a, b, c (`0`, `1`, `2`), acts `Fin 4 → Fin 3`. Two
  members have expected-utility preferences, given by weights on the states and utilities of
  the consequences (`U1`, `U2`): weights 3, 2, 3, 2 and utilities 2, 1, 0 for the first,
  weights 3, 3, 2, 2 and utilities 2, 0, 1 for the second. The first finds the event
  A = {0, 1} as likely as its complement and the second does not; the second finds A′ = {0, 2}
  as likely as its complement and the first does not. Both prefer a to b, and they disagree on
  b and c.

  An observer is a relation `R` on acts, read "at least as good as" (`Observer`): complete,
  transitive, with
  * `p3`: if two consequences are indifferent, the acts that have one or the other on an event
    and agree elsewhere are indifferent. This follows from Savage's P3 and the definition of a
    null event;
  * `p4`: Savage's P4;
  * `pareto`: the strong Pareto condition for the two members.

  `no_observer`: there is no such relation. The comparison of b with c has three possible
  values; "b better" contradicts P4 on A, "c better" contradicts P4 on A′, and indifference
  contradicts `p3` with transitivity, each time against comparisons that the Pareto condition
  fixes because one member is indifferent and the other is not.

  The statement for any finite set of states and any consequences, and the observer who
  exists when the members order all consequences alike, are in `ParetoAlike.lean`.

  Not here: the scenario in the frame of `Scenarios.lean`; the observer who exists under the
  weaker Pareto conditions and the one who exists when the first member has no ties
  (`scripts/contextuality/bayesian_aggregation_acts.py`).
-/

module

public import Mathlib

@[expose] public section

namespace ParetoActs

/-- Acts: a consequence for each of four states. -/
abbrev Act := Fin 4 → Fin 3

/-- The constant act. -/
def const (x : Fin 3) : Act := fun _ => x

/-- x on the event E, the act f elsewhere. -/
def mix (x : Fin 3) (E : Fin 4 → Bool) (f : Act) : Act := fun s => if E s then x else f s

/-- Expected utility with weights w on the states and utilities u, up to the common factor. -/
def EU (w : Fin 4 → ℕ) (u : Fin 3 → ℕ) (f : Act) : ℕ := ∑ s, w s * u (f s)

/-- The first member. -/
def U1 : Act → ℕ := EU ![3, 2, 3, 2] ![2, 1, 0]

/-- The second member. -/
def U2 : Act → ℕ := EU ![3, 3, 2, 2] ![2, 0, 1]

/-- An observer's relation on the acts. -/
structure Observer (R : Act → Act → Prop) : Prop where
  total : ∀ f g, R f g ∨ R g f
  trans : ∀ f g h, R f g → R g h → R f h
  p3 : ∀ x y E f, R (const x) (const y) → R (const y) (const x) →
    R (mix x E f) (mix y E f)
  p4 : ∀ x y x' y' E F, ¬ R (const y) (const x) → ¬ R (const y') (const x') →
    (R (mix x E (const y)) (mix x F (const y)) ↔ R (mix x' E (const y')) (mix x' F (const y')))
  pareto : ∀ f g, U1 g ≤ U1 f → U2 g ≤ U2 f → (U1 g < U1 f ∨ U2 g < U2 f) → R f g ∧ ¬ R g f

/-- The event A = {0, 1} and its complement; the event A′ = {0, 2} and its complement. -/
def evA : Fin 4 → Bool := ![true, true, false, false]
def evAc : Fin 4 → Bool := ![false, false, true, true]
def evA' : Fin 4 → Bool := ![true, false, true, false]
def evA'c : Fin 4 → Bool := ![false, true, false, true]

/-- **No observer.** No relation on the 81 acts is a weak order with `p3`, P4 and the strong
Pareto condition for these two members. -/
theorem no_observer {R : Act → Act → Prop} (h : Observer R) : False := by
  -- the comparisons fixed by the Pareto condition
  have ab := h.pareto (const 0) (const 1) (by decide) (by decide) (by decide)
  have hA := h.pareto (mix 0 evA (const 1)) (mix 0 evAc (const 1)) (by decide) (by decide)
    (by decide)
  have hbc := h.pareto (mix 1 evAc (const 2)) (mix 1 evA (const 2)) (by decide) (by decide)
    (by decide)
  have hA' := h.pareto (mix 0 evA' (const 1)) (mix 0 evA'c (const 1)) (by decide) (by decide)
    (by decide)
  have hbc' := h.pareto (mix 1 evA' (const 2)) (mix 1 evA'c (const 2)) (by decide) (by decide)
    (by decide)
  by_cases h1 : R (const 2) (const 1)
  · by_cases h2 : R (const 1) (const 2)
    · -- b and c indifferent
      have e1 := h.p3 1 2 evA (const 2) h2 h1
      have e2 := h.p3 2 1 evAc (const 2) h1 h2
      have e3 : mix 2 evA (const 2) = mix 2 evAc (const 2) := by decide
      rw [e3] at e1
      exact hbc.2 (h.trans _ _ _ e1 e2)
    · -- c better than b: P4 on A′, with the pair c, b
      have := (h.p4 0 1 2 1 evA' evA'c ab.2 h2).mp hA'.1
      have e1 : mix 2 evA' (const 1) = mix 1 evA'c (const 2) := by decide
      have e2 : mix 2 evA'c (const 1) = mix 1 evA' (const 2) := by decide
      rw [e1, e2] at this
      exact hbc'.2 this
  · -- b better than c: P4 on A
    have := (h.p4 0 1 1 2 evA evAc ab.2 h1).mp hA.1
    exact hbc.2 this

end ParetoActs
