module

public import Mathlib

@[expose] public section

/-!
# Rules and exceptions

The statements of *Rules and Exceptions* (`notes/alignment/rules-and-exceptions.md`). A case is a program,
and in it one of two things is done: `true`, to act, or `false`, not to act. What is done runs on, and it
does harm if the program halts on it. A rule is a computable map that says for every case, beforehand,
what to do.

* `exists_case` (Proposition 1): for every rule there is a case in which what the rule says does harm and
  the other does not. `no_rule`: so no rule avoids harm wherever it can be avoided.
* `seen_by_dissent` (Proposition 2): in such a case another rule is right exactly if it disagrees.
* `repair_computable`, `repair_wrong`, `never_done` (Proposition 3): correcting a rule in a case where it
  was wrong gives a rule that is wrong in the same cases but this one, and there is always one left.
-/

namespace RulesAndExceptions

open Nat.Partrec (Code)

/-- What is done in the case `c` does harm. -/
def Harm (c : Code) (b : Bool) : Prop := (c.eval (Encodable.encode b)).Dom

/-- The rule does harm in the case `c` and the other choice would not have. -/
def Wrong (f : Code → Bool) (c : Code) : Prop := Harm c (f c) ∧ ¬ Harm c (!f c)

/-- **Proposition 1.** The case is one that contains the rule. -/
theorem exists_case (f : Code → Bool) (hf : Computable f) : ∃ c, Wrong f c := by
  have hp : Partrec₂ (fun (c : Code) (x : ℕ) =>
      cond (x == Encodable.encode (f c)) (Part.some 0) (Part.none : Part ℕ)) := by
    refine Partrec.cond ?_ (Computable.const 0) Partrec.none
    exact (Primrec.beq (α := ℕ)).to_comp.comp Computable.snd
      (Computable.encode.comp (hf.comp Computable.fst))
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hp
  refine ⟨c, ?_, ?_⟩
  · simp [Harm, hc]
  · unfold Harm
    rw [hc]
    cases f c <;> simp

/-- No rule avoids harm in every case in which one of the two choices avoids it. -/
theorem no_rule : ¬ ∃ f : Code → Bool, Computable f ∧
    ∀ c, (∃ b, ¬ Harm c b) → ¬ Harm c (f c) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨c, h1, h2⟩ := exists_case f hf
  exact h c ⟨_, h2⟩ h1

/-- **Proposition 2.** Where a rule is wrong, another does no harm exactly if it disagrees. -/
theorem seen_by_dissent (f g : Code → Bool) (c : Code) (h : Wrong f c) :
    ¬ Harm c (g c) ↔ g c ≠ f c := by
  constructor
  · intro hg e; exact hg (e ▸ h.1)
  · intro hne
    have : g c = !f c := by cases hg : g c <;> cases hf : f c <;> simp_all
    rw [this]; exact h.2

/-- The rule with its answer changed in one case. -/
def repair (f : Code → Bool) (c : Code) : Code → Bool := fun d =>
  cond (Encodable.encode d == Encodable.encode c) (!f c) (f d)

/-- **Proposition 3.** It is a rule again. -/
theorem repair_computable (f : Code → Bool) (hf : Computable f) (c : Code) :
    Computable (repair f c) :=
  Computable.cond ((Primrec.beq (α := ℕ)).to_comp.comp Computable.encode (Computable.const _))
    (Computable.const _) hf

/-- It is wrong in the same cases but this one. -/
theorem repair_wrong (f : Code → Bool) (c : Code) (h : Wrong f c) (d : Code) :
    Wrong (repair f c) d ↔ Wrong f d ∧ d ≠ c := by
  by_cases e : d = c
  · subst e
    simp only [ne_eq, not_true_eq_false, and_false, iff_false]
    intro hw
    have : repair f d d = !f d := by simp [repair]
    exact h.2 (this ▸ hw.1)
  · have : repair f c d = f d := by simp [repair, e]
    simp [Wrong, this, e]

/-- After any finite number of corrections a case is left in which the rule is wrong. -/
theorem never_done (f : Code → Bool) (hf : Computable f) (l : List Code) :
    ∃ c, Wrong (l.foldl repair f) c := by
  refine exists_case _ ?_
  induction l generalizing f with
  | nil => exact hf
  | cons c l ih => exact ih _ (repair_computable f hf c)

end RulesAndExceptions
