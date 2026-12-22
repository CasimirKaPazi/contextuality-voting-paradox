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
* `think_computable`, `think_right`, `no_bound` (Proposition 4): to act unless `n` steps of thought have
  shown that acting does harm. Every such level is a rule; in every case with a harmless choice all levels
  from some point on avoid harm; and no computable map says beforehand how much thought a case needs.
* `pooled` (Proposition 5): a group that takes up what any of its members can show has thought as far as
  the one who has thought furthest.
* `something_left`, `idle` (Proposition 6): constraints in an order, each narrowing what the ones before
  it leave, always leave something; where the first ones leave one thing, the later ones do not matter.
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

section levels

/-- `n` steps of thought have shown that acting does harm in the case `c`. -/
def seen (n : ℕ) (c : Code) : Bool := (c.evaln n (Encodable.encode true)).isSome

/-- To act unless `n` steps of thought have shown that it does harm. -/
def think (n : ℕ) (c : Code) : Bool := !seen n c

theorem seen_mono {m n : ℕ} (h : m ≤ n) (c : Code) (hm : seen m c = true) : seen n c = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
  exact Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono h hx⟩

/-- What thought shows is so, and if acting does harm some amount of thought shows it. -/
theorem harm_iff_seen (c : Code) : Harm c true ↔ ∃ n, seen n c = true := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
    obtain ⟨n, hn⟩ := Code.evaln_complete.1 hx
    exact ⟨n, Option.isSome_iff_exists.2 ⟨x, hn⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩

/-- **Proposition 4.** Every level is a rule, also if the amount of thought is computed from the case. -/
theorem think_computable (N : Code → ℕ) (hN : Computable N) : Computable fun c => think (N c) c := by
  have h : Computable fun c : Code => c.evaln (N c) (Encodable.encode true) :=
    Code.primrec_evaln.to_comp.comp ((hN.pair Computable.id).pair (Computable.const _))
  exact Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp h)

/-- If one of the two choices does no harm, all levels from some point on do none. -/
theorem think_right (c : Code) (h : ∃ b, ¬ Harm c b) : ∃ N, ∀ n ≥ N, ¬ Harm c (think n c) := by
  by_cases ht : Harm c true
  · obtain ⟨N, hN⟩ := (harm_iff_seen c).1 ht
    refine ⟨N, fun n hn => ?_⟩
    have : think n c = false := by simp [think, seen_mono hn c hN]
    rw [this]
    obtain ⟨b, hb⟩ := h
    cases b
    · exact hb
    · exact absurd ht hb
  · refine ⟨0, fun n _ => ?_⟩
    have : think n c = true := by
      by_contra hc
      exact ht ((harm_iff_seen c).2 ⟨n, by simpa [think] using hc⟩)
    rw [this]; exact ht

/-- How much thought a case needs cannot be computed beforehand. -/
theorem no_bound : ¬ ∃ N : Code → ℕ, Computable N ∧
    ∀ c, (∃ b, ¬ Harm c b) → ¬ Harm c (think (N c) c) := by
  rintro ⟨N, hN, h⟩
  exact no_rule ⟨_, think_computable N hN, h⟩

/-- **Proposition 5.** What some member has seen is what the one who has thought furthest has seen. -/
theorem pooled {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (n : ι → ℕ) (c : Code) :
    (∃ i ∈ s, seen (n i) c = true) ↔ seen (s.sup' hs n) c = true := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact seen_mono (s.le_sup' n hi) c h
  · intro h
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_sup' hs n
    exact ⟨i, hi, e ▸ h⟩

end levels

section constraints

variable {A : Type*}

/-- What a constraint leaves: the options that break it least. -/
def narrow (S : Finset A) (v : A → ℕ) : Finset A := {a ∈ S | ∀ b ∈ S, v a ≤ v b}

theorem narrow_nonempty (S : Finset A) (hS : S.Nonempty) (v : A → ℕ) : (narrow S v).Nonempty := by
  obtain ⟨a, ha, h⟩ := S.exists_min_image v hS
  exact ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩

/-- **Proposition 6.** Constraints in an order always leave something. -/
theorem something_left (l : List (A → ℕ)) (S : Finset A) (hS : S.Nonempty) :
    (l.foldl narrow S).Nonempty := by
  induction l generalizing S with
  | nil => exact hS
  | cons v l ih => exact ih _ (narrow_nonempty S hS v)

/-- Where the first ones leave one option, the later ones do not matter. -/
theorem idle (l l' : List (A → ℕ)) (S : Finset A) (a : A) (h : l.foldl narrow S = {a}) :
    (l ++ l').foldl narrow S = {a} := by
  rw [List.foldl_append, h]
  induction l' with
  | nil => rfl
  | cons v l' ih =>
    have : narrow {a} v = {a} := by
      ext b; simp only [narrow, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun b hb => hb ▸ le_rfl⟩
    rw [List.foldl_cons, this]; exact ih

end constraints

end RulesAndExceptions
