/-
  Proposition 2e of *Cooperation and Regard*
  (`notes/alignment/cooperation-and-regard.md`, Section 3.1e): agreements among three or more
  programs, and when an agreement of some at the expense of others can come about.

  Setting. `ModalSystem F`: sentences with implication and a provability operator, and what
  every normal modal logic has: modus ponens, necessitation, that provable implications can be
  chained and carried under the operator, and that A implies (B implies A). `Conj S I` adds
  the conjunction of a family of sentences indexed by I, truth, and soundness.

  A group I is given with a sentence `A i` for "i plays its part of the agreement", true
  exactly when it does (`play i = true`), and E, the conjunction, for "everyone in I plays
  its part".

  * `payor`: **Payor's lemma**, proved here from the fields of `ModalSystem` alone: if the
    system proves □(□x → x) → x, it proves x.
  * `group_payor`: if of every member it is provable that it plays its part once
    □(□E → E) holds, all play. No form of Löb's theorem is used.
  * `group_loeb`: the same with Löb's theorem as a hypothesis, for members that play once
    □E holds.
  Both hold for every family I, and so for a part of a larger population as for the whole of
  it: what the agreement is, and whom it leaves out, does not enter.

  * `consent_all`, `consent_none`: let each member play its part only if it accepts the
    agreement and it is provable that everyone plays theirs, and let it be provable of each
    accepting member that it plays once □E holds (with Löb's theorem as a hypothesis). Then
    all play if all accept, and nobody plays if one member does not accept.

  Not here: Löb's theorem; the game in which the parts are actions and acceptance is a
  comparison with a fallback, which is in the note.
-/

module

public import Mathlib

@[expose] public section

namespace GroupCooperation

/-- What is used of a normal modal logic. -/
structure ModalSystem (F : Type) where
  imp : F → F → F
  box : F → F
  Provable : F → Prop
  mp : ∀ {A B}, Provable (imp A B) → Provable A → Provable B
  nec : ∀ {A}, Provable A → Provable (box A)
  imp_trans : ∀ {A B C}, Provable (imp A B) → Provable (imp B C) → Provable (imp A C)
  weaken : ∀ {A B}, Provable (imp A (imp B A))
  box_mono : ∀ {A B}, Provable (imp A B) → Provable (imp (box A) (box B))

variable {F : Type} (S : ModalSystem F)

/-- **Payor's lemma.** -/
theorem payor {x : F} (h : S.Provable (S.imp (S.box (S.imp (S.box x) x)) x)) : S.Provable x := by
  have h2 : S.Provable (S.imp (S.box x) (S.box (S.imp (S.box x) x))) := S.box_mono S.weaken
  have h4 : S.Provable (S.imp (S.box x) x) := S.imp_trans h2 h
  exact S.mp h (S.nec h4)

/-- Conjunction over a family, truth and soundness. -/
structure Conj (I : Type) where
  conj : (I → F) → F
  holds : F → Prop
  sound : ∀ {A}, S.Provable A → holds A
  holds_conj : ∀ {A : I → F}, holds (conj A) ↔ ∀ i, holds (A i)
  conj_intro : ∀ {X : F} {A : I → F}, (∀ i, S.Provable (S.imp X (A i))) → S.Provable (S.imp X (conj A))

variable {S} {I : Type} (K : Conj S I) {A : I → F} {play : I → Bool}

/-- **Cooperation in a group by Payor's lemma.** -/
theorem group_payor (hc : ∀ i, K.holds (A i) ↔ play i = true)
    (h : ∀ i, S.Provable (S.imp (S.box (S.imp (S.box (K.conj A)) (K.conj A))) (A i))) :
    ∀ i, play i = true := fun i =>
  (hc i).1 (K.holds_conj.1 (K.sound (payor S (K.conj_intro h))) i)

/-- **Cooperation in a group by Löb's theorem**, which is the hypothesis `loeb`. -/
theorem group_loeb (loeb : ∀ {x : F}, S.Provable (S.imp (S.box x) x) → S.Provable x)
    (hc : ∀ i, K.holds (A i) ↔ play i = true)
    (h : ∀ i, S.Provable (S.imp (S.box (K.conj A)) (A i))) :
    ∀ i, play i = true := fun i =>
  (hc i).1 (K.holds_conj.1 (K.sound (loeb (K.conj_intro h))) i)

/-- **Consent of all: everyone plays if everyone accepts.** -/
theorem consent_all (loeb : ∀ {x : F}, S.Provable (S.imp (S.box x) x) → S.Provable x)
    (hc : ∀ i, K.holds (A i) ↔ play i = true) {accepts : I → Prop}
    (does : ∀ i, accepts i → S.Provable (S.imp (S.box (K.conj A)) (A i)))
    (hall : ∀ i, accepts i) : ∀ i, play i = true :=
  group_loeb K loeb hc fun i => does i (hall i)

/-- **Consent of all: nobody plays if one member does not accept.** Löb's theorem is not
used. -/
theorem consent_none (hc : ∀ i, K.holds (A i) ↔ play i = true) {accepts : I → Prop}
    (only : ∀ i, play i = true → accepts i ∧ S.Provable (K.conj A))
    {j : I} (hj : ¬ accepts j) : ∀ i, play i = false := by
  intro i
  cases h : play i
  · rfl
  · have hall := K.holds_conj.1 (K.sound (only i h).2)
    exact absurd (only j ((hc j).1 (hall j))).1 hj

end GroupCooperation
