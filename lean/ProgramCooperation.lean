/-
  Propositions 1 and 2 of *Cooperation and Regard*
  (`notes/alignment/cooperation-and-regard.md`, Section 3.1): programs that read each other.

  Setting. A program is a code of a partial recursive function (`Nat.Partrec.Code`); it reads
  the source of its opponent as a number. It is `Total` if it halts on every input. `Coop p q`:
  p, on the source of q, halts with output 0, which stands for C; every other output is D.

  The abstract form, for any type of programs with a table `run` of answers:
  * `not_ideal_of_reverses`: a program that has an opponent answering it with the opposite of
    its own answer does not cooperate with exactly those who cooperate with it;
    `exploited_or_exploits`: against that opponent one of the two exploits the other.
  * `not_ideal_of_canSimulate`: the same from `Diagonal.diagonal_lemma` (Lemma 2 of *Walls and
    Strategy*), with the two actions as ballots and "answer as the other does" as best reply.
  * `copy_unique`: mutual cooperation with two programs that cooperate only with themselves
    makes them equal.

  For codes:
  * `exists_reverser`: for every p there is a program that on every input runs p on its own
    source and outputs the opposite (Kleene's second recursion theorem, `fixed_point₂`). It
    halts on every input when p does.
  * `no_ideal_cooperator` (**Proposition 1**): no total program cooperates with exactly those
    total programs that cooperate with it.
  * `unexploited_exploits`: a total program that no total opponent exploits exploits one.
  * `exists_two_copy_cooperators`: there are two copy-cooperators with different sources.
  * `no_two_copy_cooperators` (**Proposition 2**) and `no_best_cooperator`: no program reaches
    mutual cooperation with both, so no program reaches it with every pair that some program
    reaches it with.

  Difference to the note as first written. Its opponent ran its input on its own source, and
  so does not halt on inputs that do not halt: it is not a program in the note's sense. The
  opponent here runs the given p, whatever its input, and halts on every input.

  Not here: programs with a bound on their steps (the remark under Proposition 1), FairBot and
  PrudentBot.
-/

module

public import Mathlib
public import Diagonal

@[expose] public section

namespace ProgramCooperation

open Nat.Partrec Nat.Partrec.Code

/-! ### The abstract form -/

section Abstract

variable {P : Type} (run : P → P → Bool)

/-- p cooperates with exactly those who cooperate with it (`true` is C). -/
def Ideal (p : P) : Prop := ∀ q, run p q = true ↔ run q p = true

/-- The class condition: an opponent that answers p with the opposite of what p answers it. -/
def Reverses (q p : P) : Prop := run q p = !run p q

theorem not_ideal_of_reverses {p q : P} (h : Reverses run q p) : ¬ Ideal run p := by
  intro hp
  have := hp q
  rw [h] at this
  cases hpq : run p q <;> simp [hpq] at this

/-- An opponent that reverses p either exploits p or is exploited by p. -/
theorem exploited_or_exploits {p q : P} (h : Reverses run q p) :
    (run p q = true ∧ run q p = false) ∨ (run q p = true ∧ run p q = false) := by
  unfold Reverses at h
  cases hpq : run p q <;> simp [hpq] at h ⊢ <;> exact h

/-- The same step as an instance of `Diagonal.diagonal_lemma`: ballots and replies are the two
actions, the outcome says whether they are equal, and being right is answering as the other
does. -/
theorem not_ideal_of_canSimulate (p : P)
    (sim : Diagonal.CanSimulate (fun q => some (run p q)) (fun q => some (run q p))) :
    ¬ Ideal run p := by
  intro hp
  refine Diagonal.diagonal_lemma (fun b r : Bool => b == r) (fun x y => y = true → x = true)
    (fun q => some (run p q)) (fun q => some (run q p)) ?_ sim ?_
  · rintro ⟨b, hb⟩
    have := hb (!b) (!b)
    simp at this
  · intro q
    refine ⟨_, _, rfl, rfl, fun b' _ => ?_⟩
    have := hp q
    cases h1 : run p q <;> cases h2 : run q p <;> simp_all

/-- No program has mutual cooperation with two different programs each of which cooperates only
with itself. -/
theorem copy_unique {p c₁ c₂ : P} (h₁ : ∀ q, run c₁ q = true → q = c₁)
    (h₂ : ∀ q, run c₂ q = true → q = c₂) (m₁ : run c₁ p = true) (m₂ : run c₂ p = true) :
    c₁ = c₂ := by
  rw [← h₁ p m₁, ← h₂ p m₂]

end Abstract

/-! ### Programs as codes of partial recursive functions -/

/-- The program halts on every input. -/
def Total (p : Code) : Prop := ∀ n, (eval p n).Dom

/-- p, reading the source of q, outputs C (the number 0). -/
def Coop (p q : Code) : Prop := eval p (Encodable.encode q) = Part.some 0

/-- The opposite action. -/
def flip (r : ℕ) : ℕ := if r = 0 then 1 else 0

lemma flip_computable : Computable flip :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1)
    (Primrec.const 0)).to_comp

/-- For every program p there is a program that on every input runs p on its own source and
outputs the opposite (Kleene's second recursion theorem). -/
theorem exists_reverser (p : Code) :
    ∃ q : Code, ∀ x, eval q x = (eval p (Encodable.encode q)).map flip := by
  have hf : Partrec₂ (fun (c : Code) (_ : ℕ) => (eval p (Encodable.encode c)).map flip) := by
    have h1 : Partrec (fun a : Code × ℕ => eval p (Encodable.encode a.1)) :=
      eval_part.comp (Computable.const p) (Computable.encode.comp Computable.fst)
    exact h1.map ((flip_computable.comp Computable.snd).to₂)
  obtain ⟨q, hq⟩ := fixed_point₂ hf
  exact ⟨q, fun x => by rw [hq]⟩

/-- **Proposition 1.** No program that halts on every input cooperates with exactly those
programs, halting on every input, that cooperate with it. -/
theorem no_ideal_cooperator (p : Code) (hp : Total p) :
    ¬ ∀ q, Total q → (Coop p q ↔ Coop q p) := by
  intro h
  obtain ⟨q, hq⟩ := exists_reverser p
  have hd := hp (Encodable.encode q)
  have hqt : Total q := fun x => by rw [hq]; exact hd
  have := h q hqt
  unfold Coop at this
  rw [hq, ← Part.some_get hd, Part.map_some] at this
  simp only [Part.some_inj, flip] at this
  split_ifs at this with h0 <;> simp_all

/-- A program that no opponent exploits exploits some opponent. -/
theorem unexploited_exploits (p : Code) (hp : Total p)
    (hu : ∀ q, Total q → Coop p q → Coop q p) :
    ∃ q, Total q ∧ Coop q p ∧ ¬ Coop p q := by
  obtain ⟨q, hq⟩ := exists_reverser p
  have hd := hp (Encodable.encode q)
  have hqt : Total q := fun x => by rw [hq]; exact hd
  refine ⟨q, hqt, ?_⟩
  have h1 := hu q hqt
  unfold Coop at h1 ⊢
  rw [hq, ← Part.some_get hd, Part.map_some] at h1 ⊢
  simp only [Part.some_inj, flip] at h1 ⊢
  split_ifs at h1 ⊢ with h0 <;> simp_all

/-- A copy-cooperator: halts on every input and cooperates exactly with its own source. -/
def CopyCooperator (c : Code) : Prop := Total c ∧ ∀ q, Coop c q ↔ q = c

/-- For every number there is a copy-cooperator whose source is not that number, or a program
whose source is that number and that cooperates with nobody. -/
lemma exists_copy_avoiding (n : ℕ) :
    ∃ c : Code, ∀ x, eval c x = Part.some (if x = Encodable.encode c ∧ x ≠ n then 0 else 1) := by
  have hf : Computable₂ (fun (c : Code) (x : ℕ) =>
      if x = Encodable.encode c ∧ x ≠ n then 0 else 1) := by
    have : Primrec₂ (fun (c : Code) (x : ℕ) =>
        if x = Encodable.encode c ∧ x ≠ n then 0 else 1) :=
      Primrec.ite ((Primrec.eq.comp Primrec.snd (Primrec.encode.comp Primrec.fst)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const n)).not) (Primrec.const 0) (Primrec.const 1)
    exact this.to_comp
  obtain ⟨c, hc⟩ := fixed_point₂ hf.partrec₂
  exact ⟨c, fun x => by rw [hc]; rfl⟩

/-- There are two copy-cooperators with different sources. -/
theorem exists_two_copy_cooperators :
    ∃ c₁ c₂ : Code, CopyCooperator c₁ ∧ CopyCooperator c₂ ∧ c₁ ≠ c₂ := by
  have key : ∀ (n : ℕ) (c : Code),
      (∀ x, eval c x = Part.some (if x = Encodable.encode c ∧ x ≠ n then 0 else 1)) →
      Encodable.encode c ≠ n → CopyCooperator c := by
    intro n c hc hn
    refine ⟨fun x => by rw [hc]; trivial, fun q => ?_⟩
    unfold Coop
    rw [hc, Part.some_inj]
    constructor
    · intro h
      by_contra hne
      by_cases h' : Encodable.encode q = Encodable.encode c ∧ Encodable.encode q ≠ n
      · exact hne (Encodable.encode_injective h'.1)
      · simp only [h', ↓reduceIte] at h
        exact absurd h (by decide)
    · rintro rfl
      simp [hn]
  obtain ⟨c₁, h₁⟩ := exists_copy_avoiding (Encodable.encode Code.zero + 1)
  -- one copy-cooperator, in either case
  obtain ⟨c, hc⟩ : ∃ c, CopyCooperator c := by
    by_cases h : Encodable.encode c₁ = Encodable.encode Code.zero + 1
    · obtain ⟨c', h'⟩ := exists_copy_avoiding (Encodable.encode Code.zero)
      by_cases h0 : Encodable.encode c' = Encodable.encode Code.zero
      · -- then c' = zero would output 1 on every input, but zero outputs 0
        have hz : c' = Code.zero := Encodable.encode_injective h0
        have := h' 0
        rw [hz] at this
        simp [eval] at this
        exact absurd this (by simp [pure, PFun.pure])
      · exact ⟨c', key _ c' h' h0⟩
    · exact ⟨c₁, key _ c₁ h₁ h⟩
  obtain ⟨c₂, h₂⟩ := exists_copy_avoiding (Encodable.encode c)
  have hne : Encodable.encode c₂ ≠ Encodable.encode c := by
    intro h
    have hcc : c₂ = c := Encodable.encode_injective h
    have h0 := (hc.2 c).2 rfl
    unfold Coop at h0
    rw [← hcc, h₂] at h0
    simp at h0
    exact h0 hcc
  exact ⟨c, c₂, hc, key _ c₂ h₂ hne, fun h => hne (by rw [h])⟩

/-- Mutual cooperation. -/
def Mutual (p q : Code) : Prop := Coop p q ∧ Coop q p

/-- **Proposition 2.** No program reaches mutual cooperation with two copy-cooperators that
have different sources. -/
theorem no_two_copy_cooperators {p c₁ c₂ : Code} (h₁ : CopyCooperator c₁)
    (h₂ : CopyCooperator c₂) (hne : c₁ ≠ c₂) : ¬ (Mutual p c₁ ∧ Mutual p c₂) := by
  rintro ⟨m₁, m₂⟩
  exact hne (((h₁.2 p).1 m₁.2).symm.trans ((h₂.2 p).1 m₂.2))

/-- The order of programs by the set of opponents with which they reach mutual cooperation
has no greatest element. -/
theorem no_best_cooperator :
    ¬ ∃ p : Code, ∀ p' q : Code, Total p' → Total q → Mutual p' q → Mutual p q := by
  rintro ⟨p, hp⟩
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := exists_two_copy_cooperators
  have m : ∀ c, CopyCooperator c → Mutual c c := fun c h => ⟨(h.2 c).2 rfl, (h.2 c).2 rfl⟩
  exact no_two_copy_cooperators h₁ h₂ hne
    ⟨hp c₁ c₁ h₁.1 h₁.1 (m c₁ h₁), hp c₂ c₂ h₂.1 h₂.1 (m c₂ h₂)⟩

end ProgramCooperation
