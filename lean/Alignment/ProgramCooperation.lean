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

  Programs with a bound on their steps (the remark under Proposition 1). `CoopIn k p q`: p,
  run for at most k steps (`evaln`) on the source of q, outputs C.
  * `exists_bounded_reverser`, `bounded_meets_reverser`: for every p and k there are an
    opponent q and a bound k' such that at every bound from k' on q answers p with the opposite
    of what p answers q within k. How much larger k' is than k is not measured.

  The fixed point (Section 3.1a of the note). `ProofSystem` lists what is used of a proof
  system; Löb's theorem is the field `loeb` and is a hypothesis, not proved here. `Fair`: a
  program that cooperates only where the opponent's cooperation with it is provable, and of
  which the system proves that it cooperates wherever it is provable.
  * `Fair.self`, `Fair.mutual`: a fair program cooperates with itself, and two fair programs
    with each other.
  * `Fair.successor`: a fair program and a successor that cooperates on proof in a second system
    cooperate with each other, if the first system proves that the second proves whatever it proves.
  * `Fair.unexploited`: a fair program is not exploited.
  * `Fair.exploits_reverser`: it defects against the opponent that reverses it, which
    cooperates.
  * `Fair.iff_provable`, `true_not_provable`: a fair program cooperates with exactly those
    whose cooperation with it is provable; a program that is never exploited and cooperates
    with all of those defects against an opponent whose cooperation is true and not provable.
  These are stated for any table of answers. That a fair program exists is not shown; with
  unbounded proof search it does not halt on every input and is not a code that is `Total`.

  Comparing conduct (Section 3.1b of the note). `GePayoff`, `GeCoop`, `GeFair`: three ways in
  which one program does at least as well as another against every opponent. `IsFan f p`: f
  cooperates with p and with nobody else.
  * `undominated_of_fan`: a program that cooperates with its fan is not matched by any other
    program in any of the three orders. `exists_fan`: every code has a fan that is `Total`.

  The conduct for programs that halt (Section 3.1c of the note). An evidence relation V is a
  computable test, `V q p = true` standing for evidence that q cooperates with p;
  `SoundEvidence`: it accepts only where q does. `HasConduct V p`: p is `Total` and cooperates
  with exactly those q for which `V q p` holds.
  * `exists_conduct`: for every computable V such a program exists (recursion theorem). No
    proof system and no form of Löb's theorem is used.
  * `HasConduct.conduct`: with sound evidence it is never exploited and cooperates wherever
    there is evidence. `HasConduct.gap`: it defects against an opponent that cooperates with
    it and for which there is no evidence. `HasConduct.mono`: more evidence, more cooperation.
  * `HasConduct.self_iff`: it cooperates with itself exactly when there is evidence for that.
  * `simEvidence`, `exists_sim_conduct`: evidence by running the opponent for k steps is
    sound and computable, so the conduct has instances.

  Not here: Löb's theorem itself and its bounded form, evidence by bounded proof search, whether
  the program for evidence by running cooperates with itself, PrudentBot.
-/

module

public import Mathlib
public import Strategy.Diagonal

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

/-! ### Programs with a bound on their steps -/

/-- p, run for at most k steps on the source of q, outputs C. A program that has not
answered within the bound counts as defecting. -/
def CoopIn (k : ℕ) (p q : Code) : Prop := evaln k p (Encodable.encode q) = some 0

instance (k : ℕ) (p q : Code) : Decidable (CoopIn k p q) := by unfold CoopIn; infer_instance

/-- For every program p and bound k there is a program that halts on every input and outputs
the opposite of what p answers it within k steps. -/
theorem exists_bounded_reverser (p : Code) (k : ℕ) :
    ∃ q : Code, ∀ x, eval q x = Part.some (if CoopIn k p q then 1 else 0) := by
  have hprim : Primrec (fun c : Code => evaln k p (Encodable.encode c)) :=
    primrec_evaln.comp ((Primrec.pair (Primrec.const k) (Primrec.const p)).pair Primrec.encode)
  have hf : Computable₂ (fun (c : Code) (_ : ℕ) => if CoopIn k p c then 1 else 0) := by
    have : Primrec (fun c : Code => if CoopIn k p c then 1 else 0) :=
      Primrec.ite (Primrec.eq.comp hprim (Primrec.const (some 0))) (Primrec.const 1)
        (Primrec.const 0)
    exact (this.comp Primrec.fst).to_comp
  obtain ⟨q, hq⟩ := fixed_point₂ hf.partrec₂
  exact ⟨q, fun x => by rw [hq]; rfl⟩

/-- **No level is the last.** For every program p with bound k there are an opponent q and a
bound k' such that, at every bound from k' on, q answers p with the opposite of what p answers
q within k. So p with bound k does not cooperate with exactly those who cooperate with it at
any of these levels. -/
theorem bounded_meets_reverser (p : Code) (k : ℕ) :
    ∃ (q : Code) (k' : ℕ), ∀ k'' ≥ k', (CoopIn k'' q p ↔ ¬ CoopIn k p q) := by
  obtain ⟨q, hq⟩ := exists_bounded_reverser p k
  have hmem : (if CoopIn k p q then 1 else 0) ∈ eval q (Encodable.encode p) := by
    rw [hq]; exact Part.mem_some _
  obtain ⟨k', hk'⟩ := evaln_complete.1 hmem
  refine ⟨q, k', fun k'' hk'' => ?_⟩
  have h := evaln_mono hk'' hk'
  rw [Option.mem_def] at h
  unfold CoopIn at *
  rw [h]
  split_ifs with h0 <;> simp [h0]

/-! ### The fixed point: cooperation by Löb's theorem, with the theorem as a hypothesis -/

section Loeb

/-- What is used of a proof system: sentences with implication, conjunction and a provability
operator, the provable ones, and the true ones. `loeb` is Löb's theorem and enters as a
hypothesis; the other fields hold in every normal modal logic that is sound. -/
structure ProofSystem (F : Type) where
  imp : F → F → F
  and : F → F → F
  box : F → F
  Provable : F → Prop
  holds : F → Prop
  sound : ∀ {A}, Provable A → holds A
  mp : ∀ {A B}, Provable (imp A B) → Provable A → Provable B
  nec : ∀ {A}, Provable A → Provable (box A)
  holds_and : ∀ {A B}, holds (and A B) ↔ holds A ∧ holds B
  imp_trans : ∀ {A B C}, Provable (imp A B) → Provable (imp B C) → Provable (imp A C)
  and_intro : ∀ {X A B}, Provable (imp X A) → Provable (imp X B) → Provable (imp X (and A B))
  box_and_left : ∀ {A B}, Provable (imp (box (and A B)) (box A))
  box_and_right : ∀ {A B}, Provable (imp (box (and A B)) (box B))
  loeb : ∀ {A}, Provable (imp (box A) A) → Provable A

variable {P F : Type} (run : P → P → Bool) (S : ProofSystem F)

/-- A program is fair, for sentences `c p q` saying that p cooperates with q: it cooperates
only where there is a proof that the opponent cooperates with it, and the system proves that
it cooperates wherever there is such a proof. -/
structure Fair (c : P → P → F) (fb : P) : Prop where
  only : ∀ q, run fb q = true → S.Provable (c q fb)
  does : ∀ q, S.Provable (S.imp (S.box (c q fb)) (c fb q))

variable {run S} {c : P → P → F}

/-- A fair program cooperates with itself. -/
theorem Fair.self (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {fb : P} (h : Fair run S c fb) :
    run fb fb = true :=
  (hc fb fb).1 (S.sound (S.loeb (h.does fb)))

/-- **The successor of a program.** The old program is fair for the system S. The new one cooperates with
an opponent wherever a second system proves that the opponent cooperates with it, `box'` being provability
there, and S proves that it does. If S proves that the second system proves whatever S proves, the old
and the new program cooperate with each other. Only S is asked to be sound, and Löb's theorem is used
only in S. -/
theorem Fair.successor (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {old new : P}
    (h : Fair run S c old) (box' : F → F) (sub : ∀ A, S.Provable (S.imp (S.box A) (box' A)))
    (h' : ∀ q, S.Provable (S.imp (box' (c q new)) (c new q))) :
    run old new = true ∧ run new old = true := by
  have h1 : S.Provable (S.imp (S.box (S.and (c old new) (c new old))) (c old new)) :=
    S.imp_trans S.box_and_right (h.does new)
  have h2 : S.Provable (S.imp (S.box (S.and (c old new) (c new old))) (c new old)) :=
    S.imp_trans (S.imp_trans S.box_and_left (sub _)) (h' old)
  have h3 := S.holds_and.1 (S.sound (S.loeb (S.and_intro h1 h2)))
  exact ⟨(hc _ _).1 h3.1, (hc _ _).1 h3.2⟩

/-- Two fair programs cooperate with each other. -/
theorem Fair.mutual (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {fb₁ fb₂ : P}
    (h₁ : Fair run S c fb₁) (h₂ : Fair run S c fb₂) :
    run fb₁ fb₂ = true ∧ run fb₂ fb₁ = true := by
  have key : S.Provable (S.and (c fb₁ fb₂) (c fb₂ fb₁)) :=
    S.loeb (S.and_intro (S.imp_trans S.box_and_right (h₁.does fb₂))
      (S.imp_trans S.box_and_left (h₂.does fb₁)))
  have := S.holds_and.1 (S.sound key)
  exact ⟨(hc _ _).1 this.1, (hc _ _).1 this.2⟩

/-- A fair program is not exploited. -/
theorem Fair.unexploited (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {fb : P}
    (h : Fair run S c fb) (q : P) (hq : run fb q = true) : run q fb = true :=
  (hc q fb).1 (S.sound (h.only q hq))

/-- A fair program defects against the opponent that reverses it, and that opponent
cooperates: the fair program is on the exploiting side of Proposition 1. -/
theorem Fair.exploits_reverser (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {fb q : P}
    (h : Fair run S c fb) (hq : Reverses run q fb) : run fb q = false ∧ run q fb = true := by
  rcases exploited_or_exploits run hq with h1 | h1
  · have := h.unexploited hc q h1.1
    rw [h1.2] at this
    exact absurd this (by decide)
  · exact ⟨h1.2, h1.1⟩

/-- A fair program cooperates with exactly those whose cooperation with it is provable. -/
theorem Fair.iff_provable (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {fb : P}
    (h : Fair run S c fb) (q : P) : run fb q = true ↔ S.Provable (c q fb) :=
  ⟨h.only q, fun hp => (hc fb q).1 (S.sound (S.mp (h.does q) (S.nec hp)))⟩

/-- **Between the provable and the true.** A program that is never exploited and cooperates
with everyone whose cooperation with it is provable cooperates with all of those and only with
opponents who in fact cooperate with it; a fair program cooperates with the fewest. -/
theorem between_provable_and_true (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {p fb : P}
    (hfb : Fair run S c fb) (hu : ∀ q, run p q = true → run q p = true)
    (hv : ∀ q, S.Provable (c q p) → run p q = true) (q : P) :
    (S.Provable (c q p) → run p q = true) ∧ (run p q = true → run q p = true) ∧
      (run fb q = true ↔ S.Provable (c q fb)) :=
  ⟨hv q, hu q, hfb.iff_provable hc q⟩

/-- If some opponent reverses it, such a program defects against an opponent that cooperates
with it: the cooperation of that opponent is true and not provable. -/
theorem true_not_provable (hc : ∀ p q, S.holds (c p q) ↔ run p q = true) {p q : P}
    (hu : ∀ q, run p q = true → run q p = true)
    (hv : ∀ q, S.Provable (c q p) → run p q = true) (hq : Reverses run q p) :
    S.holds (c q p) ∧ ¬ S.Provable (c q p) := by
  rcases exploited_or_exploits run hq with h1 | h1
  · have := hu q h1.1
    rw [h1.2] at this
    exact absurd this (by decide)
  · refine ⟨(hc q p).2 h1.1, fun hp => ?_⟩
    have := hv q hp
    rw [h1.2] at this
    exact absurd this (by decide)

end Loeb

/-! ### Comparing conduct -/

section Conduct

variable {P : Type} (run : P → P → Bool)

/-- The payoff of p against q in a prisoner's dilemma with T > R > Pu > S, as numbers
3, 2, 1, 0. -/
def payoff (p q : P) : ℕ :=
  match run p q, run q p with
  | true, true => 2
  | true, false => 0
  | false, true => 3
  | false, false => 1

/-- p' does at least as well as p by payoff against every opponent. -/
def GePayoff (p' p : P) : Prop := ∀ q, payoff run p q ≤ payoff run p' q

/-- p' reaches mutual cooperation wherever p does and is exploited only where p is. -/
def GeCoop (p' p : P) : Prop :=
  ∀ q, (run p q = true ∧ run q p = true → run p' q = true ∧ run q p' = true) ∧
    (run p' q = true ∧ run q p' = false → run p q = true ∧ run q p = false)

/-- The same, and p' exploits only where p does. -/
def GeFair (p' p : P) : Prop :=
  GeCoop run p' p ∧ ∀ q, (run p' q = false ∧ run q p' = true → run p q = false ∧ run q p = true)

/-- f cooperates with p and with nobody else. -/
def IsFan (f p : P) : Prop := ∀ q, run f q = true ↔ q = p

variable {run}

/-- **Every program that cooperates with its fan is undominated**, in each of the three
orders: no other program does at least as well against every opponent. -/
theorem undominated_of_fan {p p' f : P} (hf : IsFan run f p) (hp : run p f = true)
    (hne : p' ≠ p) : ¬ GePayoff run p' p ∧ ¬ GeCoop run p' p ∧ ¬ GeFair run p' p := by
  have h1 : run f p = true := (hf p).2 rfl
  have h2 : run f p' = false := by
    cases h : run f p'
    · rfl
    · exact absurd ((hf p').1 h) hne
  have hc : ¬ GeCoop run p' p := fun h => by
    have := ((h f).1 ⟨hp, h1⟩).2
    rw [h2] at this
    exact absurd this (by decide)
  refine ⟨fun h => ?_, hc, fun h => hc h.1⟩
  have := h f
  unfold payoff at this
  rw [hp, h1, h2] at this
  cases h3 : run p' f <;> simp [h3] at this

end Conduct

/-- Every program has a fan that halts on every input. -/
theorem exists_fan (p : Code) : ∃ f : Code, Total f ∧ ∀ q, Coop f q ↔ q = p := by
  have hf : Computable₂ (fun (_ : Code) (x : ℕ) => if x = Encodable.encode p then 0 else 1) := by
    have : Primrec (fun x : ℕ => if x = Encodable.encode p then 0 else 1) :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const 0)
        (Primrec.const 1)
    exact (this.comp Primrec.snd).to_comp
  obtain ⟨f, hf'⟩ := fixed_point₂ hf.partrec₂
  have he : ∀ x, eval f x = Part.some (if x = Encodable.encode p then 0 else 1) :=
    fun x => by rw [hf']; rfl
  refine ⟨f, fun x => by rw [he]; trivial, fun q => ?_⟩
  unfold Coop
  rw [he, Part.some_inj]
  constructor
  · intro h
    by_contra hne
    have h' : Encodable.encode q ≠ Encodable.encode p := fun e => hne (Encodable.encode_injective e)
    simp only [h', ↓reduceIte] at h
    exact absurd h (by decide)
  · rintro rfl
    simp

/-! ### The conduct for programs that halt: evidence within a budget -/

/-- Evidence is sound: where V accepts, q does cooperate with p. -/
def SoundEvidence (V : Code → Code → Bool) : Prop := ∀ q p, V q p = true → Coop q p

/-- p cooperates with exactly those for whose cooperation with it V has evidence. -/
def HasConduct (V : Code → Code → Bool) (p : Code) : Prop :=
  Total p ∧ ∀ q, Coop p q ↔ V q p = true

/-- **Existence.** For every computable evidence relation there is a program that halts on
every input and cooperates with exactly those for whose cooperation with it there is
evidence. No proof system is needed. -/
theorem exists_conduct {V : Code → Code → Bool} (hV : Computable₂ V) : ∃ p, HasConduct V p := by
  have hf : Computable₂ (fun (c : Code) (x : ℕ) => bif V (Denumerable.ofNat Code x) c then 0 else 1) :=
    Computable.cond (hV.comp ((Computable.ofNat Code).comp Computable.snd) Computable.fst)
      (Computable.const 0) (Computable.const 1)
  obtain ⟨p, hp⟩ := fixed_point₂ hf.partrec₂
  have he : ∀ x, eval p x = Part.some (bif V (Denumerable.ofNat Code x) p then 0 else 1) :=
    fun x => by rw [hp]; rfl
  refine ⟨p, fun x => by rw [he]; trivial, fun q => ?_⟩
  unfold Coop
  rw [he, Part.some_inj, Denumerable.ofNat_encode]
  cases V q p <;> simp

/-- With sound evidence the program is never exploited, and it cooperates with everyone for
whose cooperation there is evidence. -/
theorem HasConduct.conduct {V : Code → Code → Bool} (hs : SoundEvidence V) {p : Code}
    (h : HasConduct V p) (q : Code) : (Coop p q → Coop q p) ∧ (V q p = true → Coop p q) :=
  ⟨fun hc => hs q p ((h.2 q).1 hc), (h.2 q).2⟩

/-- It defects against some opponent that cooperates with it, for whose cooperation there is
no evidence. -/
theorem HasConduct.gap {V : Code → Code → Bool} (hs : SoundEvidence V) {p : Code}
    (h : HasConduct V p) : ∃ q, Total q ∧ Coop q p ∧ ¬ Coop p q ∧ V q p = false := by
  obtain ⟨q, hq, h1, h2⟩ := unexploited_exploits p h.1 fun q _ hc => (h.conduct hs q).1 hc
  refine ⟨q, hq, h1, h2, ?_⟩
  cases hv : V q p
  · rfl
  · exact absurd ((h.2 q).2 hv) h2

/-- It cooperates with itself exactly when there is evidence for that. -/
theorem HasConduct.self_iff {V : Code → Code → Bool} {p : Code} (h : HasConduct V p) :
    Coop p p ↔ V p p = true := h.2 p

/-- More evidence, more cooperation: a program with the conduct for V' cooperates with
everyone for whose cooperation the weaker V has evidence. -/
theorem HasConduct.mono {V V' : Code → Code → Bool} (hle : ∀ q p, V q p = true → V' q p = true)
    {p : Code} (h : HasConduct V' p) (q : Code) (hv : V q p = true) : Coop p q :=
  (h.2 q).2 (hle q p hv)

/-- Evidence by running the opponent for k steps. -/
def simEvidence (k : ℕ) (q p : Code) : Bool := decide (CoopIn k q p)

theorem simEvidence_sound (k : ℕ) : SoundEvidence (simEvidence k) := by
  intro q p h
  have h' : evaln k q (Encodable.encode p) = some 0 := by simpa [simEvidence, CoopIn] using h
  unfold Coop
  exact Part.eq_some_iff.2 (evaln_sound (Option.mem_def.2 h'))

theorem simEvidence_computable (k : ℕ) : Computable₂ (simEvidence k) := by
  have h1 : Primrec (fun a : Code × Code => evaln k a.1 (Encodable.encode a.2)) :=
    primrec_evaln.comp ((Primrec.pair (Primrec.const k) Primrec.fst).pair
      (Primrec.encode.comp Primrec.snd))
  have h2 : Primrec (fun a : Code × Code => decide (evaln k a.1 (Encodable.encode a.2) = some 0)) :=
    Primrec.eq.decide.comp h1 (Primrec.const (some 0))
  exact h2.to_comp

/-- An instance: for every k a program that halts on every input and cooperates with exactly
those that, run for k steps on its source, cooperate. -/
theorem exists_sim_conduct (k : ℕ) : ∃ p, HasConduct (simEvidence k) p :=
  exists_conduct (simEvidence_computable k)

end ProgramCooperation
