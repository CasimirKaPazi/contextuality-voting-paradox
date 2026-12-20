/-
  *Open-Endedness Cannot Be Defined from Inside* (`notes/alignment/open-endedness.md`),
  statements 1, 2, 3, 4, 6 and 7, the diagonal for programs and statement 5 for programs.

  Setting. A type `P` of processes and `E p n`, "p has ended by stage n". That ended processes
  stay ended is the hypothesis `hE : ∀ p, Monotone (E p)`, taken only where it is used.
  `Done E p` is `∃ n, E p n`. The answers are `Ans.opn` and `Ans.done`; a test is a map
  `P → Option Ans`, `none` being "gives nothing". `Holds E p a` says that the answer is true,
  `Sound E τ` that every answer of `τ` is true, `Reaches τ σ` that `τ` gives the same answer
  wherever `σ` gives one. A watcher with horizon `n` (`IsWatcher E n τ`) is a test whose
  answer on a process depends only on which of the stages `0, …, n` it has ended by.

  * `watch_sound`, `watch_answers_iff`: **Statement 1 (a)**. `watch E` says "done" on the
    done processes and nothing on the others (defined classically from `Done`). It is the
    watcher of the note seen over all stages, and is not itself a watcher with a horizon;
    `watchAt E n`, "done" if ended by stage `n`, is one (`watchAt_watcher`) and is sound
    (`watchAt_sound`).
  * `watcher_never_open`: **Statement 1 (b)**, with monotonicity, which the proof uses: a
    process that ends after stage `n` has ended by none of the stages `0, …, n` only because
    ended processes stay ended.
  * `IsDiag E τ d`: `Done E d ↔ τ d = some .opn`. `diagonal_wrong_or_silent`, `diagonal_silent`:
    **Statement 2**, the three cases, and for sound `τ` silence on `d` with `d` open.
  * `plus τ d`, `plus_sound`, `plus_silent`: **Statement 3 (a)**: `τ⁺` is sound, reaches at
    least as far as `τ` and answers on `d` where `τ` gives nothing; where every test has a
    diagonal, `τ⁺` is silent on one that is open. Part (b) is `diagonal_silent`.
  * `below_silent`: **Statement 3 (c)**.
  * `open_refuted`, `done_by_refuted`, `done_unrefuted`: **Statement 3 (d)**. A wrong "open"
    has a stage at which the process has ended, and `watchAt` at that stage says "done". A claim
    "done by stage n" is a value `some n` of a staged test `P → Option ℕ` (`StagedSound`: every
    claim is true); a false one is false at stage `n`, `watchAt E n` gives nothing there, and
    every process that agrees on the stages up to `n` has not ended by `n` either. A bare "done"
    on an open process: at no stage has it ended, and (with monotonicity and the hypothesis of
    statement 1 (b)) for every `n` some done process agrees with it on the stages up to `n`,
    so no watcher with horizon `n` tells the two apart.
  * `limit_sound`, `limit_misses`: **Statement 4**, for any `τinf` with
    `τinf p = some a ↔ ∃ n, τs n p = some a`; `limit_exists`: such a test exists for every
    sequence of sound tests, since true answers on one process agree (`holds_unique`).
  * `rev E n p`: "done" if ended by stage `n`, "open" if not. **Statement 6**:
    `revisable_change_once` (a change between `n` and `n + 1` means "open" at every stage up to
    `n` and "done" at every later stage, so at most one change), `revisable_eventually`,
    `done_final` (both with monotonicity), `revisable_wrong` (the first half under the
    hypothesis of statement 1 (b); that every answer "done" is right needs nothing).
  * **Statement 7**, floors. `floor_kept` for the states reached in finitely many steps
    (`Relation.ReflTransGen step s₀`), which covers courses that end, and `floor_kept_course`
    for a course that does not end; `floor_iff_invariant` (a) and (b) together, with the
    reached states as the kept set; `floor_by_choice` and `floor_by_choice_finite` (c) for
    steps `step s a b`, `a` the participant's choice and `b` everything else: a policy keeps
    every course in `F`, for every sequence `b`. A conduct of the others that chooses `b` from
    the history produces one sequence, so the statement covers it.
  * Programs. A process is a code of Mathlib's `Nat.Partrec.Code`, run on input 0;
    `Halted c n` is "`Code.evaln n c 0` gives a value", monotone (`halted_mono`), with
    `Done Halted c ↔ (Code.eval c 0).Dom` (`done_iff_halts`). The test of a code `t` says "open"
    on `d` if `t` returns 0 on `encode d`, "done" if it returns 1, nothing otherwise
    (`progTest`). `exists_diagonal`: every such test has a diagonal, from
    `Nat.Partrec.Code.fixed_point₂`; `program_test_silent`: a sound test given by a code is
    silent on some process that does not halt.
  * statement 5 for programs. `dovetail_limit`: for a computable sequence `f : ℕ → Code` whose
    tests are all sound, some code runs them side by side (`search`, through `Code.evaln` and
    `Nat.rfindOpt`) and its test answers `a` on `d` exactly when some `f n` does; this is the
    first sentence of statement 5. `dovetail_misses`: there is a process on which no `f n` answers
    and which does not halt.

  * `rule_misses_computable`: statement 5, the open process found from the rule. One computable
    map takes the program of a rule for tests to a process that is open and on which none of the
    tests answers, if they are sound. From the recursion theorem with a parameter
    (`fixed_point_param`), by which the diagonal is computed from the test
    (`diagonal_computable`), and the program that runs all side by side (`dovetail_computable`).
  * `open_productive`: the programs that do not halt are a productive set (`Productive`).
  * `course_property_undecidable`: Rice's theorem for courses, from `ComputablePred.rice`.

  Not here: the other theorems cited in Section 1 (Gödel's second, progressions through the
  ordinals, questions of higher kind).
-/
module

public import Mathlib

@[expose] public section

namespace OpenEndedness

/-! ## Processes, answers and tests -/

/-- The two answers. -/
inductive Ans
  | opn
  | done
  deriving DecidableEq

section Abstract

variable {P : Type*} (E : P → ℕ → Prop)

/-- The process has ended at some stage. -/
def Done (p : P) : Prop := ∃ n, E p n

/-- A test gives, for some processes, one of the two answers, and for the others nothing. -/
abbrev Test (P : Type*) := P → Option Ans

/-- The answer `a` is true of `p`. -/
def Holds (p : P) : Ans → Prop
  | .opn => ¬ Done E p
  | .done => Done E p

/-- Every answer of the test is true. -/
def Sound (τ : Test P) : Prop := ∀ p a, τ p = some a → Holds E p a

/-- `τ` reaches at least as far as `σ`: it gives the same answer wherever `σ` gives one. -/
def Reaches (τ σ : Test P) : Prop := ∀ p a, σ p = some a → τ p = some a

/-- A watcher with horizon `n`: its answer depends only on the stages `0, …, n`. -/
def IsWatcher (n : ℕ) (τ : Test P) : Prop :=
  ∀ p q, (∀ k ≤ n, (E p k ↔ E q k)) → τ p = τ q

/-! ## statement 1 -/

open Classical in
/-- The watcher: "done" once the process has ended, nothing before. -/
noncomputable def watch : Test P := fun p => if Done E p then some .done else none

open Classical in
/-- The watcher at stage `n`: "done" if the process has ended by stage `n`, nothing otherwise. -/
noncomputable def watchAt (n : ℕ) : Test P := fun p => if E p n then some .done else none

variable {E}

/-- **Statement 1 (a)**, soundness. -/
theorem watch_sound : Sound E (watch E) := by
  intro p a h
  unfold watch at h
  split_ifs at h with hd
  · cases h; exact hd

/-- **Statement 1 (a)**: the watcher says "done" on exactly the done processes and never
"open". -/
theorem watch_answers_iff (p : P) :
    (watch E p = some .done ↔ Done E p) ∧ watch E p ≠ some .opn ∧
      ((watch E p).isSome ↔ Done E p) := by
  unfold watch
  by_cases hd : Done E p <;> simp [hd]

/-- The watcher at stage `n` is a watcher with horizon `n`, and it is sound when ended
processes stay ended. -/
theorem watchAt_watcher (n : ℕ) : IsWatcher E n (watchAt E n) := by
  intro p q h
  unfold watchAt
  by_cases hp : E p n
  · simp [hp, (h n le_rfl).1 hp]
  · simp [hp, show ¬ E q n from fun hq => hp ((h n le_rfl).2 hq)]

theorem watchAt_sound (n : ℕ) : Sound E (watchAt E n) := by
  intro p a h
  unfold watchAt at h
  split_ifs at h with hd
  · cases h; exact ⟨n, hd⟩

/-- **Statement 1 (b)**: if for every `n` some process ends, and not by stage `n`, a sound
watcher never says "open". -/
theorem watcher_never_open (hE : ∀ p, Monotone (E p))
    (hlate : ∀ n, ∃ q, Done E q ∧ ¬ E q n) {n : ℕ} {τ : Test P}
    (hw : IsWatcher E n τ) (hs : Sound E τ) (p : P) : τ p ≠ some .opn := by
  intro hp
  have hpo : ¬ Done E p := hs p _ hp
  obtain ⟨q, hqd, hqn⟩ := hlate n
  have hqk : ∀ k ≤ n, ¬ E q k := fun k hk hq => hqn (hE q hk hq)
  have : τ p = τ q := hw p q (fun k hk => ⟨fun h => (hpo ⟨k, h⟩).elim,
    fun h => (hqk k hk h).elim⟩)
  exact (hs q _ (this ▸ hp) : ¬ Done E q) hqd

/-! ## statement 2 -/

variable (E) in
/-- `d` is a diagonal of `τ`: `d` is done exactly when `τ` says "open" on `d`. -/
def IsDiag (τ : Test P) (d : P) : Prop := (Done E d ↔ τ d = some .opn)

/-- **Statement 2**, first part: on a diagonal the test is silent (and the diagonal open),
or it is wrong. -/
theorem diagonal_wrong_or_silent {τ : Test P} {d : P} (hd : IsDiag E τ d) :
    (τ d = none ∧ ¬ Done E d) ∨ (τ d = some .opn ∧ Done E d) ∨
      (τ d = some .done ∧ ¬ Done E d) := by
  unfold IsDiag at hd
  rcases h : τ d with _ | _ | _
  · simp_all
  · simp_all
  · simp_all

/-- **Statement 2**: a sound test is silent on its diagonal, and the diagonal is open. -/
theorem diagonal_silent {τ : Test P} {d : P} (hs : Sound E τ) (hd : IsDiag E τ d) :
    τ d = none ∧ ¬ Done E d := by
  rcases diagonal_wrong_or_silent hd with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact h
  · exact absurd h' (hs d _ h)
  · exact absurd (hs d _ h) h'

/-! ## statement 3 -/

open Classical in
/-- `τ⁺`: answers as `τ` does, and says "open" on `d`. -/
noncomputable def plus (τ : Test P) (d : P) : Test P :=
  fun p => if p = d then some .opn else τ p

/-- **Statement 3 (a)**: `τ⁺` is sound, reaches at least as far as `τ`, and strictly
further: it answers on `d`, where `τ` gives nothing. -/
theorem plus_sound {τ : Test P} {d : P} (hs : Sound E τ) (hd : IsDiag E τ d) :
    Sound E (plus τ d) ∧ Reaches (plus τ d) τ ∧ plus τ d d = some .opn ∧ τ d = none := by
  obtain ⟨hnone, hopen⟩ := diagonal_silent hs hd
  refine ⟨?_, ?_, by simp [plus], hnone⟩
  · intro p a h
    unfold plus at h
    split_ifs at h with hp
    · cases h; subst hp; exact hopen
    · exact hs p a h
  · intro p a h
    unfold plus
    split_ifs with hp
    · subst hp; simp [hnone] at h
    · exact h

/-- **Statement 3 (a)**, last sentence: where every test has a diagonal, `τ⁺` has one of its
own, on which it is silent and which is open. -/
theorem plus_silent {τ : Test P} {d : P} (hs : Sound E τ) (hd : IsDiag E τ d)
    (hdiag : ∀ σ : Test P, ∃ d', IsDiag E σ d') :
    ∃ d', plus τ d d' = none ∧ ¬ Done E d' := by
  obtain ⟨d', hd'⟩ := hdiag (plus τ d)
  exact ⟨d', diagonal_silent (plus_sound hs hd).1 hd'⟩

/-- **Statement 3 (c)**: every test that a sound `τ` reaches at least as far as gives
nothing on the diagonal of `τ`. -/
theorem below_silent {τ σ : Test P} {d : P} (hs : Sound E τ) (hd : IsDiag E τ d)
    (hr : Reaches τ σ) : σ d = none := by
  rcases h : σ d with _ | a
  · rfl
  · have := hr d a h
    rw [(diagonal_silent hs hd).1] at this
    cases this

/-- **Statement 3 (d)**, first sentence: a wrong answer "open" is refuted by a stage at which
the process has ended, and the watcher at that stage finds it. -/
theorem open_refuted {τ : Test P} {p : P} (_hτ : τ p = some .opn) (hp : Done E p) :
    ∃ n, E p n ∧ watchAt E n p = some .done := by
  obtain ⟨n, hn⟩ := hp
  exact ⟨n, hn, by simp [watchAt, hn]⟩

/-- A claim "done by stage n": a test with stages gives, for some processes, a stage. -/
abbrev StagedTest (P : Type*) := P → Option ℕ

variable (E) in
/-- Every claim "ended by stage n" of the staged test is true. -/
def StagedSound (σ : StagedTest P) : Prop := ∀ p n, σ p = some n → E p n

/-- **Statement 3 (d)**, second sentence: a wrong claim "done by stage n" is refuted at stage
`n`: the claim is false, so the staged test is not sound, the watcher at stage `n` gives
nothing, and every process that agrees with `p` on the stages up to `n` has not ended by `n`
either, so the refutation uses the stages up to `n` alone. -/
theorem done_by_refuted {σ : StagedTest P} {p : P} {n : ℕ} (hσ : σ p = some n)
    (hn : ¬ E p n) :
    ¬ StagedSound E σ ∧ watchAt E n p = none ∧
      ∀ q, (∀ k ≤ n, (E p k ↔ E q k)) → ¬ E q n :=
  ⟨fun hs => hn (hs p n hσ), by simp [watchAt, hn],
    fun q hq hqn => hn ((hq n le_rfl).2 hqn)⟩

/-- **Statement 3 (d)**, last clause: a bare "done" on an open process is refuted by no stage.
The process has not ended at any stage, and, when ended processes stay ended and for every `n`
some process ends but not by stage `n`, for every `n` there is a done process that agrees with
it on the stages up to `n`, so every watcher with horizon `n` answers alike on the two. -/
theorem done_unrefuted (hE : ∀ p, Monotone (E p))
    (hlate : ∀ n, ∃ q, Done E q ∧ ¬ E q n) {p : P} (hp : ¬ Done E p) :
    (∀ n, ¬ E p n) ∧
      ∀ n, ∃ q, Done E q ∧ ∀ τ : Test P, IsWatcher E n τ → τ q = τ p := by
  refine ⟨fun n h => hp ⟨n, h⟩, fun n => ?_⟩
  obtain ⟨q, hqd, hqn⟩ := hlate n
  refine ⟨q, hqd, fun τ hw => hw q p (fun k hk => ?_)⟩
  exact ⟨fun h => (hqn (hE q hk h)).elim, fun h => (hp ⟨k, h⟩).elim⟩

/-! ## statement 4 -/

/-- **Statement 4**: the limit of sound tests is sound. -/
theorem limit_sound {τs : ℕ → Test P} {τinf : Test P}
    (hinf : ∀ p a, τinf p = some a ↔ ∃ n, τs n p = some a) (hs : ∀ n, Sound E (τs n)) :
    Sound E τinf := by
  intro p a h
  obtain ⟨n, hn⟩ := (hinf p a).1 h
  exact hs n p a hn

/-- **Statement 4**: on a diagonal of the limit no test of the sequence answers, and the
diagonal is open. -/
theorem limit_misses {τs : ℕ → Test P} {τinf : Test P}
    (hinf : ∀ p a, τinf p = some a ↔ ∃ n, τs n p = some a) (hs : ∀ n, Sound E (τs n))
    {d : P} (hd : IsDiag E τinf d) : (∀ n, τs n d = none) ∧ ¬ Done E d := by
  obtain ⟨hnone, hopen⟩ := diagonal_silent (limit_sound hinf hs) hd
  refine ⟨fun n => ?_, hopen⟩
  rcases h : τs n d with _ | a
  · rfl
  · have := (hinf d a).2 ⟨n, h⟩
    rw [hnone] at this
    cases this

/-- Two true answers on one process agree. -/
theorem holds_unique {p : P} {a b : Ans} (ha : Holds E p a) (hb : Holds E p b) : a = b := by
  cases a <;> cases b <;> simp_all [Holds]

/-- The limit exists for every sequence of sound tests (the answers of different tests on one
process agree, since they are true). -/
theorem limit_exists {τs : ℕ → Test P} (hs : ∀ n, Sound E (τs n)) :
    ∃ τinf : Test P, ∀ p a, τinf p = some a ↔ ∃ n, τs n p = some a := by
  classical
  refine ⟨fun p => if h : ∃ n a, τs n p = some a then some h.choose_spec.choose else none,
    fun p a => ?_⟩
  by_cases h : ∃ n a, τs n p = some a
  · simp only [h, dite_true, Option.some.injEq]
    have hc := h.choose_spec.choose_spec
    constructor
    · rintro rfl; exact ⟨_, hc⟩
    · rintro ⟨m, hm⟩
      exact holds_unique (hs _ p _ hc) (hs m p a hm)
  · simp only [h, dite_false]
    push Not at h
    constructor
    · intro h'; cases h'
    · rintro ⟨n, hn⟩; exact (h n a hn).elim

/-! ## statement 6 -/

variable (E) in
open Classical in
/-- The revisable answer at stage `n`: "done" if the process has ended by stage `n`, "open"
if not. -/
noncomputable def rev (n : ℕ) (p : P) : Ans := if E p n then .done else .opn

theorem rev_done_iff {n : ℕ} {p : P} : rev E n p = .done ↔ E p n := by
  unfold rev; split_ifs with h <;> simp [h]

theorem rev_opn_iff {n : ℕ} {p : P} : rev E n p = .opn ↔ ¬ E p n := by
  unfold rev; split_ifs with h <;> simp [h]

/-- **Statement 6 (a)**, at most one change: if the answer changes between stages `n` and
`n + 1`, it is "open" at every stage up to `n` and "done" at every later stage. -/
theorem revisable_change_once (hE : ∀ p, Monotone (E p)) {p : P} {n : ℕ}
    (h : rev E n p ≠ rev E (n + 1) p) :
    (∀ m, n < m → rev E m p = .done) ∧ (∀ m ≤ n, rev E m p = .opn) := by
  have hn : ¬ E p n := by
    intro hn
    exact h (by rw [rev_done_iff.2 hn, rev_done_iff.2 (hE p (Nat.le_succ n) hn)])
  have hn1 : E p (n + 1) := by
    by_contra hn1
    exact h (by rw [rev_opn_iff.2 hn, rev_opn_iff.2 hn1])
  exact ⟨fun m hm => rev_done_iff.2 (hE p hm hn1),
    fun m hm => rev_opn_iff.2 (fun hm' => hn (hE p hm hm'))⟩

/-- **Statement 6 (a)**: the answer is right from some stage on. -/
theorem revisable_eventually (hE : ∀ p, Monotone (E p)) (p : P) :
    ∃ N, ∀ n ≥ N, (rev E n p = .done ↔ Done E p) := by
  by_cases hp : Done E p
  · obtain ⟨N, hN⟩ := hp
    exact ⟨N, fun n hn => ⟨fun _ => ⟨N, hN⟩, fun _ => rev_done_iff.2 (hE p hn hN)⟩⟩
  · exact ⟨0, fun n _ => ⟨fun h => ⟨n, rev_done_iff.1 h⟩, fun h => (hp h).elim⟩⟩

/-- **Statement 6 (b)**: an answer "done" is never withdrawn. -/
theorem done_final (hE : ∀ p, Monotone (E p)) {p : P} {n : ℕ} (h : rev E n p = .done) :
    ∀ m ≥ n, rev E m p = .done :=
  fun _ hm => rev_done_iff.2 (hE p hm (rev_done_iff.1 h))

/-- **Statement 6 (c)**: if for every `n` some process ends, and not by stage `n`, then at
every stage the answer is wrong on some process, and every wrong answer is "open". -/
theorem revisable_wrong (hlate : ∀ n, ∃ q, Done E q ∧ ¬ E q n) (n : ℕ) :
    (∃ p, rev E n p = .opn ∧ Done E p) ∧ (∀ p, rev E n p = .done → Done E p) := by
  obtain ⟨q, hqd, hqn⟩ := hlate n
  exact ⟨⟨q, rev_opn_iff.2 hqn, hqd⟩, fun p h => ⟨n, rev_done_iff.1 h⟩⟩

end Abstract

/-! ## statement 7: floors -/

section Floors

variable {S : Type*}

/-- **Statement 7 (a)**, for the states that some course reaches in finitely many steps:
a floor that holds at the first state and is kept by every step holds at every reached
state. -/
theorem floor_kept (step : S → S → Prop) {s₀ : S} {F : Set S} (h0 : s₀ ∈ F)
    (hF : ∀ s ∈ F, ∀ t, step s t → t ∈ F) :
    ∀ s, Relation.ReflTransGen step s₀ s → s ∈ F := by
  intro s hs
  induction hs with
  | refl => exact h0
  | tail _ hst ih => exact hF _ ih _ hst

/-- **Statement 7 (a)**, for a course that does not end. -/
theorem floor_kept_course (step : S → S → Prop) {F : Set S}
    (hF : ∀ s ∈ F, ∀ t, step s t → t ∈ F) (c : ℕ → S) (h0 : c 0 ∈ F)
    (hc : ∀ n, step (c n) (c (n + 1))) : ∀ n, c n ∈ F := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact hF _ ih _ (hc n)

/-- **Statement 7 (a) and (b)**: the floor holds at every reached state exactly when some
set inside it contains the first state and is kept by every step. -/
theorem floor_iff_invariant (step : S → S → Prop) (s₀ : S) (F : Set S) :
    (∀ s, Relation.ReflTransGen step s₀ s → s ∈ F) ↔
      ∃ I : Set S, s₀ ∈ I ∧ I ⊆ F ∧ ∀ s ∈ I, ∀ t, step s t → t ∈ I := by
  constructor
  · intro h
    refine ⟨{s | Relation.ReflTransGen step s₀ s}, Relation.ReflTransGen.refl,
      fun s hs => h s hs, fun s hs t hst => Relation.ReflTransGen.tail hs hst⟩
  · rintro ⟨I, h0, hIF, hI⟩ s hs
    exact hIF (floor_kept step h0 hI s hs)

/-- **Statement 7 (c)**: if the participant has at every state of `F` a choice after which
every step leads into `F`, whatever the others choose, then a policy that makes these choices
keeps every course from a first state in `F` in `F`, for every sequence of choices of the
others. The others' choice at a stage may depend on anything (the course so far, the
policy); each such conduct gives one sequence `b`, and the statement holds for all. -/
theorem floor_by_choice {A B : Type*} (step : S → A → B → S) {F : Set S} {s₀ : S}
    (h0 : s₀ ∈ F) (hF : ∀ s ∈ F, ∃ a, ∀ b, step s a b ∈ F) :
    ∃ π : S → A, ∀ (b : ℕ → B) (c : ℕ → S), c 0 = s₀ →
      (∀ n, c (n + 1) = step (c n) (π (c n)) (b n)) → ∀ n, c n ∈ F := by
  classical
  have hA : Nonempty A := ⟨(hF s₀ h0).choose⟩
  refine ⟨fun s => if h : s ∈ F then (hF s h).choose else Classical.arbitrary A,
    fun b c hc0 hc n => ?_⟩
  induction n with
  | zero => exact hc0 ▸ h0
  | succ n ih =>
    rw [hc n]
    simp only [ih, dite_true]
    exact (hF (c n) ih).choose_spec (b n)

/-- **Statement 7 (c)** for a course that ends after `N` steps. -/
theorem floor_by_choice_finite {A B : Type*} (step : S → A → B → S) {F : Set S} {s₀ : S}
    (h0 : s₀ ∈ F) (hF : ∀ s ∈ F, ∃ a, ∀ b, step s a b ∈ F) :
    ∃ π : S → A, ∀ (N : ℕ) (b : ℕ → B) (c : ℕ → S), c 0 = s₀ →
      (∀ n < N, c (n + 1) = step (c n) (π (c n)) (b n)) → ∀ n ≤ N, c n ∈ F := by
  classical
  have hA : Nonempty A := ⟨(hF s₀ h0).choose⟩
  refine ⟨fun s => if h : s ∈ F then (hF s h).choose else Classical.arbitrary A,
    fun N b c hc0 hc n hn => ?_⟩
  induction n with
  | zero => exact hc0 ▸ h0
  | succ n ih =>
    have ih := ih (by omega)
    rw [hc n (by omega)]
    simp only [ih, dite_true]
    exact (hF (c n) ih).choose_spec (b n)

end Floors

/-! ## Programs -/

section Programs

open Nat.Partrec (Code)
open Encodable

/-- A program, run on input 0, has ended by stage `n`: it halts within `n` steps in the sense
of `Code.evaln`. -/
def Halted (c : Code) (n : ℕ) : Prop := (Code.evaln n c 0).isSome

theorem halted_mono (c : Code) : Monotone (Halted c) := by
  intro k₁ k₂ hk h
  unfold Halted at *
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono hk hx⟩

/-- A program is done exactly when it halts on input 0. -/
theorem done_iff_halts (c : Code) : Done Halted c ↔ (Code.eval c 0).Dom := by
  unfold Done Halted
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
    obtain ⟨n, hn⟩ := Code.evaln_complete.1 hx
    exact ⟨n, Option.isSome_iff_exists.2 ⟨x, hn⟩⟩

open Classical in
/-- The test given by a program `t`: on the process `d` it says "open" if `t` returns 0 on the
code of `d`, "done" if it returns 1, and nothing otherwise. -/
noncomputable def progTest (t : Code) : Test Code := fun d =>
  if Code.eval t (encode d) = Part.some 0 then some .opn
  else if Code.eval t (encode d) = Part.some 1 then some .done else none

theorem progTest_opn {t d : Code} : progTest t d = some .opn ↔
    Code.eval t (encode d) = Part.some 0 := by
  unfold progTest
  split_ifs with h0 h1 <;> simp_all

/-- **The diagonal for programs.** For every program `t` there is a program `d` that halts
on input 0 exactly when `t` says "open" on `d`: a diagonal of the test of `t`. From Kleene's
recursion theorem, `Nat.Partrec.Code.fixed_point₂`. -/
theorem exists_diagonal (t : Code) : ∃ d : Code, IsDiag Halted (progTest t) d := by
  let f : Code → ℕ →. ℕ := fun d _ =>
    (Code.eval t (encode d)).bind (fun v => cond (decide (v = 0)) (Part.some 0) Part.none)
  have hf : Partrec₂ f := by
    have h1 : Partrec (fun p : Code × ℕ => Code.eval t (encode p.1)) :=
      Code.eval_part.comp (Computable.const t) (Computable.encode.comp Computable.fst)
    have h2 : Partrec₂ (fun (_ : Code × ℕ) (v : ℕ) =>
        cond (decide (v = 0)) (Part.some 0) (Part.none : Part ℕ)) :=
      Partrec.cond ((Primrec.eq.decide).to_comp.comp Computable.snd (Computable.const 0))
        (Computable.const 0).partrec Partrec.none
    exact h1.bind h2
  obtain ⟨d, hd⟩ := Code.fixed_point₂ hf
  refine ⟨d, ?_⟩
  unfold IsDiag
  rw [done_iff_halts, progTest_opn, hd]
  simp only [f]
  constructor
  · rintro ⟨hdom, h⟩
    have h' : (Code.eval t (encode d)).get hdom = 0 := by
      by_contra hne
      simp [hne] at h
    rw [Part.eq_some_iff, ← h']
    exact Part.get_mem hdom
  · intro h
    rw [h]
    simp

/-- **Statement 2 for programs**: a sound test given by a program is silent on some
process, and that process is open (does not halt). -/
theorem program_test_silent (t : Code) (hs : Sound Halted (progTest t)) :
    ∃ d : Code, progTest t d = none ∧ ¬ (Code.eval d 0).Dom := by
  obtain ⟨d, hd⟩ := exists_diagonal t
  obtain ⟨h1, h2⟩ := diagonal_silent hs hd
  exact ⟨d, h1, by rwa [← done_iff_halts]⟩

/-! ## A computable sequence of program tests is one program test -/

/-- The value by which a program gives an answer: 0 for "open", 1 for "done". -/
def ansCode : Ans → ℕ
  | .opn => 0
  | .done => 1

theorem progTest_eq_some {t d : Code} {a : Ans} :
    progTest t d = some a ↔ Code.eval t (encode d) = Part.some (ansCode a) := by
  unfold progTest
  cases a <;> split_ifs with h0 h1 <;> simp_all [ansCode]

/-- The search through the stages of all the programs of the sequence: entry `k` runs
program `f k.unpair.1` for `k.unpair.2` steps and keeps its value if it is an answer. -/
def search (f : ℕ → Code) (x k : ℕ) : Option ℕ :=
  (Code.evaln k.unpair.2 (f k.unpair.1) x).bind (fun v => if v ≤ 1 then some v else none)

theorem search_computable {f : ℕ → Code} (hf : Computable f) : Computable₂ (search f) := by
  have hu : Computable (fun p : ℕ × ℕ => p.2.unpair) := Computable.unpair.comp Computable.snd
  have he : Computable (fun p : ℕ × ℕ => Code.evaln p.2.unpair.2 (f p.2.unpair.1) p.1) :=
    Code.primrec_evaln.to_comp.comp
      ((Computable.snd.comp hu).pair (hf.comp (Computable.fst.comp hu)) |>.pair Computable.fst)
  have hg : Computable₂ (fun (_ : ℕ × ℕ) (v : ℕ) => if v ≤ 1 then some v else (none : Option ℕ)) :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.const 1))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to_comp
  exact he.option_bind hg

/-- The program that runs the programs of the sequence side by side and gives the first answer
it finds. -/
theorem exists_dovetail {f : ℕ → Code} (hf : Computable f) :
    ∃ u : Code, ∀ x, Code.eval u x = Nat.rfindOpt (search f x) := by
  have h : Partrec (fun x : ℕ => Nat.rfindOpt (search f x)) :=
    Partrec.rfindOpt (search_computable hf)
  obtain ⟨u, hu⟩ := Code.exists_code.1 (Partrec.nat_iff.1 h)
  exact ⟨u, fun x => by rw [hu]⟩

theorem search_some {f : ℕ → Code} {x k v : ℕ} (h : search f x k = some v) :
    v ≤ 1 ∧ Code.eval (f k.unpair.1) x = Part.some v := by
  unfold search at h
  obtain ⟨w, hw, h'⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h' with hle
  cases h'
  exact ⟨hle, Part.eq_some_iff.2 (Code.evaln_sound hw)⟩

/-- **statement 5 for programs, the combination.** For a computable sequence of programs
whose tests are all sound, there is a program whose test gives an answer on a process exactly
when the test of some program of the sequence gives it. -/
theorem dovetail_limit {f : ℕ → Code} (hf : Computable f)
    (hs : ∀ n, Sound Halted (progTest (f n))) :
    ∃ u : Code, ∀ d a, progTest u d = some a ↔ ∃ n, progTest (f n) d = some a := by
  obtain ⟨u, hu⟩ := exists_dovetail hf
  refine ⟨u, fun d a => ?_⟩
  simp only [progTest_eq_some, hu]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.eq_some_iff.1 h)
    exact ⟨k.unpair.1, (search_some hk).2⟩
  · rintro ⟨n, hn⟩
    obtain ⟨s, hs'⟩ := Code.evaln_complete.1 (Part.eq_some_iff.1 hn)
    have hdom : (Nat.rfindOpt (search f (encode d))).Dom := by
      refine Nat.rfindOpt_dom.2 ⟨Nat.pair n s, ansCode a, ?_⟩
      have hle : ansCode a ≤ 1 := by cases a <;> simp [ansCode]
      have hs'' : Code.evaln s (f n) (encode d) = some (ansCode a) := hs'
      simp [search, Nat.unpair_pair, hs'', hle]
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hw
    obtain ⟨hle, hev⟩ := search_some hk
    obtain ⟨b, rfl⟩ : ∃ b, ansCode b = w := by
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · exact ⟨.opn, rfl⟩
      · exact ⟨.done, rfl⟩
    have hb : progTest (f k.unpair.1) d = some b := progTest_eq_some.2 hev
    have ha : progTest (f n) d = some a := progTest_eq_some.2 hn
    rw [holds_unique (hs _ d b hb) (hs n d a ha)] at hw
    exact Part.eq_some_iff.2 hw

/-- **statement 5 for programs.** For a computable sequence of programs whose tests are all
sound, there is a process on which no test of the sequence answers, and which is open. -/
theorem dovetail_misses {f : ℕ → Code} (hf : Computable f)
    (hs : ∀ n, Sound Halted (progTest (f n))) :
    ∃ d : Code, (∀ n, progTest (f n) d = none) ∧ ¬ (Code.eval d 0).Dom := by
  obtain ⟨u, hu⟩ := dovetail_limit hf hs
  obtain ⟨d, hd⟩ := exists_diagonal u
  obtain ⟨h1, h2⟩ := limit_misses hu hs hd
  exact ⟨d, h1, by rwa [← done_iff_halts]⟩

/-! ## The open process found from the rule -/

/-- Kleene's recursion theorem with a parameter: the program that refers to itself is computed from
the parameter. -/
theorem fixed_point_param {g : Code × Code → ℕ →. ℕ} (hg : Partrec₂ g) :
    ∃ D : Code → Code, Computable D ∧ ∀ t, Code.eval (D t) = g (t, D t) := by
  -- a program c that on ⟨t, n⟩ does what g does on t, the program `curry c t`, and n
  have hf : Partrec₂ fun (c : Code) (z : ℕ) =>
      g (Denumerable.ofNat Code z.unpair.1, Code.curry c z.unpair.1) z.unpair.2 := by
    have hu : Computable fun p : Code × ℕ => p.2.unpair := Computable.unpair.comp Computable.snd
    have h1 : Computable fun p : Code × ℕ => p.2.unpair.1 := Computable.fst.comp hu
    exact hg.comp (((Computable.ofNat Code).comp h1).pair
      (Code.primrec₂_curry.to_comp.comp Computable.fst h1)) (Computable.snd.comp hu)
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hf
  refine ⟨fun t => Code.curry c (encode t),
    Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode, fun t => ?_⟩
  funext n
  rw [Code.eval_curry, hc]
  simp

/-- **The diagonal, computed from the test.** -/
theorem diagonal_computable :
    ∃ D : Code → Code, Computable D ∧ ∀ t, IsDiag Halted (progTest t) (D t) := by
  have hg : Partrec₂ fun (p : Code × Code) (_ : ℕ) =>
      (Code.eval p.1 (encode p.2)).bind
        fun v => cond (decide (v = 0)) (Part.some 0) (Part.none : Part ℕ) := by
    have h1 : Partrec fun q : (Code × Code) × ℕ => Code.eval q.1.1 (encode q.1.2) :=
      Code.eval_part.comp (Computable.fst.comp Computable.fst)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))
    have h2 : Partrec₂ fun (_ : (Code × Code) × ℕ) (v : ℕ) =>
        cond (decide (v = 0)) (Part.some 0) (Part.none : Part ℕ) :=
      Partrec.cond ((Primrec.eq.decide).to_comp.comp Computable.snd (Computable.const 0))
        (Computable.const 0).partrec Partrec.none
    exact h1.bind h2
  obtain ⟨D, hD, h⟩ := fixed_point_param hg
  refine ⟨D, hD, fun t => ?_⟩
  unfold IsDiag
  rw [done_iff_halts, progTest_opn, h]
  constructor
  · rintro ⟨hdom, hv⟩
    have h' : (Code.eval t (encode (D t))).get hdom = 0 := by
      by_contra hne
      simp [hne] at hv
    rw [Part.eq_some_iff, ← h']
    exact Part.get_mem hdom
  · intro hv
    simp [hv]

/-- The search of `search` through a sequence that is itself given by a program e: entry k runs e
on `k.unpair.1` and then the program found, each for `k.unpair.2` steps. -/
def searchIn (e : Code) (x k : ℕ) : Option ℕ :=
  (Code.evaln k.unpair.2 e k.unpair.1).bind fun c =>
    (Code.evaln k.unpair.2 (Denumerable.ofNat Code c) x).bind
      fun v => if v ≤ 1 then some v else none

/-- The inner step of `searchIn`: the program with number c, run on x for s steps. -/
def runAt (p : ℕ × ℕ) (c : ℕ) : Option ℕ :=
  (Code.evaln p.1 (Denumerable.ofNat Code c) p.2).bind fun v => if v ≤ 1 then some v else none

theorem runAt_computable : Computable₂ runAt := by
  have h2 : Computable fun q : (ℕ × ℕ) × ℕ =>
      Code.evaln q.1.1 (Denumerable.ofNat Code q.2) q.1.2 :=
    Code.primrec_evaln.to_comp.comp
      (((Computable.fst.comp Computable.fst).pair
        ((Computable.ofNat Code).comp Computable.snd)).pair (Computable.snd.comp Computable.fst))
  have h3 : Computable₂ fun (_ : (ℕ × ℕ) × ℕ) (v : ℕ) =>
      if v ≤ 1 then some v else (none : Option ℕ) :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.const 1))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to_comp
  exact h2.option_bind h3

theorem searchIn_computable :
    Computable fun q : (Code × ℕ) × ℕ => searchIn q.1.1 q.1.2 q.2 := by
  have hu : Computable fun q : (Code × ℕ) × ℕ => q.2.unpair :=
    Computable.unpair.comp Computable.snd
  have hs : Computable fun q : (Code × ℕ) × ℕ => q.2.unpair.2 := Computable.snd.comp hu
  have h1 : Computable fun q : (Code × ℕ) × ℕ => Code.evaln q.2.unpair.2 q.1.1 q.2.unpair.1 :=
    Code.primrec_evaln.to_comp.comp
      ((hs.pair (Computable.fst.comp Computable.fst)).pair (Computable.fst.comp hu))
  have hx : Computable fun q : (Code × ℕ) × ℕ => (q.2.unpair.2, q.1.2) :=
    hs.pair (Computable.snd.comp Computable.fst)
  have h2 : Computable₂ fun (q : (Code × ℕ) × ℕ) (c : ℕ) => runAt (q.2.unpair.2, q.1.2) c :=
    runAt_computable.comp (hx.comp Computable.fst) Computable.snd
  exact (h1.option_bind h2).of_eq fun q => rfl

theorem searchIn_some {e : Code} {x k v : ℕ} (h : searchIn e x k = some v) :
    v ≤ 1 ∧ ∃ c : Code, encode c ∈ Code.eval e k.unpair.1 ∧ Code.eval c x = Part.some v := by
  unfold searchIn at h
  obtain ⟨c, hc, h'⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hw, h''⟩ := Option.bind_eq_some_iff.1 h'
  split_ifs at h'' with hle
  cases h''
  exact ⟨hle, Denumerable.ofNat Code c, by simpa using Code.evaln_sound hc,
    Part.eq_some_iff.2 (Code.evaln_sound hw)⟩

seal searchIn in
/-- The program that runs the programs of the sequence e side by side, computed from e. -/
theorem dovetail_computable :
    ∃ U : Code → Code, Computable U ∧ ∀ e x, Code.eval (U e) x = Nat.rfindOpt (searchIn e x) := by
  have hg : Partrec₂ fun (p : Code × Code) (x : ℕ) => Nat.rfindOpt (searchIn p.1 x) := by
    refine Partrec.rfindOpt (f := fun (q : (Code × Code) × ℕ) k => searchIn q.1.1 q.2 k) ?_
    have hp : Computable fun r : ((Code × Code) × ℕ) × ℕ => ((r.1.1.1, r.1.2), r.2) :=
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst)).pair Computable.snd
    have hc : Computable fun r : ((Code × Code) × ℕ) × ℕ => searchIn r.1.1.1 r.1.2 r.2 :=
      Computable.comp (f := fun q : (Code × ℕ) × ℕ => searchIn q.1.1 q.1.2 q.2)
        (g := fun r : ((Code × Code) × ℕ) × ℕ => ((r.1.1.1, r.1.2), r.2)) searchIn_computable hp
    exact hc
  obtain ⟨U, hU, h⟩ := fixed_point_param hg
  exact ⟨U, hU, fun e x => by rw [h]⟩

/-- **Statement 5 for programs, found from the rule.** There is one computable map M that takes the
program e of a rule for tests to a process: if all tests that e produces are sound, the process
`M e` is open, and none of these tests answers on it. The rule may give nothing at some places. -/
theorem rule_misses_computable :
    ∃ M : Code → Code, Computable M ∧ ∀ e : Code,
      (∀ n c, encode c ∈ Code.eval e n → Sound Halted (progTest c)) →
        ¬ (Code.eval (M e) 0).Dom ∧
          ∀ n c, encode c ∈ Code.eval e n → progTest c (M e) = none := by
  obtain ⟨U, hU, hu⟩ := dovetail_computable
  obtain ⟨D, hD, hd⟩ := diagonal_computable
  refine ⟨fun e => D (U e), hD.comp hU, fun e hs => ?_⟩
  have hsound : Sound Halted (progTest (U e)) := by
    intro p a h
    rw [progTest_eq_some, hu] at h
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.eq_some_iff.1 h)
    obtain ⟨-, c, hc, hev⟩ := searchIn_some hk
    exact hs _ c hc p a (progTest_eq_some.2 hev)
  obtain ⟨h1, h2⟩ := diagonal_silent hsound (hd (U e))
  refine ⟨by rwa [← done_iff_halts], fun n c hc => ?_⟩
  rcases ha : progTest c (D (U e)) with _ | a
  · rfl
  exfalso
  -- an answer of c would be found by the search, so the program `U e` would answer
  obtain ⟨s₁, hs₁⟩ := Code.evaln_complete.1 hc
  obtain ⟨s₂, hs₂⟩ := Code.evaln_complete.1 (Part.eq_some_iff.1 (progTest_eq_some.1 ha))
  have e₁ : Code.evaln (max s₁ s₂) e n = some (encode c) :=
    Code.evaln_mono (le_max_left _ _) hs₁
  have e₂ : Code.evaln (max s₁ s₂) c (encode (D (U e))) = some (ansCode a) :=
    Code.evaln_mono (le_max_right _ _) hs₂
  have hdom : (Nat.rfindOpt (searchIn e (encode (D (U e))))).Dom := by
    refine Nat.rfindOpt_dom.2 ⟨Nat.pair n (max s₁ s₂), ansCode a, ?_⟩
    have hle : ansCode a ≤ 1 := by cases a <;> simp [ansCode]
    simp [searchIn, Nat.unpair_pair, e₁, e₂, hle]
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hw
  obtain ⟨hle, -⟩ := searchIn_some hk
  obtain ⟨b, rfl⟩ : ∃ b, ansCode b = w := by
    rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
    · exact ⟨.opn, rfl⟩
    · exact ⟨.done, rfl⟩
  have hb : progTest (U e) (D (U e)) = some b :=
    progTest_eq_some.2 (by rw [hu]; exact Part.eq_some_iff.2 hw)
  rw [h1] at hb
  cases hb

/-- A set of programs is productive: one computable map takes every program w that accepts (halts
on) members of the set only to a member of the set that w does not accept. -/
def Productive (A : Set Code) : Prop :=
  ∃ ψ : Code → Code, Computable ψ ∧ ∀ w : Code, (∀ d, (Code.eval w (encode d)).Dom → d ∈ A) →
    ψ w ∈ A ∧ ¬ (Code.eval w (encode (ψ w))).Dom

/-- **The open processes are a productive set** (Post, Dekker). -/
theorem open_productive : Productive {d : Code | ¬ (Code.eval d 0).Dom} := by
  have hg : Partrec₂ fun (p : Code × Code) (_ : ℕ) => Code.eval p.1 (encode p.2) :=
    Code.eval_part.comp (Computable.fst.comp Computable.fst)
      (Computable.encode.comp (Computable.snd.comp Computable.fst))
  obtain ⟨ψ, hψ, h⟩ := fixed_point_param hg
  refine ⟨ψ, hψ, fun w hw => ?_⟩
  have hn : ¬ (Code.eval w (encode (ψ w))).Dom := fun hdom =>
    hw _ hdom (by rw [h]; exact hdom)
  exact ⟨by rw [Set.mem_ofPred_eq, h]; exact hn, hn⟩

/-- **Rice's theorem for courses**, the last sentence of statement 7. The course of a program c gives at
stage n the state `eval c n`. A property C of courses that some program has and some has not is
not decided by any program. -/
theorem course_property_undecidable (C : Set (ℕ →. ℕ)) {c₁ c₂ : Code} (h₁ : Code.eval c₁ ∈ C)
    (h₂ : Code.eval c₂ ∉ C) : ¬ ComputablePred fun c : Code => Code.eval c ∈ C := fun h =>
  h₂ (ComputablePred.rice C h (Code.exists_code.2 ⟨c₁, rfl⟩) (Code.exists_code.2 ⟨c₂, rfl⟩) h₁)

end Programs

end OpenEndedness
