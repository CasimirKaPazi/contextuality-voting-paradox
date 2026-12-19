# Open-Endedness Cannot Be Defined from Inside

*Working note for key question 4 of the alignment roadmap and thread T3. The overview calls alignment an open-ended process, and the roadmap asked for a formal statement of "a process without a fixed end". This note argues that what can be had is the negative statement and not a definition, and that the reason is the one for which a shared goal cannot be defined (*What Cannot Be Defined from Inside*): a definition that the participants could apply is read by what it is applied to. A process is open when its course is not decided; if it could be decided it would be done. The statements: that a process is done can be shown from inside, that it is open cannot; what is open for one standpoint is settled from a stronger one, and the stronger has an open question of its own, which is open for everyone below it; a revision of the standpoint that follows a rule is one standpoint again; and what can be had instead are answers that are right in the limit and never final, and floors, which are kept step by step and need nothing decided about the course. All of Sections 2 to 6 is known mathematics, the halting problem and its neighbours, put in the terms of these notes; the proofs are short and given. Nothing is computed. Lean: Propositions 1 to 4, 6 and 7 are checked for any processes and tests, and for programs the diagonal and Corollary 5 (`lean/Alignment/OpenEndedness.lean`); what is left out is said in Section 9. Section 7 is interpretation.*

## 1. Processes, tests, and what "from inside" means

A **process** has stages 0, 1, 2, …. At each stage it has ended or it has not, and once ended it stays so. It is **done** if it has ended at some stage, and **open** if it never ends.

A **test** gives, for some processes, one of the two answers "done" and "open", and for the others nothing. It is **sound** if its answers are true. A test may watch a process, stage by stage, or read how the process is made.

One test **reaches at least as far as** another if it gives the same answer wherever the other gives one.

*The case in view.* Processes are programs, started and left to run; "ended by stage n" is "has halted within n steps". A test is a program that is given the text of a process. *From inside* means: the tests are themselves things of the kind they are applied to, so that a process can contain a test and run it. This is the situation of participants who model a process of which they are part.

The propositions are stated for any set of processes and any tests, with what they use named where it is used.

## 2. Done can be shown; open cannot be seen

A test is a **watcher** if for some n its answer on a process depends only on which of the stages 0 to n the process has ended by.

**Proposition 1.** (a) The watcher that says "done" once the process has ended, and nothing before, is sound and answers on exactly the done processes. (b) Suppose that for every n some process ends, and not by stage n. Then a sound watcher never says "open".

*Proof.* (a) is immediate. (b) Let the watcher say "open" on p after n stages. If it is sound, p has not ended by stage n. A process that ends after stage n has ended by the same stages up to n, none, and gets the same answer, which is false. ∎ *(Standard. Lean: `watch_sound`, `watch_answers_iff`, `watcher_never_open`; the watcher of (a) seen at one stage is `watchAt`.)*

So "done" has a witness, the stage at which the process ended, and anyone who watches long enough has it. "Open" has none that watching gives. At every stage a process that will never end looks like one that has not ended yet. This is the sense in which what is undecidable and what is only long cannot be told apart by one who watches.

## 3. Reading the process: the test is read in turn

A test that reads how a process is made can do more than a watcher. It can see that a loop is a loop. What stops it is that the process may read the test.

A process d is a **diagonal** of a test τ if

  d is done exactly when τ says "open" on d.

For programs every test has one: the program that runs τ on its own text, ends if the answer is "open", and goes on for ever otherwise. That a program can refer to its own text is Kleene's recursion theorem †. *(Lean: `exists_diagonal`, for Mathlib's partial recursive codes, from `Nat.Partrec.Code.fixed_point₂`.)*

**Proposition 2.** Let d be a diagonal of τ. Then τ is wrong on d or gives nothing on d. If τ is sound, it gives nothing on d, and d is open.

*Proof.* If τ says "open" on d, then d is done. If τ says "done" on d, it does not say "open", so d is not done. If τ gives nothing, d is not done. ∎ *(This is the halting problem †, in the form of* Loops inside a System, *Theorem 4, for the Liar loop on the two values "done" and "open", `halting_from_liar` there. Lean here: `diagonal_silent`.)*

So no sound test of the kind that processes can contain answers on every process, and each such test names a process on which it is silent: one that is open, and open because of the test.

*The same reason.* The statement on shared goals and this one are the same theorem, the diagonal of a loop without section (*Loops inside a System*, Theorem 3), with different loops.

| | A shared goal | Open-endedness |
|---|---|---|
| The definition | a rule from the participants' reports to an outcome | a test from processes to "done" or "open" |
| Who reads it | a participant who knows the rule and answers what the others do | a process that runs the test on itself |
| The loop | best replies around the table, without a universal fixed point | "done" to "open" and back, without a fixed point |
| What fails | the rule is dictatorial, or some participant has no strategy that is always right | the test is wrong, or silent on its diagonal |
| Revision by a rule | is one rule again (*What Cannot Be Defined from Inside*, Section 6) | is one test again (Section 5 below) |

*(The table states a parallel. The two statements are not derived from one another.)*

## 4. From above

**Proposition 3.** Let d be a diagonal of τ, and let τ be sound.

(a) The test τ⁺ that answers as τ does and says "open" on d is sound, and reaches further than τ. Where every test has a diagonal, it has one of its own, on which it is silent.
(b) That d is open follows from the soundness of τ, and τ does not say so. So a sound test cannot answer as its own soundness would let it.
(c) Every test that τ reaches at least as far as gives nothing on d.
(d) A wrong answer "open" is refuted by a stage at which the process has ended, which a watcher finds. A wrong answer "done" is refuted by watching if it names the stage by which the process is to have ended, and not otherwise.

*Proof.* (a) and (b) are Proposition 2. (c) If the other test answered on d, so would τ. (d) A process wrongly called open has ended at some stage. One wrongly called done by stage n has not ended by stage n, which is seen at stage n; one wrongly called done without a stage has at every stage not ended yet. ∎ *(Lean: `plus_sound`, `plus_silent`, `below_silent`, `open_refuted`, `done_by_refuted`, `done_unrefuted`. The last clause of (d) is checked in this form, under the assumption of Proposition 1 (b): for an open process and every n there is a done process that no watcher with horizon n tells from it.)*

This is the exact form of a confusion. The process d is open for τ and settled for τ⁺. From the side of τ nothing distinguishes it from a process that nobody can settle, and from the side of τ⁺ it is a finished matter. So "open" as a participant meets it is relative to the standpoint. There is no standpoint for which nothing is open: every sound test has a diagonal, and by (c) the diagonal of the test that reaches furthest is open for all the others as well.

Part (b) is the form that Gödel's second theorem † takes here: a consistent theory of sufficient strength proves of no statement that the theory leaves it undecided, since that would prove the theory consistent. That a question is open can be established only from a standpoint for which it no longer is.

Part (d) is the other direction, and it is not symmetric. To certify a test takes a test that reaches further. To correct one takes no more than watching, if its claims are of the right form: a wrong "open" is refuted by a stage, which the weakest observer can find and anyone can check, and so is a wrong "done" that names its stage. So correction can come from below, and certification cannot; and a claim that something is finished can be checked from below exactly when it shows the finish.

## 5. Revision by a rule is one test

A natural response is to let the test be revised: τ, then τ⁺, then (τ⁺)⁺, and so on, or by any other rule.

**Proposition 4.** Let τ₀, τ₁, τ₂, … be sound tests, and let τ_∞ be a test that gives an answer on a process exactly when some τ_n gives it. Then τ_∞ is sound. If d is a diagonal of τ_∞, no τ_n answers on d, and d is open.

*Proof.* An answer of τ_∞ is an answer of some τ_n, so it is true. By Proposition 2 τ_∞ is silent on d, and so is every τ_n. ∎ *(Lean: `limit_sound`, `limit_misses`; such a τ_∞ exists because the answers of sound tests agree, `limit_exists`.)*

For programs, if the sequence τ₀, τ₁, … is itself given by a program, τ_∞ is a program: it runs the tests side by side and gives the first answer *(Lean: `dovetail_limit`)*. So it has a diagonal. Hence:

**Corollary 5.** Among tests that are programs, a revision that follows a rule, without bound of depth, is one test. It leaves a process open that no stage of it recognises, and that process is found from the rule. In particular no sound test answers "open" on every open process, and no rule produces a sequence of sound tests that between them do.

*(From Proposition 4 and the remark before it. Lean: `dovetail_misses`, for a computable sequence of programs whose tests are sound: some process gets no answer from any of them and does not halt. That the process is found from the rule is by the construction and is checked only as existence. The operation that gives for every sound test an open process outside it makes the open processes a productive set in the sense of Post †, Dekker † and Myhill †; it continues through the computable ordinals, where the choice of names for the ordinals takes the place of the rule (Turing 1939 †, Feferman 1962 †). Neither is worked out here.)*

So the boundary lies elsewhere than one might put it. A process of revision that goes on without bound is still done, in the sense that matters, if a rule gives its course: the whole of it is one standpoint, with one next question that it does not reach. In *What Cannot Be Defined from Inside* the corollary of Section 6 covers revision of the rule to any finite depth and leaves revision without bound aside. Here the corresponding statement goes further: without bound, but by a rule, is the same as one. What is not covered by any of this is a revision whose course no rule gives.

This is why a definition is not to be had. A definition of open-endedness that the participants could apply would be a test that recognises the open processes, and there is none. A definition of *the* open-ended process, as the sequence of all extensions, would be a rule for that sequence, and every rule is one stage of it. Each single step is easy, and is done as soon as it is seen. The whole is given by no rule.

## 6. What can be had

**In the limit.** Let the answer at stage n be "done" if the process has ended by stage n, and "open" if not.

**Proposition 6.** (a) For every process the answer changes at most once, and is right from some stage on. (b) An answer "done" is never withdrawn. (c) Under the assumption of Proposition 1 (b), at every stage the answer is wrong on some process, and the wrong answers are all "open".

*Proof.* The answer changes when the process ends, once. On a done process it is right from that stage, on an open one from the first. For (c), take a process that ends after stage n. ∎ *(The procedure is the one of Gold † and Putnam †, who call such answers limiting or trial and error. Lean: `revisable_change_once`, `revisable_eventually`, `done_final`, `revisable_wrong`.)*

So there is a way of answering that is right about everything in the end and is at no stage known to be right. What it says is held on two terms: "done" for good, "open" until further notice. The overview's sentence that the ideal can be approached without being possessed has in this an exact case. It holds for the question "done or open" and not for every question: whether a process will go on producing for ever is not answered in the limit either †.

**Floors.** Let a process move through states by steps. The steps may depend on choices of participants and on anything else, and need not follow a rule.

**Proposition 7.** Let F be a set of states. (a) If the first state is in F and every step from a state in F leads to a state in F, then every state of every course is in F, whether the course ends or not. (b) Conversely, if every state that some course reaches is in F, the reached states form a set inside F that contains the first state and is kept by every step. (c) If a participant has, at every state of F, a choice after which every step leads into F, whatever the others choose, then by these choices it keeps every course in F from a first state in F.

*Proof.* Induction on the stage; for (b), the reached states are kept by steps by definition. ∎ *(Elementary. Statements of the form "at every stage F" are the safety properties of Lamport † and of Alpern and Schneider †. Lean: `floor_kept` and `floor_kept_course`, for courses that end and that do not, `floor_iff_invariant`, `floor_by_choice`, where the participant's choice depends on the state alone and the others' choices are any sequence.)*

A floor is a statement of this form: at no stage below the share. To have it one checks a step, and decides nothing about the course. The floors of these notes are of this kind, with expectation or a mean in place of "every state": the two local conditions of *A Floor at Every Stage of a Decision* (Theorem 1 there, for plays that need not end), the share under the random ballot, and the floor along the course of *Who Can Compute Whom* (Corollary 2), which holds against conduct that follows no rule at all. What is not of this form is any statement about where the course ends or whether it does; for programs every property of the whole course that is not trivial is undecidable (Rice †).

So the two halves of the overview's sentence, "the ideal can be approached without being possessed; what can be secured are floors", correspond to the two things that remain when the course is not decided: answers that are right in the limit, and properties kept by every step. *(Interpretation of Propositions 6 and 7.)*

## 7. No final objective

*(Interpretation throughout.)*

*A final objective makes a search.* Suppose the participants have a fixed criterion for the process being done, which each can apply at a stage. Then the process is a search. It is done or it is long, and a standpoint that reaches further has the matter settled (Proposition 3 (a)). With opposed interests this is all there is to it: whoever is ahead in the order of who can run whom has the best reply (*Who Can Compute Whom*, Proposition 6), has won, and the contest is over.

*Revising the objective by a rule gives one objective.* This is Corollary 5 read for criteria in place of tests. A procedure that fixes in advance how the aim is to be revised has fixed the aim.

*Being ahead of the others is not being ahead of oneself.* The standpoint that reaches furthest has a question that it does not reach, made from itself, and by Proposition 3 (c) nobody below reaches it. Winning a contest does not answer it. If the winner now takes its present standpoint as final, two things happen. The question stays open for good, since the standpoints from which it could be settled are not allowed to arise. And the remedy against its being wrong, Proposition 3 (d), needs others who can still watch and say what they find, and claims made in a form that watching can refute. In these terms a takeover is the declaration that an objective is final, and the refusal of takeover is what keeps both the next standpoint and correction from below possible. This agrees with the step of the argument that concerns one agent: nothing it observes of itself settles whether its values are sound (*When the Refusal of Takeover Is Forced*, Lemma 3, in terms of evidence), which has the form of Proposition 3 (b).

*What "no final objective" then is.* Not a property that a process could be tested for, by Section 5. It shows as the absence of a test: the questions of the next stage are made from the standpoint that answered those of the last, as the diagonal is made from the test. A participant in such a process can know what it has finished, can hold what it has not finished as open until further notice, and can keep floors. It cannot know that it is at the end.

*Relation to a definition in print.* Hughes and others (2024) define a system as open-ended from the perspective of an observer when the sequence of what it produces is novel and learnable for that observer, novelty being measured by the observer's own model, and they note that the same system is open-ended for one observer and not for another. That is the relativity of Proposition 3: open from below, settled from above. Their definition takes the observer as a free parameter; the statement here is that no choice of the parameter removes it. *(Read for the definition and the remarks on the observer; undecidability is not mentioned in the part read.)*

## 8. Each assumption removed, and what is not shown

*Each assumption removed.* *(By hand; each is immediate from the proofs.)*

- *A test that no process can contain.* Then nothing is forced. The test that says "done" on the done processes and "open" on the others is sound and answers everywhere; what it lacks is a diagonal. So the whole of Sections 3 to 5 rests on the test being inside, among the things that processes can run. This is the view from outside, which the first step of the argument says the participants do not have.
- *A test that need not be sound.* It can answer everywhere, and on its diagonal it is wrong (Proposition 2). What remains is Proposition 3 (d): a wrong "open" can be shown, a wrong "done" only if it names its stage.
- *A bound on how late a process can end.* If every process that ends has ended by a known stage N, the assumption of Proposition 1 (b) fails and watching for N stages decides everything. So the difference between what is open and what is long needs processes that end arbitrarily late; a known bound on the length is a final objective in the sense of Section 7.
- *A revision that follows no rule.* Then Proposition 4 still holds for the sequence, but the limit need not be a test of the kind that has a diagonal, and Corollary 5 says nothing. This is the far side of the boundary of Section 5.

*What is not shown.*

- **No game.** The participants' aims do not occur in the propositions. The link to the statement on shared goals is the common diagonal (Section 3), not a common theorem about game forms. What the dichotomy of *What Cannot Be Defined from Inside* becomes for a rule that is revised by a rule without bound of depth was not examined: the composite then has infinitely many strategies.
- **A process whose course no rule gives.** The propositions say what no rule achieves. They describe such a process only by what holds at its steps (Proposition 7).
- **Tests that draw.** A test that answers with a chance of error is not treated.
- **Other questions than "done or open".** Questions of higher kind, such as whether a process goes on producing, behave differently already in the limit.
- **Formal theories.** Gödel's second theorem is cited for the reading of Proposition 3 (b) and not used.
- **From the statements to conduct.** Section 7.

## 9. For Lean

Checked (`lean/Alignment/OpenEndedness.lean`): Propositions 1, 2, 3, 4, 6 and 7 for any set of processes and any tests; for Mathlib's partial recursive codes, with "ended by stage n" as "halted within n steps on input 0", that every test given by a program has a diagonal (`exists_diagonal`, from the recursion theorem), that a sound one is silent on a program that does not halt (`program_test_silent`), and Corollary 5 (`dovetail_limit`, `dovetail_misses`). Not checked: that the process of Corollary 5 is computed from the rule, and the statements cited in Sections 4 to 6 (Gödel's second theorem, productive sets, progressions through the ordinals, Rice's theorem, questions of higher kind).

## References

† cited from memory, not looked up.

- Alpern, B. and Schneider, F. B. (1985). Defining liveness. *Information Processing Letters* 21, 181–185. †
- Dekker, J. C. E. (1955). Productive sets. *Transactions of the American Mathematical Society* 78, 129–149. †
- Feferman, S. (1962). Transfinite recursive progressions of axiomatic theories. *Journal of Symbolic Logic* 27, 259–316. †
- Gödel, K. (1931). Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I. *Monatshefte für Mathematik und Physik* 38, 173–198. †
- Gold, E. M. (1965). Limiting recursion. *Journal of Symbolic Logic* 30, 28–48. †
- Hughes, E., Dennis, M., Parker-Holder, J., Behbahani, F., Mavalankar, A., Shi, Y., Schaul, T. and Rocktäschel, T. (2024). Open-endedness is essential for artificial superhuman intelligence. arXiv:2406.04268.
- Kleene, S. C. (1938). On notation for ordinal numbers. *Journal of Symbolic Logic* 3, 150–155. †
- Lamport, L. (1977). Proving the correctness of multiprocess programs. *IEEE Transactions on Software Engineering* 3, 125–143. †
- Myhill, J. (1955). Creative sets. *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 1, 97–108. †
- Post, E. L. (1944). Recursively enumerable sets of positive integers and their decision problems. *Bulletin of the American Mathematical Society* 50, 284–316. †
- Putnam, H. (1965). Trial and error predicates and the solution to a problem of Mostowski. *Journal of Symbolic Logic* 30, 49–57. †
- Rice, H. G. (1953). Classes of recursively enumerable sets and their decision problems. *Transactions of the American Mathematical Society* 74, 358–366. †
- Turing, A. M. (1936). On computable numbers, with an application to the Entscheidungsproblem. *Proceedings of the London Mathematical Society* 42, 230–265. †
- Turing, A. M. (1939). Systems of logic based on ordinals. *Proceedings of the London Mathematical Society* 45, 161–228. †
- *What Cannot Be Defined from Inside*; *Loops inside a System*; *Who Can Compute Whom*; *A Floor at Every Stage of a Decision*; *When the Refusal of Takeover Is Forced* (this repository).
