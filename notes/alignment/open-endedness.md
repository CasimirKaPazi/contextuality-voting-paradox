# Open-Endedness Cannot Be Defined from Inside

*Working note for key question 4 of the alignment roadmap and thread T3. The overview calls alignment an open-ended process. This note says why no definition of that is to be had, only a negative statement, and that the reason is the one for which a shared goal cannot be defined (*What Cannot Be Defined from Inside*). The mathematics of Section 1 is known, the halting problem and its neighbours, and is only stated here, with sources and the Lean names (`lean/Alignment/OpenEndedness.lean`). What belongs to these notes is the parallel of Section 2 and the reading of Section 3, which is interpretation.*

## 1. The statements

A **process** has stages 0, 1, 2, …; at each it has ended or not, and once ended it stays so. It is **done** if it has ended at some stage and **open** if it never ends. A process is open-ended when its course is not decided: if it could be decided, it would be done. A **test** gives for some processes the answer "done" or "open" and for the others nothing; it is **sound** if its answers are true. The case in view: processes are programs left to run, and tests are programs given the text of a process. *From inside* means that a process can contain a test and run it, as participants model a process of which they are part.

A **diagonal** of a test is a process that is done exactly when the test calls it open. For programs every test has one, by Kleene's recursion theorem †: "run the test on my own text; if it says open, stop; otherwise go on" (`exists_diagonal`).

1. **Done can be shown; open cannot be seen.** Watching finds the stage at which a process ended. If processes can end arbitrarily late, a sound test that only watches a bounded number of stages never says "open" (`watch_sound`, `watcher_never_open`).
2. **A sound test is silent on its diagonal, and the diagonal is open.** In general the test is wrong there or silent (`diagonal_silent`). This is the halting problem (Turing 1936 †), as in *Loops inside a System*, Theorem 4.
3. **From above.** Let τ be sound with diagonal d.
   (a) τ with the further answer "open" on d is sound and reaches further; it has a diagonal of its own (`plus_sound`).
   (b) That d is open follows from the soundness of τ, which τ therefore cannot use. For theories this is Gödel's second theorem †: a consistent theory of sufficient strength proves of no statement that it leaves it undecided.
   (c) Every test that answers only where τ does, and the same, is silent on d (`below_silent`).
   (d) A wrong "open" is refuted by a stage, which watching finds. A wrong "done" is refuted by watching if it names its stage, and not otherwise (`open_refuted`, `done_by_refuted`, `done_unrefuted`).
4. **Revision by a rule is one test.** If sound tests τ₀, τ₁, … combine into a test that answers wherever one of them does, that test is sound, and on its diagonal none of them answers (`limit_sound`, `limit_misses`).
5. **Corollary, for programs.** A computable sequence of sound tests combines into one program, so some open process is answered by none of them (`dovetail_limit`, `dovetail_misses`). One computable map finds it from the program of the rule (`rule_misses_computable`). Hence no sound test recognises every open process, and no rule produces a sequence of tests that between them do. The open processes are a productive set (Post 1944 †, Dekker 1955 †; `open_productive`); the extension continues through the computable ordinals (Turing 1939 †, Feferman 1962 †), which is not worked out here.
6. **Right in the limit.** The answer "open until the process ends, then done" changes at most once, is right about every process from some stage on, never withdraws a "done", and is at every stage wrong about some process (Gold 1965 †, Putnam 1965 †; `revisable_change_once`, `revisable_eventually`, `revisable_wrong`).
7. **Floors are kept by steps.** A set of states that contains the first state and is kept by every step contains every state of every course, whether the course ends or not, and every statement "at every stage F" that holds is of this form. A participant who can always choose so that the next state stays in the set keeps it against everything else (`floor_kept`, `floor_iff_invariant`, `floor_by_choice`). These are the safety properties of Lamport (1977) †. Properties of the whole course of a program are undecidable where not trivial (Rice 1953 †; `course_property_undecidable`).

*(1 to 4, 6 and 7 are checked in Lean for any processes and tests, the diagonal and 5 for Mathlib's partial recursive codes. The proofs are a line or two each and are not repeated. Not checked: Gödel's second theorem and the progressions through the ordinals, which are cited.)*

## 2. The same reason

The statement on shared goals and statement 2 are the same theorem, the diagonal of a loop without section (*Loops inside a System*, Theorem 3), for two loops.

| | A shared goal | Open-endedness |
|---|---|---|
| The definition | a rule from the participants' reports to an outcome | a test from processes to "done" or "open" |
| Who reads it | a participant who knows the rule and answers what the others do | a process that runs the test on itself |
| The loop | best replies around the table, without a universal fixed point | "done" to "open" and back, without a fixed point |
| What fails | the rule is dictatorial, or some participant has no strategy that is always right | the test is wrong, or silent on its diagonal |
| Revision by a rule | is one rule again (Section 6 there, without bound of depth if every play ends) | is one test again (statements 4 and 5, without bound of depth) |

*(A parallel; neither statement is derived from the other.)*

So a definition is not to be had, in either of two senses. A definition of open-endedness that the participants could apply would be a sound test that recognises the open processes, and there is none. A definition of *the* open-ended process, as the sequence of all extensions, would be a rule for that sequence, and every rule is one stage of it. Each step is easy and is done as soon as it is seen; the whole is given by no rule.

What is "open" for a participant is relative to its standpoint (statement 3): open from below, settled from above, and from below not distinguishable from what nobody can settle. No standpoint has nothing open, and the open question of the one that reaches furthest is open for all the others. The definition of Hughes and others (2024) has this relativity as a parameter: a system is open-ended from the perspective of an observer, and for one observer and not for another. *(Read for the definition and its remarks on the observer.)*

What can be had instead are statements 6 and 7, and they are the two halves of the overview's sentence: the ideal can be approached without being possessed (right in the limit, never final), and what can be secured are floors (kept by steps, with nothing decided about the course). The floors of these notes are of that form, with an expectation or a mean in place of "every state": *A Floor at Every Stage of a Decision*, Theorem 1; the share under the random ballot; *Who Can Compute Whom*, Corollary 2. *(Interpretation.)*

## 3. No final objective

*(Interpretation.)*

- *A final objective makes a search.* With a fixed criterion for being done, the process is done or it is long, and a standpoint that reaches further has it settled. With opposed interests whoever is ahead has won and the contest is over (*Who Can Compute Whom*, Proposition 6).
- *An objective revised by a rule is one objective* (statement 5). A procedure that fixes in advance how the aim is to be revised has fixed the aim.
- *Being ahead of the others is not being ahead of oneself.* The standpoint that reaches furthest has a question made from itself, which nobody below reaches (3 c). A takeover is the declaration that an objective is final. It closes off the standpoint from which that question could be settled, and it removes those who could still watch and correct (3 d). This has the form of the statement for one agent, that nothing it observes of itself settles whether its values are sound (*When the Refusal of Takeover Is Forced*, Lemma 3).
- *Correction and certification are not symmetric* (3 b, d). To certify a standpoint takes one that reaches further. To correct it takes only watching, if its claims show what would refute them: a claim that something is finished can be checked from below exactly when it shows the finish.
- *"No final objective" is not a property that a process could be tested for.* It shows as the absence of a test: the questions of the next stage are made from the standpoint that answered the last. A participant can know what it has finished, hold the rest as open until further notice, and keep floors. It cannot know that it is at the end.

## 4. Limits

*Each assumption removed.* A test that no process can contain, a view from outside, can be sound and answer everywhere; everything here rests on the test being inside. A test that need not be sound can answer everywhere and is wrong on its diagonal. With a known bound on how late a process can end, watching decides everything, so the difference between open and long needs processes that end arbitrarily late. For a revision that follows no rule statement 5 says nothing. *(Immediate from the statements.)*

*Not shown.* The participants' aims do not occur in the statements, and the link to shared goals is the common diagonal, not a common theorem. For a rule revised by a rule without bound of depth the dichotomy of *What Cannot Be Defined from Inside* holds if every play ends (Section 6 there); for one that may never end, with infinitely many strategies, only its half about dominant strategies is shown. Tests that draw, and questions other than "done or open", are not treated. The step to conduct is Section 3.

## References

† cited from memory, not looked up.

- Dekker, J. C. E. (1955). Productive sets. *Transactions of the American Mathematical Society* 78, 129–149. †
- Feferman, S. (1962). Transfinite recursive progressions of axiomatic theories. *Journal of Symbolic Logic* 27, 259–316. †
- Gödel, K. (1931). Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I. *Monatshefte für Mathematik und Physik* 38, 173–198. †
- Gold, E. M. (1965). Limiting recursion. *Journal of Symbolic Logic* 30, 28–48. †
- Hughes, E., Dennis, M., Parker-Holder, J., Behbahani, F., Mavalankar, A., Shi, Y., Schaul, T. and Rocktäschel, T. (2024). Open-endedness is essential for artificial superhuman intelligence. arXiv:2406.04268.
- Kleene, S. C. (1938). On notation for ordinal numbers. *Journal of Symbolic Logic* 3, 150–155. †
- Lamport, L. (1977). Proving the correctness of multiprocess programs. *IEEE Transactions on Software Engineering* 3, 125–143. †
- Post, E. L. (1944). Recursively enumerable sets of positive integers and their decision problems. *Bulletin of the American Mathematical Society* 50, 284–316. †
- Putnam, H. (1965). Trial and error predicates and the solution to a problem of Mostowski. *Journal of Symbolic Logic* 30, 49–57. †
- Rice, H. G. (1953). Classes of recursively enumerable sets and their decision problems. *Transactions of the American Mathematical Society* 74, 358–366. †
- Turing, A. M. (1936). On computable numbers, with an application to the Entscheidungsproblem. *Proceedings of the London Mathematical Society* 42, 230–265. †
- Turing, A. M. (1939). Systems of logic based on ordinals. *Proceedings of the London Mathematical Society* 45, 161–228. †
- *What Cannot Be Defined from Inside*; *Loops inside a System*; *Who Can Compute Whom*; *A Floor at Every Stage of a Decision*; *When the Refusal of Takeover Is Forced* (this repository).
