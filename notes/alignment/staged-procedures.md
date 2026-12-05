# Procedures without a Fixed End

*Working note. A voting rule ends by construction, with one outcome. This note defines procedures that need not end but have a definite state at every stage, and asks which of them give every participant a floor at every stage, as CORE does for its one-shot variant. The answer is two local conditions: chance is fair, and every participant can keep the state from getting worse. Theorem 1 and Propositions 2 to 4 are proved here and are elementary; Theorem 1 is checked on random finite procedures by `scripts/core/staged_floor.py`. Section 5 is interpretation. The note is the first step of thread T3 of the alignment roadmap.*

## 1. Staged procedures

There are finitely many participants and finitely many alternatives. A **staged procedure** is a tree of histories with a root. Every history h carries a **state** x(h), a lottery over the alternatives: what is enacted if the procedure stops at h. A history is of one of three kinds.

- **Final:** the state is enacted.
- **Chance:** the successor is drawn from a given distribution.
- **Move:** every participant chooses an action, and the actions together give the successor.

Plays may be infinite. A participant has a utility on the alternatives and values a state by its expectation. A *stop* is a rule that decides at every history, from what has happened, whether to stop there, and that stops after a bounded number of steps or at a final history.

A voting rule is the case of one move history followed by final ones. What is new is that the state is defined along the way.

**The floor.** A participant i with utility u **has the floor at h** if i has a strategy from h on such that, whatever the others do and for every stop, the expected utility of the state at the stop is at least u(x(h)). The procedure **gives a floor at every stage** if every participant has the floor at every history, for every utility.

The floor says: at no stage can a participant be made worse off, in expectation, than the state then standing, by the others or by the timing of the end. It asks for no model of the others.

## 2. Two local conditions

- **Fair chance.** At every chance history the state is the average of the successors' states, weighted by their probabilities. Along chance the state is a martingale.
- **Safe actions.** At every move history every participant has, for every utility, an action after which the next state is at least as good by that utility as the present one, whatever the others choose.

**Theorem 1.** A staged procedure gives a floor at every stage exactly when chance is fair and every participant has safe actions. *(Proved here. Checked on random finite procedures, built with both conditions, with one of them spoilt at one history, and without structure: the floor holds at every history exactly when both conditions hold at every history, in all of 2,998 cases.)*

*Proof.* Let the floor be given. At a chance history, stopping after one step gives, for every utility u, that the expected utility of the next state is at least that of the present one. Applied to u and to −u, the two are equal for every u, so the state is the average. At a move history, stopping after one step shows that the first action of the participant's strategy is safe.

Conversely, let the participant play a safe action for u at every move history. Along any play, and whatever the others do, the utility of the state then never falls at a move and keeps its expectation at a chance history: it is a submartingale. For a stop that is bounded, the expected utility at the stop is at least the utility at the start. ∎

The strategy in the proof is the same at every history and uses nothing about the others. The simplest safe action is one that keeps the state, a veto; the condition asks for no more than that, and allows more.

**Proposition 2 (consent).** If at a move history every participant plays a safe action for their own utility, the next state is weakly preferred to the present one by every participant. *(Immediate.)*

So in a procedure with a floor at every stage, among participants who use their floor, the state moves in two ways only: by fair chance, and by changes that all accept. This is the form of CORE's two guarantees, the fair call and consent.

**Proposition 3 (the values settle without an end).** Let chance be fair, and let every participant play safe actions for their own utility. Then along almost every play the utility of the state converges for every participant, whether or not the play ends. For every ε > 0 the expected number of stages at which the expected gain of some participant at the next step, given the history, is at least ε, is at most the sum over the participants of the difference between their best alternative and the first state, divided by ε. *(Proved here.)*

*Proof.* Each participant's utility of the state is a bounded submartingale and converges almost surely. Its expected one-step gains, given the history, are not negative and add up along the play to the expected total gain, which is at most the room above the first state. ∎

A procedure of this kind does not need a last stage in order to have a result. It has a state at every stage, the states converge in value, and only boundedly many stages, in expectation, can bring a gain of a given size. That agreements by interim steps reach an efficient point only in the limit is known for bargaining solutions (Samet 2009); here the statement is about any procedure with fair chance and safe play, and says that what is approached exists.

## 3. CORE as an instance, and where it leaves the class

In CORE the state is the agreement in force, or, where there is none, the random ballot among the participants present. A call is a chance history, and it is fair: this is the martingale of the draw (*CORE and the Formal Results*, Section 3).

**Proposition 4.**
1. *One-shot variant.* An agreement needs every participant, and without one the random ballot is drawn. Every participant has a safe action at every move history, to refuse. The procedure gives a floor at every stage, and the floor at the root is the endowment.
2. *Sequential variant.* After a removal the remaining group can agree without those removed, who keep their stake. A removed participant has no action. The procedure gives a floor at every stage to the participants present, with respect to changes made while they are present, and gives none to those removed, as soon as some group without them has an agreement open to it that is worse for them than that group's random ballot. Against groups that are only assumed individually rational, a participant keeps the endowment exactly when no single group, facing its own random ballot, can harm an outsider.

*(Part 1 and the first sentences of part 2 are Theorem 1 applied; the last sentence is the criterion of* CORE and the Formal Results, *Section 3b.)*

Theorem 1 thus explains the difference between the two variants that the CORE paper states as two floors. The sequential variant gives up safe actions for the removed, which is why its guarantee against arbitrary others falls below the endowment, and why the endowment returns exactly when groups cannot or do not harm outsiders. A sequential variant with a floor at every stage for everyone would have to let the removed refuse what harms them.

## 4. What the class is not

- **Not strategy-proof.** A floor is a guarantee, not a best reply. Which improvements to propose and to accept is left open by the conditions, and it is there that the strategic regress of *Walls and Strategy* remains (*CORE and the Formal Results*, Section 4).
- **Not efficient by itself.** The procedure in which nothing ever changes has a floor at every stage. The conditions say what may not happen; whether gains are found depends on the moves offered and on the play.
- **Not tied to one fallback.** The first state is arbitrary. That it should be the random ballot follows from other conditions (strategy-proofness or independence with anonymity; *CORE and the Formal Results*, Section 2), not from the floor.

## 5. Reading

*Interpretation.* The two classical options for a rule that must end with an outcome are a dictator, or chance with a loss of efficiency before the draw (*Walls and Strategy*, Theorems 3 and 6). A staged procedure with a floor at every stage is a third thing, and Theorem 1 says exactly what it consists of. It always has an answer to "what holds now": the state. Nobody can be made worse off than that answer without their own doing. And it is never obliged to stop, so the question that has no computable answer, what the best final outcome would be, is never put to it; what is put, at each stage, is only whether a proposed change is acceptable to each. The obstruction is not removed. It is the open-endedness itself: by Proposition 3 the values settle, and by the remark after Theorem 1 the conditions do not say on what.

## 6. What is not shown

- The second step of the thread: whether in such a procedure the barrier of *Walls and Strategy*, Theorem 3, is a property of the course (no stage at which a best continuation can be computed) and not of a table of strategies.
- Private information. The floor is stated for a participant who knows their own utility and observes the state; nothing is said about what the state reveals.
- Whether the state itself, and not only its values, converges. It does when the participants' utilities separate the lotteries.
- Stops that are not bounded. For these the floor holds under the usual conditions of optional stopping, since utilities are bounded; the theorem is stated for bounded stops to keep the proof elementary.

## 7. For Lean

Not checked. Theorem 1 for finite trees is a backward induction; the martingale of the CORE draw is in place (`lean/CoreDraw.lean`). See `lean/roadmap.md`.

## Computations

`scripts/core/staged_floor.py`: random finite staged procedures with two or three participants and three alternatives; the floor at every history, computed with the stop chosen against the participant, against the two local conditions.

## References

- Samet, D. (2009). What if Achilles and the tortoise were to bargain? An argument against interim agreements. Cited as in the CORE paper; not read for this note.
- *CORE and the Formal Results* (`notes/core-connection.md`), *Walls and Strategy* (`papers/drafts/walls-and-strategy.md`), the CORE paper (`papers/CORE.md`).
