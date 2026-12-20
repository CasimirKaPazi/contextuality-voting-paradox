# A Floor at Every Stage of a Decision

*Working note. A voting rule gives a result only at its end. A decision process such as CORE has a definite state at every stage: the agreement in force, or the lottery that a call would lead to. This note describes such processes as trees with a state at every history and asks which of them give every participant a floor at every stage. The answer is two local conditions: chance is fair, and every participant can keep the state from getting worse. Theorem 1 and Propositions 2 to 4 are proved here and are elementary; Theorem 1 is checked on random finite procedures by `scripts/core/staged_floor.py`, and Theorem 1 and Proposition 2 are checked in Lean for finite trees (`lean/Alignment/FloorStages.lean`). Section 5 is interpretation. The note concerns a single decision. A series of decisions, each starting anew with all participants, is a different matter and is not treated here.*

## 1. Staged procedures

There are finitely many participants and finitely many alternatives. A **staged procedure** is a tree of histories with a root. Every history h carries a **state** x(h), a lottery over the alternatives: what is enacted if the procedure stops at h. A history is of one of three kinds.

- **Final:** the state is enacted.
- **Chance:** the successor is drawn from a given distribution.
- **Move:** every participant chooses an action, and the actions together give the successor.

Plays may be infinite, since nothing in the definition limits how long deliberation goes on. A participant has a utility on the alternatives and values a state by its expectation. A *stop* is a rule that decides at every history, from what has happened, whether to stop there, and that stops after a bounded number of steps or at a final history.

A voting rule is the case of one move history followed by final ones. What is added is that the state is defined along the way.

**The floor.** A participant i with utility u **has the floor at h** if i has a strategy from h on such that, whatever the others do and for every stop, the expected utility of the state at the stop is at least u(x(h)). The procedure **gives a floor at every stage** if every participant has the floor at every history, for every utility.

The floor says: at no stage can a participant be made worse off, in expectation, than the state then standing, by the others or by the timing of the end. It asks for no model of the others.

## 2. Two local conditions

- **Fair chance.** At every chance history the state is the average of the successors' states, weighted by their probabilities. Along chance the state is a martingale.
- **Safe actions.** At every move history every participant has, for every utility, an action after which the next state is at least as good by that utility as the present one, whatever the others choose.

**Theorem 1.** A staged procedure gives a floor at every stage exactly when chance is fair and every participant has safe actions. *(Proved here. Checked on random finite procedures, built with both conditions, with one of them spoilt at one history, and without structure: the floor holds at every history exactly when both conditions hold at every history, in all of 2,998 cases. Checked in Lean for finite trees, `lean/Alignment/FloorStages.lean`, `theorem1`; the direction from the floor to the two conditions needs at least one participant.)*

*Proof.* Let the floor be given. At a chance history, stopping after one step gives, for every utility u, that the expected utility of the next state is at least that of the present one. Applied to u and to −u, the two are equal for every u, so the state is the average. At a move history, stopping after one step shows that the first action of the participant's strategy is safe.

Conversely, let the participant play a safe action for u at every move history. Along any play, and whatever the others do, the utility of the state then never falls at a move and keeps its expectation at a chance history: it is a submartingale. For a stop that is bounded, the expected utility at the stop is at least the utility at the start. ∎

The strategy in the proof is the same at every history and uses nothing about the others. The simplest safe action is one that keeps the state, a veto; the condition asks for no more than that, and allows more.

**Proposition 2 (consent).** If at a move history every participant plays a safe action for their own utility, the next state is weakly preferred to the present one by every participant. *(Immediate; `lean/Alignment/FloorStages.lean`, `consent`.)*

So in a procedure with a floor at every stage, among participants who use their floor, the state moves in two ways only: by fair chance, and by changes that all accept. This is the form of CORE's two guarantees, the fair call and consent.

**Proposition 3 (why deliberation comes to an end).** Let chance be fair, and let every participant play safe actions for their own utility. Then along almost every play the utility of the state converges for every participant, whether or not the play ends. For every ε > 0 the expected number of stages at which the expected gain of some participant at the next step, given the history, is at least ε, is at most the sum over the participants of the difference between their best alternative and the first state, divided by ε. *(Proved here.)*

*Proof.* Each participant's utility of the state is a bounded submartingale and converges almost surely. Its expected one-step gains, given the history, are not negative and add up along the play to the expected total gain, which is at most the room above the first state. ∎

So among participants who use their floor, deliberation cannot go on bringing gains that anyone would notice: if ε is the least gain a participant cares about, the expected number of stages that still offer some participant such a gain is bounded. This is the formal side of the remark in the CORE paper (Section 9.4) that agreements by interim steps approach their limit without reaching it (Samet 2009) and that a group stops when nobody can gain more than they care about. Nothing in the definition makes the process stop; what stops it is that the participants find no further progress, and in CORE the move that then ends it is the call (Section 9.5 of the paper).

## 3. CORE's two variants

In CORE the state is the agreement in force, or, where there is none, the random ballot among the participants present. A call is a chance history, and it is fair: this is the martingale of the draw (*CORE and the Formal Results*, Section 3). A CORE process is not without end: deliberation may go on as long as the participants wish, but every call removes someone or, after an interim agreement, ends the search, so that at most as many calls as there are participants bring it to a close.

**Proposition 4.**
1. *One-shot variant.* An agreement needs every participant, and without one the random ballot is drawn. Every participant has a safe action at every move history, to refuse. The procedure gives a floor at every stage, and the floor at the root is the endowment.
2. *Sequential variant.* After a removal the remaining group can agree without those removed, who keep their stake. A removed participant has no action. The procedure gives a floor at every stage to the participants present, with respect to changes made while they are present, and gives none to those removed, as soon as some group without them has an agreement open to it that is worse for them than that group's random ballot. Against groups that are only assumed individually rational, a participant keeps the endowment exactly when no single group, facing its own random ballot, can harm an outsider.

*(Part 1 and the first sentences of part 2 are Theorem 1 applied; the last sentence is the criterion of* CORE and the Formal Results, *Section 3b. Lean, `lean/Alignment/FloorCore.lean`, with any finite number of steps of deliberation: part 1 as `prop4_one` and `prop4_one_root`; part 2 for the participants present, with the procedure cut off when the participant is removed, as `prop4_two_present`, and for those removed as `prop4_two_removed`. There the comparison is with the state, which is the agreement in force if there is one and the group's random ballot otherwise. The last sentence is not checked there.)*

Theorem 1 thus explains the difference between the two variants that the CORE paper states as two floors. The sequential variant gives up safe actions for the removed, which is why its guarantee against arbitrary others falls below the endowment, and why the endowment returns exactly when groups cannot or do not harm outsiders. A sequential variant with a floor at every stage for everyone would have to let the removed refuse what harms them, and would lose what removal is for (the paper's Section 7.3). The loss of voice lasts for the one decision: a later decision is a new process with everyone present (the paper's Section 2).

## 4. What the class is not

- **Not strategy-proof.** A floor is a guarantee, not a best reply. Which improvements to propose and to accept is left open by the conditions, and it is there that the strategic regress of *Walls and Strategy* remains (*CORE and the Formal Results*, Section 4).
- **Not efficient by itself.** The procedure in which nothing ever changes has a floor at every stage. The conditions say what may not happen; whether gains are found depends on the moves offered and on the play.
- **Not tied to one fallback.** The first state is arbitrary. That it should be the random ballot follows from other conditions (strategy-proofness or independence with anonymity; *CORE and the Formal Results*, Section 2), not from the floor.

## 5. Reading

*Interpretation.* A rule that computes an outcome from ballots answers one question at one moment. A process with a state at every stage answers a different one at every moment: what holds now, and is this change acceptable to each. Theorem 1 says what it takes for nobody to be pushed below what holds now, and it is what CORE's one-shot variant has: a fair draw and consent. The question without a computable answer, which final outcome would be best, is never put to the procedure. It is left to deliberation, which has no rules, and Proposition 3 says only that deliberation among participants who use their floor runs out of noticeable gains. The obstruction of *Walls and Strategy* is not removed by this; it is in the choice of what to propose and accept.

The process itself ends. What does not end is the series of decisions that a group takes, each one a new process.

## 6. What is not shown

- A series of decisions. Within one process the floor is against the state then standing. Across processes the earlier agreement is not protected (the CORE paper, Sections 2 and 8.3), each process starts with all participants, and what a participant can secure is that process's endowment. What holds over the series is not examined.
- Private information. The floor is stated for a participant who knows their own utility and observes the state; nothing is said about what the state reveals.
- Whether the state itself, and not only its values, converges. It does when the participants' utilities separate the lotteries.
- Stops that are not bounded. For these the floor holds under the usual conditions of optional stopping, since utilities are bounded; the theorem is stated for bounded stops to keep the proof elementary.

## 7. For Lean

Theorem 1 and Proposition 2 are checked for finite trees (`lean/Alignment/FloorStages.lean`): every play ends, chance has finitely many successors, and action sets may be of any size. The others and the stop are taken together as one adversary that sees the whole history. Proposition 3 is checked in `lean/Alignment/FloorConverges.lean` for plays given by their states, where each stage is one of fair chance or one at which the next state is at least as good for every participant (`converges`, `gains_bound`); Proposition 4 is checked in `lean/Alignment/FloorCore.lean`, where CORE's two variants are written as staged procedures, except for its last sentence; the fair call is taken from `lean/Consent/CoreDraw.lean`.

## Computations

`scripts/core/staged_floor.py`: random finite staged procedures with two or three participants and three alternatives; the floor at every history, computed with the stop chosen against the participant, against the two local conditions.

## References

- Samet, D. (2009). What if Achilles and the tortoise were to bargain? An argument against interim agreements. Cited as in the CORE paper; not read for this note.
- *CORE and the Formal Results* (`notes/consent/core-connection.md`), *Walls and Strategy* (`papers/drafts/walls-and-strategy.md`), the CORE paper (`papers/CORE.md`).
