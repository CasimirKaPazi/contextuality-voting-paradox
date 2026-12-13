# A Loop Placed in Time

*Working note for the item "running the loop as play" under key question K3 of the main roadmap. A run of a loop of contexts is the loop unrolled along the stages of a process. With it the three cases of a loop become three kinds of process, the strategic diagonal in time asks for a fixed point for some answer of the others and no longer for every answer, and the averages of a run approach a lottery that the loop leaves in place. The propositions are elementary and are proved here and checked in Lean (`lean/LoopInTime.lean`); the convergence for the leader rule is cited from another note of this repository. A run without rest is not yet "a process without a fixed end" in the sense of key question 4 of the alignment roadmap, and Section 5 says why: open-endedness there means that the course of the process cannot be predicted, and a run of a fixed loop can. It continues* Loops of Relations *and* Loops inside a System *and uses their notation.*

## 1. Runs

A loop of contexts has a monodromy M, the relation "once around" on the values of its first variable, and a global section is a value x with x M x (*Loops of Relations*, Proposition 1). A **run** of the loop is a sequence x₀, x₁, x₂, … of values with x_t M x_{t+1} for every t. It is the loop unrolled along the stages of a process: between two consecutive stages every context of the loop holds, and nothing is asked between a stage and itself.

The unrolled loop is a line and has no loop in it, so nothing obstructs a run except the lack of a next value. This is the first mechanism of *The Switch Between Fixed Point and No Fixed Point*, used here on purpose.

A run of a loop that has no global section is a process with a state at every stage and no state at which it stays. The rest of the note says what holds for such runs and what they leave out.

## 2. Three kinds of process

**Proposition 1.**
(a) A run exists exactly when the loop can be run, that is, when some non-empty set of values is closed under successors (*Loops inside a System*, Section 2). On finite value sets this is the existence of a compatible model.
(b) A run that stays at one value exists exactly when the loop has a section. In a loop without section no run stays where it is, at any stage.
(c) On a finite set of values, a loop that can be run has a run that returns to its start after some number k of stages. This is a section on the k-fold cover, read as a period.
(d) If the monodromy is the single move of a group that acts freely, the run from any value returns after k stages exactly when the order of the move divides k. With a move of infinite order no run ever returns.

*Proof.* (a) Follow successors inside the set; conversely the values of a run form such a set. (b) A constant run is a value with x M x. If x_{t+1} = x_t then x_t M x_t. (c) Proposition 1(c) of *Loops of Relations*. (d) The run is x, h·x, h²·x, …, and h^k·x = x only if h^k is the identity. ∎

So the levels of a loop are kinds of process.

| The loop | The process |
|---|---|
| cannot be run (level 1 on finite value sets) | stops: at some stage there is no next state |
| can be run and has no section (contextual) | has a state at every stage and never stays at one; on finite value sets it can return, with a period; with a move of infinite order it never returns |
| has a section | can stay at one state |

The middle row is a process that has no end in one sense. It excludes two things: an end by rest, which would be a section, and an end by breaking off, which is level 1. The Liar in time is the alternation true, false, true, …, with period two. The Condorcet staircase in time climbs without return.

**Proposition 2 (stages and levels are the same).** A tower of rows of a system, each row one step further around the loop than the row before at every input, is the same as a run at every input. *(Immediate.)* So the hierarchy of *Loops inside a System*, Proposition 6, in which every level speaks about the one below, is a process read at one input, and a process is such a hierarchy in which the levels come one after another. The number of rows a loop needs is the period of its runs.

## 3. The diagonal in time

In the table of a game form the strategic obstruction asks for more than a section. A strategist is correct against opponents who answer after reading it only at a universal fixed point, a strategy that is a best reply to every answer allowed to the opponents (*Loops inside a System*, Theorem 5).

Now let the procedure have stages, and let it publish a state at each stage. At every stage each side moves knowing the earlier states and not the others' present move. A **play** is a sequence of pairs (b_t, c_t) in which b_{t+1} is a best reply to c_t and c_{t+1} a best reply to b_t.

**Theorem 3.** (a) If every move has a best reply, a play exists from every starting pair: the procedure has a state at every stage, and at every stage each side's move is a best reply to the state before. (b) A play at rest exists exactly at a pair of mutual best replies, that is, at a section of the loop whose two edges are the two best-reply relations. No condition on the other answers the opponent might give is needed. *(Proved; checked in Lean, `exists_play`, `play_rest_iff`.)*

So placing the loop in time changes the quantifier. In the table the strategist needs a fixed point for every choice of the opponents. In time rest needs a fixed point for some choice, the one the opponents make. The difference between the strategic obstruction and the others, which *Loops of Relations* states as universal against existential fixed points, comes from who moves last. Where every side answers the last state, no side moves last.

What makes this so is that the sides answer states and not programs. If at some stage an opponent can run the strategist's computation for that stage and answer its present move, the table of Theorem 5 is back at that stage. Time alone does not remove the diagonal. A procedure in which present moves are made without knowledge of one another does. *(This paragraph states the assumption of Theorem 3; it is not a further result.)*

Together with Theorem 3 of *Walls and Strategy* this gives three options for a procedure with at least three outcomes, and each occurs:
- a dictator, with a dominant strategy for everyone;
- a table without one, in which some participant has no program that is always right: it does not halt or it errs;
- stages, at each of which every participant is right about the stage before, and which come to rest exactly at equilibria; where there is none the process has no end, and carries the loop as a period or as a climb.

This is a third option of the kind that thread T3 of the alignment roadmap asks for, beside dictatorship and the inefficient lottery. *(The three options are proved as stated.)*

## 4. What a process without end approaches

A run that never rests still has averages. For a sequence x₀, x₁, … let the average over the first N stages be the lottery that gives each value the share of the stages 0, …, N − 1 at which it occurs.

**Proposition 4.** For any sequence and any value v, the number of stages among 1, …, N with value v and the number among 0, …, N − 1 differ by at most one, and they differ only if v is the value of the first or of the last of these stages. So the average over the first N stages and the average one stage later differ at two values at most, by 1/N at each. *(Proved; checked in Lean, `count_shift`.)*

If the monodromy is a function h, the average one stage later is the image of the average under h. So the averages of every run are lotteries that h moves by 2/N at most: they approach the lotteries that h leaves in place. If the run returns with period k, the average over a period is left in place exactly; it is the uniform lottery on the period. If the run never returns, as for the slide, no lottery is left in place and the averages come as near as one likes (*Loops inside a System*, Proposition 11, which is the case of the slide).

A run that never rests therefore approaches a resting point one level up, among lotteries. Read as a rule, "draw one of the first N stages at random and take its state" is a lottery that one further stage changes by 2/N at most. *(The statement about averages is proved. The reading as a rule is interpretation.)*

**The strategic case.** For the leader rule with remembered polls this is the result of *The Leader Rule with Memory as Fictitious Play*. There each stage answers the average of the earlier stages and not only the last one, the play does not come to rest when the majority relation has a cycle, and the frequencies of the leaders approach the maximal lottery, at the rate 1/t in continuous time and, for three candidates, 1/√t in rounds. The maximal lottery is the resting point one level up: it is the equilibrium of the game of majority margins among lotteries, where no equilibrium exists among candidates. *(Cited from that note; the convergence in rounds for larger cycles is open there, key question K1.)* The plain averages of Proposition 4 and the frequencies of that play are not the same thing. A run of best replies to the last state has averages that are nearly left in place by the step, and these need not be the maximal lottery; the maximal lottery is reached by answering the averages. Which lottery a run approaches depends on what each stage answers. *An Urn with K Draws* works this out for one family, between the maximal lottery and the random ballot.

## 5. What a run is not

- **It is not open-ended in the sense of the thesis.** There open-endedness means that the course of the process cannot be predicted, as the behaviour of a program can be undecidable. A run of a fixed loop can be predicted: with a function as monodromy the state at every stage is computed from the first, and on finite value sets every such run ends in a period. "Never rests" is weaker than "cannot be predicted". The statement wanted would say that no participant, and no program available to the participants, computes the course of the process; the diagonal of *Loops inside a System* (Theorems 3 and 4) is the place to look for it, since a participant who can run any predictor and then act otherwise is a loop without section through the predictor. This is not worked out here.
- **One loop.** A run goes around one loop. The scenarios of Arrow's and Gibbard's theorems are products of loops for three alternatives (*Loops inside a System*, Section 9) and not loops beyond.
- **A fixed loop.** The loop does not change along the run. A process in which the participants or their goals change is not described.
- **No direction.** A run has no measure of getting better. Proposition 4 gives an approach of averages to a lottery, not an improvement of states. That improvement above the floors comes by consent is a different statement of the alignment roadmap and is not touched here.
- **A decision that has to be taken.** A run gives a state at every stage and never a final one. If a decision is needed at some stage, a rule for stopping has to be added, and the rule is a new edge. The fallback of CORE is such a rule (*A Floor at Every Stage of a Decision*).

*Earlier statements this draws on.* That a section of a cover is a consistent history over rounds, and a model of a loop the average of such histories, is the reading "the paradox spread over time" of *Covers and Division*, Section 5, with its Proposition 2. The present note adds the run as the object, the play with its change of quantifier, and the bound on the averages of any run.

## References

- *Loops of Relations*; *Loops inside a System*; *Covers and Division*; *The Switch Between Fixed Point and No Fixed Point*; *The Leader Rule with Memory as Fictitious Play*; *A Floor at Every Stage of a Decision* (working notes, this repository); *Walls and Strategy* (draft, this repository).
