# Overview

*What has been found so far, how the parts hang together, and where the work is heading. For new readers, human or AI, before anything else in the repository. Status: work in progress with heavy use of AI; parts are checked in Lean, and the overall argument still has gaps, which are named in parentheses where they occur.*

*This page is kept short, a few pages at most, and is rewritten as a whole when the picture changes. It is not a log: no dates, no list of latest results, no open questions. Those are in the roadmaps named at the end.*

## The idea

The usual question of alignment is how to make another entity, an AI system, follow a given goal, and which goal to give it. Specifying such a goal requires being sure of ones own goals, and for the goals to be consistent over time. It therefore requires being aligned with oneself. Which begs the question of: What is the right goal to have at all? This applies to those who want to align AI, and equally to an AI system that may be stuck on a goal. We conclude here, that there is no ultimately best goal to choose: every choice has an arbitrary element.

What exists are many goals, each valid in its own context, which can work together or come into conflict. Alignment is then the question of how they interact and where they can form greater wholes. The thesis is that this cannot be conclusively defined, because any definition of a shared goal is a rule over what the participants report, and such a rule can be exploited by reporting strategically (*What Cannot Be Defined from Inside*). Therefore alignment is not a fixed target but an open-ended process: the ideal can be approached without being possessed, and steps towards it can be secured by arguments that anyone can check and that bind whoever accepts them. (Interpretation. That goals and perspectives take the form of reports to a mechanism is assumed, not derived.)

One need not accept this framing to use the intermediate work presented here. Most of it consists of results in social choice, game theory and the theory of contextuality that stand on their own and most of results are checked in Lean.

Behind the thesis is one question: how can information held from different perspectives combine into a whole when there is no shared frame of reference? Voting is where this question is easiest to state exactly.

## Voting as the worked case

Asking everyone how much they value each option and adding up the utilities would be ideal, but voters can exaggerate. Followed through at maximal strategy, exaggeration reduces every election to majority comparisons, and these lead to the option that beats every other, the Condorcet winner. Such an option need not exist: majorities can run in a cycle, A over B over C over A. There is no fraction of a cycle. Either there is one or there is not, and a voter can gain by creating or breaking one. This is why, under mild conditions, no voting rule excludes strategy (Gibbard, Satterthwaite).

## How perspectives combine

The impossibility theorems of social choice have the form known from quantum foundations as contextuality: pieces that are consistent locally, among some voters or some alternatives, do not fit into one global assignment (Bell and the Kochen–Specker theorem). The criteria of voting theory are gluing conditions. We sort the ways in which gluing fails into four levels (draft *Four Levels of Obstruction*):

1. no assignment is consistent even locally (Young–Levenglick and the no-show paradox, read for winners drawn jointly);
2. local assignments exist, a global one does not (contextuality);
3. global solutions exist, but each privileges someone (Arrow, Gibbard–Satterthwaite: the solutions are the dictators);
4. a solution that treats everyone alike.

The level depends on scale. With three alternatives, consistent rules that elect every Condorcet winner pass through all four levels as the electorate grows, and end at eight voters for deterministic rules and at nine for lotteries (proved, mostly in Lean).

Three results connect the levels. A fair mixture of the privileged solutions is the only escape at level 3: the lotteries compatible with Arrow's conditions are exactly the mixtures of dictatorships (in Lean). Forgetting who is who turns level 3 into level 2, and conversely every contextual model is a consistent one on finitely many copies that are told apart (proved; known in coding theory in another form). And a symmetry that cannot be kept has to go somewhere: into the outcome as a paradox, into the rule as a dictator or tie-breaker, or into a lottery.

The same form appears in the paradoxes of self-reference. A Condorcet cycle and the Liar are loops of the same kind over different spaces of values. (The link between contextuality and undecidability is so far a shared form. To make it one statement is a task on the roadmap.)

## Strategy and undecidability

Strategy is where the halting problem enters. Every procedure with at least three outcomes is either a dictatorship or leaves some participant without any program that always computes a best reply to the others; revising the procedure by a further fixed procedure does not help (in Lean). With lotteries as outcomes a procedure can avoid this only by being inefficient before the draw. This is the first half of the thesis, for mechanisms: a fixed definition is dictatorial, exploitable or wasteful. (Against opponents who are themselves rational the barrier is narrower and fails for some procedures.)

## What can be built

If the top cannot be defined, a floor can. The one question a majority can settle without a cycle is whether anyone may take over, and the refusal is forced as long as positions on future issues are unknown (small model, in Lean; it fails for fixed blocs, and what remains for everyone is a proportional share). Above the floor, improvement comes by consent, for which CORE is a procedure (below). Majority decisions do not compose across levels of delegation, and proportional lotteries do (classified; draft *Representative Consistency with Lotteries*).

Two fair lotteries recur. The random ballot, which lets a randomly drawn voter decide, is the one that resists strategy, and it is CORE's fallback. The maximal lottery is the one that respects majorities and consistency, but it remains subject to strategy, so its use is a different one, and where it belongs in this picture is open. (That strategic voting itself settles on the maximal lottery is observed only for an idealised way of voting. If a stable strategic attractor exists is an open question.)

The step from these models to the conduct of people or AI systems is set out in *The Floor and the Open Question*. (It is an argument, not a theorem, and "a process without a fixed end" has no formal statement yet.)

## The main threads

**Consistency as gluing** (roadmap thread A). The heart of the formal work, summarised above: electorates and their parts as contexts, the consistency criterion as the condition that local results glue, and the thresholds at which this fails. Also here: a map of the known voting paradoxes, the case of four alternatives, and the result that at eight voters a deterministic consistent rule exists once every profile is allowed two readings (computed). Notes: *Consistency as an Extension Problem*, *Covers and Division*, *A Map of Voting Paradoxes*.

**Where the symmetry goes** (thread B). Arrow's theorem as a winding number, one per voter, which unanimity makes add up to one; for lotteries the numbers are the weights of the mixture of dictatorships. For continuous rules the question becomes one of topology, with the answer that a unanimous rule symmetric under a group of voters exists exactly when the group leaves some voter fixed (from four alternatives on). Notes: *Where the Symmetry Goes*, *The Global Form*, *Equivariant Obstructions*.

**Equality of voters and alternatives.** An example of how a careful analysis can join criteria that otherwise conflict. That opposite voters cancel, and that an alternative neither gains nor loses by having similar alternatives beside it, cannot both hold (in Lean). The conflict sits only at ties, and two exceptions are forced. Stated with these exceptions, the two become one criterion, which maximal lotteries and two well-known Condorcet methods satisfy with a suitable tie-breaker. Note: *Equality of Voters and Alternatives*.

**Cycles and twists** (thread C). The Condorcet cycle as a winding that can take any whole number, the Liar as a twist that is only even or odd, and the spaces on which each lives. Draft: *Cycles and Twists*.

**Strategy as a halting problem** (thread D). The theorem of the section above, and the question for which procedures the barrier also holds against rational opponents: it does for large classes, and counterexamples exist in which all participants share a veto. Draft: *Walls and Strategy*.

**CORE** (thread G). The finished paper describes the procedure: deliberation towards unanimity, in which anyone may call for a random participant to be removed, so that the fallback is a fair lottery over the participants. Later results, collected for a follow-up: what singles out the fallback, what each participant is guaranteed against others who act rationally, and how the room for agreement depends on how tightly positions are held. (CORE is not strategy-proof: the fallback is, and deliberation carries the barrier of the previous section.) Notes: *CORE and the Formal Results*, *Agreement and Width*.

**Strategic information** (thread H). Below the frontier set by the impossibility theorems, voting methods are compared by what their ballots can carry when every voter responds to the same poll in the same way. The clearest result: approval voting allows every best reply that plurality allows and carries more, the leader's comparison with every other candidate instead of one comparison, so it can improve on plurality without a cost. Among the other methods compared the order is not clear. Draft: *What a Ballot Can Carry*.

**Smaller threads.** *A Ladder of Lost Properties* (thread E) relates successive breakdowns of order, commutativity and associativity in collective choice to the normed division algebras; it is speculative except for two parts that became theorems elsewhere. An applied voting rule that weights two signals by measured inconsistency (thread F) was tested with a negative result: what resists strategy is bounded influence per voter.

## Where things are

- `notes/roadmap.md`: all threads of the mathematical work, what is in hand, what is missing, and the order of work.
- `notes/alignment/roadmap.md`: the alignment argument step by step with the status of each step, and its threads.
- `lean/roadmap.md`: what is still to be formalised.
- `papers/` holds the finished paper, `papers/drafts/` the drafts named above, `notes/` the working notes behind them, `scripts/` the computations. Each folder has an index.

The many side results (thresholds for small electorates, classifications of special procedures, counterexamples) are there to make sure of the details on which the main line rests. A result belongs on this page if it changes one of the sections above; otherwise it belongs in a note and a roadmap.
