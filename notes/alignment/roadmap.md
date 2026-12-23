# Towards a Mathematics of Alignment: Roadmap

*Working note. It states which part of the alignment question this repository can make precise, what is already in hand, and which threads of theory and formalisation are realistic next steps. It refers to the other notes for every result and adds none of its own. The essays that first set out the picture (Hiveism 2025a, 2025b) were written to point in a direction, not as claims for a paper; where the formal work has since corrected them, Section 7 says so. The note follows the outline of the overview (`OVERVIEW.md`): the argument step by step (Section 3), what matters most now and what can be finished soon (Section 4), then the threads under the two halves of the thesis (Section 5).*

## 1. The question, and what the social-choice side can say about it

Alignment is usually posed as the choice of a goal: which goal should an agent be given so that it stays aligned with us. The view taken here is that no such goal can be conclusively defined. The reason is not that there is nothing to agree on, but that every agreement is local to those who reach it, and local agreements need not combine into one. What there is are many goals, each in its own context, which work together in places and conflict in others, and this is ongoing. What alignment is beyond that is described here from several sides and not defined.

This has the form of a local-to-global problem, and social choice is the part of mathematics in which it can be stated exactly. Perspectives become participants, goals become their preferences or ballots, a shared goal becomes an aggregation rule, and a local agreement becomes an agreement within a group. In this language the repository can say three kinds of thing:

1. **Negative statements**: no rule that combines given perspectives into one outcome satisfies given conditions, and which way it fails (Section 6, the four levels).
2. **Constructive statements**: mechanisms that place the unavoidable obstruction where it does least harm, in a fair lottery or in a process without fixed end, with guarantees that hold regardless of what the participants want.
3. **Statements about scale and time**: how agreements behave when groups are joined, extended or nested, and when the process runs on.

A mathematics of alignment in this sense is not a theorem that states the right goal. It consists of theorems of the first two kinds, the negative ones about what cannot be had, the constructive ones about what can.

## 2. What lies outside this repository

Four parts of the wider picture are not questions of social choice, and the work here will not close them on its own. They are recorded as gaps.

**From goals to mechanisms.** Every statement below concerns rules or procedures over reported perspectives. That a goal shared by everyone would have to take this form, so that the theorems about mechanisms apply to it, is a claim about what goals and perspectives are. It belongs to the physics and philosophy of mind behind the project and is assumed here, not derived.

**The inverse attractor.** The essays describe alignment as an attractor, and also as an inverse or anti-attractor: not a point to approach but the letting go of any fixed goal, so that what is approached is the open space between attractors. This is meant as a pointer, not as a dynamical claim, and it has no formal counterpart here. At most a dynamic or evolutionary argument might show that what holds on to nothing is the most stable over time. The formal results bear on it only indirectly. Incompleteness, undefinability and undecidability recur throughout them, and an orientation towards what cannot be defined or reached cannot itself become a fixed goal. Whether this can be made precise is left open.

One thing can be said about the picture. It is easily read as one landscape, too large to survey, in which goals are the places that pull and somebody moves about. There is no such landscape common to all, for two reasons. It would have to contain all of reality, and views that agree wherever they overlap need not be views of one whole. And it would have to contain the views themselves, the one that describes the landscape included, and no view takes itself in without an outside or a hole (*Agreement between Views*, `../loops/agreement-between-views.md`, Sections 1 and 2). So pulls that are consistent wherever one stands can lead round in a circle, and then nothing is downhill for the whole. What does not depend on the standpoint is not a place of rest but what is left over on going round; for games this is a statement (*The Three Parts of a Game*, Section 6; *Flat Squares*). Nor is there somebody apart from the view who decides whether to follow a pull. The same holds for this description: it is one more view, and it has an outside. *(Interpretation. The statements cited are about systems of programs, loops and games, and not about minds.)*

**A reason beyond interest.** The argument here gives one answer to "why should I?": cooperation is better even for one's own interest, within the reach stated at the end of Section 3. The essays give a second: that self-interest does not survive an examination of one's own goals, and that what remains is care for those affected. The second is not a statement about mechanisms and has no counterpart here. Nor is anything said about what participants would do who act from it; the models take everyone at their most self-interested.

**Grounding and application.** That value is grounded in experience, how the mechanisms would be used by or among AI systems, and whether a network of agents acting this way prevails over others are matters for other work. They are mentioned only as context.

## 3. The argument, step by step

The essay *The Floor and the Open Question* states the argument in eight steps, and the overview (`OVERVIEW.md`) follows the same line. Where each step stands; "by hand" means proved in a note and not yet checked in Lean. Steps 1 to 3 are the negative half of the thesis, steps 4 to 8 the constructive half.

| Step | Claim | Status |
|---|---|---|
| 1 | There is no view from outside | Proved, checked in Lean (*What Cannot Be Defined from Inside*) |
| 2 | A fixed target is a shortcut | Argument; for revision of the rule to finite depth, proved in the same note |
| 3 | Defined, but not decided | The best course exists and is not computable by those concerned: same note |
| 4 | Strategy settles on the maximal lottery | Conjecture, weakened. Proved in continuous time and in rounds, for any number of candidates (checked in Lean; with a rate in rounds when the strong components of the majority relation have at most three members), for voters who follow the leader rule exactly, remember all polls and take as challenger the candidate who came second (*The Leader Rule with Memory as Fictitious Play*); lost, with every bound but a Pareto condition, when any one of these is removed (*The Leader Rule without Its Assumptions*). Exact best replies depart from the rule. With exact replies the play is, in welfare, about level with the maximal lottery: better on average without a Condorcet winner, slightly worse with one, and not bounded by it case by case. Under approval no runaway to an unwanted candidate is possible, and in short searches from the honest poll the loss stayed close to that of the maximal lottery (*Strategy and the Maximal Lottery*); but exact play can stay at a poll where a Condorcet winner comes last, and the honest poll can be such a poll (*What a Leader Can Lose under Approval*, Sections 3 and 4). With the maximal lottery itself as the rule, three candidates and voters who can act in majorities, the reports rest on a sincere Condorcet winner or on the uniform lottery, not on the maximal lottery of the sincere profile (*Where Strategic Reports Can Rest*, Theorem 9). As a bound: every maximal lottery, and so the idealised play in the limit, loses at most half the utility scale per voter, sharply; the play without memory can lose nearly all of it (*Bounds on the Loss from Rankings*, checked in Lean) |
| 5 | Majority cannot be delegated upward | Elementary. The share and consent can: the random ballot under every grouping, and consent when groups count by size and pass on what their members accept (*Consent across Levels of Delegation*) |
| 6 | The refusal of takeover is forced | Proved and checked in Lean, in a small model: forced before future positions are known, not after. With two tight blocs of nearly equal size (computed; the tables checked in Lean in whole numbers) it fails for a bloc confident of staying the larger, and returns for voters unsure of it; what remains in any case is the proportional baseline (*When the Refusal of Takeover Is Forced*, Section 2) |
| 7 | A floor, improved on only by consent | The guarantees of CORE (paper). With everything known, consent itself separates a common aim from a conflict of interests: holdings are the endowment plus the surpluses of groups (checked in Lean). With a few unrelated candidates consent adds little to the random ballot, and the maximal lottery, far higher in total welfare, leaves up to almost half below their share (*When the Refusal of Takeover Is Forced*, Section 5). While future positions are open, majority rule improves on the random ballot for every voter and so is reached from it by agreement; a group that votes together and is outnumbered prefers to keep its share (Proposition 7). Once interests or competence are uncertain, a first model: advice is followed in full or not at all, and only for decisions that could take less than a bound set by the odds that the adviser is sound (*Advice When a Conflict of Interests Is Possible*, checked in Lean). With others who see what a decision takes and can stop it, their regard adds up, and stopping a good proposal is an error of the same kind (*Who Has to Be Silent*, *False Alarms*, checked in Lean); beyond small models of one decision this is open. A floor under a vote holds over repeated decisions if the fall-back stays or a single voter can call, and otherwise can be taken in steps (*Calling against a Vote*, checked in Lean) |
| 8 | The same shape in one agent | Proved and checked in Lean: weight on common-aim questions can be raised only by outside evidence; the refusal of takeover does not depend on competence. The step from the models to conduct is interpretation |

The weakest links are 4 (holds only for an idealised behaviour), 6 (it needs majorities that form anew on each issue) and 7 (mixed decisions once there is uncertainty).

### Whom the argument reaches

The steps above argue with someone who does not already want alignment. Participants are modelled with fixed goals, defended by every strategic means, and the results are guarantees for that worst case. What participants who understand the argument would do is not modelled. The reason on offer is each participant's own interest, and it reaches as far as the following hold.

- *The others can check and respond.* Then cooperation that is conditional on the other's conduct pays, and the floors can be held (steps 6 and 7; for agents that can read each other's reasoning, the results on cooperation by Löb's theorem, `lean-targets.md`, Section 2.1; for those who can only watch, the three conditions of *Reading and Watching*).
- *One's own future position is open.* Then every voter but the would-be ruler does worse under that rule, and a bloc unsure of staying the larger refuses as well (step 6).
- *One's own values may be wrong, and one cares about that.* Then even a participant with a decisive advantage has reason to keep others able to correct it, since nothing it observes of itself can settle the doubt (step 8, Lemma 3).

It does not reach a participant that does not model others at all, one that is certain both of a decisive advantage and of its own values, or one that does not care whether it is wrong. No argument of this kind will. For these the steps offer no persuasion, only what the others can hold against them: the refusal of takeover and the proportional share. The claim of the whole is therefore not that it convinces everyone, but that it convinces those it can reach and tells them what to hold. *(Interpretation.)*

## 4. What matters now

### Key questions

Each entry gives the question, what is answered, and what is open. The results are in the notes named, with their proofs and limits. Most questions have at least a first answer, and what remains is largely detail. The first two are shared with the main roadmap (`notes/roadmap.md`, Section 1, K1 and K2). The numbers are kept, since the notes refer to them.

**1. Does a strategic attractor exist, and under which conditions?** (step 4; T5, T6) Is there a level that strategic play reaches and does not leave?
- *Answered.* For an idealised way of voting play approaches the maximal lottery (*The Leader Rule with Memory as Fictitious Play*). If any assumption is removed this is lost (*The Leader Rule without Its Assumptions*). With exact best replies under approval, play stays about level with the maximal lottery in welfare on average (*Strategy and the Maximal Lottery*). Reports under the maximal lottery itself rest elsewhere (*Where Strategic Reports Can Rest*). Wherever play approaches a maximal lottery it loses at most half the utility scale per voter; without memory it can lose nearly all (*Bounds on the Loss from Rankings*). A leader under approval has bounds of its own (*What a Leader Can Lose under Approval*). A scale between the maximal lottery and the random ballot is in *An Urn with K Draws*.
- *Open.* What decides between resting, cycling and locking on one candidate away from the idealised play; the details listed under K1. If there is no attractor in general, step 4 has to be stated as a bound.

**2. Delegation across levels, for unanimous agreement and for CORE.** (steps 5 and 7; T4)
- *Answered in its main part* (*Consent across Levels of Delegation*). Consent composes when groups count by size and pass on what their members accept, not a decision. If groups settle among themselves first, the endowment is unchanged and outsiders' holdings move by the groups' surpluses.
- *Open.* What is listed under K2.

**3. Decisions that mix a common aim with a conflict of interests, under uncertainty.** (steps 7 and 8) A conflict can be presented as a question of competence.
- *Answered in steps.* Advice is worth following exactly when what the decision could take is below a bound set by the odds that the adviser is sound (*Advice When a Conflict of Interests Is Possible*). The regard of those who see a taking and can stop it adds up (*Who Has to Be Silent*). Stopping a good proposal is a taking as well (*False Alarms*). A record of good conduct builds trust only of the size of what was at stake (*Trust Built on Small Stakes*). How a game divides into a common aim, opposed positions and a mixture, with everything known, is in *The Three Parts of a Game*.
- *Open.* One model with both components and private information about which is which; an interest in either direction; honest mistakes, and kinds that change with strength.

**4. A formal statement of "a process without a fixed end".** (T3) Open-endedness is meant as undecidability, not as unpredictability and not as hardness relative to capability.
- *Answered in the negative* (*Open-Endedness Cannot Be Defined from Inside*). A definition that the participants could apply is a test, and the process can read the test. What can be had are answers that are right from some stage on and at no stage known to be, and floors that are kept step by step. Weaker statements are in *Runs, Models and Grounds of a Loop* and *Who Can Compute Whom*.
- *Open.* Any description of such a process beyond what holds at its steps; rules revised by rules without bound of depth; tests that draw; a setting in which the participants' aims occur in the statements and not only in the reading.

**5. Cooperation between agents that can read each other's reasoning.** (steps 1 to 3, turned constructive; T6)
- *Answered in part* (*Cooperation and Regard*; *Reading and Watching*; Section 5 of *Runs, Models and Grounds of a Loop*). No program cooperates with exactly those that cooperate with it, but "never be exploited, and cooperate with everyone whose cooperation can be proved" can be had. For three or more, cooperation that is conditional on everyone comes to consent. Instead of reading the other one can watch, if what was done can be seen, no single stage is large against what follows, and no stage is known to be the last.
- *Open.* Observations with error; more than two sides; what linking decisions gains; opponents that draw; agreements of a part that harm nobody outside it; a common unit for utilities; whether sincere voting can be a checkable property of a rule.
- *Cooperating outright as a way of saying "I do not know".* Let two programs copy each other and give up with probabilities ε₁, ε₂, and let one that gives up cooperate with probability g₁, g₂. Then the first cooperates with probability (ε₁g₁ + (1 − ε₁)ε₂g₂)/(ε₁ + ε₂ − ε₁ε₂). So giving up ends the regress, and what comes out is the default. *Open:* for which games cooperation is the best reply of one who does not know, and what an opponent gains who knows ε.

**6. What a majority can ask for under consent.** (step 7) Size still counts under consent, but only above the floor.
- *Answered for two sides* (*When the Refusal of Takeover Is Forced*, Propositions 8 to 10; for an open future, *The Three Parts of a Game*, Proposition 7).
- *Floors inside floors.* A vote proposes, and a group can call for the fall-back. *Answered in a first form* (*Calling against a Vote*): what the winner has to give, and why only a call open to every single voter is a floor that names everyone.
- *Open.* Which agreement each bargaining rule picks when the acceptable ones do not lie on one segment; for calls, endowments that the proposer does not know, settlements before a call, and voters who look ahead.

**7. Three sides, any two of which outnumber the third.** (steps 4, 6 and 7)
- *What coalitions can force* is in hand: under majority a threat reaches beyond one's size, while under the random ballot and under consent it is bounded by the probability a pair holds (*Power and Rest*; *Power and Rest with Lotteries*; *Consent across Levels of Delegation*).
- *Open.* The version in which the three pairs are contexts and the question is whether their answers fit together. It is not yet formulated: what the two-sided case of a pair is when a third side is present, and what a side has to keep the same.

**8. Letting go of certainty.** (steps 1 to 3, turned constructive; continues 3 and 5) If one side alone lowers its certainty it can lose by it, so "I do not know" is the cooperative move in a game. All parts have a first form.

*(a) How much has to be let go.* If n claims cannot all hold and any n − 1 can, what is given up has to add up to at least 1. Even chances are a claim and leaving the answer open is not; the second is safe where one can refuse (*How Much Has to Be Let Go*). *Open:* participants who hide their limits; contradictions that overlap.

*(b) Following the recursion to its resting point.* *Done* (*A Map inside the Map*).

*(c) The vow as a floor.* Do not let a belief or a goal decide whether it gets questioned (*The Vow as a Floor*). A hold that is not fed fades, and seeing what feeds it can end the feeding. On the level of a society the refusal of takeover does the same; it is necessary and not sufficient. *Open:* how to notice from inside that a belief chooses what is met; a delusion that all share; beliefs that carry themselves and are worth having, such as trust.

*(d) The orthogonality thesis.* No goal is taken to be right. Within a context a goal conflicts more or less with its surroundings, a refusal is this conflict stated by the one who has it, and a verdict that is fixed in advance is no evidence (*What Counts as Evidence about a Goal*). *Open:* those who cannot be asked; how the powerful can learn how free the answers are; goals that revise each other over time.

*(e) Rules, their exceptions, and who decides on them.* For every rule there is a case in which it does harm and the other choice would not, and there is no highest level at which this ends (*Rules and Exceptions*). A matter stays with the smaller group unless someone calls it up (*Calling the Wider Group*). *Not captured:* the wanting to become better at judging, which cannot be one of the rules. *Open:* what calling costs, small harms to many, and those who cannot call.

*(f) Widening, and levels that are not given.* Holding positions less tightly makes agreement possible, and the levels need not be put in. Three questions were asked. (i) Can an order of constraints be read from the splits of a group whose positions get tighter? (ii) Does going back to a wider level only forget? (iii) How much widening makes views fit that depend on their context? For (iii), on a loop what has to be forgotten is exactly what changes on the way round (*Widening until It Fits*). The comparisons of a majority cycle fit as long as each is held with the share of the votes behind it (*Widening the Majority Cycle*). For independent questions (i) holds (*Order from Splits*). (ii) holds there for even division, and not for majorities let in from the strongest down. *Open, and of low priority:* loops that share questions; questions that depend on each other; members who weigh the questions differently.

### The next large piece: papers

The results are to be turned into a series of papers with a reading order, each referring only to results of those before it. This needs, first, a judgement of what makes a paper: which results belong together, which carry the general idea, and which stay notes. No new topics are needed for it. A general theory of alignment in the abstract is not in hand; it is a long-term matter and may not be needed.

### Can be finished soon

- **T1.** Its open point: a precedent for the reading in Tarski's sense. Whether the barrier against rational others survives composition is answered for two stages (*What Cannot Be Defined from Inside*, Section 7a).
- **T2.** The table of conflicts has every row placed. Mongin's conflict under the strong Pareto condition is of two kinds: at level 1, by eleven acts, where the members order a pair of consequences oppositely, and without any conflict on finitely many acts where they order all consequences alike, the impossibility resting there on Savage's divisibility postulate. One case in between is settled only in an example: a member indifferent between two consequences that another orders.
- **T5.** The remaining computation on small cases of how manipulable each fallback is.
- **T7.** The first step: the existing measures compared on common examples.
- **Lean.** The tables on blocs of *When the Refusal of Takeover Is Forced* are checked in whole numbers (`lean/Alignment/BlocsTables.lean`). What remains is the identity between the binomial formula they are checked against and the chance defined over all votes, for all sizes.

### Longer, or open-ended

- **What is open under the key questions** above.
- **T2.** Level-2 obstructions beyond loops; which part of a symmetry a merging removes.
- **T4.** Order and bracketing of participants (the conjecture of *A Ladder of Lost Properties*); the drift of an assembly under delegation, as a quantity.
- **T6.** The remaining tight forms; randomised strategists; the call game with a proposed outcome.

### Set aside

- **T3**, of which key question 4 now has its negative statement; what is missing is listed there, and none of it is a next step by itself.

## 5. Threads

The threads are theory building and formalisation that can be done here. Each names its question, what exists, and a first step. Results and open problems from outside the repository that bear on them are collected in *Outside work and possible Lean targets* (`lean-targets.md`); the threads below point to its sections. They are grouped by the half of the thesis they serve, and keep their numbers. T2 builds on threads A and B of the main roadmap; T4 and T6 run alongside its threads A and D, where their open questions also sit.

### The negative half: what cannot be had

*Steps 1 to 3 of the argument, and the part of step 4 that concerns agents who reason about each other.*

#### T1. Undefinability as one statement

*Question.* State, in the language of alignment, what Theorems 3 and 6 of *Walls and Strategy* say: a shared goal defined as a rule over reported perspectives is either a dictatorship, or exploitable in a sense with no computable defence, or inefficient by construction. Make every hypothesis explicit, including what counts as a rule and what is left outside (open deliberation, perspectives that change).

*Exists.* Both theorems, checked in Lean or with one assumption from Gibbard.

*Status.* Written up in *What Cannot Be Defined from Inside* (`undefinability.md`): the statement, the distinction between inside and outside, two senses of exploitation, a corollary that revising the rule by another fixed procedure does not escape, the conditions under which the barrier against rational others can vanish, and the limits. The corollary is checked in Lean for any finite depth of composition (`lean/Alignment/Composition.lean`). For a procedure of two stages the barrier against rational others is inherited from the stages, and nothing is added, when the others are rational after every result of the first stage; when they are held to a best reply only in the play that occurs, it can appear where no stage has it and be absent where one has it (Section 7a there, checked in Lean). Open there: a precedent for the reading in Tarski's sense. *Outside:* whether coherent extrapolated volition can be defined is the same question asked of the best-known proposal (`lean-targets.md`, Section 3.1).

#### T2. A classification of conflicts

*Question.* Sort conflicts between goals by level and by the exits each level admits, so that "these two goals conflict" can be refined to "they conflict in this way, and this is what can be given up".

*Exists.* The four levels, their exits (*Four Levels*, Section 6), the division from level 3 to level 2, the electorate thresholds.

*First steps.*
- *Outside:* aggregation under disagreeing beliefs (Mongin's impossibility) as a candidate for the table (`lean-targets.md`, Sections 2.2 and 3.6). *Placed in part* (Mongin 1995 read in full): with Pareto indifference or the weak Pareto condition, and independent beliefs and tastes, the solutions are the members' own preferences, which is the pattern of level 3 at a single profile; with the strong Pareto condition there is no solution, and for members who differ in beliefs and order some pair of consequences oppositely this is at level 1: eleven acts on four states suffice, because the strong condition fixes comparisons in which one member is indifferent (*A Table of Conflicts*, Section 3.5, checked in Lean). For members who order all consequences alike and differ in beliefs and in intensity, following the first member and then the second satisfies Savage's postulates other than divisibility together with the strong Pareto condition, on every state space, so no finite set of acts shows the conflict; for two members who are indifferent between no two consequences an observer on finitely many acts exists exactly when they order all consequences alike (same section, checked in Lean).
- A table of known incompatibilities placed by level and exit, extending the placements in *Where the Symmetry Goes*, Section 6, and *Four Levels*, Section 3a. *Done as far as the notes reach* (*A Table of Conflicts by Level and Exit*, `notes/consistency/table-of-conflicts.md`): each row names its scenario, its level, on what the placement rests, and the exits with their cost. Sen's conflict is at level 1 and the tie in May's theorem at level 3. Quota with freedom from the population paradox in apportionment (Balinski and Young) is at level 1: with the condition that a larger state gets no fewer seats, which is what the symmetry between states comes to, two populations have no admissible pair of apportionments, and without it, for five states, every apportionment at one population is excluded by one of ten others (Section 3.3 there, checked in Lean; four states without the condition are open). Regrouping (Chambers) is at level 3: with the voters told apart, following the first voter of a fixed order is a section and the random ballot is the average of these, as random dictatorship is in Arrow's row; with profiles as counts only the priority rules remain and the random ballot is consistent as a lottery, not as a drawn winner (Section 3.4 there). Mongin's case with the strong Pareto condition is at level 1 where the members order a pair of consequences oppositely, and at level 4 without Savage's divisibility postulate where they order all consequences alike (above).
- Is every contextual (level-2) scenario in social choice the division of a symmetry-breaking one by its symmetry, or are there level-2 obstructions of another origin? *Answered for loops of contexts* in *Covers and Division*: every empirical model of a finite loop is the division of a non-contextual model on a finite cover, which is at level 3 for its deck group (the vertex form is a theorem of Kharoof, Okay and Ipek; the cover reading is new as far as found). Open beyond loops: divisions by actions that are not free (Arrow's scenario, where Theorems 5 and 5′ give the converse by another argument), complexes of contexts without covers, and the electorate scenario at eight voters as the test case.
- *Resolution.* Merging participants into composite participants changes the level. The strata of *Equivariant Obstructions*, where two voters become one composite voter, are a first formal instance. State how levels behave under merging and under dividing by a symmetry. *First statement:* merging is a restriction of the scenario, and a restriction never lowers the level; division lowers level 3 to 2 and changes no other; a finite cover raises every level above 1 to 4 (*A Table of Conflicts by Level and Exit*, Section 5). Open: which part of the symmetry a merging removes, and when that suffices.

#### T6. Agents that model each other

*Question.* Participants who model one another's reasoning run into the diagonal of T1. Settle where it holds.

*Exists.* Thread D of the main roadmap: the rational diagonal on forms that are not tight and on totally tight forms; its failure on some tight forms with a common veto, for every number of outcomes (the form of demands and one concession), and the necessity of a common veto up to five outcomes (*A Tight Form without a Rational Diagonal*, Sections 5a and 5b).

*First steps.* The remaining tight forms; randomised strategists; the call game with private ideals (*CORE and the Formal Results*, question 3), for which there is a benchmark: with ideals drawn uniformly on a line, agreeing on the median before knowing the others' ideals is strategy-proof and accepted by every type (Section 3h there); the game with a proposed outcome is open. *Outside:* cooperation between programs that read each other, by Löb's theorem or Payor's lemma, as the fixed-point face of the diagonal (`lean-targets.md`, Sections 2.1 and 3.4).

*Where strategic reports rest.* Burial can turn a sincere Condorcet winner into a reported cycle; is there a set of candidates that strategic reports never leave? Answered for all rules that elect a reported Condorcet winner, any number of candidates and any odd number of voters, by the size of the coalitions that can act (*Where Strategic Reports Can Rest*). Against coalitions of fewer than half, every candidate can be where the reports rest, also one that everyone ranks last. Against all coalitions and with a deterministic rule, the reports rest exactly on the sincere Condorcet winner, and nowhere if there is none (Sertel and Sanver 2004). With lotteries as outcomes they can rest only on lotteries to which no majority prefers a candidate; a sincere Condorcet winner rests if no majority would exchange it for a lottery, and otherwise, as in a cycle, the outcome turns on the voters' attitude to risk. Under maximal lotteries with three candidates the outcome at rest is the sincere Condorcet winner or the uniform lottery, so that strategy erases the margins. So the reported Smith set is not a protected object. Open: whether gainful changes lead to the profiles at rest, maximal lotteries with more candidates, and private preferences. The connection with T5 is stated there.

#### T7. Comparing measures of obstruction

*Question.* How far a procedure, or a set of views, is from fitting together can be measured in several ways. How do these measures compare?

*What a measure is not for.* It describes procedures and does not say how much a conflict weighs for those who are in it. For beings that suffer, conflict is unpleasant, and they want to reduce it of their own accord. A measure of their conflict made from outside would be imposed on them, and as something to be made small it would be one more fixed goal, which can conflict with them and which silencing them also reaches.

*Exists.* Degrees as real-valued classes; the contextual fraction for strategy-proof lotteries; the shortfall of the rational floor.

*First step.* Compare these measures on common examples, and ask whether a measure exists that is monotone under the exits of T2: smaller after an exit than before. A further candidate, in two numbers: the share of the harmonic part of the game a procedure induces, and the weight of the part without strategic effect against the potential part (*The Three Parts of a Game*, Section 4). Both depend on the standpoint from which the game is divided, by a factor of up to ten in the votes computed; what does not are the sums of gains around squares of single changes, of which a measure would have to be made (Section 6 there). The largest such sum is one: changes that each gain half of it or more cannot go around, for two participants, and the bound for more is too weak to say anything on the votes among three sides; it says how far a procedure is from having a potential and nothing about the part without strategic effect (*Flat Squares*, Section 5).

### The constructive half: what can be built

*Steps 4 to 8: the floors, consent above them, and how agreements behave across scales and in time.*

#### T4. Composition across scales

*Question.* A decision binds only the group that reaches it, and effects on others need a wider agreement that includes them. State this as an extension problem and find which mechanisms extend well.

*Exists.* Thread A of the main roadmap: joins and one-voter extensions as contexts (*Consistency as an Extension Problem*, Section 3c); the rules that give the same lottery directly and through any districting, classified, with the random ballot as the only neutral one and the only one when the districts' draws are dependent, and no lottery rule at all when districts count once each instead of by size (*Consistency as an Extension Problem*, Section 3g; draft *Representative Consistency with Lotteries*); sortition preserving the benchmark (CORE paper, Proposition 5); the delegation rules of the CORE paper, Section 13.2 (one seat per person, holder serves, nested revocation).

*First steps.*
- Covers by more than two overlapping sub-electorates, the step to a sheaf formulation. *Done for three and four alternatives:* with whole electorates and all their sub-electorates as contexts there is no empirical model from eight voters on for three alternatives, and the thresholds for four alternatives are five voters for deterministic rules and seven for lotteries (*Consistency as an Extension Problem*, Sections 3e and 3f).
- Delegation formally. Each pass is a declaration that, in a deliberation between the two, the passer would accept the successor's proposal. Show what this preserves (no one's weight changes; the bound of the paper's Proposition 4 on shifts of endowment) and state precisely what it does not (the composition of the body may drift), so that the drift becomes a question with a measure. *Done as far as the fallback goes* (*Consent across Levels of Delegation*, Section 5c): the drift, the total variation distance between the views of the final holders and of the members, is the largest change of anyone's endowment per unit of range; it is at most the probability that a seat is passed, and it is zero when seats are passed among the like-minded or when every member receives as much as one passes. Open: what drift does to who can agree with whom after removals, revocation, and the sale of seats. *First piece:* with a common probability of serving, the chance of ending with the seat is a PageRank vector, and a group that passes only within itself gains nothing by it (*When the Refusal of Takeover Is Forced*, Section 6).
- Order and bracketing of participants. *A Ladder of Lost Properties* conjectures that symmetric continuous rules at five alternatives need an order on the voters and at nine a bracketing of them. A proof or counterexample would connect grouping and delegation to the algebra (*Equivariant Obstructions*, open question 1).
- *Unanimous agreement and CORE across levels.* Key question 2 of Section 4. *Done for two levels:* unanimity with a default, mandates against decisions, and holdings and floors for the one-shot variant in groups (*Consent across Levels of Delegation*). Open: the sequential variant among the groups, and the floor against rational others for three or more levels.

#### T5. The choice of fallback

*Question.* Random ballot and maximal lotteries are the two distinguished fair lotteries: the first escapes the strategic regress and ignores pairwise structure, the second respects pairwise structure and consistency for lotteries as wholes and keeps the regress. Which should a consensus procedure fall back on, or which mixture?

*Exists.* The comparison from strategy, aggregation, electorates and the Equality Criterion (*CORE and the Formal Results*, Section 2 and question 4; *The Equality Criterion and Reversal*).

*First step.* How manipulable each is when used as the fallback of a consensus procedure, where only the threat point matters, not the fallback's outcome itself. This can be computed for small cases. *First piece, for the random ballot:* each participant holds a 1/n share of the fallback; on a line a commitment to an exaggerated position widens the acceptable agreements on both sides of the mean and gains nothing on average, a lie that is believed widens them on one side, and without a way to commit there is no threat (*CORE and the Formal Results*, Section 3h). *Second piece, for any fallback computed from reported rankings that elects a reported Condorcet winner, maximal lotteries included:* a coalition's hold on the random ballot is its share k/n, while more than half of the participants hold such a fallback entirely and fewer than half hold none of it; and what a majority would agree on in place of a Condorcet winner it can obtain inside the reports, by reporting a cycle (*Where Strategic Reports Can Rest*, Section 6). The comparison of the two fallbacks under truthful rankings is therefore not the relevant one; what stands behind an agreement is what strategic reports rest on. For maximal lotteries with three alternatives that is a sincere Condorcet winner or the uniform lottery on a cycle, never the weights of the maximal lottery (Theorem 9 there); for any number of alternatives a lottery can be what a majority would not leave only if it is a long shot for the typical participant (Proposition 7 there). Open: what the outcomes at rest under maximal lotteries are for four or more alternatives (the proof for three does not carry over), and the same without coalitions that can commit. *Outside:* maximal lottery-lotteries, whose existence is now refuted and which need a rule for ties, and an objection to the random-dictator baseline when some preferences refer to others' losses (`lean-targets.md`, Sections 3.2 and 3.1).

*See also* key question 1 of Section 4, on whether strategic play has a resting state at all; the choice of fallback depends on the answer.

#### T3. The paradox placed in time

*Question.* A voting rule halts by construction, and the barrier of T1 then appears as strategy. A procedure without a fixed end can carry the barrier in its course instead, with a definite state at every moment. Make this a third option beside "dictatorship" and "inefficient lottery".

*Exists.* The martingale of the CORE draw, which gives every intermediate state an expected outcome; the call structure solved by backward induction under complete information, and its split under private information (*CORE and the Formal Results*, Sections 3, 3g, 3h); sections of a contextual loop on a cover, where the Liar becomes an alternation in time (*Loops of Relations*); on loops every model is the average over rounds of consistent histories on a finite cover (*Covers and Division*, Proposition 2). For a single decision: a process with a state at every stage gives every participant a floor at every stage exactly when chance is fair and everyone has an action that keeps the state from getting worse (*A Floor at Every Stage of a Decision*, `floor-at-every-stage.md`).

*Status.* Key question 4 has its negative statement (*Open-Endedness Cannot Be Defined from Inside*): open-endedness is undecidability, not unpredictability by draws and not hardness relative to capability (*Who Can Compute Whom* treats these two, for a repeated decision with fixed payoffs), and it has no definition that the participants could apply; what remains are answers right in the limit and floors kept by steps. A run of a loop without section, and a play in stages that rests exactly at equilibria (*Runs, Models and Grounds of a Loop*), give a process with a state at every stage and no rest, which is weaker. A decision under CORE comes to an end, by agreement or by the call, so it is not itself such a process.

*First steps, as far as they stand.*
- Relate the regress of Theorem 3 to such procedures: is the barrier then a property of the process (no stage at which a best continuation is computable) rather than of a table?
- Sequential voting in random order with private preferences (*Where the Symmetry Goes*, Section 5; main roadmap, thread D): is the best reply computable given a prior, and what replaces the diagonal?

## 6. What is in hand

*Pointers only; each result is stated, with its status, in the note named.*

- **Undefinability for mechanisms.** Every game form with at least three outcomes is dictatorial or has a participant at some preference for whom no program always computes a best reply (*Walls and Strategy*, Theorem 3, from Gibbard 1973 and a diagonal lemma, checked in Lean). With lotteries as outcomes, a non-dictatorial procedure either keeps this barrier or is straightforward and inefficient ex ante (Theorem 6, from Gibbard 1978). Any fixed definition of a shared goal as a rule over reports is therefore either a dictatorship or open to exploitation by someone.
- **Four levels of obstruction** (*Four Levels of Obstruction*; *Contextuality and Symmetry*, Section 3a): no locally consistent model; local models without a global one (contextuality); global solutions none of which is symmetric; a symmetric global solution. Agreement-type conflicts, such as Young–Levenglick read for joint draws, fail at the first level for every rule, fair or not. Symmetry-breaking conflicts, such as Arrow and Gibbard–Satterthwaite, have coherent solutions that each privilege someone, and drop to the second level when the participants can no longer be named (*Contextuality and Symmetry*, Section 2b). The level depends on scale: the electorate scenario for three alternatives passes through all four as the electorate grows (*Consistency as an Extension Problem*, Section 3d).
- **Where the symmetry goes.** An unavoidable symmetry ends up in the output, in the rule or in a lottery, at a single profile by the isotropy lemma and along loops as a degree (*Where the Symmetry Goes*; *The Global Form*; *Equivariant Obstructions*).
- **The fair fallback.** Uniform random ballot is singled out by strategy-proofness with unanimity (Gibbard 1977; checked in Lean for unanimous rules, `lean/Strategy/RandomDictatorship.lean`) and by full independence with unanimity and anonymity (*Four Levels*, Theorems 5 and 5′); electorate conditions alone do not single it out (*CORE and the Formal Results*, Section 2).
- **Proportionality.** Mixtures of dictatorships have additive power, and full compatibility forces additivity; the coin rule shows that pairwise independence alone allows subadditive power, through signalling (*Contextuality and Symmetry*, Section 2a). Proportional lotteries compose associatively across any grouping, which no deterministic majority hierarchy does (*A Ladder of Lost Properties*).
- **CORE's guarantees.** The draw is a martingale, which yields the fair-call results; against individually rational groups a participant's guarantee is a linear program between the paper's floor and the endowment, equal to the endowment on a line with losses proportional to distance; under strictly concave loss on a line no group has anything to agree on (*CORE and the Formal Results*, Sections 3 to 3b; the statements on the line checked in Lean, `lean/Consent/CoreDraw.lean` and `lean/Consent/CoreConcave.lean`). CORE's place relative to Gibbard: the fallback is the straightforward part, deliberation carries the barrier, and the theorems bound every formalisation of deliberation as a finite game form, not open deliberation itself (ibid., Section 4).
- **Measures.** For strategy-proof lotteries with three alternatives, negative degrees measure contextuality exactly: the contextual fraction is twice their sum (*The Global Form*, Proposition 5).

## 7. Corrections to earlier statements

Earlier informal texts stated some points more strongly than the formal work supports. The corrected forms are:

- **CORE is not strategy-proof.** Deliberation under CORE is strategic in Gibbard's full sense. What holds is that the fallback is straightforward and that certain floors are guaranteed: the paper's floor against arbitrary others, the rational floor against individually rational groups, and the endowment itself under the conditions of *CORE and the Formal Results*, Section 3b.
- **Random ballot is the unique fair fallback only relative to some criteria**: strategy-proofness or full independence, each with unanimity and anonymity. Relative to consistency over electorates and the Condorcet principle, the unique fair lottery is the maximal lottery (Brandl, Brandt and Seedig 2016). Which fallback to use is T5.
- **Optimality of consensus with random exclusion is open.** The fallback is characterised; that the whole procedure is optimal under minimal assumptions is not shown. Gibbard (1978) and *Walls and Strategy*, Theorem 6, show the trade-off it makes: freedom from the strategic regress at the fallback, at the cost of ex ante efficiency there, recovered only by deliberation, which carries the regress.
- **Alignment is not one theorem stating a goal.** As Section 1 says, it is a family of negative and constructive theorems, together with gaps (Section 2) that lie outside mathematics of this kind.

## References

- Brandl, F., Brandt, F. and Seedig, H. G. (2016). Consistent probabilistic social choice. *Econometrica* 84, 1839–1880.
- Gibbard, A. (1973). Manipulation of voting schemes: a general result. *Econometrica* 41, 587–601.
- Gibbard, A. (1977). Manipulation of schemes that mix voting with chance. *Econometrica* 45, 665–681.
- Gibbard, A. (1978). Straightforwardness of game forms with lotteries as outcomes. *Econometrica* 46, 595–614.
- Hiveism (2025a). Recursive alignment. https://hiveism.substack.com/p/recursive-alignment
- Hiveism (2025b). A path towards solving AI alignment. https://hiveism.substack.com/p/a-path-towards-solving-ai-alignment
- Sertel, M. R. and Sanver, M. R. (2004). Strong equilibrium outcomes of voting games are the generalized Condorcet winners. *Social Choice and Welfare* 22, 331–347.
