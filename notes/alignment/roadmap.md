# Towards a Mathematics of Alignment: Roadmap

*Working note. It states which part of the alignment question this repository can make precise, what is already in hand, and which threads of theory and formalisation are realistic next steps. It refers to the other notes for every result and adds none of its own. The essays that first set out the picture (Hiveism 2025a, 2025b) were written to point in a direction, not as claims for a paper; where the formal work has since corrected them, Section 7 says so. The note follows the outline of the overview (`OVERVIEW.md`): the argument step by step (Section 3), what matters most now and what can be finished soon (Section 4), then the threads under the two halves of the thesis (Section 5).*

## 1. The question, and what the social-choice side can say about it

Alignment is usually posed as the choice of a goal: which goal should an agent be given so that it stays aligned with us. The view taken here is that no such goal can be conclusively defined. Alignment is the ongoing relation between many goals, each valid in its own context: where they work together they are aligned, where they conflict they are not. The reason is not that there is nothing to agree on, but that every agreement is local to those who reach it, and local agreements need not combine into one.

This has the form of a local-to-global problem, and social choice is the part of mathematics in which it can be stated exactly. Perspectives become participants, goals become their preferences or ballots, a shared goal becomes an aggregation rule, and a local agreement becomes an agreement within a group. In this language the repository can say three kinds of thing:

1. **Negative statements**: no rule that combines given perspectives into one outcome satisfies given conditions, and which way it fails (Section 6, the four levels).
2. **Constructive statements**: mechanisms that place the unavoidable obstruction where it does least harm, in a fair lottery or in a process without fixed end, with guarantees that hold regardless of what the participants want.
3. **Statements about scale and time**: how agreements behave when groups are joined, extended or nested, and when the process runs on.

A mathematics of alignment in this sense is not a theorem that states the right goal. It consists of theorems of the first two kinds, and success means that both are sharp: the negative ones say exactly what cannot be had, the constructive ones exactly what can.

## 2. What lies outside this repository

Four parts of the wider picture are not questions of social choice, and the work here will not close them on its own. They are recorded as gaps.

**From goals to mechanisms.** Every statement below concerns rules or procedures over reported perspectives. That a goal shared by everyone would have to take this form, so that the theorems about mechanisms apply to it, is a claim about what goals and perspectives are. It belongs to the physics and philosophy of mind behind the project and is assumed here, not derived.

**The inverse attractor.** The essays describe alignment as an attractor, and also as an inverse or anti-attractor: not a point to approach but the letting go of any fixed goal, so that what is approached is the open space between attractors. This is meant as a pointer, not as a dynamical claim, and it has no formal counterpart here. At most a dynamic or evolutionary argument might show that what holds on to nothing is the most stable over time. The formal results bear on it only indirectly. Incompleteness, undefinability and undecidability recur throughout them, and an orientation towards what cannot be defined or reached cannot itself become a fixed goal. Whether this can be made precise is left open.

**A reason beyond interest.** The argument here gives one answer to "why should I?": cooperation is better even for one's own interest, within the reach stated at the end of Section 3. The essays give a second: that self-interest does not survive an examination of one's own goals, and that what remains is care for those affected. The second is not a statement about mechanisms and has no counterpart here. Nor is anything said about what participants would do who act from it; the models take everyone at their most self-interested.

**Grounding and application.** That value is grounded in experience, how the mechanisms would be used by or among AI systems, and whether a network of agents acting this way prevails over others are matters for other work. They are mentioned only as context.

## 3. The argument, step by step

The essay *The Floor and the Open Question* states the argument in eight steps, and the overview (`OVERVIEW.md`) follows the same line. Where each step stands; "by hand" means proved in a note and not yet checked in Lean. Steps 1 to 3 are the negative half of the thesis, steps 4 to 8 the constructive half.

| Step | Claim | Status |
|---|---|---|
| 1 | There is no view from outside | Proved, checked in Lean (*What Cannot Be Defined from Inside*) |
| 2 | A fixed target is a shortcut | Argument; for revision of the rule to finite depth, proved in the same note |
| 3 | Defined, but not decided | The best course exists and is not computable by those concerned: same note |
| 4 | Strategy settles on the maximal lottery | Conjecture, weakened. Proved in continuous time, in rounds for three candidates (checked in Lean), and for more candidates in rounds up to one step, for voters who follow the leader rule exactly, remember all polls and take as challenger the candidate who came second (*The Leader Rule with Memory as Fictitious Play*); lost, with every bound but a Pareto condition, when any one of these is removed (*The Leader Rule without Its Assumptions*). Exact best replies depart from the rule. With exact replies the play is, in welfare, about level with the maximal lottery: better on average without a Condorcet winner, slightly worse with one, and not bounded by it case by case. Under approval no runaway to an unwanted candidate is possible, and in short searches the loss stayed close to that of the maximal lottery (*Strategy and the Maximal Lottery*). With the maximal lottery itself as the rule, three candidates and voters who can act in majorities, the reports rest on a sincere Condorcet winner or on the uniform lottery, not on the maximal lottery of the sincere profile (*Where Strategic Reports Can Rest*, Theorem 9). As a bound: every maximal lottery, and so the idealised play in the limit, loses at most half the utility scale per voter, sharply; the play without memory can lose nearly all of it (*Bounds on the Loss from Rankings*, checked in Lean) |
| 5 | Majority cannot be delegated upward | Elementary. The share and consent can: the random ballot under every grouping, and consent when groups count by size and pass on what their members accept (*Consent across Levels of Delegation*) |
| 6 | The refusal of takeover is forced | Proved and checked in Lean, in a small model: forced before future positions are known, not after. With two tight blocs of nearly equal size (computed, not in Lean) it fails for a bloc confident of staying the larger, and returns for voters unsure of it; what remains in any case is the proportional baseline (*When the Refusal of Takeover Is Forced*, Section 2) |
| 7 | A floor, improved on only by consent | The guarantees of CORE (paper). With everything known, consent itself separates a common aim from a conflict of interests: holdings are the endowment plus the surpluses of groups (checked in Lean). With a few unrelated candidates consent adds little to the random ballot, and the maximal lottery, far higher in total welfare, leaves up to almost half below their share (*When the Refusal of Takeover Is Forced*, Section 5). While future positions are open, majority rule improves on the random ballot for every voter and so is reached from it by agreement; a group that votes together and is outnumbered prefers to keep its share (Proposition 7). Open once interests or competence are uncertain |
| 8 | The same shape in one agent | Proved and checked in Lean: weight on common-aim questions can be raised only by outside evidence; the refusal of takeover does not depend on competence. The step from the models to conduct is interpretation |

The weakest links are 4 (holds only for an idealised behaviour), 6 (it needs majorities that form anew on each issue) and 7 (mixed decisions once there is uncertainty).

### Whom the argument reaches

The steps above argue with someone who does not already want alignment. Participants are modelled with fixed goals, defended by every strategic means, and the results are guarantees for that worst case. What participants who understand the argument would do is not modelled. The reason on offer is each participant's own interest, and it reaches as far as the following hold.

- *The others can check and respond.* Then cooperation that is conditional on the other's conduct pays, and the floors can be held (steps 6 and 7; for agents that can read each other's reasoning, the results on cooperation by Löb's theorem, `lean-targets.md`, Section 2.1).
- *One's own future position is open.* Then every voter but the would-be ruler does worse under that rule, and a bloc unsure of staying the larger refuses as well (step 6).
- *One's own values may be wrong, and one cares about that.* Then even a participant with a decisive advantage has reason to keep others able to correct it, since nothing it observes of itself can settle the doubt (step 8, Lemma 3).

It does not reach a participant that does not model others at all, one that is certain both of a decisive advantage and of its own values, or one that does not care whether it is wrong. No argument of this kind will. For these the steps offer no persuasion, only what the others can hold against them: the refusal of takeover and the proportional share. The claim of the whole is therefore not that it convinces everyone, but that it convinces those it can reach and tells them what to hold. *(Interpretation.)*

## 4. What matters now

### Key questions

The first two are shared with the main roadmap (`notes/roadmap.md`, Section 1, K1 and K2), which states them in full with what is in hand. Here they are placed in the argument.

**1. Does a strategic attractor exist, and under which conditions?** (step 4; T5, T6) The argument descends from the ideal of honest utilities to a level that strategy cannot undercut. Whether there is such a level depends on whether strategic play comes to rest at all, and where. So far: it rests on the maximal lottery only for an idealised way of voting; with exact best replies under approval it stays about level with the maximal lottery and cannot run away to a candidate nobody wants; strategic reports under the maximal lottery itself rest on the sincere Condorcet winner or the uniform lottery (*Strategy and the Maximal Lottery*; *Where Strategic Reports Can Rest*). For that idealised way of voting the play is now identified as fictitious play of the game of majority margins, with the convergence proved in continuous time, in rounds for three candidates, and for more reduced to one unproved step in rounds, and a resting poll always exists in a smooth model of beliefs (*The Leader Rule with Memory as Fictitious Play*). With any one of the assumptions of that play removed the maximal lottery is lost and no bound takes its place except that no candidate wins whom everyone ranks below another; on average nothing is lost, in single electorates as much as a majority can take from a minority (*The Leader Rule without Its Assumptions*). So the play gives no level that strategy cannot undercut. In a smooth model the self-confirming polls of approval with three candidates are single polls with a leader, not the maximal lottery, on average at or above it in utility and in single electorates below it; as beliefs sharpen, the maximal lottery becomes the voters' belief about which two candidates will tie, where all three stay in contention (proved for uniform values; *Self-Confirming Polls as Fixed Points*, in the strategic-information notes). Missing are that step for strong components of four or more candidates (for components of at most three it is proved, for any number of candidates), the resting polls of the smooth model beyond approval with three candidates, the conditions that decide between resting, cycling and locking on one candidate away from the leader rule, and bounds on the loss for exact play and the other variants. If no attractor exists in general, step 4 has to be restated as a bound and not as a resting point. One such bound is proved: wherever the play approaches a maximal lottery it loses at most half the utility scale per voter, and this is sharp; without memory there is no bound beyond 1 − 1/n (*Bounds on the Loss from Rankings*).

**2. Delegation across levels, for unanimous agreement and for CORE.** (steps 5 and 7; T4) Step 5 says that majority cannot be delegated upward, and step 7 builds on consent above a proportional share. That the proportional share composes across levels is proved (the random ballot is the only neutral lottery that does). Whether consent composes was the question, since otherwise the constructive half would hold only for assemblies of the whole. *Answered in its main part* (*Consent across Levels of Delegation*): consent composes when groups count by size and pass upward what their members accept, not a decision; unanimity with a fixed default is the case in which the two are the same. When groups settle among themselves first, the endowment is unchanged and outsiders' holdings move by the groups' surpluses weighted by their shares; the chance of 1/n for one's own ideal holds, and the endowment is secured against rational others under the same criterion as in CORE's sequential variant. What remains is listed in the main roadmap, K2.

**3. Decisions that mix a common aim with a conflict of interests, under uncertainty.** (steps 7 and 8) With everything known, consent separates the two. Once interests or competence are uncertain, a conflict can be presented as a question of competence, and the weight that step 8 allows on common-aim questions could be used to take what the refusal of takeover denies. Missing is a model with both components in one decision and private information about which is which, and what the floors become in it. In hand: what evidence can add to a claim of soundness, for any observer (*When the Refusal of Takeover Is Forced*, Lemma 3 and Corollary 4); weight computed from a standpoint (Section 6 there); the call game with private ideals (*CORE and the Formal Results*, Section 3h). First step: the smallest such model, one binary decision with a common and a private component and an adviser of uncertain soundness.

**4. A formal statement of "a process without a fixed end".** (T3) The thesis calls alignment an open-ended process, and nothing here states what that means. T3 is set aside until the question is well posed; it is listed here because the constructive half is incomplete without it.

**5. Cooperation between agents that can read each other's reasoning.** (steps 1 to 3, turned constructive; T6) The models here take every participant at their most self-interested (Section 3, "Whom the argument reaches"). What participants do who act by seeking agreement, and who resist those who do not, is not modelled, and this is where it could be. Outside results show that programs which read each other can cooperate in a single prisoner's dilemma without being exploitable, by Löb's theorem (`lean-targets.md`, Section 2.1). The construction is the diagonal of step 1 closing into a fixed point instead of a contradiction (*The Switch Between Fixed Point and No Fixed Point*). Missing: both faces on shared definitions, so that the hypothesis which separates them is visible; how much each party must be able to check of the other, which is the question of the weakest observer again (*When the Refusal of Takeover Is Forced*, Corollary 4); and whether the conduct "cooperate with whoever cooperates, be exploitable by no one" can be stated for the procedures of this repository and not only for two-player games. Two questions of our own are stated with the sources in `lean-targets.md`, Section 2.1: which default a bounded participant should fall back on when it cannot finish modelling the other, and whether sincere voting can be made a checkable property of a voter's rule. One caution: cooperation between two that is conditional only on each other is also how a cartel works; the form that fits here is conditional on everyone, as in Payor's lemma, or refuses agreements that push a third below its share (key question 7). First step: the Lean file proposed there, with the diagonal lemma and the cooperation result side by side, after checking what the existing Lean model of these games already proves.

**6. What a majority can ask for under consent.** (step 7) *An important lead.* In the prisoner's dilemma put to a vote, consent above the random ballot reaches cooperation for certain only up to a threshold share of the larger side; above it the agreements let the larger side defect with some probability, and the smaller side still keeps its share (*When the Refusal of Takeover Is Forced*, Proposition 8). So size still counts under consent, but only above the floor. To follow up: the same for two sides with any payoffs, as the set of acceptable agreements depending on the share; which agreement each bargaining rule picks from it and how fast the larger side's gain grows; whether that gain has a bound that does not depend on the game; and the reading in terms of holdings, the endowment plus surpluses (*CORE and the Formal Results*, Section 3a), and of groups that decide and send delegates (*Consent across Levels of Delegation*). First step: closed forms in the dilemma for two bargaining rules as functions of the share.

**7. Three sides, any two of which outnumber the third.** (steps 4, 6 and 7) With two sides the larger one is a majority by itself. With three sides of which any two outnumber the third, majorities are coalitions and can cycle: if A prevails over B, then B can help C prevail over A. A side's threat then reaches beyond its own size. Does this change what each side can ask for: under majority, where a cycle leaves no resting point; under the random ballot; and under consent, where Proposition 8 gives the two-sided answer? In hand: blocs of two (*When the Refusal of Takeover Is Forced*, Section 2); what coalitions of each size can force on reports (*Where Strategic Reports Can Rest*). The question grows quickly, so it should be kept to three sides and one symmetric game. Which game is the first thing to settle: three dilemmas between the pairs, or one game of contributions among the three, lead to different models, and none is fixed yet.

### Can be finished soon

- **Review: *Power and Rest with Lotteries*, Proposition 1.** Its second statement, that at a lottery of the core each member of a coalition of t voters with a common favourite has at least t/n, fails as stated: with utilities (1, 1/4, 0), (1, 1/2, 0), (0, 1, 7/8) over A, B, C the lottery 1/3 A + 2/3 B is in the core under unanimity, the first two voters share the favourite A, and the first has 1/2 (`lean/PowerLotteries.lean`, `not_every_member`). What holds is that some member has t/n, and every voter 1/n. The statement and its proof are to be corrected, and what the note draws from it checked.
- **Key question 6, first step.** The closed forms in the dilemma.
- **T1.** Its two open points: a precedent for the reading in Tarski's sense, and whether the barrier against rational others survives composition.
- **T2.** Placing Balinski and Young, where a linear program on their counterexample would decide between levels 1 and 2; Mongin's case with the strong Pareto condition, which needs a finite set of acts written as a scenario.
- **T5.** The remaining computation on small cases of how manipulable each fallback is.
- **T7.** The first step: the existing measures compared on common examples.
- **Lean.** The tables on blocs of *When the Refusal of Takeover Is Forced* could be checked as decidable statements.

### Longer, or open-ended

- **Key questions 1, 3, 5 and 7**, what remains of 2, and the general form of 6.
- **T2.** Level-2 obstructions beyond loops; which part of a symmetry a merging removes.
- **T4.** Order and bracketing of participants (the conjecture of *A Ladder of Lost Properties*); the drift of an assembly under delegation, as a quantity.
- **T6.** The remaining tight forms; randomised strategists; the call game with a proposed outcome.

### Set aside

- **T3**, until its question is formulated (key question 4).

## 5. Threads

The threads are theory building and formalisation that can be done here. Each names its question, what exists, and a first step. Results and open problems from outside the repository that bear on them are collected in *Outside work and possible Lean targets* (`lean-targets.md`); the threads below point to its sections. They are grouped by the half of the thesis they serve, and keep their numbers. T2 builds on threads A and B of the main roadmap; T4 and T6 run alongside its threads A and D, where their open questions also sit.

### The negative half: what cannot be had

*Steps 1 to 3 of the argument, and the part of step 4 that concerns agents who reason about each other.*

#### T1. Undefinability as one statement

*Question.* State, in the language of alignment, what Theorems 3 and 6 of *Walls and Strategy* say: a shared goal defined as a rule over reported perspectives is either a dictatorship, or exploitable in a sense with no computable defence, or inefficient by construction. Make every hypothesis explicit, including what counts as a rule and what is left outside (open deliberation, perspectives that change).

*Exists.* Both theorems, checked in Lean or with one assumption from Gibbard.

*Status.* Written up in *What Cannot Be Defined from Inside* (`undefinability.md`): the statement, the distinction between inside and outside, two senses of exploitation, a corollary that revising the rule by another fixed procedure does not escape, the conditions under which the barrier against rational others can vanish, and the limits. The corollary is checked in Lean for any finite depth of composition (`lean/Composition.lean`). Open there: a precedent for the reading in Tarski's sense, and whether the rational-opponent barrier survives composition. *Outside:* whether coherent extrapolated volition can be defined is the same question asked of the best-known proposal (`lean-targets.md`, Section 3.1).

#### T2. A classification of conflicts

*Question.* Sort conflicts between goals by level and by the exits each level admits, so that "these two goals conflict" can be refined to "they conflict in this way, and this is what can be given up".

*Exists.* The four levels, their exits (*Four Levels*, Section 6), the division from level 3 to level 2, the electorate thresholds.

*First steps.*
- *Outside:* aggregation under disagreeing beliefs (Mongin's impossibility) as a candidate for the table (`lean-targets.md`, Sections 2.2 and 3.6). *Placed in part* (Mongin 1995 read in full): with Pareto indifference or the weak Pareto condition, and independent beliefs and tastes, the solutions are the members' own preferences, which is the pattern of level 3 at a single profile; with the strong Pareto condition there is no solution, and whether that is level 1 or 2 needs a finite set of acts written as a scenario.
- A table of known incompatibilities placed by level and exit, extending the placements in *Where the Symmetry Goes*, Section 6, and *Four Levels*, Section 3a. *Done as far as the notes reach* (*A Table of Conflicts by Level and Exit*, `notes/table-of-conflicts.md`): each row names its scenario, its level, on what the placement rests, and the exits with their cost. Sen's conflict is at level 1 and the tie in May's theorem at level 3. Not placed: Balinski and Young (level 1 or 2, a linear program on their counterexample would decide), Mongin's case with the strong Pareto condition (below), and the regrouping conditions of Chambers.
- Is every contextual (level-2) scenario in social choice the division of a symmetry-breaking one by its symmetry, or are there level-2 obstructions of another origin? *Answered for loops of contexts* in *Covers and Division*: every empirical model of a finite loop is the division of a non-contextual model on a finite cover, which is at level 3 for its deck group (the vertex form is a theorem of Kharoof, Okay and Ipek; the cover reading is new as far as found). Open beyond loops: divisions by actions that are not free (Arrow's scenario, where Theorems 5 and 5′ give the converse by another argument), complexes of contexts without covers, and the electorate scenario at eight voters as the test case.
- *Resolution.* Merging participants into composite participants changes the level. The strata of *Equivariant Obstructions*, where two voters become one composite voter, are a first formal instance. State how levels behave under merging and under dividing by a symmetry. *First statement:* merging is a restriction of the scenario, and a restriction never lowers the level; division lowers level 3 to 2 and changes no other; a finite cover raises every level above 1 to 4 (*A Table of Conflicts by Level and Exit*, Section 5). Open: which part of the symmetry a merging removes, and when that suffices.

#### T6. Agents that model each other

*Question.* Participants who model one another's reasoning run into the diagonal of T1. Settle where it holds.

*Exists.* Thread D of the main roadmap: the rational diagonal on forms that are not tight and on totally tight forms; its failure on some tight forms with a common veto, for every number of outcomes (the form of demands and one concession), and the necessity of a common veto up to five outcomes (*A Tight Form without a Rational Diagonal*, Sections 5a and 5b).

*First steps.* The remaining tight forms; randomised strategists; the call game with private ideals (*CORE and the Formal Results*, question 3), for which there is a benchmark: with ideals drawn uniformly on a line, agreeing on the median before knowing the others' ideals is strategy-proof and accepted by every type (Section 3h there); the game with a proposed outcome is open. *Outside:* cooperation between programs that read each other, by Löb's theorem or Payor's lemma, as the fixed-point face of the diagonal (`lean-targets.md`, Sections 2.1 and 3.4).

*Where strategic reports rest.* Burial can turn a sincere Condorcet winner into a reported cycle; is there a set of candidates that strategic reports never leave? Answered for all rules that elect a reported Condorcet winner, any number of candidates and any odd number of voters, by the size of the coalitions that can act (*Where Strategic Reports Can Rest*). Against coalitions of fewer than half, every candidate can be where the reports rest, also one that everyone ranks last. Against all coalitions and with a deterministic rule, the reports rest exactly on the sincere Condorcet winner, and nowhere if there is none (Sertel and Sanver 2004). With lotteries as outcomes they can rest only on lotteries to which no majority prefers a candidate; a sincere Condorcet winner rests if no majority would exchange it for a lottery, and otherwise, as in a cycle, the outcome turns on the voters' attitude to risk. Under maximal lotteries with three candidates the outcome at rest is the sincere Condorcet winner or the uniform lottery, so that strategy erases the margins. So the reported Smith set is not a protected object. Open: whether gainful changes lead to the profiles at rest, maximal lotteries with more candidates, and private preferences. The connection with T5 is stated there.

#### T7. Measuring misalignment

*Question.* If the obstruction can be measured, reducing conflict becomes a quantity rather than a slogan.

*Exists.* Degrees as real-valued classes; the contextual fraction for strategy-proof lotteries; the shortfall of the rational floor.

*First step.* Compare these measures on common examples, and ask whether a measure exists that is monotone under the exits of T2: smaller after an exit than before.

### The constructive half: what can be built

*Steps 4 to 8: the floors, consent above them, and how agreements behave across scales and in time.*

#### T4. Composition across scales

*Question.* A decision binds only the group that reaches it, and effects on others need a wider agreement that includes them. State this as an extension problem and find which mechanisms extend well.

*Exists.* Thread A of the main roadmap: joins and one-voter extensions as contexts (*Consistency as an Extension Problem*, Section 3c); the rules that give the same lottery directly and through any districting, classified, with the random ballot as the only neutral one and the only one when the districts' draws are dependent, and no lottery rule at all when districts count once each instead of by size (*Consistency as an Extension Problem*, Section 3g; draft *Representative Consistency with Lotteries*); sortition preserving the benchmark (CORE paper, Proposition 5); the delegation rules of the CORE paper, Section 13.2 (one seat per person, holder serves, nested revocation).

*First steps.*
- Covers by more than two overlapping sub-electorates, the step to a sheaf formulation. *Done for three and four alternatives:* with whole electorates and all their sub-electorates as contexts there is no empirical model from eight voters on for three alternatives, and the thresholds for four alternatives are five voters for deterministic rules and seven for lotteries (*Consistency as an Extension Problem*, Sections 3e and 3f).
- Delegation formally. Each pass is a declaration that, in a deliberation between the two, the passer would accept the successor's proposal. Show what this preserves (no one's weight changes; the bound of the paper's Proposition 4 on shifts of endowment) and state precisely what it does not (the composition of the body may drift), so that the drift becomes a question with a measure. *First piece:* with a common probability of serving, the chance of ending with the seat is a PageRank vector, and a group that passes only within itself gains nothing by it (*When the Refusal of Takeover Is Forced*, Section 6).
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

*Status.* Set aside. A decision under CORE comes to an end, by agreement or by the call, so it is not itself a procedure without a fixed end, and the statement above concerns one decision only. A well-posed question about time has not been formulated.

*First steps, as far as they stand.*
- Relate the regress of Theorem 3 to such procedures: is the barrier then a property of the process (no stage at which a best continuation is computable) rather than of a table?
- Sequential voting in random order with private preferences (*Where the Symmetry Goes*, Section 5; main roadmap, thread D): is the best reply computable given a prior, and what replaces the diagonal?

## 6. What is in hand

*Pointers only; each result is stated, with its status, in the note named.*

- **Undefinability for mechanisms.** Every game form with at least three outcomes is dictatorial or has a participant at some preference for whom no program always computes a best reply (*Walls and Strategy*, Theorem 3, from Gibbard 1973 and a diagonal lemma, checked in Lean). With lotteries as outcomes, a non-dictatorial procedure either keeps this barrier or is straightforward and inefficient ex ante (Theorem 6, from Gibbard 1978). Any fixed definition of a shared goal as a rule over reports is therefore either a dictatorship or open to exploitation by someone.
- **Four levels of obstruction** (*Four Levels of Obstruction*; *Contextuality and Symmetry*, Section 3a): no locally consistent model; local models without a global one (contextuality); global solutions none of which is symmetric; a symmetric global solution. Agreement-type conflicts, such as Young–Levenglick read for joint draws, fail at the first level for every rule, fair or not. Symmetry-breaking conflicts, such as Arrow and Gibbard–Satterthwaite, have coherent solutions that each privilege someone, and drop to the second level when the participants can no longer be named (*Contextuality and Symmetry*, Section 2b). The level depends on scale: the electorate scenario for three alternatives passes through all four as the electorate grows (*Consistency as an Extension Problem*, Section 3d).
- **Where the symmetry goes.** An unavoidable symmetry ends up in the output, in the rule or in a lottery, at a single profile by the isotropy lemma and along loops as a degree (*Where the Symmetry Goes*; *The Global Form*; *Equivariant Obstructions*).
- **The fair fallback.** Uniform random ballot is singled out by strategy-proofness with unanimity (Gibbard 1977; checked in Lean for unanimous rules, `lean/RandomDictatorship.lean`) and by full independence with unanimity and anonymity (*Four Levels*, Theorems 5 and 5′); electorate conditions alone do not single it out (*CORE and the Formal Results*, Section 2).
- **Proportionality.** Mixtures of dictatorships have additive power, and full compatibility forces additivity; the coin rule shows that pairwise independence alone allows subadditive power, through signalling (*Contextuality and Symmetry*, Section 2a). Proportional lotteries compose associatively across any grouping, which no deterministic majority hierarchy does (*A Ladder of Lost Properties*).
- **CORE's guarantees.** The draw is a martingale, which yields the fair-call results; against individually rational groups a participant's guarantee is a linear program between the paper's floor and the endowment, equal to the endowment on a line with losses proportional to distance; under strictly concave loss on a line no group has anything to agree on (*CORE and the Formal Results*, Sections 3 to 3b; the statements on the line checked in Lean, `lean/CoreDraw.lean` and `lean/CoreConcave.lean`). CORE's place relative to Gibbard: the fallback is the straightforward part, deliberation carries the barrier, and the theorems bound every formalisation of deliberation as a finite game form, not open deliberation itself (ibid., Section 4).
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
