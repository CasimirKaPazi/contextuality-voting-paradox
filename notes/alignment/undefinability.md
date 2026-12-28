# What Cannot Be Defined from Inside

*Working note for thread T1 of the alignment roadmap. The main statement is told, for readers from outside, in the draft* A Shared Goal Cannot Be Defined from Inside *(`papers/drafts/shared-goal.md`); this note keeps the details and the case of rational others. It restates Theorems 3 and 6 of* Walls and Strategy *as a statement about shared goals, makes their hypotheses explicit, adds a corollary on revising rules, without a bound on their number as long as the procedure ends, and, in Section 7a, two propositions on procedures of two stages against rational opponents, and marks what the statement does not reach. The theorems are cited from that draft; the corollary and the two propositions are proved here and checked in Lean (`lean/Alignment/Composition.lean`, `UnboundedRevision.lean`, `TwoStage.lean`); the reading in terms of goals and definability is interpretation.*

## 1. The claim to be made precise

The alignment roadmap starts from the view that no goal shared by everyone can be conclusively defined: any definition could be turned to someone's advantage. The claim is not that no good outcome exists. It is that no fixed definition, applied by the participants themselves, secures one. This note asks how much of that social choice can state exactly.

What it can state concerns definitions that are *procedures*: fixed ways of turning what the participants say and do into an outcome. That a shared goal must take this form is the modelling step the roadmap leaves open (Section 2 there); it is assumed here.

## 2. Setting

A **game form** has finitely many participants, each with a finite set of strategies, and assigns to each profile of strategies one of finitely many outcomes, or, in the version with chance, a lottery over them. A strategy is a pure strategy in the game-theoretic sense, so sequential procedures are included, with contingency plans as strategies. A participant has a preference over outcomes (an ordering, possibly with ties), or a utility scale in the version with lotteries.

A strategy is **dominant** if it is a best reply to every profile of the others' strategies; the form is **straightforward** if every participant has a dominant strategy at every preference, and **dictatorial** if some participant can force every outcome. These are Gibbard's definitions.

A **strategist** for a participant is a program that receives the programs of all participants and outputs a strategy. It is **universally correct** at a preference if on every input it halts with a best reply to what the other programs output on that input.

## 3. The statement

**Theorem 3 of *Walls and Strategy*.** Every game form with at least three possible outcomes is dictatorial, or some participant at some preference has no universally correct strategist. *(Checked in Lean from Gibbard's definitions: `lean/Strategy/Dichotomy.lean`.)*

**Theorem 6 of *Walls and Strategy*.** Every non-dictatorial game form with lotteries as outcomes has a participant at some utility scale without a universally correct strategist, or is straightforward and at some assignment of utility scales yields no ex ante Pareto optimal lottery in dominant strategies. *(Checked in Lean with Gibbard's 1978 Corollary 2 as an explicit hypothesis: `lean/Strategy/Lotteries.lean`.)*

**Reading.** A shared goal defined as a procedure over the participants' own reports or actions has three ways out, and each has a price:

- **one participant decides**: the symmetry between participants is broken;
- **some participant cannot compute their best course** from inside, by any program that is right against all others;
- **chance settles part of the decision** and dominant strategies are restored, but then the procedure is in general inefficient ex ante: it ignores intensities of preference and the possibilities of compromise.

These are the three placements of *Where the Symmetry Goes* at the level of procedures: in the rule, in a regress, in a lottery.

## 4. From inside and from outside

The second way out is easy to misread. In a finite game the best-reply function is a definite mathematical object, and an analyst outside the game can list its equilibria. For any fixed tuple of halting programs the outcome is computed by running them. A participant who may wait for the others' answers, and is sure to get them, has a program that is right in every finite game (Canning 1992, Theorem 4); it is itself not sure to answer, and if all wait nobody does. What does not exist is one program, run by a participant whose own computation is part of what is being predicted, that is right against every opponent (*Walls and Strategy*, "What the theorem does not say").

So the right course exists, but cannot be computed by those whose computation it concerns. This is the precise sense in which a goal may exist and yet not be definable: definable from outside, not from inside. The shape is that of Tarski's undefinability of truth, in which truth holds in a model and cannot be defined in a language that is part of it, rather than that of Gödel's incompleteness. *(Interpretation. Whether the analogy has been drawn before in the literature on computability and games is not checked.)*

The same distinction explains why the theorems do not exclude every defined goal. A goal stated on true utilities with an interpersonal scale, such as their sum, is well defined. It falls under the theorems as soon as it has to be pursued through what the participants report or do, and the standpoint from which it could be applied directly, with the true utilities in view, is one that no participant has.

## 5. Two senses of exploitation

"Any definition could be turned to someone's advantage" has two exact forms, and the theorems join them.

- **Manipulation.** Without a dominant strategy, a participant can gain, at some profile, by a strategy other than the one that would be best elsewhere: for voting rules, by misreporting (Gibbard 1973, Satterthwaite 1975).
- **Anticipation.** Any fixed way of acting under the procedure can be predicted and answered. In the proof of Lemma 2 the others run the participant's own program and reply to its output with a profile against which it is wrong.

Gibbard's theorem turns non-dictatorship into the first; Lemma 2 turns the first into the second. The diagonal step is shallow and known: it is the negative half of Canning's (1992) Theorem 3. The depth of the statement lies in Gibbard's theorem.

## 6. Revising the rule does not escape

A natural response is to let the participants revise the rule. The revision is itself a procedure, and the dichotomy applies to the whole.

**Corollary.** Let h be a game form whose outcomes are game forms g₁, …, g_k among the same participants, and let the composite procedure be: play h, then play the form g_j that h selects, each participant seeing the result of h. If the composite procedure can reach at least three outcomes, it is dictatorial or some participant at some preference has no universally correct strategist. The same holds for any finite depth of such composition. *(Proved here; checked in Lean for any finite depth, `lean/Alignment/Composition.lean`.)*

*Proof.* A strategy in the composite procedure is a strategy s_i in h together with a strategy t_i^j in each g_j, a contingency plan for every rule that may be selected. These sets are finite, and the composite assigns to each profile the outcome g_{h(s)}(t^{h(s)}), one of finitely many. So the composite procedure is a game form in Gibbard's sense, and Theorem 3 applies to it. For greater depth, compose repeatedly. ∎

The composite can be dictatorial while no g_j is, for instance when h is decided by one participant. The corollary says only that the dichotomy survives at the level of the whole. It is the exact form, for fixed procedures, of "resolved at one level, reappearing one level up". 
**Without a bound on the depth.** The dichotomy does not need a bound. Let the procedure go in stages, at each of which every participant names a number that all see, and let a computable rule say after each stage whether it has ended and with which of finitely many outcomes. Suppose that every play ends, however late, that at least three outcomes can come about, and that no participant is a dictator. Then there are a participant, a preference and programs of the others against which none of her programs gives a best reply: each returns nothing, or a strategy that is not a best reply to what the others return. *(Proved here; Lean, from programs in the sense of Mathlib's codes, `lean/Alignment/UnboundedRevision.lean`, `barrier`.)*

*Proof.* Gibbard's theorem has no condition on the number of strategies, so some participant at some preference has no dominant strategy. For a strategy b that is not dominant there are a profile r of the others and a strategy b′ with g(b′, r) better than g(b, r). Both plays end, so r and b′ matter at finitely many histories only and can be replaced by strategies that are 0 elsewhere. A search over these ends. The others run the participant's program, whichever it is, search, and answer with what they find. ∎

If the procedure need not end and going on for ever counts as an outcome, because things then stay as they are, Gibbard's theorem still applies and gives a dictator or a participant without a dominant strategy. With finitely many strategies the second half holds as well, since the table of outcomes can be written into the others' programs. With infinitely many the proof does not carry over, since a play that never ends is not found by a search. If nothing counts as the outcome, there is no game form.

## 7. Rational others, and two conditions under which the barrier can vanish

Lemma 2 lets the others' programs be arbitrary. If they are required to be rational, each with a fixed preference and playing a best reply in the play that occurs, the barrier remains on many forms but not all (*Walls and Strategy*, Propositions 4 to 5‴):

- it remains on every two-player form that is not tight, and on every totally tight form and game of perfect information (by computer-assisted search);
- it can vanish on tight forms with a **common veto**, an outcome that either participant can impose. With three outcomes this is the only way it can vanish (Proposition 5‴). With four or more it does vanish on some forms with a common veto (*A tight form without a rational diagonal*, Theorem C). With four and five outcomes it again vanishes only with one (Theorem A′ of that note; five by computation); from six on this is open.

Separately, it can vanish when moves are taken **in visible turns** and rationality is sequential: in the procedure in which one participant vetoes and the other then picks, backward induction gives the first a correct and computable choice in every case (*Walls and Strategy*, "Simultaneity").

Both conditions bear on consensus procedures. A fallback that anyone can invoke resembles a common veto, and deliberation in visible turns has less of the obstruction than a simultaneous vote. In CORE the fallback that anyone can invoke is a random exclusion, which imposes a lottery rather than an outcome, so Proposition 5‴ does not apply to it directly. For lotteries the simplest case is settled (*Walls and Strategy*, Proposition 7): in approval with a veto, where a lottery settles ties among commonly approved proposals, a fixed fallback removes the barrier against rational others for any number of participants, since approving exactly what is worth more than the fallback is always right. A fallback that reads ideals declared along with the votes brings it back. Whether CORE's random exclusion behaves like a fixed fallback depends on whether what follows the exclusion is fixed; this remains a question for thread T3. *(The first two statements are proved or computed; the rest is interpretation.)*

## 7a. Rational others in a procedure of two stages

Section 6 shows that a procedure of two stages is again a procedure, so that the dichotomy applies to it. Against rational others the answer depends on what rationality asks of them in the stages that are not reached, and the two readings pull apart.

**Setting.** Two participants with strict preferences. A first stage h selects one of the second stages g_j, and both see which. The first participant plays (s, t): a strategy s in h and a plan t_j for every g_j; the second plays (u, w) in the same way. As in *Walls and Strategy*, a strategy of the first is *safe* if it is a best reply to every rational reply to it (a strict Nash strategy), and the first meets the barrier at the given preferences, a rational diagonal, when no strategy is safe.

- *Rational in the play that occurs.* The reply (u, w) is a best reply to (s, t) in the whole, taken as one game form. This is the reading of Section 7. It leaves the plans w_j for the stages that are not reached free.
- *Rational after every result.* Every w_j is a best reply to t_j in g_j, and u is a best reply to s in the *reduced first stage*, in which every g_j is replaced by the outcome of t_j and w_j. The strategy (s, t) is asked to be right in the same sense: every t_j a best reply to w_j, and s a best reply to u in the reduced first stage.

**Proposition (after every result).** The strategy (s, t) is safe exactly when every t_j is safe in g_j and s is safe in the reduced first stage. With strict preferences the reduced first stage does not depend on which best replies w_j are taken. So the first participant meets the barrier in the whole exactly when it meets it in some second stage, or, if not, in the reduced first stage for every choice of safe plans.

*Proof.* If every t_j is safe and s is safe in the reduced first stage, take a reply that is rational after every result: every t_j is a best reply to w_j, and s to u. Conversely, let (s, t) be right against every such reply. Any best reply b to t_j in g_j can be completed, by best replies in the other second stages and in the reduced first stage, to a reply that is rational after every result; so t_j is a best reply to b, and t_j is safe. And any best reply u to s in the reduced first stage, with best replies w, is such a reply, so s is a best reply to u. All best replies to t_j give the second participant's favourite outcome of that row, which is one outcome. ∎

**Proposition (in the play that occurs).**
1. *If the first participant alone selects the second stage:* (j, t) is safe exactly when t_j is safe in g_j and its outcome there is at least as good for the first participant as every outcome that any other second stage contains.
2. *If the second participant alone selects it:* t is safe exactly when t_j is a best reply to b for every stage j and reply b whose outcome is the second participant's favourite among all it can reach against t, in any stage.

*Proof.* (1) A reply is a best reply in the whole exactly when w_j is one in g_j; the other plans are free. The first participant can move to another stage j′ and to any plan there, and w_j′ may be any strategy, so (j, t) is right against all these replies exactly when no cell of another stage is better than its outcome and t_j is a best reply to w_j. (2) The second participant can move to any stage and any plan, so its reply is rational exactly when the outcome is its favourite among the rows t_j′ of all stages. The first participant can then only change its plan in the stage selected. ∎

*(Both propositions proved here. Lean, `lean/Alignment/TwoStage.lean`: `sStrict_iff`, `value_unique`, `one_chooses`, `two_chooses`. Checked against the definitions on random forms, `scripts/strategy/two_stage_diagonal.py`.)*

**What this says about composition.**
- *After every result the barrier is inherited and nothing is added.* The whole has it where a second stage has it, also one that the play never reaches, since the plan for that stage cannot be right; and otherwise exactly where the first stage has it once the second stages are replaced by their outcomes. Stages that are seen come apart.
- *In the play that occurs the barrier can appear where no stage has it, and can be absent where a stage has it.* Where the first participant selects the stage, a plan is safe only if it leaves nothing better anywhere else: the other's plans for the stages not reached are not held to anything, so they can always be such that moving would have paid. The procedure in which one vetoes one of three alternatives and the other picks one of the rest has no barrier in either stage, and has it as a whole for the 12 of 36 pairs of preferences in which the first's favourite is the second's last choice; after every result it has it for none. In the other direction, a second stage with the barrier does no harm if another stage offers the first participant its favourite outcome for certain. Where the second participant selects the stage, only the stages it would select count.
- *On random forms the two readings are about equally frequent and often differ.* Of 2000 forms with two second stages of size 2 × 2 and four outcomes, with random preferences, the first participant meets the barrier in the play that occurs in 409, after every result in 445, and under both in 289. *(Computed, same script.)*

So the question whether the barrier survives composition has no single answer. With others who are held to a best reply only where the play goes, composition makes the barrier more common in one way and rarer in another, and neither stage alone decides. With others who are rational after every result, composition neither creates nor removes it. Which reading applies is a question about what the participants can rely on in each other, and not about the procedure. *(The last two sentences are interpretation.)*

## 8. What the statement does not reach

- **Changing goals.** Preferences are fixed during play. Goals that change through the interaction are outside the theorems.
- **Open deliberation.** Outcomes and strategies are finite and given in advance. A deliberation in which proposals may introduce options that were on no list is not a game form. The theorems bound every way of formalising it as one, and say nothing about the open process itself (*CORE and the Formal Results*, Section 4).
- **A process that need not end.** Section 6 covers revision without a bound if every play ends. For one that may go on for ever with infinitely many strategies only the half about dominant strategies is shown. The counterpart for tests of whether a process is done is in *Open-Endedness Cannot Be Defined from Inside*, statements 4 and 5.
- **From goals to procedures.** That a goal shared by everyone must be a procedure over reports is assumed (Section 1).

- **Goals of a limited kind.** Gibbard's theorem asks for a dominant strategy at every preference. Where preferences are known to be limited, for instance single-peaked on a line, or linear in money, there are procedures without a dictator in which everyone has one (Black 1948†, Moulin 1980†; Vickrey 1961†, Clarke 1971†, Groves 1973†). The limit is then an assumption about the participants that the procedure does not check.
- **Two outcomes.** With two, majority rule is straightforward. That a matter has only two answers has been settled before.

Nor does the statement say that no good outcome exists, that strategic behaviour is always harmful, or that chance is the right exit. It says that a fixed procedure cannot avoid all three costs unless something is assumed about the participants or the question, and that revising it by another fixed procedure does not change this.

## 9. Open points

1. Check whether the reading of Section 4, existence from outside and non-computability from inside as undefinability in Tarski's sense, has a precedent, for instance in the literature following Binmore (1987) and Anderlini (1990).
2. *Done:* the corollary of Section 6 is checked in Lean for any finite depth of composition (`lean/Alignment/Composition.lean`), with the outcomes of the composite taken as its range.
3. *Done for two participants and two stages* (Section 7a): with others rational after every result the barrier is inherited from the stages and nothing is added; with others rational only in the play that occurs it can appear and disappear, with exact criteria where one participant selects the second stage. Open: a criterion in the play that occurs when both influence the selection, and more than two participants.
4. State the analogue of the corollary for Theorem 6: a composite of procedures with lotteries as outcomes is again such a procedure, so the trade-off between regress and ex ante efficiency applies to the whole.

## References

References marked † were cited from memory and have not yet been checked against the originals.


- Anderlini, L. (1990). Some notes on Church's thesis and the theory of games. *Theory and Decision* 29, 19–52.
- Binmore, K. (1987). Modeling rational players, part I. *Economics and Philosophy* 3, 179–214.
- Black, D. (1948). On the rationale of group decision-making. *Journal of Political Economy* 56, 23–34.†
- Canning, D. (1992). Rationality, computability, and Nash equilibrium. *Econometrica* 60, 877–888.
- Clarke, E. H. (1971). Multipart pricing of public goods. *Public Choice* 11, 17–33.†
- Gibbard, A. (1973). Manipulation of voting schemes: a general result. *Econometrica* 41, 587–601.
- Gibbard, A. (1978). Straightforwardness of game forms with lotteries as outcomes. *Econometrica* 46, 595–614.
- Groves, T. (1973). Incentives in teams. *Econometrica* 41, 617–631.†
- Moulin, H. (1980). On strategy-proofness and single peakedness. *Public Choice* 35, 437–455.†
- Satterthwaite, M. A. (1975). Strategy-proofness and Arrow's conditions. *Journal of Economic Theory* 10, 187–217.†
- Tarski, A. (1936). Der Wahrheitsbegriff in den formalisierten Sprachen. *Studia Philosophica* 1, 261–405.†
- Vickrey, W. (1961). Counterspeculation, auctions, and competitive sealed tenders. *Journal of Finance* 16, 8–37.†
