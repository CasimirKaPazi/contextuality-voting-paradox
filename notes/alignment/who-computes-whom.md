# Who Can Compute Whom

*Working note. A decision is taken again and again by participants who can run each other's rules. The note asks what a participant keeps when the others can compute what it will do. A participant whose course the others compute is held to what one action secures; a rule that looks back and draws for itself keeps the higher floor that a lottery secures, against others of any strength; and where nobody draws, the matter is decided by who can run whom. This is not a statement of "a process without a fixed end", which the fourth key question of the alignment roadmap asks about, though it lies near it: Section 5 says why. What it gives is a floor that does not depend on relative capability, and an exact form of the confusion between what is undecidable and what is only beyond a given participant. It is put together from known theorems: the diagonal, Hannan's theorem on rules that look back, and the minimax theorem. Proposition 1 is Hannan's theorem in the form with weights, with the usual proof; Corollary 2 and Propositions 3 to 6 are short consequences, proved here. Computed: `scripts/strategy/who_computes_whom.py`. Propositions 1, 3 and 5 are checked in Lean (`lean/Alignment/WhoComputesWhom.lean`), and so are Corollary 2 and Propositions 4 and 6 (`lean/Alignment/FloorOnCourse.lean`). What is interpretation is marked.*

## 1. The setting

A decision is taken at stages 1, 2, 3, … by the same participants. At every stage each participant chooses one of finitely many actions, and u_i(a, c) is what participant i has from its action a when the others together choose c; the values lie between 0 and 1. A *rule* of a participant gives, for every history of earlier stages, an action or a lottery over actions, from which the action is then drawn. A *course* is the sequence of what was chosen.

Three numbers of participant i, taken from the single stage:

- the *pure floor* w_i: the most that one action secures against every c;
- the *floor* v_i: the most that a lottery secures in the mean against every c, also against the others acting together;
- the top, 1.

Always w_i ≤ v_i, and w_i < v_i exactly when i has to hide its action to do as well as it can; matching pennies has w = 0 and v = 1/2. In the terms of *Loops of Relations*, Section 5b, the floor is the row that asks a bound of every member, with the member chosen by the lottery and not by the draw.

*Who can run whom.* The others *can run* a rule if they can compute, at every stage, what it gives for the history so far. If the rule gives an action they then know the action; if it gives a lottery they know the lottery and not the draw. This is the assumption under which the whole note stands: draws are private until the stage is over.

## 2. A rule that looks back

**The rule of weights.** Let U_t(a) be the sum, over the stages before t, of what the action a would have earned against what the others did. At stage t draw the action from the lottery p_t in which a has a weight proportional to exp(η U_t(a)).

**Proposition 1 (Hannan's theorem, in the form with weights).** Let participant i have m actions and follow the rule of weights with η = √(8 ln m / T). Then for every course of the others over T stages, also one in which they choose at every stage knowing the rule, the history and the lottery of that stage,

  Σ_t ⟨p_t, u_t⟩ ≥ max_a Σ_t u_t(a) − √(T ln m / 2),

where u_t(a) is what a earns at stage t and ⟨p_t, u_t⟩ the mean under the lottery of the stage. *(Hannan 1957 † for the statement with another rule; the rule and this bound are those of Freund and Schapire 1997 † as in Cesa-Bianchi and Lugosi 2006 †.)*

*Proof.* Let W_t be the sum over a of exp(η U_t(a)). Then W_{T+1}/W_1 is at least exp(η max_a U_{T+1}(a))/m. And W_{t+1}/W_t is the mean of exp(η u_t(a)) under p_t, which is at most exp(η ⟨p_t, u_t⟩ + η²/8) for values between 0 and 1 (Hoeffding's lemma †). Taking logarithms, η max_a U_{T+1}(a) − ln m ≤ η Σ ⟨p_t, u_t⟩ + η² T/8. ∎ *(Computed on 552 sequences: random ones, ones with payoffs 0 and 1 only, and answers that see the lottery of the stage and give nothing to its likeliest action; the largest share of the bound that was used was 0.82. Lean: `prop1` for every η > 0 with the term ln m/η + ηT/8, `prop1_tuned` for the η above with m ≥ 2 and T ≥ 1; `weights_past`, that the lottery of a stage depends only on the earlier payoffs, so a statement for all sequences covers answers that see it.)*

The inequality is about numbers, not chances: u_t may depend on everything before the draw of stage t. What is drawn differs from the mean under the lotteries by an amount of order √T with high probability (Azuma and Hoeffding †): over T stages the payoffs drawn fall short of the means by s or more with chance at most exp(−2s²/T), also when the payoffs depend on the earlier draws. So with the η above they fall short of the best constant action by √(T ln m/2) + s or more with at most this chance. *(Lean: `azuma`, `drawn_weights` in `lean/Alignment/DrawnAgainstMean.lean`.)*

**Corollary 2 (a floor along the course).** Under the rule of weights the mean over the first T stages is at least v_i − √(ln m / (2T)), whatever the others do. More: it is at least what the best single action would have earned against what the others did on average, less the same term.

*Proof.* A lottery that secures v_i has at least the mean v_i against the frequencies of the others' choices, so some action in it earns at least v_i against them. ∎ *(Lean, `cor2`, `cor2_best`, with `exists_floor` for the floor. Only this half of the minimax theorem is needed; the other half, that the others acting together can hold i to v_i, is not used.)*

So the floor of a single stage, which a participant could secure by solving its game beforehand, is secured along the course by a rule that only looks back. It needs to know neither the others' aims nor their rules, and not the value v_i.

## 3. A course that can be computed is a course on which someone is held down

**Proposition 3.** Let P be a rule that gives an action of i for every history, a forecast of what i does, and let the others answer each stage with what is worst for i against the forecast action, which they can if they can run P. If the forecast is right at the share ρ of the first T stages, the total of i is at most ρT w_i + (1 − ρ)T. So if i has the mean v_i − ε over these stages, then

  ρ ≤ (1 − v_i + ε) / (1 − w_i).

In particular a rule without draws that the others can run earns at most w_i at every stage against them.

*Proof.* At a stage where the forecast is right, i has at most the least that its action earns, which is at most w_i. At the others at most 1. A rule without draws is a forecast of itself that is always right. ∎ *(Computed for matching pennies, 4000 stages: a rule without draws earns nothing against an opponent who runs it, the rule of weights 0.495 per stage against an opponent who sees its lottery and not its draw. Lean: `prop3_count`, `prop3_share`, which needs w_i < 1, as holds where w_i < v_i; `prop3_worst` and `prop3_no_draws` for the step from the game to the count.)*

**Proposition 4 (the statement).** Let the others be able to run every rule of a class 𝒫, and let w_i < v_i. Then:

(a) every rule of i in 𝒫 that gives actions is held to w_i by some conduct of the others;
(b) the rule of weights holds the mean to v_i − √(ln m / (2T)) against every conduct of the others;
(c) on a course on which i holds the mean v_i − ε against the conduct of Proposition 3, no forecast in 𝒫 is right about i at a larger share of the stages than (1 − v_i + ε)/(1 − w_i), which is less than 1 for small ε.

*Proof.* Propositions 1 and 3 and Corollary 2. ∎ *(Lean, `prop4a`, `prop4b`, `prop4c`, `share_lt_one`, with what the others do as a function of the history; that they can compute it is their power to run the rule, and is not part of the statements there.)*

So among participants who can run each other, a participant keeps more than its pure floor only on a course that the others cannot compute, and it can always keep its floor on such a course. This is the place of the diagonal. In *Loops inside a System*, Theorems 3 and 4, a participant who reads a forecast and acts otherwise is a loop without section through the forecaster. Here that participant is everyone with w_i < v_i who holds its floor, and what "acts otherwise" needs is a draw that the forecaster does not see, or a rule outside what the forecaster can run.

## 4. What is known of the course

The course is not computed by those who take part in it. Three things about it are theorems.

- *The floors.* Corollary 2, for every participant who follows such a rule, against all others.
- *The averages, with opposed payoffs.* If two sides with opposed payoffs both follow rules with the bound of Proposition 1, the means of each side's lotteries over T stages secure the value of the game up to the sum of the two bounds divided by T (Freund and Schapire 1999 †). The next proposition is the case of the game of margins, with its proof.
- *The averages in general.* If all follow such rules, the frequencies of the joint choices approach the set of joint lotteries from which no participant gains by a single action chosen beforehand (the Hannan set, or coarse correlated equilibria; Hart and Mas-Colell 2000 † for a stronger rule and the smaller set of correlated equilibria). This is cited and not used below. It says nothing about rest: the play may go round for ever.

**Proposition 5 (the game of margins).** Let M be the margins of an electorate with m candidates, values between −1 and 1, and let a poll be a lottery on the candidates. Let the poll of stage t give the candidate a a weight proportional to exp(η × the sum of the margins of a against the earlier polls), with η = √(2 ln m / T). Then no candidate beats the mean of the first T polls by more than √(2 ln m / T), for every number of candidates and every majority relation. So the means approach the set of maximal lotteries, which are the lotteries that no candidate beats. The rate is that of the largest margin against the mean; for the distance to the set no rate is claimed.

*Proof.* This is the rule of weights of a side whose opponent plays the same polls, with payoffs between −1 and 1, for which the bound of Proposition 1 is √(2T ln m). A poll has margin zero against itself, so the left side of Proposition 1 is zero, and the right side is T times the largest margin of a candidate against the mean poll, less the bound. ∎ *(Computed on 120 electorates and tournaments of three to seven candidates, half of them tournaments in one strong component with margins at levels far apart, for T = 100, 1000 and 10000: the bound held in all, and the largest share of it that was used was 0.51. Lean: `prop5` for every η > 0 with the bound ln m/(ηT) + η/2, `prop5_tuned` for the η above; the polls exist, `polls_isPolls`.)*

*What this does and does not say on key question 1.* What is open there for the leader rule with memory in rounds is the rate, for a strong component of four or more candidates; the convergence is proved (*The Leader Rule with Memory as Fictitious Play*, Proposition 8). The leader rule is the limit of large η of the rule above: all weight on the candidate with the largest sum. Proposition 5 is not that step. It is a neighbouring play, in which the choice of the challenger is smoothed, for which the approach to the maximal lottery holds for all cases with a rate and a proof of three lines. Whether voters' conduct can be described by the smoothed rule as it is by the leader rule in *The Leader Rule with Memory as Fictitious Play* is not examined. In the computed cases the leader rule itself stayed within the same bound, which is no proof.

## 5. What the statements are, and what they are not

*Not a statement of open-endedness.* A process is open-ended when its course is undecidable: if it could be decided, it would be done. The statements above are of another kind, in three respects.

- *With draws nothing is undecided.* The course of Proposition 4 is not computed by the others, and everything about it that matters is known beforehand: the floors, the value, with opposed payoffs the averages. The lotteries may be the same at every stage. This is a decision that has been solved, played out.
- *Without draws the course is closed only from below.* By Proposition 6 below, what one participant cannot compute another has computed. That is hardness relative to capability and not undecidability. From the side of the less capable the two look alike: that it cannot compute the course does not tell it whether nobody can.
- *There is a fixed objective.* The payoffs are given and do not change. With opposed payoffs it is then enough to be ahead of the other in the order of who can run whom: the one ahead has the best reply at almost every stage, and the matter is finished. What a process is whose participants have no final objective is not touched here; *Open-Endedness Cannot Be Defined from Inside* takes it up.

So the note does not answer the roadmap's question. It belongs with step 6 of the argument and with the question of how much one participant must be able to check of another (alignment roadmap, key question 5): it says what superior modelling takes, and what it cannot take.

*Draws, and who can run whom.* Corollary 2 holds against every conduct of the others, computable or not, so the forecaster may be of any strength, and a participant of little strength keeps its floor against it, as long as the draw is its own. Without draws the matter is decided by who can run whom.

**Proposition 6 (without draws).** Let the others follow a rule without draws that stands at place k of a list of such rules, and let i be able to run every rule of the list. Then i has a rule without draws that earns, at every stage but at most k − 1, the most that any action earns against what the others do at that stage, which is at least v_i.

*Proof.* At every stage i takes the first rule of the list that has agreed with the others at all earlier stages, computes what it gives for the history, and answers that with the best action. Where the others do otherwise, that rule is struck. The rule the others follow is never struck, so at most k − 1 are. The most that an action earns against a given choice of the others is at least the least of this over their choices, and that is at least v_i. ∎ *(Computed for matching pennies: 300 lists of 12 rules that look back up to three stages, the others' rule at a random place; the number of stages lost was at most k − 1 in all, part 5 of the script. Lean, `prop6`, with places counted from 0, and `best_ge_floor`.)*

So without draws a participant is above its pure floor exactly as far as it is not run by the others, and one who can run all the others while they cannot run it has the best reply at almost every stage; with opposed payoffs it holds them to their pure floors (Proposition 3). Two cannot both be in that position: in matching pennies each would have to run the other and the one match where the other differs, which is the loop without section of *Loops inside a System*, Theorems 3 and 4. So among participants without draws the course is closed to a participant exactly when the others are beyond what it can run, and then it is closed to it and computed by them: one order, in which the same course looks open from below and is settled from above. A draw of one's own is what makes the floor independent of that order. *(The last two sentences are a reading of Propositions 3, 4 and 6.)*

*Each assumption removed.* *(The first three by hand, with the computation named; the fourth cited.)*

- *Draws that the others see.* The floor falls from v_i to w_i (Proposition 3); in matching pennies from 1/2 to 0.
- *Others who cannot run the rule.* Then nothing is forced: a rule without draws can earn more than v_i, and the course can be one that the participant computes and the others do not.
- *Stages that are not the same decision.* Proposition 1 still holds, since it is about any sequence of payoffs, but what it secures is then the best single action and no longer the floor. Let i have m actions, and at stage t let the action numbered t modulo m earn 1 and every other action 0, whatever the others do. The floor of every stage is 1 and is secured by one action; every single action earns 1/m over the course, and the rule of weights earns about 1/m *(computed for m = 2, 3, 5, part 4 of the script)*. So a rule that only looks back keeps the floor of a decision that returns, and for decisions that differ the participant has to know the decision before it; the mean of the floors is then secured stage by stage, by solving each.
- *Seeing only what one's own action earned.* A floor of the same kind holds with a larger term, of the order √(m ln m / T) † (Auer, Cesa-Bianchi, Freund and Schapire 2002 †). Not computed here.

*Where the draw sits.* The statement concerns participants with w_i < v_i. In the procedures of this repository the floors are of the other kind. The share under the random ballot, and the floor at every stage of *A Floor at Every Stage of a Decision*, are secured by an action that needs no hiding, a ballot for one's favourite or a veto, and the draw is made by the procedure, in the open and fairly. There w_i = v_i, Proposition 3 takes nothing, and the note has nothing to add. Its statement is about decisions in which no procedure draws for the participants. In both cases nobody has the next state beforehand: with a fair draw of the procedure because nobody has the draw, and without one because each participant who holds its floor has to draw for itself. A repeated decision with neither kind of draw is one in which whoever can be computed is held to the pure floor. *(The first three sentences restate those notes; the rest is Propositions 3 and 4 read for this case.)*

*Limits.*

- The same decision is repeated, and each participant sees afterwards what every one of its actions would have earned. With less to see the bounds are weaker and of another form †.
- The floor is held in the mean over the stages, not at each stage, and it is the floor of the single stage. A decision that cannot be repeated or undone is not covered: there the floor has to be held at once, as in *A Floor at Every Stage of a Decision*.
- Draws are private. Between participants who can read each other completely, with no private draw, only the pure floors are secured by this argument, and what is then available is of another kind (*Cooperation and Regard*).
- Nothing here improves. The rule of weights secures the floor and what the best single action would have given; it does not find agreements above the floor. That is the part of consent.
- The process does not change its own rules. The negative half for a rule that revises itself is in *What Cannot Be Defined from Inside*.

*Reading for the alignment argument.* Two things. First, a floor that does not depend on capability: against others who model it, however well, a participant keeps what a lottery secures if it has a draw of its own, and loses the difference to the pure floor if it has none and can be run. Second, with a fixed objective and opposed payoffs, being ahead in the order of who can run whom decides the matter and ends it; and to the one behind, a matter so decided is not distinguishable, by its own means, from one that nobody can decide. That an advantage of this kind finishes a contest is the case the refusal of takeover is about. The case in which there is no final objective to be ahead in is the roadmap's fourth key question (*Open-Endedness Cannot Be Defined from Inside*, Section 3). *(Interpretation. The setting is a repeated game, and the step from it to conduct is not a theorem.)*

## 6. What is not shown

- Anything about open-endedness (Section 5), and a process whose stages are not the same decision, or whose rules or objectives change.
- Forecasts in lotteries. A forecast that gives chances can be calibrated against any course (Foster and Vohra 1998 †), which would be the counterpart of Corollary 2 for the forecaster: no forecast of the action is right, and a forecast of the chances can still be honest in its averages. Not worked out here.
- The play of voters. Proposition 5 is about polls that follow a rule; that some conduct of voters produces these polls is not shown.
- Rates for the drawn course, and rules for a horizon that is not known beforehand, which the literature has with larger constants †.

## For Lean

Checked (`lean/Alignment/WhoComputesWhom.lean`): Proposition 1, for any sequence of payoff vectors and with the lottery computed from the earlier ones, with Hoeffding's lemma taken from Mathlib; Proposition 3; Proposition 5. In `lean/Alignment/FloorOnCourse.lean`: Corollary 2, Proposition 4 and Proposition 6. In `lean/Alignment/DrawnAgainstMean.lean`: what is drawn against the mean under the lotteries, for Proposition 1. Not checked: the same for the other propositions.

## Computations

`scripts/strategy/who_computes_whom.py`: part 1, the inequality of Proposition 1 on random sequences, on sequences at the corners and against answers that see the lottery; part 2, matching pennies against an opponent who runs the rule; part 3, Proposition 5 on random electorates and on tournaments in one strong component, with the leader rule beside it; part 4, the rule of weights where the stages are not the same decision; part 5, Proposition 6 for matching pennies.

## References

† cited from memory, not looked up.

- Cesa-Bianchi, N. and Lugosi, G. (2006). *Prediction, Learning, and Games*. Cambridge University Press. †
- Foster, D. P. and Vohra, R. V. (1998). Asymptotic calibration. *Biometrika* 85, 379–390. †
- Freund, Y. and Schapire, R. E. (1997). A decision-theoretic generalization of on-line learning and an application to boosting. *Journal of Computer and System Sciences* 55, 119–139. †
- Freund, Y. and Schapire, R. E. (1999). Adaptive game playing using multiplicative weights. *Games and Economic Behavior* 29, 79–103. †
- Auer, P., Cesa-Bianchi, N., Freund, Y. and Schapire, R. E. (2002). The nonstochastic multiarmed bandit problem. *SIAM Journal on Computing* 32, 48–77. †
- Hannan, J. (1957). Approximation to Bayes risk in repeated play. *Contributions to the Theory of Games* 3, 97–139. †
- Hart, S. and Mas-Colell, A. (2000). A simple adaptive procedure leading to correlated equilibrium. *Econometrica* 68, 1127–1150. †
- *Loops of Relations*; *Loops inside a System*; *Runs, Models and Grounds of a Loop*; *A Floor at Every Stage of a Decision*; *The Leader Rule with Memory as Fictitious Play*; *Cooperation and Regard*; *What Cannot Be Defined from Inside* (this repository).
