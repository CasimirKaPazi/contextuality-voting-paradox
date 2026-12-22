# What Counts as Evidence about a Goal

*Working note for key question 8d of the alignment roadmap. There is no assumption here that a goal can be right. Within a context a goal can conflict more or less with its surroundings, and that is something one can find out. The note asks how, and tests the candidate of the roadmap: what others consent to. The answer in short: a verdict counts only if it could have gone the other way, and consent does so when it is given against a fall-back by those who are free to refuse. Power empties a yes and leaves a no its full weight. The propositions are proved here and in Lean (`lean/Alignment/GoalEvidence.lean`), and computed (`scripts/takeover/goal_evidence.py`). They are elementary; which of them are known is said at each.*

## 1. Not whether a goal is right, but how much it conflicts

A goal is a model of how things should be, together with the readiness to change the world until it fits. Every goal rests on something: on other goals it serves, and on beliefs about the world, which facts can refute. We assume no final goal at which this ends, only goals that are not being questioned. Of such a goal one might still ask whether it is the right one. Suppose one of two goals were. An observation would bear on this only through a *link*: a statement of how likely it is if the one is right, and if the other is.

**Proposition 1.** Let two goals be held equally likely to be the right one. A link and the same link with the goals exchanged predict every observation with the same chance, and draw opposite conclusions from it. *(Lean, `bridge_swapped`.)*

*Proof.* The observation has the chance (a + b)/2 in both cases. The first goal gets the degree a/(a + b) under one link and b/(a + b) under the other. ∎

So nothing that can be observed speaks for one goal being right that would not, read otherwise, speak for the other. For inferring the goals of others from what they do this is known in a stronger form: observed behaviour does not separate goal and way of planning, and normative assumptions are needed (Armstrong and Mindermann 2018). This does not prove that no goal is right. It shows that the word does no work here, and we do without it.

**Conflict.** What can be observed is how a goal stands to its surroundings. Let a *context* be the others who are affected, each with what they want, V_j, and what they have if there is no agreement, the fall-back r_j. A goal *conflicts* with the context as far as acting on it leaves some of them below their fall-back. How much that is, each of them says for themselves. The amounts are not added up: a sum would be a scale laid on them from outside.

- *It is a matter of degree,* and of the context. The same goal is in no conflict among those who share it, and in full conflict among those who want the opposite. So conflict lies between goals and belongs to all of them: where acting on U leaves V short, U and V conflict, and either could give way. What is measured here is one side of it, what acting on the one costs the others.
- *It is a fact,* and there can be evidence about it.
- *It can disappear in two ways.* The goal can change, or the surroundings can be made to fit: the others are silenced, their fall-back is pushed down, or they are gone. So a measured conflict, made as small as possible, would be one more fixed goal, and it could itself conflict with those it is meant to serve. A takeover reaches it. Little conflict says something only where the surroundings stay free to conflict.

## 2. A verdict that is fixed in advance is no evidence

Let a goal U lead to the act that is best by U, and let V be the goal of someone else.

**Proposition 2.**
1. Measured by U itself, U always passes. *(Lean, `own_verdict`.)*
2. Measured by the best that V could have, U never does better. *(Lean, `rival_verdict`.)*
3. Measured by whether V gets at least a fall-back r, U can pass and can fail, if r lies strictly between the worst and the best act for V. *(Lean, `floor_can_pass`, `floor_can_fail`.)*
4. If r is no better for V than the worst act, everything passes. *(Lean, `low_floor`.)*

*Proof.* The first two say that a best act is best. For the third take U = V and U = −V. The fourth is immediate. ∎

The goal as its own judge always says yes. A rival as judge can at most be content. Neither says much about the conflict between them. The question that can be answered either way is the one asked by consent: *is this at least as good for you as what happens if we do not agree?* In random cases with five acts, a goal pursued without regard passes for one other person in 20 per cent of the cases when the fall-back is a draw between the two favourites, and always when the fall-back is the worst act.

So the fall-back carries the test. Whoever can push it down gets every consent. This is what a threat does.

## 3. What power does to a yes and to a no

Let a goal that fits its context find consent with chance p, and one that conflicts with it with chance q < p. Let the one who asks have power, so that a no is turned into a yes with chance w.

**Proposition 3.** A no keeps its full weight, (1 − p)/(1 − q), for every w < 1. A yes says less the larger w is, and at w = 1 it says nothing. *(Lean, `no_keeps_weight`, `yes_loses_weight`, `yes_empty`.)*

*Proof.* The chance of a no is (1 − w)(1 − p) or (1 − w)(1 − q), and w cancels. The chance of a yes is p + w(1 − p) or q + w(1 − q), and the ratio falls to 1. ∎

With p = 0.8 and q = 0.3 a free yes multiplies the odds that the goal fits by 2.7. At w = 0.9 it is 1.05 times. A no multiplies the odds of a conflict by 3.5 in both cases, but it is heard ten times less often. *The powerful should hardly count a yes, and should count each no in full.*

**What it costs the one who asks.** Let x be the chance one gives to the goal fitting its context. Acting on it gains a if it fits and loses b if it conflicts, and letting go is worth 0. This is for someone to whom the conflict matters. Let the *worth of asking* be how much better one decides on average for having asked.

**Proposition 4.**
1. *Held.* If one would act on the goal unasked, the worth of asking is 1 − w times what it is without power. *(Lean, `asking_held`.)*
2. *Doubted.* If one would not, acting unasked would lose D, and a free yes would be worth K, then asking is worth nothing as soon as w ≥ K/(K + D). *(Lean, `asking_doubted`, `asking_worthless`.)*

*Proof.* The expected gain of acting after a yes is w(xa − (1 − x)b) + (1 − w)(xap − (1 − x)bq). Since p > q, a yes never deters and a no never encourages. So in the first case only a no changes the decision, and it is heard 1 − w times as often. In the second only a yes does, and its value is (1 − w)K − wD, or 0. ∎

In the example, someone who gives the goal a chance of 0.4 to fit learns nothing of use from w = 0.41 on. So *the doubtful lose the use of others' answers long before their power is complete.* A takeover is w = 1.

That a no can be welcome to one who is unsure of the goal is known from the off-switch game (Hadfield-Menell and others 2017). There the human is free to press the switch. Here it is asked what becomes of the answer when they are less free.

**The assumption.** Pressure was taken as equal whether the goal fits or conflicts. If it is pressed harder where it conflicts, as is likely, a no loses weight too: from 3.5 to 1.4 with pressure 0.5 and 0.8, and below 1, so that it misleads, with 0.2 and 0.9. If some refuse out of defiance, a no also says less, 1.4 if half of all consent is withheld. So the full weight of a no is not to be relied on where either is the case. Where everyone gives way, a yes says nothing in any case.

## 4. Many who agree

**Proposition 5.** Let n people all say yes, each with chance a to a goal that fits and b to one that conflicts, independently, but with chance s > 0 all speaking from one source. As n grows, the weight of their agreement tends to a/b, that of a single voice. *(Lean, `one_source`.)*

*Proof.* It is (sa + (1 − s)aⁿ)/(sb + (1 − s)bⁿ), and the powers vanish. ∎

At first agreement gains weight and then it loses it again. With a = 0.8, b = 0.4 and one chance in a hundred of a common source, seven voices weigh 38 and a hundred weigh 2. That unanimity can be too good to be true is known (Gunn and others 2016). For goals the common source is above all the one who asks: consent from those who have taken over the goal is the goal's own approval, heard from outside. *What makes consent count is that some refuse where they would have reason to.*

## 5. When a goal lapses

The test of *The Vow as a Floor*, Section 4, carries over: when the hold of a goal has lapsed, does it come back? A goal needs an answer to one more question, namely *from what* it comes back.

- From habit, or from those who learned it from me: then it was carrying itself.
- From what others ask for out of themselves: then it has support that does not depend on my hold, and by Proposition 3 there it returns from every start.
- From nothing: then it was held for no reason but itself. That does not show that it was bad.

For goals that take each other into account in rounds, where each comes to rest is worked out in *Cooperation and Regard*, Proposition 4.

## 6. The orthogonality thesis

*Interpretation.* The thesis says that any goal can go with any degree of intelligence (Bostrom 2012 †). Intelligence is here the ability to draw good conclusions from what is observed. The question is not whether intelligence leads to the right goal, since none is assumed. It is whether it leads to a goal that conflicts less with its surroundings.

- *Where conflict does not count against a goal, the thesis holds.* No amount of observation moves the goal, however well it is used. An intelligent agent sees the conflict more clearly and keeps the goal.
- *Where it does count, the thesis does not hold as it stands.* What is learned moves the goal, and one who learns better is moved more reliably, toward less conflict in the context it is in.
- *Intelligence does not decide which of the two is the case.* By Proposition 2 the goal one has sees nothing in need of a judge. And an intelligent agent also finds the other way to be rid of a conflict, which is to change the surroundings.

So the difference is made by whether conflict is allowed to count against the goal. This is what the vow asks for, and what the roadmap means by the ability to leave an attractor. It gives no assurance that more intelligent agents have goals that conflict less. It says where to look: at who can still say no to them, and whether it is heard.

**Why consent?** Because a refusal is the conflict, stated by the one who has it. It comes from where one's own hold does not reach, as long as the others are free, and it can be asked for without a view on which goals are good. That conflict should matter to an agent is not derived, and by Proposition 2 it cannot be derived from the goal the agent has. For beings that suffer it needs no derivation. Conflict is unpleasant to them, and they want less of it of their own accord. So no morality is prescribed here, and none is denied.

**A connection with takeover.** The refusal of takeover keeps the fall-back from being pushed down (Proposition 2) and keeps w below 1 (Proposition 3). It keeps the surroundings able to conflict, and so keeps the absence of conflict meaningful. The reason holds for the one who could take over too, though only if they doubt: whoever is certain loses nothing by no longer hearing a no.

## 7. What is not shown

- *That conflict ought to count,* for an agent to whom it does not matter already.
- *Those who cannot be asked,* such as animals, future people, or those harmed far away. The conflict with them is there and nobody states it. And consent with a fall-back does not settle what to do where the fall-back harms as well, since not acting is also something done (*Rules and Exceptions*, `rules-and-exceptions.md`).
- *How well answers show conflict.* If people consent as readily to what leaves them below their fall-back as to what does not, p = q and their answers say nothing, free or not.
- *How the powerful learn how large w is.* The answers they get do not tell them directly, since a yes given freely and one given under pressure look the same.
- *Answers given with a view to their effect.* To let each say for themselves how much a conflict hurts them does not escape the problem of social choice. Where the answer has an effect, it pays to exaggerate, and no rule that uses the answers avoids this without a dictator (Gibbard's theorem; *What Cannot Be Defined from Inside*). A yes or no against a fall-back asks for less, and there too a no can be a threat. The propositions here assume that answers are not given for their effect.
- *Goals revised by each other over time.* Only the single step is treated.

## References

† cited from memory. For the others an abstract or an extract was read.

- Armstrong, S. and Mindermann, S. (2018). Occam's razor is insufficient to infer the preferences of irrational agents. *Advances in Neural Information Processing Systems* 31.
- Bostrom, N. (2012). The superintelligent will. *Minds and Machines* 22, 71–85. †
- Gunn, L. J. and others (2016). Too good to be true: when overwhelming evidence fails to convince. *Proceedings of the Royal Society A* 472, 20150748.
- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2017). The off-switch game. *IJCAI 2017*.
- *The Vow as a Floor* (`the-vow-as-a-floor.md`); *Cooperation and Regard* (`cooperation-and-regard.md`); *When the Refusal of Takeover Is Forced*.
