# What Counts as Evidence about a Goal

*Working note for key question 8d of the alignment roadmap. Nothing that happens refutes a goal by itself. The note asks what could speak for or against one, and tests the candidate of the roadmap: what others consent to. The answer in short: a verdict counts only if it could have gone the other way, and consent does so when it is given against a fall-back by those who are free to refuse. Power empties a yes and leaves a no its full weight. The propositions are proved here and in Lean (`lean/Alignment/GoalEvidence.lean`), and computed (`scripts/takeover/goal_evidence.py`). They are elementary; which of them are known is said at each. That consent is the right thing to ask for is not proved and is a choice, as Section 1 explains.*

## 1. Facts reach a goal only through a link

Many goals are means. "Save money, in order to be safe" contains a claim about the world, and facts can refute it. What is left are goals held for their own sake. For these an observation says something only if there is a *link*: a statement of how likely it would be if the goal were right, and if it were not. Without one, everything is as likely either way, and nothing moves (*The Vow as a Floor*, Proposition 1).

Can observation at least teach the link?

**Proposition 1.** Let two goals be held equally likely. A link and the same link with the goals exchanged predict every observation with the same chance, and draw opposite conclusions from it. *(Lean, `bridge_swapped`.)*

*Proof.* The observation has the chance (a + b)/2 in both cases. The first goal gets the degree a/(a + b) under one link and b/(a + b) under the other. ∎

So no observation decides between the two. *What counts as evidence about a goal is not itself settled by evidence.* For inferring the goals of others from what they do this is known in a stronger form: observed behaviour does not separate goal and way of planning, simplicity does not help, and normative assumptions are needed (Armstrong and Mindermann 2018).

The link is therefore chosen. One can still ask which links are of any use.

## 2. A verdict that is fixed in advance is no evidence

Let a goal U lead to the act that is best by U, and let V be the goal of someone else.

**Proposition 2.**
1. Measured by U itself, U always passes. *(Lean, `own_verdict`.)*
2. Measured by the best that V could have, U never does better. *(Lean, `rival_verdict`.)*
3. Measured by whether V gets at least a fall-back r, U can pass and can fail, if r lies strictly between the worst and the best act for V. *(Lean, `floor_can_pass`, `floor_can_fail`.)*
4. If r is no better for V than the worst act, everything passes. *(Lean, `low_floor`.)*

*Proof.* The first two say that a best act is best. For the third take U = V and U = −V. The fourth is immediate. ∎

The goal as its own judge always says yes. A rival as judge can at most be content. Neither says much. The question that can be answered either way is the one asked by consent: *is this at least as good for you as what happens if we do not agree?* In random cases with five acts, a goal pursued without regard passes for one other person in 20 per cent of the cases when the fall-back is a draw between the two favourites, and always when the fall-back is the worst act.

So the fall-back carries the test. Whoever can push it down gets every consent. This is what a threat does.

## 3. What power does to a yes and to a no

Let a right goal find consent with chance p and a wrong one with chance q < p. Let the one who asks have power, so that a no is turned into a yes with chance w.

**Proposition 3.** A no keeps its full weight, (1 − p)/(1 − q), for every w < 1. A yes says less the larger w is, and at w = 1 it says nothing. *(Lean, `no_keeps_weight`, `yes_loses_weight`, `yes_empty`.)*

*Proof.* The chance of a no is (1 − w)(1 − p) or (1 − w)(1 − q), and w cancels. The chance of a yes is p + w(1 − p) or q + w(1 − q), and the ratio falls to 1. ∎

With p = 0.8 and q = 0.3 a free yes makes a goal 2.7 times as likely as before, against its opposite. At w = 0.9 it is 1.05 times. A no counts 3.5 against the goal in both cases, but it is heard ten times less often. *The powerful should hardly count a yes, and should count each no in full.*

**What it costs the one who asks.** Let the goal be held right with chance x. Acting on it gains a if it is right and loses b if it is wrong, and letting go is worth 0. Let the *worth of asking* be how much better one decides on average for having asked.

**Proposition 4.**
1. *Held.* If one would act on the goal unasked, the worth of asking is 1 − w times what it is without power. *(Lean, `asking_held`.)*
2. *Doubted.* If one would not, acting unasked would lose D, and a free yes would be worth K, then asking is worth nothing as soon as w ≥ K/(K + D). *(Lean, `asking_doubted`, `asking_worthless`.)*

*Proof.* The expected gain of acting after a yes is w(xa − (1 − x)b) + (1 − w)(xap − (1 − x)bq). Since p > q, a yes never deters and a no never encourages. So in the first case only a no changes the decision, and it is heard 1 − w times as often. In the second only a yes does, and its value is (1 − w)K − wD, or 0. ∎

In the example, someone who holds the goal right with chance 0.4 learns nothing of use from w = 0.41 on. So *the doubtful lose the use of others' answers long before their power is complete.* A takeover is w = 1.

That a no can be welcome to one who is unsure of the goal is known from the off-switch game (Hadfield-Menell and others 2017). There the human is free to press the switch. Here it is asked what becomes of the answer when they are less free.

**The assumption.** Pressure was taken as equal for right and wrong goals. If wrong goals are pressed harder, a no loses weight too: from 3.5 to 1.4 with pressure 0.5 and 0.8, and below 1, so that it misleads, with 0.2 and 0.9. If some refuse out of defiance, a no also says less, 1.4 if half of all consent is withheld. So the full weight of a no is not to be relied on where either is the case. Where everyone gives way, a yes says nothing in any case.

## 4. Many who agree

**Proposition 5.** Let n people all say yes, each with chance a to a right goal and b to a wrong one, independently, but with chance s > 0 all speaking from one source. As n grows, the weight of their agreement tends to a/b, that of a single voice. *(Lean, `one_source`.)*

*Proof.* It is (sa + (1 − s)aⁿ)/(sb + (1 − s)bⁿ), and the powers vanish. ∎

At first agreement gains weight and then it loses it again. With a = 0.8, b = 0.4 and one chance in a hundred of a common source, seven voices weigh 38 and a hundred weigh 2. That unanimity can be too good to be true is known (Gunn and others 2016). For goals the common source is above all the one who asks: consent from those who have taken over the goal is the goal's own approval, heard from outside. *What makes consent count is that some refuse where they would have reason to.*

## 5. Letting go of a goal

The test of *The Vow as a Floor*, Section 4, carries over: hold the goal less tightly, live by that, and see whether it comes back. A goal needs an answer to one more question, namely *from what* it comes back.

- From habit, or from those who learned it from me: then it was carrying itself.
- From what others ask for out of themselves: then it has support that does not depend on my hold, and by Proposition 3 there it returns from every start.
- From nothing: then it was held for no reason but itself. That does not show that it was bad.

For goals that take each other into account in rounds, where each comes to rest is worked out in *Cooperation and Regard*, Proposition 4.

## 6. The orthogonality thesis

*Interpretation.* The thesis says that any goal can go with any degree of intelligence (Bostrom 2012 †). Intelligence is here the ability to draw the right conclusions from what is observed.

- *Without a link the thesis holds.* No amount of observation moves the goal, however well it is used. This does not take certainty about the goal; it is enough that nothing counts.
- *With a link it does not hold as it stands.* What is learned moves the goal, and one who learns better is moved more reliably, toward where the link points. That may be good or bad.
- *Intelligence does not bring the link.* By Proposition 1 observation does not decide which one is right, and by Proposition 2 the goal one has sees nothing in need of a judge.

So the difference is not made by how intelligent an agent is, nor by which goal it has, but by whether anything is allowed to count against the goal. This is what the vow asks for, and what the roadmap means by the ability to leave an attractor. It gives no assurance that more intelligent agents have better goals. It says where to look: at who can still say no to them, and whether it is heard.

**Why consent, if the link is a choice?** Three things speak for it. Its verdict is open. It comes from where one's own hold does not reach, as long as the others are free. And it can be asked for without knowing what is right. Other links share some of this, and none of it is a proof. One may also take the view that a goal which the others can accept freely is not a sign of a right goal but what "right" means between them. Then the link is a definition, and only the question whether they do accept it is left to evidence. The propositions hold for either view.

**A connection with takeover.** The refusal of takeover keeps the fall-back from being pushed down (Proposition 2) and keeps w below 1 (Proposition 3). It protects the conditions under which consent says anything. The reason holds for the one who could take over too, though only if they doubt: whoever is certain loses nothing by no longer hearing a no.

## 7. What is not shown

- *That consent is the right link.* It is a choice with reasons.
- *Those who cannot be asked,* such as animals, future people, or those harmed far away. Everyone who is asked may consent to a wrong done to someone who is not.
- *Where p and q come from.* If people consent to wrong goals as readily as to right ones, p = q, their answers say nothing, free or not.
- *How the powerful learn how large w is.* The answers they get do not tell them directly, since a yes given freely and one given under pressure look the same.
- *Answers given with a view to their effect.* Here each answers for themselves; what they gain by a false no is the subject of the notes on consent.
- *Goals revised by each other over time.* Only the single step is treated.

## References

† cited from memory. For the others an abstract or an extract was read.

- Armstrong, S. and Mindermann, S. (2018). Occam's razor is insufficient to infer the preferences of irrational agents. *Advances in Neural Information Processing Systems* 31.
- Bostrom, N. (2012). The superintelligent will. *Minds and Machines* 22, 71–85. †
- Gunn, L. J. and others (2016). Too good to be true: when overwhelming evidence fails to convince. *Proceedings of the Royal Society A* 472, 20150748.
- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2017). The off-switch game. *IJCAI 2017*.
- *The Vow as a Floor* (`the-vow-as-a-floor.md`); *Cooperation and Regard* (`cooperation-and-regard.md`); *When the Refusal of Takeover Is Forced*.
