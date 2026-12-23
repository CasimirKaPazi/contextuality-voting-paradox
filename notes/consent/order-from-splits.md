# Order from Splits

*Working note for the first question of key question 8f of the alignment roadmap, continuing [Agreement and Width](agreement-and-width.md), called the width note below. A group with loose positions agrees on one point, and it splits as the positions get tighter. Can an order of constraints be read from the order of the splits? The propositions are proved here and checked in Lean (`lean/Consent/OrderFromSplits.lean`). The statements marked as computed come from `scripts/core/order_from_splits.py`. Section 6 is interpretation. Proposition 1 is known in linguistics in substance; the others were not searched for beyond the width note.*

## 1. Setting

Each of several questions has two positions, at a distance D_k that says how much the question matters. The questions are independent axes, so a participant is a list of answers, and the outcome is a point in the space of all questions. All hold their positions with the same width s, and the utility is exp(−‖x − p‖² / (2s²)), as in the width note. The *zero lottery* maximises the product of the expected utilities, and the *endowment lottery* the product of the gains over the random ballot, which everyone can fall back on.

Compare two outcomes that answer every question. For a participant the squared distance to an outcome is the sum of D_k² over the questions that it answers against them. So each question is a constraint that can be broken, with the *weight* D_k². This is the form of harmonic grammar, the relative of optimality theory in which constraints have weights in place of an order.

## 2. When weights are an order

In an order, one break of a higher constraint is worse than breaking all lower ones together. With weights the lower ones may gang up.

**Proposition 1.** Comparing outcomes by the sum of the weights broken is the same as comparing them in order, for all pairs of outcomes, exactly when each weight exceeds the sum of all later ones. It is enough that each weight is at most half the one before. *(Lean, `strict_iff`, `strict_of_half`. Known in substance; see Pater 2009.)*

*Proof.* If it fails for some k, breaking k alone is no worse than breaking all later ones. If it holds, the first question on which two outcomes differ outweighs all that follow. ∎

## 3. Each question splits by itself

**Proposition 2.** If every combination of answers is held by the same number of participants, or the shares multiply, then the product of zero lotteries for the single questions is a zero lottery for all of them together. *(Lean, `product_best`, for two questions with any numbers of participants on each position, and so for any number of questions.)*

*Proof.* A lottery is optimal exactly when the mean of u_j(x) / E u_j is at most 1 at every outcome x (width note, Proposition 2). For independent questions this mean is a product with one factor for each question. ∎

So a question splits at its own width, whatever the others do.

**Proposition 3.** Let a question be evenly divided, with positions at ±a, a = D/2. Down to the width s = a the group agrees on the middle. Below it, the even lottery over ±a·t is a zero lottery, where t is the positive solution of t = tanh(a² t / s²). As s shrinks t grows, and what the lottery at a wider width tells about who was drawn is what the one at a sharper width tells, passed through a channel. *(Lean, `even_best`, `zero_not_best`, `split_exists`, `sharper`, `forgets`.)*

*Proof.* The sum of the utilities at x is proportional to cosh(kx) exp(−kx²/2) in units of a, with k = a²/s². Its slope has the sign of tanh(kx) − x. Since tanh(y)/y falls, this is positive before the solution and negative after it, so the sum is greatest at ±t, which is the condition for an optimum. The outcome lies on the side of the drawn participant with probability (1 + t)/2, and such a channel with a smaller t is one with a larger t followed by a third. ∎

**So for evenly divided questions the widths of the splits are s_k = D_k/2, and they show the weights and not only their order.** The most important question splits first. By Proposition 1 the constraints are strictly ordered exactly when each s_k² exceeds the sum of the later ones, for which it is enough that every split comes at no more than 0.71 of the width of the one before. Splits that lie close together are a sign that smaller constraints can gang up.

At a width between two splits the group does what constraints in an order do. The outcome takes a side on the questions that have split, the more firmly the longer ago they did, and gives way to the middle on all others.

**The floor.** With the endowment as floor the product of Proposition 2 is lost in general. But where the participants can be exchanged for each other, nothing changes:

**Proposition 4.** Let the positions be such that any participant can be carried into any other by a symmetry of the whole group, as with evenly divided independent questions. Then the zero lottery that respects the symmetry is also an endowment lottery. *(Lean, `floor_same`, with the averaging over the symmetries as assumption.)*

*Proof.* Averaging a lottery over the symmetries gives everybody the mean of the utilities. So no lottery has a higher mean than the common value v of the symmetric optimum. All have the same endowment e, and a product of gains is at most its value when all gain the mean. ∎

## 4. Uneven division

Let a share p of the group be on one side. Then the split comes at

  s = D · √( (1 − 2p) / (2 ln((1 − p)/p)) ),

by Proposition 3 of the width note and the known variance proxy of a yes-or-no variable (Kearns and Saul 1998 †; Marchal and Arbel 2017). For D = 1:

| on one side | 1 of 2 | 1 of 3 | 1 of 6 | 1 of 10 | 1 of 100 | 1 of 1000 |
|---|---|---|---|---|---|---|
| zero lottery | 0.500 | 0.490 | 0.455 | 0.427 | 0.327 | 0.269 |
| endowment lottery *(computed)* | 0.495 | 0.490 | 0.470 | 0.450 | | |

*(The second row is found on a grid of widths with step 0.005.)*

- **The splits show weight and division together.** A question at distance 1 on which one of six dissents splits at 0.455, and an evenly divided one at distance 0.95 at 0.475. The less important question splits first. *(Computed in both lotteries. With the floor the two are too close to tell apart on the grid.)* So the order of the splits alone can be wrong about the order of the weights.
- **It can be corrected from inside the picture.** Once a question has split, the two camps show their shares and their distance, and the weight can be read from these.
- **A lone voice is delayed and not lost.** One in a thousand splits off at a little more than half the width at which an evenly divided group does. With the floor it comes earlier than without in the cases with few on one side.
- **What nobody disputes never splits.** For p = 0 the width is 0, however important the question is.

## 5. Questions that hang together

If the answers to two questions always go together, they are one axis, with distance √(D₁² + D₂²). Two questions at distance 0.8 that go together split before a single one at distance 1, at widths 0.57 and 0.5. This is ganging up on the side of the group: what splits first is a bundle, which need not have a name beforehand.

So what the splits show are the lines along which the group is divided. That these are the constraints that anyone would name holds for independent questions only.

## 6. Reading

*(Interpretation.)*

- *The answer.* An order of constraints can be read from a group that sharpens, with two conditions: the questions have to be independent, and the sizes of the camps have to be read along with the widths. The gaps between the splits say whether it is an order or only a set of weights.
- *An order nobody wrote down.* The levels are not put in. They show as positions get tighter, and it is not known beforehand which will come first or where one ends. This is a picture for how a hierarchy can exist without a legislator. It is not a way to measure one from outside: widths and distances are felt by those who have them, and asked for them, one may gain by misstating (width note, Section 4).
- *The highest is silent.* What all share does not appear among the splits at all. This fits that the highest constraints speak rarely (*Rules and Exceptions*, Section 4). It also has a danger. A group cannot tell from its own disagreements what it takes for granted, whether this is its deepest agreement or a shared delusion. That shows when somebody comes in who does not share it, and so in a wider group.
- *Splits and the nesting of groups.* After the first split each camp is a group of its own that shares the answer to the first question. Read upwards, from sharp to wide, the camps join, and what is given up on the way is first what matters least. This is the nesting of groups in *Rules and Exceptions*. Whether two camps have the same order below the split is open as soon as the questions are not independent.
- *Widening only forgets here.* For evenly divided independent questions, going back to a wider level takes nothing back that was agreed; it says less. For majorities let in from the strongest down this was not so (*Widening the Majority Cycle*, Section 6).

## 7. What is not shown

- *Constraints in one person.* The weights here are those of a group whose members differ in their answers and agree in how much each question matters. Members who weigh the questions differently, which is the case that linguistics has for different languages, are not treated.
- *Dependent questions beyond the bundle of Section 5,* and with them different orders in different camps.
- *The chain of forgetting for uneven division.*
- *The endowment lottery for uneven division* is only computed, for one question and for one pair of two.
- *Uniqueness.* The propositions give an optimal lottery. That there is no other is not shown.
- *How widths change in talking.*

## References

Only abstracts or extracts were read. † = cited from memory.

- Kearns, M. and Saul, L. (1998). Large deviation methods for approximate probabilistic inference. *Proceedings of UAI*, 311–319. †
- Marchal, O. and Arbel, J. (2017). On the sub-Gaussianity of the Beta and Dirichlet distributions. *Electronic Communications in Probability* 22, 54. arXiv:1705.00048.
- Pater, J. (2009). Weighted constraints in generative linguistics. *Cognitive Science* 33, 999–1035. (The manuscript at the Rutgers Optimality Archive.)
- *Agreement and Width* (`agreement-and-width.md`); *Rules and Exceptions* (`../alignment/rules-and-exceptions.md`); *Calling the Wider Group* (`../alignment/calling-the-wider-group.md`); *Widening the Majority Cycle* (`../loops/widening-the-majority-cycle.md`).
