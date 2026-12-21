# A Map inside the Map

*Working note for the bridge of that name in the roadmap and for key question 8b of the alignment roadmap. A model of the world is part of the world it models, so it contains a model of itself, and following this inwards leads to a resting point. Two questions: how many such points are there and which is reached, and are "inconsistent" and "incomplete" one point met in two places? The propositions are proved here and checked in Lean (`lean/Loops/MapInsideMap.lean`) unless marked, and computed (`scripts/topology/map_inside_map.py`). The mathematics is elementary or known; the use for a model of oneself is a reading.*

## 1. Two kinds of self-containment

A map of a country, spread out on the ground of that country, contains a picture of itself, which contains a picture of itself, and so on. The pictures shrink to one point, the one that lies on what it depicts. Here the country does not care about the map.

A model of oneself is different: what it models reacts to it. Let x be the model and F(x) what comes about when x is held. A model that is right about its own effect is a *resting point*, F(x) = x. This is the setting of public predictions that change what they predict (Grunberg and Modigliani 1954; Simon 1954 †), where Brouwer's theorem gives at least one correct prediction, and of performative prediction (Perdomo et al. 2020), where a reaction that is weak enough gives exactly one.

So the shape of the space gives existence, and what decides the number is the reaction. It need not be weak. It only must not confirm.

## 2. How many resting points

Let models be points of a Euclidean space, or of a closed convex part of one that F maps into itself. Change the model from y to x. The *degree to which the change is confirmed* is the part of F(x) − F(y) that points along x − y, as a multiple of x − y: ⟨F(x) − F(y), x − y⟩ / |x − y|². At 1 the change is confirmed in full, at 0 not at all, and below 0 it is answered by a change against it.

**Proposition 1.** Between two resting points the change is confirmed in full. So if no change is, there is at most one. *(Lean, `two_confirm`, `at_most_one`.)*

*Proof.* If F(x) = x and F(y) = y, then F(x) − F(y) = x − y. ∎

**Proposition 2.** Let every change be confirmed to a degree of at most c < 1, and let F change by at most L times the change of the model, with L of any size. Then there is exactly one resting point. Steps x ↦ (1 − d)x + dF(x) reach it from every start if 0 < d ≤ 1 and d(1 − 2c + L²) < 2(1 − c). *(Lean for the whole space, `cautious_reaches`. For a closed convex part the proof is the same.)*

*Proof.* The square of the factor by which a step changes distances is at most (1 − d)² + 2d(1 − d)c + d²L², which is below 1 under the condition. Banach's theorem gives one resting point of the step, and it is one of F. ∎

So the answer to "Banach or Brouwer" is: the count of the first and the generality of the second go together as long as changes are not confirmed in full. *(Known in other words: I − F is strongly monotone †.)* A reaction against the model, however strong, never makes a second resting point. What it does is make the direct way there fail: replacing x by F(x) again and again overshoots more each time, and small steps are needed. In 300 random reactions in four dimensions, most of them strong, direct replacement reached the point in none and small steps in all.

**On a line** the count of *Where the Fixed Point Goes*, Proposition 12, reads as follows. Let F map an interval continuously into itself and have finitely many resting points, each with a slope other than 1. Those at which changes are confirmed less than in full exceed those at which they are confirmed more than in full by exactly one. Small steps reach the first kind only; the second kind are the borders between them. *(By hand from that proposition; computed for 400 reactions with up to five resting points.)*

| Slope of F at the resting point | Direct replacement | Small steps |
|---|---|---|
| below −1 | runs away, back and forth | reach it |
| between −1 and 1 | reaches it | reach it |
| exactly 1 | undecided | undecided |
| above 1 | runs away to one side | run away to one side |

## 3. How much must not depend on the model

Let a share ε of what comes about be given by a *ground* g that does not depend on the model: F_g(x) = εg + (1 − ε)F(x).

**Proposition 3.** Let every change be confirmed under F to a degree of at most c.
1. If (1 − ε)c < 1, there is at most one resting point for every ground. For c > 1 this means ε > 1 − 1/c. *(Lean, `grounded_one`.)*
2. It then moves with the ground by at most the factor ε/(1 − (1 − ε)c). *(Lean, `ground_moves`.)*
3. For ε ≤ 1 − 1/c there can be three. *(Lean, `clip_three`: F(x) = cx cut off at −1 and 1, with ground 0.)*

*Proof.* Under F_g a change is confirmed to a degree of at most (1 − ε)c. For the second, multiply x − y = ε(g − g′) + (1 − ε)(F(x) − F(y)) by x − y. ∎

Theorem 10 of *Runs, Models and Grounds of a Loop* is the case of channels. A channel never enlarges a difference of lotteries, in the sum of absolute differences, so there every ε > 0 is enough. Where the reaction confirms more than in full, a little ground is not enough, and the amount needed is the share 1 − 1/c.

The ground need not be information from outside. It only must not depend on the model, and "I do not know" is a ground in this sense (*The Vow as a Floor*, `../alignment/the-vow-as-a-floor.md`, Section 3).

**What fades and what stays.** In the picture of a camera pointed at its own screen, the image is εg + (1 − ε)F(x), with g the light from elsewhere. Without such light and with an amplification below 1 the screen goes blank. With it the screen shows the sum of all echoes of g. So following the recursion lets go of the start, always, if there is one resting point. It does not let go of the ground. For a pure mirror, F(x) = x, the resting point is the ground itself for every ε > 0, and with ε = 0 everything rests. If c is near 1/(1 − ε), a small change of the ground moves the result far.

## 4. Certainty about one claim

Write the certainty in a claim as log-odds θ, so that "not" is θ ↦ −θ, and independent evidence of strength s is θ ↦ θ + s. Add one point at infinity, at which "certainly true" and "certainly false" coincide.

**Proposition 4.** "Not" leaves two points in place, 0 and infinity. Evidence of any strength s ≠ 0 leaves only infinity. *(Lean, `not_rests`, `evidence_rests`.)*

In the count of *Where the Fixed Point Goes*, Section 2: the line with its two ends is a closed interval, with total 1, and "not" has it at 0. Gluing the ends gives a circle. "Not" is a reflection of it, with total 2 †, so the second point is forced by the gluing. Evidence turns no part of the circle over, its total is 0, and infinity carries nothing.

**Do 0 and infinity match "an outside" and "a hole"?** No, and the reason is short. A hole is a value that "not" leaves in place (*Agreement between Views*, Section 2), and both are. They are one kind of point in two places of the table in *Where the Fixed Point Goes*, Section 3: 0 lies in the jump between the two values, infinity where the line is not compact. What tells them apart is the second motion. From 0 any evidence leads away, so it is open to an outside. From infinity none does. So being incomplete and being inconsistent are alike under "not" and opposite under learning.

**Do they match "neither" and "both"?** As far as the two motions go, yes. In Belnap's logic "not" leaves "neither" and "both" in place, and being told more leaves only "both". But infinity is not "both". It is "true" and "false" with the sign forgotten, which one side alone can reach. To see "both", the evidence for and against have to be kept apart.

**Proposition 5.** Let a be the evidence for the claim and b the evidence against, so θ = a − b. "Neither" is a = b = 0, and "both" is a = b = ∞. As a and b grow without bound, θ can stay at any value whatever. *(Lean, `conflict_any`.)*

So "both" has no place on the line. It is the one corner of the square of (a, b) at which the difference is not defined. All finite conflicts of equal strength lie at θ = 0, together with knowing nothing, and whoever only adds up log-odds will treat them alike from then on.

## 5. The third answer

Conflict and ignorance come apart if there is a third answer, "neither of the two fits". Let the weights before any evidence be u for yes, v for no and n for the third, with u + v + n = 1. Let evidence a speak against "no" and b against "yes", each measured relative to the third answer.

**Proposition 6.** Let a = b.
1. The odds between yes and no stay as they were. *(Lean, `odds_kept`.)*
2. The odds of the third answer grow by the factor eᵃ. So its weight goes to 1, however small n > 0 was. *(Lean, `outside_weight`, `outside_grows`.)*
3. If n = 0, it stays 0. *(Lean, `outside_none`.)*

*Proof.* The weights are in the proportions u e^(−b) : v e^(−a) : n. ∎

With n = 0.01, evidence of strength 3 on both sides gives the third answer 0.17, and of strength 8 gives 0.97, while θ stays 0.

In the triangle of the three weights, "not" exchanges yes and no and leaves exactly the points in place that are even between them *(Lean, `not_rests_three`)*. These form a segment, from even chances to the certain third answer. "Neither" starts at the first end and "both" leads to the second. So they are two ends of one line of resting points, and the coordinate along it is the strength of the conflict. This is the form in which "one point in two places" holds. Without room for a third answer the segment shrinks to its first end, and at a = b = ∞ the rule of Bayes gives 0/0.

The third answer is the hypothesis that all those considered are wrong, the *catch-all* of Shimony (1970), taken up by Wenmackers and Romeijn (2016). It is also the point "undefined" of *Where the Fixed Point Goes*, Section 5a, with a weight. Told that both answers are excluded, a view without it breaks, and a view with it learns that the question was not well put.

## 6. Reading

*Interpretation.* Three things follow for a participant that models itself, a person or an AI system.

- **Being stuck has a condition.** Several self-models that each confirm themselves exist only where a change of the model is confirmed in full or more. What is reached then depends on the start, and nothing in the result shows it: each of the points is right about itself. An agent that finds its goal confirmed by what it does has learnt that it is at a resting point, and not that there is no other.
- **The way out is a share that does not depend on the model, and it has a size.** Below 1 − 1/c the start can still decide; above it, it cannot. The share can be a loosening of one's own hold, toward not knowing, or it can come from others. What decides then is the ground, so it matters which it is. Letting others in for this reason does not assume that they know better.
- **Room for "neither" is what separates doubt from openness.** Even chances and an open answer look the same as long as one only weighs the two sides (*How Much Has to Be Let Go*). The difference is the weight kept for an answer that is not on the list. It can be arbitrarily small, and it cannot be none.

## 7. What is not shown

- That an agent's model of itself is a point of a Euclidean space, or that its reaction has a degree c that could be measured.
- Reactions with jumps, where the resting point may lie in the jump (*Where the Fixed Point Goes*, Section 3b).
- Self-reference in logic. There uniqueness comes from Löb's theorem and not from a distance (Section 6 there), and "inconsistent" means that everything can be proved. That such a system is where no further evidence changes anything agrees with Proposition 4, but this is a likeness and not a translation.
- Where the third answer leads: which new question replaces the old one.

## References

† cited from memory. For the others only an abstract or an extract was read.

- Belnap, N. D. (1977). A useful four-valued logic. In *Modern Uses of Multiple-Valued Logic*, Reidel, 5–37. †
- Grunberg, E. and Modigliani, F. (1954). The predictability of social events. *Journal of Political Economy* 62, 465–478.
- Perdomo, J. C., Zrnic, T., Mendler-Dünner, C. and Hardt, M. (2020). Performative prediction. arXiv:2002.06673.
- Shimony, A. (1970). Scientific inference. In *The Nature and Function of Scientific Theories*, University of Pittsburgh Press, 79–172. † (Through accounts of the catch-all.)
- Simon, H. A. (1954). Bandwagon and underdog effects and the possibility of election predictions. *Public Opinion Quarterly* 18, 245–253. †
- Wenmackers, S. and Romeijn, J.-W. (2016). New theory about old evidence: a framework for open-minded Bayesianism. *Synthese* 193, 1225–1250.
- *Where the Fixed Point Goes*; *Agreement between Views*; *Runs, Models and Grounds of a Loop* (this folder); *How Much Has to Be Let Go* (`../alignment/how-much-to-let-go.md`).
