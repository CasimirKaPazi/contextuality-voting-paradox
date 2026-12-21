# Ties of Three

*Working note, part of [Strategic Information](README.md). The notes of this folder let voters weigh ties of two candidates and take ties of three as rare. In the model of uncounted marks (Laslier 2009) that is wrong for a candidate behind two others: it comes into play only when both fall to its level, and then, most of the time, all three are level. This note asks what a voter does who counts such ties. The answer is simple. She compares the candidate with a weighted mean of those ahead of it (Proposition 1), and if marks are rarely lost, with their plain mean: with the lottery that the tie would be without her (Corollary 2). So the tie of three is a lottery of three, and it enters as the thing to be compared with. When the second is not expected to reach the level of the third, the leader takes all the weight and the rule is the leader rule (Proposition 1b). From this follow a sharp bound on what a leader can lose (Proposition 3), a rule for which majority cycles come to rest and which keep turning (Proposition 4), and electorates in which a Condorcet winner cannot be held (Proposition 5). Propositions 3 to 5 are checked in Lean (`lean/Strategy/TiesOfThree.lean`), with the gain from joining a tie; the limit in Proposition 1 and its other side, Proposition 1b, are proved here, checked in Lean and agree with exact counting; the rest is computed in `scripts/strategy/ties_of_three.py`.*

## 1. Joining a tie

Let some candidates be tied on top, and let the winner be drawn among them. A voter who approves one or more of them leaves the lottery among those she approves. If she approves k tied candidates with mean utility ū, and x is tied with them as well, then approving x too changes her utility by (u_x − ū)/(k + 1). *(Proved, Lean: `join_tie`.)* So in a tie of many a candidate is measured by a mean and not by a single rival, and the value of a ballot is not a sum over pairs. This is what a model with ties of two leaves out.

## 2. The cut for a candidate behind two others

**The model.** Each mark is lost with a small probability ε, independently, and none is added. The poll has the tallies T₁ > T₂ > T₃, in shares of a large electorate. The race between 1 and 2 decides the voter's ballot on those two: she approves the one she prefers, and not the other (*The Common Rationale*, Section 3). Should she approve 3 as well?

Candidate 3 matters only if 1 and 2 fall to its level. Near a level t below T_y, a fall by one vote more is less likely by the factor

  ρ_y = P(y has t − 1) / P(y has t) = tε / ((T_y − t)(1 − ε)),

so seen from the level, 1 and 2 lie below it at geometric distances. The level itself is the one at which the meeting of all three is likeliest, ρ₁ρ₂ρ₃ = 1. It is a little below T₃, and ρ₁ < ρ₂ there. The following assumes ρ₂ < 1, which says that 2 has to fall as well; the other case is Proposition 1b.

**Proposition 1 (the cut).** In the limit of large electorates the voter approves 3 exactly when u₃ is above a weighted mean of u₁ and u₂, with weights in the proportion

  w₁ = 1/6 + ρ₁ρ₂/3 + ρ₂(1 + ρ₁ρ₂) / (2(1 − ρ₂)),  w₂ = 1/6 + ρ₁ρ₂/3 + ρ₁(1 + ρ₁ρ₂) / (2(1 − ρ₁)),

whichever of the two she approves. The leader has at least the weight of the second. *(The formula is derived here from the geometric law near the level, and the limit is shown after it. Checked in Lean: the sums, the cut and the order of the weights (`cut_sum`, `cut_iff` in `lean/Strategy/TiesOfThreeCut.lean`, `leader_weight_half`), and the limit from the binomial tallies (`cut_limit`, `approves`, `rejects` in `lean/Strategy/TiesOfThreeLimit.lean`).)*

*Derivation.* Fix the level of 3 without her vote at 0. The others have the levels j and g after her vote, with weights proportional to ρ^(−j) and ρ^(−g) with their own rates. Her vote lifts 3 from 0 to 1, so it matters only if neither j nor g is above 1. If both are at 1, it turns their tie into a tie of three, and she gains (2u₃ − u₁ − u₂)/6. If both are at 0, it turns a tie of three into a win of 3, and she gains (2u₃ − u₁ − u₂)/3. If only one of them is on top, at 1 or at 0, she gains half of u₃ minus its utility. Adding up the geometric series gives the weights. Her vote for 1 or 2 shifts the level of that one by one, which multiplies all weights by the same factor and drops out. ∎

*The limit.* Marks are lost independently, so the three tallies are independent and binomial. Let the candidates have about T₁ n, T₂ n and T₃ n marks before the loss. The expected gain is a sum over the level k of the third, and by the list of cases above each term is a product of three factors: the chance that 3 has k, the chance that one of the others has k or k + 1, and the chance that the last one has the same or is below. (1) A binomial law p satisfies p(i + 1) p(j) ≤ p(i) p(j + 1) for j ≤ i, so the factor from one level to the next falls as the level rises. Products, shifts and sums over all lower levels keep this property. (2) Where k/n is close to t, the factor of p_y is close to 1/ρ_y(t). Where ρ_y(t) < 1, the sum of p_y below k is close to ρ_y/(1 − ρ_y) times p_y(k): term by term it is a geometric series, and by (1) it is bounded by one. So it grows by the same factor as p_y. (3) Hence every one of the terms grows near t by the factor 1/(ρ₁ρ₂ρ₃)(t), which is above 1 below the level and below 1 above it. By (1) the sums then lie near the level, up to a part that tends to zero, and two such sums have the ratio that their terms have at the level. These ratios are those of the geometric law. ∎ The condition ρ₂ < 1 enters in (2). An estimate of the error is not given.

| marks lost | tallies (shares) | ρ₁, ρ₂ | weight of the leader, formula | exact, 1000 voters |
|---|---|---|---|---|
| 1 in 20 | 0.55, 0.45, 0.35 | 0.092, 0.183 | 0.562 | 0.562, 0.560 |
| 1 in 20 | 0.60, 0.55, 0.20 | 0.026, 0.030 | 0.503 | 0.503, 0.503 |
| 1 in 100 | 0.55, 0.45, 0.35 | 0.018, 0.035 | 0.513 | 0.513, 0.513 |
| 1 in 100 | 0.55, 0.45, 0.43 | 0.036, 0.217 | 0.621 | 0.620, 0.614 |
| 1 in 20 | 0.55, 0.45, 0.43 | 0.181, 0.941 | 0.965 | 0.902, 0.889 |

*(Computed. The two exact numbers are for voters who approve the leader and the second. They are counted with every tie and without the limit. In the last row the second hardly has to fall, ρ₂ is near 1, and the limit is slow.)*

**Proposition 1b (when the second need not fall).** Let ρ₂ > 1 at the level instead. Then in the limit of large electorates the leader has all the weight: the voter approves 3 if u₃ > u₁ and not if u₃ < u₁, whichever of the two first she approves. This is the leader rule. *(Proved here; checked in Lean, `high_approves_at` and `high_rejects_at` in `lean/Strategy/TiesOfThreeLimitHigh.lean`, for any marks of the voter, and against exact counting, below.)*

The condition says that the level of the three lies above (1 − ε)T₂, the tally that 2 is expected to keep, where ρ₂ = 1. So 2 is not in the race unless it is lucky, and the tie that counts is between 1 and 3 alone.

*Proof.* Let s be the level at which ρ₁ρ₃ = 1, the likeliest meeting of 1 and 3. At the level t of the three, ρ₁ρ₃ = 1/ρ₂ < 1, and every ρ grows with the level, so s lies above t and ρ₂(s) > 1 as well; and ρ₁(s) < 1, since ρ₁ < ρ₃ at every level. Write p_y for the law of the tally of y and C_y(k) for the chance that it is below k. By the list of cases in the derivation, the expected gain is a sum of three groups of terms, all with the factor p₃ at the level k of 3.

1. *1 on top, 2 below it*: p₁(k) C₂(k) and the same one level up, with the gain (u₃ − u₁)/2.
2. *2 on top, 1 below it*: the same with 1 and 2 exchanged, with the gain (u₃ − u₂)/2.
3. *Both on top*: p₁(k) p₂(k) and the same one level up, the ties of three.

Near s the factor of p₂ from one level to the next is 1/ρ₂ < 1, so p₂(k)/C₂(k) tends to zero there and the factor of C₂ tends to 1 (the geometric series of step (2) of the limit, now summed towards the peak). So the terms of group 1 grow near a level by the factor 1/(ρ₁ρ₃), which passes 1 at s, and by step (1) of the limit the group lies near s up to a small part. Groups 2 and 3 are small against it. In each of their terms write p₂(k) as C₂(k + 1) times z = p₂(k)/C₂(k + 1), which lies between 0 and 1 and tends to zero near s. What remains, p₃ times p₁ or C₁ times C₂ one level up, lies near s as well, since C₁ grows there by the factor 1/ρ₁ (ρ₁ being below 1) and C₂ by the factor 1; and its sum stays in a bounded ratio to that of group 1. So near s the factor z makes these terms small, and away from s there is only a small part of the sum. So the expected gain is (u₃ − u₁)/2 times the sum of group 1, up to a small part of that sum. The voter's own marks for 1 or 2 shift their tallies, which changes none of these factors in the limit. ∎ More exactly, the gain divided by the chance that 1 is level with 3 and 2 below them tends to (1 + 1/ρ₁(s))(u₃ − u₁)/2, the terms one level up being 1/ρ₁(s) times as many (`high_limit`).

The two cases join: as ρ₂ rises to 1 from below, the formula of Proposition 1 gives the leader a weight that tends to 1. At ρ₂ = 1 the meeting of the three happens at the expected tally of 2, and the ties of three are fewer than those of 1 and 3 alone by a factor of the order 1/√n; the weight of the leader still tends to 1, but slowly. That is argued here, not proved. Laslier (2009, Appendix A.2) shows that ties of three cannot be neglected when the level lies below the expected tally of the second; Proposition 1b is the other side, where they can.

| marks lost | tallies (shares) | ρ₂ at the level | exact, 500 voters | 2000 | 8000 |
|---|---|---|---|---|---|
| 1 in 20 | 0.55, 0.44, 0.43 | 1.43 | 0.970, 0.955 | 0.998, 0.997 | 1.000, 1.000 |
| 1 in 20 | 0.60, 0.445, 0.44 | 2.02 | 0.997, 0.994 | 1.000, 1.000 | 1.000, 1.000 |
| 1 in 20 | 0.55, 0.448, 0.43 | 1.00 | 0.900, 0.877 | 0.939, 0.933 | 0.968, 0.966 |

*(Computed, weight of the leader, as in the table above.)*

**Corollary 2 (the rule of the mean).** If marks are lost rarely, so that all ρ are small, the cut for a candidate is the plain mean of all candidates ahead of it in the poll: *approve whoever is better than the lottery with equal chances among those ahead.* *(Argued here for any number of candidates; computed for a fourth candidate: weights 0.346, 0.337, 0.318 at ε = 1/20 and 0.334, 0.333, 0.333 at ε = 1/1000.)*

*Argument.* Every candidate ahead is the more likely the higher it is, by the large factor 1/ρ. The candidate x still matters if they are at most one vote above it after the voter's marks. So the likeliest case by far is that all of them are level one vote above x. Then her vote lets x join that tie, among those whom she approves and those whom she does not alike, and by Section 1 the gain has the sign of u_x less their mean. ∎

**Between two rules.** With ρ₂ near 1 and ρ₁ small the weight of the leader goes to 1, and the rule is the leader rule: compare with the leader alone. That is the case of a second candidate who is level with the third. With both ρ small it is the rule of the mean. So the model does not need an assumption on which tie is likeliest: the tallies say it. In votes, ρ is about e^(−gap/variance), where the gap is from the candidate to the level and the variance is that of its tally. So ties of three matter when the gap is at least of the order of the *variance* of the tallies, as with independent mistakes in a large electorate. They do not matter when the uncertainty is wide and smooth, as with polls that miss by some per cent.

Two earlier observations fall into place. In Laslier's model the ties of a third candidate with the leader and with the second stay of the same order (*The Common Rationale*, Section 3), and the ties of three are not smaller but larger than both, by about 1/ρ. And the electorate of *What a Leader Can Lose under Approval*, Section 5, where exact play was not misled: the voters there value s₂ at 0.05, w at 0.3 and b at 0. Against b alone s₂ is approved, against the mean 0.15 of the two it is not.

## 3. What a leader can lose

**Proposition 3.** Let nobody approve both of the two first, a and r. Let every voter who does not approve b value it at most at a weighted mean of the candidates ahead, in which a has the weight κ. If b has at most the tallies of a and r, then a loses at most 1 − κ/2 per voter against b. *(Proved here, checked in Lean.)*

*Proof.* At most half of the voters approve b, since a and r share the voters between them. An approver of b loses at most 1 by a. A voter who does not approve b has u_b ≤ κu_a + 1 − κ, and loses at most 1 − κ. ∎

This is Proposition 6 of *What a Leader Can Lose under Approval* without the voters who are nearly indifferent between the two first: in a race of two there is no reason to approve both. Under the rule of the mean κ is at least 1/(m − 1), so the leader of a resting poll loses at most 1 − 1/(2(m − 1)): 3/4 for three candidates, 5/6 for four.

**The bound is sharp under the rule of the mean.** Let one half of the voters value b at 1, a at a small h and the others at 0. Let the other half value a at 0, all others but b at 1, and b just below (m − 2)/(m − 1). With the order a, r, …, b the first half approves a and b, and the second half everybody but a and b. All tallies are one half, and small groups of voters put them into this order. The loss is near 1/2 + (m − 2)/(2(m − 1)), the bound. *(Proved here; checked in Lean for every number of candidates, with the small groups and no two tallies equal, `mean_sharp`; with separated tallies computed for three to seven candidates.)* Nearly everybody prefers b to the leader. The second half leaves b out for the sake of r, because a vote for b is, in the tie that counts, also a vote against r. This is the dilemma of two allied candidates under approval voting known as the Burr dilemma (Nagel 2007†).

**Under exact replies** the same happens with the weights of Proposition 1. For 1000 voters with every tie counted *(computed)*:

| marks lost | poll at rest (a, r, b) | loss | b beats a, r by |
|---|---|---|---|
| 1 in 20 | 520, 480, 400 | 0.458 | 760, 40 |
| 1 in 100 | 520, 480, 440 | 0.518 | 840, 40 |
| 1 in 1000 | 520, 480, 460 | 0.596 | 880, 40 |

In each b is the Condorcet winner, so the maximal lottery loses nothing. No voter here is near indifference. So ties of three protect in one electorate (Section 2) and do harm in another.

## 4. Cycles that rest and cycles that turn

Three camps rank abc, bca and cab, with weights α, β and γ, each below one half. So a beats b, b beats c and c beats a. Under the leader rule no poll rests: the third candidate is the one who beats the leader, it is approved by the majority that prefers it, and it takes the lead.

Under the rule of the mean the third candidate needs more. Let q be the share of the camp bca for which c, its middle candidate, is better than the mean of a and b, and let p and s be the same shares of the camps abc and cab.

**Proposition 4.** The poll with leader a, second b and third c rests exactly when γ < β(1 − q). The poll (b, c, a) rests exactly when α < γ(1 − s), and (c, a, b) when β < α(1 − p). No other order rests.

1. If no middle candidate reaches the cut, at least one poll rests, unless all camps are equal. At most two polls rest in any case.
2. If all middle candidates reach it, no poll rests.

*(Proved here; checked in Lean, `lean/Strategy/TiesOfThree.lean`, with the tallies derived from the voters' replies (`cycle_tallies`, `cycle_rest_iff`), "no other order" (`cycle_rest_only`) and "at most two" (`cycle_rest_two`). The last holds for any shares, without the condition of item 1, where it stood before.)*

*Proof.* The leader must beat the second, so there are three orders. In the first, a has α + γ, b has β, and c has its own camp γ and the share q of the camp bca. The order is reproduced if c stays below b. (1) The conditions are γ < β, α < γ and β < α. If none holds, β ≤ γ ≤ α ≤ β, and all are equal; all three together are impossible. (2) The conditions say that a camp is negative. ∎

So the cycle is broken by intensities. If the middle candidates are little liked, the third cannot use its majority against the leader: its votes would come from voters who then give up their own favourite. If they are well liked, the cycle turns. Exact replies to the latest poll show both, for camps of 176, 136 and 88 voters and ε = 1/20: with the middle candidate at 0.3 the poll 264, 136, 88 repeats itself, and with 0.7 the play runs through the three leaders in turn. *(Computed. Of random cycles with middle value 0.3, 236 have two resting polls and 251 one; with 0.7 none of 520 has any.)*

## 5. A Condorcet winner who is not held

Under the leader rule a Condorcet winner who leads a poll leads the next one as well. Under the rule of the mean this fails, since a voter can approve a third candidate z although she likes the leader better, if z beats the mean of the two first.

**Proposition 5.** Let there be four camps:

| share | c | z | r |
|---|---|---|---|
| 0.3 | 1 | 0.9 | 0 |
| 0.3 | 1 | 0 | 0.9 |
| 0.2 | 0 | 1 | 0.6 |
| 0.2 | 0 | 0.6 | 1 |

Then c beats z and r by 0.6 to 0.4, and under the rule of the mean no poll rests. *(Proved by the six cases, checked in Lean.)*

If c leads and z is second, r is better than their mean for 0.7 of the voters, and it passes both; the same with z and r exchanged. If c is third, 0.6 approve it, more than the second can have. So ties of three can make a cycle where the majorities have none. In exact replies to the latest poll, with 400 voters, z and r take the lead in turn and c, with its 240 votes, never leads again. If voters answer the average of all polls, c leads throughout: z and r then share the polls in which they are third, and neither passes c. *(Computed.)* The loss is small here, since z and r are liked nearly as much as c.

This limits Proposition 9 of *What a Leader Can Lose under Approval*, that a Condorcet winner who leads stays. It assumes that the others tie nearly only with the leader. Where ties of three count, it can fail for voters who answer the latest poll.

## 6. Reading

*Interpretation.* The maximal lottery treats a cycle of three as one lottery over the three. The voter of Corollary 2 does the same with a tie: she does not ask which two of the candidates ahead will tie, she takes their tie as one lottery with equal chances and asks whether the next candidate is better. For a cycle with equal margins the two lotteries are the same. But the lottery stands in another place. It is not where the play rests, it is what the voters measure against, as the maximal lottery was the voters' belief about ties in *Self-Confirming Polls as Fixed Points*, Section 6.

The rule of the mean has the honest approval ballot at one end: the cut at the mean of *all* candidates is the cut for a candidate behind everybody else. So the honest cut, the leader rule and the rule of the mean are one rule, "better than the lottery of those who would win without it", with different views of who would win.

## 7. What is not shown

- **The limit in Proposition 1.** An estimate of the error, there and in Proposition 1b; and a proof for the boundary ρ₂ = 1, where the weight of the leader is argued to tend to 1 and computed to do so slowly.
- **Other uncertainty.** With normal errors whose width is small against the gaps but large against one vote, ties of three have no weight of their own, though near ties of three do (*What a Leader Can Lose under Approval*, Section 3). Errors that go together between candidates, as with an unknown number of voters, are not treated.
- **Four and more candidates away from the limit.** The weights for a candidate behind three or more at given ρ are computed and not written as a formula.
- **Resting polls in general.** Proposition 4 covers cycles of three camps. Which electorates with three candidates and all six rankings have a resting poll under the cut of Proposition 1 is open, and so is the choice among several.
- **Play with memory.** For three candidates this is in [The Rule of the Mean with Memory](mean-with-memory.md); for more it is open.
- **Literature.** Two searches found no rule of this kind. Laslier (2009) states that ties of three are neglected by assumption and shows by an example that this does not follow from the model.

## For Lean

`lean/Strategy/TiesOfThree.lean`: `join_tie` (Section 1), `leader_weight_half` and `leader_weight_lt` (the weights of Proposition 1), `loss_mean` (Proposition 3), `cycle_rests`, `cycle_low`, `cycle_high` (Proposition 4; `cycle_rests` for the first of the three orders, the others being the same with the camps renamed), `no_rest` (Proposition 5); the tallies of Proposition 4 from the replies, with "no other order" and "at most two" (`cycle_tallies`, `cycle_rest_iff`, `cycle_rest_only`, `cycle_rest_two`, `cycle_rest_some`). `lean/Strategy/TiesOfThreeCut.lean`: the gain at each pair of levels and its sum, which gives the weights of Proposition 1 (`gain_eq`, `cut_sum`, `cut_sum_vote`, `cut_iff`), and the sharpness in Section 3 (`mean_sharp`). The small groups there are: for each k, voters who value the candidates in the places 2 to k + 1 at 1 and the others at 0, and a larger group for the leader alone. `lean/Strategy/TiesOfThreeLimit.lean`: the limit of large electorates in Proposition 1, from binomial tallies, for voters who have approved either of the two others or not (`cut_limit`, with `level_exists`). `lean/Strategy/TiesOfThreeLimitHigh.lean`: Proposition 1b, with the level s from the level of the three (`meet_exists`), the limit (`high_limit`) and the cut (`high_approves`, `high_rejects`, and `high_approves_at`, `high_rejects_at` with the hypothesis as stated).

## Computations

`scripts/strategy/ties_of_three.py`.

## References

Entries marked † are cited from memory or from the abstract.

- Laslier, J.-F. (2009). The leader rule: a model of strategic approval voting in a large electorate. *Journal of Theoretical Politics* 21(1), 113–136.
- Nagel, J. H. (2007). The Burr dilemma in approval voting. *Journal of Politics* 69(1), 43–58. †
- *The Common Rationale*; *Self-Confirming Polls as Fixed Points*; *What a Leader Can Lose under Approval*; *The Leader Rule with Memory as Fictitious Play* (working notes, this repository).
