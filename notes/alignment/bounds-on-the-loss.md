# Bounds on the Loss from Rankings

*Working note. The first key question of the roadmap asks for a bound on the utility that strategic play loses which does not come from a search. So far every figure was a search result: the maximal lottery loses up to 0.23 per voter in the electorates found (*Strategy and the Maximal Lottery*, Section 6), and the variants of the leader rule up to 0.24 where the maximal lottery loses nothing (*The Leader Rule without Its Assumptions*, Section 4). This note proves bounds, first for outcomes that depend on rankings alone. The worst loss of a lottery over all utilities that fit given rankings is an exact quantity, the defeat share (Lemma 1). For every maximal lottery it is at most one half, and the half is reached (Proposition 2). The base play of the leader rule therefore loses at most half in the limit, and for three candidates at most half plus a term of order 1/√t (Corollary 3). Without memory the play loses up to the whole scale, by a family of electorates in which the maximal lottery loses nothing (Proposition 4). The same holds with a memory of the last W polls, for every W (Proposition 5), so that between the whole past and any fixed part of it the guarantee falls from one half to none. For approval voters who weigh intensities and reply to beliefs about ties, the loss of the leading candidate against the best is bounded by how likely these two are to tie (Propositions 6 and 7); at a self-confirming poll with three candidates and errors of one shape it is at most three quarters, and at most one half unless the best candidate comes last (Corollary 8). With m candidates it is at most 1 − 1/(m − 1)², and a family loses nearly 1 − 1/(m − 1), led by a candidate to whom everybody prefers another, in a tie of all candidates (Propositions 9 and 10); in the exact play that family is corrected as soon as the tie is broken by more than the noise. With separated tallies the loss is at most 1 − κ/2, with κ the share of the best candidate's ties that are with the leader, unless many voters are nearly indifferent between the two first (Proposition 11); if they are, a Condorcet winner can come last in a poll that confirms itself, also in the exact play, and the loss is nearly 1 − 1/m (Proposition 12). With added candidates whom nobody values the honest poll itself is such a poll (Proposition 13), while a poll led by a Condorcet winner stays with it (Proposition 14). Honest scores on a fine scale are a better first poll than honest approvals, without a guarantee for voters who weigh ties of two alone (Section 4f). Lemma 1, Proposition 2 and Proposition 4 are proved here and checked by `scripts/strategy/loss_bounds.py`; Corollary 3 is proved from them and from* The Leader Rule with Memory as Fictitious Play*, Proposition 6; Section 5 is interpretation. Proposition 2, the upper half of Lemma 1, Corollary 3 in rounds and Proposition 4 are checked in Lean (`lean/Alignment/LossBounds.lean`). Proposition 5 is proved here and checked in whole numbers by `scripts/strategy/window_memory.py`; it is not yet in Lean. Propositions 6 and 7 are proved here and checked in Lean (`lean/Alignment/ApprovalLoss.lean`), and computed with Corollary 8 in `scripts/information/approval_loss_bounds.py`. Propositions 9 to 14 are proved here, checked in Lean in the same file, and computed in `scripts/strategy/two_camps.py`, `scripts/strategy/separated_tallies.py` and `scripts/strategy/honest_start.py`.*

## 1. The measure

There are n voters with utilities between 0 and 1 for the candidates. The *loss* of a lottery p is the utility per voter of the candidate with the largest total less the expected utility per voter under p, as in the earlier notes. For candidates b and x, s(b ≻ x) is the share of voters who strictly prefer b to x, with s(b ≻ b) = 0. The *defeat share* of p is

  D(p) = max_b Σ_x p_x s(b ≻ x),

the largest expected share of voters who prefer some fixed candidate b to the candidate drawn from p.

## 2. The worst case given rankings

**Lemma 1.** For given rankings, ties allowed, and a lottery p, the loss of p is at most D(p) for all utilities between 0 and 1 that fit the rankings, and it comes arbitrarily close to D(p) for some of them. *(Proved here; checked on 3000 random profiles and lotteries: the loss never exceeds D(p), and the utilities of the proof come within 10⁻⁸ of it.)*

*Proof.* Let b have the largest total. A voter's utility for b less her utility for x is at most 1 if she prefers b to x and at most 0 otherwise. Averaged over voters and over x drawn from p, the loss is at most Σ_x p_x s(b ≻ x) ≤ D(p). For the other direction let b attain D(p), and give each voter utilities just below 1 to the candidates she ranks at least as high as b and just above 0 to the others, in the order of her ranking. The loss against b is then as close to Σ_x p_x s(b ≻ x) as wanted, and the loss against the best candidate is at least that. ∎

So for an outcome that depends on rankings alone, the worst case over utilities is a question about rankings: how large a share of voters can prefer one fixed candidate to the drawn one. A candidate whom nobody ranks below another (Proposition 3 of *The Leader Rule without Its Assumptions*) is preferred by at least one voter to every other, so every play considered there loses at most 1 − 1/n, and a sure candidate preferred to b by a single voter reaches it. For large electorates this is no bound.

## 3. Maximal lotteries

Write G_b(p) = Σ_x p_x (s(b ≻ x) − s(x ≻ b)), the margin of b against p as a share of the electorate. A lottery is maximal exactly when G_b(p) ≤ 0 for every b.

**Proposition 2 (half the scale).** For every lottery p and every candidate b, Σ_x p_x s(b ≻ x) ≤ (1 − p_b + G_b(p))/2. So every lottery loses at most (1 + max_b G_b(p))/2, and every maximal lottery loses at most one half: for any number of candidates, any electorate and any utilities between 0 and 1. The bound is sharp: with two candidates, k + 1 voters who prefer c to b by a margin of ε in utility and k who value b at 1 and c at 0, the maximal lottery is the sure c, and it loses (k − (k + 1)ε)/(2k + 1), which tends to one half. *(Proved here; checked on 3000 random profiles, half of them with ties, where the largest D of a maximal lottery is 0.5000 and the inequality holds at every b to within rounding; the family computed for n = 5, 21 and 201.)*

*Proof.* For x other than b, s(b ≻ x) + s(x ≻ b) ≤ 1, so s(b ≻ x) ≤ (1 + s(b ≻ x) − s(x ≻ b))/2. Weighting with p_x and summing over x ≠ b gives the inequality, and Lemma 1 turns it into the bound on the loss. In the family, c beats b, and b's loss is k/(2k + 1) − (k + 1)ε/(2k + 1). ∎

The half is what a majority can take from a minority: a candidate that just over half of the voters prefer slightly, against one that the rest value fully. The searches had found 0.23 with three candidates and 0.13 with four; they drew utilities at random, and the extreme needs a minority that values the outvoted candidate fully and a majority that hardly cares. That a Condorcet winner loses less than half is the case p = sure candidate of the proposition. We have not found the proposition stated, though it is elementary; the nearest work bounds the additive distortion of voting rules (Kahng and Kehne 2022†, cited from the abstract), which normalises utilities differently.

**Corollary 3 (the base play).** Under the leader rule with remembered polls, the lottery q(t) of the leaders up to round t loses at most 1/2 + G/2, where G is the largest margin of a candidate against q(t) as a share of the electorate. So in continuous time it loses at most 1/2 + C/t, and in rounds with three candidates in a cycle at most 1/2 + C(√t + 1)/t, for a constant C that depends on the electorate and the starting scores. *(From Proposition 2 and* The Leader Rule with Memory as Fictitious Play*, Propositions 2 and 6.)*

So the idealised play has a guarantee that depends on no search: in the limit it loses no more than half the scale, the same as the maximal lottery, because it approaches it.

## 4. The play without memory

Let k ≥ 5. There are k voters and k + 1 candidates, x_j for j modulo k and S. Voter i ranks

  x_i, x_{i−1}, S, x_{i−2}, x_{i−3}, …, x_{i+1},

and has utility 1 for x_i and x_{i−1}, 1 − η for S, and 0 for the rest, with 0 ≤ η ≤ 1 − 2/k.

**Proposition 4 (no bound without memory).** In this electorate S is the Condorcet winner, beating every x_j by k − 4, and has the largest total utility, so the maximal lottery, the sure S, loses nothing. Under the leader rule, at every poll led by x_j, S has k − 2 approvals and x_{j+1} has k − 1. So if every voter answers the latest poll only, a play that starts from a poll led by some x_j never elects S, whatever the rule for ties, and every lottery of its leaders loses exactly 1 − η − 2/k. As k grows and η falls this approaches the whole scale. *(Proved here; checked for k = 5, 7, 10, 20 and 40 at every poll, and by playing 400 rounds, where S never leads and the loss is 1 − 2/k less a term of order η.)*

*Proof.* Voter i prefers x_j to S exactly when x_j is one of her first two, that is for i = j and i = j + 1. So S beats x_j by (k − 2) − 2, and has the total k(1 − η), while every x_j has the total 2. At the poll (x_j, R) a candidate other than the leader is approved by the voters who prefer it to x_j: S by the k − 2 voters other than j and j + 1, and x_{j+1} by every voter but j, since voter i reaches x_{j+1} before x_j in her ranking unless i = j. So the highest tally is never S's, and the next leader is again some x. The utility per voter of any x is 2/k. ∎

## 4a. A memory of the last W polls

Take the same electorate with r favourites in place of two: voter i ranks x_i, x_{i−1}, …, x_{i−r+1}, then S, then the rest in descending order, with utility 1 for her first r, 1 − η for S and 0 for the rest. Let every voter recall one of the last W polls, each with the same weight (all polls, while there are fewer than W), and answer it by the leader rule.

**Proposition 5 (no bound with a memory of W polls).** Let W ≥ 1, r > (W + 3)/2, k > 2W + 1 and k > 2r. Then S is the Condorcet winner, beating every x_j by k − 2r, and has the largest total utility if η ≤ 1 − r/k, so the maximal lottery loses nothing. From the poll (x₀, x₁) the poll of round t is (x_t, x_{t+1}) at every round, whatever the rule for ties: S never leads, and the leaders' lottery loses 1 − η − r/k. For fixed W, with the least such r and with k growing and η falling, this approaches the whole scale. *(Proved here; checked in whole numbers for W = 1, …, 12 and three values of k each, at every round of three turns of the cycle, with the scores of the proof. Not in Lean.)*

*Proof.* Voter v prefers S to x_j unless x_j is among her first r, which holds for r voters; so S has k − r against every x_j. Going down from her own index, voter v meets x_a before x_b unless v is one of b, b + 1, …, a − 1; so if a is e steps ahead of b (a = b + e, 1 ≤ e < k), x_a is preferred to x_b by k − e voters. Suppose the W′ ≤ W polls in memory are (x_{j−i}, x_{j−i+1}) for i = 0, …, W′ − 1. Summed over these polls, the approvals are:
- S: W′(k − r);
- x_{j+c}, for 1 ≤ c ≤ k − W′, which leads none of them: Σ_i (k − c − i) = W′(k − c) − W′(W′ − 1)/2;
- x_j: 1 at its own poll, where it is weighed against x_{j+1}, and k − i at the poll led by x_{j−i}: 1 + (W′ − 1)k − W′(W′ − 1)/2;
- x_{j−i} for i ≥ 1: no more than x_j, since it has 1 at its own poll, the same terms k − e against the leaders behind it, and against the i leaders ahead of it terms of at most i, where x_j has terms of at least k − W′ + 1, which is more because k > 2W′.

So x_{j+1} is first, x_{j+2} second with W′ fewer, S is below x_{j+2} because r > (W′ + 3)/2, and x_j is below x_{j+2} because k > 2W′ + 1; all inequalities are strict. The next poll is (x_{j+1}, x_{j+2}), and the memory has the same form. Every x_j has total utility r, and S has k(1 − η). ∎

So a memory of ten polls, as in *The Leader Rule without Its Assumptions*, is not a weaker form of the whole past: with seven favourites per voter and many candidates it loses nearly everything, in an electorate where the play with the whole past elects S in every round after a while (k = 200, r = 90: all rounds of the second half of 16 000). What fails is that the memory is shorter than the cycle. The leaders walk around the cycle, the polls in memory are led by the last W of them, and the next candidate along is preferred to all of those by almost everyone, while S is preferred to each by k − r. With the whole past in memory the weights spread over the entire cycle, against which a candidate of the cycle has about half, and S has k − r of k.

**The other variants.** *(Computed, in floating point, same family.)*
- *Memory that fades* by a factor λ per round keeps S out once r is somewhat above 1/(1 − λ): for λ = 0.9 with r = 12 of k = 200 (loss 0.94; with r = 8 S leads throughout), for λ = 0.99 with r = 110 of k = 800 (loss 0.86; with r = 80 S leads). A fading memory looks about 1/(1 − λ) polls back, and the proof above should carry over with that in place of W; this was not written out.
- *Half of the voters answering the latest poll* keeps S out when r is above about a quarter of k: r = 60 of 200 gives a loss of 0.70, r = 110 of 400 gives 0.725, r = 45 of 200 lets S lead. Since S must remain the Condorcet winner, r stays below k/2, and losses up to about three quarters are reached. Whether three quarters is the bound for this variant is not shown.
- For an independent challenger, a weight on the challenger and the less liked front-runner, the family elects S (Section 4 of the earlier computation, below), and no family is known that goes beyond the losses of the searches.

Earlier computation on the family with the settings of *The Leader Rule without Its Assumptions*: under last ten polls, fading memory with λ = 0.99, half of the voters looking at the latest poll, an independent challenger, a weight of 0.05 or 0.25 on the challenger and the less liked front-runner, S leads in all the rounds of the second half for k = 7, 15 and 31 with S at the third to eighth place, and loses nothing. Those plays start from equal scores for all polls, where S leads the first poll and then keeps the lead; Proposition 5 is about a play that starts at a poll of the cycle. So with a short memory the outcome depends on the start, which the play with the whole past does not in the limit. When S is fifteenth of 32 it is not elected under half memory, and the loss is 0.54. *(Computed, 2000 rounds.)*

## 4b. Voters who weigh intensities

The bounds so far are for outcomes that depend on rankings. Under approval voting the replies of voters who know their utilities can be bounded directly, from their beliefs about ties.

A voter believes that x and y tie for first place with weight P(x, y) = P(y, x), and values a ballot by these ties. Approving y then gains Σ_z P(y, z)(u_y − u_z), so she approves y if this is positive, does not if it is negative, and may do either at zero. Let a be a candidate and b the candidate with the largest total utility. The *contact* of a and b is κ, the smaller of the two shares P(a, b)/Σ_z P(a, z) and P(a, b)/Σ_z P(b, z): how much of what is at stake for either is at stake between them.

**Proposition 6 (any number of candidates).** Let every voter reply in this way, with κ > 0, and let a have at least the tally of b. Then a loses at most 1/(1 + κ) per voter against b. With four candidates it is reached for κ = 1/2 and κ = 1/3. *(Proved here, checked in Lean; with four candidates the largest loss over all electorates with utilities on a grid, a linear program, is 2/3 and 3/4 there, and stays below it for 40 random choices of ties.)*

*Proof.* A voter who approves a values it at least at the average of its rivals, weighted with the ties, and that average is at least κu_b. So u_a ≥ κu_b. Likewise one who does not approve b has 1 − u_b ≥ κ(1 − u_a). Let A and B be 1 or 0 as she approves a and b, and λ = κ/(1 + κ). Then u_b − u_a + λ(A − B) ≤ 1/(1 + κ) in each of the four cases: if she approves b only, the left side is at most 1 − λ; if both, u_b − u_a ≤ 1 − κ, and if neither the same, and 1 − κ ≤ 1 − λ; if a only, both inequalities hold, adding them gives (1 + κ)(u_b − u_a) ≤ 1 − κ, and the left side is at most 1/(1 + κ). Averaged over the voters the term with λ is λ times a's tally less b's, which is not negative. ∎

The proof uses the ties of one voter at a time. So voters may hold different beliefs, if each has at least the contact κ.

**Proposition 7 (three candidates).** Let all voters hold the same beliefs, with every tie possible, and let a have at least the tally of b; call the third candidate c.

1. a loses at most max(1/2, 1 − κ) against b.
2. If b has the lowest tally, and a tie of b with a is at least as likely as a tie of b with c, then a loses at most 3/4 against b.

For given ties neither bound can be lowered in general. *(Proved here, checked in Lean; the linear program gives 0.5000 for equal ties, 0.8000 for κ = 1/5, and 0.7495 for part 2 when a tie of a with c is 10,000 times as likely as the others.)*

*Proof.* A voter who approves a and not b does not prefer b to a. If she did, approving a would require u_a > u_c, and then b, above both, would be approved. (1) So u_b − u_a + (A − B)/2 is at most 1/2 for voters who approve one of the two, and at most 1 − κ for the others, as in the last proof. (2) One who does not approve b has u_b − u_a ≤ 1/2, since b is worth at most the weighted average of u_a and u_c, with at least half the weight on u_a. One who approves all three does not prefer b to a: otherwise approving a would require u_a > u_c, and then c, below both, would not be approved. With this, u_b − u_a + (A + C − 2B)/4 ≤ 3/4 in each of the eight cases, and the average of the second term is not negative. ∎

**Corollary 8 (self-confirming polls).** Take a self-confirming poll of approval with three candidates, where the beliefs about the tallies have independent errors of one shape, as in Proposition 3 of *Self-Confirming Polls as Fixed Points*. Its leader loses at most 3/4 per voter, and at most 1/2 unless the candidate with the largest total utility comes last in the poll. This holds for every electorate, every distribution of values and every sharpness of beliefs. *(Proved here from Proposition 7 and that proposition.)*

*Proof.* By that proposition the pivot lottery q is ordered as the tallies, and P(x, y) is proportional to q_x q_y. If b is second, the tie of a and b is the likeliest of the three, so κ ≥ 1/2, and Proposition 7 (1) gives 1/2. If b is last, q_a ≥ q_c gives P(a, b) ≥ P(c, b), and Proposition 7 (2) applies. ∎

**The smooth model itself.** Its beliefs are those of approval ballots drawn at random, whose errors differ in size between candidates, so Corollary 8 does not cover it, but Proposition 7 applies to every poll with the ties found there. On random electorates, 368 self-confirming polls with beliefs from vague to sharp (s = 20, 85 and 1000), the ties are ordered as the tallies at 256. The bound that Proposition 7 gives is above 3/4 at 3, all of them at s = 1000, and the largest loss is 0.30. A search for bad electorates finds losses of 0.45, 0.46 and 0.46 at the three sharpnesses, at polls where the bound is one half. The maximal lottery loses 0.43, 0.46 and 0.45 in the same electorates. *(Computed.)* So the half seems to be nearly reached, and what reaches it is again a bare majority with a slight preference against a minority with a strong one.

The bounds of this section were not found in two searches of the literature, which is strong on the distortion of approval voting with given thresholds and on equilibria in large elections, but not on the two together. The proofs are elementary.

## 4c. Any number of candidates

Corollary 8 does not depend on there being three candidates. What it uses is that the ties are ordered as the tallies, and that holds for any number.

**The order of the ties.** Let the beliefs about the m tallies have independent errors of one shape, with a reverse hazard that does not increase, as in Proposition 3 of *Self-Confirming Polls as Fixed Points*. If T_x ≥ T_y, then P(x, z) ≥ P(y, z) for every third candidate z. *(Proved here: the proof there holds with the density of z multiplied by the chance that all the others are below. In Lean this is `tie_order` with that product for g.)*

**Proposition 9 (ties ordered as the tallies).** Let m ≥ 3, let all voters hold the same beliefs with every tie possible, and let the ties be ordered as the tallies. Then the leader loses at most 1 − 1/(m − 1)² per voter. In particular this holds for the leader of every self-confirming poll with errors of one shape, for every electorate and every sharpness of beliefs. *(Proved here, checked in Lean for given ties. For m = 3 it is the 3/4 of Corollary 8.)*

*Proof.* Let a lead and let b have the largest total utility. Let S be the set of the other candidates with at least b's tally, q their number, and l = m − 1 − q the number of those below b. Three facts hold for each voter.

1. *If she does not approve b, then u_b − u_a ≤ 1 − 1/(m − 1).* The tie with the leader is b's likeliest, so a has at least the weight 1/(m − 1) in the average of b's rivals, and that average is at least u_b.
2. *If she approves everything in S, then u_b − u_a ≤ 1 − 1/(l + 1).* Let x be the one in S she likes least. Approving x cannot pay against S, so it must pay against the candidates below b. Each of these ties with x at most as often as b does, so l·u_x ≥ u_b − u_x, and u_a ≥ u_x ≥ u_b/(l + 1).
3. *Otherwise* she leaves out somebody in S, and u_b − u_a ≤ 1.

Candidates in S have at least b's tally, so the average over the voters of (approvals in S)/q less (approval of b) is not negative. Give it the weight μ = q/(m − 1)². A voter who approves b and leaves out one of S contributes at most −μ/q = −1/(m − 1)² to it; one who approves b and all of S contributes 0; one who does not approve b contributes at most μ(q − 1)/q, or μ if she approves all of S, where fact 2 applies as well. In each case u_b − u_a plus the contribution is at most 1 − 1/(m − 1)². ∎

So a bound below the whole scale exists for every number of candidates, but it approaches the whole scale as the number grows. This cannot be avoided.

**Proposition 10 (two camps).** Let there be k ≥ 1 candidates c₁, …, c_k besides a and b, and 0 < ε < k/(k + 1). One half of the voters value every c at 1, b at k/(k + 1) − ε and a at 0. The other half value b at 1, a at 1/(k + 1) + ε and every c at 0. If all ties are equally likely, the only best reply of the first camp is to approve the c's, and that of the second to approve a and b. All tallies are then one half, so with errors of one shape all ties are equally likely, and the poll confirms itself. Everybody prefers b to a, and a loses 1 − 1/(m − 1) − ε against b, with m = k + 2. *(Proved here; the replies, the tallies, the preference and the loss are checked in Lean.)*

*Proof.* Approving y gains in proportion to Σ_z (u_y − u_z). In the first camp this is −(k/(k + 1) − ε) − k for a, −(k + 1)ε for b, and positive for every c. In the second it is (k + 2)ε − ε for a, positive for b, and negative for every c. ∎

Since the replies are strict, they stay the same if the poll or the utilities are moved a little, for fixed errors. So with a few more voters who approve a alone, a leads outright; and with the second camp a little larger, b is the Condorcet winner and the maximal lottery loses nothing. *(Computed for three to eight candidates with equal normal errors: with 0.2 per cent of such voters a leads and loses 0.49, 0.65, 0.74, …, 0.84.)* The leader of a self-confirming poll can therefore be a candidate below whom everybody agrees there is a better one, and lose nearly the whole scale where the maximal lottery loses nothing.

What carries this is the tie of all candidates. The second camp approves a only because it thinks that a may have to stop a c, when b stands in the same place and would do it better. How far the camps may differ is set by the size of the errors.

It also needs errors that are independent between candidates, such as errors in the count of marks. If the voters are unsure instead how large the two camps are, the tallies of a and b rise and fall together, a ties with b at every turn, and the second camp drops a. This fits the result of Myerson (2002†) that in large elections with a random number of voters and only two types of voters, approval voting elects what the majority wants.

**The exact play corrects it.** In the exact play of *Strategy and the Maximal Lottery*, Section 5, marks are lost independently, so near a tie of all candidates the errors are nearly equal, but with 124 voters they are small, with a standard deviation of 1.7 votes. Three candidates, ε = 0.1, from the honest poll:

| second camp larger by | last poll (a, b, c) | chance that a wins | loss, exact play | loss, maximal lottery |
|---|---|---|---|---|
| 0 | 60, 62, 62 | 0.08 | 0.125 | 0 to 0.200 (not unique) |
| 2 | 56, 63, 61 | 0.00 | 0.046 | 0 |
| 4 | 53, 64, 60 | 0.00 | 0.014 | 0 |
| 8 | 50, 66, 58 | 0.00 | 0.000 | 0 |

*(Computed; the same from starts in which a and b are moved by 1, 2 and 6 votes, and similar for four candidates and for ε = 0.25, where with equal camps the tie of all candidates does not move.)* As soon as b is ahead by about one standard deviation, the second camp sees that a ties with b more often than with c, some of it drops a, and a falls out. So this family is no counterexample to the conjecture that exact play never loses much more than the maximal lottery; Section 4d has another one. It shows one place where the danger lies: polls where more candidates are level than the voters' knowledge can separate.

## 4d. Separated tallies

The two camps need a tie of all candidates. What can a leader lose when the voters' knowledge separates the tallies? Let a lead, r be the runner-up, and b, the candidate with the largest total utility, have at most the tallies of both; b may be r itself.

**Proposition 11 (separated tallies).** Let all voters hold the same beliefs. Let the ties of a and of r with any others be at most η times as likely as the tie of a and r, and let κ be the share of b's ties that are with a. Let ν be the share of the voters whose utilities for a and r differ by at most η. Then a loses at most

  1 − κ/2 + κν/2

per voter, for any number of candidates. *(Proved here, checked in Lean; largest losses by linear programs for four candidates stay below it.)*

*Proof.* A voter who approves both a and r is nearly indifferent between them: approving a pays only if u_r − u_a ≤ η, since nearly all its ties are with r, and the other way round. So the tallies of a and r add up to at most 1 + ν, and b, which has at most either, is approved by at most (1 + ν)/2. For a voter who does not approve b, u_b − u_a ≤ 1 − κ, as in Proposition 6; for one who does it is at most 1. The loss is at most 1 − κ(1 − T_b), and T_b ≤ (1 + ν)/2. ∎

**When the tallies are separated in this sense.** If errors are of one shape, κ is at least 1/(m − 1) by the order of the ties. How large it is depends on the law of the errors.

- *Double exponential (Gumbel) errors of scale σ.* P(x, y) is proportional to exp((T_x + T_y)/σ) for any number of candidates, so the beliefs have a pivot lottery, the one with weights exp(T_x/σ). With a gap g between the first three tallies, η ≤ (m − 2)e^(−g/σ) and κ ≥ 1/(1 + (m − 2)e^(−g/σ)). As the gaps grow, the bound tends to 1/2 + ν/2. *(Proved here: the density of x at t over its distribution function is exp((T_x − t)/σ)/σ, so in the integral for P(x, y) the two tallies come out as a factor and the rest is the same for all pairs.)*
- *Normal errors.* η falls to zero as the gaps grow, but κ need not rise to one. If r lies above the middle between a and b, then b can win only if a and r fall short together, and then it ties with either. With equal gaps of four standard deviations κ is 0.86 for the third and 0.76 for the fourth candidate; for one far behind two others it is 0.49; if the leader is far ahead of all others it is above 0.98. *(Computed.)*

So with separated tallies and few voters who are indifferent between the two first, the number of candidates matters only through κ. Where the voters expect b to tie with the leader if with anybody, the loss is at most about one half, the same as for the maximal lottery. This is the bounded form of a known result: under the leader rule of Laslier (2009), the limit κ = 1 and η = 0, a leader with a runner-up is the Condorcet winner if there is one, and then Proposition 2 gives the half.

**Proposition 12 (everybody leaves out one).** The condition on ν cannot be dropped. Let there be b and q ≥ 2 other candidates s₁, …, s_q, so m = q + 1, and 0 < h < 1. The camp of sᵢ values b at 1, sᵢ at 0 and the others at h; the camp of b values b at 0 and all others at h. If P(x, b)(1 − h) < P(x, y)h for any two x, y of the sᵢ, the only best reply of each camp is to approve everybody but its own candidate. With camps of equal size all tallies are 1 − 1/m, and each sᵢ loses (1 − h)(1 − 1/m) against b. *(Proved here; the replies and the loss are checked in Lean.)*

*Proof.* In the camp of sᵢ, approving another sⱼ gains P(sⱼ, sᵢ)h and loses P(sⱼ, b)(1 − h); the other ties do not matter to this camp. Approving b gains against everyone, and approving sᵢ loses against everyone. In the camp of b the only difference in value is between b and the rest. A candidate is approved by all camps but its own. The loss is the average of 1 in the camp of sᵢ, −h in the camp of b and 1 − h in the q − 1 others. ∎

The size of each camp is one less its candidate's tally, so the tallies can be given any small gaps. With b last, and gaps of several times the errors, the tie of x with b is as rare against the others as wanted, and h can be small. So there are self-confirming polls with separated tallies that lose nearly 1 − 1/m: 2/3 for three candidates and 3/4 for four, more than the two camps. *(Computed for three to eight candidates with Gumbel errors, gaps of 4σ and h = 0.02: the polls confirm themselves and lose 0.65, 0.73, …, 0.86.)* Here b comes last in the poll, while all but one camp prefer it to the leader, so it is the Condorcet winner and the maximal lottery loses nothing. Most voters hardly care which of the two first wins and care much for b. They approve b, but they spend the rest of their ballot on a race that they take to be the only one open.

**In the exact play.** With marks lost at random (the model of *Strategy and the Maximal Lottery*, Section 5) the family confirms itself as well. For three candidates, h = 0.1 and 120 voters *(computed)*:

| camps of s₁, s₂, b | start | last poll (s₁, s₂, b) | loss |
|---|---|---|---|
| 36, 40, 44 | the poll of the family | 84, 80, 76 | 0.563 |
| 36, 40, 44 | the same with 2 more votes for b | 44, 44, 76 | 0 |
| 36, 40, 44 | honest | 44, 44, 76 | 0 |
| 30, 40, 50 | the poll of the family, also with 2 or 4 more votes for b | 90, 80, 70 | 0.508 |
| 30, 40, 50 | the same with 8 more votes for b, or honest | 50, 50, 70 | 0 |
| 38, 40, 42 | any of these | 42, 42, 78 | 0 |

With four candidates and camps of 26, 29, 32 and 35 the loss at the family's poll is 0.635. The maximal lottery is the sure b and loses nothing in all of these. So the conjecture that exact play never loses much more than the maximal lottery is false as a statement about every poll at which exact play can stay. From the honest poll, from which that note starts, the play elects b at once in all of these electorates; Section 4e shows that this is not always so. What decides is the first poll: the same electorate has a good and a bad poll that confirm themselves.

## 4e. The first poll: can strategy be automated?

If the first poll decides, one can ask for a first poll that is always good. This would give a voting method: voters state their utilities, and the method plays the strategic approval vote on their behalf until it rests. The idea is known as declared-strategy voting (Cranor and Cytron 1996†; for approval LeGrand 2008†). Such a method is itself a voting rule, so by the theorem of Gibbard (1973) it cannot make it safe for everybody to state their utilities truthfully, where it names one winner from three or more. What it could do is to give, from honest statements, the outcome of strategic voting at its best. Three first polls are natural.

**The honest approval poll fails.**

**Proposition 13 (the honest poll as a bad poll).** Take the family of Proposition 12 and add d candidates whom every voter values at 0, with d·h > 1 − 2h. If every voter approves the candidates above the mean of her utilities, the poll is the bad poll of that family. Under the condition of Proposition 12 the ballots are still the only best replies, so the play never moves. *(Proved here, checked in Lean.)*

*Proof.* The utilities of a voter in the camp of sᵢ add up to 1 + (q − 1)h, and those in the camp of b to qh. Both are less than (q + 1 + d)h, so the mean over the q + 1 + d candidates is below h, and everything valued at h or 1 is approved. The added candidates are worth 0 to all. A tie with one of them makes no difference for a voter's own candidate and speaks for approving every other, and approving one of them can only lose. ∎

The added candidates never get a vote. All they do is to lower the mean. In the exact play with 120 voters, camps of 36, 40 and 44 and h = 0.1, the play from the honest poll elects b and loses nothing without them, and with nine of them it stays at 84, 80, 76 and loses 0.563; with h = 0.25 three of them are enough for a loss of 0.459. The maximal lottery is the sure b each time. *(Computed.)* So the conjecture of *Strategy and the Maximal Lottery*, that exact play from the honest poll never loses much more than the maximal lottery, is false. The mean is not special: a voter who approves everything above a fixed level θ gives the same poll without any added candidates as soon as h > θ, with a loss near (1 − θ)(1 − 1/m).

**The poll of total utilities: no failure found.** If the tallies of the first poll are the total utilities, added candidates whom nobody values change nothing, and the family above is played well. This is the poll of honest score ballots on a fine scale, and Section 4f takes it up.

**The poll of the maximal lottery.** Give each candidate x one half of the electorate plus half its margin against the maximal lottery. A Condorcet winner then leads the first poll, and it stays there:

**Proposition 14 (a Condorcet winner stays).** Let nearly all ties of every other candidate be with c, and nearly all ties of c with the runner-up, up to the share η. If no voter is within η of indifference between c and another candidate, and a majority prefers c to each of them, then the replies give c more than one half and everybody else less than one half. *(Proved here, checked in Lean.)*

*Proof.* As in Proposition 11, a voter who approves x can like c better by at most η, so here she prefers x to c; and whoever prefers c to the runner-up approves c. The tallies of the others are therefore at most the shares that prefer them to c, and that of c is at least the share that prefers it to the runner-up. ∎

So as long as the tallies stay separated in this sense the Condorcet winner leads every poll, and by Proposition 2 the loss is at most one half. In the limit η = 0 this is the known result on the leader rule (Laslier 2009). Without a Condorcet winner the play under the leader rule with the whole past tends to the maximal lottery from every start, in continuous time and for three candidates in rounds (*The Leader Rule with Memory as Fictitious Play*).

**On ordinary electorates the first poll hardly matters.** On 40 random electorates with a Condorcet winner and 40 without, three candidates each, the mean loss is the same from all three first polls to within 0.001; they differ by more than 0.01 in 2 and 9 of the 40, and none loses more than 0.025 above the maximal lottery. *(Computed.)*

*Interpretation.* An automated strategy that does not depend on its start exists, and it is the maximal lottery: the leader rule, which reads rankings only, forgets where it began. Once voters weigh intensities, the play can keep its start, and then the start has to be chosen. The honest approval poll is a poor choice because it depends on who else is on the list; honest scores on a fine scale are a better one (Section 4f). Starting from the maximal lottery is safe where Proposition 14 applies. Then exact play is a correction of the maximal lottery by intensities, and not a process that finds an outcome of its own. For voters who count ties of three and remember all polls the computations in *The Rule of the Mean with Memory* show no gain in utility from this correction, on average.

## 4f. Honest scores as the first poll

An approval ballot needs a cut, and nothing in a voter's utilities says where it belongs. The usual honest cut, at the mean, is at the same time the best reply of a voter who holds all ties for equally likely (*The Honest Axis*, Proposition 4). So the honest approval ballot is already a strategic one, for an empty poll, and Proposition 13 works through that: the added candidates enter the mean as rivals that the voter takes seriously. An honest score ballot needs no cut. It states the utilities up to rounding, and with three or more levels it is no best reply at any belief where an intermediate score is used (the same proposition). We compare the two, with scores 0 to R, divided by R, rounded to the nearest level.

**As a count.** The winner of honest score ballots loses at most 1/R per voter against the best candidate (*The Honest Axis*, Proposition 2, checked in Lean). For R ≥ 2 this cannot be lowered: let all voters value a at the lower end and b at the upper end of the utilities that are rounded to one and the same intermediate level; a and b tie, and the loss is as near to 1/R as wanted. The winner of honest approval has no such bound: in the family of Proposition 13 it loses nearly 1 − 1/m, with m the number of candidates before the addition. *(Proved here.)* On 4000 random electorates of 101 voters with five candidates, without and with ten added candidates whom everybody values below 0.1 *(computed)*:

| honest ballot | mean loss | largest | mean loss, ten added | largest |
|---|---|---|---|---|
| approval above the mean | 0.0042 | 0.072 | 0.0114 | 0.101 |
| score, R = 1 (cut at one half) | 0.0043 | 0.058 | 0.0047 | 0.056 |
| score, R = 2 | 0.0029 | 0.052 | 0.0029 | 0.063 |
| score, R = 5 | 0.0006 | 0.020 | 0.0006 | 0.022 |
| score, R = 10 | 0.0002 | 0.010 | 0.0002 | 0.010 |
| score, R = 100 | 0.0000 | 0.001 | 0.0000 | 0.001 |

So two things go wrong with approval, and they are separate. One level is coarse, which a finer scale mends at the rate 1/R. And a cut at the mean depends on who else is on the list, which a fixed scale avoids already with one level.

**As a first poll.** In the family of Proposition 13 with nine added candidates and 120 voters, the exact play from the honest approval poll loses 0.563, and from the honest score poll with R = 2, 5, 10 or 100 nothing. *(Computed.)* More generally, where b, the candidate with the largest total, is also the Condorcet winner, and Proposition 14 applies, b leads the honest score poll and then stays. The finer scale matters for the first poll only: the strategic replies under score voting are approval ballots in large electorates (*Score and Approval under a Common Rationale*, Section 1).

**It is no guarantee for voters who weigh ties of two alone.** Let there be four candidates s₁, s₂, w, b and four camps:

| share of the voters | s₁ | s₂ | w | b |
|---|---|---|---|---|
| 0.2725 | 0.01 | 0.05 | 0.3 | 0 |
| 0.2775 | 0.05 | 0.01 | 0.3 | 0 |
| 0.30 | 0.05 | 0.05 | 0 | 1 |
| 0.15 | 0.05 | 0.05 | 0 | 0 |

The totals are 0.039, 0.039, 0.165 and 0.3, so b leads the honest score poll. The Condorcet winner is w, preferred by 0.55 to each of the others, and the maximal lottery loses 0.135. Voters who weigh ties of two, with Gumbel errors of scale 0.002, answer b first: the first two camps and the fourth approve s₁ and s₂, which gives these 0.70 each and w 0.55. Then s₁ and s₂ lead, w is counted out as in Proposition 12, and the play stays with s₁, which loses 0.261. *(Computed.)*

**The exact play is not misled, because of ties of three.** In the same electorate with 200, 400 and 800 voters the exact play goes to w and loses what the maximal lottery loses. The first two camps do not approve s₁ and s₂ against b. These two are far behind, and they come into play only when b and w fall together: in more than 99.9 per cent of the near ties of s₂ with b on top, w is level as well, within one vote. A vote for s₂ is there a vote against w, whom these voters like more. *(Computed.)* The general rule is in *Ties of Three*: a candidate behind two others is compared with a mean of both. So which first poll is safe depends on how voters treat ties of three. For voters who count them no electorate is known in which the honest score poll leads the exact play to lose much more than the maximal lottery, and no proof is known that there is none. On 30 random electorates with three candidates and two added whom everybody values below 0.1 both first polls do equally well: mean loss 0.006, against 0.008 for the maximal lottery, and no difference above 0.01. *(Computed.)*

**What the scale means.** All this takes the utilities as given on one scale from 0 to 1. If each voter stretches her own utilities over the whole range, as is the convention of *The Honest Axis*, an added candidate changes nothing as long as it lies within her range. One whom she likes less than all others, or more, changes her scores for everybody. So a dependence on the list comes back, through the extremes and not through the mean.

## 5. What this means for step 4

*Interpretation.* Step 4 of the alignment argument looked for a state of strategic play that strategy cannot undercut, and *The Leader Rule without Its Assumptions* concluded that the play gives no such level. Lemma 1 and Proposition 2 give the level a form that does not depend on where the play rests: a lottery that no candidate beats loses at most half the utility scale per voter, whatever the electorate. That is the guarantee of majority over intensity: a Condorcet winner can always be the candidate a bare majority prefers slightly, and then the half is reached. It is not the least that a rule on rankings could promise: lotteries that give the minority a share do better in this worst case, which is a question of the proportional floor and not of strategy, and is not followed here. The base play inherits it (Corollary 3). Without memory it is lost entirely (Proposition 4): the play can circle among candidates each of whom only a few voters like, while a candidate all of them value nearly fully and a majority prefers is never elected. So step 4 can be stated as a bound: where strategic play approaches a maximal lottery, the loss is at most half; where it does not, the bound must come from elsewhere, and for the play without memory or with a memory of any fixed number of polls there is none beyond the trivial 1 − 1/n (Propositions 4 and 5). The guarantee of one half belongs to the whole past and to nothing less.

For voters who weigh intensities the bound comes from another place (Section 4b): not from memory but from contact. Voters correct the choice between two candidates as far as they think it is open. A leader can lose much against a candidate whom they count out, and no more than about half against its real rival. What remains at full contact is the price of majority over intensity, the same half as for the maximal lottery. With many candidates contact is diluted: a voter's marks are spread over many possible ties, and in a tie of all candidates the bound approaches the whole scale and is nearly met (Propositions 9 and 10). Separated tallies restore it only if the voters care which of the two first wins (Propositions 11 and 12). So a self-confirming poll as such is no floor. What a floor would need is a first poll that does not count out the best candidate, and the honest approval poll can do just that (Proposition 13).

## 6. What is not shown

- **The smooth model without conditions.** Its errors differ between candidates. Whether a self-confirming poll there can have little contact between the leader and the best candidate and lose more than three quarters is open; in computation none loses more than one half. Whether three quarters is reached at any self-confirming poll is open as well: Proposition 7 (2) is sharp for given ties, which need not confirm themselves, and Proposition 12 comes near two thirds.
- **Exact play over time.** The exact replies of *Strategy and the Maximal Lottery*, Section 5, count ties of three and more, which Propositions 6 and 7 leave out, and its outcome is the lottery of winners under mistakes, not the leader. With that reservation Proposition 6 covers voters who remember different polls, if each of them believes in enough contact; nothing shows that they do. The conjecture there that exact play never loses much more than the maximal lottery fails, also for plays that start from the honest poll (Sections 4d and 4e).
- **The lottery of winners.** The bounds are for the leader of a poll. The chance that another candidate wins is not bounded.
- **The exact bound for m candidates.** Between 1 − 1/m, which Proposition 12 approaches, and 1 − 1/(m − 1)². In linear programs for four candidates nothing above 1 − 1/m was found.
- **Other errors.** Propositions 9 and 10 speak of independent errors of one shape, or of ties ordered as the tallies. For errors that go together between candidates the order of the ties can fail, and no bound is shown beyond Proposition 6.
- **Ties of three.** Voters here weigh ties of two candidates only. With normal errors a candidate far behind comes into play only when those ahead of it fall together, which is nearly a tie of three. Voters who count ties of three are the subject of *Ties of Three*; there the leader loses at most 1 − κ/2 without a condition on indifferent voters, and a Condorcet winner who leads need not stay, so that Proposition 14 depends on its assumption on ties.
- **A first poll that is always good.** Whether the exact play from the poll of total utilities, or from that of the maximal lottery, can come to lose much more than the maximal lottery. Proposition 14 covers a Condorcet winner, separated tallies and no voter near indifference, and only as long as the tallies stay separated.
- **The other variants of the leader rule.** A memory of the last W polls has no bound (Proposition 5); fading memory and half of the voters answering the latest poll lose more than one half in computation (Section 4a), without a proof, and for the half variant the worst case is not known. For an independent challenger, a weight on the challenger and the less liked front-runner, whether more than one half can be lost is open.
- **The least defeat share.** A maximal lottery does not minimise the defeat share. The least that can be guaranteed is (m − 1)/(2m) with m candidates, and for two candidates the lottery that reaches it is the random ballot (*The Pair Lottery*, `pair-lottery.md`, Propositions 1 and 2). So the half of Proposition 2 is the price of following majorities, not a bound on what rankings allow.
- **More than three candidates in rounds** for Corollary 3, which waits on the convergence there.
- **Lotteries that are not maximal but are reached by the plays.** Proposition 2 gives (1 + G)/2 for each, with G their largest margin. For the plays whose frequencies do not converge this G is not known.

## For Lean

`lean/Alignment/LossBounds.lean` checks the upper half of Lemma 1 (`lemma1`), Proposition 2 and its family (`prop2`, `prop2_maximal`, `sharp`), Corollary 3 in rounds for three candidates in a cycle, on the walk of `LeaderFictitious.lean` with the margins of the utilities (`base_three`, from `LeaderThree.three`), and Proposition 4 for every k ≥ 5: the tallies at every poll led by some x_j, that a play in which each leader has the highest tally at the previous poll never reaches S, with any rule for ties, that S is the Condorcet winner, that the utilities fit the rankings, and the loss of every lottery on the x_j (`tally_S`, `tally_next`, `never_S`, `S_condorcet`, `uf_fits`, `loss_latest`). Not checked: the lower half of Lemma 1, and Corollary 3 in continuous time, which is not formalised. Proposition 5 is not formalised; it would extend the family of Proposition 4 from two favourites to r and the tally of one poll to the sum over W, and is a target for a Lean session.

`lean/Alignment/ApprovalLoss.lean` checks Proposition 6 for any number of candidates and one common belief (`loss_general`) and both parts of Proposition 7 (`loss_second`, `loss_third`), Proposition 9 for ties ordered as it assumes (`loss_ordered`), and Proposition 10 (`camps_reply`, `camps_dominated`, `camps_loss`), Proposition 11 (`loss_separated`), Proposition 12 (`leave_reply`, `leave_loss`), Proposition 13 (`leaveD_reply`, `leaveD_honest`), and Proposition 14 (`condorcet_stays`). Not checked: that the bounds are sharp, and Corollary 8, whose other half is `pivot_order` in `lean/Information/PivotLottery.lean`.

## Computations

`scripts/strategy/loss_bounds.py`: Lemma 1 on random profiles and lotteries, with the utilities of its proof; Proposition 2 on random profiles with and without ties, and its family; Proposition 4 for several k, at every poll and by play; the family under the other variants (uses `leader_ablation.py`). `scripts/strategy/window_memory.py`: Proposition 5 in whole numbers, with the scores of its proof at every round; the family under fading memory and under half of the voters answering the latest poll. `scripts/information/approval_loss_bounds.py`: Propositions 6 and 7 as linear programs; the bound and the loss at the self-confirming polls of the smooth model, and a search for large losses there. `scripts/strategy/two_camps.py`: the two camps in the exact play and under equal normal errors; the order of the ties for up to eight candidates; linear programs for four. `scripts/strategy/separated_tallies.py`: the family of Proposition 12 in the exact play and with Gumbel errors, the shares η and κ under normal errors, and Proposition 11 by linear programs. `scripts/strategy/honest_start.py`: the exact play from the honest poll, the poll of total utilities and that of the maximal lottery, on the family of Proposition 13 and random electorates. `scripts/strategy/score_start.py`: Section 4f.

## References

Entries marked † are cited from the abstract and not checked against the full text.

- Cranor, L. F. and Cytron, R. K. (1996). Towards an information-neutral voting scheme that does not leave too much to chance. † (cited from the account in later work)
- Gibbard, A. (1973). Manipulation of voting schemes: a general result. *Econometrica* 41(4), 587–601.
- LeGrand, R. (2008). *Computational Aspects of Approval Voting and Declared-Strategy Voting.* Dissertation, Washington University in St. Louis. †
- Laslier, J.-F. (2009). The leader rule: a model of strategic approval voting in a large electorate. *Journal of Theoretical Politics* 21(1), 113–136.
- Myerson, R. B. (2002). Comparison of scoring rules in Poisson voting games. *Journal of Economic Theory* 103(1), 219–251. † (cited from the account in later papers)
- Kahng, A. and Kehne, G. (2022). Worst-case voting when the stakes are high. *Proceedings of the AAAI Conference on Artificial Intelligence* 36(5), 5100–5107. †
