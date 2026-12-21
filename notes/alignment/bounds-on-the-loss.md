# Bounds on the Loss from Rankings

*Working note. The first key question of the roadmap asks for a bound on the utility that strategic play loses which does not come from a search. So far every figure was a search result: the maximal lottery loses up to 0.23 per voter in the electorates found (*Strategy and the Maximal Lottery*, Section 6), and the variants of the leader rule up to 0.24 where the maximal lottery loses nothing (*The Leader Rule without Its Assumptions*, Section 4). This note proves bounds for outcomes that depend on rankings alone. The worst loss of a lottery over all utilities that fit given rankings is an exact quantity, the defeat share (Lemma 1). For every maximal lottery it is at most one half, and no smaller bound holds (Proposition 2). The base play of the leader rule therefore loses at most half in the limit, for any number of candidates, and for three at most half plus a term of order 1/√t (Corollary 3). Without memory the play loses up to the whole scale, by a family of electorates in which the maximal lottery loses nothing (Proposition 4). The same holds with a memory of the last W polls, for every W (Proposition 5), so between the whole past and any fixed part of it the guarantee falls from one half to none. Lemma 1, Proposition 2 and Proposition 4 are proved here and checked by `scripts/strategy/loss_bounds.py`; Corollary 3 is proved from them and from* The Leader Rule with Memory as Fictitious Play*, Proposition 6; Section 6 is interpretation. Proposition 2, the upper half of Lemma 1, Corollary 3 in rounds and Proposition 4 are checked in Lean (`lean/Alignment/LossBounds.lean`), the lower half of Lemma 1 and Proposition 5 in `lean/Alignment/WindowMemory.lean`. Proposition 5 is also checked in whole numbers by `scripts/strategy/window_memory.py`. For approval voters who weigh intensities see* What a Leader Can Lose under Approval*.*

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

**Corollary 3 (the base play).** Under the leader rule with remembered polls, the lottery q(t) of the leaders up to round t loses at most 1/2 + G/2, where G is the largest margin of a candidate against q(t) as a share of the electorate. So in continuous time it loses at most 1/2 + C/t, and in rounds with three candidates in a cycle at most 1/2 + C(√t + 1)/t, for a constant C that depends on the electorate and the starting scores; the same holds in rounds, with another constant, for any number of candidates with no margin zero whose majority relation has strong components of at most three. For any number of candidates without a condition it loses at most 1/2 + ε from some round on, for every ε > 0. *(From Proposition 2 and* The Leader Rule with Memory as Fictitious Play*, Propositions 2 and 6 to 8. Lean, `base_all` in `lean/Alignment/LeaderConverges.lean` for the last statement; `lean/Alignment/LossBounds.lean`: `base_three` for the cycle of three and `base_small` for strong components of at most three, with the term as a constant over √t. That no margin is zero is needed there as in Proposition 7 and was not stated here before.)*

So the idealised play has a guarantee that depends on no search: in the limit it loses no more than half the scale, the same as the maximal lottery, because it approaches it.

## 4. The play without memory

Let k ≥ 5. There are k voters and k + 1 candidates, x_j for j modulo k and S. Voter i ranks

  x_i, x_{i−1}, S, x_{i−2}, x_{i−3}, …, x_{i+1},

and has utility 1 for x_i and x_{i−1}, 1 − η for S, and 0 for the rest, with 0 ≤ η ≤ 1 − 2/k.

**Proposition 4 (no bound without memory).** In this electorate S is the Condorcet winner, beating every x_j by k − 4, and has the largest total utility, so the maximal lottery, the sure S, loses nothing. Under the leader rule, at every poll led by x_j, S has k − 2 approvals and x_{j+1} has k − 1. So if every voter answers the latest poll only, a play that starts from a poll led by some x_j never elects S, whatever the rule for ties, and every lottery of its leaders loses exactly 1 − η − 2/k. As k grows and η falls this approaches the whole scale. *(Proved here; checked for k = 5, 7, 10, 20 and 40 at every poll, and by playing 400 rounds, where S never leads and the loss is 1 − 2/k less a term of order η.)*

*Proof.* Voter i prefers x_j to S exactly when x_j is one of her first two, that is for i = j and i = j + 1. So S beats x_j by (k − 2) − 2, and has the total k(1 − η), while every x_j has the total 2. At the poll (x_j, R) a candidate other than the leader is approved by the voters who prefer it to x_j: S by the k − 2 voters other than j and j + 1, and x_{j+1} by every voter but j, since voter i reaches x_{j+1} before x_j in her ranking unless i = j. So the highest tally is never S's, and the next leader is again some x. The utility per voter of any x is 2/k. ∎

## 5. A memory of the last W polls

Take the same electorate with r favourites in place of two: voter i ranks x_i, x_{i−1}, …, x_{i−r+1}, then S, then the rest in descending order, with utility 1 for her first r, 1 − η for S and 0 for the rest. Let every voter recall one of the last W polls, each with the same weight (all polls, while there are fewer than W), and answer it by the leader rule.

**Proposition 5 (no bound with a memory of W polls).** Let W ≥ 1, r > (W + 3)/2, k > 2W + 1 and k > 2r. Then S is the Condorcet winner, beating every x_j by k − 2r, and has the largest total utility if η ≤ 1 − r/k, so the maximal lottery loses nothing. From the poll (x₀, x₁) the poll of round t is (x_t, x_{t+1}) at every round, whatever the rule for ties: S never leads, and the leaders' lottery loses 1 − η − r/k. For fixed W, with the least such r and with k growing and η falling, this approaches the whole scale. *(Proved here; checked in whole numbers for W = 1, …, 12 and three values of k each, at every round of three turns of the cycle, with the scores of the proof. Lean: `polls`, `never_leads`, `condorcet`, `loss`, `no_bound`.)*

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
- For an independent challenger, a weight on the challenger and the less liked front-runner, the family elects S (the computation below), and no family is known that goes beyond the losses of the searches.

Earlier computation on the family with the settings of *The Leader Rule without Its Assumptions*: under last ten polls, fading memory with λ = 0.99, half of the voters looking at the latest poll, an independent challenger, a weight of 0.05 or 0.25 on the challenger and the less liked front-runner, S leads in all the rounds of the second half for k = 7, 15 and 31 with S at the third to eighth place, and loses nothing. Those plays start from equal scores for all polls, where S leads the first poll and then keeps the lead; Proposition 5 is about a play that starts at a poll of the cycle. So with a short memory the outcome depends on the start, which the play with the whole past does not in the limit. When S is fifteenth of 32 it is not elected under half memory, and the loss is 0.54. *(Computed, 2000 rounds.)*

## 6. What this means for step 4

*Interpretation.* Step 4 of the alignment argument looked for a state of strategic play that strategy cannot undercut, and *The Leader Rule without Its Assumptions* concluded that the play gives no such level. Lemma 1 and Proposition 2 give the level a form that does not depend on where the play rests: a lottery that no candidate beats loses at most half the utility scale per voter, whatever the electorate. That is the guarantee of majority over intensity: a Condorcet winner can always be the candidate a bare majority prefers slightly, and then the loss comes as near to the half as wanted. It is not the least that a rule on rankings could promise: lotteries that give the minority a share do better in this worst case, which is a question of the proportional floor and not of strategy, and is not followed here. The base play inherits it (Corollary 3). Without memory it is lost entirely (Proposition 4): the play can circle among candidates each of whom only a few voters like, while a candidate all of them value nearly fully and a majority prefers is never elected. So step 4 can be stated as a bound: where strategic play approaches a maximal lottery, the loss is at most half; where it does not, the bound must come from elsewhere, and for the play without memory or with a memory of any fixed number of polls there is none beyond the trivial 1 − 1/n (Propositions 4 and 5). The guarantee of one half belongs to the whole past and to nothing less. For approval voters who weigh intensities the bound comes from the contact between candidates and not from memory (*What a Leader Can Lose under Approval*).

## 7. What is not shown

- **The other variants of the leader rule.** A memory of the last W polls has no bound (Proposition 5); fading memory and half of the voters answering the latest poll lose more than one half in computation (Section 5), without a proof, and for the half variant the worst case is not known. For an independent challenger, a weight on the challenger and the less liked front-runner, whether more than one half can be lost is open.
- **The least defeat share.** A maximal lottery does not minimise the defeat share. The least that can be guaranteed is (m − 1)/(2m) with m candidates, and for two candidates the lottery that reaches it is the random ballot (*The Pair Lottery*, `pair-lottery.md`, Propositions 1 and 2). So the half of Proposition 2 is the price of following majorities, not a bound on what rankings allow.
- **A rate for a strong component of four or more candidates in rounds** in Corollary 3; the bound itself holds in the limit (*The Leader Rule with Memory as Fictitious Play*, Proposition 8).
- **Lotteries that are not maximal but are reached by the plays.** Proposition 2 gives (1 + G)/2 for each, with G their largest margin. For the plays whose frequencies do not converge this G is not known.

## For Lean

`lean/Alignment/LossBounds.lean` checks the upper half of Lemma 1 (`lemma1`), Proposition 2 and its family (`prop2`, `prop2_maximal`, `sharp`), Corollary 3 in rounds for three candidates in a cycle, on the walk of `LeaderFictitious.lean` with the margins of the utilities (`base_three`, from `LeaderThree.three`), and Proposition 4 for every k ≥ 5: the tallies at every poll led by some x_j, that a play in which each leader has the highest tally at the previous poll never reaches S, with any rule for ties, that S is the Condorcet winner, that the utilities fit the rankings, and the loss of every lottery on the x_j (`tally_S`, `tally_next`, `never_S`, `S_condorcet`, `uf_fits`, `loss_latest`). `lean/Alignment/WindowMemory.lean` checks the lower half of Lemma 1 (`lemma1_lower`) and Proposition 5, with any rule for ties (`polls`, `no_bound`). Not checked: Corollary 3 in continuous time, which is not formalised.

## Computations

`scripts/strategy/loss_bounds.py`: Lemma 1 on random profiles and lotteries, with the utilities of its proof; Proposition 2 on random profiles with and without ties, and its family; Proposition 4 for several k, at every poll and by play; the family under the other variants (uses `leader_ablation.py`). `scripts/strategy/window_memory.py`: Proposition 5 in whole numbers, with the scores of its proof at every round; the family under fading memory and under half of the voters answering the latest poll.

## References

Entries marked † are cited from the abstract and not checked against the full text.

- Kahng, A. and Kehne, G. (2022). Worst-case voting when the stakes are high. *Proceedings of the AAAI Conference on Artificial Intelligence* 36(5), 5100–5107. †
- *What a Leader Can Lose under Approval* (working note, this repository).
