# Self-Confirming Polls as Fixed Points

*Working note, part of [Strategic Information](README.md). The notes of this folder approximate a self-confirming poll by a poll at which the walk of polls comes to rest. A self-confirming poll exists in a smooth model of beliefs for every profile (*The Leader Rule with Memory as Fictitious Play*, Proposition 5), and the first key question of the roadmap asks where it lies, above all when there is no Condorcet winner, and how it compares with the maximal lottery. This note computes self-confirming polls of approval voting with three candidates directly, as fixed points, in a version of the smooth model that needs no sampling. Sections 2 to 4 are computed (`scripts/information/smooth_fixed_points.py`); the reading in Section 5 is interpretation. Section 6 proves an identity that holds at every self-confirming poll when values are uniform, and that says where the maximal lottery enters as beliefs sharpen: as the voters' belief about which two candidates will tie. It goes on to find which candidate leads in that limit, and what the lottery of winners tends to. Proposition 1, parts (1) and (2) of its corollary and Proposition 3 are checked in Lean (`lean/Information/PivotLottery.lean`, `lean/Alignment/LogConcaveErrors.lean`). The findings are for this model, three candidates and the electorates drawn; the fixed points are found from random starts, so those found need not be all.*

## 1. The model

The electorate is a continuum, so that Proposition 5 applies without division of indifferent voters. There are six rankings with weights, and among the voters of one ranking the value v of the middle candidate, on the scale where the best is 1 and the worst 0, follows a Beta distribution: uniform for every ranking, or *unequal*, with parameters drawn from 0.5, 1 and 3 for each ranking.

A voter approves her favourite, and the middle candidate as well if v is above a threshold. A poll is therefore given by six numbers, the share of each ranking that approves two candidates. Beliefs about the shares of the eight approval ballots have the mean and the covariance of the Dirichlet distribution of *The Smooth Model across Methods* (parameters s times the poll plus one half) and are taken as normal. A ballot is valued by the ties of two candidates for first place: a voter who ranks x, y, z gains v when her approval of y breaks a tie of y with z and loses 1 − v when it breaks a tie of x with y, so her threshold is

  τ = P(x ties y) / (P(x ties y) + P(y ties z)),

with P the density of the tie above the third candidate. Ties of three are left out. A poll is self-confirming if the thresholds it gives reproduce its six shares. The walk of polls moves the shares by 5 per cent towards the replies, as in that note; it is stable at a fixed point if a small deviation dies out.

The normal beliefs were checked against sampled Dirichlet beliefs at two fixed points: the replies agree within 0.01 and the chances of the three candidates to win within 0.002.

Two outcomes are read off a self-confirming poll. The *leader* is the candidate with the highest expected tally, which is what the notes of this folder call the winner at a resting poll. The *lottery of winners* gives each candidate the chance, under the voters' belief, of having the highest tally. The model does not say that the election is random in this way; the lottery is the outcome if the voters' uncertainty is the true one.

## 2. One cycle as beliefs sharpen

Weights 4/9, 3/9 and 2/9 on the rankings abc, bca and cab, uniform values. The maximal lottery is 0.556, 0.111, 0.333. One fixed point was found for each s:

| s | share approving two (abc, bca, cab) | expected tallies | lottery of winners | walk stable |
|---|---|---|---|---|
| 5 | 0.38, 0.53, 0.59 | 0.542, 0.502, 0.443 | 0.46, 0.34, 0.20 | yes |
| 20 | 0.30, 0.60, 0.61 | 0.567, 0.472, 0.435 | 0.64, 0.23, 0.13 | yes |
| 85 | 0.28, 0.70, 0.52 | 0.558, 0.461, 0.457 | 0.79, 0.11, 0.10 | yes |
| 1000 | 0.34, 0.80, 0.34 | 0.519, 0.483, 0.488 | 0.83, 0.05, 0.12 | yes |
| 20,000 | 0.37, 0.83, 0.27 | 0.504, 0.496, 0.498 | 0.81, 0.04, 0.15 | no |
| 400,000 | 0.37, 0.83, 0.25 | 0.501, 0.499, 0.499 | 0.80, 0.04, 0.16 | no |

As beliefs sharpen the expected tallies approach a tie of all three candidates, while the shares and the lottery of winners approach limits. The limit of the lottery is not the maximal lottery: it gives the candidate with the largest weight there 0.80 in place of 0.56. The poll has a leader throughout, the same one.

The fixed point exists for every s, and the walk stops being stable at it. The deviations turn around the fixed point with a speed that grows about as the square root of s (the largest eigenvalue of the reply has modulus 1.0, 1.9, 6.2, 26 and 114 for the five largest values of s), so a walk with a fixed step is stable only up to some sharpness of beliefs, and a smaller step, which is a longer memory of earlier polls, is needed beyond it.

## 3. Random electorates without a Condorcet winner

Sixty electorates per cell with weights drawn uniformly on the three rankings of a cycle.

| values | s | fixed points found: none, one, more | walk stable | leader has the largest weight in the maximal lottery | leader has the largest total utility | lottery of winners from the maximal lottery, median and largest |
|---|---|---|---|---|---|---|
| uniform | 20 | 0, 60, 0 | 60 of 60 | 36 of 60 | 32 | 0.24, 0.39 |
| uniform | 85 | 0, 60, 0 | 60 of 60 | 49 of 60 | 22 | 0.19, 0.48 |
| uniform | 1000 | 0, 58, 2 | 54 of 64 | 63 of 64 | 13 | 0.23, 0.34 |
| unequal | 20 | 0, 60, 0 | 60 of 60 | 29 of 60 | 35 | 0.27, 0.57 |
| unequal | 85 | 0, 60, 0 | 60 of 60 | 41 of 60 | 28 | 0.27, 0.65 |
| unequal | 1000 | 1, 57, 2 | 40 of 62 | 50 of 62 | 10 | 0.29, 0.61 |

Utility lost per voter against the candidate with the largest total:

| values | s | leader | lottery of winners | maximal lottery | largest excess over the maximal lottery in one electorate: lottery of winners, leader |
|---|---|---|---|---|---|
| uniform | 20 | 0.050 | 0.069 | 0.111 | 0.00, 0.03 |
| uniform | 85 | 0.076 | 0.075 | 0.110 | 0.00, 0.06 |
| uniform | 1000 | 0.105 | 0.100 | 0.120 | 0.05, 0.08 |
| unequal | 20 | 0.028 | 0.052 | 0.102 | 0.02, 0.03 |
| unequal | 85 | 0.080 | 0.077 | 0.131 | 0.02, 0.10 |
| unequal | 1000 | 0.116 | 0.106 | 0.119 | 0.09, 0.20 |

What can be read off:

- **A self-confirming poll was found in all but one electorate, and nearly always exactly one.** So in a cycle the smooth model has a resting point, where the corner of the leader rule has none.
- **It is a poll with a leader, not a lottery.** The leader's expected tally is ahead of the next by 0.03 to 0.06 of the electorate.
- **Who leads changes with the sharpness of beliefs.** With vague beliefs the leader is the candidate with the largest total utility in a little over half of the electorates. With sharp beliefs it is the candidate with the largest weight in the maximal lottery in nearly all, and the candidate with the largest utility in fewer than one in four, which is below what a random choice among three would give.
- **The lottery of winners is not the maximal lottery** at any sharpness: the median distance is 0.19 to 0.29.
- **In utility the self-confirming poll is on average above the maximal lottery with vague beliefs and about level with sharp ones.** In single electorates the leader is up to 0.20 worse per voter, the lottery of winners up to 0.09.
- **Rest is lost with sharp beliefs.** At s = 1000 the walk is unstable at a sixth to a third of the fixed points.

## 4. Random electorates with a Condorcet winner

Sixty electorates per cell with weights drawn uniformly on the six rankings.

| values | s | fixed points found: none, one, more | walk stable | leader is the Condorcet winner | leader has the largest total utility |
|---|---|---|---|---|---|
| uniform | 20 | 0, 60, 0 | 60 of 60 | 59 of 60 | 56 |
| uniform | 85 | 0, 55, 5 | 63 of 68 | 68 of 68 | 61 |
| uniform | 1000 | 0, 55, 5 | 65 of 66 | 66 of 66 | 65 |
| unequal | 20 | 0, 60, 0 | 60 of 60 | 56 of 60 | 52 |
| unequal | 85 | 0, 58, 2 | 62 of 63 | 63 of 63 | 53 |
| unequal | 1000 | 0, 41, 19 | 78 of 82 | 82 of 82 | 73 |

At s = 85 and above every fixed point found has the Condorcet winner as leader, also where an electorate has several. With vague beliefs the leader is another candidate in 1 and 4 of 60 electorates, and in each of these it has at least the total utility of the Condorcet winner. The lottery of winners is far from the sure Condorcet winner at s = 20 (median distance 0.20 to 0.27) and close at s = 1000, with single electorates in which it stays 0.34 to 0.47 away. *The Smooth Model across Methods*, Section 2, found resting polls of approval with another winner at 5 of 36 such profiles with s = 85; its electorates have 101 voters with utilities of their own, and here the values of each ranking are spread over the whole interval.

## 5. Reading

*Interpretation.* For approval with three candidates this model has a resting point in a cycle, and the question where it lies has an answer that is not the maximal lottery. The self-confirming poll has one leader. With sharp beliefs that leader is nearly always the candidate to whom the maximal lottery gives most (Section 6 says when not), and the tallies are nearly tied; with vague beliefs intensities decide more often. The voters' own uncertainty at that poll, read as a lottery, is more concentrated on the leader than the maximal lottery is. So the maximal lottery is not the identity of the resting state here, though with sharp beliefs it names the leader.

Whether play reaches the resting point is a separate matter, and it turns on memory in this model as it does under the leader rule. A poll that moves by a fixed fraction towards the replies is an average over earlier replies with fading weights. The sharper the beliefs, the stronger the reply to a small change of the poll, and the longer the memory has to be for the walk to settle; with the 5 per cent of the notes the limit lies between s = 1000 and s = 20,000 in the example. Beyond it the fixed point is still there and the walk circles it.

In utility nothing here speaks for the maximal lottery as a level below which strategic play cannot fall: the self-confirming polls are on average at or above it and in single electorates below it, by up to 0.20 per voter for the leader.

## 6. The pivot lottery

The thresholds of Section 1 depend on the three probabilities of a tie on top only through their ratios. Any three positive numbers can be written as c·q_a q_b, c·q_b q_c and c·q_c q_a for one lottery q with full support and one c > 0, by q_a proportional to √(P(a ties b) P(a ties c) / P(b ties c)) and so on. Call q the *pivot lottery* of a poll: the ties are as likely as if the two front-runners were drawn independently from q. Write s(x ≻ y) for the share of voters who prefer x to y, and g_x(q) = Σ_y q_y (s(x ≻ y) − s(y ≻ x)) for the margin of x against q as a share.

**Proposition 1 (the tallies at a poll).** Let the values be uniform, and let the weights on the six rankings be any. If the voters reply to beliefs with pivot lottery q, the tally of every candidate x is

  T_x = 1/2 + g_x(q) / (2(1 − q_x)).

At a self-confirming poll these are the tallies of the poll itself. *(Proved here; checked at every fixed point found in part 4 of the script, to within 10⁻¹⁴.)*

*Proof.* A voter ranking x, y, z approves y when v is above P(x ties y) / (P(x ties y) + P(y ties z)) = q_x / (q_x + q_z), so with uniform values a share q_z / (q_x + q_z) of that ranking approves y. Take x = a. The tally of a is the weight of the two rankings that put a first, plus the share q_c / (q_b + q_c) of b a c and the share q_b / (q_b + q_c) of c a b. Multiplied by q_b + q_c, this is q_b (w_abc + w_acb + w_cab) + q_c (w_abc + w_acb + w_bac) = q_b s(a ≻ b) + q_c s(a ≻ c). Since s(a ≻ y) − s(y ≻ a) = 2 s(a ≻ y) − 1, that is (q_b + q_c)/2 + g_a(q)/2. ∎

**Corollary 2.** Under the assumptions of Proposition 1:

1. Σ_x q_x (1 − q_x)(T_x − 1/2) = 0. So 1/2 lies between the smallest and the largest tally.
2. If the tallies lie within Δ of each other, no candidate has a margin against q larger than 2Δ in absolute value: the pivot lottery is a maximal lottery up to 2Δ.
3. Let self-confirming polls have tallies that approach a tie of all three, and let the maximal lottery p be unique with full support (as it is when there is no Condorcet winner and no margin is zero). Then their pivot lotteries approach p, every tally approaches 1/2, and the share of the ranking x, y, z that approves y approaches p_z / (p_x + p_z).
4. If instead q_y / q_z tends to 0 along self-confirming polls, the tally of x approaches s(x ≻ z). If q_y / q_x tends to 0 as well, the tally of z approaches s(z ≻ x), and the poll becomes the two-way race between x and z, decided by their majority comparison. The second condition is needed for the second tally: it depends on q_x and q_y only, and with q_x = q_y, both small, it is the first places of z and half of its second places.

*(Proved here, from Proposition 1; 3 and 4 are checked in Lean for any pivot lotteries with full support (`to_maximal`, `tallies_half`, `share_tendsto`, `race_first`, `race_second`, `race_fails` in `lean/Information/PivotLimits.lean`). Whether the first condition of 4 can hold without the second along self-confirming polls is not shown. In the cycle of Section 2 the limit shares of 3 are 0.375, 0.833 and 0.25, against 0.37, 0.83 and 0.25 computed at s = 400,000.)*

*Proof.* (1) Σ_x q_x g_x(q) = 0, the margins being skew-symmetric; multiply Proposition 1 by q_x (1 − q_x) and sum. (2) By (1), every |T_x − 1/2| is at most Δ, and |g_x(q)| = 2(1 − q_x)|T_x − 1/2|. (3) By (2) every limit point of the pivot lotteries has no positive margin against any candidate, so it is p. The shares follow from the proof of Proposition 1 by continuity. (4) T_x − 1/2 = (q_y m_xy + q_z m_xz) / (2(q_y + q_z)), with m the margins as shares, tends to m_xz / 2 when q_y / q_z tends to 0; with x and z exchanged the same holds for T_z when q_y / q_x does. ∎

So in the limit of sharp beliefs the self-confirming polls in which all three candidates stay in contention have the maximal lottery in a definite place. It is not the outcome, and not the lottery of winners of Section 2. It is the voters' belief about which two candidates will tie: P(x ties y) becomes proportional to p_x p_y. The common tally is exactly one half, and the replies of each ranking are fixed by p alone. This is why the computations of Sections 2 and 3 found the shares and the lottery of winners approaching limits while the tallies tie.

**Who leads.** Proposition 1 does not say which candidate leads, since the tallies differ only by the order of the spread of beliefs. That is decided by how the uncertainty is shared out among the candidates.

**Proposition 3 (the order of the pivot lottery).** Let the beliefs about the tallies be X_x = T_x + ε_x with independent errors, and let ε_a and ε_b have the same density f, whose distribution function F has a reverse hazard f/F that does not increase. Every log-concave density, the normal among them, has this property (Bagnoli and Bergstrom 2005). Take P(x ties y) to be the density of X_x = X_y above the third. If T_a ≥ T_b, then q_a ≥ q_b, strictly if T_a > T_b and f/F is strictly decreasing, as it is for the normal. *(Proved here; checked in Lean, for the integrals, with the reverse hazard as a hypothesis, the strict half as `tie_order_lt` in `lean/Alignment/LogConcaveErrors.lean`. The property is checked there for log-concave densities, `shape`, and strictly for the normal, `normal_shape`.)*

*Proof.* q_a / q_b = P(a ties c) / P(b ties c) = ∫ f_c f_a F_b / ∫ f_c f_b F_a, with f_x(t) = f(t − T_x) and F_x likewise. Since t − T_a ≤ t − T_b, f_a/F_a ≥ f_b/F_b at every t, so f_a F_b ≥ f_b F_a, and integrating against f_c gives the claim. ∎

So with errors of one shape the pivot lottery is ordered like the tallies, at every poll and every sharpness. The beliefs of Section 1 are not of this kind as they stand, but for the ties only the covariance of the differences of tallies matters, and that is the covariance of independent errors. Let β_x be the share of ballots that separate x from the other two, approving x alone or all but x. The share of ballots that approve exactly one of x and y is β_x + β_y, so Var(T_x − T_y) = (β_x + β_y − (T_x − T_y)²)/(N + 1), with N + 1 = s + 5 the total of the Dirichlet parameters plus one and T the means of the beliefs, which differ from the poll by order 1/s. This is σ_x² + σ_y² with σ_x² = (β_x − (T_x − T_y)(T_x − T_z))/(N + 1). Where these are positive, the ties are as with independent normal errors of variances σ_x². *(Proved here, by counting ballots; checked in Lean as identities, and by part 5 of the script.)* At a tie of the tallies σ_x² is proportional to β_x. A candidate that the ballots separate more often carries more uncertainty, is less often in a tie at a given tally, and so stands higher at a given pivot weight.

**Corollary 4 (the limit).** Let the beliefs sharpen along self-confirming polls as in Corollary 2 (3), with weight on all six rankings, and write u = √(N + 1)(T − mean of T) for the scaled differences of the tallies. Let Σ be the covariance of the beliefs times N + 1 at the limit poll, which has shares p_z / (p_x + p_z). Consider the condition

  (*) under the normal law with mean u and covariance Σ, P(x ties y) is proportional to p_x p_y.

Then u stays bounded, and every limit point of u satisfies (*). If (*) has exactly one solution u*, then u tends to u*, the leader is eventually a candidate that is largest in u*, and the lottery of winners tends to the chance of each candidate of being highest under that law. Where β_a = β_b at the limit poll, u*_a and u*_b are ordered as p_a and p_b. *(Proved here, from Corollary 2 (3) and Proposition 3. That (*) has one solution is computed, not proved.)*

*Proof.* The pivot lottery depends on T and the covariance C of the beliefs only through u and (N + 1)C, the factor √(N + 1) cancelling in the ratios of the tie densities. By Corollary 2 (3) the poll tends to the limit poll, so (N + 1)C tends to Σ, which is non-singular on the differences since every β_x is positive. *u stays bounded.* Write the beliefs in the plane of the differences w = (X_a − X_c, X_b − X_c), in coordinates in which the covariance is the identity; Σ is non-singular, and near it the changes of coordinates stay bounded. The event that x and y tie on top is a ray from the origin: a ties b on (1, 1), a ties c on (0, −1), b ties c on (−1, 0), before the change of coordinates. Up to a constant factor for each ray, P(x ties y) is the integral of the standard normal density centred at u along that ray. The three directions r_1, r_2, r_3 sum to zero before the change of coordinates, so after it they have a positive combination that is zero. Hence for every u one ray has ⟨u, r⟩ ≤ 0, and on it |w − u|² ≥ |u|² + |w|², so its integral is at most a constant times e^{−|u|²/2}. And there is c > 0, the same near Σ, such that some ray has ⟨u, r⟩ ≥ c|u||r|. That ray passes within |u|√(1 − c²) of u, so its integral is at least a constant times e^{−(|u|√(1−c²) + 1)²/2}. If u were unbounded, the ratio of the two integrals would tend to 0 along a subsequence, so one ratio P(x ties y) / P(x′ ties y′) of the pivot lottery would tend to 0, while it tends to p_x p_y / (p_x′ p_y′) > 0. By continuity a limit point of u then gives the pivot lottery p, which is (*). The lottery of winners depends on u and (N + 1)C in the same way. At the limit poll the tallies tie, so σ_x² is proportional to β_x. If β_a = β_b, Proposition 3 with normal errors orders q_a and q_b strictly like u_a and u_b, and q = p. ∎

So in the limit of sharp beliefs the self-confirming poll with three candidates in contention is a function of the rankings alone: the shares by Corollary 2 (3), the scaled tallies and the lottery of winners by (*). The leader is the candidate with the largest weight in the maximal lottery unless a candidate behind it in that lottery is separated by more ballots.

**What is computed for the limit.** On 400 electorates with weights on all six rankings and no Condorcet winner (part 5 of the script), (*) has exactly one solution in every case, found from 12 starts. Its leader is the candidate with the largest weight in the maximal lottery in 382. In all 18 exceptions the leader is separated by more ballots than that candidate, and is behind it in the maximal lottery by at most 0.104. With equal errors the order of u* is the order of p in all 400 electorates, as Proposition 3 requires. In the cycle of Section 2 the limit has scaled tallies 0.68, −0.48 and −0.20, and the lottery of winners 0.80, 0.04 and 0.16. The fixed points reach both: at s = 10⁷ they give 0.68, −0.48, −0.20 and 0.80, 0.04, 0.16, and three random electorates agree to within 0.01.

**What is computed.** On 20 electorates with weights on all six rankings and no Condorcet winner (part 4 of the script), every fixed point found has three candidates in contention at s = 20 and 85. At s = 1000 and 20,000, 6 of 20 have one candidate out (smallest q below 0.02), in the sense of 4. For the others the distance of q from p falls from a median of 0.30 at s = 20 to 0.03 at s = 20,000, as 3 requires. The leader has the largest q in 15 to 18 of the 20 fixed points, and the largest weight in the maximal lottery in 4, 8, 16 and 19 as s grows. Where the leader does not have the largest q, it is because the uncertainty about the candidates differs, as Proposition 3 and Corollary 4 explain.

That stable equilibria of approval with three candidates leave one candidate out of contention is a theorem in Poisson games (Durand, Macé and Núñez†, cited from the abstract). The model here is a different one, and has fixed points of both kinds. The pivot lottery and Proposition 1 were not found in the literature searched.

## 7. What is not shown

- **All fixed points.** They are found by a root finder from 25 random starts.
- **Other beliefs.** The beliefs are normal with the moments of a Dirichlet distribution; ties of three candidates are left out, and a ballot is valued as if it were small against the distances between the tallies.
- **Finite electorates,** where indifferent voters have to divide, and the electorates of *The Smooth Model across Methods*.
- **More than three candidates, and other methods.** For plurality the corner has a self-confirming poll for every pair of candidates of which one beats the other, and several fixed points are to be expected; this was not computed.
- **The limit of sharp beliefs, in part.** For uniform values and fixed points with three candidates in contention the limits of the tallies, the shares, the scaled tallies, the leader and the lottery of winners are proved (Section 6). This assumes that (*) has one solution, which the computation finds but does not prove. Not shown: that the fixed points have limits at all; which of the two kinds of Corollary 2 occurs; and values that are not uniform, where the shares are not 1 minus the thresholds and the identity fails.
- **Worst cases.** The largest losses are the largest among sixty electorates per cell. With errors of one shape the leader loses at most three quarters, and at most one half unless the best candidate comes last (*What a Leader Can Lose under Approval*, Corollary 3); a search in the model of Section 1 finds losses up to 0.46.
- **The walk beyond stability.** Where it goes when the fixed point is unstable was not computed.

## For Lean

`lean/Information/PivotLottery.lean` checks Proposition 1 for any weights on the six rankings and any pivot lottery with full support (`tally_a`, `tally_b`, `tally_c`), the writing of three positive tie probabilities as products (`pivot_exists`) with the thresholds q_x / (q_x + q_z) (`threshold`), and Corollary 2 (1) and (2) (`weighted_zero`, `margin_bound`). It also checks Proposition 3 for the integrals, given a reverse hazard that does not increase (`tie_order`, `pivot_order`), and the identities that make the beliefs of the model, for ties, independent errors (`variance_split`, `separate`). Corollary 2 (3) and (4) and Corollary 4 are limits and are not checked; the bound on u in Corollary 4 rests on integrals of the normal density along rays, which were not formalised. The fact that log-concave densities have a reverse hazard that does not increase is checked in `lean/Alignment/LogConcaveErrors.lean`.

## Computations

`scripts/information/smooth_fixed_points.py`; parts 4 and 5 for Section 6.

## References

Entries marked † are cited from the abstract and not checked against the full text.

- Bagnoli, M. and Bergstrom, T. (2005). Log-concave probability and its applications. *Economic Theory* 26(2), 445–469.

- Durand, F., Macé, A. and Núñez, M. Analysis of approval voting in Poisson games. Working paper, halshs-03162184. †
