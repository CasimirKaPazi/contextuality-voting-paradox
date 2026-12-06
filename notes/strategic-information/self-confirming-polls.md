# Self-Confirming Polls as Fixed Points

*Working note, part of [Strategic Information](README.md). The notes of this folder approximate a self-confirming poll by a poll at which the walk of polls comes to rest. A self-confirming poll exists in a smooth model of beliefs for every profile (*The Leader Rule with Memory as Fictitious Play*, Proposition 5), and the first key question of the roadmap asks where it lies, above all when there is no Condorcet winner, and how it compares with the maximal lottery. This note computes self-confirming polls of approval voting with three candidates directly, as fixed points, in a version of the smooth model that needs no sampling. Everything is computed (`scripts/information/smooth_fixed_points.py`); the reading in Section 5 is interpretation. The findings are for this model, three candidates and the electorates drawn; the fixed points are found from random starts, so those found need not be all.*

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

*Interpretation.* For approval with three candidates this model has a resting point in a cycle, and the question where it lies has an answer that is not the maximal lottery. The self-confirming poll has one leader. With sharp beliefs that leader is the candidate to whom the maximal lottery gives most, and the tallies are nearly tied; with vague beliefs intensities decide more often. The voters' own uncertainty at that poll, read as a lottery, is more concentrated on the leader than the maximal lottery is. So the maximal lottery is not the identity of the resting state here, though with sharp beliefs it names the leader.

Whether play reaches the resting point is a separate matter, and it turns on memory in this model as it does under the leader rule. A poll that moves by a fixed fraction towards the replies is an average over earlier replies with fading weights. The sharper the beliefs, the stronger the reply to a small change of the poll, and the longer the memory has to be for the walk to settle; with the 5 per cent of the notes the limit lies between s = 1000 and s = 20,000 in the example. Beyond it the fixed point is still there and the walk circles it.

In utility nothing here speaks for the maximal lottery as a level below which strategic play cannot fall: the self-confirming polls are on average at or above it and in single electorates below it, by up to 0.20 per voter for the leader.

## 6. What is not shown

- **All fixed points.** They are found by a root finder from 25 random starts.
- **Other beliefs.** The beliefs are normal with the moments of a Dirichlet distribution; ties of three candidates are left out, and a ballot is valued as if it were small against the distances between the tallies.
- **Finite electorates,** where indifferent voters have to divide, and the electorates of *The Smooth Model across Methods*.
- **More than three candidates, and other methods.** For plurality the corner has a self-confirming poll for every pair of candidates of which one beats the other, and several fixed points are to be expected; this was not computed.
- **The limit of sharp beliefs.** That the tallies approach a tie of three and the lottery of winners a limit is seen in one example. What the limit is, and why the leader is the candidate with the largest weight in the maximal lottery, was not examined.
- **Worst cases.** The largest losses are the largest among sixty electorates per cell.
- **The walk beyond stability.** Where it goes when the fixed point is unstable was not computed.

## Computations

`scripts/information/smooth_fixed_points.py`.
