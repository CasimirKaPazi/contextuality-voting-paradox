# The Smooth Model across Methods

*Working note, part of [Strategic Information](README.md). The corners in which the pair notes prove their statements are separate assumptions for each method; only a smooth model of beliefs is one rationale for all of them, and the worst case of the order is defined there ([The Common Rationale](rationale.md), Section 1; README, Section 3). This note runs five methods in one such model on the same profiles, for three candidates: plurality, approval, Borda, instant runoff and BTR-plurality. Everything here is computed (`scripts/information/smooth_methods.py`; the kinds of ballots at rest in `additive_smooth.py`); conventions as in the README.*

## 1. The model

The model is that of *Instant Runoff and Plurality*, Section 6, after Eggers and Nowacki (2024). A poll for a method is a vector of expected shares of its ballots: three names, eight approval ballots, six rankings. Every voter believes the other ballots to have shares drawn from a Dirichlet distribution around the poll, with precision s, and casts the ballot with the highest expected utility when it is added with weight 0.002 (about 500 voters). Ties between ballots go to the most sincere one. The poll then moves 5 per cent towards the shares of these best replies, for 300 rounds. A run *comes to rest* if the winner of the poll is the same over the last 100 rounds and no share moved by more than 0.03 over them; its last poll is a *resting poll* and stands for a self-confirming poll.

Runs start from ten polls per method (seven for plurality): a sincere one, polls concentrated on each pair of front-runners, and three random ones. For approval, which has no sincere ballot, the sincere start approves the candidates above the voter's mean utility. The profiles are the same for all methods: 101 voters, 40 profiles under impartial culture with random utilities (36 of them with a Condorcet winner) and 40 in a two-dimensional spatial model (all with a Condorcet winner), each with s = 85, the baseline of Eggers and Nowacki, and with the vaguer s = 20. The polls of different methods are not matched: each method is taken at its own resting polls.

## 2. The worst case

For each profile, the worst case of a method is the worst winner over its resting polls (README, Section 3). The table counts the profiles at which that winner is not the one the target asks for, and in brackets the profiles with no resting poll.

**Majority target** (profiles with a Condorcet winner: 36 and 40):

| | impartial, s = 85 | impartial, s = 20 | spatial, s = 85 | spatial, s = 20 |
|---|---|---|---|---|
| Plurality | 36 (0) | 36 (0) | 22 (0) | 29 (0) |
| Approval | 5 (0) | 7 (2) | 1 (1) | 2 (1) |
| Borda | 3 (1) | 3 (1) | 2 (2) | 2 (0) |
| Instant runoff | 3 (1) | 2 (3) | 1 (0) | 2 (0) |
| BTR-plurality | 12 (0) | 2 (4) | 1 (0) | 1 (1) |

**Utilitarian target** (all 40 profiles; the winner asked for is the candidate with the largest total utility):

| | impartial, s = 85 | impartial, s = 20 | spatial, s = 85 | spatial, s = 20 |
|---|---|---|---|---|
| Plurality | 40 | 40 | 24 | 30 |
| Approval | 5 | 5 | 3 | 0 |
| Borda | 4 | 4 | 0 | 1 |
| Instant runoff | 6 | 5 | 2 | 3 |
| BTR-plurality | 17 | 6 | 4 | 1 |

With ten starting polls the resting polls found are not all there are, so the counts are lower bounds. With 40 profiles, differences of two or three profiles between methods are within what another sample would change.

## 3. Over the runs

The share of the runs at rest that elect the Condorcet winner and the utilitarian winner, and the mean total utility of the winner on the scale where the average candidate is 0 and the best is 1. The runs are not a sample of anything: the starting polls are chosen, and the methods have different ones. The figures describe where each method tends to come to rest.

| | Runs at rest | Condorcet winner elected (per cent) | Utilitarian winner elected (per cent) | Mean utility |
|---|---|---|---|---|
| Plurality | 269 to 280 of 280 | 74, 74, 86, 81 | 60, 61, 81, 79 | 0.56, 0.58, 0.88, 0.86 |
| Approval | 332 to 353 of 400 | 89, 83, 99, 94 | 91, 90, 93, 100 | 0.90, 0.93, 0.99, 1.00 |
| Borda | 249 to 338 of 400 | 91, 92, 93, 96 | 91, 92, 100, 96 | 0.95, 0.96, 1.00, 1.00 |
| Instant runoff | 341 to 374 of 400 | 94, 97, 100, 96 | 85, 92, 95, 92 | 0.86, 0.94, 1.00, 0.98 |
| BTR-plurality | 251 to 361 of 400 | 90, 96, 100, 100 | 75, 87, 91, 98 | 0.69, 0.84, 0.99, 1.00 |

(In each cell: impartial culture with s = 85 and s = 20, then spatial with s = 85 and s = 20.)

## 4. What changes from the corners

**Approval.** In the corner the only self-confirming poll has the Condorcet winner as leader (*Plurality and Approval*, Proposition 2). In the smooth model 5 to 7 of the 36 profiles with a Condorcet winner under impartial culture have a resting poll with another winner, and 1 or 2 of 40 in the spatial model. In the three cases looked at, the Condorcet winner's margins are narrow (one to five voters in 101) and the winner is the candidate with the largest total utility. The voters' ballots show why: at the resting polls about half of the ballots under impartial culture approve two candidates and half one (a third and two thirds in the spatial model), and which a voter does depends on intensities once more than one race carries weight. The direction is visible in the spatial model: with sharp beliefs approval's runs elect the Condorcet winner in 99 per cent and the utilitarian winner in 93 per cent, with vague beliefs in 94 and 100 per cent. Approval moves from the majority target towards the utilitarian one as the beliefs leave the corner. Without a Condorcet winner, where the corner has no self-confirming poll at all, approval comes to rest in 3 or 4 of the 4 profiles.

**Borda.** In the corner no poll confirms itself (*Borda and Score*, Proposition 3). In the smooth model 62 to 85 per cent of the runs come to rest, and the resting polls elect the Condorcet winner and the utilitarian winner about as often as those of any other method here. Between 17 and 43 per cent of the ballots at rest are not the sincere ranking. The corner's result was that the runner-up is always overtaken by a middle candidate; with three candidates and beliefs of some width the voters stop burying before that happens.

**Plurality.** Nearly every run comes to rest, and where it does depends on the start: at every profile under impartial culture, and at more than half of the spatial ones, some resting poll elects a candidate other than the one asked for, under each of the two targets. This is the corner's result (a self-confirming poll for every pair of which one beats the other) carried over unchanged.

**Instant runoff and BTR-plurality.** As in their notes. BTR-plurality under impartial culture with sharp beliefs is the one case in which a method other than plurality misses a target at many profiles (12 of 36 and 17 of 40), and only 251 of its 400 runs come to rest there.

## 5. Reading

Under one rationale, with three candidates:

- Plurality's worst case is worse than that of the other four under both targets, at every setting, by a wide margin. This is the one comparison of this note that is as clear in the smooth model as in the corners, where plurality's strategic count is also contained in approval's, instant runoff's and BTR-plurality's.
- The other four are not ordered. Their worst cases differ by a few profiles in 40, in changing directions. Over the runs, instant runoff and BTR-plurality tend to come to rest at the Condorcet winner more often than approval and Borda do, and approval and Borda at the utilitarian winner more often than those two, and the difference between the two groups is the difference between the two targets.

This is the picture the notes set out to make precise (README, Section 1): one method below the frontier, without any trade-off, and four at it, where the choice between them is a choice of target. That the corners gave sharper orders among the four (approval and instant runoff exactly on the Condorcet winner, Borda with no resting place) was a property of the corners. *(Interpretation; three candidates, forty profiles per setting.)*

## 6. The count at the resting polls

The Ballot Front Finder Lab runs this model for any of its methods (`tools/strategic_information.py`). On the same electorates it gives the worst cases of Section 2 for s = 85 within one profile, and it adds Minimax. At each resting poll it computes the quantities of *Bounds from Criteria*: the rank of the strategic count, the pairs of candidates the count certifies, and the number e of Proposition 4 there. *(This section: computed in the lab, 30 November and 1 December 2026, three candidates, 40 electorates per culture, s = 85, unless marked otherwise. The figures show directions; their second decimal carries nothing.)*

**Exact certification is rare, and a graded form orders the methods.** Under impartial culture the mean number of certified pairs, of three, is 0 for approval and Borda, 0.35 for Minimax, 0.75 for instant runoff and about 1 for plurality and BTR-plurality, and the leader's row is certified at 6 per cent of the resting polls at most. Yet all but plurality elect the Condorcet winner at about nine resting polls in ten. To certify a comparison, all voters who cast the same ballot must agree on it up to a linear reading, and a few who do not are enough to undo it. The levels of the ladder say what a count can hold; at a resting poll the question is how well it holds it. One measure is the share of voters who are in the minority on a pair among those who cast the same ballot, which is zero exactly when the pair is revealed:

| | pairs with the winner | the other pair |
|---|---|---|
| Plurality | 0.17 | 0.33 |
| Approval | 0.08 | 0.18 |
| BTR-plurality | 0.09 | 0.17 |
| Borda | 0.07 | 0.10 |
| Minimax | 0.04 | 0.11 |
| Instant runoff | 0.02 | 0.04 |

Plurality reads one of the winner's two pairs and almost nothing of the pair without the winner. Approval reads the winner's pairs better than the other pair, as in its corner, where it holds the winner's row and nothing else. Instant runoff reads all three pairs. The culture matters more than the method: in the spatial model all figures are halved or better, Minimax, instant runoff and BTR-plurality certify every pair exactly at 61 to 89 per cent of their resting polls, and approval and Borda still never certify the leader's row. (`scripts/information/resting_count.py` gives the same shares within 0.02 for four of the methods, on six profiles of its own.)

**No count holds more than its rule reads.** A linear rule fitted to the count at resting polls, to name the Condorcet winner, has an error nowhere below that of the method's own rule (impartial culture: plurality 31 per cent for both, approval 12, Borda 9, instant runoff 10 against 7). Where the method's rule is not linear in the count the fitted rule does worse, and told the method's winner it equals the method's rule and never improves on it.

**Opposite voters.** For approval and Borda the best reply of the opposite voter is the complementary ballot whenever values are linear in the count (*The Ballot Polytope*, Proposition 4), so e is 0. With values from 6000 sampled profiles this fails for about a tenth of the pairs of opposite voters, and e, being a rank, then comes out near 2 (also in `resting_count.py`). The lab therefore values ballots without sampling profiles: a ballot's value is a sum over the boundaries between winners, each weighted by the density of the belief on it, so that no tie is missed however improbable. With these values e is 0 at every resting poll for plurality, approval, Borda and Minimax, and stays at 4.6 of 5 for instant runoff and 1.3 of 2.3 for BTR-plurality, where half of the pairs or more do not cancel. The part of the count that goes to what neither target depends on belongs to these two methods, as *Bounds from Criteria*, Section 4, says of methods whose ballot polytope is not symmetric. It is not what makes an outcome depend on the starting poll: the resting polls of one electorate elect more than one candidate at every electorate for plurality, at 13 of 40 for BTR-plurality, and at none for the others. *(Six electorates for the values without sampling; the weighting of the boundaries is the lab's construction, there being no standard one.)*

**Sharp beliefs do not lead to the corner.** With the same values, at its resting polls approval's replies agree with the leader rule for 71 to 75 per cent of the voters at s = 85 and for 83 to 96 per cent at s = 20000, and approval certifies the pair of front-runners and not the leader's row. The third candidate's tie with the leader and the tie with the runner-up have nearly the same weight there, so a voter weighs both. The corner of *Plurality and Approval* is an assumption on the order of ties, (T), and this model of beliefs does not produce it as beliefs sharpen. This agrees with *The Common Rationale*, Section 3, where a model of mistakes gives (T) for the front-runners only. The lab attributes the equal weights to resting polls having two nearly tied front-runners. Whether that is the reason, or whether the two ties share their most likely point whenever the runner-up is nearer to the leader than to the third candidate, was not examined. *(The two explanations are conjecture.)*

**The prior.** Beliefs add one half per ballot to s times the poll. That is mild for three to eight ballots and outweighs the poll for a score ballot with 216. The lab uses a fixed total weight of 3 spread over the vertices of the ballot polytope, which is the same for six rankings and does not grow with the format. This is a choice; there is no standard one.

## 6a. Sincere ballots as best replies to the sincere poll

A separate question on the same profiles: if everyone is expected to vote sincerely, how many voters would? The poll is the sincere one and nothing is iterated; a voter's best reply is computed as in Section 1, for beliefs from vague (s = 5) to sharp (s = 340). Where no ballot changes a voter's expected utility the rule for ties returns the sincere ballot, which shows no incentive, so such voters are counted apart. *(Computed: `scripts/information/sincerity_under_uncertainty.py`.)*

Share of sincere best replies among the voters whose ballot matters, for s = 5, 20, 85, 340:

| | Impartial culture | Spatial model |
|---|---|---|
| Plurality | 0.93, 0.93, 0.88, 0.82 | 0.91, 0.90, 0.86, 0.85 |
| Approval | 0.90, 0.86, 0.78, 0.69 | 0.63, 0.51, 0.51, 0.53 |
| Borda | 0.81, 0.80, 0.68, 0.53 | 0.60, 0.35, 0.24, 0.29 |
| Instant runoff | 0.91, 0.88, 0.83, 0.75 | 0.92, 0.87, 0.76, 0.74 |
| BTR-plurality | 0.89, 0.88, 0.82, 0.77 | 0.93, 0.94, 0.99, 1.00 |

- **The vaguer the beliefs, the more voters stay with the sincere ballot.** Under impartial culture this holds for every method, from s = 20 on without exception. With vague beliefs every pair of candidates may be the close one, and the ballot that serves all pairs is the sincere one; with sharp beliefs one pair carries the weight and the ballot is aimed at it.
- **There are two reasons for a sincere ballot, and they lie at opposite ends.** In the spatial model the sincere poll mostly has a clear winner. With sharp beliefs the ballot then matters for fewer than six voters in ten, and the others are sincere because nothing depends on it. Counting all voters, sincerity is lowest in between (approval: 0.63, 0.53, 0.65, 0.85). Indifference and uncertainty both leave the sincere ballot in place; the incentive to leave it is strongest when one race is known to be close.
- **The methods are not ordered by what the ballot can carry.** Plurality, whose ballot says least, has the most sincere best replies at the sincere poll, and Borda the fewest; the two methods with eliminations lie near plurality. This is the incentive of one voter against sincere others. What sincere ballots carry, and what the outcome is worth, are different questions (Sections 2 and 3; *The Honest Axis*).

Limits: one poll per profile, the sincere one, which is not at rest; 40 profiles per model; approval's sincere ballot is a convention. BTR-plurality in the spatial model goes against the first statement, and the reason was not looked for.

## 7. Open questions

1. More profiles and more starting polls, to turn the counts of Section 2 into frequencies with a known error; and exact fixed points in place of resting polls, which *Self-Confirming Polls as Fixed Points* computes for approval in a version of the model without sampling.
2. Four and more candidates. The supplementary vote and BTR-IRV differ from instant runoff and BTR-plurality only there, and the dark horses of Borda's corner need a fourth candidate.
3. The corners. As s grows approval's resting polls do not approach the corner's (Section 6). Which polls with a clear leader can be at rest, and under which beliefs (T) holds?
4. The graded reading of Section 6 and its relation to the tolerance of *Limits from Statistics and Coding*: is there a number per comparison that bounds the error of every rule reading the count?

## References

- Eggers, A. C. and Nowacki, T. (2024). Susceptibility to strategic voting: a comparison of plurality and instant-runoff elections. *Journal of Politics*. doi:10.1086/726943. Read in the version of 23 April 2023.
