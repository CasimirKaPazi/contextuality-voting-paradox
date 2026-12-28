# The Pair Lottery: Least Defeat and an Urn with Two Different Draws

*Working note. It starts from* Bounds on the Loss from Rankings, *where the worst loss of a lottery over all utilities that fit given rankings is its defeat share, and every maximal lottery has a defeat share of at most one half. The maximal lottery does not minimise the defeat share. The least that any lottery can guarantee is (m − 1)/(2m) with m candidates, exactly, and for two candidates the lottery that reaches it is the random ballot (Proposition 1). One lottery that reaches the bound for every m is the resting point of the urn of* An Urn with K Draws *when the two draws shown to a voter are required to be different candidates. We call it the pair lottery. It is unique, the urn comes to rest at it where the urn with any two draws circles the maximal lottery, and its defeat share is exactly half the chance that two draws from it differ (Proposition 2). It is consistent over electorates and gives nothing to a candidate whom all rank below another, and it is not independent of clones (Proposition 4). Propositions 1 to 4 are proved here and checked in Lean (`lean/Alignment/PairLottery.lean`), except the convergence of the motion in Proposition 2 (d) and item (e) of Proposition 4; the comparisons, monotonicity and manipulation are computed (`scripts/strategy/pair_lottery.py`). The name is ours. We did not find the rule in the literature; what we found nearest is in Section 7, and the search was short.*

## 1. The least defeat

There are n voters with strict rankings of m candidates. For candidates b and x, s(b ≻ x) is the share of voters who prefer b to x, and M_bx = s(b ≻ x) − s(x ≻ b) is the margin of b over x as a share of the electorate; M is skew-symmetric. The *defeat share* of a lottery p is D(p) = max_b Σ_x p_x s(b ≻ x), the largest expected share of voters who prefer some fixed candidate to the one drawn. For utilities between 0 and 1 that fit the rankings, the utility per voter that p loses against the best candidate is at most D(p) and comes arbitrarily close to it (*Bounds on the Loss from Rankings*, Lemma 1). Since s(b ≻ x) = (1 + M_bx)/2 for x other than b,

  D(p) = max_b (1 − p_b + (Mp)_b) / 2.

So a lottery with the least defeat share is an optimal strategy of the one who chooses p in the game where a challenger names b, the draw is x, and the challenger receives M_bx, less one if the draw is the challenger's own candidate. Without that last term the game is the one whose optimal strategies are the maximal lotteries.

**Proposition 1 (the least defeat).** (a) For every electorate there is a lottery p with D(p) ≤ (m − 1)/(2m).
(b) For the m rotations of one ranking of m candidates, held by equal shares of the voters, every lottery has D(p) ≥ (m − 1)/(2m). So (m − 1)/(2m) is the least loss that a rule on rankings can guarantee with m candidates: 1/4 for two, 1/3 for three, and one half only in the limit.
(c) For two candidates the lottery with the least defeat share is the random ballot: if a share s prefers a, it gives a the chance s, and D = s(1 − s).
*(Proved here. (a) and (b) hold with ties in the rankings as well. Computed for m = 2 to 5. Lean: `prop1a` with ties, from Proposition 2 (b); `prop1b` with one voter for each rotation; `prop1c`.)*

*Proof.* Write S for the matrix of the shares s(b ≻ x), with zeros on the diagonal. (a) By the minimax theorem the least value of max_b (Sp)_b over p is the largest value over lotteries q of min_x (qS)_x, and min_x (qS)_x ≤ qSq. In qSq each pair of different candidates b, x occurs with the weight q_b q_x (s(b ≻ x) + s(x ≻ b)) ≤ q_b q_x, so qSq ≤ (1 − Σ q_b²)/2 ≤ (1 − 1/m)/2. (b) Let q be uniform. For every candidate x, (qS)_x is 1/m times the number of candidates that a voter ranks above x, averaged over the voters, and over the rotations x stands at every place equally often, which gives (m − 1)/2. So the challenger secures (m − 1)/(2m) against every p. (c) With chances p and 1 − p for a and b, the two shares are (1 − p)s for the challenger a and p(1 − s) for b; one falls in p and the other rises, and they are equal at p = s. ∎

Part (c) is known in two neighbouring forms (Section 7). The maximal lottery of the same electorate is the sure a for s above one half, with D = 1 − s. So on a question with two sides, the rule that loses least in the worst case over intensities is the proportional share and not the majority, by the margin between s(1 − s) and min(s, 1 − s).

## 2. The pair lottery

Write A = M − I. For every vector z, z·Az = −|z|², since z·Mz = 0.

**Definition.** A *pair lottery* is a lottery p with (Mp)_b − p_b ≤ −|p|² for every candidate b. Since the average of the left side under p is p·Ap = −|p|², equality holds wherever p_b > 0. This is the condition for a symmetric equilibrium of the game in which two sides each name a candidate, the one who names a against b receives M_ab, and each loses one if they name the same candidate.

**Proposition 2.** (a) Every electorate has exactly one pair lottery.
(b) Its defeat share is D(p) = (1 − |p|²)/2: half the chance that two independent draws from p differ. So D(p) ≤ (m − 1)/(2m), the bound of Proposition 1.
(c) p is the pair lottery exactly when p is the point of the simplex of lotteries nearest to Mp. If every candidate has a positive chance, p is proportional to (I − M)⁻¹ 1.
(d) Consider the urn of *An Urn with K Draws* with the change that a voter is shown two different candidates: two draws from the urn, drawn again until they differ. The chance that her favourite of the two is a is μ_a (1 − μ_a + (Mμ)_a) / (1 − |μ|²), and the mean motion of the urn is

  μ_a′ = μ_a ((Mμ)_a − μ_a + |μ|²) / (1 − |μ|²).

From every start in which each candidate with a positive chance under the pair lottery is in the urn, the mean motion converges to the pair lottery.
*(Proved here. Computed: the formula of (b) and the projection of (c) on 4,000 profiles; the motion on a cycle of three, where the urn with any two draws keeps circling. Lean: `exists_pairL`, `pairL_unique`; `defeat_eq`, `defeat_le`, `defeat_bound`; `nearest_iff`, `full_support`; for (d) the chance, `meeting`, the inequality by which V falls, `motion_toward`, the convergence, `converges` in `lean/Alignment/PairMotion.lean`, and that the motion exists from every start but a sure candidate, where two different draws cannot be had, `exists_motion` and `exists_converges` in `lean/Alignment/PairMotionStart.lean`.)*

*Proof.* (a) The definition says q·Ap ≤ p·Ap for every lottery q, which is the condition for a symmetric equilibrium, and one exists by Nash's theorem for symmetric games. The minimax theorem is enough: p·Ap = −|p|², so q·Ap − p·Ap = q·Mp − q·p + |p|² is convex in p and linear in q and has a saddle point (p, q′); at it the value is at most q′·Aq′ − q′·Aq′ = 0, so q·Ap ≤ p·Ap for every q. If p and q are both pair lotteries, then q·Ap ≤ p·Ap and p·Aq ≤ q·Aq; adding the two gives (p − q)·A(p − q) ≥ 0, that is −|p − q|² ≥ 0. (b) D(p) = (1 + max_b (Ap)_b)/2 and the maximum is −|p|². (c) p is nearest to Mp exactly when (Mp − p)·(q − p) ≤ 0 for every lottery q, and Mp − p = Ap. With full support (I − M)p = |p|² 1, and I − M is invertible because z·(I − M)z = |z|². (d) Two different candidates a, b are shown with chance 2μ_aμ_b/(1 − |μ|²), and a voter drawn at random takes a with chance (1 + M_ab)/2; sum over b. Subtracting μ_a gives the motion, which is μ_a ((Aμ)_a − μ·Aμ) up to the positive factor. Let p be the pair lottery and V = Σ_a p_a log(p_a/μ_a). Without the factor, V′ = −(p − μ)·Aμ, and (p − μ)·Aμ = |p − μ|² + (p·Ap − μ·Ap) ≥ |p − μ|², the bracket being non-negative because p is an equilibrium. So V falls as long as μ is not p. It falls to 0: if V stayed above some ε > 0, μ would keep a distance from p, since V is continuous at p, and V would fall at least at a fixed rate and so below zero, while V ≥ |p − μ|²/4. The last inequality, from log x ≤ x − 1 at the roots of μ_a/p_a, also gives μ → p. The motion exists for all times: μ_a′ is a chance less μ_a, so μ_a′ ≤ 1 − μ_a and 1 − μ_a falls no faster than e^(−t), which keeps the denominator 1 − |μ|² away from 0 on every bounded stretch of time. ∎

The only difference from the urn of *An Urn with K Draws* with K = 2 and λ = 1, whose resting point is the maximal lottery, is whether a candidate can be drawn against itself. There, two equal draws make that candidate the decision, the motion is μ_a (Mμ)_a, and it circles the maximal lottery, which is why the urn of Brandl and Brandt (2024) needs mutations. Here a contest needs two candidates, the motion has the further term −μ_a + |μ|², which works against whatever is frequent in the urn, and the circling turns into an approach. In the form of Brandl and Brandt, where the ball of the losing candidate is relabelled with the winner, equal draws change nothing, and the difference lies elsewhere: there the winner gains at the cost of the loser, with the same mean motion μ_a (Mμ)_a, and here the decision takes the place of a ball drawn at random, so the winner gains at the cost of all in proportion. On the cycle 4 abc, 3 bca, 2 cab the urn with two different draws ends at (0.444, 0.333, 0.222) from two far starts, and the urn with any two draws still swings by 0.66 and 0.90 in a candidate's share after 200,000 steps of the mean motion. *(Computed.)*

## 3. Cases in closed form

**Proposition 3.** (a) Two candidates: the pair lottery is the random ballot.
(b) An electorate in which every ranking is one of the three rotations abc, bca, cab: the pair lottery is the random ballot.
(c) One candidate ahead of each of the others by the margin d, the others level with one another: its chance is 1/m + (1 − 1/m)·d.
(d) A candidate ranked first by everyone has chance one.
*(Proved here; checked on random cases. Lean: `prop3a` to `prop3d`, from the margins; (c) for d between 0 and 1.)*

*Proof.* (a) With p = (s, 1 − s) and M_ab = 2s − 1, both (Ap)_a and (Ap)_b equal −s² − (1 − s)². (b) Let the shares of abc, bca, cab be α, β, γ and p = (α, β, γ). Then M_ab = 1 − 2β and M_ac = 2α − 1, so (Mp)_a − p_a = β(1 − 2β) + γ(2α − 1) − α = 2β − 1 − 2β² + 2αγ, and adding α² + β² + γ² gives 2β − 1 − β² + (1 − β)² = 0. The same holds for b and c by turning the names. (c) With chance x for the one ahead and (1 − x)/(m − 1) for each other, equality of the two values of (Mp)_b − p_b reads d + 1/(m − 1) = x · m/(m − 1). (d) For p sure on a, every (Ap)_b is −1 = −|p|². ∎

So where only two candidates are in question, and on a pure cycle, the pair lottery is the proportional share. With a compromise it differs from both known lotteries:

| electorate | pair lottery, D | maximal lottery, D | random ballot, D |
|---|---|---|---|
| 60 ab, 40 ba | (0.600, 0.400), 0.240 | a, 0.400 | (0.600, 0.400), 0.240 |
| 40 abc, 25 bac, 35 cba | (0.342, 0.513, 0.145), 0.299 | b, 0.400 | (0.400, 0.250, 0.350), 0.468 |
| 50 abc, 50 cba | (0.333, 0.333, 0.333), 0.333 | any, up to 0.500 | (0.500, 0, 0.500), 0.500 |
| 4 abc, 3 bca, 2 cab | (0.444, 0.333, 0.222), 0.321 | (0.556, 0.111, 0.333), 0.444 | (0.444, 0.333, 0.222), 0.321 |
| 4 abc, 3 cba, 2 bac | (0.393, 0.492, 0.115), 0.295 | b, 0.444 | (0.444, 0.222, 0.333), 0.469 |

In the third row nobody ranks b first and nobody ranks it last. The random ballot gives it nothing, the pair lottery a third. In the second and fifth a candidate that beats both others gets about half, and not all. *(Computed. In these five the pair lottery also has the least defeat share.)*

## 4. Properties

**Proposition 4.** (a) *Consistency.* If two electorates have the same pair lottery, their union has it.
(b) *Pareto.* A candidate whom every voter ranks below some other candidate has chance zero.
(c) *Odds.* Let one voter move b up one place, past a, and let p and p′ be the pair lotteries before and after. Then p_a p′_b ≥ p_b p′_a: the odds of b against a do not fall. More exactly (2/n)(p_a p′_b − p_b p′_a) ≥ |p′ − p|².
(d) *Bounded influence.* For any two electorates on the same candidates, |p′ − p| ≤ |(M′ − M)p′|. A single such move of one voter shifts the lottery by at most 2/n in Euclidean distance.
(e) The rule treats voters alike and candidates alike and is continuous in the shares of the rankings.
*(Proved here. (a) on all electorates of three candidates with up to four voters; (b) on 3,727 cases; (c) on every case of Section 5. Lean: `consistency`, `pareto_voters`, `odds_voter`, `influence`, `influence_voter`; (e) is not stated there.)*

*Proof.* (a) For a fixed p the conditions (Mp)_b − p_b ≤ −|p|² are linear in M, and the margins of a union are the average of the margins of the parts, weighted by size. (b) Let all prefer a to b. Then M_ab = 1, and M_ax ≥ M_bx for every other x, so (Mp)_a − (Mp)_b ≥ p_a + p_b and (Ap)_a − (Ap)_b ≥ 2p_b. If p_b were positive, (Ap)_b would be the largest value and yet smaller than (Ap)_a. (c) and (d) By Proposition 2 (c), (q − p)·(p − Mp) ≥ 0 for every lottery q, and the same for p′ with M′. Take q = p′ in the first and q = p in the second and add: with z = p′ − p this gives z·(M′ − M)p′ ≥ |z|², using z·Mz = 0. That is (d), by the inequality of Cauchy and Schwarz. For the move in (c), M′ − M is 2/n at the place (b, a) and −2/n at (a, b), so (M′ − M)p′ has the entries (2/n)p′_a at b and −(2/n)p′_b at a, its length is at most 2/n, and z·(M′ − M)p′ = (2/n)(p_a p′_b − p_b p′_a) since p′·(M′ − M)p′ = 0. (e) The definition uses only M; continuity is (d). ∎

**What it does not have.**

- *Independence of clones.* With a against b and five voters each, both have one half. Replace b by b and c, with all voters divided on the order of the two: the chances are (0.342, 0.395, 0.263), so the two together have 0.658. If every voter ranks c below b, c gets nothing and nothing changes, by (b). When all margins are zero the pair lottery is uniform over the names. So the rule treats candidates as equal by name, and the bound (m − 1)/(2m) depends on the number of names in the same way. The maximal lotteries are the only rule with consistency in the sense of (a) and consistency with respect to components of similar alternatives (Brandl, Brandt and Seedig 2016, from the abstract), so a rule with (a) that is not that one has to fail here.
- *The Condorcet principle.* By Proposition 3 (a) and (c).
- *Resistance to strategy* from four candidates on: Section 5.

**More than two different draws.** If a voter is shown K different candidates from the urn and takes her favourite, K = 2 is the pair lottery and K = m is the random ballot exactly, since she is then shown every candidate. So beside the scale of *An Urn with K Draws*, from the maximal lottery to the random ballot, there is a second one that ends at the same place and starts at the pair lottery; for two candidates its two ends are the same rule. For 4 abcd, 3 bcda, 2 cdab, 2 dbac the resting points are (0.291, 0.398, 0.129, 0.182) for K = 2, (0.293, 0.353, 0.162, 0.192) for K = 3 and the random ballot (0.364, 0.273, 0.182, 0.182) for K = 4; the maximal lottery is (0.429, 0.429, 0, 0.143). *(Computed, one electorate. K = m is immediate.)*

## 5. What is computed

`scripts/strategy/pair_lottery.py`.

- **Pair lottery and least defeat.** On 1,500 random profiles each with 3, 4 and 5 candidates and 5 to 11 voters, the pair lottery has the least defeat share in 94%, 87% and 80%, and where it does not, its defeat share is higher by at most 0.020, 0.040 and 0.054. Mean defeat shares for 3, 4, 5 candidates: least 0.280, 0.313, 0.332; pair lottery 0.281, 0.314, 0.333; maximal lottery 0.384, 0.403, 0.414; random ballot 0.335, 0.397, 0.433.
- **Monotonicity.** That the chance of a candidate does not fall when one voter moves it up one place holds for three candidates on all electorates of up to six voters (5,532 moves), and held in all 2,322 moves on 150 random electorates of four candidates. It is not true in general: with dbca, cabd, dacb, bcad, dcab, the voter with dacb who moves c above a changes the lottery from (0.080, 0.160, 0.320, 0.440) to (0, 0.211, 0.316, 0.474), and c falls by 0.004. The odds of Proposition 4 (c) never fell.
- **Misreports.** For three candidates and up to six voters, no misreport of a single voter gives a lottery that is at least as good for every utility that fits her ranking and different (13,830 misreports). With four candidates there are such misreports: with the two voters abcd and cdba, the second, by reporting dcab, changes (1/3, 1/3, 1/3, 0) to (1/3, 0, 1/3, 1/3), moving the chance of b to d, which she prefers. The truth made d a candidate that both rank below c, and her report removes that. On 150 random electorates of four candidates this occurred in 4 of 17,802 misreports. For some utility that fits her ranking a voter can often gain, as under any rule that answers every change of a ballot with a change of the lottery; how much was not measured.
- **Consistency of the least-defeat lottery.** No violation among the 906 pairs of electorates of three candidates with up to four voters that share that lottery. No proof.

## 6. What this means

*(Interpretation.)*

- **Which measure favours which rule.** While the positions on a question are still open, majority is what every voter prefers to the random ballot (*When the Refusal of Takeover Is Forced*). Once the sides are known and only the intensities are not, the proportional share is the rule with the least worst loss (Proposition 1 (c)). The share is then not only the floor that is left to a side that is outvoted. For a question with two sides it is the best that rankings allow, and what improves on it has to bring in intensities, which is what consent does.
- **A resting point without mutations.** The first key question of the roadmap asks where play rests. The urn with any two draws has the maximal lottery as a centre that it circles. Asking for two different candidates is a small change of the process, and with it the urn rests, at another lottery. Whether a play of voters who answer polls has a corresponding variant was not examined.
- **Two parts of one game.** The payoffs M − I are a zero-sum part, which carries the cycle, and a part in which both sides lose together when they name the same candidate, which has a potential. The second part is what makes the motion settle. This is close to the division of *The Three Parts of a Game*, and was not computed in that note's terms.
- **The price is paid in names.** The rule is not independent of clones, and the guarantee itself counts names. This is the conflict of *Equality of Voters and Alternatives* again: the pair lottery keeps the equality of voters in a strong form (consistency, bounded influence) and treats alternatives as equal by name only.
- **Bounded influence.** One voter moves the lottery by at most 2/n. That what resists strategy is bounded influence per voter was the result of thread F of the roadmap. The pair lottery has bounded influence; whether this limits what a misreport can gain is not shown.

## 7. Related work

- **Additive distortion.** Kahng and Kehne (2022) study the same kind of worst case, the largest gap in total utility over utilities that fit the rankings, with each voter's utilities adding up to at most one, where here each utility is at most one. For two candidates they show that the random ballot is optimal with a gap of 1/4 per voter, which is Proposition 1 (c). For three or more candidates the best guarantee in their setting is open, between 5/18 and 11/27 per voter; the random ballot has (1 − 1/m)/2 there, and the optimal lottery for a given profile is computed by a linear programme. With utilities between 0 and 1 the answer is the closed form of Proposition 1, and the random ballot can lose nearly the whole scale when there are many candidates (all rank one candidate second and differ on the first). For the ratio of utilities in place of the gap, the random ballot is likewise the optimal rule for two candidates with utilities between 0 and 1 (Ebadian and others 2022, as their text is quoted in a search result). *(Read in extracts. We did not find Proposition 1 (a) and (b) stated; the proof is the standard one for stable lotteries with one draw, with the diagonal kept.)*
- **The urn.** Brandl and Brandt (2024) for two draws: the losing ball is relabelled with the winner, and the process approximates a maximal lottery. The urn of Proposition 2 (d) differs from it as said after that proposition. *(Abstract and the description of the process.)*
- **Stable games.** That a game with z·Az < 0 for every z ≠ 0 of sum zero has one equilibrium which attracts under the replicator motion is known (Hofbauer and Sandholm 2009 †); the proof of Proposition 2 (d) is the usual one and is given in full.
- **Scores from all paths.** (I − M)⁻¹ 1 has the form of Katz's index for the matrix of margins: one for every candidate, plus its margins, plus the margins against those weighted by theirs, and so on (Katz 1953 †). We did not find it used for margins of an electorate.
- **Quantal response equilibrium.** By Proposition 2 (c) the pair lottery is the equilibrium of the game of margins with a penalty |p|²/2 on the lottery. With the entropy in place of the squares it is the logit equilibrium, which reaches the bound of Proposition 1 as well when its sharpness is m (*What Smoothing Keeps of the Maximal Lottery*, `what-smoothing-keeps.md`, Proposition 4).
- *Not found:* the pair lottery, the urn with different draws, or a maximal lottery with a penalty of this kind. Four searches, in December 2026; absence from them is weak evidence.

## 8. What is not shown

- Whether the least-defeat lottery is consistent, and what distinguishes the profiles on which it differs from the pair lottery (in those, some candidate outside the support of one of the two is the strongest challenger).
- Monotonicity and the absence of misreports that are better for all utilities, for three candidates and any number of voters. Both are computed up to six voters.
- Convergence of a finite urn with two different draws. Only the mean motion is treated.
- The scale of K different draws beyond one electorate, and whether its resting points are unique.
- Rankings with ties. Proposition 1 (a) and (b) hold as they stand. For the pair lottery the definition can be kept with M; its defeat share is then at most (1 − |p|²)/2.
- How much a voter can gain at most by a misreport. Proposition 4 (d) bounds the change of the lottery, not her gain.

## For Lean

Checked in `lean/Alignment/PairLottery.lean`: Proposition 1; Proposition 2 (a) to (c), with existence from the minimax theorem; Proposition 3; Proposition 4 (a) to (d). Proposition 1 (a) is taken there from the bound of Proposition 2 (b). Open: the convergence in Proposition 2 (d), which needs a differential equation, and Proposition 4 (e).

## References

Entries marked † are cited from memory.

- Brandl, F. and Brandt, F. (2024). A natural adaptive process for collective decision-making. *Theoretical Economics* 19, 667–703. Abstract and the description of the process.
- Brandl, F., Brandt, F. and Seedig, H. G. (2016). Consistent probabilistic social choice. *Econometrica* 84, 1839–1880. Abstract.
- Ebadian, S., Kahng, A., Peters, D. and Shah, N. (2022). Optimized distortion and proportional fairness in voting. *Proceedings of EC 2022*; arXiv:2205.15760. One sentence, from a search result.
- Hofbauer, J. and Sandholm, W. H. (2009). Stable games and their dynamics. *Journal of Economic Theory* 144, 1665–1693. †
- Kahng, A. and Kehne, G. (2022). Worst-case voting when the stakes are high. *Proceedings of AAAI 2022*. Read in extracts: the assumption on utilities, the case of two alternatives, the bounds and the open problems.
- Katz, L. (1953). A new status index derived from sociometric analysis. *Psychometrika* 18, 39–43. †
- *Bounds on the Loss from Rankings*; *An Urn with K Draws*; *When the Refusal of Takeover Is Forced*; *The Three Parts of a Game*; *Equality of Voters and Alternatives* (working notes, this repository).
