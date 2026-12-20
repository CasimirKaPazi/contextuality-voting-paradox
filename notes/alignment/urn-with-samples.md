# An Urn with K Draws: between the Random Ballot and the Maximal Lottery

*Working note. It follows a question left open in* Runs, Models and Grounds of a Loop, *Section 3: which lottery a process approaches depends on what each stage answers. Here one family of processes is looked at, an urn of past decisions from which a voter is shown K draws and takes her favourite. It has two dials, the number K of draws and the weight λ of the past in what is shown. At its corners stand three known rules: the proportional Borda lottery (two draws, no past), the maximal lottery (two draws, the whole past) and the random ballot (many draws, where the past plays no part). Between the maximal lottery and the random ballot the resting points are stable lotteries in the sense of Cheng, Jiang, Munagala and Wang (2020). The identities and the limits are proved here by hand; uniqueness, attraction and the path in λ are computed. With a random number of draws the resting points are the random-size stable lotteries of Shah (2026), by the same argument (Proposition 3). Propositions 1 to 3 are checked in Lean (`lean/Alignment/UrnDraws.lean`), except that an equilibrium exists. The process for K = 2 is that of Brandl and Brandt (2024) in the mean; that stable lotteries run from the maximal lottery to the random ballot is in the literature. What may be new is the process for K ≥ 3 and that it comes to rest without mutation; one search found no source.*

## 1. The process

Voters have strict rankings of m alternatives. A lottery μ over the alternatives is kept, the urn. At each step:

1. a voter is drawn at random;
2. she is shown K draws from ν = λμ + (1 − λ)u, where u is the uniform lottery;
3. the one she likes best among them is the decision of this step;
4. the urn moves a little towards the decision.

Write F_K(p)_a for the chance that the favourite among K draws from p, for a voter drawn at random, is a. In the mean the urn follows

  μ′ = F_K(λμ + (1 − λ)u) − μ.

With λ = 0 the urn is not used. With λ = 1 the voter sees only what was decided before. A step answers the frequencies of all earlier decisions, as the play of *The Leader Rule with Memory as Fictitious Play* does, and not the last decision alone.

## 2. The game behind it

Let K players each name an alternative. A voter drawn at random takes her favourite among the names, and the player who named it wins; players with the same name share. Let W_a(p) be the chance of winning for a player who names a when the other K − 1 names are drawn from p.

**Proposition 1.** (a) F_K(p)_a = K · p_a · W_a(p). So Σ_a p_a W_a(p) = 1/K, and for λ = 1 the mean motion of the urn is μ_a′ = μ_a (K·W_a(μ) − 1): an alternative grows in the urn exactly when naming it against the urn wins more often than one time in K. This is the replicator equation of the game.
(b) A lottery p is a symmetric equilibrium of the game exactly when W_a(p) ≤ 1/K for every a. One exists, and it is a resting point of the urn for λ = 1.
*(Proved. Lean: `prop1a`, `total_win`, `motion`, `prop1b`, `rests`; the existence is `exists_eq` in `lean/Alignment/UrnEquilibrium.lean`, from a covering lemma for the simplex proved in `lean/Alignment/SimplexCover.lean`. There (a) is shown without the binomial sum: the favourite among K draws is one of the draws, and each of the K draws is equally often the one that is a and wins. The sum is `binomial`.)*

*Proof.* (a) For a voter for whom the alternatives below a have weight w under p, the favourite among K draws is a when all draws are a or below and not all are below: (w + p_a)^K − w^K. The player naming a wins against i others naming a and K − 1 − i naming something below, with share 1/(i + 1): Σ_i C(K − 1, i) p_a^i w^(K−1−i)/(i + 1) = ((w + p_a)^K − w^K)/(K p_a). Average over the voters. (b) Against p every name wins at most as often as the average, which is 1/K by (a). Existence is Nash's theorem for symmetric games. ∎

**Proposition 2.** Let p be a symmetric equilibrium of the game of K namers.
(a) For K = 2, p is a maximal lottery, and every maximal lottery is such an equilibrium.
(b) For every K, K − 1 draws from p are a stable lottery: for every alternative a, the expected share of voters who prefer a to each of K − 1 draws from p is at most 1/K.
(c) As K grows, p approaches the random ballot. Precisely, if a is the first choice of a share t_a of the voters, then p_a ≥ t_a − 1/K for every K, so p_a differs from t_a by at most (m − 1)/K; and if t_a > 0 and K > 2/t_a, then p_a ≥ t_a (1 − (1 − t_a/2)^K).
*(Proved. Lean: `prop2a`, `prop2b`, `prop2c`, `prop2c_dist`, `prop2c_note`.)*

*Proof.* (a) W_a(p) = Σ_b p_b s(a, b), where s(a, b) is the share preferring a to b and s(a, a) = ½. Then W_a ≤ ½ for all a says Σ_b p_b (s(a, b) − s(b, a)) ≤ 0 for all a, which is the definition of a maximal lottery. (b) The share who prefer a to all of K − 1 draws is the chance that a namer of a wins alone, which is at most W_a(p). (c) A namer of a wins at least when the voter has a on top, sharing with the others who named a: W_a ≥ t_a (1 − (1 − p_a)^K)/(K p_a) if p_a > 0, and W_a ≥ t_a if p_a = 0. With W_a ≤ 1/K this excludes p_a = 0 once K > 1/t_a and gives p_a ≥ t_a (1 − (1 − p_a)^K). By Bernoulli's inequality (1 − x)^K (1 + Kx) ≤ (1 − x²)^K ≤ 1, so 1 − (1 − x)^K ≥ Kx/(1 + Kx). With x = p_a > 0 this gives 1 + K p_a ≥ K t_a, which is p_a ≥ t_a − 1/K; for p_a = 0 it says t_a ≤ 1/K, which was shown. The t_a sum to one, as the p_a do, so p_a ≤ t_a + (m − 1)/K. For K > 2/t_a, p_a ≥ t_a/2, and put back in this gives the last bound. ∎

So the number of draws runs from the maximal lottery to the random ballot through stable lotteries. That stable lotteries interpolate between these two rules is stated in the survey of Charikar, Ramakrishnan and Wang (2026); there they are defined by an inequality and are equilibria of a zero-sum game between one attacker and a committee. The equilibrium of K namers picks one of them, in product form, and comes with a process.

**The static corner.** With λ = 0 the decision has the law F_K(u). For K = 2 this is the proportional Borda lottery (Brandl and Brandt 2024, Remark 5, for an urn that is never changed). For large K it is the random ballot again, as soon as every alternative is likely to be among the draws. *(Proved; immediate.)*

| | λ = 0 (the past not used) | λ = 1 (only the past) |
|---|---|---|
| K = 2 | proportional Borda | maximal lottery |
| K between | favourite of K uniform draws | equilibrium of K namers, a stable lottery |
| K large | random ballot | random ballot |

**A random number of draws.** Let the number K of names be drawn from a distribution ρ on finitely many values from 2 on, known to the namers, and let W_a(p) now be the chance of winning for one who names a, averaged over K, when the other K − 1 names are drawn from p.

**Proposition 3.** (a) Σ_a p_a W_a(p) = E[1/K] for every p, and a symmetric equilibrium exists: a lottery p with W_a(p) ≤ E[1/K] for every a.
(b) Let p be such an equilibrium and D = K − 1. For every alternative a, the expected share of voters who prefer a to each of D draws from p is at most E[1/(D + 1)]. This is the defining inequality of a random-size stable lottery (Shah 2026, Definition 3).
(c) The urn in which a voter is shown K draws, K with chances π(K), has at λ = 1 the mean motion μ_a′ = μ_a (E_π[K · W_a^K(μ)] − 1), where W^K is the chance of winning among exactly K names. Its resting points of the kind in (a) are the equilibria of the namers' game with ρ(K) proportional to K · π(K).
*(Proved; checked on 40 random profiles with the distribution of Shah's rule, `scripts/strategy/urn_random_draws.py`. Lean: `prop3a` to `prop3c`, existence `exists_random`.)*

*Proof.* (a) For a given K, the K names are drawn alike and one of them wins, shares counted, so the chances of winning add up to one and the average over a drawn from p is 1/K; average over K. Existence is Nash's theorem for symmetric games, and at an equilibrium no name wins more often than the average. (b) The share who prefer a to all of D draws is the chance that a namer of a wins alone, which is at most W_a(p). (c) Proposition 1 (a) for each K, averaged with π. A resting point with μ_a > 0 has E_π[K · W_a^K] = 1; divided by E_π[K] this reads E_ρ[W_a^K] = E_ρ[1/K]. ∎

So the lotteries of that paper exist by a symmetric equilibrium, in the product form, and come with a process. There the existence is by the minimax theorem, and the inequality is asked without the shares of equal names, so the equilibrium satisfies slightly more. The rule with the best bound found there draws D = 1, 2, 32 with chances 19/73, 35/146 and 1/2. For the urn this means that a voter is shown 2, 3 or 33 draws with chances 0.578, 0.355 and 0.067: the two descriptions weight the numbers differently, because a namer is more often one of many. *(Computed.)*

*Remark.* With G(x) = E_π[x^K], the chance that the favourite of the voter's draws is a is G(w + p_a) − G(w), where w is the weight under p of what she ranks below a. For any increasing function g on [0, 1] with g(0) = 0 and g(1) = 1 the same expression is the chance that a voter takes the alternative found at a height u in her own ranking of the urn, counted from the bottom by weight, with u drawn with distribution function g; K draws are the case g(x) = x^K. The rule with the best bound known for the metric distortion is reported to replace the generating function by such a g (Cai and others 2026, as described by Shah; we have read only its abstract). Whether its lotteries are the resting points of the urn with heights is not checked. *(The identity is immediate; the rest is a question.)*

## 3. What is computed

`scripts/strategy/urn_with_samples.py`.

- **One equilibrium.** On 200 random profiles (three or four alternatives, three to nine voters) and K = 2, 3, 4, 6 the search finds exactly one symmetric equilibrium each time. Whether it is unique in general for K ≥ 3 is open. For K = 2 it is the maximal lottery, unique for an odd number of voters.
- **It attracts for K ≥ 3.** In every one of these profiles in which the equilibrium for K ≥ 3 has more than one alternative (127, 183 and 194 of 200 for K = 3, 4, 6), it attracts in the mean motion at λ = 1 on its own face. For K = 2 it is neutral where it has more than one alternative: the motion circles it, which is why the urn of Brandl and Brandt needs its mutations. A finite urn of 3000 balls without mutation stays at the equilibrium for K = 3 and K = 5 to within 0.006 in 600 000 steps on a cycle of three; for K = 2 with mutation at rate 0.02 it stays within 0.03 of the maximal lottery.
- **The path in λ.** For λ < 1 the search finds one resting point and it attracts. For K = 2 it runs from proportional Borda to the maximal lottery as λ goes to one, not on a straight line: on the cycle below the share of the first alternative passes above its value in the maximal lottery on the way.

Two electorates of nine voters, shares of a, b, c:

| | cycle: 4 abc, 3 bca, 2 cab | b beats both and has fewest first places: 4 abc, 3 cba, 2 bac |
|---|---|---|
| K = 2 (maximal lottery) | 0.556, 0.111, 0.333 | 0, 1, 0 |
| K = 3 | 0.545, 0.195, 0.259 | 0.333, 0.667, 0 |
| K = 4 | 0.530, 0.249, 0.222 | 0.465, 0.343, 0.193 |
| K = 5 | 0.516, 0.282, 0.202 | 0.493, 0.247, 0.260 |
| K = 8 | 0.481, 0.321, 0.199 | 0.479, 0.203, 0.318 |
| K = 20 | 0.446, 0.333, 0.221 | 0.446, 0.221, 0.333 |
| random ballot | 0.444, 0.333, 0.222 | 0.444, 0.222, 0.333 |

In the second electorate a Condorcet winner is chosen for certain with two draws, two times in three with three, and about as often as it is a first choice from eight draws on.

## 4. What the two dials are

*(Interpretation.)*

- **The number of draws is how much is compared at once.** With two draws a decision is a contest of two and only majorities between pairs count. With many draws the voter nearly always finds her first choice among them and only first choices count. So the scale from the maximal lottery to the random ballot is a scale from "what beats what" to "what is liked best", and with it from the rule that is efficient and can be manipulated to the rule that cannot be manipulated and gives every share of voters its share (*The Floor and the Open Question*, Section 4).
- **The weight of the past is how much the choices on offer are themselves the outcome of earlier decisions.** Without the past the alternatives are offered evenly and the rule counts all comparisons alike (Borda). With the past only those are offered that have won before, and the comparisons are weighted by the lottery itself; the resting point is a fixed point of that weighting, which is what makes it an equilibrium.
- **Where the past plays no part.** For many draws the two columns of the table agree. A voter who is shown everything does not need to know what was decided before. In this sense the random ballot is the rule without memory, and the maximal lottery the rule in which memory does all the work: it is the opposite corner, two draws and only the past.
- **The leader rule** sits on the line K = 2. A poll names two candidates and every voter answers the pair. Its variants with less memory (*The Leader Rule without Its Assumptions*: the latest poll, the last ten, fading) leave the maximal lottery, and none of them goes towards the random ballot; with the latest poll alone the play follows the largest defeat of each leader. This agrees with the table: the random ballot is not reached by forgetting but by comparing more at once. A poll that names more than two candidates would be the corresponding variant of the leader rule; it was not tried.

## 5. Draws from where the urn is heading

For two draws and λ = 1 write g = Mμ for the scores from the urn, g_a = Σ_b μ_b (s(a, b) − s(b, a)) = 2W_a(μ) − 1, so that the mean motion of Proposition 1 is μ_a′ = μ_a g_a and a maximal lottery is a lottery p with Mp ≤ 0. Let p be a maximal lottery and D(μ) = Σ_a p_a log(p_a/μ_a) the divergence of the urn from it. Take p to give every alternative a chance, so that Mp = 0. Under the mean motion D does not change, since D′ = −Σ_a p_a g_a = −pᵀMμ = 0: the urn circles around the maximal lottery and does not approach it. In steps of size ε it moves slowly away: the change of D in one step is −Σ_a p_a log(1 + ε g_a), which is positive unless μ is a maximal lottery, by the concavity of the logarithm, and close to (ε²/2) Σ_a p_a g_a². This is known for the replicator equation in games of opposed payoffs and for multiplicative weights (Bailey and Piliouras 2018 for the second; Legacci and others 2024, Theorem 2, for the return of the paths). Brandl and Brandt hold the urn near the maximal lottery by mutations.

Now let the two draws come, not from the urn, but from the lottery the urn is heading for: ν = μ + δμ′, that is ν_a = μ_a (1 + δ g_a), with a number δ between −1 and 1. For δ > 0 this is a poll corrected by its trend; for δ < 0 it is an old poll. The urn moves towards the decision as before, so in the mean μ′ = F_2(ν) − μ.

**Proposition 4 (looking ahead).** (a) Every maximal lottery is a resting point for every δ.
(b) D′ = −(δ pᵀMμ + pᵀMν + δ Σ_a p_a g_a (Mν)_a), and pᵀMμ ≥ 0, pᵀMν ≥ 0.
(c) Let p give every alternative a chance, with least weight π, and S = Σ_a p_a g_a². For 0 < δ < √π

  D′ ≤ −δ (1 − δ/√π) S,

and S = 0 only at maximal lotteries. So from every start that gives every alternative a chance the urn approaches the set of maximal lotteries, and p when it is the only one.
(d) For p as in (c) and small δ of either sign, D′ = −δS + O(δ²): with draws from where the urn was, the urn moves away from the maximal lottery.
(e) In steps of size ε the change of D is (ε²/2 − εδ) S up to terms of third order in ε and δ near p. Looking ahead by more than half a step is what is needed.
*(Proved, (e) as the expansion to second order; computed, `scripts/strategy/urn_looking_ahead.py`: the identity (b) to 10⁻¹⁵ and the bound (c) on 8000 random cases; the bound held also where some alternative has no weight in p, with π the least weight on the support, which is not proved; in 20 electorates without a Condorcet winner, with δ = ½√π the divergence fell from 0.80 on average to below 10⁻⁵ and never rose, with δ = 0 it stayed or rose, and with δ = −½√π it rose in all. Not in Lean.)*

*Proof.* (a) At a maximal lottery p the scores vanish where p has weight, so ν = p and F_2(p) = p. (b) F_2(ν)_a = ν_a (1 + (Mν)_a), so μ_a′/μ_a = (1 + δ g_a)(1 + (Mν)_a) − 1 = δ g_a + (Mν)_a + δ g_a (Mν)_a, and D′ = −Σ_a p_a μ_a′/μ_a. For every lottery q, pᵀMq = −qᵀMp ≥ 0. (c) With every alternative in the support, Mp = 0 and the first two terms vanish. Mν = g + δ M(μ∘g), where μ∘g has the entries μ_a g_a. Every entry of M(μ∘g) is at most max |g_a| ≤ √(S/π) in size, and Σ_a p_a |g_a| ≤ √S, so the last term of (b) is at least δS − δ² S/√π. S = 0 means Mμ = 0, which makes μ a maximal lottery. The sets D ≤ c are closed, lie inside the simplex away from its boundary, and are not left; on them D falls as long as S > 0. (d) is read off (b) with Mp = 0. (e) The change of D in a step is −Σ_a p_a log(1 + ε μ_a′/μ_a) = ε D′ + (ε²/2) Σ_a p_a (μ_a′/μ_a)² − …, and μ_a′/μ_a = g_a to first order. ∎

So the maximal lottery, which the plain urn only circles, is where an urn rests whose voters are shown candidates in proportion to where the decisions are going. Nothing else is changed: two draws, a voter's honest choice between them, no mutation and no list of past polls. What is added is the trend, which is one earlier state of the urn. In the terms of *The Maximal Lottery as a Model of a Loop*, Proposition 7: from the standpoint μ the game of margins is a part that pushes, with the scores g, and a part that goes around; the plain urn follows the push and is carried around by it; looking ahead adds a motion towards the standpoint from which nothing pushes, at the rate δ times the mean square of the scores.

*What is known.* That a forecast of the others' play brings fictitious play and the replicator motion to rest at mixed equilibria is the derivative action of Shamma and Arslan (2005) and the anticipatory replicator dynamics of Arslan and Shamma (2006). For learning in steps it is the extrapolation of Legacci and others (2024, Theorem 4), which converges in every harmonic game, and the optimistic multiplicative weights of the literature on games of opposed payoffs. The game of margins is harmonic from its maximal lottery (Proposition 7 there), so the statement of Proposition 4 is a case of what these give, in the form of the urn, with the computation of the rate; it is not claimed as new. *(Of these, Legacci and others was read; the others are cited by their abstracts and by later papers.)*

*For the first key question.* The play of the leader rule reaches the maximal lottery only in the frequencies of all past leaders, and no poll is at rest. Here the state itself rests, and it is a lottery, not a poll with one leader: what a voter is shown is drawn from it. The memory is the urn, which changes slowly, and one earlier state for the trend. The leader rule itself is not repaired this way: a voter who answers the leader that the latest poll predicts, with no urn, still goes around the cycle. Not examined: the urn with a finite number of balls, where the step is one ball and the trend has to be estimated from two counts; voters who are shown the trend and answer it otherwise than by their honest choice.

## 6. What is not shown

- Uniqueness of the equilibrium for K ≥ 3, and attraction in general. Both are computed on small profiles only.
- Convergence of the urn with a finite number of balls. Brandl and Brandt prove it for K = 2 with mutations. For K ≥ 3 only the mean motion was looked at, and one simulation.
- What a voter gains by not taking her favourite among the draws. For K = 2 the choice between two draws is the only place where she acts and she has no reason to misreport a pair at one step, but she can gain by steering the urn; for large K the rule is the random ballot, where she cannot gain. Whether the room for manipulation shrinks with K all the way was not examined.
- Draws that have to differ. If the voter is shown two different candidates, the urn rests at another lottery and no longer circles; with K different candidates the scale runs from that lottery to the random ballot (*The Pair Lottery*, `pair-lottery.md`, Proposition 2 and Section 4).
- Efficiency along the scale. The second electorate shows a Condorcet winner losing weight from K = 3 on.
- The relation to the loop frame is only this: the urn is a run whose stages answer the average of the earlier stages, and its resting point is a lottery that the answering leaves in place (*Runs, Models and Grounds of a Loop*, Section 3). No statement about loops is made here.

## References

- Arslan, G. and Shamma, J. S. (2006). Anticipatory learning in general evolutionary games. *Proceedings of the 45th IEEE Conference on Decision and Control*, 6289–6294; Shamma, J. S. and Arslan, G. (2005). Dynamic fictitious play, dynamic gradient play, and distributed convergence to Nash equilibria. *IEEE Transactions on Automatic Control* 50(3), 312–327. Abstracts and citations only.
- Bailey, J. P. and Piliouras, G. (2018). Multiplicative weights update in zero-sum games. *Proceedings of the 2018 ACM Conference on Economics and Computation*, 321–338. Cited after later papers, not read.
- Brandl, F. and Brandt, F. (2024). A natural adaptive process for collective decision-making. *Theoretical Economics* 19(2), 667–703. Read for the process, the role of the mutation rate, the replicator equation (its Section 5.2) and Remark 5.
- Cai, Z., Frank, F., Hastings, J., Ramakrishnan, P., Wang, K. and Ye, Q. (2026). Stable voting rules on the edge of optimal metric distortion. arXiv:2609.08259. Abstract only.
- Charikar, M., Ramakrishnan, P. and Wang, K. (2026). A game theory toolkit for voting rules. *ACM SIGecom Exchanges* 24(1), 77–98. Read for the definition of stable lotteries (its Theorem 2.2), the product form and the limit of large k.
- Cheng, Y., Jiang, Z., Munagala, K. and Wang, K. (2020). Group fairness in committee selection. *ACM Transactions on Economics and Computation* 8(4). Cited after the survey, not read.
- Legacci, D., Mertikopoulos, P., Papadimitriou, C., Piliouras, G. and Pradelski, B. (2024). No-regret learning in harmonic games: extrapolation in the face of conflicting interests. arXiv:2412.20203. As read for *The Maximal Lottery as a Model of a Loop*.
- Laslier, B. and Laslier, J.-F. (2017), on an urn with three draws, and Grilli, J. et al. (2017), on the replicator equation for triples. Cited after Brandl and Brandt, not read; their rule for three draws picks the one that beats both others and is not the rule of this note.
- Shah, N. (2026). Draw, then draw: the metric distortion of random-size stable lotteries. Manuscript, cs.toronto.edu/~nisarg/papers/metric-distortion.pdf, as of 14 December 2026. Read in extracts: the definition, the two theorems and the distribution of the rule.
- *Runs, Models and Grounds of a Loop*; *The Leader Rule with Memory as Fictitious Play*; *The Leader Rule without Its Assumptions*; *The Floor and the Open Question*; *The Maximal Lottery as a Model of a Loop* (working notes, this repository).
