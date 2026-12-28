# What Smoothing Keeps of the Maximal Lottery

*Working note. The maximal lottery is the equilibrium of the game of majority margins between players who always take what is best. Quantal response equilibrium (McKelvey and Palfrey 1995) lets better choices be only likelier. This note asks which results on the maximal lottery survive that change, which are lost and which appear only then. The maximal lottery stays the point of reference; nothing here is meant to take its place. The class used is that of a penalty on lotteries: a player maximises the margin less a noise t times the penalty. Logit is the case of the entropy, and* The Pair Lottery *is the case of the squares. In this class there is always exactly one resting lottery, and as the noise goes to zero it tends to the maximal lottery with the least penalty (Propositions 1 and 2). Consistency over electorates and the equality of opposite voters, which the maximal lottery has together, come apart: the first needs margins as shares, the second margins as counts (Proposition 3). With the right amount of noise the smoothed lottery guarantees the least loss that rankings allow, (m − 1)/(2m), where the maximal lottery guarantees one half (Proposition 4). What is lost is the certainty of a Condorcet winner and, for every penalty that treats candidates alike, the independence of clones, for entropy by an exact factor (Propositions 5 and 7). Propositions 1 to 5 and 7 and the first half of 6 are proved here and checked in Lean (`lean/Alignment/SmoothedLottery.lean`), with the exceptions named at each; Proposition 8 is proved here only. Computations: `scripts/strategy/smoothed_lottery.py`. Section 9 is interpretation.*

## 1. Two things that can be smoothed

There are m candidates, and M_xy is the margin of x over y, as a share of the electorate unless said otherwise. (Mp)_x is the margin of x against a lottery p. A lottery is maximal when no (Mp)_x is positive.

Two players each name a candidate, and the one whose candidate a majority prefers is paid the margin. The maximal lotteries are the equilibria of this game. It is this game that is smoothed here.

That is not the smooth model of *Self-Confirming Polls as Fixed Points*. There the voters are the players and it is their belief about a poll that is spread out; what they come to is a poll with one leader, and the maximal lottery appears as their belief about ties. The two should be kept apart: a statement below is about a contest between candidates and not about voters who make mistakes.

## 2. The class

**Definition.** Let P be a continuous convex function on the lotteries, the *penalty*, and t > 0 the *noise*. The **smoothed lottery** is a lottery p with

  q·Mp − t P(q) ≤ p·Mp − t P(p) for every lottery q.

Since p·Mp = 0, the right side is −t P(p). Two cases:

- **Logit.** P(p) = Σ p_x log p_x and t = 1/β: then p_x is proportional to exp(β (Mp)_x).
- **Squares.** P(p) = |p|²/2 and t = 1: this is the pair lottery. *(Its Proposition 2 (c) in other words. Lean, `pairL_smooth`.)*

**Proposition 1.** (a) For every electorate and every noise there is a smoothed lottery. (b) If P is strictly convex there is only one. *(Proved here; Lean, `exists_smooth`, `smooth_unique`, and for logit `logit_smooth`, `exists_logit`, `logit_unique`. For logit with any reference lottery both are known: Munos and others 2023, Proposition 1.)*

*Proof.* (a) The function y·Mx − t P(y) + t P(x) is convex in x and concave in y and has a saddle point; at it the condition holds, since the function vanishes for x = y. (b) Let p and q both satisfy the condition, and h be the lottery halfway between them. Then h·Mp = ½ q·Mp and h·Mq = ½ p·Mq = −½ q·Mp. Adding the two conditions for h gives 2P(h) ≥ P(p) + P(q), against strict convexity unless p = q. ∎

So there are no ties, for any number of voters, and no tie-breaker is needed. The conditions on Pfaffians in *Equality of Voters and Alternatives*, Section 5, have no counterpart. For logit every candidate has some chance, so the statements on odd supports have none either.

**Weaker conditions.** *Regular* quantal response equilibrium asks of the response only that every option has a chance, that it is continuous, that an option's chance rises with its payoff, and that better options are likelier (Goeree, Holt and Palfrey 2005). *Symmetric* quantal response equilibrium asks in addition that all players respond alike, that only differences of payoffs count, and that labels do not (Friedman and Mauersberger 2022). A resting lottery exists for both, by Brouwer's theorem. Uniqueness is another matter.

*Example (regular, with two resting lotteries).* Let a beat b by 4 voters to 1, so by 0.6. Let the chances be in the proportion f(margin of a) : f(margin of b), with f rising through the values f(−0.48) = 1, f(−0.40) = 2.1, f(0.12) = 4, f(0.20) = 4.2. This response is regular and blind to names. The lotteries (2/3, 1/3) and (4/5, 1/5) both answer themselves: 4.2 : 2.1 is 2 : 1, and 4 : 1 is 4 : 1. *(Proved; the arithmetic is checked in Lean, `two_rests`. With the f of the script, a smooth curve through these values, a third lies between them: computed.)*

So regularity does not give a rule. What uniqueness uses is that the response is monotone as a whole: (p − q)·(g − g′) > 0 when p ≠ q answer the payoffs g and g′. A strictly convex penalty gives this. Under symmetric quantal response equilibrium two candidates have one resting lottery, since only the margin between them counts; for three or more we have no proof and no example. The pair lottery is in neither class, since it can give a candidate no chance. So the class of penalties is used here, and what is special to logit is marked.

**The unit of the margins.** Maximal lotteries do not change when all margins are doubled. No smoothing has this property: a response that is continuous and does not change with the unit of the margins is constant. *(Proved here: it takes the same value along g, g/2, g/3, … and so the value at zero. Lean, `scale_const`.)* Every smoothing has a unit in which margins are measured, and Section 4 shows what depends on it.

## 3. Little noise

**Proposition 2.** Let p be a smoothed lottery with noise t.
(a) P(p) ≤ P(q) for every maximal lottery q.
(b) The margin of a candidate b against p is at most t (P(sure b) − P(p)). For logit that is at most (log m)/β.
(c) With more noise the penalty P(p) does not rise.
(d) As t goes to zero, every limit is a maximal lottery of least penalty. If P is strictly convex there is one such lottery, and p tends to it.
*(Proved here; Lean, `least_penalty`, `margin_le`, `penalty_mono`, `limit`; the last sentence of (d) follows by compactness. For logit (b) is known, Vojnović 2026, Corollary 4.3. Computed: 150 electorates of even size, 90 of them with several maximal lotteries; the distance from the maximal lottery of largest entropy, found from the corners of the set of maximal lotteries, is at most 0.041, 0.007 and 0.001 at β = 300, 3000 and 30,000.)*

*Proof.* (a) The condition for q reads q·Mp − t P(q) ≤ −t P(p), and q·Mp = −p·Mq ≥ 0 because q is maximal. (b) Take the sure b for q. (c) Add the condition of p for p′ and that of p′ for p; the margins cancel, and (t′ − t)(P(p′) − P(p)) ≤ 0 remains. (d) By (b) no margin against the limit is positive, and by (a) its penalty is least. ∎

Where the maximal lottery is unique, every penalty leads to it, and the penalty matters only at a noise above zero. Where there are several, the penalty chooses: the largest entropy for logit, the smallest sum of squares for the pair lottery's penalty. In the cycle of four of *The Maximal Lottery as a Model of a Loop*, Section 4, both choose the uniform lottery, the one that goes around the cycle fastest.

This choice does not replace "the voter votes again" as a tie-breaker. A strictly convex penalty that treats candidates alike is least at the uniform lottery, so at every balanced profile the choice is uniform over names, and by *Equality of Voters and Alternatives*, Proposition 2, the rule is then not independent of clones.

## 4. Shares or counts

**Proposition 3.** (a) With margins as shares and a fixed noise, two electorates with the same smoothed lottery have it together.
(b) With margins as counts and a fixed noise, a ballot and its reverse never change the outcome, and a voter who joins does not lose in the comparison by independent draws: the draw with her is better for her than the draw without her at least as often as it is worse.
(c) Neither holds with the other reading.
*(Proved here; Lean, `glues`, `joins`. (c) by examples, computed: on the cycle 4 abc, 3 bca, 2 cab, five pairs abc, cba change the logit lottery for shares and β = 9 from (0.562, 0.213, 0.225) to (0.484, 0.297, 0.219), and fifty to (0.355, 0.346, 0.298); with shares a joining voter loses in some electorates, by less than 0.001 in the 1200 drawn. For counts two copies of an electorate have half the noise of one, so its lottery is not kept.)*

*Proof.* (a) For a fixed p the condition is linear in M, and the shares of a union are the average of those of the parts, weighted by size. (b) The pair adds nothing to the margins. For the second statement let v be the margins of the new voter alone, q the lottery without her and p the one with her. Add the condition of q for p and that of p for q. The penalties cancel, and so do p·Mq and q·Mp, which leaves q·vp ≤ 0, so p·vq ≥ 0. ∎

The maximal lottery has both, because it does not see the unit. The comparison by independent draws is the one in which it satisfies participation (Brandl, Brandt and Hofbauer 2019; *Consistency as an Extension Problem*, Section 3b). That a smoothing cannot have both follows also from *Equality of Voters and Alternatives*, Proposition 3: a continuous rule on shares for which opposite ballots cancel is constant. So consistency belongs to the reading in which an electorate is a composition, and the equality of opposite voters to the one in which it is a number of voices.

## 5. The best guarantee

The defeat share D(p) of a lottery is the largest share of voters, on average over the draw, who prefer some fixed candidate to the one drawn. It is the worst loss of p over all utilities between 0 and 1 that fit the rankings (*Bounds on the Loss from Rankings*, Lemma 1). Every maximal lottery has D ≤ 1/2, and no rule on rankings guarantees less than (m − 1)/(2m) (*The Pair Lottery*, Proposition 1). Margins are shares in this section.

**Proposition 4.** Let P(p) = Σ v(p_x) with v strictly convex, v‴ ≤ 0 and x·v′(x) convex on (0, 1], and let the noise be t = 1/v″(1/m). Then the smoothed lottery has D(p) ≤ (m − 1)/(2m) for every electorate.
In particular **logit with β = m**, and the pair lottery, reach the least loss that rankings can guarantee. *(Proved here; Lean, `loss` and, for logit from its definition, `loss_logit`; that v‴ ≤ 0 puts v′ below its tangent at 1/m is taken as the hypothesis there. Computed on 500 electorates each for m = 2 to 5.)*

*Proof.* Maximality of p in its own condition gives, for every b, (Mp)_b ≤ t (v′(p_b) − Σ_x p_x v′(p_x)), with equality where p_b > 0. Now 2D(p) is at most the largest 1 − p_b + (Mp)_b. Since v′ is concave it lies below its tangent at 1/m, whose slope is 1/t: t v′(p_b) ≤ t v′(1/m) + p_b − 1/m. Since x·v′(x) is convex, Σ p_x v′(p_x) ≥ v′(1/m). Together 1 − p_b + (Mp)_b ≤ 1 − 1/m. ∎

For logit v″(x) = 1/x, so t = 1/m. For the squares v″ = 1, so t = 1. For the powers x^a with 1 < a ≤ 2 the conditions hold as well. For the cube v‴ > 0, and the step of the proof fails: with five candidates its bound reaches 0.42 in place of 0.4. *(Computed, for the bound as a function of the lottery and not for electorates.)*

The largest defeat share of the logit lottery found in these electorates, by β:

| candidates | (m − 1)/(2m) | β = 1 | β = 2 | β = m | β = 2m | β = 30 |
|---|---|---|---|---|---|---|
| 2 | 0.250 | 0.284 | 0.250 | 0.250 | 0.276 | 0.429 |
| 3 | 0.333 | 0.426 | 0.344 | 0.333 | 0.354 | 0.440 |
| 4 | 0.375 | 0.525 | 0.404 | 0.375 | 0.391 | 0.447 |
| 5 | 0.400 | 0.590 | 0.449 | 0.398 | 0.413 | 0.447 |

*(Computed; only the column β = m has a proved bound beside it, and the others are what the draws reached.)* Less noise loses more because it follows majorities, more noise because it ignores what is agreed. On the cycle 4 abc, 3 bca, 2 cab logit with β = 3 gives (0.442, 0.326, 0.232), and the pair lottery and the random ballot (0.444, 0.333, 0.222).

## 6. What logit makes of single results

**Proposition 5.** Let H be the entropy of p.
(a) For logit (Mp)_x = (log p_x + H)/β for every candidate x.
(b) A candidate that loses to every other is never the likeliest. This holds for every response in which each candidate has a chance and a higher margin gives a higher one, so for every regular response.
(c) For logit a candidate beaten by no other has at least the chance 1/m.
*(Proved here; Lean, `logit_margin`, `loser_not_likeliest`, `winner_ge`.)*

*Proof.* (a) log p_x = β(Mp)_x − log Z, and the average under p gives H = log Z since p·Mp = 0. (b) Its margin against p is negative, and some candidate has one that is not, the average being zero. (c) Its margin is not negative, so log p_x ≥ −H ≥ −log m. ∎

(a) is what becomes of the statement that nothing pushes at a maximal lottery (*The Maximal Lottery as a Model of a Loop*, Proposition 7). From the smoothed lottery something does push, towards the candidates that are likelier than e^(−H), and the noise holds against it. The division of the game from the standpoint p holds for every lottery and is not touched. With (a), Proposition 4 of that note reads

  p_x p_y M_xy = Σ_z p_x p_y p_z circ(x, y, z) + p_x p_y (log p_x − log p_y)/β,

so the current is what goes around the triples plus a flow along the logarithm of p. It is no longer a circulation: candidate x takes in p_x (log p_x + H)/β more than it gives, and the noise carries that back. If the margins are differences of scores nothing goes around, and p is the softmax of the scores, which are then the Borda scores up to a constant. *(Immediate from the statements cited and (a).)*

For small β, logit is 1/m plus β/m times the Borda score, to first order. So as the noise falls the lottery starts uniform, moves first in the direction of Borda, and ends at the maximal lottery. In the electorate 4 abc, 3 cba, 2 bac, where b beats both others and is ranked first by fewest:

| β | 1 | 3 | 5 | 10 | 30 |
|---|---|---|---|---|---|
| logit | 0.353, 0.383, 0.264 | 0.363, 0.481, 0.157 | 0.343, 0.569, 0.089 | 0.247, 0.733, 0.020 | 0.034, 0.966, 0.000 |
| logit from the random ballot | 0.477, 0.259, 0.264 | 0.507, 0.336, 0.157 | 0.498, 0.413, 0.089 | 0.394, 0.586, 0.020 | 0.067, 0.933, 0.000 |

**From the random ballot.** The second row takes p_x proportional to r_x exp(β(Mp)_x), with r the random ballot. That is the penalty Σ p_x log(p_x/r_x), so Propositions 1 to 3 hold when every candidate has a first place. It runs from the random ballot to the maximal lottery nearest to it in this divergence. A candidate whom nobody ranks first has no chance at any noise, also a Condorcet winner. This is another path between the two rules than that of *An Urn with K Draws*, on which such a candidate can win.

## 7. One voter, and copies of a candidate

**Proposition 6 (logit, margins as shares).** (a) If one ballot among n changes, Σ_x |p′_x − p_x| ≤ 2β/n. If k ballots change, the bound is 2kβ/n.
(b) So no k voters can gain more than kβ/n each by reporting other rankings, for utilities between 0 and 1. With β = √n, a single voter gains at most 1/√n, and no candidate has a margin above (log m)/√n against the outcome.
*(Proved here; Lean, `logit_shift` for (a); (b) follows, with Proposition 2 (b). Computed on 1200 electorates: the shift reached 0.51 of the bound.)*

*Proof.* (a) As in the proof of Proposition 3 (b), now keeping the logarithms: Σ (p′ − p)(log p′ − log p) = β (p′ − p)·(M′ − M)p′. No margin moves by more than 2k/n, so the right side is at most β (2k/n) Σ|p′ − p|. The left side is at least (Σ|p′ − p|)², because (a − b)(log a − log b) ≥ 2(a − b)²/(a + b) and by the inequality of Cauchy and Schwarz. (b) A gain is at most half of Σ|p′ − p|. ∎

Under the maximal lottery one ballot can turn a sure candidate into another. In a large electorate the smoothed lottery is as close as wanted to maximal and to being safe from a single voter, both at once. It says nothing about groups that are a fixed share of the electorate, and those are what the results on coalitions in *Where Strategic Reports Can Rest* are about. That raising a candidate cannot lower its odds against the one it passes holds as for the pair lottery; its chance itself can fall (3 of 1200 cases). *(Computed; the odds by the identity in the proof.)*

**Proposition 7 (clones under logit).** Let the candidates of a group X have the same margin against each candidate outside. Then their chance together is e^h times the weight that one of them would have without contests inside the group, where h is the entropy of the division of the chance inside X. *(Proved here; Lean, `clones`.)*

*Proof.* For c in X, log p_c = β(G + s g_c) − log Z, with G the margin against the outside weighted by p, s the chance of X and g_c the margin of c against the division inside. Averaged over the division the g_c vanish, which gives log s − h = βG − log Z. ∎

So a group counts as e^h copies: two clones that tie count twice, and two of which one clearly beats the other count about once when there is little noise. For the maximal lottery the factor is always one. This is what logit is known for under the name of the red and the blue bus. It is exact here, although the clones also contest with each other.

No other penalty that treats candidates alike avoids the problem. If it is strictly convex, it is least at the uniform lottery, so where all margins are zero the smoothed lottery is uniform at every noise: one half each for a and b, and one third each when a is replaced by two clones. *(Proved here; it is the argument of* Equality of Voters and Alternatives*, Proposition 2.)*

## 8. Rest, memory, and lotteries over lotteries

**The urn.** The mean motion of the urn with two draws circles a maximal lottery that gives every candidate a chance. With the entropy as a penalty the motion is μ_x′ = μ_x ((Mμ)_x − t (log μ_x + H(μ))), and it converges to the logit lottery from every start that gives every candidate a chance. *(Proved here: V = Σ p_x log(p_x/μ_x) has V′ = −t Σ (p_x − μ_x)(log p_x − log μ_x), as in* The Pair Lottery*, Proposition 2 (d), and this is at most −t V, since the sum is V plus the divergence the other way round. Computed from 40 starts.)* So smoothing ends the circling, as mutations and looking ahead do, but at a neighbour of the maximal lottery.

**Memory.** Under the leader rule memory of the whole past is needed (*The Leader Rule without Its Assumptions*). With noise it is needed only above some sharpness. Let each round answer the lottery q by the logit response to Mq, and let q move by a part s of the way. Near the resting lottery the response turns deviations with a speed w, the largest modulus of the eigenvalues of β(diag p − p pᵀ)M, which are all imaginary. So the play settles near it exactly when s < 2/(1 + w²), apart from the case of equality. *(Proved for small deviations: diag p − p pᵀ is symmetric and not negative and M is skew, so the eigenvalues are imaginary, and the condition is |1 − s + isw| < 1 for the largest.)* On the cycle 4 abc, 3 bca, 2 cab:

| β | 4 | 5 | 6 | 8 | 15 | 30 |
|---|---|---|---|---|---|---|
| w | 0.71 | 0.87 | 1.03 | 1.33 | 2.34 | 4.48 |
| largest step s | all | all | 0.97 | 0.72 | 0.31 | 0.095 |

*(Computed; steps of 0.9 and 1.1 times the limit settle and do not settle.)* Up to β of about 5.8 a play that answers only the latest round comes to rest; beyond that it needs a memory of about w²/2 rounds. This is the pattern that *Self-Confirming Polls as Fixed Points*, Section 2, found for the sharpness of the voters' beliefs.

**Proposition 8 (lotteries over lotteries).** For every electorate with utilities as in *Maximal Lottery-Lotteries after the Counterexample* and every β there is exactly one density ρ on the lotteries, with respect to the uniform measure λ, with ρ(A) proportional to exp(β g(A, ρ)). The lotteries A with a margin g(A, ρ) above ε make up at most the part e^(−βε) of all lotteries. *(Proved here, not in Lean. Computed on grids for the electorate that has no maximal lottery-lottery.)*

*Proof.* The margin g is bounded by one, so (Kρ)(A) = g(A, ρ) defines a compact operator on L²(λ). The map that sends ρ to the density proportional to exp(βKρ) takes the closed convex set of densities between e^(−2β) and e^(2β) into itself, is continuous, and has relatively compact image. Schauder's theorem gives a fixed point. For two of them, Σ becomes an integral in the proof of Proposition 6: ∫(ρ − ρ′)(log ρ − log ρ′) dλ = β⟨ρ − ρ′, K(ρ − ρ′)⟩ = 0, since g is antisymmetric, and so ρ = ρ′. For the last statement let S be the set named and take the uniform lottery on S. By the inequality of Gibbs its mean margin is at most (1/β) log(1/λ(S)), and it is more than ε. ∎

So the question of existence disappears with any noise, also for the electorate in which it fails without. It does not follow that the largest margin against ρ goes to zero as the noise does: a small part of all lotteries may keep a margin.

## 9. Where this stands in the larger picture

*(Interpretation.)*

- **The maximal lottery is the common limit.** Every penalty leads to it where it is unique. It is the point of the family that does not see a unit, and with that it has, away from its ties, consistency, equality of opposite voters and independence of clones at once. It pays with ties, with jumps, with play that circles, and with a guarantee of only one half.
- **The penalty says what counts as the same.** Every penalty that treats candidates alike counts names, and entropy says by how much. That smoothing and independence of clones conflict here is the conflict at ties of *Equality of Voters and Alternatives*, spread out over all profiles: with margins as counts opposite voters always cancel, and the price is paid by the alternatives everywhere and no longer at ties only.
- **Some noise is a safeguard.** The noise of Proposition 4 is not a mistake that is put up with. When the intensities are not known it is what guards best against the worst of them, as the proportional share does for two candidates.
- **As a description of participants** who are not exact, logit is one choice among many, and a statement should hold for the wider class: Propositions 1 to 3 do for penalties, Proposition 5 (b) for every regular response. Without any restriction on the noise quantal response equilibrium can fit nearly any behaviour (Haile, Hortaçsu and Kosenok 2008).
- **In the training of language models** the logit lottery with a reference in place of the random ballot is the target of learning from pairwise comparisons in the form of a game (Munos and others 2023). What is said here about clones, about the reference and about the noise applies to it as far as the comparisons are those of an electorate.

## 10. What is not shown

- Uniqueness under symmetric quantal response equilibrium for three or more candidates.
- Where strategic reports rest when the smoothed lottery is the rule. Proposition 6 bounds the gains of single voters only.
- Whether noise other than that of Proposition 4 can reach the same guarantee, and whether the conditions on v are needed.
- Memory: only small deviations are treated.

## References

Entries marked † are cited from memory or from an abstract.

- Brandl, F., Brandt, F. and Hofbauer, J. (2019). Welfare maximization entices participation. *Games and Economic Behavior* 114, 308–314. As cited in *Consistency as an Extension Problem*.
- Friedman, E. and Mauersberger, F. (2022). Quantal response equilibrium with symmetry: representation and applications. Working paper, version of November 2022. Read for the axioms.
- Goeree, J. K., Holt, C. A. and Palfrey, T. R. (2005). Regular quantal response equilibrium. *Experimental Economics* 8, 347–367. † The axioms as given by Friedman and Mauersberger.
- Haile, P. A., Hortaçsu, A. and Kosenok, G. (2008). On the empirical content of quantal response equilibrium. *American Economic Review* 98, 180–200. †
- McKelvey, R. D. and Palfrey, T. R. (1995). Quantal response equilibria for normal form games. *Games and Economic Behavior* 10, 6–38. †
- Munos, R. and others (2023). Nash learning from human feedback. arXiv:2312.00886. Read in extracts: the regularised game and Proposition 1.
- Vojnović, M. (2026). Aggregation rules induced by KL-regularised preference dynamics on networks. arXiv:2611.30941. Read in extracts: the abstract and Section 4.1.
- *The Pair Lottery*; *The Maximal Lottery as a Model of a Loop*; *Equality of Voters and Alternatives*; *Bounds on the Loss from Rankings*; *An Urn with K Draws*; *Self-Confirming Polls as Fixed Points*; *Where Strategic Reports Can Rest*; *Maximal Lottery-Lotteries after the Counterexample* (working notes, this repository).
