# Maximal Lottery-Lotteries after the Counterexample

*Working note. Garrabrant's conjecture that a maximal lottery-lottery always exists has been refuted by an electorate in which three of four voters are indifferent between two candidates. This note asks what is left. It proves three things about the limit of the solutions on finer and finer grids. For an electorate without indifferences between candidates, the limit can be beaten only by a pure candidate, and with three candidates it is maximal if it has no atoms away from the candidates. For a diffuse electorate, one in which the voters indifferent between two given lotteries always have measure zero, the limit is maximal, so a maximal lottery-lottery exists; this turns out to be a theorem of Kramer (1978) from the theory of electoral competition, to which the note connects the problem. Existence for finite electorates in general position is not settled, here or there. Statements are marked as cited, proved here, computed, or interpretation; all numbered statements and the counterexample are checked in Lean (`lean/Consistency/LotteryLotteries.lean`, `lean/Consistency/LotteryLimits.lean`, `lean/Consistency/LotterySupport.lean`, `lean/Consistency/LotteryDiffuse.lean`); the proofs have not been checked by others.*

## 1. The problem

Let C be a finite set of candidates. A voter has utilities u : C → [0, 1], extended to lotteries A ∈ Δ(C) by expectation. An electorate is a distribution over voters; here it has finitely many voter types i with weights w_i. A *lottery-lottery* is a distribution over lotteries. For lotteries A and B the *margin* is

  g(A, B) = Σ_i w_i · sign(u_i(A) − u_i(B)),

the weight of the voters who prefer A minus the weight of those who prefer B; an indifferent voter counts for neither. For lottery-lotteries the margin g(μ, ν) is the expectation over independent draws. μ *dominates* ν if g(μ, ν) ≥ 0, and μ is *maximal* if it dominates every lottery-lottery, equivalently if g(μ, B) ≥ 0 for every lottery B (Garrabrant 2022a, *cited*).

Garrabrant (2022b) showed that among the lottery-lotteries on any finite set of lotteries one dominates all others, since g is the payoff of a finite symmetric zero-sum game, and conjectured that a maximal lottery-lottery exists for every electorate. *(Cited.)*

**The counterexample.** harfe (2026) gives an electorate without one: candidates x, y, z and voters with utilities (1, 0, 0), (1, 0, 1), (0, 1, ½), (0, 0, 1) and weights 10, 10, 10, 1, with a proof in Lean against a statement written beforehand. *(Cited. The arithmetic of the certificate was checked here independently in exact fractions, `scripts/lottery_lotteries/check_counterexample.py`; the published Lean proof was not built here. That the electorate has no maximal lottery-lottery is also checked in Lean in this project, from the same tests and weights, `lean/Consistency/LotteryLotteries.lean` (`certificate`, `no_maximal`).)*

An electorate is in **general position** if no voter is indifferent between two candidates. The counterexample is not: its first voter is indifferent between y and z, its second between x and z, its fourth between x and y.

An electorate may also be a distribution V over utilities that is not finite; the margin is then g(A, B) = V(u(A) > u(B)) − V(u(A) < u(B)). It is **diffuse** if for any two distinct lotteries the voters indifferent between them have V-measure zero. A distribution with a density on [0, 1]^C is diffuse; no finite electorate is.

## 2. Certificates

A *test* is a lottery B, possibly moved an infinitesimal step in a direction d that keeps it a lottery. Against a test, a lottery A scores

  T(A; B, d) = Σ_i w_i · s_i,  s_i = sign(u_i(A) − u_i(B)), and at a tie s_i = −sign(u_i(d)),

which is the limit of g(A, B + δd) as δ → 0.

**Lemma 1 (certificates).** If there are tests (B_k, d_k) and weights q_k ≥ 0 with F(A) = Σ_k q_k T(A; B_k, d_k) < 0 at every lottery A, the electorate has no maximal lottery-lottery.

*Proof.* Let μ be any lottery-lottery and ν_δ the lottery-lottery with weight proportional to q_k on B_k + δd_k. Then g(μ, ν_δ) is the μ-average of a bounded function of A that converges pointwise to a positive multiple of F(A) as δ → 0. By dominated convergence g(μ, ν_δ) < 0 for small δ, so μ does not dominate ν_δ. ∎ *(Proved here; the counterexample's Lean proof rests on a statement of this kind. Checked in Lean, `lean/Consistency/LotteryLotteries.lean` (`lemma1`), with the step towards a second lottery P, d = P − B.)*

**Remark (why steps are needed).** Without steps no certificate exists: F averaged over the tests themselves is Σ_{j,k} q_j q_k g(B_j, B_k) = 0 by antisymmetry, so F is not negative at every test. *(Proved here; checked in Lean, `no_unstepped`.)* A certificate therefore shows that the best that can be done is not attained, by tests that sit just beyond one another's indifference lines.

F is constant on the faces of the arrangement of the lines u_i(A) = u_i(B_k), so a certificate is a finite object and the search for one, over a finite stock of tests, is a linear programme (`certificates.py`).

## 3. What the limit of grid solutions satisfies

Let G_n be the lotteries whose probabilities are multiples of 1/n, and let μ_n be a lottery-lottery on G_n with g(μ_n, B) ≥ 0 for all B in G_n. The space of lottery-lotteries is compact in the weak topology, so some subsequence of (μ_n) converges weakly; let μ be such a limit. For a lottery B write H_i(B) for the lotteries A with u_i(A) = u_i(B).

**Proposition 2.** Let B be a lottery and d a direction such that B + δd and B − δd are lotteries for small δ > 0, and u_i(d) ≠ 0 for every voter i with μ(H_i(B)) > 0. Then

  g(μ, B) ≥ | Σ_i w_i · μ(H_i(B)) · sign(u_i(d)) | ≥ 0.

*Proof.* Fix small δ > 0 and choose B_n in G_n converging to B + δd. For a voter i with u_i(d) > 0 put δ′ = δ·u_i(d)/2; for large n, u_i(B_n) > u_i(B) + δ′. Then

  μ_n(u_i > u_i(B_n)) ≤ μ_n(u_i ≥ u_i(B) + δ′) and μ_n(u_i < u_i(B_n)) ≥ μ_n(u_i < u_i(B) + δ′).

The first set on the right is closed and the second open, so by weak convergence the upper limit of voter i's term in g(μ_n, B_n) is at most μ(u_i ≥ u_i(B) + δ′) − μ(u_i < u_i(B) + δ′). As δ → 0 this tends to μ(u_i > u_i(B)) − μ(u_i ≤ u_i(B)), which is voter i's term in g(μ, B) minus μ(H_i(B)). For a voter with u_i(d) < 0 the same argument gives the term plus μ(H_i(B)). A voter with u_i(d) = 0 has μ(H_i(B)) = 0 by assumption, and the term is continuous there. Summing, and using g(μ_n, B_n) ≥ 0,

  0 ≤ g(μ, B) − Σ_i w_i · μ(H_i(B)) · sign(u_i(d)).

The same with −d in place of d gives the other sign. ∎ *(Proved here; checked in Lean, `lean/Consistency/LotteryLimits.lean` (`prop2`), with a continuous bound on the sign in place of the open and closed sets; the existence of the limit is `exists_limit`.)*

**Corollary 3.** In general position, g(μ, B) ≥ 0 for every lottery B that is not a pure candidate, for any number of candidates.

*Proof.* B gives positive probability to at least two candidates x and y. The direction from y to x can be followed both ways at B, and in general position no voter's utility is constant along it, so it is a direction d as in Proposition 2. ∎ *(Proved here; checked in Lean, `lean/Consistency/LotteryLimits.lean` (`cor3`, `cor3_exists`).)*

So in general position the limit of the grid solutions can fail to be maximal only by losing to one of the candidates themselves.

**Reading the counterexample.** Proposition 2 says where a certificate must place its stepped tests: at a candidate, or at a lottery on a face along which some voter is indifferent. The counterexample's stepped tests are z and x (candidates), (½, 0, ½) on the edge xz (its second voter is indifferent between x and z), and (½, ½, 0) on the edge xy (its fourth voter is indifferent between x and y). *(Checked against the published certificate.)*

## 4. At the candidates

At a candidate v the directions point one way only, and Proposition 2 does not apply. The grid solutions have a second property that does.

**Lemma 4 (a part tests the rest).** g(μ_n, B) = 0 at every B in the support of μ_n. Hence for every set S of lotteries the part of μ_n in S ties with the part outside:

  ∫_{B ∈ S} ∫_{A ∉ S} g(A, B) dμ_n(A) dμ_n(B) = 0.

*Proof.* The μ_n-average of g(μ_n, B) is g(μ_n, μ_n) = 0 by antisymmetry, and every term is ≥ 0. The part of μ_n in S ties with itself, again by antisymmetry. ∎ *(Proved here; the first statement is the usual complementary slackness of a finite zero-sum game. Checked in Lean, `lean/Consistency/LotteryLotteries.lean` (`lemma4_support`, `lemma4_part`), for any finite set of lotteries.)*

Let the electorate be finite and in general position. A voter who ranks v first or last is indifferent to v only at v. For a voter i who ranks v in between, the line H_i(v) crosses the simplex; write m_i(v) = μ(H_i(v) ∖ {v}) for the mass the limit puts on it away from v.

**Proposition 5.** If v is in the support of μ, then |g(μ, v)| ≤ Σ_i w_i m_i(v). If it is not, g(μ, v) ≥ −Σ_i w_i m_i(v). The sums are over the voters who rank v neither first nor last.

*Proof.* Let v be in the support. Take S the lotteries within ε of v, with ε such that the sphere of radius ε has μ-measure zero, so μ_n(S) → μ(S) > 0. In the identity of Lemma 4 compare g(A, B) with the comparison of A against v, voter by voter. For a constant L depending on the utilities, a voter i with |u_i(A) − u_i(v)| > Lε makes the same comparison against every B in S as against v. So the identity reads

  μ_n(S) · [ Σ_i w_i ( μ_n(A ∉ S, u_i(A) > u_i(v) + Lε) − μ_n(A ∉ S, u_i(A) < u_i(v) − Lε) ) + R_n ] = 0,

where |R_n| ≤ Σ_i w_i μ_n(A ∉ S, |u_i(A) − u_i(v)| ≤ Lε). Divide by μ_n(S) and let n → ∞, then ε → 0. The first sum tends to Σ_i w_i (μ(u_i > u_i(v)) − μ(u_i < u_i(v))) = g(μ, v). In R_n, for a voter who ranks v first or last the set lies within a multiple of ε of v and outside S, and its mass tends to 0; for a voter in between, the upper limit of the mass is at most that of the closed strip without the open ball, which tends to m_i(v).

If v is not in the support, some ball around v has μ-measure zero, g(μ_n, v) ≥ 0, and the terms of g(μ_n, v) and g(μ, v) differ in the limit by at most the mass near the lines H_i(v), which gives the second bound. ∎ *(Proved here; checked in Lean, `lean/Consistency/LotterySupport.lean` (`prop5_support`, `prop5_lower`), with a continuous weight in place of the ball.)*

*Remark.* The first part of the proof works at any lottery B in the support of μ, candidate or not, and gives |g(μ, B)| ≤ Σ_i w_i μ(H_i(B) ∖ {B}), the sum now over all voters. A lottery in the support that lies on no line carrying mass, apart from its own, has margin exactly 0. *(Proved here; checked in Lean, `prop5_support`, without general position.)*

**Corollary 6.** In general position, if the limit μ puts no mass on the indifference lines through the candidates, away from the candidates, it is a maximal lottery-lottery. *(Checked in Lean, `lean/Consistency/LotterySupport.lean`, `cor6`.)*

The mass that piles up next to a candidate itself does no harm: by Lemma 4 it tests the rest of μ_n, and in the limit that test is the candidate.

**Theorem 7 (three candidates).** Let the electorate be finite, in general position, and with no two voter types whose indifference lines are parallel. If the limit μ has no atoms other than at the candidates, it is a maximal lottery-lottery.

*Proof.* Let B be an interior lottery on the line ℓ = H_i(v) of a voter i who ranks v in between. Take directions d and d′ on the two sides of ℓ and close to it. They differ in the sign of u_i and agree in the sign of u_j for every other voter, since no other voter's lines are parallel to ℓ. Proposition 2, applied to both, gives g(μ, B) ≥ w_i μ(ℓ) = w_i (p_v + m_i(v)), where p_v = μ({v}).

Two such lines meet in at most one point, and none passes through a second candidate. Without atoms away from the candidates, the points where they meet each other or the edges have mass zero, so m_i(v) is the mass of the interior of the line, and

  ∫_{B not a candidate} g(μ, B) dμ(B) ≥ Σ_{v,i} w_i (p_v + m_i(v)) m_i(v).

By antisymmetry g(μ, μ) = 0, so the left side equals −Σ_v p_v g(μ, v), which by Proposition 5 is at most Σ_{v,i} p_v w_i m_i(v). Hence Σ_{v,i} w_i m_i(v)² ≤ 0, every m_i(v) is zero, and Corollary 6 applies. ∎ *(Proved here; checked in Lean, `lean/Consistency/LotterySupport.lean`, `thm7`.)*

What is left open is whether the limit can have atoms away from the candidates: on an edge, or where two of the lines through candidates cross. At such points the accounting above does not close.

## 5. Diffuse electorates

**Theorem 8 (Kramer 1978; see Section 6).** For a diffuse electorate, with any finite number of candidates, every weak limit μ of grid solutions is a maximal lottery-lottery. In particular one exists.

*Proof.* For A ≠ B the margin depends only on the direction of A − B and is continuous in it, because the voters indifferent in a given direction have measure zero; let ω be its modulus of continuity on the sphere of directions. So g is continuous away from the diagonal A = B, where it jumps.

Let B be a lottery outside the support of μ, and B_n in G_n converging to B. Outside a small ball around B, g(·, B_n) converges uniformly to g(·, B), and the μ_n-mass of the ball tends to 0. So g(μ, B) = lim g(μ_n, B_n) ≥ 0.

Let B be in the support. Take S the lotteries within ε of B and K > 1. For A further than Kε from B and B′ in S, the directions of A − B′ and A − B differ by an angle of order 1/K, so |g(A, B′) − g(A, B)| ≤ ω(c/K). Lemma 4 gives, after dividing by μ_n(S) > 0,

  | ∫_{|A − B| > Kε} g(A, B) dμ_n(A) | ≤ ω(c/K) + μ_n(ε < |A − B| ≤ Kε).

Let n → ∞, with radii whose spheres have μ-measure zero, then ε → 0: the left side tends to |g(μ, B)| and the last term to 0. Then K → ∞ gives g(μ, B) = 0. ∎ *(Proved here; checked in Lean, `lean/Consistency/LotteryDiffuse.lean` (`thm8`, `thm8_exists`).)*

*Remark.* That the margin depends only on the direction is not needed. The statement holds for every bounded antisymmetric payoff on a compact metric space that is continuous away from the diagonal. *(Checked in Lean, `lean/Consistency/LotteryDiffuse.lean`, `limit_solution`; the proof there keeps a radius around B fixed while the weight around B shrinks.)*

The diagonal, where the margin is discontinuous for every electorate, is harmless: a cluster of mass around a point ties with itself. What defeats existence is a positive mass of voters with a common indifference line. The counterexample has such voters by construction, and so does every finite electorate.

## 6. The same problem in the theory of elections

A maximal lottery-lottery is an optimal mixed strategy in the game in which two parties each propose a lottery and are paid the margin. This is two-candidate electoral competition with vote-seeking candidates, on the simplex as policy space and with voters of linear utility. Garrabrant relates the problem to Colonel Blotto games; the wider literature on mixed equilibria of spatial elections does not seem to have been brought to it. What it says, as far as checked:

- **Theorem 8 is Kramer's theorem.** Kramer (1978) proved existence of a mixed equilibrium for a continuum of voters; Duggan (2007, Theorem 3) gives a self-contained proof for a compact convex policy space, candidates who maximise the margin, preferences that need only be continuous and weakly convex, and an electorate in which the voters indifferent between two distinct alternatives have measure zero. The simplex with linear utilities is a case of it. *(Cited from Duggan 2007; Kramer's paper was not seen.)* The proof above is a different one: Duggan's goes through strategies that make the opponent's payoff continuous and a separating hyperplane, the one here through the limit of grid solutions and Lemma 4.
- **Finite electorates are the open case there too.** Duggan (2007) proves existence for three voters with strictly convex preferences and writes that existence in the spatial model with more voters has remained elusive. His sufficient condition fails in an example with nine voters because the sets of voters indifferent between a point and each of three others are disjoint, so that no point nearby beats two of them at once. That is the obstruction met here at the candidates. The example is not a counterexample to existence. *(Cited.)* The preferences listed for the example are invariant under a symmetry of order three that permutes the three other points and the nine voters in three cycles, (1 7 4)(2 3 8)(5 9 6), and fixes the point itself. *(Checked on the lists of voters given for the example; the figure was not seen.)* Read with the isotropy lemma of *Where the Symmetry Goes*: an answer to the three points that respects the symmetry and is a single point can only be the fixed point, which is not good enough; the three regions near it that answer one point each are permuted, and a symmetric answer must be a lottery over them. *(Interpretation.)* The nine here counts voters in a plane, three orbits of three; it is not the nine alternatives of *A Ladder of Lost Properties*, whose sphere of rankings has dimension seven. The plane of the example has a circle of directions around the point, which is the rung of three alternatives.
- **With ties decided inside the solution, existence holds.** Duggan and Jackson (2005) treat the voters as players, so that what an indifferent voter does is part of the equilibrium, and prove existence in a general model; their method is that of Simon and Zame (1990). They note as open whether an equilibrium exists when the behaviour of indifferent voters is fixed in advance, for instance by a fair coin. *(Cited.)*
- **The counterexample bears on that question** *(interpretation, not checked against their exact statement)*. An indifferent voter who counts for neither side is, in expectation, a voter who flips a fair coin. The counterexample is then a finite electorate with continuous utilities, vote-seeking candidates and fair coins that has no mixed equilibrium. Its utilities are linear and not strictly convex, and three of its voters are indifferent between two candidates, so it does not touch the classical spatial model with strictly convex preferences.

## 7. Computations

All for three candidates; scripts in `scripts/lottery_lotteries/`. Floating point with a tolerance unless stated.

1. **The certificate search finds the counterexample.** With tests at the candidates, at the points where indifference lines through earlier tests meet the edges (two rounds), and one step per sign pattern, the linear programme returns a certificate for harfe's electorate with max F = −0.00039 per unit of electorate and test weight; the published one has −0.00013 (`certificates.py`). *(Computed.)*
2. **No certificate in general position.** On about 700 random electorates in general position, with three to five voter types, 250 of them with three groups of weight 10 and one small group as in the counterexample, the same search with up to three rounds of tests found none (`electorates.py`). *(Computed. Only first-order steps and this stock of tests were tried.)*
3. **Most have a candidate that no lottery beats.** Of 40 such electorates, 37 have a single unbeaten lottery, and in all 37 it is a candidate (`finite_support.py`, `atoms.py`). *(Computed, not confirmed in exact arithmetic.)*
4. **The others are not finitely supported in sight.** For the three remaining electorates the grid solutions have an atom at a candidate and mass spread along an edge beside it, over a stretch that does not shrink as the grid is refined. Lotteries on the grid 1/n lose to lotteries on the grid 1/4n by 0.02 to 0.04 of the electorate at n = 12 and about half of that at n = 24 (`grid_solutions.py`). For the counterexample the corresponding shortfalls are far smaller and shrink more slowly: 0.0029, 0.0017, 0.0013, 0.0011 at n = 4, 8, 16, 32. *(Computed.)*
5. **Atoms away from the candidates.** For the same three electorates, the least possible value of the largest weight on a lottery that is not a candidate, among grid solutions, is 0.094, 0.050, 0.045, 0.041 for the first at n = 12, 24, 48, 72; 0.357, 0.235, 0.126, 0.111 for the second; 0.196, 0.110, 0.061, 0.047 for the third (`atoms.py`). It falls, but more and more slowly, and these values do not show whether it tends to 0, as Theorem 7 would need. *(Computed; inconclusive.)*

6. **Spreading the counterexample.** Replace each voter type u of the counterexample by u + s·ξ with ξ standard normal in each coordinate. The electorate is then diffuse, with margin Σ_i w_i erf(u_i(A − B) / (√2 · s · |A − B|)), and has a maximal lottery-lottery by Theorem 8. For s from 0.1 down to 0.0125 the grid solutions keep an atom of about 0.44 at z and put about 0.42 near (½, 0, ½) on the edge xz, not as an atom but as a piece along the edge; a further 0.04 lies near (½, ½, 0) on the edge xy. Without spread the grid solutions have an atom at (½, 0, ½) and a second one a single grid step towards z, whatever the grid (`spread.py`). *(Computed.)*
7. **The piece has a width proportional to the spread, and a shape fixed by one voter type.** On a finer set of lotteries the quantiles of the piece along the edge, measured from the midpoint in units of s, settle: the 5, 25 and 50 % quantiles are −1.25, −0.39 and +0.31 at s = 0.0125, and within 0.04 of that at s = 0.025 and 0.05. So the body of the piece scales with s and lies slightly towards z. About a tenth of it forms a tail towards z that does not shrink with s. On the body, the margin of the solution against a lottery of the piece is 0, and it splits into two terms that vary and a rest that is constant to within 0.0004: the mass on the edge above the lottery minus the mass below it, which counts with the weight 1/31 by which the voters prefer more of z along that edge; and the comparison by the spread voters of type (1, 0, 0) with the mass near (½, ½, 0), a lottery which that type holds equal to (½, 0, ½). Each term ranges over about 0.024 (`spread_local.py`). *(Computed.)* Hence, on the body, with Λ(τ) the mass on the edge below the lottery at distance τ from the midpoint and μ_c the mass near (½, ½, 0), at distance α from it along the edge xy,

  Λ(τ) = const + 5 ∫ erf((τ + α) / s′) dμ_c(α),

  with s′ equal to s up to the factor √2 · |A − B| ≈ 1 between the two places. The shape of the piece is the shape of the spread of one voter type, smeared by the small mass it is compared with. The right side ranges over 10 times the mass near (½, ½, 0), about 0.38, which is the mass of the body. *(Derived from the two computed terms.)*

## 8. Reading

*(Interpretation.)*

- Existence fails or holds with the ties. A diffuse electorate has none that matter and a maximal lottery-lottery exists. A voter type with positive weight is indifferent along whole lines, and a lottery-lottery with mass on such a line is tied with every test on it for that voter. The counterexample uses lines that are edges of the simplex, where a test can step off and the mass cannot answer. Proposition 2 shows that away from the candidates no other place is available.
- A finite electorate is a diffuse one seen at coarse resolution. Spreading each voter type slightly gives diffuse electorates with maximal lottery-lotteries. In the counterexample the solution of the spread electorate has, where the unspread one would need an atom displaced by an infinitesimal step, a piece of mass whose width is proportional to the spread (Section 7, items 6 and 7). The limit as a lottery-lottery is an atom, which is not maximal; what the atom has lost is the internal order of the piece, and that order is the rule for ties. The order is not arbitrary: the piece takes the shape of the spread of the voter type that is indifferent between the atom and another place where mass lies. So the rule for ties that the limit selects depends on how the electorate is spread, while the masses at the three places did not change over the range computed.
- The limit comes with more than a lottery-lottery. Where the grid solutions put mass next to a line that carries mass in the limit, the limit forgets on which side it lay. Keeping that information gives a lottery-lottery together with a rule that decides ties between particular lotteries, which is the kind of solution that Simon and Zame (1990) and Duggan and Jackson (2005) show to exist. Proposition 2 says that away from the candidates the rule is not needed; the open question is whether it is needed at the candidates.
- In the terms of *Where the Symmetry Goes*: with ties left uncounted the symmetry cannot always be placed in a lottery over lotteries. Where it fails, it has to go into a rule for the ties, as for maximal lotteries in *Equality of Voters and Alternatives*. For discontinuous games in general a solution exists once ties are broken by a rule chosen with it (Simon and Zame 1990†).
- With noise in the choice of the lotteries there is a solution for every electorate, the counterexample included, and only one (*What Smoothing Keeps of the Maximal Lottery*, `notes/alignment/what-smoothing-keeps.md`, Proposition 8).

## 9. Open

1. Finite electorates in general position: can the limit have atoms away from the candidates, on an edge or where two indifference lines through candidates cross? If not, Theorem 7 gives existence.
2. A certificate for an electorate in general position, with steps of higher order or a richer stock of tests, would settle the question the other way.
3. The limit of the maximal lottery-lotteries of diffuse electorates that approach a finite one: do the masses converge, and are they the same for every way of spreading? In the counterexample the local equations at the three places (Section 7, item 7, and its counterparts at (½, ½, 0) and at z) form a closed system; solving it would give the masses and the rule for ties without a grid. The tail of the piece towards z is not explained.
4. What the literature on electoral competition says about the solutions for diffuse electorates (support, uniqueness), and whether the counterexample answers the question left open by Duggan and Jackson (Section 6).
5. Exact confirmation of the unbeaten candidates of Section 7, item 3.

## References

- Duggan, J. (2007). Equilibrium existence for zero-sum games and spatial models of elections. *Games and Economic Behavior* 60, 52–74.
- Duggan, J. and Jackson, M. O. (2005). Mixed strategy equilibrium and deep covering in multidimensional electoral competition. Working paper. https://web.stanford.edu/~jacksonm/mseuc.pdf
- Garrabrant, S. (2022a). Maximal lottery-lotteries. LessWrong. https://www.lesswrong.com/posts/vwrNprXfEzeQ2cy3d/maximal-lottery-lotteries
- Garrabrant, S. (2022b). Open problem in voting theory. LessWrong. https://www.lesswrong.com/posts/CAKZsP2v7SqqEExz9/open-problem-in-voting-theory
- harfe (2026). Comment on Garrabrant (2022b), with Lean proof. https://www.lesswrong.com/posts/CAKZsP2v7SqqEExz9/open-problem-in-voting-theory?commentId=6oHmSpLDMNG3ntqy8 ; https://github.com/harfe/ai-safety-math-lean4
- Kramer, G. H. (1978). Existence of electoral equilibrium. In P. Ordeshook (ed.), *Game Theory and Political Science*. (Cited through Duggan 2007.)
- Simon, L. K. and Zame, W. R. (1990). Discontinuous games and endogenous sharing rules. *Econometrica* 58, 861–872. †
- *Where the Symmetry Goes*; *Equality of Voters and Alternatives* (working notes, this repository).

References marked † were cited from memory and have not yet been checked against the originals.
