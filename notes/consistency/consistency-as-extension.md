# Consistency as an Extension Problem

*Working note. It states the consistency criterion of voting as an extension problem in the space of vote shares, identifies the obstruction for Condorcet methods, and combines this with known characterisations to describe which combinations of symmetry, gluing and sensitivity to cycles are possible, and with which kind of output. Cited results are marked; the overall reading is interpretation.*

## 1. Setting

Fix m candidates. A profile is described, up to the size of the electorate, by its vote shares: a point p of the simplex Δ whose vertices are the m! strict rankings. Joining two disjoint electorates with shares p and q, of sizes in the ratio t : (1 − t), gives the shares t p + (1 − t) q. Rational shares correspond to finite electorates; real shares are their limit.

A rule assigns to each p a set f(p) of winners (or, below, a lottery). The **consistency** criterion (reinforcement; Smith 1973, Young 1975) says: if f(p) and f(q) have common winners, the union elects exactly these. For a rule with unique winners this says that each winning region W_x = {p : f(p) = {x}} is closed under mixing — it is **convex**. Gluing local results into a global one is, in this space, convexity.

Young (1975) showed that, with an unbounded supply of potential voters, the anonymous, neutral and continuous rules satisfying consistency are exactly the scoring rules (without continuity: composite scoring rules, in which further scoring vectors break ties).

## 2. The Condorcet winner as a partial assignment with holes

For each candidate x let R_x be the set of shares at which x is the Condorcet winner. R_x is the intersection of the half-spaces "x beats y" for all y ≠ x, hence convex. The assignment p ↦ x on R_x is therefore consistent wherever it is defined: two profiles in R_x mix to a profile in R_x, and profiles in different regions impose no constraint.

The complement of the regions R_x (apart from ties) is the **cycle region**: the profiles without a Condorcet winner. A Condorcet extension is an extension of the partial assignment across this region. Asking it to be consistent asks for a convex extension: every winning region W_x must contain R_x, be convex, and the W_x must together cover Δ.

**Blocking lemma** (any number of candidates; proved in *A Map of Voting Paradoxes*). Let p be in the cycle region and x any candidate. Since x is not a Condorcet winner at p, some c beats x at p. There is a profile q in R_x, and a mixture of p with q, that lies in R_c. Hence p cannot be assigned to x. *(For finite electorates, ballots with ties and any number of candidates, checked in Lean in the form that a consistent Condorcet extension never elects a candidate beaten by majority, `lean/Consistency/Consistency.lean` (`elects_unbeaten`), with the counter-electorate given explicitly; this is Theorem 2 of* Four Levels*.)*

So the partial assignment has no consistent extension across any point of the cycle region. The structure of the obstruction is simple: an extension would have to choose, at p, a candidate whom no one beats; at a point of the cycle region, choosing for each candidate one that beats it defines a map of the candidates into themselves without a fixed point. The failure to extend is the absence of a fixed point.

**Relation to contextuality.** The form is that of a local-to-global problem: data defined consistently on parts of a space that admit no global consistent extension. Two differences from the sheaf-theoretic setting of Abramsky and Brandenburger should be kept in view. The condition here is closure under mixing (convexity), not agreement on overlaps of a cover; and the obstruction is a fixed-point-free map of the candidates rather than a cohomology class. For three candidates there is a visible topology: each of the two cycle cones has three faces, and across them lie the regions R_a, R_b, R_c in cyclic order, the direction of the cycle. The arrangement does wind once around the hole, but the obstruction is not this winding: Borda realises it with convex regions, and the blocking lemma excludes every point of the hole on its own (*The Global Form*, Section 10).

For Arrow's theorem, Rajsbaum and Raventós-Pujol show that the answer cannot be a property of the underlying space alone. They give two domains of profiles that are homeomorphic, one of which admits a unanimous, non-dictatorial aggregation satisfying independence of irrelevant alternatives while the other does not, and a counterexample to the conjecture that such aggregation is possible exactly when the associated complex is contractible. The direction goes back at least to Baryshnikov (1993, Section 7.2), who suggested that domain restrictions should be those that kill the homology of the complex of orders, and noted that for three alternatives this is single-peakedness. The labels of the vertices, that is, which pair of alternatives each comparison belongs to, are essential. In the language of contextuality, the obstruction depends on the cover (which sets are contexts) and not only on the space covered. An invariant of the hole in the present problem, if there is one, should likewise be an invariant of the arrangement of regions together with their labels.

## 3. Symmetry, gluing and cycles

Three properties are in play:

- **S, symmetry**: anonymity and neutrality.
- **G, gluing**: consistency over electorates (population-consistency for lotteries).
- **C, cycle sensitivity**: the Condorcet principle, electing a Condorcet winner when there is one.

The output may be **deterministic** (sets of winners, or rankings) or a **lottery**.

| Output | Combination | Status | Where the cycle goes |
|---|---|---|---|
| deterministic | S + G (+ continuity) | possible, exactly the scoring rules (Young 1975) | every scoring rule gives a complete tie on a profile in which each candidate occupies each position equally often, such as abc, bca, cab: pure cycles are sent to indifference and their direction is erased (placement iii, discrete) |
| deterministic | G + C | impossible (Young and Levenglick 1978; every Condorcet extension fails from eight voters, every anonymous and neutral one from five, for three candidates and rules that may return sets: Brandt, Dong and Peters; a resolute anonymous and neutral rule fails already at the Condorcet profile) | the blocking lemma: no break of the cycle glues |
| deterministic | S + C, unique winner | impossible at the Condorcet profile (Section 1 of *Where the Symmetry Goes*) | a tie-breaker or agenda breaks the symmetry from outside (placement ii) |
| lottery | S + G + C, and consistency with respect to clones | possible, uniquely: **maximal lotteries** (Fishburn 1984; Brandl, Brandt and Seedig 2016) | the lottery is the optimal mixed strategy of the symmetric zero-sum game given by the pairwise majority margins; it exists by von Neumann's minimax theorem (placement iii) |

Brandl, Brandt and Seedig also show that consistency over electorates and consistency with respect to clones cannot both hold for any deterministic rule. These are the two axes of *A Map of Voting Paradoxes* — linearity in voters, and pairwise structure, with which clone independence was grouped — and the lottery that reconciles them is unique.

**The cycle inside a maximal lottery.** For a majority cycle a ≻ b ≻ c ≻ a with margins m_ab, m_bc, m_ca, the maximal lottery gives each candidate a probability proportional to the margin of the comparison not involving it: p_a : p_b : p_c = m_bc : m_ca : m_ab. (Each candidate then has expected margin zero against the lottery. Checked in Lean for an odd number of voters with strict rankings, where the maximal lottery is unique: `lean/Alignment/MaximalRest.lean`, `F_cycle`.) The reversed cycle with the same magnitudes gives the same lottery. Maximal lotteries thus keep the strengths of the cyclic comparisons, which Borda discards, and lose only their direction, which no neutral outcome can carry (*Where the Symmetry Goes*, observation 5).

## 3a. Why maximal lotteries glue, and why deterministic rules cannot also respect clones

**Gluing as a convex condition.** Write M(p) for the matrix of pairwise majority margins of the shares p; it is linear in p. A lottery q is maximal for M if it does at least as well as every candidate, that is, qᵀM ≥ 0 in every coordinate. For fixed q this is a system of linear inequalities in M. If q is maximal for M(p) and for M(p′), it is therefore maximal for every mixture t·M(p) + (1 − t)·M(p′) = M(t p + (1 − t) p′). That is population-consistency, in one line. The condition "x is the winner" of a Condorcet extension has no such form: it would have to read "x is unbeaten", and at a profile with a cycle no candidate is. Maximal lotteries replace an unsatisfiable condition by one that is always satisfiable (by the minimax theorem) and convex in the profile.

**Positions versus comparisons.** Brandl, Brandt and Seedig show that no deterministic rule satisfies both consistency over electorates and consistency with respect to clones. In the terms used here the reason is visible for symmetric rules. By Young's theorem, symmetric and consistent deterministic rules are scoring rules: they give points by *position* in a ranking. Inserting a clone inserts a position, and shifts the positions, hence the scores, of every candidate ranked below it; the coordinate system the scores are written in changes when the set of alternatives is refined. Pairwise comparisons do not depend on positions: introducing clones of x leaves the comparison between any two other candidates unchanged. So the two axes of *A Map of Voting Paradoxes* correspond to two kinds of data: position-based data are linear in voters and can be glued, but are not invariant under refining the alternatives; comparison-based data are invariant under that refinement, but a deterministic decision based on them cannot be glued. Maximal lotteries use comparison-based data and replace the decision by a convex optimality condition, and so have both.

This is an explanation of the incompatibility for symmetric rules, not a new proof of the theorem, which is more general.

## 3b. Ex ante and ex post

For a rule whose outcome is a lottery, consistency over electorates can be read in two ways.

- **Ex ante** (population-consistency, Brandl, Brandt and Seedig): the lottery is the value. If two electorates have the same lottery, their union has it too. Maximal lotteries and random dictatorship satisfy this.
- **Ex post**: the lottery is a random winner. The winners of two electorates and of their union can be drawn jointly, each with its own lottery as distribution, so that whenever the two parts elect the same candidate, the union elects that candidate too.

**Lemma (joint draw).** For lotteries μ, ν and λ over the candidates, winners X ~ μ, Y ~ ν and Z ~ λ can be drawn jointly with "X = Y implies Z = X" exactly when λ(a) ≥ μ(a) + ν(a) − 1 for every candidate a.

*Proof.* Necessity: the event X = Y = a has probability at least μ(a) + ν(a) − 1, and Z = a on it. Sufficiency: the numbers μ(a) + ν(a) add up to 2, so at most one candidate a has μ(a) + ν(a) > 1. Put d = max(0, μ(a) + ν(a) − 1) on X = Y = Z = a. The remaining masses μ − d·δ_a and ν − d·δ_a have total 1 − d, and each candidate b carries at most 1 − d of them together. That is the condition for drawing X and Y from them with X ≠ Y throughout. Draw Z from the remaining part of λ, which is non-negative because λ(a) ≥ d. ∎ *(Both directions checked in Lean, `lean/Consistency/Couplings.lean`.)*

So a rule L is consistent ex post exactly when L(t p + (1 − t) q)(a) ≥ L(p)(a) + L(q)(a) − 1 for all shares p and q, all t and all candidates a. For deterministic rules this is ordinary consistency. Every rule whose lottery is an affine function of the shares satisfies it, random dictatorship among them.

**Proposition.** No rule that elects a Condorcet winner with certainty when there is one is consistent ex post, whether deterministic or lottery-valued (vote shares, any number of candidates).

*Proof.* Let p have no Condorcet winner, and let a be a candidate with L(p)(a) > 0. By the blocking lemma (Section 2), some c beats a at p, and there is a profile q in R_a and a mixture of p with q that lies in R_c. Then L(q)(a) = 1 and L(mixture)(a) = 0, and the inequality requires 0 ≥ L(p)(a). So L(p) gives probability zero to every candidate, which is impossible. ∎ *(Checked in Lean for finite electorates, as weighted lists of ballots with ties joined by appending, without anonymity or homogeneity: `lean/Consistency/JoinLotteries.lean` (`joint_unbeaten`, `no_joint_consistent`), Theorem 4 of* Four Levels*. There the joint draws are the hypothesis, and the inequality comes from the necessary direction of the lemma, `lemma3_nec`.)*

The script `scripts/consistency/ex_post_consistency.py` checks the lemma by linear programming on random cases, checks for maximal lotteries that every candidate in the support of the lottery at a profile with a cycle is blocked in this way, and checks the inequality for random dictatorship.

| Rule | Condorcet principle | Consistent ex ante | Consistent ex post |
|---|---|---|---|
| scoring rules (deterministic) | no | yes | yes |
| random dictatorship | no | yes | yes |
| maximal lotteries | yes | yes | no |
| any rule | yes | | no (Proposition) |

**Reading in the language of contextuality.** Take as variables the winner at each profile, as contexts the triples consisting of two profiles and a mixture of them, as constraint the consistency condition, and as boundary condition the Condorcet principle. An ex post consistent lottery rule is then exactly a weakly compatible family on this scenario: a joint distribution in each context whose marginal at each profile is the rule's lottery there. (An empirical model would also have to agree on pairs of profiles shared by two contexts; see Section 3c.) The Proposition says that there is no such family, hence no empirical model at all, not merely none with a global section. The obstruction is therefore not contextuality but a failure of local consistency. It has the form of Proposition 1 of *Cycles and Twists*: there, whatever occupies the top of a bounded line is beaten from above; here, whatever candidate receives probability is blocked by the region of a candidate who beats it.

Arrow's problem behaves differently (*Contextuality and Symmetry*, Section 2a). Empirical models exist there, and they are exactly the mixtures of dictatorships (proved for any number of alternatives, *Four Levels*, Theorems 5 and 5′). Maximal lotteries escape Young and Levenglick's obstruction by changing what a value is: the lottery is a point of the simplex, glued as a value, ex ante. The draw that turns it into a winner cannot be consistent. *(Interpretation.)*

**The same split for participation.** Moulin's no-show theorem (Condorcet principle and participation are incompatible for deterministic rules) divides in the same way.

- **Ex post.** The winners without and with an added voter can be drawn jointly so that the added voter never gets a worse winner. On a ranking, such a draw exists exactly when the lottery with the voter stochastically dominates the lottery without (first-order dominance with respect to the voter's ranking, SD). This is SD-participation, in which voting must yield an outcome the voter weakly SD-prefers to the outcome of abstaining. Brandt, Geist and Peters showed that Moulin's theorem remains true in this form: no rule that elects every Condorcet winner satisfies it.
- **Ex ante.** The two lotteries are compared as wholes, by independent draws: voting is not worse if a draw from the lottery with the voter beats a draw from the lottery without at least as often as the reverse (pairwise comparison, PC). Brandl, Brandt and Hofbauer showed that maximal lotteries satisfy participation in this sense.

The script checks the equivalence of SD dominance with the existence of a monotone joint draw. On random profiles it finds that maximal lotteries violate SD-participation, already with three candidates, and never violate PC-participation. In the three-candidate violations a voter who ranks a candidate first can lower that candidate's probability by joining: in a cycle, a candidate's maximal-lottery probability is proportional to the margin of the comparison that does not involve it, and the new voter can weaken that margin.

So both two-family theorems of the electorate direction, Young–Levenglick and the no-show theorem, hold for every rule that respects the Condorcet principle when they are read as statements about joint draws of winners, and are avoided by maximal lotteries when read as statements about lotteries as wholes. *(The two readings are standard in probabilistic social choice; grouping them as ex post and ex ante is interpretation.)*

## 3c. One scenario for consistency and participation

The two readings of Section 3b fit into a single scenario. Take anonymous rules, so that a profile is a non-empty multiset of rankings, and as variables the winner W(p) at each profile p. There are contexts of two kinds:

- **joins** {p, q, p + q} of two electorates and their union, with the constraint "W(p) = W(q) implies W(p + q) = W(p)";
- **extensions** {p, p + v} by one voter with ballot v, with the constraint that this voter weakly prefers W(p + v) to W(p).

The Condorcet principle is the boundary condition.

**Proposition (reduction).** A weakly compatible family on this scenario, that is, a joint draw in each context whose marginal at each profile is the rule's lottery there, is the same as a family of lotteries L(p), one per profile, with

- (J) L(p + q)(a) ≥ L(p)(a) + L(q)(a) − 1 for every join and every candidate a, and
- (E) L(p + v) first-order stochastically dominates L(p) with respect to v, for every extension.

Its deterministic members, the families of 0/1 lotteries, are the global sections. On the one-voter joins {p, v, p + v}, (E) implies the join constraint.

*Proof.* For joins the condition is (J) by the joint-draw lemma. For extensions it is (E), since on a chain a monotone coupling exists exactly when the distributions are stochastically ordered (Strassen). In a one-voter join, W(v) is v's first choice t, since a single voter's first choice is the Condorcet winner of the one-voter profile, and the join constraint reads "W(p) = t implies W(p + v) = t". Every monotone draw for the extension {p, p + v} satisfies it: if v gets a winner at least as good as t, it gets t. ∎ *(Checked in Lean, apart from the remark on deterministic members: `lean/Consistency/ConsistencyScenario.lean`, with Strassen for a chain in `lean/Consistency/Couplings.lean`.)*

An empirical model in the sense of Abramsky and Brandenburger also requires the draws to agree where contexts share more than one variable. Here this happens in two ways. A one-voter join and its extension share p and p + v, and there the draw of the extension serves both. Two joins {p, q, p + q} and {p, p + q, 2p + q} share p and p + q, and agreement there is an additional condition that (J) does not express. So wherever (J) and (E) cannot be satisfied, the scenario has no empirical model. Where they can, whether the draws can also be made to agree is taken up in Section 3d: at eight voters they can, for the joins alone and with the extensions.

The proof contains a small structural fact. On one-voter joins participation implies consistency. Participation is the step of a single voter, carrying the order of that voter's ballot. Consistency is the gluing of arbitrary electorates, which carries no order. In vote shares the same holds for deterministic homogeneous rules. Consistency makes every winning region convex. A region won by a therefore contains the segment from any of its points towards the vertex of a ballot that ranks a first, since that vertex lies in the region. This segment is the part of participation that concerns the voter's first choice. Participation adds the order for the remaining candidates.

**Restrictions.** Restricted to the joins, the scenario is Young and Levenglick's problem read ex post, and it has no empirical model (Proposition of Section 3b, for vote shares). Restricted to the extensions, it is the no-show problem read ex post, which has no empirical model from four alternatives (Brandt, Geist and Peters). Both level-1 theorems are therefore statements about sub-scenarios of one scenario. The scenario itself has no empirical model whenever either sub-scenario has none.

**Thresholds for three alternatives.** For electorates of at most n voters the conditions (J) and (E) form a finite linear program, and an integer program for deterministic rules. The script `scripts/consistency/electorate_scenario.py` decides them. For three alternatives it finds:

| | joins only | extensions only | both |
|---|---|---|---|
| deterministic rules | no global section from 8 voters | a global section up to 12 voters | no global section from 8 voters |
| lotteries, drawn jointly | no weakly compatible family from 9 voters | a model up to 12 voters | no weakly compatible family from 9 voters |

The deterministic threshold for joins agrees with Brandt, Dong and Peters, who show that every Condorcet extension for three candidates violates consistency from eight voters and that refinements of maximin avoid it below; the computation reproduces this under anonymity. Drawing the winner from a lottery postpones the failure by exactly one voter, as far as weak compatibility is concerned; with eight voters the lotteries exist, and their draws can be made to agree on shared pairs of profiles (Section 3d). Participation alone can be satisfied for three alternatives, by refinements of maximin (Brandt, Dong and Peters), and adding it does not lower the thresholds. For four alternatives the joins fail much earlier, deterministic rules from 5 voters and lotteries from 7, and adding participation does not lower these thresholds either (Section 3f). *(The deterministic column for both constraints below the threshold, a rule up to seven voters that elects the Condorcet winner, is consistent on joins and satisfies participation, is checked in Lean for anonymous rules, `lean/Consistency/ConsistencyExistence.lean` (`threshold_det`). So is the lottery column for both constraints at eight voters: a rule with probabilities in halves that gives the Condorcet winner probability 1 and satisfies (J) and (E), `lean/Consistency/ConsistencyLotteries.lean` (`threshold_lot`, with `lot9` for nine voters).)*

**The ex ante reading.** In the version of the scenario in which lotteries are the values and are compared as wholes, with population-consistency on joins and participation for independent draws on extensions, maximal lotteries are a model for every electorate (Brandl, Brandt and Seedig; Brandl, Brandt and Hofbauer). The exit of Section 3b applies to the whole scenario at once.

**Towards a sheaf formulation.** Electorates are ordered by inclusion. A join context is a cover of p + q by two disjoint sub-electorates, and an extension context is a covering relation of the order, one voter added. Consistency is a gluing condition along disjoint covers, and participation is a monotonicity condition along the minimal inclusions. The one-voter joins are where both kinds of context meet, and there the second implies the first. A sheaf formulation with sub-electorates as the cover would need covers by more than two parts and overlapping parts. Neither kind of context in this scenario has them. Section 3e takes whole electorates as contexts, which contain all such covers. *(Interpretation.)*

**Consequence for a random fallback.** A procedure that ends in a lottery can be consistent ex ante and elect a Condorcet winner when there is one, but the realised winner is not consistent across electorates. This is the same ex ante/ex post distinction that appears in Gibbard (1978) for efficiency. *(Interpretation.)*

## 3d. The obstruction at the thresholds

At the first level of *Four Levels* there is no model at all, so there is nothing to which a contextuality invariant, such as a cohomology class, could be attached. What certifies the failure is a solution of the dual linear program: a non-negative combination of the constraints that contradicts the normalisation of the lotteries (Farkas). For the joins of Section 3c, with three alternatives and anonymous rules, the certificates at the two thresholds can be read off. The script `scripts/consistency/yl_certificates.py` computes and checks them.

**Lotteries, nine voters.** A certificate of least total weight has three rows, each of weight 1. They share one profile q without a Condorcet winner, here the Condorcet profile doubled: two voters each with abc, bca and cab. For each candidate x there is a row with a three-voter electorate p_x whose Condorcet winner is x:
- p_b = {abc, bac, bac}, and p_b + q has Condorcet winner a, which beats b in q;
- p_a = {acb, acb, cab}, and p_a + q has c, which beats a;
- p_c = {bac, cba, cba}, and p_c + q has b, which beats c.

With L(p_x)(x) = 1 and L(p_x + q)(x) = 0, the row L(p_x)(x) + L(q)(x) − L(p_x + q)(x) ≤ 1 reads L(q)(x) ≤ 0. The three rows sum to Σ_x L(q)(x) ≤ 0, against the normalisation Σ_x L(q)(x) = 1. *(Computed; the certificate is then verified by hand as just done. Checked in Lean for anonymous rules, `lean/Consistency/ConsistencyCertificates.lean` (`lot9`).)*

This is the blocking lemma of Section 2, at a single profile and with small witnesses: the proof of Theorem 2 of *Four Levels* (checked in Lean) adds an electorate of 4n + 1 voters to the profile, here three voters suffice. For ten and eleven voters the least certificates have the same shape, with a different q (at eleven voters, a profile of eight voters with margins 2 on each comparison of a cycle). At eight voters the linear program is feasible, so no profile of at most eight voters can be blocked for all three candidates by electorates that fit. *(Computed.)*

The certificate is Brandt, Dong and Peters' proof of their Theorem 2, summed over the three cyclic renamings: every Condorcet extension, possibly set-valued, violates subset-reinforcement from nine voters. Their proof uses the doubled cycle, assumes by its cyclic symmetry that a is among the winners, and joins it with the three-voter profile {acb, acb, cab}. The coincidence of the thresholds has a short reason. Subset-reinforcement asks that a candidate chosen in both parts be chosen in the union, and their proof uses it only where one part has a Condorcet winner. There the joint-draw inequality, with L(q)(a) = 1, reads L(p + q)(a) ≥ L(p)(a). So the supports of a lottery rule consistent for joint draws satisfy subset-reinforcement on exactly these joins, and their proof applies to lotteries unchanged. *(Proved.)* What the linear program adds is that this is the least certificate, and that it exists for no smaller electorate.

**Deterministic rules, eight voters.** Here no profile is blocked on its own. Every one of the 671 profiles without a Condorcet winner keeps at least one candidate that no join with a Condorcet profile excludes. Yet no consistent Condorcet extension exists (Brandt, Dong and Peters; for anonymous rules, Section 3c). A minimal unsatisfiable set has ten profiles without a Condorcet winner, and dropping any one of them leaves a satisfiable set:
- Q0, the Condorcet profile {abc, bca, cab};
- six four-voter profiles with two unbeaten candidates, for example Q1 = {abc, acb, cba, cba} and Q5 = {acb, acb, bca, cab}, both with a and c unbeaten;
- three eight-voter profiles, each the join of two of them, for example Q7 = Q1 + Q5.

The proof is a case split on W(Q0). Suppose W(Q0) = a.
1. Q7 is also Q0 joined with {acb, acb, acb, cba, cba}, whose Condorcet winner is a. So W(Q7) = a.
2. Q0 + Q1 and Q0 + Q5 have Condorcet winner c, which beats a in Q0. So neither Q1 nor Q5 elects a, and since b is beaten in both, both elect c.
3. Q1 + Q5 = Q7, so W(Q7) = c, a contradiction.

The cases b and c are the same after renaming the candidates cyclically (with Q2, Q4, Q8 and Q3, Q6, Q9). *(Computed: unsatisfiability, minimality and every step of the three cases. The case split is checked in Lean for anonymous rules, `lean/Consistency/ConsistencyCertificates.lean` (`det8`); there the third candidate is excluded at Q1 and Q5 by a join with one voter, for example Q1 + {bca}, whose Condorcet winner is c.)* This is the structure of Brandt, Dong and Peters' proof of their Theorem 3, for anonymous rules and full reinforcement: from the Condorcet profile, two auxiliary profiles are forced to the candidate that beats the one chosen, and their join contradicts a join of the Condorcet profile with a five-voter electorate. The computation adds that the ten profiles form an unsatisfiable set from which none can be dropped (dropping any one leaves a satisfiable set; that no other unsatisfiable set has fewer profiles is not examined), and that no profile is blocked on its own.

**The levels as the electorate grows.** Requiring the draws of two joins to agree on every pair of profiles they share turns weakly compatible families into empirical models. At eight voters such models exist. That holds for both readings of the join of an electorate with a copy of itself, p + p: two copies of p with separate draws (the reading of the lemma in Section 3b), or a single variable, which forces L(2p) = L(p). Since no deterministic rule exists at eight voters, no global section does either, so every such model is strongly contextual. *(Checked in Lean for the first reading, `lean/Consistency/ConsistencyModels.lean` (`model8`, `strongly_contextual`), with a rule in halves and draws in halves that depend only on the classes of the two electorates. Two joins share a pair of profiles without a Condorcet winner only as {u, w − u, w} and {u, w, u + w}.)* With the renamings of the alternatives as the symmetry, resolute neutral rules exist only up to two voters. At the Condorcet profile a neutral winner would have to be fixed by the 3-cycle, which is the isotropy obstruction of *Equivariant Obstructions*, stage 0, with or without consistency. *(Computed. Checked in Lean: a neutral consistent Condorcet extension up to two voters, `lean/Consistency/NeutralTwo.lean` (`neutral_two`), with neutrality asked of non-empty electorates; no neutral rule at the Condorcet profile, `lean/Loops/ProfileFacts.lean`.)* So the joins scenario passes through all four levels of *Four Levels* as the electorate grows. *(Checked in Lean as levels of one scenario, with p + p as one variable and non-empty electorates, `lean/Consistency/ElectorateScenario.lean`: `level4`, `level3`, `no_global` from eight voters and `level1` from nine; at eight voters the model from the double covering, `lean/Consistency/DoubleCover8.lean`, `level2`.)*

| Voters | Level | What exists | What fails, and where |
|---|---|---|---|
| up to 2 | 4, consistency | a neutral consistent Condorcet extension | |
| 3 to 7 | 3, symmetry breaking | consistent Condorcet extensions, none neutral | isotropy at the Condorcet profile |
| 8 | 2, contextuality | empirical models, no global section | the case split at the Condorcet profile, with a derived witness |
| 9 and more | 1, local inconsistency | no weakly compatible family | the blocking lemma at one profile, with direct witnesses |

Each step down is caused by the same profile, the Condorcet profile or a multiple of it, and each obstruction is closer to a single point than the one before. Young–Levenglick in the limit of vote shares is the last row. *(The levels are computed; the reading is interpretation.)*

**Reading.** Both certificates are the fixed-point-free map "beats" at the Condorcet profile. They differ in how a candidate x is blocked there.
- **For lotteries** the witness must be direct: an electorate with Condorcet winner x whose join with q has a Condorcet winner that beats x.
- **For deterministic rules** the witness may be derived. Q7 has no Condorcet winner (a and c tie), but its value is fixed by consistency on Q1 + Q5. A tie is resolved in one place and the resolution then serves as a witness. A lottery can split the probability at a tie, and the joint-draw inequality bites only when probabilities add up to more than one, so a derived witness is not available to it. That is the one voter between the thresholds.

Neither certificate uses a cover of an electorate by more than two parts, or overlapping parts. The lottery certificate is a star of three joins around one profile; the deterministic one adds one layer of joins below it. For the obstruction itself, therefore, the two-part joins of Section 3c suffice, and nothing cohomological is to be expected at this level. Overlaps between contexts matter only for the step from weakly compatible families to empirical models, and at eight voters that step can be taken, as long as the contexts are single joins. With whole electorates as contexts it cannot (Section 3e).

The lottery certificate also has the form of a fixed-point count. Each candidate's contribution at q is forced to zero, while the contributions must add up to one, the Euler characteristic of the simplex of lotteries. This is the bounded line of *Cycles and Twists* in additive form, and a candidate for the fixed-point index asked for in *Four Levels*, open problem 3. *(Interpretation.)*

## 3e. Whole electorates as contexts

The contexts of Sections 3c and 3d are single joins. A cover of an electorate by more than two sub-electorates, or by overlapping ones, is not among them. This section takes the largest contexts the problem allows and finds that the level at eight voters changes.

**The scenario.** Anonymous rules, three alternatives, electorates of at most n voters. The variables are as before, the winner W(p) at each non-empty profile p. A context is now an electorate N together with all its non-empty sub-electorates. A **local section** on N gives each of them a winner so that the Condorcet principle holds and every join u + v = w of sub-electorates of N satisfies "W(u) = W(v) implies W(w) = W(u)", with one variable for p + p. An **empirical model** is a probability distribution on the local sections of every electorate, such that two electorates induce the same distribution on the sub-electorates they share. Since the sub-electorates of N are themselves contexts, this is the same as asking that the distribution on N restricts to the distribution on each sub-electorate. In the language of presheaves: electorates ordered by inclusion, local sections as values, restriction as the map; a rule is a global section and a model a compatible family of distributions.

Three remarks place it.

- *It contains every cover.* If N is covered by sub-electorates S₁, …, S_k, overlapping or not, then the S_i, their intersections, differences and unions are all sub-electorates of N, and every relation between their winners that consistency implies is a chain of two-part joins inside N. So there is no further gluing condition for covers with more parts or with overlaps. What such covers add is a demand on the draws: the winners of all these electorates must be drawn together.
- *It has the same rules.* A global section is a consistent Condorcet extension, as in Section 3c. So deterministic rules exist up to seven voters and not from eight.
- *It asks more of a model.* Every join {p, q, p + q} lies inside the context of the electorate p + q. So an empirical model here restricts to an empirical model of the join scenario of Section 3d (with one variable for p + p), and there is none from nine voters.

That leaves eight voters, where the join scenario has empirical models.

**Proposition.** For three alternatives and eight voters, the scenario with whole electorates as contexts has no empirical model.

*Proof.* Take Q0, Q1, Q5 and Q7 = Q1 + Q5 from Section 3d, and an empirical model. Write P for probabilities in it; by compatibility, the joint distribution of the winners of two profiles is the same in every electorate that contains both.

1. P(W(Q1) = b) = 0, since Q1 + {bca} has Condorcet winner c and a single voter elects its first choice. Likewise for Q5, with the same voter.
2. In the electorate Q0 + Q1, of seven voters, the Condorcet winner is c. So W(Q0) = a excludes W(Q1) = a, and with step 1, W(Q0) = a implies W(Q1) = c with probability one. The same holds for Q5 in the electorate Q0 + Q5.
3. The electorate Q7 contains Q0, Q1 and Q5. There W(Q0) = a implies W(Q7) = a, because Q7 is Q0 joined with five voters whose Condorcet winner is a. And W(Q1) = W(Q5) = c implies W(Q7) = c.
4. Q0 and Q1 lie in both Q0 + Q1 and Q7, and Q0 and Q5 in both Q0 + Q5 and Q7. So in the electorate Q7 the event W(Q0) = a implies W(Q1) = W(Q5) = c by step 2, hence W(Q7) = c, and also W(Q7) = a. So P(W(Q0) = a) = 0.

The cyclic renamings give P(W(Q0) = b) = P(W(Q0) = c) = 0, and Q0 has no winner left. ∎ *(Proved; the steps are those of the deterministic certificate of Section 3d, which is checked in Lean as `det8`. The three facts used, one in each of the electorates Q0 + Q1, Q0 + Q5 and Q7, are checked by `scripts/consistency/electorate_contexts.py` for each renaming. Checked in Lean for eight voters and more,* `lean/Consistency/ElectorateContexts.lean` *(`level1`), in the frame of* `lean/Consistency/Scenarios.lean`*, by following supports between contexts (`transfer`) and with the three cases as renamings (`renamed`); that the global sections are the consistent Condorcet extensions as `global_iff`. The renamed cases are not the second and third cases of `det8`: there the single voter that rules out the third alternative need not belong to Q0, and in the second case it does not (cba). In an electorate it must be a sub-electorate of Q0 + Q1, so here it is the voter bca of Q0 and its renamings.)*

**What makes the difference.** The deterministic proof of Section 3d splits cases at Q0 and uses, in each case, two joins that end in the same profile: Q7 = Q0 + (five voters) and Q7 = Q1 + Q5. In the join scenario these are two contexts that share only Q7, so a model may draw them separately, and the case split does not carry over to probabilities. In the electorate Q7 they lie in one context: two different divisions of the same electorate into two parts, whose parts overlap (Q0 shares a voter with Q1 and two with Q5). Nothing more is needed. The common refinement has four parts, {abc}, {bca, cab}, {acb, cba, cba} and {acb, acb}. So the first cover with overlapping parts is already enough to close the window at eight voters.

Each of the three electorates has local sections, and the electorate Q7 alone has one with W(Q0) = a. Every electorate of at most eleven voters has a local section. *(Computed, same script.)* So the obstruction is not that some context is empty. It lies in the agreement between three contexts, and it is found by following supports, without any count of probabilities.

**The levels again.** With whole electorates as contexts and the renamings as symmetry, the table of Section 3d loses its third row: level 4 up to two voters, level 3 from three to seven, level 1 from eight. *(Checked in Lean,* `lean/Consistency/ElectorateContexts.lean` *(`level4`, `level3`, `level1`).)* The contextual models at eight voters, and the rule on a double covering that produces them (*Covers and Division*, Section 4), belong to the cover by single joins. By the Proposition they do not extend to whole electorates: there the two copies of a profile cannot be told apart consistently, whatever the matching. Whether lotteries that are only weakly compatible exist at eight voters in this scenario, with one lottery per profile but no agreement on pairs, is not decided here.

**Reading.** The one voter between the thresholds of deterministic rules and lotteries (Section 3d) comes from the choice of single joins as contexts. A lottery could split a tie because the two joins that would have held it to account were drawn separately. Once an electorate is asked to draw the winners of all its parts together, a lottery is a mixture of deterministic rules on that electorate, a tie resolved one way holds within each of them, and the derived witness is available again. So in the formulation with sub-electorates as the cover, drawing the winner does not postpone the failure of consistency, and the obstruction is of the first kind from the same electorate at which deterministic rules fail. *(Interpretation.)*

## 3f. Four alternatives

The thresholds of Section 3c are for three alternatives. For four, with anonymous rules and single joins as contexts:

| | joins only | joins and extensions |
|---|---|---|
| deterministic rules | a rule up to 4 voters, none from 5 | the same |
| lotteries, drawn jointly | a rule up to 6 voters, none from 7 | the same |

*(Computed by satisfiability, `scripts/consistency/four_alternatives.py`; the same program gives 8 and 9 for three alternatives.)*

**Lotteries, seven voters.** The certificate is again a star around one profile, and it can be checked by hand. Let q be the cycle of four voters abcd, bcda, cdab, dabc. In q, a beats b, b beats c, c beats d and d beats a, each by 3 to 1, and a ties with c and b with d. Let p_a = {abdc, adcb, dacb}. Its Condorcet winner is a, with 2 to 1 against d and 3 to 0 against b and c. In p_a + q, d has 4 of 7 against a, 4 of 7 against b (2 from q, 2 from p_a) and 4 of 7 against c (1 from q, 3 from p_a), so d is the Condorcet winner. The joint-draw inequality gives L(q)(a) ≤ L(p_a + q)(a) = 0. Turning the names a → b → c → d → a leaves q unchanged and gives witnesses for b, c and d. So L(q) is zero everywhere, which is impossible. *(Proved; checked in Lean,* `lean/Consistency/FourAlternatives.lean` *(`lot7`, with the witnesses and their renamings as `star`, `p_rot`, `q_rot`).)* There are six such stars, one for each cycle of the four candidates, and none within six voters. *(Computed.)*

With three alternatives the profile in the middle is the Condorcet profile doubled, six voters, because the single one has margins of 2 to 1, which a three-voter electorate overturns only together with its own winner. The cycle of four has margins of 3 to 1 and two tied pairs, and the tied pairs are where the witnesses enter. That is why the threshold falls from nine to seven.

**Lotteries, six voters.** There is a rule with probabilities in halves that depends only on the pairwise counts of a profile, gives a Condorcet winner probability one and satisfies the joint-draw inequality (J) on every join, and one that satisfies (E) as well. *(Computed, and the rule found is checked against the definition.)* For probabilities in halves, (J) says: certain in both parts gives certain in the join, and certain in one part and possible in the other gives possible in the join.

**Deterministic rules, five voters.** No consistent Condorcet extension exists from five voters; up to four there is one that depends only on pairwise counts, also with participation. *(Computed on all profiles.)* Unsatisfiable sets of profiles that cannot be reduced further have 46 to 49 members in the runs made, of two, three and four voters, together with the profiles that have a Condorcet winner; no proof by hand is offered. Brandt, Dong and Peters treat three candidates only and say that their arguments do not extend beyond; the bound for four was not found in the literature.

**Neutral rules.** At the two-voter profile {abcd, badc} the renaming that exchanges a with b and c with d leaves the profile unchanged and fixes no candidate. So a neutral rule exists for one voter only, where three alternatives allow two. *(Proved; that none exists from two voters is checked in Lean,* `lean/Consistency/FourAlternatives.lean` *(`no_neutral2`).)*

**Levels, for single joins.** Level 4 for one voter, level 3 from two to four, no global section from five, level 1 from seven. At five and six voters there are weakly compatible families and no global section. Whether their draws can be made to agree on shared pairs of profiles, as at eight voters for three alternatives, and whether a model survives with whole electorates as contexts, as it does not for three alternatives, was not computed. Every electorate of five or six voters has a local section. *(Computed, same script with `--local`.)*

**Reading.** The window between the two thresholds is two voters wide here, where it is one for three alternatives, and it lies lower. Both shifts come from ties. With four alternatives a profile of two voters can already lack a Condorcet winner in many ways, and each such profile is a place where a deterministic rule must decide and can be held to its decision. The combined scenario of Section 3c does not fail earlier than its join part. For four alternatives participation alone can be satisfied up to eleven voters (Brandt, Geist and Peters), so here consistency is by far the stronger of the two constraints. *(Interpretation.)*

## 3g. Regrouping: which rules do not depend on the districts

Consistency in the sense of Young compares the results of two electorates with the result of their union, where the two agree. A stronger demand puts the results themselves through the rule again: the voters are divided into groups, every group decides, and the decision is taken once more among the groups. A count can be formed group by group and gives the same total; a majority taken group by group does not (*A Ladder of Lost Properties*, "Grouping dependence in more detail"). This section says which rules pass, for the simplest ballots, a single vote for one alternative. It is written up as a draft, *Representative Consistency with Lotteries* (`papers/drafts/`).

A *rule* assigns to every finite profile of votes for alternatives from a fixed set a lottery over the alternatives. Assume it depends only on how many votes each alternative has, and gives positive probability only to alternatives that were voted for. Call it *independent of the grouping* if for every partition of the voters into groups the following gives the same lottery as the rule applied directly: a result is drawn in every group by the rule, independently between the groups; every member of a group is then counted as voting for the result of the group; and the rule is applied to these votes. The second step is the hierarchy weighted by size, as in an electoral college. Independence for all partitions gives independence for every hierarchy of groups within groups, by induction.

Two kinds of rule have the property.
- A **priority rule**: the alternatives are in a fixed strict order, and the highest one that received a vote wins.
- A **geometric rule**: the alternatives are in a fixed strict order and 0 < r ≤ 1 is a number. Line up the n voters by the order of their alternatives, the favoured alternatives first, and draw the voter in position i with probability proportional to r^i. That voter's alternative wins. For r = 1 the order plays no role and the rule is the random ballot. For two alternatives with k of n votes for the favoured one, it wins with probability (1 − r^k)/(1 − r^n).

**Theorem (independence of the grouping).** A rule is independent of the grouping exactly when there are a strict order of the alternatives, a number t and a number 0 < r ≤ 1 such that: if one of the first t alternatives received a vote, the highest of them wins; otherwise the geometric rule with ratio r is applied, in the given order. In particular:
1. the random ballot is the only such rule that treats the alternatives alike;
2. the priority rules are the only deterministic ones (this part is Chambers 2008, Corollary 1), so no deterministic rule that depends on the size of a majority is independent of the grouping;
3. a rule that treats two alternatives alike wherever these are the only ones voted for is the random ballot on them.

*(Proved here. The classification for three alternatives is confirmed by a search over the values on pairs, with every partition of up to five voters, and the closed form for four alternatives and up to six voters:* `scripts/consistency/grouping_independence.py`*. The theorem in both directions and item 1 are checked in Lean,* `lean/Consistency/RepConsistency.lean` *(`fam_repCons`, `thm1`, `cor2_neutral`). For what is known, see "Related work" at the end of this section.)*

*Proof that the rules listed have the property.* Suppose first that one of the first t alternatives received a vote, and let u be the highest. Every group with a vote for u returns u, no group returns anything higher, and so u wins after any grouping. Otherwise all votes are for the remaining alternatives, and so are all results of groups. Let S_j be the number of voters, after the groups have drawn, who count for one of the j most favoured alternatives, and s_j the number who voted for one of them. The geometric rule puts probability (1 − r^{s_j})/(1 − r^n) on these j alternatives. A group of size g with c such votes returns one of them with probability (1 − r^c)/(1 − r^g), so the expectation of r raised to its contribution to S_j is 1 − (1 − r^c)/(1 − r^g) · (1 − r^g) = r^c. The groups draw independently, so the expectation of r^{S_j} is r^{s_j}, and the expectation of (1 − r^{S_j})/(1 − r^n) is (1 − r^{s_j})/(1 − r^n). This holds for every j, which determines the lottery. For r = 1 the same holds by linearity, without independence. ∎

*Proof that there are no others.* Let q_xy be the probability that x wins when one voter votes x and one votes y.

*Pairs.* Take a profile with votes for x and y only, at least one each. Making one mixed pair a group shows that the probability f(i) that x wins with i votes satisfies f(i) = q_xy f(i + 1) + (1 − q_xy) f(i − 1), with f = 0 and f = 1 at the two ends. This is the gambler's ruin, with the unique solution above for 0 < q_xy < 1, r = (1 − q_xy)/q_xy, and with x or y winning for certain when q_xy is 1 or 0. In the same way, on any profile a mixed pair as a group reduces the lottery to profiles with fewer alternatives voted for, so the numbers q_xy determine the rule.

*Triples.* Take one vote each for x, y and z. With two votes for x and one for z, x wins with probability q_xz/(1 − q_xz(1 − q_xz)), by the previous step. Grouping {x, y} gives for x the probability q_xy q_xz/(1 − q_xz(1 − q_xz)), and grouping {x, z} gives q_xz q_xy/(1 − q_xy(1 − q_xy)). So either q_xy q_xz = 0, or the two pairs are equally mixed: q_xy(1 − q_xy) = q_xz(1 − q_xz).

If all three pairs are mixed, then all three are equally mixed: each has the value q or 1 − q for one q ≥ 1/2. If q > 1/2, say that x beats y when q_xy = q. If the three beat each other in a cycle, each wins with probability q(1 − q)/(1 − q(1 − q)), and three times this is 1 only for q = 1/2. So they are in a strict order, with one ratio.

If some pair is not mixed, say x beats y for certain, then the equation for x gives that the pair x, z is not mixed either. If x beats z for certain, x beats both. If z beats x for certain, the equation for z gives that the pair z, y is not mixed; either z beats both, or y beats z for certain. The last case is a cycle: grouping {x, y} then elects z and grouping {y, z} elects x. So in every triple with a pair that is not mixed, one alternative beats both others for certain.

*The whole set.* Write x → y when x beats y for certain. By the last step, → is transitive, and an alternative x that beats some y for certain beats for certain every z that does not beat x for certain. So the alternatives that beat something for certain are strictly ordered by → and beat every other alternative for certain: these are the first t. Among the others every pair is mixed, every triple is in a strict order with one ratio, and so they all are. By the step on pairs the rule is the one described. ∎

**Dependent draws.** The definition lets the groups draw independently. The proof for the geometric rules uses this, and for r = 1 it does not. That is the whole difference.

**Proposition (dependent draws).** Call a rule *independent of the grouping under dependent draws* if the two-stage procedure gives the same lottery for every partition and every joint law of the results of the groups in which each group's result has the law the rule gives it. The rules with this property are the priority chains on top of the random ballot: some alternatives at the head of an order win whenever voted for, and among the rest the random ballot decides. So the random ballot is the only such rule in which no pair of alternatives is decided for certain.

For a geometric rule with r < 1 and two alternatives, let two groups of sizes g₁ and g₂ draw with a covariance c between the events that each returns the favoured alternative, the other voters being single, s of them for the favoured alternative. Then the probability of the favoured alternative differs from the direct one by c · Δ, with Δ = φ(s + g₁ + g₂) − φ(s + g₁) − φ(s + g₂) + φ(s) < 0 and φ(k) = (1 − r^k)/(1 − r^n). Groups that tend to draw alike work against the favoured alternative, and groups that tend to draw differently work for it.

*Proof.* Independent draws are one joint law, so only the rules of the theorem are candidates. Where an alternative of the chain received a vote, the result is certain in every group that has such a vote, and the argument of the theorem does not use the joint law. Where the random ballot decides, the probability of an alternative is the expected share of the voters who count for it after the groups have drawn, and an expectation of a sum does not depend on the joint law. For the formula, the probability after the draws is φ(s + g₁X₁ + g₂X₂) with X₁, X₂ the indicators that the groups return the favoured alternative. A function of two indicators is a + bX₁ + b′X₂ + ΔX₁X₂, and its expectation depends on the joint law through E[X₁X₂] only, which is the product of the marginals plus c. φ is strictly concave in k for r < 1, so Δ < 0. A geometric rule with r < 1 on at least two alternatives therefore fails as soon as two mixed groups can be correlated. ∎ *(Proved here. The sign of Δ is checked for up to ten voters, part 4 of the script.)*

*Example.* Four voters, two for each of two alternatives, in two mixed pairs, r = 1/2. Directly, and with independent draws, the favoured alternative wins with probability 4/5. If the two pairs draw the same result, by one coin thrown for both, it wins with 2/3; if they draw as differently as their laws allow, with 13/15.

*Reading.* Draws in districts are seldom independent in practice: a shared device, a common procedure, or one event that moves all districts. The random ballot is indifferent to this, because it only ever uses an expected count. This gives a second form of the remark on what is conserved. For a geometric rule the conserved quantity is an expectation of a product over the groups, which needs independence; for the random ballot it is an expectation of a sum, which needs nothing. It also separates the random ballot from the rest of the family by a property that makes no mention of how the alternatives are treated: among the rules that leave something to chance on every pair, it is the only one whose result does not depend on how the districts' draws hang together. *(Interpretation.)*

**Groups that count once each.** In the definition a group counts by its size. If every group counts as one vote for its result, whatever its size, as in a chamber with one seat for each district, nothing is left to chance.

**Proposition (groups counted once).** With every group counted as one vote, the rules that are independent of the grouping are exactly the priority rules.

*Proof.* A priority rule passes: the highest alternative voted for is the result of some group and no group returns a higher one. Conversely, take votes for x and y only. Two voters for x form a group that returns x and then counts once, so the lottery does not change when a vote for x is removed while one remains, and the same for y. So x wins with the same probability q on every profile with both. With two votes for x and one for y, grouping a mixed pair gives q + (1 − q)q, so q is 0 or 1. Every pair is thus decided for certain; three alternatives that beat each other in a cycle are excluded as in the theorem; and grouping a mixed pair reduces any profile to a smaller one, which gives the priority rule of the resulting order. ∎ *(Proved here; for deterministic rules compare Bervoets and Merlin 2012. Part 5 of the script confirms that the priority rule passes and the random ballot fails.)*

So the random ballot composes because a group carries its size with it. Where the groups have equal sizes the two ways of counting agree, and the random ballot composes there; with unequal groups counted once, a voter in a small group weighs more, and no lottery rule absorbs that. Counting by size, or drawing a group with probability proportional to its size, is therefore not a detail of the hierarchy but the condition under which a lottery survives it. *(The last sentence is interpretation.)*

**Remarks.**
- *Without the condition on the support.* If the result may be an alternative that nobody voted for, there are more deterministic rules: any operation ∨ on the alternatives that is idempotent, commutative and associative, a semilattice, with the join of the votes cast as the result. These are all the deterministic ones that respect unanimity. This is Chambers' theorem (2008, Theorem 1); a priority rule is the case of a chain (his Corollary 1). The lottery rules without the condition on the support are not classified here.
- *What is conserved.* For a geometric rule the quantities r^{S_j} keep their expectation under every grouping; for the random ballot, the numbers of votes themselves do. This is an answer, for lottery rules, to question 1 of *A Ladder of Lost Properties*, which asks for an invariant of grouping dependence: independence of the grouping holds exactly where such a conserved quantity exists, and the invariant of a rule is the exponential scale r on which its votes add. For majority there is none. With three districts of three voters, the majority of district majorities differs from the overall majority in 10.5 percent of all profiles of votes for two alternatives, and with five districts of five in 15.3 percent (part 3 of the script; the nine-voter example of *A Ladder of Lost Properties* is of this kind). *(The percentages are computed.)*
- *Elsewhere in the project.* The case r = 1 is the fact behind the draw in *CORE and the Formal Results*, Section 3: uniform exclusions in any sequence leave every participant last with the same probability.

**Summary.**

| a group counts | the groups draw | rules independent of the grouping |
|---|---|---|
| by its size | independently | a priority chain on top of a geometric rule |
| by its size | in any dependence | a priority chain on top of the random ballot |
| once | either | priority rules only |

**Read for drawn winners.** The theorem concerns lotteries as wholes: the districts draw, and the rule draws again. If one winner is drawn at every profile and the same draw is used wherever the profile occurs, the random ballot does not pass on profiles of counts, and passes when the voters are told apart, by one order of the voters for all districts (*A Table of Conflicts by Level and Exit*, Section 3.4).

**Related work.** The property is Chambers' *representative consistency* (2008), stated by him for deterministic rules in exactly the form used here: every member of a district is treated as having voted for the district's result, and the rule is applied again, for every partition. He presents it as immunity against gerrymandering. What is his and what is added here:
- *His.* With unanimity and anonymity, the deterministic rules are the meets of a semilattice on the alternatives, which he calls partial priority rules (his Theorem 1); with the condition that the result received a vote, the order is linear (his Corollary 1). These are the semilattice rules of the remark below and the priority rules of the theorem. He also shows that restricting to districts of equal size admits no further deterministic rules (his Appendix B), and gives for an infinite set of alternatives the example of the mean of the votes, with a pointer to the bisymmetry equation for quasi-arithmetic means (Aczél 1948, as cited by him).
- *On lotteries* he has one sentence: the partial priority rules violate neutrality, and "neutrality can also be captured when lotteries are permitted". No rule or theorem is given.
- *Added here.* The rules that return a lottery: the geometric family, the random ballot as the only neutral one, the proposition on dependent draws, and the lottery part of the proposition on groups counted once. In Chambers' terms the theorem says how neutrality is captured: by the random ballot and by nothing else. The geometric rules are to the random ballot what the exponential means are to the arithmetic mean among the quasi-arithmetic means, which fits his pointer.

Bervoets and Merlin (2012) study the case in which the federal rule sees only the winners of the districts and not their sizes, again for deterministic rules, and allow different rules in the districts and at the top. With unanimity in the districts they find, for two candidates, the constant rules and the unanimity rules, and for any number of candidates rules in which every voter can overrule a unanimous vote of the others; with a weaker condition also parity rules. The proposition on groups counted once agrees with this and adds that lotteries do not help there. Hierarchies of majority councils without any demand of consistency go back to Murakami (1968) and Fishburn (1971). That drawing a ballot at random is not affected by the districting is claimed informally by Amar (1984). The consistency axioms studied for probabilistic rules (Brandl, Brandt and Seedig 2016) compare the lotteries of two electorates with that of their union and do not put results through the rule again. The formula for two alternatives is the fixation probability of the Moran process with selection (Moran 1958). *(Chambers was read in the working-paper version of 2003, Bervoets and Merlin in the published version; the other items are cited from abstracts. A lottery version of representative consistency was not found in a search of several rounds, which is not proof that there is none.)*

## 4. Reading

Taken together:

- A deterministic rule must choose between gluing and seeing cycles. Symmetric gluing forces linearity, and linear rules are blind to cycles. Seeing cycles forbids gluing, and determinism then forces an arbitrary break.
- In lotteries, symmetry, gluing and cycle sensitivity are jointly possible. The reconciling rule is a fixed point: the equilibrium of the game in which the candidates play against each other with the majority margins as payoffs. The obstruction to gluing is removed by convexification, as the obstruction to a symmetric choice was.
- What remains is strategy. Maximal lotteries are not strategy-proof; by Gibbard (1977) the only strategy-proof rules that are efficient ex post are random dictatorships, and by Gibbard (1978) and Theorem 6 of *Walls and Strategy*, avoiding the strategic regress costs ex ante efficiency. The obstruction moves one level up: from aggregating given preferences to reasoning about the preferences others will report.

On this reading the problem is resolved at one level by a fixed point and reappears at the next, which is the recursive pattern the wider project expects. *(Interpretation.)*

**Consequence for consensus with a random fallback.** Random dictatorship and maximal lotteries are the two distinguished lotteries in this picture: the first removes the strategic regress and ignores the pairwise structure; the second respects the pairwise structure and gluing, and leaves the regress. A consensus procedure with a fallback chooses between them, or between mixtures of them; comparing the two as fallbacks is a concrete question for the design of such procedures.

## 5. Open questions

1. Express the obstruction of Section 2 as an invariant of the arrangement of Condorcet regions around the cycle region, for three and for more candidates. For three candidates the answer is negative: the regions wind once around the hole, but the obstruction is pointwise (*The Global Form*, Section 10).
2. Section 3a explains the incompatibility of consistency over electorates and over clones for symmetric deterministic rules through positions and comparisons. Is there a blocking-type argument that covers the non-symmetric case as well?
3. Characterise how far maximal lotteries are from strategy-proofness, and compare them with random dictatorship as a fallback for consensus procedures. A related point concerns adding alternatives. When voters' utilities decrease concavely with distance in a space of positions, every voter prefers a candidate placed at the mean position of a lottery to the lottery itself (Jensen's inequality). A compromise therefore always exists against a lottery fallback, even where no position beats every other, as in McKelvey's theorem. Successive compromises can then be expected to move the remaining cycle into a small central region rather than remove it. The cost of a final lottery would then shrink with the size of that region. Whether deliberately sustained cycles can prevent this, and how far random removal deters them, are open.
4. Section 3b reads consistency and participation ex ante and ex post. Is there a single formulation, a scenario whose contexts are electorates and their extensions, in which both are constraints and the Condorcet principle is a boundary condition, so that both theorems become the statement that the scenario has no empirical model? *Answered in Section 3c*: both theorems are statements about sub-scenarios of one scenario, whose weakly compatible families reduce to lotteries with two families of linear conditions. For three alternatives the combination fails from the same electorate sizes as consistency alone. Section 3d shows that the obstructions at the thresholds are certificates built from two-part joins around the Condorcet profile, and that the weakly compatible families at eight voters can be made empirical models, so the scenario passes through all four levels as the electorate grows. Both points left open are answered for the cases computed. For four alternatives the combination fails from the same electorate sizes as the joins alone, 5 voters for deterministic rules and 7 for lotteries (Section 3f); from five alternatives on this is open. A formulation with covers by more than two, overlapping sub-electorates is the scenario with whole electorates as contexts (Section 3e); there the models at eight voters disappear, and consistency fails for lotteries from the same electorate as for deterministic rules.
5. Does the pattern "resolved by a fixed point, reappearing one level up" continue: is there a natural third level beyond aggregation and strategy?

## References

- Aczél, J. (1948). On mean values. *Bulletin of the American Mathematical Society* 54, 392–400.
- Amar, A. R. (1984). Choosing representatives by lottery voting. *Yale Law Journal* 93, 1283–1308.
- Baryshnikov, Y. (1993). Unifying impossibility theorems: a topological approach. *Advances in Applied Mathematics* 14, 404–415.
- Bervoets, S. and Merlin, V. (2012). Gerrymander-proof representative democracies. *International Journal of Game Theory* 41, 473–488.
- Brandl, F., Brandt, F. and Hofbauer, J. (2019). Welfare maximization entices participation. *Games and Economic Behavior* 114, 308–314. arXiv:1508.03538.
- Brandl, F., Brandt, F. and Seedig, H. G. (2016). Consistent probabilistic social choice. *Econometrica* 84, 1839–1880. arXiv:1503.00694.
- Brandt, F., Dong, C. and Peters, D. (2024). Condorcet-consistent choice among three candidates. arXiv:2411.19857. (Theorems 2, 3 and 4: subset-reinforcement from nine voters, reinforcement for anonymous rules from eight, for anonymous and neutral rules from five; rules may return sets.)
- Brandt, F., Geist, C. and Peters, D. (2017). Optimal bounds for the no-show paradox via SAT solving. *Mathematical Social Sciences* 90, 18–27.
- Fishburn, P. C. (1984). Probabilistic social choice based on simple voting comparisons. *Review of Economic Studies* 51, 683–692.
- Chambers, C. P. (2008). Consistent representative democracy. *Games and Economic Behavior* 62, 348–363.
- Fishburn, P. C. (1971). The theory of representative majority decision. *Econometrica* 39, 273–284.
- Gibbard, A. (1977). Manipulation of schemes that mix voting with chance. *Econometrica* 45, 665–681.
- Gibbard, A. (1978). Straightforwardness of game forms with lotteries as outcomes. *Econometrica* 46, 595–614.
- Moran, P. A. P. (1958). Random processes in genetics. *Mathematical Proceedings of the Cambridge Philosophical Society* 54, 60–71.
- Murakami, Y. (1968). *Logic and Social Choice*. Routledge and Kegan Paul.
- Rajsbaum, S. and Raventós-Pujol, A. (2025). A combinatorial topology approach to Arrow's impossibility theorem. *Social Choice and Welfare*. doi:10.1007/s00355-025-01609-7.
- Smith, J. H. (1973). Aggregation of preferences with variable electorate. *Econometrica* 41, 1027–1041.
- Strassen, V. (1965). The existence of probability measures with given marginals. *Annals of Mathematical Statistics* 36, 423–439.
- von Neumann, J. (1928). Zur Theorie der Gesellschaftsspiele. *Mathematische Annalen* 100, 295–320.
- Young, H. P. (1975). Social choice scoring functions. *SIAM Journal on Applied Mathematics* 28, 824–838.
- Young, H. P. and Levenglick, A. (1978). A consistent extension of Condorcet's election principle. *SIAM Journal on Applied Mathematics* 35, 285–300.
