# Open Problems, Stated for a Reader from Outside

*Eight questions written so that a mathematician who has read nothing else here can work on them. Problems 1 to 3 are questions of this repository. Problems 4 to 8 are open problems from the literature on social choice that the work here touches or stands next to; for each, what this repository has is said under "Here". Each has a statement, a motivation, what is known, and a guess at the difficulty; the format follows the collection [Math for AI Safety](https://github.com/Math-for-AI-Safety/MAIS). The statements of Problems 1 to 3 are ours and have not been reviewed by anyone outside. What is known from this repository is proved in the notes named, and checked in Lean where this is said. What is known from outside is as of December 2026; several of the sources are preprints of that year, and how far each was read is said in the references.*

## 1. Does the leader rule with memory reach the maximal lottery?

**Statement.** Let M be a skew-symmetric integer matrix indexed by a finite set of candidates, with no zero entry off the diagonal. (M_xy is the number of voters who prefer x to y minus the number who prefer y to x, for an odd number of voters with strict rankings.) A vector Z of real scores, one for each candidate, is given at the start. In each round let L be the candidate with the highest score and R the one with the second highest, ties broken by a fixed rule. Add M_LR to Z_L, and add M_xL to Z_x for every other candidate x. Let q_t be the frequencies with which the candidates have been L in the first t rounds.

There is exactly one probability vector p with pᵀM ≥ 0, the *maximal lottery*. Does q_t converge to p for every M, every starting vector and every tie rule? If so, at which rate?

**Motivation.** The rounds are approval voting among voters who answer remembered polls by a known rule of strategic voting: approve everyone preferred to the leader, and the leader if preferred to the challenger. The question is whether such play, which never rests in a single round, has a definite outcome in the long run, and whether that outcome is the lottery that no other lottery beats by majority. For systems that must decide together without a neutral outsider, it matters whether strategic behaviour has a predictable resting state at all.

**What is known.** In continuous time the play is fictitious play of the zero-sum game with payoff matrix M and converges at the rate 1/t. In rounds it converges at the rate 1/√t for three candidates, and for any number of candidates when every strong component of the majority relation has at most three members; both are checked in Lean. The open case is a strong component of four or more candidates, where the argument for three fails because several candidates can change the poll many times while one that is far behind climbs. Computed on 240 random profiles with up to six candidates, the frequencies approach p in every case. The play differs from fictitious play by a bonus to the current leader, and a proof has to show that this bonus grows more slowly than t. (*The Leader Rule with Memory as Fictitious Play*; *Strategy and the Maximal Lottery*.)

**Difficulty.** ★★, a research project. The tools are those of fictitious play in zero-sum games.

## 2. Do maximal lottery-lotteries exist for electorates in general position?

**Statement.** Let C be a finite set of at least three candidates and Δ the simplex of lotteries over C. Finitely many voters i have utilities u_i on C, extended linearly to Δ, and weights w_i > 0. For lotteries A and B let

  g(A, B) = Σ_i w_i · sign(u_i(A) − u_i(B)),

and for a probability measure μ on Δ let g(μ, B) be the integral of g(A, B) over A drawn from μ. Call μ a *maximal lottery-lottery* if g(μ, B) ≥ 0 for every lottery B. The electorate is in *general position* if no voter is indifferent between two candidates.

Does every electorate in general position have a maximal lottery-lottery?

**Motivation.** The rule was proposed for combining the values of several parties into one decision with compromises that ordinary maximal lotteries cannot express (Garrabrant 2022). Whether it is defined at all is the first question about it. The same object is the mixed equilibrium of two candidates competing for a majority on a simplex of policies, where existence for finitely many voters has been open for some time (Duggan 2007).

**What is known.** Without general position the answer is no: there is an electorate of four voter types, three of them each indifferent between two candidates, with no maximal lottery-lottery, verified in Lean by its author and again here. For electorates in which the voters indifferent between two given lotteries have measure zero the answer is yes (Kramer 1978). For a finite electorate in general position, any limit μ of solutions on finer and finer grids satisfies g(μ, B) ≥ 0 for every B that is not a pure candidate, with any number of candidates. With three candidates and no two voter types with parallel indifference lines, μ is maximal provided it has no atom away from the candidates. So the question is whether such limits can have atoms on an edge or where two indifference lines through candidates cross. These statements are checked in Lean. No electorate in general position without a maximal lottery-lottery was found among about 700 searched. (*Maximal Lottery-Lotteries after the Counterexample*.)

**Difficulty.** ★★ to ★★★. A proof for three candidates may need only a finer analysis of atoms; the general case may need a new idea.

## 3. Is there an apportionment rule for four states within quota and without the population paradox?

**Statement.** Fix a number h ≥ 7 of seats, say h = 7. A *rule* assigns to every vector p = (p_1, …, p_4) of positive integers (the populations of four states) a vector f(p) of non-negative integers adding up to h. It is *within quota* if every f_i(p) is h · p_i / (p_1 + … + p_4) rounded down or up. It shows a *population paradox* between p and p′ if there are states i and j such that p′_i / p′_j ≥ p_i / p_j while f_i(p′) < f_i(p) and f_j(p′) > f_j(p): the state that has grown relative to the other loses seats and the other gains.

Is there a rule within quota that shows no population paradox between any two populations? The rule need not treat the states alike. The same question may be asked with the narrower paradox in which p′_i ≥ p_i and p′_j ≤ p_j; a rule for the wide sense is one for the narrow.

**Motivation.** Balinski and Young's theorem says that no rule has both properties when there are four or more states and at least three more seats than states. Their rules treat the states alike, and from this it follows that a larger state gets no fewer seats, which the proof uses. For five or more states the conflict does not need this (Gölz, Peters and Procaccia 2024). For four it is not known. If a rule exists, four states are the one case in which the conflict is a matter of symmetry: rules exist, none treats the states alike, and naming the states is an exit, as naming a voter is in Arrow's theorem. If none exists, the conflict is of the same kind for every number of states from four on: no rule and no lottery over rules. In the terms of this repository the first is level 3 and the second level 1 (*A Table of Conflicts by Level and Exit*, Section 3.3).

**What is known.** For three states Webster's rule has both properties (Balinski and Young 1982, cited by Gölz, Peters and Procaccia). For five states and ten seats there is no rule, and the argument extends to more states (Gölz, Peters and Procaccia, Theorem 1); they leave four states open. With the condition that a larger state gets no fewer seats there is none for four states and seven or more seats: two populations suffice, in the proportions (601, 81, 80, 78) and (479, 239, 60, 62) for seven seats (checked in Lean). Since every population has finitely many apportionments within quota and the condition concerns two populations at a time, a rule exists exactly when one exists on every finite set of populations, so a negative answer has a finite certificate. For seven seats a rule exists on all populations with total 28 and on all with total 35, and on the 48 populations obtained from the two above by permuting the states (computed, `scripts/contextuality/apportionment_levels.py`). These sets are coarse: the two populations above need a total of 840.

**Difficulty.** ★ to ★★. Either a finite set of populations found by a directed search, or a construction of a rule that favours some states.

## 4. What is the least metric distortion of a voting rule that may use chance?

**Statement.** Voters and candidates are points of a metric space with distance d. Each voter ranks the candidates by increasing distance. A rule sees only the rankings and returns a lottery over the candidates. The cost of a candidate c is the sum of the distances d(v, c) over the voters v. The *distortion* of the rule is the largest value, over all profiles of rankings and all metrics that give rise to them, of the expected cost of the drawn candidate divided by the least cost of any candidate.

What is the least distortion that a rule can have? Is it the limit, about 2.1126, of the lower bounds of Charikar and Ramakrishnan?

**Motivation.** Rankings say who is preferred and not by how much. A rule that sees only rankings, as a system does that learns from comparisons made by many people, must sometimes choose an outcome that costs far more than the best one. The distortion says how much more at worst. For rules without chance the answer is 3; with chance it is lower and not known.

**What is known.** Two voters and two candidates show that no rule without chance does better than 3 and none with chance better than 2 (Anshelevich and others 2018 †), and a rule without chance reaches 3 (Gkatzelis, Halpern and Shah 2020 †). That 2 can be reached with chance was refuted: there are lower bounds for every number of candidates, tending to about 2.1126 and optimal for three (Charikar and Ramakrishnan 2022). The first rule below 3 has distortion under 2.753; it mixes maximal lotteries with a rule that lets a voter drawn at random choose from a weighted uncovered set (Charikar, Ramakrishnan, Wang and Wu 2024). Two preprints of 2026 come close to the lower bound, both with lotteries of the following kind. A *stable k-lottery* is a lottery p such that for every candidate c, the chance that a voter drawn at random prefers c to each of k independent draws from p is at most 1/(k + 1); for k = 1 this is a maximal lottery. Cai and others (2026) generalise these and reach 2.1248; stable 2-lotteries alone have distortion 7/3. Shah (2026) draws the number of draws at random, from 1, 2 and 32 with fixed chances, and reaches 2.13609, and shows that every lottery of that kind has distortion above 2.136 on some profile. (That paper states that its results are checked in Lean; its text describes the upper bound as checked by exact arithmetic in programs.) So the answer lies between about 2.1126 and 2.1248.

**Here.** No bound on the distortion. The same lotteries occur as resting points of a process: an urn of past decisions from which a voter is shown K draws and takes her favourite rests at a lottery of which K − 1 draws satisfy the inequality above with 1/K, so the number of draws runs from the maximal lottery to the random ballot through stable lotteries (*An Urn with K Draws*, Proposition 2; proved, not in Lean). For utilities between 0 and 1 that fit given rankings, the worst loss of a lottery p is the largest expected share of voters who prefer one fixed candidate to the one drawn, and for a maximal lottery this is at most one half, which is sharp (*Bounds on the Loss from Rankings*, Lemma 1 and Proposition 2). That is a bound on a difference of utilities and not on a ratio of distances, so it says nothing about the distortion. Whether the lottery with a random number of draws is the resting point of some process of the urn's kind has not been asked.

**Difficulty.** ★★★. What is left is an interval of about 0.012, and it is not clear that lotteries of this kind contain a best rule.

## 5. Is the Condorcet dimension of every election at most four?

**Statement.** Finitely many voters have strict rankings of finitely many candidates. A set W of candidates is a *Condorcet winning set* if for every candidate y outside W, fewer than half of the voters prefer y to every member of W. The *Condorcet dimension* of an election is the size of its smallest Condorcet winning set; an election with a Condorcet winner has dimension one.

Does every election have a Condorcet winning set of four candidates? More generally: for each k, what is the least α such that every election has a set of k candidates to all of which fewer than a share α of the voters prefer any one outsider?

**Motivation.** A majority cycle means that whoever is chosen, most voters would have preferred someone else. The question is whether a small body in place of one winner removes this: whether a bounded number of representatives can always be chosen so that against any outsider most voters are content with one of them, for an electorate of any size and any number of options.

**What is known.** The dimension is at most the logarithm to base 2 of the number of candidates, rounded up, and elections of dimension three exist (Elkind, Lang and Saffidine 2015; the smallest known has six voters and six candidates, found by Geist; both as cited by Charikar and others 2025). Every election has dimension at most six, and a set of k candidates as in the second question exists whenever α/(1 − ln α) ≥ 2/(k + 1) (Charikar and others 2025). For α < 2/(k + 1) such a set need not exist (cited there), and the authors conjecture that α ≥ 2/(k + 1) always suffices, which for k = 3 would make the dimension at most three. The dimension is at most five (Nguyen, Song and Lin 2025). A public page of open problems reports an election of dimension four, found by an AI system in November 2026 and formalised in Lean, too large for the page's own verifier (Epoch AI 2026); we have not seen the election. If it stands, the conjecture fails for k = 3 and the answer to the first question decides between four and five.

**Here.** No work on the question. The version with a lottery in place of a fixed set is in the notes: for a maximal lottery, the expected share of voters who prefer a fixed candidate to the one drawn is at most one half (*Bounds on the Loss from Rankings*, Proposition 2), and K − 1 draws from the resting point of the urn with K draws leave at most 1/K (*An Urn with K Draws*, Proposition 2). The proofs of the bounds six and five start from lotteries of this kind and show that some set in their support does nearly as well. The difficulty is in that step from a draw to a fixed set: with a draw the share is 1/(k + 1), for a fixed set the conjectured value was twice that.

**Difficulty.** ★★★ for a proof that four suffice; a second election, with dimension five, would be found by search or construction and would close the question from the other side.

## 6. Is there a consistent rule inside the core of committee elections?

**Statement.** Fix a finite set C of candidates and a number k of seats. An *electorate* E is a finite list of approval sets A_i ⊆ C, one for each of its n voters. A set W of k candidates (a committee) is in the *core* of E if there are no set T ⊆ C and group S of voters with |S| ≥ |T| · n / k such that every voter i in S approves more members of T than of W. A *rule* f gives every electorate a non-empty set of committees. It is *consistent* if, whenever f(E) and f(E′) have a committee in common, f(E + E′) = f(E) ∩ f(E′), where E + E′ is the two lists joined.

For k ≥ 8, is there a consistent rule with f(E) contained in the core of E for every electorate E? If not, what are the least k and the least numbers of voters at which none exists on the electorates up to that size?

**Motivation.** A body that represents many should be proportional: no group large enough to deserve some seats should be able to name seats that all its members like better. It should also compose: if two electorates would each choose a committee, their union should choose it, since otherwise the result depends on where the line between them was drawn. Majority decisions fail the second across levels of delegation, and proportional lotteries meet it. Committees are the proportional case without chance, and the question is whether they can meet both.

**What is known.** The core is never empty (Becker, Greger and Peters 2026, a preprint; the case stated here is checked in Lean by its authors), which had been open since 2016. Proportional approval voting, which chooses the committees W that maximise the sum over voters of 1 + 1/2 + … + 1/|A_i ∩ W|, is consistent, since it maximises a sum over voters. All its committees are in the core for k ≤ 7; for k = 8 some committee it chooses is always in the core and some may not be; and there are electorates in which its only committee is outside the core, one with 27 voters and one with k = 10 and 20 voters (Peters 2025, the second from Aziz and others 2017). So the answer is yes for k ≤ 7. Among the rules that maximise a sum of scores depending on |A_i ∩ W|, proportional approval voting is the only one that meets a condition weaker than the core (Aziz and others 2017 †), so none of them answers the question once its committees leave the core. With voters and candidates treated alike and a condition of continuity, consistent rules have been characterised as rules of this kind when they rank all committees (Lackner and Skowron 2021a), and several of them, proportional approval voting included, also as rules that choose (Lackner and Skowron 2021b, of which we have seen the abstract). If that covers every symmetric continuous rule that chooses, the rules left for a positive answer name voters or candidates, as in the conflicts of Arrow and of Young and Levenglick; we have not checked this. The rule by which the core was proved non-empty agrees with proportional approval voting when the approval sets are those of disjoint parties with enough candidates; whether it is consistent is not said in the paper and is the first thing to test.

**Here.** The question is from `notes/alignment/lean-targets.md`, Section 2.3. One half of consistency holds for the core itself: a committee in the cores of E and of E′ is in the core of E + E′, because the voters who prefer T to W in the union are those of the two parts, so if they reach the quota in the union they reach it in one part. The other half fails: with four candidates a, b, c, d and two seats, E one voter approving {b, c}, and E′ four voters approving {b, c}, {a, b, c}, {a, d}, {a, c, d}, the two cores share only {b, c}, and every committee is in the core of E + E′ (proved in the last sentence but one, and both checked by enumeration on 16,000 pairs of electorates with up to six candidates, `scripts/consistency/core_join.py`; not in Lean). So for k = 8 the committees of proportional approval voting that are in the core form a rule with the first half, and whether it has the second is not examined. The surroundings are worked out for single winners and for lotteries: majority decisions do not compose across levels, the random ballot is the only neutral lottery that does (draft *Representative Consistency with Lotteries*), and consistent rules that elect every Condorcet winner end at eight voters, or nine with lotteries (*Consistency as an Extension Problem*). The search used there on electorates as contexts applies with committees in place of winners.

**Difficulty.** ★★. For k = 8 a finite question about one rule; beyond it a search for a finite set of electorates, or a rule that favours some candidates.

## 7. Is the core non-empty when candidates have costs?

**Statement.** There are n voters, a finite set C of projects with costs c(x) > 0, a budget B, and approval sets A_i ⊆ C. An outcome is a set W of projects of total cost at most B. It is in the *core* if there are no set T of projects and group S of voters such that the cost of T is at most B · |S| / n and every voter in S approves more projects in T than in W. With all costs equal to one and B = k this is the core of Problem 6.

Is the core non-empty for all costs and all approval sets?

**Motivation.** Seats all cost the same; projects do not. A shared budget, of money, compute or attention, is spent on items of different size, and a group that makes up a tenth of those concerned may ask for a tenth of the budget to be spent as it likes. The proof for committees is for candidates of equal cost. The question is whether a proportional outcome still exists when the pieces differ in size.

**What is known.** For equal costs the answer is yes (Becker, Greger and Peters 2026b; in what we read of that paper, costs are not treated). The count of approved projects is essential to the question. If a voter's gain is measured by the cost of her approved projects in the outcome, or by several related measures, the core can be empty (Maly 2023), and with arbitrary additive utilities it can be empty as well, the smallest known example having six voters (Fain, Munagala and Shah 2018 and Peters, Pierczyński and Skowron 2021, both as cited by Becker, Greger and Peters 2026a). For the count the question is stated as open by Maly (2023) and again by Becker, Greger and Peters (2026a, Section 7.1). There the method that settles up to seven distinct approval sets for equal costs, rounding a fractional outcome, is shown to fail already for three voters when projects cost 2. A proof for uniform costs or at most four projects was posted in 2021 and later withdrawn by its author (Meir, arXiv:2104.05082).

**Here.** Nothing. The nearest are the statements on composition named under Problem 6.

**Difficulty.** ★★★. Whether the certificates by payments of the proof for equal costs extend is the first thing to find out; a small instance with an empty core would be found by search.

## 8. Do four agents always have an allocation that is envy-free up to any good?

**Statement.** There are n agents and finitely many goods. Agent i has a value v_i(g) ≥ 0 for every good g, and values a set of goods at the sum. An *allocation* gives every good to exactly one agent; X_i is what agent i receives. It is *EFX* if for all agents i and j and every good g in X_j, agent i values X_i at least as much as X_j without g.

Does every instance with four agents have an EFX allocation? Every instance with n agents?

**Motivation.** When things that cannot be split are divided, someone may envy someone. EFX is the strongest guarantee still hoped for: the envy goes as soon as any one good is taken from the envied share. Each agent can check it from its own values alone, without trusting an appraiser, which is what a floor has to allow. Of the eight problems this is the one furthest from the rest of the repository, and it is included as the main open problem of fair division.

**What is known.** EFX allocations exist for two agents and for agents with the same values (Plaut and Roughgarden), for three agents (Chaudhury, Garg and Mehlhorn), and for any number of agents with at most three different valuations among them (all as cited by Mahabadi and others 2026 and He and Tao 2026). For four agents: one exists that leaves at most one good unallocated (Berger and others 2022); one exists with "any two goods" in place of "any good" (Ashuri, Gkatzelis and Sgouritsa 2025); and a full one exists when there are at most nine goods (Alkassar, Fouz and Mehlhorn 2026, as cited by Mahabadi and others). From these, an instance of four agents without an EFX allocation would need four different valuations and at least ten goods (our inference from the cited results). EFX cannot always be had together with Pareto optimality: there is an instance with four agents and eight goods in which no allocation has both (Mahabadi, Ramakrishnan and Tarnawski 2026). For chores, where costs take the place of values, the answer is no: there is an instance with four agents and 13 chores, two kinds of agents and three levels of cost, without an EFX allocation, and one for every larger number of agents; the authors say that their construction does not carry over to goods (He and Tao 2026).

**Here.** Nothing.

**Difficulty.** ★★★. Open since the notion was introduced, with many partial results.

## References

Entries marked † are cited from memory or through another source. The papers for Problems 4 to 8 were read in December 2026 in their abstracts and in extracts of the full text, not line by line; where only the abstract was seen, or a result is taken from another paper's account of it, this is said.

- Alkassar, Fouz and Mehlhorn (2026). Complete EFX allocations exist for four additive agents and up to nine goods. arXiv:2608.08590. † (through Mahabadi, Ramakrishnan and Tarnawski)
- Anshelevich, E., Bhardwaj, O., Elkind, E., Postl, J. and Skowron, P. (2018). Approximating optimal social choice under metric preferences. *Artificial Intelligence* 264, 27–51. † (through Charikar, Ramakrishnan, Wang and Wu)
- Ashuri, A., Gkatzelis, V. and Sgouritsa, A. (2025). EF2X exists for four agents. *Proceedings of AAAI 2025*. Abstract.
- Aziz, H., Brill, M., Conitzer, V., Elkind, E., Freeman, R. and Walsh, T. (2017). Justified representation in approval-based committee voting. *Social Choice and Welfare* 48, 461–485. † (the example through Peters)
- Balinski, M. L. and Young, H. P. (1982). *Fair Representation: Meeting the Ideal of One Man, One Vote*. Yale University Press. †
- Becker, P., Greger, M. and Peters, D. (2026a). Core existence in approval-based committee elections with up to seven voter types. arXiv:2605.06194.
- Becker, P., Greger, M. and Peters, D. (2026b). Existence of the core in approval-based committee elections. arXiv:2609.11912. Read in its first two thirds.
- Berger, B., Cohen, A., Feldman, M. and Fiat, A. (2022). Almost full EFX exists for four agents. *Proceedings of AAAI 2022*. arXiv:2102.10654. Abstract.
- Cai, Z., Frank, F., Hastings, J., Ramakrishnan, P., Wang, K. and Ye, Q. (2026). Stable voting rules on the edge of optimal metric distortion. arXiv:2609.08259. Abstract.
- Charikar, M., Lassota, A., Ramakrishnan, P., Vetta, A. and Wang, K. (2025). Six candidates suffice to win a voter majority. arXiv:2411.03390.
- Charikar, M. and Ramakrishnan, P. (2022). Metric distortion bounds for randomized social choice. *Proceedings of SODA 2022*. arXiv:2111.03694. Abstract.
- Charikar, M., Ramakrishnan, P., Wang, K. and Wu, H. (2024). Breaking the metric voting distortion barrier. *Proceedings of SODA 2024*. arXiv:2306.17838.
- Duggan, J. (2007). Equilibrium existence for zero-sum games and spatial models of elections. *Games and Economic Behavior* 60, 52–74.
- Elkind, E., Lang, J. and Saffidine, A. (2015). Condorcet winning sets. *Social Choice and Welfare* 44, 493–517. † (through Charikar and others 2025)
- Epoch AI (2026). Condorcet winning sets. FrontierMath open problems, epoch.ai/frontiermath/open-problems/condorcet-winning-sets, as of 13 December 2026.
- Fain, B., Munagala, K. and Shah, N. (2018). Fair allocation of indivisible public goods. *Proceedings of EC 2018*. † (through Becker, Greger and Peters 2026a)
- Garrabrant, S. (2022). Maximal lottery-lotteries. Post on the AI Alignment Forum. †
- Gkatzelis, V., Halpern, D. and Shah, N. (2020). Resolving the optimal metric distortion conjecture. *Proceedings of FOCS 2020*. † (through Charikar, Ramakrishnan, Wang and Wu)
- Gölz, P., Peters, D. and Procaccia, A. D. (2024). In this apportionment lottery, the house always wins. arXiv:2202.11061, the version accepted by *Operations Research*. Read in part (Sections 1 to 3).
- He, W. and Tao, B. (2026). EFX for additive chores: nonexistence, Pareto incompatibility, and bi-valued existence. arXiv:2606.08872. Read in its first half.
- Kramer, G. H. (1978). Existence of electoral equilibrium. In *Game Theory and Political Science*, ed. P. Ordeshook. † (through Duggan)
- Lackner, M. and Skowron, P. (2021a). Consistent approval-based multi-winner rules. *Journal of Economic Theory* 192, 105173. Abstract.
- Lackner, M. and Skowron, P. (2021b). Axiomatic characterizations of consistent approval-based committee choice rules. arXiv:2112.10407. Abstract.
- Mahabadi, S., Ramakrishnan, P. and Tarnawski, J. (2026). Pareto inefficiency of EFX. arXiv:2610.29201.
- Maly, J. (2023). The core of an approval-based PB instance can be empty for nearly all cost-based satisfaction functions and for the share. arXiv:2311.06132. Abstract.
- Nguyen, T., Song, H. and Lin, Y.-S. (2025). A few good choices. arXiv:2506.22133. Abstract.
- Peters, D. (2025). The core of approval-based committee elections with few seats. *Proceedings of IJCAI 2025*. arXiv:2501.18304.
- Peters, D., Pierczyński, G. and Skowron, P. (2021). Proportional participatory budgeting with additive utilities. *Proceedings of NeurIPS 2021*. † (through Becker, Greger and Peters 2026a)
- Shah, N. (2026). Draw, then draw: the metric distortion of random-size stable lotteries. Manuscript, cs.toronto.edu/~nisarg/papers/metric-distortion.pdf, as of 14 December 2026.
