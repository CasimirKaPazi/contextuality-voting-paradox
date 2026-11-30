# Lean roadmap

What is still to be formalised, and in which order. What is already checked is indexed in `README.md` in this folder. The items are grouped by three questions: what later work needs as a base, what is nearly finished, and which main claims of the project still rest on proofs by hand or on computation alone.

## In place

Each line names the main results already checked, by thread of the project roadmap (`notes/roadmap.md`).

- **A (consistency as non-contextuality).**
  - Theorem 2 (`Consistency.lean`).
  - Theorem 4 with the necessary direction of Lemma 3 (`JoinLotteries.lean`), and Lemma 3 in both directions with the coupling lemma behind it (`Couplings.lean`).
  - The reduction proposition of *Consistency as an Extension Problem*, Section 3c (`ConsistencyScenario.lean`).
  - The certificates of Section 3d: no deterministic rule from 8 voters, no lottery rule with the join inequality from 9, for anonymous rules (`ConsistencyCertificates.lean`).
  - The existence side for deterministic rules: up to 7 voters a rule that elects the Condorcet winner, is consistent on joins and satisfies participation, for anonymous rules (`ConsistencyExistence.lean`).
  - The existence side for lotteries: up to 8 voters a rule that gives the Condorcet winner probability 1 and satisfies (J) and (E), for anonymous rules (`ConsistencyLotteries.lean`).
  - The frame of scenarios and the four levels, with Proposition 1, division (`Scenarios.lean`).
- **B (where the symmetry goes).**
  - The isotropy lemma for any group action (`Isotropy.lean`).
  - The discrete degree for three alternatives, Lemmas 1–4 and Proposition 1 of *The Global Form*, Arrow's theorem as a degree (`GlobalForm.lean`).
  - The degree for strategy-proof rules, Lemmas 5–6 and Proposition 3 of *The Global Form*, the Gibbard–Satterthwaite theorem for three alternatives as a degree (`GlobalFormSP.lean`). Proposition 6 for strategy-proof rules into outcomes (`SPSymmetry.lean`).
  - Lemma 2 and Propositions 1, 3 and 4 of *Equivariant Obstructions*, for local Pareto rules and, for Proposition 4, SD-SP lotteries without Gibbard 1977 (`LocalPareto.lean`, `SPDegree.lean`).
  - The real degree and Proposition 2 of *The Global Form*, for mixtures of dictatorships and anti-dictatorships and for every empirical model of Arrow's scenario with three alternatives (`GlobalFormReal.lean`, `RealDegreeBridge.lean`).
- **Arrow and Gibbard–Satterthwaite as scenarios.**
  - Theorems 5 and 5′ of *Four Levels* (`ProbabilisticArrow.lean`, `PathPinning.lean`, `ArrowGeneral.lean`, `ArrowBase.lean`).
  - Arrow's scenario as an instance of the frame: every empirical model is non-contextual (Theorem 5′), the global sections are the dictatorships (Arrow's theorem, derived from Theorem 5′), level 3 for the voters' permutations, and division (`ArrowScenario.lean`).
  - The Gibbard–Satterthwaite scenario, Proposition 1 to Corollary 2. Corollary 2 without hypothesis, through Gibbard's random dictatorship theorem (`RandomDictatorship.lean`) (`JointDraws.lean`, `Rankings.lean`, `GSScenario.lean`, `GSTopTwo.lean`, `GSCorollary.lean`).
  - Propositions 1 and 2 of *The Equality Criterion and Reversal* (`EqualityCriterion.lean`, the second through `RandomDictatorship.lean`).
- **C (cycles and twists).**
  - Propositions 1–5 and remark (d) of *Cycles and Twists* (`ValueSpaces.lean`, `ProbLine.lean`, `CircleTournaments.lean`, `Nerve.lean`).
  - Propositions 1–3 of *Loops of Relations* (`LoopsOfRelations.lean`).
  - Propositions 1 and 2 of *Covers and Division*, with the bound and the K-fold cover, and the corollary (`Covers.lean`, `CoversDecomp.lean`).
- **D (strategy as a halting problem).**
  - Gibbard (1973), Lemma 2 and Theorem 3 (`Arrow.lean`, `Gibbard73.lean`, `Diagonal.lean`, `Dichotomy.lean`).
  - The corollary of *What Cannot Be Defined from Inside*: composite procedures (`Composition.lean`).
  - Theorem 6, with Gibbard's 1978 Corollary 2 as a hypothesis (`Lotteries.lean`).
  - Burial (`Burial.lean`).
  - The certificates of Proposition 4 (`RationalDiagonal.lean`).
  - Proposition 5 (`NonTight.lean`).
  - Proposition 5″, the tight form without a rational diagonal (`TightCounterexample.lean`).
  - Proposition 5‴, the exact criterion for three outcomes (`ThreeOutcomes.lean`), and the common frame for two-player forms (`TwoPlayer.lean`).
  - The theorem for three outcomes of *The rational diagonal on totally tight game forms*, for forms with (R) and so for totally tight forms (`TotallyTight.lean`), and for games of perfect information, which have (R) (`GameTree.lean`).
  - Proposition 7, approval with a veto (`ApprovalVeto.lean`).
  - The summary and its update rule behind Proposition 5′ (`SummaryAutomaton.lean`).
- **G (CORE).** The draw, the decomposition of holdings, the theorem for one dimension, the mean of the peaks with the members' value under efficiency, the mean rule, safe agreements (parts 1 and 2), the veto-kept floor and the stages of the call game (`CoreDraw.lean`); the call game as one tree, with existence of a subgame-perfect equilibrium in undominated votes, every equilibrium one Raiffa step, and uniqueness of the values (`CallGame.lean`, Markov strategies); the proposition on concave loss, all four parts (`CoreConcave.lean`); cautious proposers (`CoreCautious.lean`); on a line no strategy-proof rule improves on the random ballot without harm, from the characterisation of Ehlers, Peters and Storcken (`CoreRandomBallot.lean`); part 3 of safe agreements (`CoreStrassen.lean`), with Strassen's theorem for finitely supported lotteries proved (`Strassen.lean`).
- **Strategic information.** Propositions 1–3, the Smith set, and the steps of Proposition 4 (`LeaderRule.lean`); Propositions 5 and 6, which derive the best replies from the weights of ties, and the counting of Proposition 4 for an abstract sequence of leaders (`StrategicInformation.lean`); Proposition 4 as one statement for the walk with memory, with ties (Proposition 7) and without, and the bridge from positions to utilities (`MemoryWalk.lean`); the frame of the strategic count as a matrix, with the Proposition (counts) and the Lemma (one voter) of the README, Section 2 (`StrategicCount.lean`).
  - *Bounds from Criteria*: Lemma 1 and the first part of Propositions 2 and 7 (`Certification.lean`); the count 2^(m−1) of Proposition 2, Proposition 3 and Corollary 5, with the rank of a count of totals as a hypothesis (`LeaderRank.lean`); Proposition 7, the count a(G) with the directions without a cycle (`Ladder.lean`), and Corollary 8 (`CondorcetNaming.lean`); Proposition 4 (`OppositeVoters.lean`).
  - *The Ballot Polytope*, Propositions 2 and 4 (`BallotPolytope.lean`); *What a Ballot Reveals*, Propositions 2, 3 and 4, the last for preferences with ties (`Revelation.lean`); *Intensities and the Utilitarian Target*, Propositions 1 and 4 (`Intensity.lean`); *The Honest Axis*, Proposition 2 (`Honest.lean`); *Limits from Statistics and Coding*, Propositions 1 and 2, with Fano's inequality (`Limits.lean`).
- **Equality of voters and alternatives.** Propositions 1 to 5 with the example of Section 4, with clones as a pair (`EqualityVA.lean`); the Lemma on clones and maximal lotteries, for any set of clones on margin matrices, and for profiles with a pair of clones (`ClonesMaximal.lean`); Proposition 10 and the remark on sets of winners (`ClonesWinners.lean`); Proposition 20, the Schulze method, conditions 1′ and 2′ on margin matrices (`Schulze.lean`); Proposition 19, ranked pairs, condition 2′ on margins and condition 1′ for the orders of Zavist and Tideman on strengths (`RankedPairs.lean`); Proposition 12, score voting with ties broken by random voters in turn (`ScoreVoting.lean`); Proposition 13, BTR-score, the lemma on kings, condition 2′ and condition 1′ for each order (`BTRScore.lean`); the existence of maximal lotteries, condition 1′ of Propositions 6 and 15 (a), Proposition 15 (c) for best first and worst last, Proposition 7 (a) and (c), and Proposition 9 on margins (`MaximalLotteries.lean`); Proposition 15 (b), the voter votes again, with (c) for it, the existence of the limit of Proposition 16 for fixed exponents, and Proposition 17 for strict rankings (`VoteAgain.lean`). The other propositions from 6 to 20 are not formalised (Section 3 below).

## 1. Foundations to build on

These are definitions and toolkits that several later items need. Doing them first keeps later files from each bringing their own encoding.

1. **One frame for two-player game forms.**
   - In place: `TwoPlayer.lean`, on the definitions of `NonTight.lean`, with player 2's side through the transpose, strict Nash strategies, and the bridge to `SummaryAutomaton.lean`. `TightCounterexample.lean` uses it.
   - Not bridged: `RationalDiagonal.lean` (certificates for voting rules on lists of rankings) and `Gibbard73.lean` (n players, relations).
   - Proposition 5‴, Theorems A and B of *A tight form without a rational diagonal*, is in place in the frame (`ThreeOutcomes.lean`).
   - Proposition 7, approval with a veto, is in place for any number of players (`ApprovalVeto.lean`, with its own n-player notion of a strict Nash strategy).
   - In place: the chain conjecture stated in the frame, the theorem from it (`Chain.lean`), and the reduction to seven outcomes (`ChainReduction.lean`). What remains of thread D is the searches.
2. **Lotteries and joint draws as a toolkit.**
   - In place: Lemma 3 in both directions and the coupling lemma (`Couplings.lean`).
   - In place as well: Strassen's theorem for a chain, on the positions of a ranking (`mono_iff_dom`).
   - Open: moving the couplings and kernels of `JointDraws.lean` next to them, if a second use appears.
   - Value: the reduction proposition of *Consistency as an Extension Problem*, Section 3c (conditions J and E), now in place (`ConsistencyScenario.lean`).
   - Effort: small.
3. **Profiles with equal ranks, clone sets of any size, and strengths in a linear order** (for *Equality of Voters and Alternatives*, Sections 6 to 9).
   - Today: `EqualityVA.lean` and `ClonesMaximal.lean` take ballots as strict rankings (lists), profiles as multisets, and clones as a pair, the cloned candidate and one new candidate. The later files each bring what they need: score ballots as multisets with clones of any number (`ScoreVoting.lean`); rankings with equal ranks as levels, with a set of clones of any size and the merged profile, and strengths as lists (`ProfileStrengths.lean`); profiles with positive weights and a ballot added with a small weight, on margins (`VoteAgain.lean`); clone sets of any size on margin matrices (`ClonesMaximal.lean`, `Schulze.lean`, `RankedPairs.lean`). The probabilities over the drawn voters are in place for all rules (`DrawnVoters.lean`, `E_clones`): condition 1′ in probability follows from the outcome along each order of the ballots. Not yet a shared frame: the conditions 1′ and 2′ with *settled* and *tie* stated once for all rules.
   - Needed: ballots as rankings with equal ranks and as score ballots; profiles with positive weights, so that shares and a small added weight can be stated; margins and totals of such profiles; a set of clones of any size in the wider sense (every outsider above all members, below all, or equal to all), with the merged profile; candidates that no ballot distinguishes; the two conditions 1′ and 2′ of the definition in Section 6, with *settled* and *tie*.
   - Needed for Section 9: margins and totals with values in any linear order, with the lists compared in lexicographic order as one instance. Ranked pairs and the Schulze method only compare strengths, so their statements can be made for any linear order of strengths, and then the tie-breaker of Section 9 needs no limit.
   - Value: every item of Propositions 6 to 20 below. The statements for a pair of clones in the two files would follow from the general ones.
   - Effort: medium. The definitions are elementary; the work is in choosing them so that merging clones and adding a ballot are easy to state.

## 2. Nearly finished: complete these

Nothing at the moment.

## 3. Main claims that still rest on proofs by hand or on computation

These are the results the project's claims stand on, by thread. Details below them are not listed.

- **A. The electorate scenario passes through all four levels** (*Consistency as an Extension Problem*, Sections 3c–3d). The claim, for three alternatives:
  - no deterministic rule from 8 voters;
  - no lottery rule drawn jointly from 9;
  - models without a global section at 8.

  The impossibility side is in place for anonymous rules (`ConsistencyCertificates.lean`): three joins around the doubled Condorcet profile for lotteries, and a case split on ten profiles for deterministic rules. The existence side for deterministic rules is in place (`ConsistencyExistence.lean`): a rule up to 7 voters, consistent and with participation, from a table found by search. The existence side for lotteries is in place (`ConsistencyLotteries.lean`): a rule up to 8 voters with probabilities in halves, from a table on the classes of profiles, with (J) and (E). Both existence checks run over classes of profiles (the three pairwise counts and the size) rather than over profiles, split by the sizes of the electorates, and each takes about a minute and less than 1.5 GB. Open: that the models at 8 extend to empirical models, with the draws of two joins agreeing on the profiles they share (Section 3d).
- **B. Arrow's theorem as a degree, and the stages of the symmetry problem for three alternatives** (*The Global Form*, Propositions 1–3; *Equivariant Obstructions*, Propositions 1–4).
  - These are discrete and rest on Lemmas 1–3 of *The Global Form*, now in `GlobalForm.lean`. Lemmas 1–6 and Propositions 1 and 3 are there (`GlobalForm.lean`, `GlobalFormSP.lean`). Proposition 2 is there, for mixtures and, through Theorem 5′, for every empirical model of Arrow's scenario with three alternatives (`GlobalFormReal.lean`, `RealDegreeBridge.lean`). The real degree is the expected winding of every compatible joint draw (`RealDegreeWinding.lean`). Proposition 6 is in place for IIA rules into rankings (`LocalPareto.lean`) and for SP rules into outcomes (`SPSymmetry.lean`). Propositions 4 and 5 are in place (`GlobalFormLottery.lean`, `ContextualFraction.lean`, the latter without hypothesis through Gibbard's 1977 theorem for three alternatives, `Gibbard1977.lean`), with the bridge to the scenario of `GSScenario.lean` (`ContextualBridge.lean`). Of *Equivariant Obstructions*, Lemma 2 and Propositions 1 and 3 are in place for local Pareto rules (`LocalPareto.lean`). Proposition 4 is in place without Gibbard 1977, together with the independence of the degree from the context for every SD-SP lottery rule (`SPDegree.lean`). Not planned for now: stages 0 and 1 (the table of Section 2 and the midpoints). Effort: moderate.
  - For four alternatives, Theorem 10 (local rules have at most one voter of non-zero degree) and Proposition 14 rest on computations of the permutohedron's fillings. A certificate check would be large.
- **D. Proposition 5′: every totally tight form, and every game of perfect information, with at least three outcomes admits a rational diagonal.** The proof combines three parts:
  - the structure theorem of Boros, Gurvich, Makino and Papp, taken from the literature;
  - a reduction to at most seven outcomes;
  - two exact searches.

  The summary and the update rule are checked, and so is the case of three outcomes for totally tight forms and for games of perfect information. The chain conjecture is stated for any number of outcomes in the frame of Item 1.1, and the theorem follows from it, for at least three outcomes (`Chain.lean`). The reduction to at most seven outcomes is in place for every class of forms closed under merging outcomes, and with it Proposition 5′ for totally tight forms, with the structure theorem and the searches as one hypothesis: the chain for totally tight forms with at most seven outcomes (`ChainReduction.lean`). Open:
  The same for games of perfect information, with the chain for trees with at most seven outcomes as the hypothesis (`ChainReduction.lean`, `prop5'_tree`). Open:
  - check the searches, a large step.

  The searches are not suited to Lean: they run for minutes in C++ and meet about 970,000 summaries with seven outcomes, far beyond what the kernel can check. The case of three outcomes, which needs no search, is checked for forms with (R), hence for totally tight forms (`TotallyTight.lean`), and games of perfect information have (R) (`GameTree.lean`). Proposition 5‴, the exact criterion for three outcomes (Theorems A and B of the note *A tight form without a rational diagonal*), is checked (`ThreeOutcomes.lean`). Proposition 7, approval with a veto, is checked (`ApprovalVeto.lean`).
- **G. CORE.**
  - The proposition on concave loss (Section 3b): in place, all four parts (`CoreConcave.lean`).
  - The theorem that on a line the random ballot is the only strategy-proof rule that harms no one (Section 3h): in place with the characterisation of Ehlers, Peters and Storcken as a hypothesis, in the form of fixed probabilistic ballots (`CoreRandomBallot.lean`). Without it, large.
  - Cautious proposers (Section 3h): in place (`CoreCautious.lean`).
  - Strassen's characterisation of safe agreements (Section 3f, part 3): in place (`CoreStrassen.lean`), with Strassen's theorem for finitely supported lotteries proved by duality (`Strassen.lean`).
- **Strategic information: the statements about all methods** (`notes/strategic-information/`: the README, Section 2, *Bounds from Criteria*, *The Ballot Polytope*, *What a Ballot Reveals*, *Intensities and the Utilitarian Target*, *The Honest Axis*). These are short proofs by hand on which the comparison of methods now rests. In the order in which they depend on each other:
  - The frame: types, ballots, a count as an additive map, the strategic count as a matrix M with whole entries acting on histograms. In place (`StrategicCount.lean`).
  - README, Section 2, Proposition (counts): the count of A is a function of the count of B on every profile exactly when the rows of M_A are combinations of the rows of M_B; with it the Lemma (one voter). In place (`StrategicCount.lean`).
  - *Bounds from Criteria*, Lemma 1 (certifying the leader is membership of the margins in the row space; the proof uses a profile with all margins zero and two profiles h + v, h − v), Proposition 2 (the ballot determines the set of candidates preferred to the leader; 2^(m−1) count vectors), Proposition 3 (rank m − 1; a count of totals that certifies has the leader's row as its row space) and Corollary 5 (such a method keeps opposite voters equal). Lemma 1, for any family of comparisons, and the first part of Propositions 2 and 7 are in place (`Certification.lean`). Proposition 3, with the independence of the m − 1 margins and the row space at rank m − 1 (the bound for counts of totals taken as a hypothesis), and Corollary 5 are in place, and so is the count 2^(m−1) of Proposition 2 (`LeaderRank.lean`).
  - *Bounds from Criteria*, Proposition 4 (the odd functions in the row space have dimension d − e): rank and nullity of one linear map. In place (`OppositeVoters.lean`).
  - *Bounds from Criteria*, Proposition 7 for any graph whose edges are different pairs, with the count a(G) of directions without a cycle (`Ladder.lean`), and Corollary 8 (`CondorcetNaming.lean`): in place. Not planned: the values of a(G) for particular graphs.
  - *The Ballot Polytope*, Proposition 2 (a unique maximiser of a linear function on the hull of finitely many points is a vertex, and every vertex is one) and Proposition 4 (central symmetry gives ballots for g and −g that add up to a constant; the Equality Criterion gives central symmetry). In place, all three statements of Proposition 2 and the converse of Proposition 4 for all vertices, with the polytope centrally symmetric (`BallotPolytope.lean`). The slight change of statement 2 is a change of the gradient. Not planned: corners.
  - *What a Ballot Reveals*, Propositions 2, 3 and 4 are in place (`Revelation.lean`), Proposition 4 with preferences as Gibbard's orderings with ties, and for strict rankings through the random dictatorship theorem (`RevelationStrict.lean`). Proposition 2 (a revealed comparison has an edge parallel to e_i − e_j) is in place for a finite menu near a generic point of the wall (`prop2_edge`); no cones were needed, only that the best vertex is constant on each connected side.
  - *Intensities and the Utilitarian Target*, Proposition 1 (best replies do not change under λu + c) and Proposition 4 (certifying the leader leaves no room for intensities, from Proposition 3 of the bounds): in place (`Intensity.lean`). *The Honest Axis*, Proposition 2 (scores 0 to k are within n/k of the best): in place (`Honest.lean`).

  Not planned here: Proposition 1 of *The Ballot Polytope* (the linear regime) as an analytic statement about beliefs; the notes use it as the definition of the regime. The computed parts (the smooth model, the tables of vertices) are not candidates.
- **Equality of voters and alternatives** (note *Equality of Voters and Alternatives*). Propositions 1 to 5 are in place, with the example of Section 4 (maximal lotteries with a random voter at ties are not independent of clones) (`EqualityVA.lean`).
  - The Lemma on clones and maximal lotteries is in place, on margin matrices for any set of clones and for profiles of strict rankings with a pair of clones (`ClonesMaximal.lean`).
  - In place: Proposition 10, for ballots that give every candidate a value, and the remark on sets of winners, for strict rankings (`ClonesWinners.lean`); Proposition 20, conditions 1′ and 2′, on margin matrices (`Schulze.lean`); Proposition 19, conditions 2′ on margins and 1′ on matching orders of the pairs (`RankedPairs.lean`); Proposition 12, both conditions, for a set of clones of any size (`ScoreVoting.lean`).
  - Not yet formalised: the rest of Propositions 6 to 20, all on particular rules. They are proved by hand, with computed checks. The items below are ordered by what they need; all but the first group need the frame of item 3 in Section 1.
  - *Small, on the present definitions or close to them.*
    - The examples, as finite checks. In place (`EqualityExamples.lean`): the three-voter tie of Section 6 that no single ballot settles, the tie-breaker of Section 4 that leaves the maximal lotteries, and the score profiles of Section 7 (uniform tie-breaking, adjacent candidates that are not clones, STAR). The seven-voter profile of Section 9 at which locking pairs with equal lists in either order gives different winners is in place too (`rp7_example`). The margins at which Split Cycle has a tie that no vote removes are in place too (`splitCycle_tie`). Open, as it needs the complete rule on profiles: the cycle with clones at which sharing equally among Schulze winners is not independent of clones.
  - *Rules that only compare sums; medium each.* The conditions are now checked on margins and orders; what is open for each rule is the step from profiles and the drawn voters.
    - Proposition 19, ranked pairs: in place (`RankedPairs.lean`), 2′ on integer margins and 1′ for orders of the pairs of p′ and p that match, and that the orders of Zavist and Tideman match, for strengths in any linear order (`matching_zt`). The step from profiles to the strengths of the clones is in place (`ProfileStrengths.lean`, `prop19_profile_matching`, with `strength_dups` for the ballots that occur twice). Open: the last ballot drawn along the tree of clone sets; the probabilities over the drawn voters follow from `DrawnVoters.E_clones`.
    - Proposition 20, the Schulze method: in place on margin matrices (`Schulze.lean`), 1′ for strengths in any linear order and 2′ for integer margins. The step from profiles to the lists, at every stage, is in place (`ProfileStrengths.lean`, `prop20_profile_outsider`, `prop20_profile_member`, `winner_dups`). Open: the last ballot; the probabilities over the drawn voters follow from `DrawnVoters.E_clones`.
    - Proposition 12, score voting with ties broken by random voters in turn: in place (`ScoreVoting.lean`), and so is Proposition 18 (a), that this is the tie-breaker of Section 9.
    - Proposition 13, BTR-score: the lemma on kings and condition 2′ for K ≥ 2 are in place (`BTRScore.lean`): with the ballot of the proof added to K + 1 copies, BTR elects the same candidate in every order of equal totals. For K = 1 as well (`prop13_approval`). Condition 1′ for each order is in place (`prop13_clones`): sorted by keys in which the clones agree with x and no outsider does, the clones are consecutive and pass as x did. On score profiles as well, for every sequence of drawn ballots (`prop13_score`); the ballots of p′ and p correspond one to one, so the sequences have the same probabilities. The probabilities follow from `DrawnVoters.E_clones`, with m injective.
    - For the complete rules of Propositions 19 and 20 the last ballot is drawn along the tree of clone sets (Appendix A, Step 3). A first version can take as a hypothesis a family of orders in which every clone set is consecutive and which merges to the family of the profile without the clones.
  - *Maximal lotteries without Pfaffians; medium to large.*
    - In place (`MaximalLotteries.lean`): the existence of a maximal lottery, from Sion's minimax theorem in Mathlib; condition 1′ of Proposition 6 (best first) and Proposition 15 (a) (worst last), for a set of clones of any size on margin matrices; Proposition 15 (c) for these two rules; Proposition 7 (a) and (c), and Proposition 9 on margins, the last two with determinants in place of Pfaffians; condition 2′ of Propositions 6 and 15 (a) for strict rankings, from Proposition 7 (c).
    - Proposition 11 with Appendix A: narrowing by voters in turn and the order along the tree of clone sets. Large; the tree of clone sets is the main new object. In place: Step 2, the distribution (`DrawnVoters.lean`); Step 3 (a), the closure of overlapping clone sets, the first sentence of (b), and the remark on the third kind (`CloneSets.lean`). Open: Steps 1 and 4 (narrowing sets of lotteries with equal ranks), the tree itself, which can enter as a hypothesis from Chein, Habib and Maurer, and the rest of Step 3.
    - Proposition 17: in place for strict rankings, on profiles with positive weights (`VoteAgain.lean`, `prop17a`, `prop17b`). Open: rankings with equal ranks, where part (a) is an induction over the ballots that have not come up and needs the rule of Proposition 16.
  - *Maximal lotteries with Pfaffians or limits; large.*
    - Propositions 7 (b), 8 and Appendix B need Pfaffians of the margins, which are not in Mathlib and would have to be built: the expansion along a row, the vanishing for an odd set, and the identity behind Proposition 8 (b). Propositions 7 (c), 9 and 15 (b) are in place with determinants instead (`MaximalLotteries.lean`, `VoteAgain.lean`).
    - Proposition 15 (b): in place (`VoteAgain.lean`), with determinants and Cramer's rule in place of Pfaffians: the limit exists and is maximal, the rule that averages it over the voters is independent of clones on margin matrices, and it is random ballot at a full tie. Proposition 16: in place, that the limit exists and is maximal for any fixed exponents of the weights with a strict ranking last (`exists_limit_several`). Open: that the limit does not depend on the exponents once they grow fast enough, which needs the order of the terms of polynomials in several weights; and condition 1′, which needs the tree of clone sets.
    - Proposition 14 with Appendix C (full ties force random ballot): linear algebra on the lotteries at profiles with all margins zero. Large.
  - Not candidates: the survey of fifteen rules in Section 4 and the counts on random profiles.
- **The theorems taken as hypotheses.**
  - Gibbard (1978), Corollary 2, used in `Lotteries.lean`.
  - The characterisation of Ehlers, Peters and Storcken, used in `CoreRandomBallot.lean`.
  - For thread D, the chain for at most seven outcomes, which the structure theorem and the searches give (`ChainReduction.lean`).

  Each is large. Removing the first would make Theorem 6 of *Walls and Strategy* unconditional. Gibbard's 1978 proof rests on the convex geometry of the domains of dominance of strategies in utility space (versatile strategies, adjacency along faces, generic path lines), which Mathlib does not offer. Gibbard's 1977 theorem is proved for three alternatives (`Gibbard1977.lean`) and its corollary for unanimous rules for any number (`RandomDictatorship.lean`); the 1977 theorem for more alternatives is not needed so far.

## Not planned

- **The homotopy-theoretic results of *Equivariant Obstructions*:** Propositions 5, 5′ and 6, Theorem 7, Lemma 8 and Proposition 9. They use cup products, the Whitehead square and Steenrod squares on spheres, which Mathlib does not offer in usable form. The same holds for Proposition 6 of *Cycles and Twists* (comparison complexes as spheres, quotients as projective spaces).
- **The count over all 18,138 two-player game forms.** It would need a formal proof that the enumeration is complete. Items 1.1 and 3 (thread D) are the better targets.
