# Open Problems, Stated for a Reader from Outside

*Three questions of this repository written so that a mathematician who has read nothing else here can work on them. Each has a statement, a motivation, what is known, and a guess at the difficulty; the format follows the collection [Math for AI Safety](https://github.com/Math-for-AI-Safety/MAIS). The statements are ours and have not been reviewed by anyone outside. What is known is proved in the notes named, and checked in Lean where this is said.*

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

## References

Entries marked † are cited from memory or through another source.

- Balinski, M. L. and Young, H. P. (1982). *Fair Representation: Meeting the Ideal of One Man, One Vote*. Yale University Press. †
- Duggan, J. (2007). Equilibrium existence for zero-sum games and spatial models of elections. *Games and Economic Behavior* 60, 52–74.
- Garrabrant, S. (2022). Maximal lottery-lotteries. Post on the AI Alignment Forum. †
- Gölz, P., Peters, D. and Procaccia, A. D. (2024). In this apportionment lottery, the house always wins. arXiv:2202.11061, the version accepted by *Operations Research*. Read in part (Sections 1 to 3).
- Kramer, G. H. (1978). Existence of electoral equilibrium. In *Game Theory and Political Science*, ed. P. Ordeshook. † (through Duggan)
