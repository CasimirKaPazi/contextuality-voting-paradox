# Probabilistic Models of a Loop: the Run that Returns

*Working note for the item "probabilistic models" under key question K3 of the main roadmap. The statements of* Loops of Relations, Loops inside a System *and* A Loop Placed in Time *are about which values are possible. Here the same loop carries probabilities. Two statements result. A probabilistic model of a loop is a family of channels together with a lottery that their product leaves in place, so that "a compatible model" is "a fixed point one level up" in the plain sense. And the noncontextual fraction of the model is the largest probability with which a run of the loop returns to its start. The first is a restatement of the circulation in the proof of Proposition 2 of* Covers and Division; *the second is proved here by hand, one direction and the step of the other checked in Lean (`lean/LoopModels.lean`), and both are checked by linear programming on random models (`scripts/contextuality/loop_return.py`). Nothing here is deep; the gain is that the possibilistic statements about runs get their probabilistic form.*

## 1. Channels and a lottery left in place

A loop has variables x₀, …, x_{n−1} with finite value sets and contexts {x_i, x_{i+1}}, indices mod n. A (probabilistic, or empirical) model gives each context a distribution e_i on pairs of values, such that the two distributions that contain a variable give it the same lottery π_i.

A **channel** from x_i to x_{i+1} gives every value of x_i a lottery over the values of x_{i+1}. Every e_i is a lottery and a channel: e_i(x, y) = π_i(x) · K_i(x, y), with K_i fixed wherever π_i is positive.

**Proposition 1.** Channels K₀, …, K_{n−1} and a lottery π₀ give a model of the loop, by π_{i+1} = π_i K_i and e_i = π_i · K_i, exactly when π₀ is left in place by the product K = K₀ K₁ ⋯ K_{n−1}. Every model arises in this way. *(Proved; Lean, `first_marginal`, `second_marginal`, `closes`, for the first statement. It is the circulation of* Covers and Division, *Proposition 2, read as a stationary lottery.)*

The product K is the monodromy with probabilities: its support is the possibilistic monodromy M of the relations "possible under e_i". So:

- **A model is a lottery that the monodromy leaves in place.** On finite value sets a product of channels always leaves some lottery in place, which is the probabilistic form of "a loop that can be run has a compatible model" (*Loops inside a System*, Section 3). The third standpoint of *The Line and the Circle*, a fixed point one level up, is the model itself.
- **The lotteries of *Loops inside a System*, Section 11, are models.** If every channel is a function, K is a function h, and the models are the lotteries that h leaves in place: for the turn of m places the uniform one alone, for the slide none. That section spoke of lotteries over the values of one variable and left their relation to models open; for channels that are functions they are the same.
- **The averages of a run are approximate models.** By *A Loop Placed in Time*, Proposition 4, the average of any run over N stages is moved by one stage by 2/N at most; so for channels that are functions the averages of a run approach the models. For channels in general the corresponding statement about the Markov run was not worked out.

## 2. The run that returns

A **path** is a sequence x₀, x₁, …, x_n with x_n a value of the first variable again: the loop cut open at x₀ and gone around once. A **law of paths** for the model is a joint distribution of a path under which each consecutive pair (x_i, x_{i+1}) has the distribution e_i. Since a path has no loop, laws of paths always exist; one is the **Markov path**, which draws x₀ from π₀ and each further value by the channel from the one before.

A path that returns, x_n = x₀, is a global assignment of the loop. The **noncontextual fraction** of a model is the largest total weight of a non-negative weighting of the global assignments whose marginal in every context lies below e_i (Abramsky, Barbosa and Mansfield 2017 †). It is one exactly when the model has a global distribution, and zero exactly when no global assignment is possible in every context, that is, when the loop of supports has no section.

**Theorem 2.** The noncontextual fraction of a model of a loop is the largest probability, over all laws of paths for the model, that the path returns.

*Proof.* Given a law of paths, its part on the returning paths is a weighting of global assignments below the model, with total weight the probability of return *(Lean, `returning_below`, `returning_mass`)*. Conversely let ν be a weighting of global assignments below the model, with weight λ, and put r_i = e_i − ν_i ≥ 0, where ν_i is the marginal of ν in context i. At every variable x₁, …, x_{n−1} inside the path the tables r_{i−1} and r_i give the same weights, because e does and ν is global. Tables along a line with equal weights on shared variables are the marginals of one table on paths: glue them one after another, each step by f(x, y) g(y, z) / m(y) *(Lean, `glue`, for the step)*. Adding ν on the returning paths gives a law of paths for the model that returns with probability at least λ. ∎ *(Proved by hand; the two directions agree to 10⁻¹⁵ by linear programming on 120 random models of three and four variables.)*

So the possibilistic statement "a section is a run that returns" (*A Loop Placed in Time*, Proposition 1) has this form with probabilities: a model is noncontextual exactly when some law of runs returns for certain, strongly contextual exactly when none returns ever, and in between the contextual fraction is the least probability with which a run fails to close.

- **Returning needs memory.** The Markov path returns with probability Σ_x π₀(x) K(x, x), the weight that the monodromy leaves on the diagonal. This is a lower bound for the noncontextual fraction and can be far below it (by 0.66 in the random models). If all contexts are independent and uniform, the Markov path returns with probability 1/|V| while the model is noncontextual: the law that returns for certain carries the first value along. A hidden variable is what a run has to remember in order to close. *(The bound is immediate from Theorem 2; the reading is interpretation.)*
- **When the channels are functions** there is one law of paths, and the noncontextual fraction is the weight of the fixed points of h. For the turn it is zero.
- **Several turns.** By *Covers and Division*, Proposition 2, every model is a mixture of runs that close after k turns for some k up to the smallest number of values, so some law of runs that goes K = lcm(1, …, m) times around returns for certain. In that decomposition the noncontextual fraction is the largest weight that the runs closing after one turn can be given.
- **Two values.** With uniform lotteries on every variable and a_i the probability that x_i = x_{i+1}, the noncontextual fraction is the smaller of 1 and the least value, over sets S of contexts of odd size, of Σ_{i∉S} (1 − a_i) + Σ_{i∈S} a_i. *(Computed: agrees with linear programming on 200 random loops of two to six contexts. It is the known form of the inequalities for the n-cycle, with the fraction proportional to the violation; Araújo et al. 2013 †, Amaral and Duarte 2019.)* Read as a run: a path fails to close only if an odd number of its steps flip, and the fraction is the best bound of that kind. For one certain flip among copies it is zero, the Liar; for four contexts with agreement cos²(π/8) and one reversed it is 2 − √2 ≈ 0.586.

## 3. The statement about systems, with probabilities

*(A reading; no theorem is claimed.)*

*Loops inside a System*, Theorem 1, says that a loop has a section exactly when some system contains a program that goes around the loop on the system's own diagonal, and that the section is the value of that program on itself. A program that draws at random and goes around the loop produces a path; that its value on itself is one value, read once as input and once as output, is the return of the path. In this reading Theorem 2 says: the noncontextual fraction of a model is the largest probability with which a randomised program can go around the loop on its own diagonal and agree with the model in every context. A contextual model is one for which every such program fails with positive probability, and the probability cannot be brought below the contextual fraction. The statement that does not need such a model, with the program described by the law of what it produces, is Corollary 2 of *A Loop with a Ground at a Random Depth*.

For the adversary of Theorem 5 there, nothing changes: against opponents who can answer anything, lotteries gain nothing (Theorem 9 there).

## 4. What is not covered

- Scenarios that are not single loops. For a product of loops, as in Gibbard's theorem for three alternatives, nothing is said.
- Infinite value sets, where a product of channels need not leave a lottery in place and a loop that can be run need not have a model (the Condorcet cycle on the unbounded line; *Covers and Division*, Section 2).
- Lean covers the direction of Theorem 2 from paths to weightings and the gluing step, for one value set shared by all variables. The induction along the path is by hand.

## References

- † Abramsky, S., Barbosa, R. S. and Mansfield, S. (2017). Contextual fraction as a measure of contextuality. *Physical Review Letters* 119, 050504. Cited from memory.
- † Araújo, M. et al. (2013). All noncontextuality inequalities for the n-cycle scenario. *Physical Review A* 88, 022118. Cited from memory.
- Amaral, B. and Duarte, C. (2019). Characterizing and quantifying extended contextuality. arXiv:1902.02413. Seen in a search result only, for the proportionality of the contextual fraction to the violation in n-cycle scenarios.
- *Loops of Relations*; *Loops inside a System*; *A Loop Placed in Time*; *Covers and Division*; *The Line and the Circle*; *Cooperation and Regard* (working notes, this repository).
