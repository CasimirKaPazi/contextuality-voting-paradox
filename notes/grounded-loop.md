# A Loop with a Ground at a Random Depth

*Working note for key question K3 of the main roadmap. Two notes left a model of programs that draw at random open:* Cooperation and Regard, *Section 3.1d, starts from a table of probabilities and an equation that such a program would satisfy, and* Probabilistic Models of a Loop, *Section 3, reads its theorem for such programs without having them. Here a model is given for the programs that are needed: a program answers outright with a small probability and otherwise goes once around a loop and asks again. Its answer has a law, which is computed. The result joins four earlier statements: the ground of a loop, the averages of a run, the lottery that a loop leaves in place, and the lottery that is approached and not attained. The theorem is elementary and is checked in Lean (`lean/GroundedLoop.lean`) apart from the existence of the solution as a series, which is by hand; the limit of rare grounds is cited and computed (`scripts/contextuality/grounded_loop.py`). The model covers programs of this one form and not programs that draw at random in general.*

## 1. The program and its answer

A loop has a channel K once around, on a finite set V of values of its first variable: the monodromy with probabilities (*Probabilistic Models of a Loop*, Section 1). If the contexts are relations given by functions, K is a function.

A **grounded program** has a number ε between 0 and 1 and a lottery g on V, its ground. When asked, it draws: with probability ε it answers by a value drawn from g; otherwise it asks for the answer one turn back, which is found in the same way with fresh draws, and passes that answer through K.

The law of the answers given within k rounds of asking, a_k, starts at a₀ = 0 and follows a_{k+1} = εg + (1 − ε) a_k K. These are the semantics of the program: what it has answered by the time k nested runs have ended.

**Theorem 1.** Let 0 < ε ≤ 1.
(a) The answers given within k rounds have total probability 1 − (1 − ε)^k, and grow with k. So the program answers with probability one.
(b) The law of the answer is x = Σ_t ε(1 − ε)^t · g K^t. It is the only solution of x = εg + (1 − ε) x K, and it is a lottery.
(c) x is moved by K by at most 2ε in total: Σ_v |x(v) − (xK)(v)| ≤ 2ε.
(d) If K leaves g in place, x = g for every ε.
(e) With ε = 0 no answer is given at any bound, and the equation x = xK is solved by every lottery that K leaves in place.
*(Proved. Lean: `mass_approx`, `approx_mono`, `fixed_unique`, `mass_of_fixed`, `moved_le`, `fixed_of_stationary`, and `approx_le_fixed` with `fixed_sub_approx_mass` for the solution as the limit of the rounds. That the series solves the equation is by hand: put it in. Part (e) is `LoopGround.run_none`.)*

*Proof.* (a) A channel keeps total weight, so the weights m_k of a_k follow m_{k+1} = ε + (1 − ε) m_k. (b) The series solves the equation, term by term. If x and x′ solve it, d = x − x′ satisfies d = (1 − ε) dK, and a channel does not increase Σ|d|, so Σ|d| ≤ (1 − ε) Σ|d| and d = 0. (c) From the equation, x − xK = ε (g − xK), and g and xK are lotteries. (d) Put g in. ∎

So the answer of a grounded program is **the run of the loop started at the ground, averaged with weights that fall off geometrically**: the program stops t turns down with probability ε(1 − ε)^t, finds the ground there, and carries it t times around.

**Two programs.** If p and q have responses R_p, R_q (channels), grounds g_p, g_q and numbers ε_p, ε_q, and each asks the other, the laws of their answers satisfy c_p = ε_p g_p + (1 − ε_p) c_q R_p and the same with p and q exchanged. Putting one in the other gives the equation of Theorem 1 for the loop K = R_q R_p with ε = 1 − (1 − ε_p)(1 − ε_q) and a ground mixed from the two. One of the two numbers being positive is enough. *(By hand; computed on 100 random pairs.)* The table of probabilities and the equation c(g, q) = ε + (1 − ε) c(q, g), from which *Cooperation and Regard*, Proposition 2d, starts, are this for the response "copy" and the ground C, with the semantics now supplied: the equation is that of the least fixed point of nested runs with fresh draws, and Theorem 1 says that for ε > 0 it has no other solution.

## 2. What it joins

**The ground of a loop.** *The Ground of a Loop* distinguished a ground at the bottom, at a random depth, and by proof. A ground at a fixed depth k gives g K^k, which on a loop without section never settles as k grows. A ground at a random depth gives the average of these with geometric weights, which is one lottery, for every loop. On the identity loop it is the ground itself, by (d): two programs that copy play the ground, and the ground selects the section. On the negation, with ground C, it is C with probability 1/(2 − ε): the lottery that the Liar's alternation averages to, tilted towards the ground by ε.

**The averages of a run.** *A Loop Placed in Time*, Proposition 4, says that the average of a run over N stages is moved by one further stage by 2/N at most. Part (c) is the same with geometric weights in place of equal ones, and 1/ε in place of N: the program looks about 1/ε turns down.

**The lottery that a loop leaves in place.** A model of the loop is a lottery that K leaves in place (*Probabilistic Models of a Loop*, Proposition 1). By (c) the answer of a grounded program is nearly one, and as ε goes to zero it approaches one: the long-run average of the run started at g. *(The limit exists for every channel on a finite set and is left in place; cited †, and computed on 200 random channels.)* So when the ground becomes rare, the program's answer is a model of the loop, and the ground decides which, where there are several. With ε = 0 the equation says only "a model", and the program says nothing.

**Approached and not attained.** For the turn of m places with the ground at one place, the answer has weight proportional to (1 − ε)^t at the place t steps on, and approaches the uniform lottery, the centre of the circle, as ε goes to zero. For the slide along the line it has weight ε(1 − ε)^t at the place t steps from the ground: a lottery for every ε, moved by the slide by exactly 2ε, with largest weight ε. As ε goes to zero it spreads without limit and approaches no lottery. This is *Loops inside a System*, Proposition 11, for the answer of a program: on the line a grounded program has an answer at every ε, and there is nothing for the answers to converge to.

| the loop | ground at depth k | ground at a random depth, ε > 0 | ε → 0 |
|---|---|---|---|
| has sections (identity) | the ground | the ground | the ground: one of the sections |
| no section, finite (the turn, the Liar) | changes with k | one lottery, within 2ε of being left in place | the lottery left in place (uniform) |
| no section, the line (the slide) | changes with k | one lottery, within 2ε | none |

## 3. The diagonal, with probabilities

*Loops inside a System*, Theorem 4, says that a program which goes around a loop without section on its own diagonal does not halt. With probabilities the statement has a number in it.

**Corollary 2.** Let a model of a loop be given. Suppose a program that draws at random either gives no answer or produces values x₀, …, x_{n−1} around the loop with its own answer as the first and the last, and suppose that in every context the pairs it produces are no more frequent than under the model. Then it answers with probability at most the noncontextual fraction of the model, and some such program reaches it. So it gives no answer with probability at least the contextual fraction. *(From Theorem 2 of* Probabilistic Models of a Loop*, whose direction used here is checked in Lean, `LoopModels.returning_below`. The assumption describes the program by the law of what it produces; a model of how it produces it is not needed.)*

The grounded program escapes this by not agreeing with the model: with probability ε it answers from the ground, whatever the loop says. Its answer is then a lottery over the first variable that the loop nearly leaves in place, and no statement about all contexts at once. The price of answering always is ε of disagreement, and it buys a lottery one level up and not a section.

## 4. What is not covered

- **Programs that draw at random in general.** Only programs of the form "ground or ask again" are modelled. A program that reads its opponent's text and draws is not.
- **The limit ε → 0** is cited and computed, not proved here or in Lean, and so is the existence of the solution as a series in Lean.
- **Opponents that draw.** *Cooperation and Regard*, Section 3.1d, notes that against an opponent that draws, independent runs bound only the difference between being exploited and exploiting. The model here has the same independent draws and does not change that.
- **Products of loops.**

## References

- † Kemeny, J. G. and Snell, J. L. (1960). *Finite Markov Chains*. Van Nostrand. For the existence of the long-run average of the powers of a finite stochastic matrix and its agreement with the limit of the geometric averages. Cited from memory.
- Oesterheld, C. (2019, 2022): as cited in *Cooperation and Regard*, Section 5, for the program that cooperates outright with a small probability.
- *The Ground of a Loop*; *A Loop Placed in Time*; *Probabilistic Models of a Loop*; *Loops inside a System*; *Cooperation and Regard* (working notes, this repository).
