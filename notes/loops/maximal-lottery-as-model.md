# The Maximal Lottery as a Model of a Loop

*Working note. A probabilistic model of a loop is a lottery that the channels of the loop leave in place (*Runs, Models and Grounds of a Loop*, Proposition 5). The maximal lottery is where strategic play rests when no candidate is (key question K1 of the roadmap). This note asks whether the second is a case of the first. It is, with one qualification that carries the content: the channel is not given by the electorate alone, it is the one that the lottery itself defines, so the maximal lottery is a lottery that is its own model (Propositions 1 and 2). What goes around under it is a current of weight between the candidates, and at rest this current is a circulation, a sum of majority cycles (Proposition 3). The majority cycle, which is the obstruction among candidates, is so an ordinary quantity one level up. The step of the channel is the mean step of the urn with two draws of* An Urn with K Draws *and of Brandl and Brandt (2024), and that its resting points are those of the replicator equation is known; the reading as a model of a loop, the circulation and what follows from it are worked out here. Propositions 1 to 3 are proved by hand; nothing is checked in Lean. Computed in `scripts/contextuality/lottery_channel.py`.*

## 1. The channel of a lottery

There are voters with strict rankings of the candidates. s(y ≻ x) is the share of voters who prefer y to x, and M_yx = s(y ≻ x) − s(x ≻ y) the margin of y over x; M is skew-symmetric. A lottery p is maximal when no candidate has a positive margin against it: (Mp)_y ≤ 0 for every y, where (Mp)_y = Σ_x M_yx p_x. Then (Mp)_y = 0 wherever p_y > 0, since the average of (Mp)_y under p is zero.

**Definition.** For a lottery p, the **channel of p** sends a candidate x to a lottery G_p(x, ·): a candidate y is drawn from p and a voter at random; if the voter prefers y to x, the result is y, otherwise x. So G_p(x, y) = p_y s(y ≻ x) for y other than x.

One candidate holds a place; a challenger drawn from p comes; a voter decides. The loop is the loop of stages: the holder now, the holder at the next stage, and so on, and the same channel at each step. By Proposition 5 of *Runs, Models and Grounds of a Loop*, a lottery q that G_p leaves in place gives a model of this loop, of any length: the table e(x, y) = q_x G_p(x, y) at every step.

**Proposition 1.** A lottery p is left in place by its own channel exactly when p_y (Mp)_y = 0 for every candidate y, that is, exactly when p is a maximal lottery of the electorate restricted to the candidates in the support of p. *(Proved here.)*

*Proof.* The weight that arrives at y from the others is Σ_{x≠y} p_x p_y s(y ≻ x), and the weight that leaves y is p_y Σ_{x≠y} p_x s(x ≻ y). The difference is p_y Σ_x p_x M_yx = p_y (Mp)_y. If this vanishes for all y, then (Mp)_y = 0 on the support, which is maximality among the candidates of the support; and conversely. ∎

So p G_p = p + (p_y (Mp)_y)_y: the step of the channel on its own lottery is the step of the replicator equation of the game of margins, and it is the mean step of the urn in which a voter is shown two draws from the urn and takes her favourite (*An Urn with K Draws*, Proposition 1, with K = 2 and the whole past).

**Proposition 2.** A lottery p is a maximal lottery exactly when it is left in place by its own channel and no candidate outside its support has a positive margin against it. In particular every sure candidate is left in place by its own channel, and a sure candidate is a maximal lottery exactly when no candidate beats it. *(Immediate from Proposition 1 and the definition.)*

**The qualification.** The channel has to be the lottery's own. A channel fixed by the electorate alone does not do it in the plain way: for the cycle in which a beats b by 0.2, b beats c by 0.5 and c beats a by 0.9, the maximal lottery is (0.3125, 0.5625, 0.125), and the channel of the uniform lottery leaves (0.202, 0.424, 0.373) in place *(computed)*. So the maximal lottery is a fixed point twice over: of a channel, as every model is, and of the assignment that gives every lottery its channel. The second is what *Runs, Models and Grounds of a Loop*, Section 3, calls answering the averages and not the last state.

**The channel that answers best.** Let H_p send every candidate to the candidate with the largest margin against p, ties aside. A lottery left in place by H_p is a sure candidate, and it is left in place by its own H exactly when no candidate beats it. In a majority cycle no lottery is its own model under H; under G one is. The leader rule with remembered polls is the play that moves by H and averages (*The Leader Rule with Memory as Fictitious Play*); the urn moves by G. Both end at the maximal lottery, the first in frequencies only.

## 2. What goes around

Let p be left in place by its own channel. Between two candidates x and y the weight p_x p_y s(y ≻ x) passes from x to y at each step and p_x p_y s(x ≻ y) back. The **current** from x to y is the difference, c(x → y) = p_x p_y M_yx where y beats x, and zero otherwise.

**Proposition 3.** Let p be left in place by its own channel.

1. The current is a circulation: at every candidate as much comes in as goes out. So it is a sum, with positive weights, of currents around majority cycles among the candidates of the support, each cycle run from the beaten candidate to the one who beats it.
2. Any two candidates of the support with a margin other than zero between them lie on a common majority cycle within the support.
3. If no margin within the support is zero and the support has more than one candidate, the support is in one piece under the majority relation: from every candidate of it every other is reached by a chain of majorities within the support. In particular no candidate of the support beats all the others in it or loses to all of them.
4. For a cycle of three with margins α of a over b, β of b over c and γ of c over a, the maximal lottery (β, γ, α)/(α + β + γ) is the lottery under which the three currents p_a p_b α, p_b p_c β, p_c p_a γ are equal, and their common value is αβγ/(α + β + γ)².
5. At each step the holder stays with probability (1 + Σ_x p_x²)/2, whatever the margins.

*(Proved here. (2) and (3) are elementary and probably known for maximal lotteries; the literature was not searched for them. Computed: on 2000 random electorates with 3 to 6 candidates and an odd number of voters the maximal lottery was left in place by its channel in all, and in all 388 with a support of more than one candidate the support was in one piece.)*

*Proof.* (1) In minus out at y is Σ_x p_x p_y M_yx = p_y (Mp)_y = 0. A circulation with weights that are not negative is a sum of cycles: follow the current from any pair that carries some until a candidate repeats, take off the least weight on the cycle found, and repeat. (2) The pair carries current, so it lies on one of the cycles of (1). (3) By (2) every majority within the support lies on a cycle. If the support fell into two parts with every majority between them going one way, a majority between the parts would lie on no cycle. (4) A circulation on a single cycle has the same weight on every step; with p_a p_b α = p_b p_c β = p_c p_a γ and the weights adding up to one this gives p. (5) The holder x is replaced with probability Σ_{y≠x} p_y s(y ≻ x); under p this is Σ over pairs of p_x p_y (s(y ≻ x) + s(x ≻ y)) = (1 − Σ p_x²)/2. ∎

The lottery rests and what is drawn from it does not: weight goes around the majority cycles at a constant rate. A missing fixed point among the candidates, a fixed point among the lotteries, and a motion that is kept are here one state, as *The Line and the Circle* says of loops. The model is reversible, with no current, exactly when all margins within the support are zero, which is the case of a tie. A model of a loop is in general a circulation (*Covers and Division*, Proposition 2); here the circulation is one of weight between candidates, and its cycles are the majority cycles.

## 3. Where this stands in the frame

*Agreement between Views*, Section 5, puts four statements of the repository under one question: something acts on a space of values; does it leave a point in place? This adds a row, and the row differs from the others in one respect.

| What acts | A point left in place is | Where |
|---|---|---|
| The channel that a lottery defines, on that lottery | a maximal lottery of the candidates in its support | Proposition 1 |

In the other rows what acts is given beforehand: a turn around a loop, a group of renamings, the replies of the opponents. Here what acts depends on the point it acts on. This is the form of a best reply to oneself, and it is why the existence of the point is Nash's theorem, or the minimax theorem, and not the averaging over a finite group that gives the uniform lottery for a turn (*Loops of Relations*, Section 5). For a cycle of three with equal margins the two agree; with unequal margins the turn of three places still leaves only the uniform lottery in place, and the maximal lottery is another one.

## 4. What is not shown

- Whether the loop of stages with the table e(x, y) = p_x G_p(x, y) at every step is contextual, and what its noncontextual fraction is as a function of the length and the margins. For a single step the weight on "the holder stays" is (1 + Σ p_x²)/2.
- The loop of the Condorcet paradox itself, with the pairs of candidates as contexts, is not the loop of stages used here. A statement that joins the maximal lottery to that loop is missing.
- The statement of *Loops inside a System*, that a section is the value of a program on itself, is about systems of programs. That "a lottery that is its own model" is a case of it, with lotteries as programs and the channel as application, is suggested by the form and not shown.
- Nothing is said on rates, and nothing on the leader rule beyond what is cited.
- Zero margins within the support: (3) can fail, as for two candidates in a tie.

## For Lean

Nothing is checked. Open: Proposition 1, with the identity that arrivals less departures are p_y (Mp)_y; Proposition 3 (1) to (3), of which the decomposition of a circulation into cycles, or directly the argument of (3) by adding p_y (Mp)_y over one part, carries the proof; (4) and (5). `lean/Alignment/StrategyLottery.lean` has the margins and maximal lotteries, `lean/Loops/LoopModels.lean` the channels and models.

## Computations

`scripts/contextuality/lottery_channel.py`.

## References

- Brandl, F. and Brandt, F. (2024). A natural adaptive process for collective decision-making. *Theoretical Economics* 19(2), 667–703. As read for *An Urn with K Draws*.
- *Runs, Models and Grounds of a Loop*; *An Urn with K Draws*; *Agreement between Views*; *The Line and the Circle*; *Covers and Division* (this repository).
