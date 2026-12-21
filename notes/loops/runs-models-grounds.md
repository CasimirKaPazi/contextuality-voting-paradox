# Runs, Models and Grounds of a Loop

*Working note for key question K3 of the main roadmap: the items "running the loop as play", "cooperation as a loop with sections" and "probabilistic models", and for key question 5 of the alignment roadmap, which asks for the diagonal and the fixed point of cooperation on shared definitions. It continues* Loops of Relations *and* Loops inside a System *and uses their notation. Those notes say when a loop of contexts has a section. This one says what there is when it has none, or more than one: runs, which go around the loop without closing; models, which are lotteries that the loop leaves in place; and grounds, places where an answer is given without asking, from which a run starts and by which a section or a model is chosen. Section 8 puts the statements in one table. All of them are elementary. They are proved here and checked in Lean (`lean/Loops/LoopInTime.lean`, `LoopModels.lean`, `LoopGround.lean`, `GroundedLoop.lean`, `DegreeAndTurns.lean`) except where a step is marked as by hand, cited or computed. Readings are marked.*

## 1. Runs

A loop of contexts has a monodromy M, the relation "once around" on the values of its first variable, and a global section is a value x with x M x (*Loops of Relations*, Proposition 1). A **run** of the loop is a sequence x₀, x₁, x₂, … of values with x_t M x_{t+1} for every t. It is the loop unrolled along the stages of a process: between two consecutive stages every context of the loop holds, and nothing is asked between a stage and itself. The unrolled loop is a line and has no loop in it, so nothing obstructs a run except the lack of a next value. This is the first mechanism of *The Switch Between Fixed Point and No Fixed Point*, used on purpose.

**Proposition 1.**
(a) A run exists exactly when the loop can be run, that is, when some non-empty set of values is closed under successors (*Loops inside a System*, Section 2). On finite value sets this is the existence of a compatible model.
(b) A run that stays at one value exists exactly when the loop has a section. In a loop without section no run stays where it is, at any stage.
(c) On a finite set of values, a loop that can be run has a run that returns to its start after some number k of stages. This is a section on the k-fold cover, read as a period.
(d) If the monodromy is the single move of a group that acts freely, the run from any value returns after k stages exactly when the order of the move divides k. With a move of infinite order no run ever returns.
*(Proved; Lean, `exists_run_iff`, `rest_iff_section`, `no_rest`, `exists_returning_run`, `move_returns_iff`.)*

*Proof.* (a) Follow successors inside the set; conversely the values of a run form such a set. (b) A constant run is a value with x M x. If x_{t+1} = x_t then x_t M x_t. (c) Proposition 1(c) of *Loops of Relations*. (d) The run is x, h·x, h²·x, …, and h^k·x = x only if h^k is the identity. ∎

So the levels of a loop are kinds of process.

| The loop | The process |
|---|---|
| cannot be run (level 1 on finite value sets) | stops: at some stage there is no next state |
| can be run and has no section (contextual) | has a state at every stage and never stays at one; on finite value sets it can return, with a period; with a move of infinite order it never returns |
| has a section | can stay at one state |

The Liar in time is the alternation true, false, true, …, with period two. The Condorcet staircase in time climbs without return.

**Proposition 2 (stages and levels are the same).** A tower of rows of a system, each row one step further around the loop than the row before at every input, is the same as a run at every input. *(Immediate; Lean, `tower_iff_runs`.)* So the hierarchy of *Loops inside a System*, Proposition 6, in which every level speaks about the one below, is a process read at one input, and a process is such a hierarchy in which the levels come one after another. The number of rows a loop needs is the period of its runs.

## 2. The diagonal in time

In the table of a game form the strategic obstruction asks for more than a section. A strategist is correct against opponents who answer after reading it only at a universal fixed point, a strategy that is a best reply to every answer allowed to the opponents (*Loops inside a System*, Theorem 5).

Now let the procedure have stages, and let it publish a state at each stage. At every stage each side moves knowing the earlier states and not the others' present move. A **play** is a sequence of pairs (b_t, c_t) in which b_{t+1} is a best reply to c_t and c_{t+1} a best reply to b_t.

**Theorem 3.** (a) If every move has a best reply, a play exists from every starting pair: the procedure has a state at every stage, and at every stage each side's move is a best reply to the state before. (b) A play at rest exists exactly at a pair of mutual best replies, that is, at a section of the loop whose two edges are the two best-reply relations. No condition on the other answers the opponent might give is needed. *(Proved; Lean, `exists_play`, `play_rest_iff`.)*

So placing the loop in time changes the quantifier. In the table the strategist needs a fixed point for every choice of the opponents. In time rest needs a fixed point for some choice, the one the opponents make. The difference between the strategic obstruction and the others, which *Loops of Relations* states as universal against existential fixed points, comes from who moves last. Where every side answers the last state, no side moves last.

What makes this so is that the sides answer states and not programs. If at some stage an opponent can run the strategist's computation for that stage and answer its present move, the table of Theorem 5 is back at that stage. Time alone does not remove the diagonal. A procedure in which present moves are made without knowledge of one another does. *(This paragraph states the assumption of Theorem 3; it is not a further result.)*

Together with Theorem 3 of *Walls and Strategy* this gives three options for a procedure with at least three outcomes, and each occurs:
- a dictator, with a dominant strategy for everyone;
- a table without one, in which some participant has no program that is always right: it does not halt or it errs;
- stages, at each of which every participant is right about the stage before, and which come to rest exactly at equilibria; where there is none the process has no end, and carries the loop as a period or as a climb.

This is a third option of the kind that thread T3 of the alignment roadmap asks for, beside dictatorship and the inefficient lottery. *(The three options are proved as stated.)*

## 3. The averages of a run

A run that never rests still has averages. For a sequence x₀, x₁, … let the average over the first N stages be the lottery that gives each value the share of the stages 0, …, N − 1 at which it occurs.

**Proposition 4.** For any sequence and any value v, the number of stages among 1, …, N with value v and the number among 0, …, N − 1 differ by at most one, and they differ only if v is the value of the first or of the last of these stages. So the average over the first N stages and the average one stage later differ at two values at most, by 1/N at each. *(Proved; Lean, `count_shift`.)*

If the monodromy is a function h, the average one stage later is the image of the average under h *(by hand)*. So the averages of every run are lotteries that h moves by 2/N at most: they approach the lotteries that h leaves in place. If the run returns with period k, the average over a period is left in place exactly; it is the uniform lottery on the period. If the run never returns, as for the slide, no lottery is left in place and the averages come as near as one likes (*Loops inside a System*, Proposition 11, which is the case of the slide).

**The strategic case.** For the leader rule with remembered polls this is the result of *The Leader Rule with Memory as Fictitious Play*. There each stage answers the average of the earlier stages and not only the last one, the play does not come to rest when the majority relation has a cycle, and the frequencies of the leaders approach the maximal lottery, the equilibrium of the game of majority margins among lotteries, where no equilibrium exists among candidates. *(Cited from that note; the convergence in rounds for larger cycles is open there, key question K1.)* The plain averages of Proposition 4 and the frequencies of that play are not the same thing. A run of best replies to the last state has averages that are nearly left in place by the step, and these need not be the maximal lottery; the maximal lottery is reached by answering the averages. Which lottery a run approaches depends on what each stage answers. *An Urn with K Draws* works this out for one family, between the maximal lottery and the random ballot.

## 4. Models: lotteries that the loop leaves in place

Let the loop now carry probabilities. It has variables x₀, …, x_{n−1} with finite value sets and contexts {x_i, x_{i+1}}, indices mod n. A (probabilistic, or empirical) model gives each context a distribution e_i on pairs of values, such that the two distributions that contain a variable give it the same lottery π_i. A **channel** from x_i to x_{i+1} gives every value of x_i a lottery over the values of x_{i+1}. Every e_i is a lottery and a channel: e_i(x, y) = π_i(x) · K_i(x, y), with K_i fixed wherever π_i is positive.

**Proposition 5.** Channels K₀, …, K_{n−1} and a lottery π₀ give a model of the loop, by π_{i+1} = π_i K_i and e_i = π_i · K_i, exactly when π₀ is left in place by the product K = K₀ K₁ ⋯ K_{n−1}. Every model arises in this way. *(Proved; Lean, `first_marginal`, `second_marginal`, `closes`, `closes_iff` for the first statement in both directions, and `model_channels` for the second, with any channel where π_i is zero. It is the circulation of* Covers and Division, *Proposition 2, read as a stationary lottery.)*

The product K is the monodromy with probabilities: its support is the monodromy M of the relations "possible under e_i". So a model is a lottery that the monodromy leaves in place, and the third standpoint of *The Line and the Circle*, a fixed point one level up, is the model itself. On finite value sets a product of channels always leaves some lottery in place, which is the probabilistic form of "a loop that can be run has a compatible model". If every channel is a function, the models are the lotteries that the function leaves in place: for the turn of m places the uniform one alone, for the slide none (*Loops inside a System*, Section 11), and by Proposition 4 the averages of a run approach the models.

**The run that returns.** A **path** is a sequence x₀, x₁, …, x_n with x_n a value of the first variable again: the loop cut open at x₀ and gone around once. A **law of paths** for the model is a joint distribution of a path under which each consecutive pair has the distribution e_i. Since a path has no loop, laws of paths always exist; one is the **Markov path**, which draws x₀ from π₀ and each further value by the channel from the one before. A path that returns, x_n = x₀, is a global assignment of the loop. The **noncontextual fraction** of a model is the largest total weight of a non-negative weighting of the global assignments whose marginal in every context lies below e_i (Abramsky, Barbosa and Mansfield 2017 †). It is one exactly when the model has a global distribution, and zero exactly when the loop of supports has no section.

**Theorem 6.** The noncontextual fraction of a model of a loop is the largest probability, over all laws of paths for the model, that the path returns.

*Proof.* Given a law of paths, its part on the returning paths is a weighting of global assignments below the model, with total weight the probability of return *(Lean, `returning_below`, `returning_mass`)*. Conversely let ν be a weighting of global assignments below the model, with weight λ, and put r_i = e_i − ν_i ≥ 0, where ν_i is the marginal of ν in context i. At every variable x₁, …, x_{n−1} inside the path the tables r_{i−1} and r_i give the same weights, because e does and ν is global. Tables along a line with equal weights on shared variables are the marginals of one table on paths: glue them one after another, each step by f(x, y) g(y, z) / m(y) *(Lean, `glue` for the step, `line_law` for the induction, and `below_returning`, `theorem6` for the converse and the theorem; `return_attained` in `lean/Loops/LargestReturn.lean` for the largest values, which are attained)*. Adding ν on the returning paths gives a law of paths for the model that returns with probability at least λ. ∎ *(The two sides agree to 10⁻¹⁵ by linear programming on 120 random models of three and four variables, `scripts/contextuality/loop_return.py`.)*

So "a section is a run that returns" has this form with probabilities: a model is noncontextual exactly when some law of runs returns for certain, strongly contextual exactly when none returns ever, and in between the contextual fraction is the least probability with which a run fails to close.

- **Returning needs memory.** The Markov path returns with probability Σ_x π₀(x) K(x, x), the weight that the monodromy leaves on the diagonal. This is a lower bound for the noncontextual fraction and can be far below it (by 0.66 in the random models). If all contexts are independent and uniform, the Markov path returns with probability 1/|V| while the model is noncontextual: the law that returns for certain carries the first value along. A hidden variable is what a run has to remember in order to close. *(The bound is immediate; the reading is interpretation.)*
- **When the channels are functions** there is one law of paths, and the noncontextual fraction is the weight of the fixed points. For the turn it is zero.
- **Several turns.** By *Covers and Division*, Proposition 2, every model is a mixture of runs that close after k turns for some k up to the smallest number of values. In that decomposition the noncontextual fraction is the largest weight that the runs closing after one turn can be given.
- **Two values.** With uniform lotteries on every variable and a_i the probability that x_i = x_{i+1}, the noncontextual fraction is the smaller of 1 and the least value, over sets S of contexts of odd size, of Σ_{i∉S} (1 − a_i) + Σ_{i∈S} a_i. *(Not proved here: it agreed with linear programming on 200 random loops, and it is the known form of the inequalities for the n-cycle; Araújo et al. 2013 †, Amaral and Duarte 2019.)* Read as a run: a path fails to close only if an odd number of its steps flip. For one certain flip among copies the fraction is zero, the Liar; for four contexts with agreement cos²(π/8) and one reversed it is 2 − √2.

## 4a. The degree of a model, and its two fractions

Let the values lie on circles and let every step come with a signed way around, in parts of a turn, so that a run that closes has gone around a whole number of times, its winding W. The **degree** of a model is the expected way in one turn of the loop. For a voter's loop this is the real degree of *The Global Form*, Section 7. A section has a whole degree, so a degree that is not whole says that the model is not one section. It does not say that the model is contextual: random dictatorship has the voters' weights as degrees and is a mixture of sections. A run that closes only after k turns gives the degree W/k. So a fraction has two sources, *shares* among sections of different winding and *turns* of one run, and the second alone is contextual.

**Proposition 6a (when the fraction is turns).** Let every step be a function that keeps the circular order, that is, a nondecreasing function when lifted to the line, and let there be finitely many values. Then
(a) all models have the same degree, W/k in lowest terms, and every run that closes does so for the first time after k turns, with winding W;
(b) if the degree is whole every model is noncontextual, and otherwise none has any noncontextual part.

*Proof.* Let F be once around the loop, lifted to the line; it is nondecreasing and commutes with whole turns. Two points at most a turn apart stay so, hence the ways of any two runs differ by at most a turn for ever, and their windings per turn agree. A model is left in place by F, so n turns take it n times its degree on average, within one turn of n times that of any closed run; so the two agree. If a run closes after gk turns with winding gW, then G = F^k less W turns has G^g x = x; as G is nondecreasing, G x > x would give G^g x > x, and likewise for <, so G x = x. Hence the first closing is in lowest terms. The channels are functions, so the fraction is the weight of the fixed points (Section 4): if k = 1 every closed run is a section, and if k > 1 there is none. ∎ *(These are the elementary facts on Poincaré's rotation number. Lean, `lean/Loops/DegreeAndTurns.lean`: `one_degree`, `lowest_terms`, `exists_closed`, `degree_eq`, `section_iff`, for F as given; that the steps compose to F, and (b) as a statement on fractions, are by hand; computed for all such F on up to six values, `scripts/contextuality/degree_and_turns.py`.)*

So there the denominator of the degree is the number of turns, and its logarithm the price of telling them apart (*Numbers on Loops*, Proposition 3). The Liar has degree ½, the turn of m places 1/m, a dictatorship 1. Without the order both parts fail: closed runs of one loop can have different degrees, and one can close after four turns with winding 2.

**In general the degree does not fix the fraction.** Take two contexts on two opposite values of a circle, where a step stays or goes half a turn forward. "Stay, then go" has degree ½ and no noncontextual part. "With probability ½ stay twice, otherwise go twice" has degree ½ and is a mixture of two sections *(Lean, `same_degree`)*. What holds always is a bound. The degree is linear on models. If the sections have degrees in [a, b] and all models degrees of at least a′ < a, a model of degree D < a has contextual fraction at least (a − D)/(a − a′), and likewise above b. For a voter's loop under strategy-proofness a = 0 and a′ = −½, and the bound is exact: the contextual fraction is 2 · max(0, −D) (*The Global Form*, Propositions 4 and 5). The model that reaches −½, the random top two, is a run that closes after two turns with winding −1, like the Liar *(computed)*.

**Reading.** Giving up whole numbers in Gibbard's theorem gives two things. With unanimity it gives shares: the 1 is divided among voters, each part of the mixture is whole, and nothing is contextual. Without unanimity it also gives turns: a half that no mixture of rules shows. So the way out by a lottery and the way out by a cover (*Covers and Division*) both show as a fraction of the degree, and the degree alone does not tell which it is, unless the order is kept or the degree lies outside those of the sections. *(Interpretation.)*

## 5. Grounds

**Two programs as a loop.** Two programs p and q each give one of the values of a set V, for the prisoner's dilemma C or D. Suppose each is known through a **response**, a function r from V to V: the program gives r(v) if the other gives v to it. The two contexts form a loop with monodromy h = r_p ∘ r_q, and an outcome that agrees with both programs is a section. On two values there are four responses: copy, reverse, always C, always D.

| p, q | the loop | sections |
|---|---|---|
| copy, reverse | the negation | none |
| anything, always the same | constant | one |
| copy, copy; reverse, reverse | the identity | two |

The first row is Proposition 1 of *Cooperation and Regard*: against the opponent that runs it and reverses it, no answer of a program is right. The third is the case of cooperation: both C and both D agree with two programs that copy, and the loop does not choose. A program that cooperates with exactly those that cooperate with it would be a program whose loop with every opponent has the section it plays, a fixed point for every choice of the opponent, and the reversing opponent shows that there is none. The obstruction to cooperation is in the first row and in "every"; the third row has a different question, which section. *(Immediate.)*

**Proposition 7 (a section is not reached by running the loop).** Let each program find the other's answer by running the other, which runs it in turn. If both responses need the other's answer, nested runs give no answer at any bound, whether the loop has no section, one or several. If one response does not need the other's answer, both programs have their answers after two runs. *(Proved; Lean, `run_none`, `run_of_const`.)*

*Loops inside a System*, Theorem 4, says that on a loop without section a program that goes around it does not halt. The converse does not hold: on the identity loop two copying programs do not halt either. Whether running ends depends on whether some program in the loop answers without asking, and not on whether a section exists. Call such a place a **ground** of the loop. There are three kinds: a default at a fixed depth, an outright answer at a random depth (Section 6), and a proof (Section 7).

**A ground at the bottom.** Give each program a bound on nested runs and a default d that it answers when no run is left. Write A_k and B_k for the answers of p and q at bound k: A₀ = d_p, B₀ = d_q, A_{k+1} = r_p(B_k), B_{k+1} = r_q(A_k).

**Proposition 8.**
(a) A_{2m} = h^m(d_p), and A_{2m+1} = r_p(h′^m(d_q)) with h′ = r_q ∘ r_p. The answer at bound k is the default at the bottom carried k times around the loop: a run of the loop, started at the ground.
(b) If the default is a section, it is the answer at every even bound.
(c) If the answer is the same at bounds 2m and 2m + 2, it is a section. So on a loop without section the answer changes with every two further runs, whatever the defaults.
(d) Against a program that answers the same to everything, the answer from bound 2 on does not depend on bounds or defaults.
*(Proved; Lean, `ans_even_fst`, `ans_odd_fst`, `ground_of_section`, `section_of_stable`, `never_stable`, `ans_of_const`.)*

So a bounded program on a loop without section has an answer at every bound and none that a larger bound confirms: the Liar's alternation, with the bound in the place of time.

**Proposition 9 (two programs that copy).** Let p and q copy, with defaults d_p and d_q, and let p be asked at bound k and q at bound k′. Then p plays d_p if k is even and d_q if k is odd, and q plays d_q if k′ is even and d_p if k′ is odd. So:
- with the same default both play it, at all bounds: two copying programs whose default is D never cooperate with each other, and two whose default is C always do;
- with defaults C and D they agree when the bounds have different parity, on the default of the one whose bound is even, and when the bounds have the same parity one is exploited: p if both are even, q if both are odd.
*(Proved; Lean, `mirror`, `mirror_same`, `mirror_exploited`.)*

- **Recognition by running fails with the cautious default.** *Cooperation and Regard*, Section 3.1c, left undecided whether programs that cooperate on evidence obtained by running the opponent recognise each other. In this model they do not: each reaches a default D at the bottom.
- **The default is the choice of section.** Which default a bounded program should fall back on is asked in *Outside Work and Possible Lean Targets*, Section 2.1. Here the default is what the pair plays, and not a safeguard for the case that modelling fails.
- **Neither default protects.** The program with default D is exploited as well, when both bounds are odd. Exploitation comes from the difference between the opponent as run inside and the opponent as it plays. Each program runs the other one level below itself, and both cannot be below: the tower of Proposition 2, with two programs that each claim the upper place. *(The last sentence is a reading.)*

## 6. A ground at a random depth

A **grounded program** on a loop with channel K has a number ε between 0 and 1 and a lottery g on V, its ground. When asked, it draws: with probability ε it answers by a value drawn from g; otherwise it asks for the answer one turn back, which is found in the same way with fresh draws, and passes that answer through K. The law of the answers given within k rounds of asking, a_k, starts at a₀ = 0 and follows a_{k+1} = εg + (1 − ε) a_k K. These are the semantics of the program.

**Theorem 10.** Let 0 < ε ≤ 1.
(a) The answers given within k rounds have total probability 1 − (1 − ε)^k, and grow with k. So the program answers with probability one.
(b) The law of the answer is x = Σ_t ε(1 − ε)^t · g K^t. It is the only solution of x = εg + (1 − ε) x K, and it is a lottery.
(c) x is moved by K by at most 2ε in total: Σ_v |x(v) − (xK)(v)| ≤ 2ε.
(d) If K leaves g in place, x = g for every ε.
(e) With ε = 0 no answer is given at any bound, and the equation x = xK is solved by every lottery that K leaves in place.
*(Proved. Lean: `mass_approx`, `approx_mono`, `fixed_unique`, `mass_of_fixed`, `moved_le`, `fixed_of_stationary`, and `approx_le_fixed` with `fixed_sub_approx_mass` for the solution as the limit of the rounds. That the rounds have a limit which solves the equation is `fixed_exists`; that the series has the solution as its sum is `series` in `lean/Loops/LargestReturn.lean`. Part (e) is Proposition 7.)*

*Proof.* (a) A channel keeps total weight, so the weights m_k of a_k follow m_{k+1} = ε + (1 − ε) m_k. (b) The series solves the equation, term by term. If x and x′ solve it, d = x − x′ satisfies d = (1 − ε) dK, and a channel does not increase Σ|d|, so d = 0. (c) From the equation, x − xK = ε (g − xK), and g and xK are lotteries. (d) Put g in. ∎

The proof of uniqueness says that the map x ↦ εg + (1 − ε) x K brings any two lotteries closer by the factor 1 − ε, so (b) is a case of Banach's theorem (*Where the Fixed Point Goes*, Section 6).

So the answer of a grounded program is the run of the loop started at the ground, averaged with weights that fall off geometrically: the program stops t turns down with probability ε(1 − ε)^t, finds the ground there, and carries it t times around. Part (c) is Proposition 4 with geometric weights in place of equal ones and 1/ε in place of N.

- **Two programs.** If p and q have responses R_p, R_q (channels), grounds g_p, g_q and numbers ε_p, ε_q, and each asks the other, the laws of their answers satisfy c_p = ε_p g_p + (1 − ε_p) c_q R_p and the same with p and q exchanged. Putting one in the other gives the equation of Theorem 10 for the loop K = R_q R_p with ε = 1 − (1 − ε_p)(1 − ε_q) and a ground mixed from the two. One of the two numbers being positive is enough. *(By hand; computed on 100 random pairs, `scripts/contextuality/grounded_loop.py`.)* The table of probabilities and the equation c(g, q) = ε + (1 − ε) c(q, g), from which *Cooperation and Regard*, Proposition 2d, starts (the program of Oesterheld that cooperates outright with a small probability), are this for the response "copy" and the ground C.
- **The ground selects the section.** On the identity loop the answer is the ground itself, by (d). Two programs that copy and are grounded at C cooperate for certain. A random depth removes the parity of Proposition 9: there is no last level. The price is ε to an opponent that never cooperates.
- **A rare ground gives a model.** As ε goes to zero the answer approaches the long-run average of the run started at g, a lottery that K leaves in place *(the limit exists for every channel on a finite set; cited †, and computed on 200 random channels)*. So the answer becomes a model of the loop, and the ground decides which where there are several. With ε = 0 the equation says only "a model", and the program says nothing.
- **Approached and not attained.** On the negation with ground C the answer is C with probability 1/(2 − ε). For the turn of m places it approaches the uniform lottery, the centre of the circle. For the slide along the line it has weight ε(1 − ε)^t at the place t steps from the ground: a lottery for every ε, moved by the slide by exactly 2ε, which spreads without limit as ε goes to zero and approaches no lottery.

**Corollary 11 (the diagonal with probabilities).** Let a model of a loop be given. Suppose a program that draws at random either gives no answer or produces values x₀, …, x_{n−1} around the loop with its own answer as the first and the last, and suppose that in every context the pairs it produces are no more frequent than under the model. Then it answers with probability at most the noncontextual fraction of the model, and some such program reaches it. So it gives no answer with probability at least the contextual fraction. *(From Theorem 6. The assumption describes the program by the law of what it produces; a model of how it produces it is not needed. Lean, `corollary11` in `lean/Loops/LargestReturn.lean`.)*

This is Theorem 4 of *Loops inside a System*, "does not halt", with a number in it. The grounded program escapes it by not agreeing with the model: with probability ε it answers from the ground, whatever the loop says. The price of answering always is ε of disagreement, and it buys a lottery one level up and not a section.

## 7. A proof as a ground

A program that cooperates if it finds a proof that the other cooperates with it never runs the other. Two such programs cooperate by Löb's theorem (*Cooperation and Regard*, Proposition 1a, after Barasz et al.). Here a section is certified without a descent. How a proof selects a section can be read off with three values: a sentence in a sound proof system is provable, or true and not provable, or false.

**Proposition 12.** The sentence that says of itself that it is provable can have the values provable and false, and not the value true and not provable. The sentence that says of itself that it is not provable can only be true and not provable. *(Proved; Lean, `henkin_values`, `goedel_values`. That the first sentence is in fact provable is Löb's theorem, cited †.)*

| the loop | plain | with "provable" in it |
|---|---|---|
| negation ("I am not …") | no section (the Liar) | one section, on the added value: true and not provable (Gödel's sentence) |
| identity ("I am …") | two sections, and nothing chooses (the truth-teller) | two candidates, of which Löb's theorem excludes "false" |

So provability does two things to a loop. To the loop without section it gives a section on a value that was added, a fixed point one level up; the search for the proof of Gödel's sentence is the program that does not halt. To the loop with two sections it gives a choice, and the choice is the section that can be reached. Incompleteness and cooperation between programs are the first and the third row of the table of Section 5 under one operation. *(A reading of known results.)*

## 8. The statements together

| the loop | sections | runs | models | ground at depth k | ground at a random depth | ground rare (ε → 0) |
|---|---|---|---|---|---|---|
| cannot be run | none | none | none | — | — | — |
| has sections (the identity) | several | can rest | every lottery on the sections; fraction 1 | the ground | the ground | the ground: one of the sections |
| no section, finite (the turn, the Liar) | none | never rest, return with a period | the lottery left in place (uniform); fraction 0 | changes with k | one lottery, within 2ε of a model | the model |
| no section, the line (the slide) | none | never rest, never return | none | changes with k | one lottery, within 2ε | none |

Three sentences sum it up. A section is a run that stays, or with probabilities a run that returns, and the noncontextual fraction is how often a run can return. A model is a lottery that the loop leaves in place, and it is what the averages of runs approach, with equal weights (Proposition 4) or geometric ones (Theorem 10). A ground is where a run starts; it chooses among sections and among models, and without one a program that goes around the loop gives no answer, whether or not a section exists.

For *The Line and the Circle*: the missing fixed point is the first column; the fixed point one level up is the column of models; the fixed point at infinity is the last row, where the lotteries of grounded programs spread without limit.

## 9. What is not covered

- **Open-endedness in the sense of the alignment roadmap.** There it means that the course of the process cannot be predicted, as the behaviour of a program can be undecidable. A run of a fixed loop can be predicted: with a function as monodromy the state at every stage is computed from the first, and on finite value sets every such run ends in a period. "Never rests" is weaker than "cannot be predicted". The statement wanted would say that no participant, and no program available to the participants, computes the course of the process; the diagonal of *Loops inside a System* (Theorems 3 and 4) is the place to look for it, since a participant who can run any predictor and then act otherwise is a loop without section through the predictor. For a repeated decision with fixed payoffs this is worked out in *Who Can Compute Whom* (`notes/alignment/who-computes-whom.md`); it gives unpredictability by draws, or by an order of who can run whom, and neither is the undecidability meant, for which *Open-Endedness Cannot Be Defined from Inside* (`notes/alignment/open-endedness.md`) gives the negative statement.
- **One loop.** The scenarios of Arrow's and Gibbard's theorems are products of loops for three alternatives (*Loops inside a System*, Section 9) and not loops beyond.
- **A fixed loop.** The loop does not change along a run.
- **No direction.** A run has no measure of getting better. The averages approach a lottery; states do not improve.
- **A decision that has to be taken.** A run gives a state at every stage and never a final one. A rule for stopping is a ground: the fallback of CORE is one (*A Floor at Every Stage of a Decision*). Whether the outcome of a procedure with a fallback drawn at each round is given by Theorem 10 was not examined.
- **Programs are more than responses.** A program reads the other's source and may do anything with it. A program that cooperates only with its own text, or one that first tests the opponent against an unconditional cooperator (the PrudentBot of Barasz et al.), is not given by a response. The statements are about the pairing considered.
- **Bounds count nested runs, not steps.** With steps, a program that runs its opponent for k steps cannot be run by the opponent within k steps. Nested runs are the favourable case for running, and recognition fails already there.
- **Programs that draw at random in general.** Only programs of the form "ground or ask again" are modelled. Against opponents that draw, independent runs bound only the difference between being exploited and exploiting (*Cooperation and Regard*, Section 3.1d), and nothing here changes that.
- **Infinite value sets,** where a product of channels need not leave a lottery in place (the Condorcet cycle on the unbounded line; *Covers and Division*, Section 2).
- **Lean.** By hand: the image of an average under a function (Section 3), the induction in Theorem 6 and that every model comes from channels, the series in Theorem 10. Cited: Löb's theorem and the limit of rare grounds.

*Earlier statements this draws on.* That a section of a cover is a consistent history over rounds, and a model of a loop the average of such histories, is the reading "the paradox spread over time" of *Covers and Division*, Section 5, with its Proposition 2. The three ways of cooperating between programs are from the sources named. One search each found no statement of the return probability in Theorem 6 and none of the parity in Proposition 9; both are simple enough to be known.

## References

- † Abramsky, S., Barbosa, R. S. and Mansfield, S. (2017). Contextual fraction as a measure of contextuality. *Physical Review Letters* 119, 050504. Cited from memory.
- Amaral, B. and Duarte, C. (2019). Characterizing and quantifying extended contextuality. arXiv:1902.02413. Seen in a search result only, for the proportionality of the contextual fraction to the violation in n-cycle scenarios.
- † Araújo, M. et al. (2013). All noncontextuality inequalities for the n-cycle scenario. *Physical Review A* 88, 022118. Cited from memory.
- Barasz, M. et al. (2014), Critch, A. (2016), Oesterheld, C. (2019, 2022): as cited in *Cooperation and Regard*, Section 5.
- Cooper, E., Oesterheld, C. and Conitzer, V. (2025). Characterising simulation-based program equilibria. AAAI. Seen in a search result only.
- † Kemeny, J. G. and Snell, J. L. (1960). *Finite Markov Chains*. Van Nostrand. For the long-run average of the powers of a finite stochastic matrix and its agreement with the limit of the geometric averages. Cited from memory.
- † Löb, M. H. (1955). Solution of a problem of Leon Henkin. *Journal of Symbolic Logic* 20, 115–118. Cited from memory.
- *Loops of Relations*; *Loops inside a System*; *Covers and Division*; *The Switch Between Fixed Point and No Fixed Point*; *The Line and the Circle*; *The Leader Rule with Memory as Fictitious Play*; *An Urn with K Draws*; *Cooperation and Regard*; *Outside Work and Possible Lean Targets*; *A Floor at Every Stage of a Decision* (working notes, this repository); *Walls and Strategy* (draft, this repository).
