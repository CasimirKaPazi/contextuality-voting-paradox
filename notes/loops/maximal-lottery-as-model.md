# The Maximal Lottery as a Model of a Loop

*Working note. A probabilistic model of a loop is a lottery that the channels of the loop leave in place (*Runs, Models and Grounds of a Loop*, Proposition 5). The maximal lottery is where strategic play rests when no candidate is (key question K1 of the roadmap). This note asks whether the second is a case of the first. It is, with one qualification that carries the content: the channel is not given by the electorate alone, it is the one that the lottery itself defines, so the maximal lottery is a lottery that is its own model (Propositions 1 and 2). What goes around under it is a current of weight between the candidates, and at rest this current is a circulation, a sum of majority cycles (Proposition 3). The majority cycle, which is the obstruction among candidates, is so an ordinary quantity one level up. With more than three candidates in the support the lottery is a model of several loops at once: the current is the sum, over all triples of candidates, of the chance that three draws give the triple times the circulation of the margins around it, so every triple contributes as a loop of its own, with the weight by which its margins fail to be differences (Proposition 4). Where the maximal lottery is not unique, the current is a quadratic function on the set of maximal lotteries, with a cross current between any two of them that is again a circulation; a loop can then lie between two maximal lotteries and in neither (Propositions 5 and 6). The step of the channel is the mean step of the urn with two draws of* An Urn with K Draws *and of Brandl and Brandt (2024), and that its resting points are those of the replicator equation is known; the reading as a model of a loop, the circulation and what follows from it are worked out here. Seen as a division of the game of margins, this is the division into a potential part, a harmonic part and a part without strategic effect of *The Three Parts of a Game*, taken from the standpoint of a lottery in place of the uniform one: from every lottery the game falls into a part that pushes towards the candidates with a high margin against it and a part that goes around and leaves it in place, and the maximal lottery is the standpoint from which nothing pushes (Proposition 7). The division with weights is known for every game (Abdou and others 2022), and that a game of two players with opposed payoffs is harmonic from its equilibrium is in Legacci and others (2024); what is added here is the case of the game of margins with lotteries that leave candidates out, the triples, and the flows between several maximal lotteries. Propositions 1 to 7 are proved by hand and checked in Lean (`lean/Loops/LotteryChannel.lean`), apart from the parts named under "For Lean". Computed in `scripts/contextuality/lottery_channel.py`.*

## 1. The channel of a lottery

There are voters with strict rankings of the candidates. s(y ≻ x) is the share of voters who prefer y to x, and M_yx = s(y ≻ x) − s(x ≻ y) the margin of y over x; M is skew-symmetric. A lottery p is maximal when no candidate has a positive margin against it: (Mp)_y ≤ 0 for every y, where (Mp)_y = Σ_x M_yx p_x. Then (Mp)_y = 0 wherever p_y > 0, since the average of (Mp)_y under p is zero.

**Definition.** For a lottery p, the **channel of p** sends a candidate x to a lottery G_p(x, ·): a candidate y is drawn from p and a voter at random; if the voter prefers y to x, the result is y, otherwise x. So G_p(x, y) = p_y s(y ≻ x) for y other than x.

One candidate holds a place; a challenger drawn from p comes; a voter decides. The loop is the loop of stages: the holder now, the holder at the next stage, and so on, and the same channel at each step. By Proposition 5 of *Runs, Models and Grounds of a Loop*, a lottery q that G_p leaves in place gives a model of this loop, of any length: the table e(x, y) = q_x G_p(x, y) at every step.

**Proposition 1.** A lottery p is left in place by its own channel exactly when p_y (Mp)_y = 0 for every candidate y, that is, exactly when p is a maximal lottery of the electorate restricted to the candidates in the support of p. *(Proved here; Lean, `prop1_step`, `prop1`, `prop1_support`.)*

*Proof.* The weight that arrives at y from the others is Σ_{x≠y} p_x p_y s(y ≻ x), and the weight that leaves y is p_y Σ_{x≠y} p_x s(x ≻ y). The difference is p_y Σ_x p_x M_yx = p_y (Mp)_y. If this vanishes for all y, then (Mp)_y = 0 on the support, which is maximality among the candidates of the support; and conversely. ∎

So p G_p = p + (p_y (Mp)_y)_y: the step of the channel on its own lottery is the step of the replicator equation of the game of margins, and it is the mean step of the urn in which a voter is shown two draws from the urn and takes her favourite (*An Urn with K Draws*, Proposition 1, with K = 2 and the whole past).

**Proposition 2.** A lottery p is a maximal lottery exactly when it is left in place by its own channel and no candidate outside its support has a positive margin against it. In particular every sure candidate is left in place by its own channel, and a sure candidate is a maximal lottery exactly when no candidate beats it. *(Immediate from Proposition 1 and the definition; Lean, `prop2`, `prop2_sure`.)*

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

*(Proved here; Lean, `prop3_circulation`, `prop3_split`, `prop3_cycle`, `prop3_connected`, `prop3_not_top`, `prop3_not_bottom`, `prop3_three`, `prop3_three_unique`, `prop3_stay`. In Lean (2) is a closed chain of majorities through the two candidates within the support, which may pass a candidate twice, and it needs no condition on zero margins; the decomposition of a circulation into cycles, the second sentence of (1), is not in Lean. (2) and (3) are elementary and probably known for maximal lotteries; the literature was not searched for them. Computed: on 2000 random electorates with 3 to 6 candidates and an odd number of voters the maximal lottery was left in place by its channel in all, and in all 388 with a support of more than one candidate the support was in one piece.)*

*Proof.* (1) In minus out at y is Σ_x p_x p_y M_yx = p_y (Mp)_y = 0. A circulation with weights that are not negative is a sum of cycles: follow the current from any pair that carries some until a candidate repeats, take off the least weight on the cycle found, and repeat. (2) The pair carries current, so it lies on one of the cycles of (1). (3) By (2) every majority within the support lies on a cycle. If the support fell into two parts with every majority between them going one way, a majority between the parts would lie on no cycle. (4) A circulation on a single cycle has the same weight on every step; with p_a p_b α = p_b p_c β = p_c p_a γ and the weights adding up to one this gives p. (5) The holder x is replaced with probability Σ_{y≠x} p_y s(y ≻ x); under p this is Σ over pairs of p_x p_y (s(y ≻ x) + s(x ≻ y)) = (1 − Σ p_x²)/2. ∎

The lottery rests and what is drawn from it does not: weight goes around the majority cycles at a constant rate. A missing fixed point among the candidates, a fixed point among the lotteries, and a motion that is kept are here one state, as *The Line and the Circle* says of loops. The model is reversible, with no current, exactly when all margins within the support are zero, which is the case of a tie. A model of a loop is in general a circulation (*Covers and Division*, Proposition 2); here the circulation is one of weight between candidates, and its cycles are the majority cycles.

## 3. Several loops: the triples

With three candidates in the support there is one loop. With k candidates and no margin zero among them, the circulations on the majorities of the support form a space of dimension (k − 1)(k − 2)/2: one for three, three for four, six for five. The current of Proposition 3 is one point of it, and its decomposition into majority cycles is in general not unique. For five candidates on a circle, each beating the next two by the same margin, the maximal lottery is uniform and the current is the same on all ten majorities; it is the pentagon plus the pentagram, and it is also half the pentagon plus half of each of the five cycles of three. So the lottery does not say which cycles it goes around. *(The count is that of the independent cycles of a graph in one piece; the example is checked by hand.)*

There is one decomposition that is given with the lottery. For three candidates write circ(x, y, z) = M_xy + M_yz + M_zx, the **circulation** of the margins around the triple (*More than Loops*, Section 7). It is zero exactly when the three margins are differences of three numbers, it changes sign with the direction, and for a majority cycle it is, up to sign, the sum of the three margins.

**Proposition 4.** For every lottery p and all candidates x and y,

  Σ_z p_x p_y p_z circ(x, y, z) = p_x p_y (M_xy + g_y − g_x), with g = Mp,

the margins of the candidates against p. So the net weight p_x p_y M_xy that passes between x and y, from the beaten to the one who beats, is a part that comes from the triples plus the difference p_x p_y (g_x − g_y) of one function of the candidates. If p is left in place by its own channel, in particular if p is a maximal lottery, the second part is zero within the support, and

  p_x p_y M_xy = Σ_z p_x p_y p_z circ(x, y, z):

the current is the sum over the triples of candidates, each triple going around itself with the weight (chance that three draws from p are x, y, z, in any one order) × (circulation of its margins). *(Proved here; Lean, `prop4`, `prop4_rest`. Computed on 300 random electorates with random lotteries, and on 300 with their maximal lotteries.)*

*Proof.* Σ_z p_z (M_xy + M_yz + M_zx) = M_xy + (Mp)_y − (Mp)_x, since the weights add up to one and M_zx = −M_xz. The terms with z equal to x or y are zero. Within the support of a lottery left in place, g is zero. ∎

So the maximal lottery is a model of all its triples at once. A majority cycle of three contributes in the direction of its majorities. A triple without a cycle contributes too, if its margins are not differences of three numbers: a beats b by 0.2, b beats c by 0.2 and a beats c by 0.9 has no cycle and a circulation of −0.5. In the ladder of *More than Loops* the circulation of a triple is what fails on the step of the pairs and is an ordinary quantity on the next step, where "the hole in the triangle is filled by a face that carries the circulation". Proposition 4 is this for lotteries: the weight that goes around between pairs is the boundary of the faces, each face weighted by three draws and by its circulation.

The first statement holds for every lottery: the pairwise flow under p is a flow along the differences of g plus a flow around triples. Section 5 shows that this is the division of the game of margins into its three parts, taken from the standpoint p.

## 4. Several maximal lotteries: loops between them

The maximal lottery is unique when all margins are odd, as with an odd number of voters (*Equality of Voters and Alternatives*, Proposition 7 (c), after Laffond, Laslier and Le Breton). Otherwise the maximal lotteries form a convex set, and the profile is a tie of some order: between two candidates, or between two cycles inside a group of four, and so on (Section 5 there). Write N_p(x, y) = p_x p_y M_xy for the net flow of p.

**Proposition 5.** Let p and q be maximal lotteries. Then the margin of p against q is zero, and Mp is zero at every candidate to whom q gives a chance. So Mp vanishes on the set E of candidates that some maximal lottery gives a chance, for every maximal lottery p. *(Equality of Voters and Alternatives, Proposition 7 (a), checked in Lean there, `prop7a`.)*

**Proposition 6.** Let p and q be maximal lotteries, and J_pq(x, y) = (p_x q_y + q_x p_y) M_xy, the **cross flow**.

1. J_pq is a circulation: at every candidate as much comes in as goes out.
2. The net flow of the mixture r = t p + (1 − t) q is N_r = t² N_p + (1 − t)² N_q + t(1 − t) J_pq, a sum of three circulations. So on the set of maximal lotteries the current is a quadratic function, and for a mixture of several maximal lotteries p_i with weights t_i it is half of Σ t_i t_j J_ij over all i and j, with J_ii = 2 N_i: the holder is drawn from one of them and the challenger, independently, from one of them.
3. Each of the two is not left in place by the channel of the other, in general, but together they are: p G_q + q G_p = p + q.
4. For every maximal lottery r, J_pq(x, y) = Σ_z (p_x q_y + q_x p_y) r_z circ(x, y, z): the cross flow, too, is carried by the triples, with one draw from each of p and q for the pair and a third from any maximal lottery.

*(Proved here; Lean, `prop6_div`, `prop6_mix`, `prop6_cross`, `prop6_triples`, and `example4` for the second example below. Computed for the examples below.)*

*Proof.* (1) In minus out at y is Σ_x (p_x q_y + q_x p_y) M_yx = q_y (Mp)_y + p_y (Mq)_y, and both terms vanish by Proposition 5. (2) Expand r_x r_y. (3) (p G_q)_y − p_y = q_y Σ_x p_x s(y ≻ x) − p_y Σ_x q_x s(x ≻ y); adding the same with p and q exchanged gives q_y (Mp)_y + p_y (Mq)_y = 0. (4) As in Proposition 4, Σ_z r_z circ(x, y, z) = M_xy + (Mr)_y − (Mr)_x, and Mr is zero at x and y wherever p or q gives them a chance. ∎

Three examples show what "undecided" can mean.

- **Between two loops, with no loop between them.** Two cycles of three, with every margin between a candidate of one and a candidate of the other zero. The maximal lotteries are the mixtures of the two lotteries of the cycles. The cross flow is zero, since it runs only over pairs with margin zero. The mixture with weight t goes around the first cycle with t² times its current and around the second with (1 − t)² times its own, and the rest of the time holder and challenger come from different cycles and exchange places without a direction.
- **A loop that lies between two maximal lotteries and in neither.** Four candidates, a beats b, b beats c, c beats d and d beats a, all by the same margin, and ties between a and c and between b and d. The two ends of the segment of maximal lotteries are the tie of a and c, each with one half, and the tie of b and d. Neither has a current. Their cross flow is the cycle of four, with weight one quarter of the margin on each step. So every maximal lottery between the two goes around the cycle of four, at the rate t(1 − t), and the two ends do not: the loop is a loop between lotteries.
- **Between two cycles of three inside a group of four** (the profile of 20 voters of *Equality of Voters and Alternatives*, Section 5, where no margin is zero and the Pfaffian of the four is). The ends are (0.4, 0, 0.2, 0.4), which goes around a, c, d, and (0.25, 0.25, 0, 0.5), which goes around a, b, d. The cross flow is not zero: it has weight on all six pairs, among them the pair b, c, which neither end uses, and it contains the cycle of four through all candidates. *(Computed.)*

So where the maximal lottery is not unique, what it is undecided between is not a list of loops from which one is to be picked. The set of maximal lotteries carries a form J that gives every pair of them a circulation, and a single loop, several loops side by side, and loops that exist only between two lotteries are its cases. One level up the question of the note returns: the maximal lotteries, the form J between them, and a choice among them, which is the subject of *Maximal Lottery-Lotteries after the Counterexample*. *(The last sentence is a pointer and no result.)*

## 5. The division of the game, from a standpoint

*The Three Parts of a Game*, Proposition 1, divides the game of majority margins, in which two players each name a candidate and the one whose candidate a majority prefers is paid the margin: the potential part pays each player the Borda score β of her own candidate, the mean margin against all candidates, and the harmonic part is the same game played with the cyclic part m(x, y) − (β(x) − β(y)) of the margins. That division averages over the candidates uniformly. Proposition 4 is the same division with a lottery p in place of the uniform one.

**Definition.** For a lottery p, the **score from p** of a candidate is g_p(x) = (Mp)_x, its margin against p, and the **part that goes around, from p**, is c_p(x, y) = M_xy − g_p(x) + g_p(y). By Proposition 4, c_p(x, y) = Σ_z p_z circ(x, y, z).

**Proposition 7.** Let p be a lottery.

1. M_xy = g_p(x) − g_p(y) + c_p(x, y), with c_p skew-symmetric and c_p p = 0: against a draw from p, every candidate is paid zero in the game played with c_p. This division is the only one: if M_xy = h(x) − h(y) + c′(x, y) with c′ p = 0, then h differs from g_p by a constant and c′ = c_p.
2. For the uniform lottery, g_p is the Borda score β and c_p the cyclic part of *The Three Parts of a Game*, Proposition 1.
3. The three parts of the game, from p: the player who names x is paid g_p(x) whatever the other names (a game with the potential g_p(x) + g_p(y) and a dominant choice, the candidate with the largest margin against p); she is paid −g_p(y) whatever she names herself (no strategic effect); and c_p(x, y). The last part is harmonic with the weights p: at every pair of names, the gains of the two players from naming a draw from p in place of their own name add up to zero. In it, drawing from p is an equilibrium.
4. The channel of p, played with c_p in place of the margins, leaves p in place, for every lottery p. Played with the differences of g_p alone it moves p by p_y g_p(y) at y. So the step of the channel on its own lottery (Proposition 1) is the step of the potential part alone, and the current that remains at rest is that of the part that goes around.
5. p is a maximal lottery exactly when no score from p is positive. Then the scores are zero on the support, and among the candidates of the support the game is its own part that goes around: M_xy = c_p(x, y).
6. Playing p secures the least value of the part without strategic effect from p, which is −max_y g_p(y), and no more. The value of the game is zero. So max_y g_p(y) ≥ 0 for every lottery, and the maximal lotteries are the standpoints from which the part without strategic effect has the largest least value.

*(Proved here; Lean, `prop7a` to `prop7f`, `prop7_channel_c`, `prop7_channel_g`, with (2) as the equality of the score from the uniform lottery with `GameParts.borda` and of the part that goes around with `GameParts.cyc`; of (3) the condition of being harmonic with the weights p, and of (6) that some score is at least zero. Computed on 300 random electorates and lotteries. For a lottery that gives every candidate a chance, (1) and (3) are the decomposition with a measure of Abdou, Pnevmatikos, Scarsini and Venel (2022, Theorem 2.11) for this game, and (5) is a case of Legacci and others (2024, Proposition A.10): a two-player zero-sum game with an equilibrium that uses every strategy is harmonic with that equilibrium as its measure. See "What is known" below. Here the lottery may give some candidates no chance, which those papers exclude, and the part that goes around is given by the triples.)*

*Proof.* (1) c_p is skew since M is. Σ_y c_p(x, y) p_y = g_p(x) − g_p(x) + Σ_y p_y g_p(y), and the last sum is pᵀMp = 0. If M has another such division, apply both to p: g_p(x) = h(x) − Σ_y p_y h(y). (2) With p uniform, (Mp)_x is the mean margin. (3) At the names (i, j) the first player gains Σ_k p_k (c_p(k, j) − c_p(i, j)) = −c_p(i, j), since pᵀc_p = 0, and the second, who is paid c_p(j, i), gains −c_p(j, i) = c_p(i, j). Against p every name is paid (c_p p)_x = 0. (4) Proposition 1 applied to c_p and to the differences: arrivals less departures at y are p_y (c_p p)_y = 0 for the first and p_y Σ_x p_x (g_p(y) − g_p(x)) = p_y g_p(y) for the second. (5) is the definition, with (1). (6) A player who draws from p is paid Σ_x p_x M_xy = −g_p(y) against y. ∎

So the question of this note has a second answer. From every standpoint p the game of margins falls into a part that pushes, towards the candidates with a high score from p, and a part that goes around and leaves p where it is. The two rules that follow the push are the two channels of Section 1: the leader rule names the candidate with the highest score from the lottery of past leaders, and the urn moves weight in proportion to the scores. Borda's rule is the first step of the leader rule from the uniform standpoint. The maximal lottery is the standpoint from which nothing pushes: the game seen from it is only its part that goes around, and by Proposition 4 that part is the sum of the circulations of the triples. The division depends on the standpoint, and the maximal lottery is the standpoint that its own division leaves in place.

**What is known, and other games.** The division with weights exists for every finite game. Abdou and others (2022) take for each player a strictly positive measure μ on her strategies (and a second family of weights, which is constant here) and divide every game, uniquely, into a part with a potential, a part that is harmonic with these weights, and a part without strategic effect; the division of Candogan and others is the case of uniform measures. In a game that is harmonic with the weights μ, the lotteries proportional to μ are an equilibrium that uses every strategy (their Theorem 2.5 with Remark 2.9; Legacci and others 2024, Corollary A.5, who call the point the strategic centre). For such games the replicator motion and its relatives keep a quantity constant that measures the distance from the centre, and almost every path returns near its start for ever (Legacci and others 2024, Theorem 2, Proposition C.1); play that looks one step ahead converges (Theorem 4 there). *(Read in the versions on arXiv; of the first paper Sections 2 and 3 and not the appendix.)*

Two consequences for the question whether the equilibria of any game are the standpoints from which nothing pushes.

- *For two players with opposed payoffs, yes*, as far as the equilibrium uses every strategy: that is Proposition A.10 of Legacci and others, and Proposition 7 (5) is its case for the game of margins, with the support in place of all candidates.
- *In general, no, and the right statement is weaker.* A game of coordination has an equilibrium that uses every strategy and is not a strategic centre (the remark after Corollary A.5 there): seen from it the part with a potential does not vanish. What holds for every game and every standpoint μ that uses every strategy: against the lotteries of μ every strategy is paid the same in the harmonic part, and nothing in the part without strategic effect, so the gains from leaving μ are those of the part with a potential alone. Hence μ is an equilibrium of the game exactly when it is an equilibrium of the part with a potential that the game has from μ. *(Immediate from the two results cited; not written out for more than two players.)* In the game of margins that part has a dominant choice, so it is at rest at p only when it vanishes on the support. In a game of coordination it is at rest at the mixed equilibrium without vanishing, as on a ridge.

So "what acts depends on the point" has a known general form: the division of a game from a standpoint, with the equilibria as the standpoints at which the part with a potential, taken from there, is at rest. The game of margins is the case in which that part can only be at rest by vanishing.

For the floors of *The Three Parts of a Game*, Proposition 5 (a), statement 6 is the case of this game: the floor is at least the least value of the part without strategic effect, and here the best standpoint reaches the floor exactly. *(A remark; for other games the two differ, as that note shows for plurality.)*

## 6. Where this stands in the frame

*Agreement between Views*, Section 5, puts four statements of the repository under one question: something acts on a space of values; does it leave a point in place? This adds a row, and the row differs from the others in one respect.

| What acts | A point left in place is | Where |
|---|---|---|
| The channel that a lottery defines, on that lottery | a maximal lottery of the candidates in its support | Proposition 1 |

In the other rows what acts is given beforehand: a turn around a loop, a group of renamings, the replies of the opponents. Here what acts depends on the point it acts on. This is the form of a best reply to oneself, and it is why the existence of the point is Nash's theorem, or the minimax theorem, and not the averaging over a finite group that gives the uniform lottery for a turn (*Loops of Relations*, Section 5). For a cycle of three with equal margins the two agree; with unequal margins the turn of three places still leaves only the uniform lottery in place, and the maximal lottery is another one.

## 7. What is not shown

- Whether the loop of stages with the table e(x, y) = p_x G_p(x, y) at every step is contextual, and what its noncontextual fraction is as a function of the length and the margins. For a single step the weight on "the holder stays" is (1 + Σ p_x²)/2.
- The loop of the Condorcet paradox itself, with the pairs of candidates as contexts, is not the loop of stages used here. A statement that joins the maximal lottery to that loop is missing.
- The statement of *Loops inside a System*, that a section is the value of a program on itself, is about systems of programs. That "a lottery that is its own model" is a case of it, with lotteries as programs and the channel as application, is suggested by the form and not shown.
- Nothing is said on rates, and nothing on the leader rule beyond what is cited.
- Zero margins within the support: Proposition 3 (3) can fail, as for two candidates in a tie.
- Whether the weights of Proposition 4 are the only ones on the triples that give the current and are given by the lottery in a natural way; the faces of four candidates fill no hole here, and weights on triples are fixed only up to the boundaries of such faces.
- What the form J of Proposition 6 is on a set of maximal lotteries of dimension two or more, and whether the choice among maximal lotteries meets an obstruction of the same kind one level up.

## For Lean

`lean/Loops/LotteryChannel.lean`, for a skew-symmetric matrix of margins over the reals with shares (1 + M)/2, joined to the margins of a profile by `share_profile`; maximal lotteries as in `lean/Symmetry/ClonesMaximal.lean`. The flows there are written from the beaten candidate to the one who beats, so N and J of this note at (x, y) are those of the file at (y, x). In Lean: Propositions 1 and 2; Proposition 3 apart from the decomposition of a circulation into cycles, with (2) as a closed chain; Propositions 4 to 6 with the example of four candidates; Proposition 7 as said there. `as_model` gives the hypothesis under which `LoopModels.closes_iff` makes the lottery a model of the loop of stages. Not in Lean: the decomposition into cycles; the count of the dimension and the example of five candidates in Section 3; the first and third examples of Section 4; the potential of Proposition 7 (3); what is cited from the literature.

## Computations

`scripts/contextuality/lottery_channel.py`.

## References

- Abdou, J., Pnevmatikos, N., Scarsini, M. and Venel, X. (2022). Decomposition of games: some strategic considerations. *Mathematics of Operations Research* 47(1), 176–208. arXiv:1901.06048. Read in the arXiv version, Sections 2 and 3, for the definitions, Theorems 2.5 and 2.11, Remark 2.9 and Proposition 2.12.
- Legacci, D., Mertikopoulos, P., Papadimitriou, C., Piliouras, G. and Pradelski, B. (2024). No-regret learning in harmonic games: extrapolation in the face of conflicting interests. arXiv:2412.20203. Read for Definition 1, Theorems 2 and 4, and the appendix on the strategic centre (Propositions A.4, A.10, Corollaries A.5, A.9).
- Brandl, F. and Brandt, F. (2024). A natural adaptive process for collective decision-making. *Theoretical Economics* 19(2), 667–703. As read for *An Urn with K Draws*.
- Candogan, O., Menache, I., Ozdaglar, A. and Parrilo, P. A. (2011). Flows and decompositions of games: harmonic and potential games. *Mathematics of Operations Research* 36(3), 474–503. As cited in *The Three Parts of a Game*.
- Jiang, X., Lim, L.-H., Yao, Y. and Ye, Y. (2011). Statistical ranking and combinatorial Hodge theory. *Mathematical Programming* 127, 203–244. As cited in *More than Loops*.
- *Runs, Models and Grounds of a Loop*; *An Urn with K Draws*; *More than Loops*; *Equality of Voters and Alternatives*; *The Three Parts of a Game*; *Maximal Lottery-Lotteries after the Counterexample*; *Agreement between Views*; *The Line and the Circle*; *Covers and Division* (this repository).
