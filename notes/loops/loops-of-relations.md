# Loops of Relations

*Working note. It gives one elementary frame for three obstructions that the drafts treat separately: the Liar cycle and the Condorcet cycle (*Cycles and Twists*) and the strategic diagonal (*Walls and Strategy*, Lemma 2). The propositions are proved here and are elementary; the readings are marked. Background: *The Switch Between Fixed Point and No Fixed Point*.*

## 1. A loop of contexts

Take variables x₀, …, x_{n−1}, with x_i taking values in a set V_i, indices read mod n. The contexts are the consecutive pairs C_i = {x_i, x_{i+1}}, and context C_i allows a relation R_i ⊆ V_i × V_{i+1}. A *global section* is a choice of all x_i with (x_i, x_{i+1}) ∈ R_i for every i. A possibilistic model is *compatible* if two contexts allow the same values to each variable they share (Abramsky and Brandenburger; for n = 2 the two contexts share both variables, and the condition is imposed on each separately).

Composing the relations once around the loop gives the *monodromy*

  M = R₀ ; R₁ ; … ; R_{n−1} ⊆ V₀ × V₀,

where x M y means that some x₁, …, x_{n−1} lead from x₀ = x around the loop and back to y.

**Proposition 1.**
(a) Global sections correspond to the points x with x M x.
(b) A compatible model exists exactly when there are non-empty sets A_i ⊆ V_i such that each R_i, restricted to A_i × A_{i+1}, leaves no element of A_i without a partner in A_{i+1} and no element of A_{i+1} without a partner in A_i.
(c) If the sets V_i are finite and a compatible model exists, then some power M^k has a fixed point.

*Proof.* (a) A section, read from x₀ around the loop, is a witness for x₀ M x₀, and conversely. (b) Given such sets, let context C_i allow R_i restricted to A_i × A_{i+1}; both contexts containing x_i then allow it exactly A_i. Conversely, the values a compatible model allows each variable form such sets. (c) By (b), every point of A₀ has an M-successor in A₀. Following successors in the finite set A₀ must repeat a point, x M x′ M … M x, which is a fixed point of M^k for the number k of steps taken. ∎

A fixed point of M^k is a global section of the loop run k times, the *k-fold cover* of the scenario. In the terms of *Four Levels*, read possibilistically:
- the loop is at level 1 if no family as in (b) exists;
- at level 2 if one exists but M has no fixed point;
- consistent if M has a fixed point.

Part (c) says that on finite value sets every possibilistically contextual loop opens up on a finite cover. An obstruction that survives every finite cover needs an infinite value set. This is the precise form of remark (a) of *Cycles and Twists*, Section 3: finite methods do not see the Condorcet obstruction. For a cycle on a finite chain, (c) also gives Proposition 1 of that paper. A model would yield x₀ > x₁ > … > x₀ after k rounds, so no model exists.

## 2. Edges given by a group

Let a group G act on a set V, and let each context allow the moves in a non-empty set Γ_i ⊆ G:

  R_i = {(v, g·v) : g ∈ Γ_i}.

Then x M x exactly when some element of the *holonomy set* H = Γ_{n−1} ⋯ Γ₀ fixes x. Every such model is compatible, since every value has a partner in both directions.

**Proposition 2.** If G acts freely, the loop has a global section exactly when the identity e lies in H. If H is a single element h, there are three cases:
- h = e: a section exists;
- h ≠ e has finite order k: there is no section, but there is one on the k-fold cover;
- h has infinite order: there is no section on any finite cover.

*Proof.* With a free action, h·x = x only for h = e. The k-fold cover has holonomy set H^k, so the second and third cases follow. ∎

The three cases are one statement: the loop run k times has a global section exactly when the order of h divides k. This is the form checked in Lean (`lean/Loops/LoopsOfRelations.lean`, `prop2_cover`).

The cases of the drafts:

| Loop | G acting on V | Moves Γ_i | Holonomy | Case |
|---|---|---|---|---|
| Liar cycle with an odd number of negations | ℤ/2 on {true, false} | {0} for "equals", {1} for "is the negation of" | {1} | finite order 2: section on the double cover |
| Condorcet n-cycle, unit steps | ℤ on ℤ | {−1} | {−n} | infinite order |
| Condorcet n-cycle on the unbounded line | ℝ on ℝ | (−∞, 0) | (−∞, 0) | e ∉ H: no section on any cover |
| Condorcet n-cycle on the circle, n ≥ 3 | ℝ/ℤ on itself | steps back by less than half a turn | all of the circle | e ∈ H: section (Proposition 2 of *Cycles and Twists*) |
| n-cycle on n equally spaced points | ℤ/m on itself, m = n | {−1} | {0} | section |

On the line the reason is the order. The negative half-line is closed under addition, so a product of moves that each go down goes down and never returns to e. Every ordered group behaves this way. The circle group admits no compatible order, so going down repeatedly wraps around and reaches e.

**Reduction.** A homomorphism φ: G → G′ with an equivariant map V → V′ sends sections to sections and holonomy sets to holonomy sets. So an obstruction downstairs implies one upstairs, and an obstruction upstairs can disappear downstairs.
- **Reduction mod 2.** ℤ → ℤ/2 sends the unit step to negation. A Condorcet n-cycle with unit steps becomes a Liar cycle with n negations, and its obstruction survives exactly when n is odd. Every 3-cycle survives. This needs the unit steps: with "above" in full, steps of any height, no such map exists from three levels on, and none into any system with finitely many values and no section (*Numbers on Loops*, Section 3, Proposition 11). When one loop of single moves can be carried into another is decided there by the number of contexts and the turns after which each closes (Proposition 10).
- **Reduction mod m.** ℤ → ℤ/m closes the cycle exactly when m divides n.
- **The covering of the circle by the line,** read upwards, is Proposition 4 of *Cycles and Twists*. A placement on the circle lifts exactly when its winding is zero.

This is the map between the two loops asked for in open problem 2 of *Cycles and Twists*. Both are loops with holonomy in a group; reduction mod 2 is a homomorphism of groups; and the Liar's holonomy has finite order while the Condorcet holonomy has infinite order. *(The table and the reduction are proved here; that this answers the open problem is a judgement.)*

## 3. An edge chosen by an adversary

The diagonal of *Walls and Strategy* is a loop of length two. One node is the strategist's strategy b ∈ B; the other is the profile c ∈ C of the other players' strategies. One edge is the strategist's requirement BR = {(c, b) : b is a best reply to c under P}. The other edge is chosen by the opponents: they play a function f from B to C, and may use only functions whose graph lies in an allowed relation A ⊆ B × C. The monodromy of the loop for a given f sends b to the best replies to f(b), and its fixed points are the strategies b that are best replies to f(b).

Two kinds of fixed point must be distinguished:
- b is an **existential** fixed point if b ∈ BR(c) for some c ∈ A(b): the loop closes for some choice of the opponents;
- b is a **universal** fixed point if b ∈ BR(c) for every c ∈ A(b): it closes whatever the opponents choose.

**Proposition 3.** Let every A(b) be non-empty. The opponents have a function f inside A whose monodromy has no fixed point exactly when there is no universal fixed point.

*Proof.* If b is not universal, choose f(b) ∈ A(b) with b ∉ BR(f(b)). Doing this for every b gives a function with no fixed point. If b is universal, b is a fixed point of every f. ∎

The cases:
- **A = B × C, the opponents unrestricted.** The universal fixed points are the dominant strategies, and Proposition 3 is Lemma 2. The programs D_k of the lemma are how the opponents implement f; that every f can be implemented is the single assumption of `lean/Strategy/Diagonal.lean`. In Lawvere's terms this is the point-surjectivity hypothesis.
- **Two players, A = the opponent's best replies under Q.** The existential fixed points are the strategies that belong to a Nash equilibrium. Universal fixed points are Canning's strict Nash strategies, and Proposition 3 is the rational diagonal.

For loops whose edges are functions, existential and universal fixed points coincide, and Proposition 3 adds nothing to Proposition 1. The Liar and the Condorcet cycle are of this kind, or are relations without any adversary: there the question is only whether some section exists. Strategy needs an edge that is a relation chosen against the player. On tight game forms existential fixed points always exist, since every pair of preferences has an equilibrium, and the question of *Walls and Strategy* is whether universal ones must still be missing for some strict preferences. On totally tight forms and games of perfect information they must (Proposition 5′). On some tight forms they never are: under every pair of strict preferences both players have a universal fixed point (Proposition 5″). With three outcomes this happens only with a common veto, an outcome either player can impose (Proposition 5‴).

*Reading.* Aggregation paradoxes fail at the existential level: no consistent global answer exists. The strategic barrier fails at the universal level, where answers may exist but none survives every admissible choice of the others. An adversarial edge is a context that picks its admissible value after seeing the rest of the loop. *(Interpretation.)*

## 4. Relation to the three mechanisms of the switch

*The Switch Between Fixed Point and No Fixed Point* names three mechanisms. In the present frame:
1. **No loop.** On a tree of contexts, partial sections extend one edge at a time, so a compatible model always has a section. This is the loop-free case of Vorob'ev's theorem.
2. **Going around twice.** A holonomy of finite order k closes on the k-fold cover (Proposition 2). The Liar is the case k = 2. Proposition 1(c) says that on finite value sets this is the only kind of contextual loop. Canning's alternating hierarchy has the same two-step shape, but it does not fit Proposition 2 directly, since R is a map on sets of programs, not a group action. *(Analogy.)*
3. **Adding a value.** Proposition 2 assumes a free action. A value fixed by the holonomy restores a section: the truth-value gap is fixed by negation, the centre of the disc by rotation, the uniform lottery by renaming the alternatives.

## 5. One lemma for a point left in place

Three statements of the notes say that something exists exactly when a motion leaves a point in place: Proposition 1 (a) for one loop, the isotropy lemma of *Where the Symmetry Goes*, Section 7, for a symmetry, and Proposition 3 for an adversary. This section derives them from one lemma and says what each adds to it.

**The setting.** Contexts are joined by relations as in Section 1, now with several loops. One context is the *root*, with values Y. Some contexts are *junctions*: the value at the junction j follows from the value at the root by a function t_j, and the root is a junction with t the identity. All other contexts lie on *arcs*, chains of relations from one junction to another, and no two arcs share a context other than a junction. Write M_f for the relations along the arc f composed, from the junction s(f) to the junction e(f).

**Lemma 4.** Global sections with the value y at the root exist exactly when (t_{s(f)}(y), t_{e(f)}(y)) ∈ M_f for every arc f. So they exist for some y exactly when the arcs, carried back to the root, have a common fixed point.

*Proof.* In a section the junctions have the values t_j(y), and the values along an arc are a witness for its relation. Conversely, set the junctions to t_j(y) and choose a witness along each arc. The choices do not interfere, since arcs share only junctions. ∎

**The three cases.**

- *One loop.* One junction, the root, and one arc, the monodromy. This is Proposition 1 (a).
- *A symmetry.* Let a group act on profiles and on outcomes, and look for a neutral rule on the orbit of a profile p. The contexts are the profiles of the orbit. For each profile q choose a renaming c_q that carries p to q; then neutrality gives the value at q from the value at p, and all profiles are junctions. The arcs are all renamings g from q to gq. Carried back to p, such an arc is the renaming c_{gq}⁻¹ g c_q, which leaves p in place, and every renaming that leaves p in place arises. So the lemma says that a neutral rule with the outcome y at p exists exactly when every renaming that leaves p in place leaves y in place. This is the isotropy lemma on one orbit.
- *An adversary.* Every function f the opponents may play gives one loop through the strategist's context, with the monodromy M_f = "b′ is a best reply to f(b)". These loops share only the root. So a section of all of them at once is a strategy that is right whatever the opponents play, the universal fixed point.

*(Checked in Lean, `lean/Loops/CommonPoint.lean`: `junctions`, with one relation for each arc, `loop_case`, `orbit_case`; the admissible outcomes of the isotropy lemma are a restriction on y.)*

**Where the lemma stops.** If two loops share an arc given by a relation and not by a function, each can close without both closing together. Let x be true or false, let the root allow both, and let one loop return only from x true and the other only from x false. Both monodromies leave the root's single value in place, and there is no section. So for scenarios whose loops share more than junctions the motions at the root do not suffice. *(Checked in Lean, `shared_arc`.)*

**What the adversary adds.** Proposition 3 says more than the lemma: if no point is common, the opponents have a *single* function that leaves no point in place. That does not hold for families in general. It holds because the opponents choose their answer to each strategy separately. Call a family of relations on Y *spliced* if, for every choice of a member f_b for each b, some member relates each b to what f_b relates it to.

**Proposition 5.** In a spliced family a common fixed point exists exactly when every member has a fixed point.

*Proof.* If no point is common, choose for each b a member f_b that does not leave b in place. The member that follows f_b at each b leaves no point in place. The other direction is immediate. ∎

The loops with an adversary are spliced, since a function that follows f_b at b takes the allowed value f_b(b) there; this gives Proposition 3. A symmetry is at the other end. Three pairs of points, with a first renaming that exchanges the points in the first and second pair, a second that does so in the first and third, and their product, which does so in the second and third: each leaves two points in place, and no point is common, although the renamings commute. And a spliced family of permutations that contains the identity contains nothing else, since following g at one point that it moves and the identity elsewhere sends two points to one. *(Checked in Lean: `spliced_common`, `adversary_spliced`, `adversary_case`, `klein`, `spliced_perm`.)*

So "for some" against "for every" is not a difference in what a resting point is. Both ask for a common fixed point. The difference is in the family: the renamings are tied together by the group, the answers of an adversary are independent of each other.

**One level up.** Let Y be finite and let each member of the family be a channel, which gives every b a lottery over Y. A family of channels is spliced if any choice of a member for each b is followed, row by row, by one member. In work on robust Markov decision processes this property is called rectangularity, and it describes an adversary that chooses separately in each state (Grand-Clément 2026).

**Proposition 6.** A spliced family of channels on a finite set has a lottery that all members leave in place exactly when there is a non-empty set S of values at which all members have the same row and from which they do not lead out.

*Proof.* Let μ be left in place by all, with μ(b) > 0, and let f and g be members. The member that follows g at b and f elsewhere leaves μ in place as f does. Subtracting the two equations leaves μ(b) times the difference of the rows of g and f at b, so the rows are equal. What b leads to has positive probability under μ, so the set where μ is positive does not lead out of itself. Conversely, on S all members are one channel of S to itself, and a channel on a finite set leaves some lottery in place. ∎ *(Checked in Lean, `splicedK_common`, `agree_common`, except that a finite channel leaves a lottery in place, which is standard.)*

Every single member leaves some lottery in place, so Proposition 5 has no counterpart for lotteries: each member has one, and a common one exists only where the opponents' choice makes no difference. For a finite group of renamings it is the reverse. The average over the group is left in place by all, whatever the renamings do. This is why passing to lotteries repairs a missing symmetric answer and does not repair a missing strategy that is always right.

For the loop with an adversary, let the strategist answer c with a lottery β(c) over best replies to c, so that the member f has the row β(f(b)) at b. If the opponents can answer anything, a lottery left in place by all requires β(c) to be the same for every c (`unrestricted` in Lean), and then every strategy in its support is a best reply to everything, hence dominant. So nothing is gained, in agreement with Theorem 9 of *Loops inside a System*. If the answers are restricted, a common lottery can exist without a universal fixed point: when the opponents have one allowed answer to each strategy in S, the play runs around in S. Such a lottery describes the rounds of a play that turns, not a strategy that is right.

*Reading.* The condition asked for in *Where the Fixed Point Goes*, test 2, can therefore be stated without naming the game: the family is spliced. It is not a kind of amenability. Amenability says when a family tied together by composition has a common lottery; splicing says that the members are not tied together at all. Families between the two, such as opponents who can vary their answers only jointly, are the subject of Section 5a. *(Interpretation; the two propositions are proved.)*

## 5a. Opponents who can vary their answers only jointly

*(Propositions 7, 8, 9 and 11 are proved and checked in Lean, `lean/Loops/JointAnswers.lean`; Corollary 10 is checked there too, with the one cited fact that for odd margins there is one maximal lottery as a hypothesis (`margin_nonpos`, `margin_zero`, `margin_zero_unique`). Propositions 7, 8 and 9 and the corollary are also computed in `scripts/strategy/joint_opponents.py`. The readings are marked.)*

Between a spliced family and one tied together by a group lies a family whose members can be chosen separately in some respects and not in others. The natural case is an opponent who cannot see everything. Divide the strategies into *cells*. The opponents see the cell of the strategy and not the strategy, so a plan of theirs gives one answer to each cell. In general, call a family *spliced over the cells* if, for every choice of a member for each cell, some member follows the chosen one on each cell. With cells of one point this is the spliced family of Section 5. With a single cell it is no condition at all.

**Proposition 7.** Let a family of relations be spliced over the cells. Every member has a fixed point exactly when there is a cell in which every member has a fixed point.

*Proof.* If each cell has a member without a fixed point in it, the member that follows these, cell by cell, has none anywhere. The other direction is immediate. ∎

So the order of "for some" and "for every" can be exchanged as far as the cell and no further: some cell, for every member, some point in the cell. For cells of one point this is Proposition 5. What is lost with larger cells is that the opponents no longer have one plan against everything: each plan may leave some strategy right, and no strategy be right against all plans.

*Permutations.* A family of permutations that is spliced over the cells and contains the identity carries every cell onto itself. *(Lean, `cells_perm`, for the part that no point leaves its cell.)* So the two ends of Section 5 fit together: independence between the cells, and any group inside each. If there is a finite group inside each cell, the uniform lottery on a cell is left in place by all.

**Proposition 8.** Let a family of channels on a finite set be spliced over the cells. A lottery is left in place by all members exactly when it is left in place by one, and what flows out of each cell under it is the same for all members.

*Proof.* Let μ be left in place by all. The member that follows g on the cell s and f elsewhere leaves μ in place as f does. Subtracting leaves the flow out of s under g minus that under f, which is therefore zero. Conversely, the flows out of the cells add up to the whole. ∎

For cells of one point this is Proposition 6: all members have the same row. With larger cells the rows may differ, as long as the lottery inside the cell evens the difference out. So a lottery repairs exactly what it hides, the differences inside a cell.

**What a lottery guarantees.** Let the strategy b against the answer c be worth u(b, c). The strategist draws from a lottery β, and the opponents know β and see the cell of the draw.

**Proposition 9.** The best mean that a lottery can guarantee is the best, over the cells, of what a lottery inside that cell can guarantee against opponents who see nothing.

*Proof.* Inside one cell the opponents have only one answer, so the guarantee of a lottery there is kept. Conversely, let no lottery inside a cell guarantee t. Given β, in every cell of positive probability some answer keeps the part of β in it below t. The plan of these answers keeps the whole below t. ∎

So the guarantee runs from the best pure one (cells of one point: the largest, over b, of the least u(b, c)) up to the value of the game (one cell). Mixing between cells gains nothing, and mixing inside a cell gains what the game restricted to its rows gains. The distinction is known in work on robust Markov decision processes: if the adversary chooses for each state and action separately, a policy need not randomise, and if it chooses for each state and not for each action, all optimal policies may randomise (Wiesemann, Kuhn and Rustem 2013, as reported in later work). Proposition 9 is the same distinction for one decision and any cells, and is elementary.

**To be right, hiding does not help.** Take for u the negative of the regret, the loss against the best reply to c. A lottery with zero mean regret against every fixed answer has in its support only strategies that are best replies to everything. *(Lean, `right_is_dominant`.)* So Theorem 9 of *Loops inside a System* holds for every division into cells: "right whatever the others do" is not repaired by a lottery, however little the others see. What a lottery improves is how wrong one is at worst.

**Maximal lotteries.** Let the strategies be alternatives, let u(b, c) be the majority margin of b over c, and let a challenger propose c after a lottery has been drawn, seeing its cell. A lottery is maximal if no alternative beats it on average.

**Corollary 10.** The guaranteed margin is at most zero. It is zero exactly when some maximal lottery has its support in one cell. If all margins are odd, this means that the support of *the* maximal lottery lies in one cell.

*Proof.* By Proposition 9 a guarantee t is kept by a lottery β inside one cell against every fixed alternative, hence on average against β itself. Margins change sign when the two sides are exchanged, so β against itself has the margin zero, and t ≤ 0. By Proposition 9 with t = 0, zero is guaranteed exactly when a lottery inside a cell is beaten by no alternative on average. With odd margins the maximal lottery is unique (Laffond, Laslier and Le Breton 1997). ∎

| Condorcet electorate (abc, bca, cab, one third each): the challenger sees | guaranteed margin |
|---|---|
| the alternative drawn | −1/3 |
| whether it is c or not | −1/9 |
| nothing | 0 |

In the first row every result is beaten by two thirds to one third. In the second the best lottery is 2/3 on a and 1/3 on b. *(With margins as shares of the electorate; computed, and simple to check by hand.)*

*Reading.* Between "a Condorcet winner exists" and "a maximal lottery always exists" lies a scale, and what moves along it is what can be told about the draw. The peace that a maximal lottery makes with majorities is a peace before the draw. It holds afterwards only as long as nobody can tell apart the alternatives in its support. For a decision that is announced, the cells are points, and the cycle is back. This is the difference between ex ante and ex post, with the steps between.

**Any family.** For a family with no assumption on how its members are tied together there is still an exact condition. Let someone bet on the next value: with the stake h against the member f, the bettor gains, from the value b, the mean of h after f minus h(b). Bets against several members can be added.

**Proposition 11.** For any family of channels on a finite set, either there is a lottery that all members leave in place, or there is a finite combination of bets with a positive gain at every value; never both.

*Proof.* Under a lottery left in place every bet has mean gain zero, so no combination can win everywhere. If no combination wins everywhere, the linear space of the gains misses the open set of positive functions, and a hyperplane separates them. Its coefficients can be taken non-negative with sum one, and they are a lottery under which every bet has mean zero. ∎ *(Lean, `no_common_iff`. The argument is the standard one, as for the absence of arbitrage, and for one group it is a known criterion for amenability †. For infinite sets it holds with lotteries that add up over finitely many pieces;* Where the Fixed Point Goes, *Section 5b.)*

So this is the condition that covers both ends. For a group, adding the bets over the group shows that none wins everywhere; for an adversary with independent answers the bets win unless play can stay in a set of values where the choice of the opponents makes no difference (Proposition 6). It does not name the game, and it answers test 2 of *Where the Fixed Point Goes* for lotteries on finite sets.

**What is not covered.** Opponents whose answers depend on the lottery itself, as rational ones do. There a lottery can help by steering (*Loops inside a System*, Sections 10 and 10a, with an exact criterion for two players), which is not hiding: in the example there the opponent sees nothing of the draw, and what matters is that it wants to answer differently. Nor do the cells here depend on the strategist's choice of what to show.

## 5b. Members named by the lottery: the diagonal of a family

*(Section 5a ended with what it does not cover: opponents whose answers depend on the lottery itself. The maximal lottery is of this kind, a lottery left in place by the channel that it names itself (*The Maximal Lottery as a Model of a Loop*, Section 6), and so is every equilibrium. This section puts that case into the frame. Proposition 12 is Proposition 5 on another set together with the theorems of Brouwer and Kakutani; Proposition 13 is proved here; the facts on games are standard. Computed, `scripts/contextuality/named_member.py`. In Lean, `lean/Loops/NamedMember.lean`, except Proposition 12 (c). The table and the readings are marked.)*

**The setting.** Let a family of maps F_q of the lotteries on a finite set be given, one for each q in a set Q; a channel is the case in which F_q respects mixtures. A *naming* gives every lottery μ a member ν(μ) of Q, and with it the map μ ↦ F_{ν(μ)}(μ): at each lottery the member acts that the lottery names. A lottery is *at rest under ν* if this map leaves it in place. Where Q is the set of lotteries itself, the naming that gives every lottery itself is the *diagonal*, and the map is μ ↦ F_μ(μ).

So there are three things a member can be chosen by: by nothing, by the value drawn (Section 5), or by the lottery. Section 5a lies between the first two.

**Proposition 12.**
(a) A lottery is at rest under every naming exactly when every member of the family leaves it in place.
(b) If no lottery is left in place by all members, some naming has no lottery at rest.
(c) Let Q be a compact convex set and let F_q(μ) depend continuously on q and μ together. Then every naming that is continuous has a lottery at rest. So a naming as in (b) has a jump. If the jump is filled, so that a naming gives every lottery a closed convex set of members, with a closed graph, some lottery is at rest under a member of the set it names.

*Proof.* (a) Take the namings that are constant for one direction; the other is immediate. (b) The maps that belong to the namings are a spliced family on the set of lotteries, since a naming may be chosen at every lottery separately. By Proposition 5 they have a common fixed point exactly when each has a fixed point, and by (a) a common one is a lottery left in place by all members. (c) The map of a continuous naming is a continuous map of a simplex to itself (Brouwer). For the filled naming, the lotteries F_q(μ) with q in the set named by μ form a set to which Kakutani's theorem applies when it is convex, as it is when F_q(μ) respects mixtures in q. In general take for every ε a continuous naming whose value at μ is a mixture of members named by lotteries within ε of μ, by finitely many lotteries and weights that fade with the distance. Each has a lottery at rest. As ε goes to 0, a subsequence of these lotteries and of the members they name converges, to μ and q; since the graph is closed and the sets named are convex, q is named by μ, and F_q(μ) = μ by continuity. ∎ *((a) and (b) are checked in Lean for maps on any set, `lean/Loops/NamedMember.lean`, `rest_all`, `rest_common`, `rest_none`; (c) in `lean/Loops/FilledNaming.lean`, `continuous_naming` and `filled_naming`, with Kakutani's theorem for the simplex as a case, `kakutani`.)*

*Where this stands in the table of* Where the Fixed Point Goes, *Section 3.* A family without a common fixed point is its fourth row, and the way out named there is to restrict the family. Naming is another way out: the family is kept, and the point says which member is to act on it. Then the fourth row has become the third. One map is left, and what can fail is that it jumps, which is repaired by filling the jump. So the existence of an equilibrium is in the third row, with Kakutani's theorem behind it, as that table already has it for mixed strategies, and "right whatever the others do" is in the fourth. *(Reading of (b) and (c).)*

**The rows as one definition.** A row is given by what the member may be chosen by, and by whether the point has to stay for every choice or for one.

| | the member is chosen by | the point stays for | existence |
|---|---|---|---|
| a loop | nothing; there is one member | it | Proposition 1 |
| renamings | nothing | every member | the average over a finite group, for lotteries |
| an adversary who sees the result | the value | every choice | exactly when every member has a fixed point (Proposition 5) |
| an adversary who sees a cell | the cell | every choice | Propositions 7 and 8 |
| being right against an opponent who knows the lottery | the lottery | every naming | as for an adversary who sees nothing: only for strategies that are best against everything (Section 5a) |
| a rest against oneself: the maximal lottery | the lottery | the diagonal | Brouwer or Kakutani |
| an equilibrium of two sides | the lottery | the naming "the other side's best reply" | Kakutani (Nash 1950 †) |

In *Loops inside a System* the choice by the value is the diagonal lemma, with the opponents' programs reading the strategist's program. The diagonal here is of another kind: the member is not chosen against the point. It is the point's own.

*(The table is a way of ordering statements that are each proved or cited where named.)*

**The three cases for one family.** Take the candidates of an electorate as values, and for every candidate w the channel K_w: the challenger w comes, a voter is drawn, and the holder gives way if that voter prefers w. For a lottery q on the candidates, the mixture of the K_w with the weights q is the channel G_q of *The Maximal Lottery as a Model of a Loop*. Let K̂_w be the same with the majority in place of the drawn voter, the holder staying at a tie.

**Proposition 13.**
(a) A lottery is left in place by every K_w exactly when it is a sure candidate who is first on every ballot.
(b) A lottery is left in place by every K̂_w exactly when its support consists of candidates whom nobody beats.
(c) A lottery is at rest on the diagonal exactly when it is a maximal lottery of the candidates in its support: of the margins for K, of the signs of the margins for K̂.
(d) For the cycle abc, bca, cab the naming "a, unless the lottery is a for sure, and then b" has no lottery at rest under K.

*Proof.* (a) Under K_w weight arrives at w from every holder x in the support for whom some voter prefers w, and nothing arrives at the others. So μ stays exactly when no voter prefers w to any x in the support other than w. For every w this says that every candidate of the support is first on every ballot, and there is at most one such. (b) The same with "w beats x": no candidate beats a member of the support. (c) is Proposition 1 of that note, and the same computation with signs. (d) In this electorate every candidate is preferred to every other by some voter, so K_w leaves only the sure w in place. ∎ *(Computed, parts 1 and 2: 400 random profiles of three and four candidates for (a) to (c), with lotteries left in place found by a linear programme; a grid of 325 lotteries for (d). Lean, `lean/Loops/NamedMember.lean`: (a) as `prop13a`, in margins, with `margin_one_iff` for "first on every ballot"; (b) as `prop13b`; (c) for the signs as `prop13c`, for K as `prop1_support` in `lean/Loops/LotteryChannel.lean`; (d) as `prop13d`.)*

So the three objects of voting theory that answer "who should win" lie on one scale of this family. For every challenger, with one voter deciding: the unanimous winner. For every challenger, with the majority deciding: the candidates whom nobody beats, which is the Condorcet winner where no margin is zero. For the challenger drawn from the lottery itself: the maximal lottery, which exists always. With (b) of Proposition 12: where every candidate is beaten by some other, some way of sending challengers leaves nothing at rest, and every such way jumps.

**Right, floor and rest.** In a game, with the worth u(b, c) of the strategy b against the answer c, and an opponent who knows the lottery and sees nothing of the draw, three things can be asked of a lottery, and they differ in two respects: whether every member is asked or the one named, and whether an equation is asked or a bound.

| | members | asks | exists |
|---|---|---|---|
| right | every answer | an equation: no regret | only if some strategy is best against everything (Section 5a) |
| floor | every answer | a bound: at least t | always, for t up to the value of the strategist's own game (a linear programme) |
| rest | the answer the lottery names | an equation: no regret | always, with lotteries on both sides (Kakutani) |

Where the two sides' payoffs are opposed, the lotteries at rest are those that secure the floor at its highest (the minimax theorem †). The maximal lottery is this case: it is at rest on the diagonal, and it is the lottery that no challenger beats on average, a bound for every member (Corollary 10). Outside opposed payoffs the two part. In the game with rows T, B and columns L, R in which the row side gets 1 at (T, L) and (B, R) and nothing otherwise, and the column side gets 1 at (T, R), 3 at (B, L) and nothing otherwise, the row side at rest plays T with chance 3/4 and has the mean 1/2; this lottery secures only 1/4, and the floor 1/2 is secured by the chance 1/2, which is not at rest (after Aumann and Maschler 1972 †; computed, part 3).

*Reading.* The table says which of the three a statement can lean on. "Right" does not exist where interests differ. "Rest" exists and promises nothing: it is an equation against the one member that the lottery names, and says nothing about any other. "Floor" exists and holds against every member, and it is the only one of the three that is both. A floor needs no resting point and no assumption on what the others do; a resting point gives a floor only where payoffs are opposed. This is the place in the frame of what the overview says of the two fair lotteries: the argument rests on what each side secures and not on where strategic play settles. *(Interpretation.)*

**Where the diagonal does not fit.** In two places. First, the map μ ↦ μ G_μ is not a channel: it is of second degree in μ, a channel from pairs of candidates applied to two independent draws from μ. So it is not a member of the family spliced by values, and Propositions 5 to 8, which are about channels, say nothing of it; it is a member only of the family spliced over lotteries, in Proposition 12. Second, every sure candidate is at rest on the diagonal of G, so that Brouwer's theorem gives nothing there; what singles out the maximal lottery among the lotteries at rest is the bound of the last table, not an equation. For the channel that answers best, in place of the one that answers with a drawn voter, the sure candidates are at rest only when unbeaten, the map jumps, and Kakutani's theorem is needed. *(Proved in the notes named; the placement is a reading.)*

## 5c. What each side sees: floors, sections and contextuality in one game

*(Propositions 14 to 16 are proved here and checked in Lean, `lean/Loops/WhatEachSideSees.lean`; computed, `scripts/contextuality/what_each_side_sees.py`. The table and the reading are marked.)*

Section 5a divides what the first side chooses into cells that the other side sees. Divide the other side's choices as well. The first side chooses b and gets u(b, c). It sees the cell of c before it draws b, and the other side sees the cell of the draw before it settles on c inside the cell it has shown.

**Proposition 14.** What the first side can secure is the least, over the cells of c, of the largest, over the cells of b, of the value of the game played between the two cells with nothing seen.

*Proof.* For a fixed cell of c this is Proposition 9. The other side shows the cell that is worst. ∎

So seeing more never hurts the side that sees. The cases differ in u and in the two divisions *(a way of ordering statements proved where named)*:

| | b | c | the first side sees | the other sees | secured |
|---|---|---|---|---|---|
| a floor | strategies | answers | nothing | nothing | the value of the game |
| a strategy right against everything | strategies, u = 1 if best against c | answers | nothing | b | 1 only if some strategy is dominant |
| a section | assignments, u = 1 if admissible in c | contexts | nothing | b | 1 exactly if there is a section |
| local consistency | the same | contexts | c | either | 1 exactly if every context can be satisfied |
| contextuality of a model | assignments | guesses, see below | nothing | nothing | the noncontextual fraction |

The rational opponent of *Loops inside a System*, Section 10, is outside this table. There the lottery decides which answers are allowed, as in Section 5b, and what it does is steer and not hide.

**Contextuality is a floor.** Let a model e give the chances e_C(s) of the values s in the context C. The first side draws an assignment. The other names a context and values in it, without seeing the draw, and is paid 1/e_C(s) if the assignment shows them: a bet at the fair odds of the model. If the first side saw the context it could draw from e_C, and every bet would return exactly 1 on average.

**Proposition 15.** Without seeing the context the first side can hold every bet to 1/λ on average exactly when the model has a noncontextual part of weight λ. So the least it can hold them to is 1 over the noncontextual fraction, and nothing if that is zero.

*Proof.* A weighting ν of the assignments with weight λ that lies below e is λ times a lottery μ with μ(C shows s) ≤ e_C(s)/λ, which says that the bet on s in C returns at most 1/λ. ∎ *(This is the linear programme that defines the fraction, read as a game. The reading was not found in one search.)*

**How much has to be told.** By Proposition 14 a division of the contexts repairs a scenario when each cell taken alone is without obstruction. For a loop two cells are enough, however they are chosen, since every proper part of a loop is made of lines, and a model on a line comes from one lottery (`LoopModels.line_law`). So one bit about the question removes every contextuality of a loop, where telling the turns apart costs log k. For the electorates the same holds beyond loops, and also where no cover helps:

**Proposition 16.** For m ≥ 3 alternatives and any number of voters there are m − 1 rules that elect every Condorcet winner, such that every join of two electorates is consistent under at least one of them.

*Proof.* Let z be the last alternative. A profile without a Condorcet winner has an alternative that z does not beat; let t be the first such one, in a fixed order, and let rule i elect the alternative i places after t, counted around the m − 1 alternatives other than z. Take electorates p and q. If both have a Condorcet winner, the same one, it wins the union. If only one has, the rules elect m − 1 ≥ 2 different alternatives at the other, so under some rule the two winners differ and nothing is asked. If neither has and t differs, the winners differ under every rule. If t is the same, z does not beat it in the union either, and still beats those before it. So the union has the same t, or a Condorcet winner other than z, which is what some rule elects at p and q. ∎

For three alternatives this is two rules, "a unless c beats a, then b" and the other way round, for profiles without a Condorcet winner. One rule is not enough from eight voters on. From nine on there is no model and no cover with a section (*Consistency as an Extension Problem*, Section 3d; *Covers and Division*, Section 4), and one bit about the join is still enough. What is lost is that a profile no longer has one winner: it depends on which join is being asked about. Whether m − 1 is the least number for four or more alternatives, and whether participation can be had as well, is not examined.

*Reading.* Contextuality is a lack of information on the side of the one who answers: a floor that falls short because the question is not seen. A cover tells apart copies of the variables and needs models to exist; telling the question apart needs only that each question can be answered. It is also the cheap way out and gives up the most, since answers that depend on who asks are what consistency was to exclude. For the alignment argument the two directions are opposite in kind. What a side secures against others who see its choice is a floor in the sense of the overview. What it can show when it sees the question is worth nothing to those who want one whole. *(Interpretation.)*

## 6. Open questions

The frame is continued in *Loops inside a System*, which places the loop inside a system of programs: a section exists exactly when some system can go around the loop on its own diagonal, and Proposition 3 becomes the diagonal lemma with the opponents' edge inside an allowed relation.

1. *Set-valued holonomy.* *(A first answer for values on a line is in* More than Loops, *Section 8d: a set of steps down is given by its end, the ends are combined by sum and by the larger, the invariant is the largest mean round a chain, and for "above" in full it is zero with one further bit. A cohomology is not claimed.)* Ghrist and Cooperband treat visual paradoxes as torsors with a holonomy element. The Condorcet cycle on the line has a holonomy *set*, a cone in an ordered group. Is there a cohomology with coefficients in pairs (G, cone) whose class vanishes exactly when e ∈ H?
2. *Beyond single loops.* The contexts of Arrow's scenario are triples, and their nerve is not a single loop. Atserias and Kolaitis reduce cyclic hypergraphs to modular counting around cycles. Do the levels of *Four Levels* reduce to the loops of Proposition 1 in the same way? For arrangements in which every variable lies in two contexts and every context asks for a sum, *More than Loops* gives the condition, a total that has to vanish, and shows that these do not all reduce to loops.
3. *Universal fixed points on tight forms.* This is open problem 1 of *Walls and Strategy*, stated as a fixed-point question: in which tight forms does every pair of strict preferences give each player a strategy that is a fixed point for every admissible reply of the opponent? For three outcomes the answer is exact (*A tight form without a rational diagonal*, Section 5); for four or more it is open.
4. *Formal check.* Done: Propositions 1 to 3 are checked in `lean/Loops/LoopsOfRelations.lean`, Lemma 4 and Propositions 5 and 6 in `lean/Loops/CommonPoint.lean`, as far as said in Section 5, and Propositions 7, 8, 9 and 11 in `lean/Loops/JointAnswers.lean`. The formal version puts all variables in one value type and takes each V_i as a subset of it. Proposition 2 is stated in two parts: a section exists exactly when the identity lies in the holonomy set, and, for single moves, the loop run k times has a section exactly when the order of the holonomy divides k. Proposition 3 with A = B × C is the diagonal lemma of `lean/Strategy/Diagonal.lean`.

## References

- Abramsky, S. and Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics* 13, 113036.
- Atserias, A. and Kolaitis, P. G. (2020). Consistency, acyclicity, and positive semirings. arXiv:2009.09488.
- Aumann, R. J. and Maschler, M. (1972). Some thoughts on the minimax principle. *Management Science* 18, P-54–P-63. †
- Canning, D. (1992). Rationality, computability, and Nash equilibrium. *Econometrica* 60, 877–888.
- Ghrist, R. and Cooperband, Z. (2025). Obstructions to reality: torsors and visual paradox. arXiv:2507.01226.
- Grand-Clément, J. (2026). Robust Markov decision processes: an introduction using convex optimization and game theory. arXiv:2611.06672. [The definition of rectangularity.]
- Laffond, G., Laslier, J.-F. and Le Breton, M. (1997). A theorem on symmetric two-player zero-sum games. *Journal of Economic Theory* 72, 426–431.
- Lawvere, F. W. (1969). Diagonal arguments and Cartesian closed categories. *Lecture Notes in Mathematics* 92, 134–145.
- Nash, J. F. (1950). Equilibrium points in n-person games. *Proceedings of the National Academy of Sciences* 36, 48–49. †
- Vorob'ev, N. N. (1962). Consistent families of measures and their extensions. *Theory of Probability and Its Applications* 7, 147–163.
- Wiesemann, W., Kuhn, D. and Rustem, B. (2013). Robust Markov decision processes. *Mathematics of Operations Research* 38, 153–183. *(Not read; cited from extracts of later work.)*
- *Cycles and Twists*; *Walls and Strategy*; *Four Levels of Obstruction in Social Choice* (drafts, this repository); *The Switch Between Fixed Point and No Fixed Point* (working note, this repository).
