# More than Loops

*Working note for key question K5 of the roadmap. A loop of contexts has a monodromy, and its sections are the fixed points. Beyond three alternatives the rankings form a sphere and not a circle, and this note asks what takes the place of the monodromy there. The answer: variables move from points to lines, contexts from lines to faces, and the monodromy becomes a total over all faces. What was proved for loops about the loss and the turns carries over; what does not is said in Sections 4 to 6. Where a variable lies in three or more contexts, as a comparison does from five alternatives on, the one total becomes several, the least number of contexts to give up can exceed one, and a fault can have a place (Section 8a). The scenario of Arrow's theorem is an arrangement of this wider kind but not one of sums, and for sums the voters can be treated alike (Section 8b). The degree of a voter is itself a total, that of the arrangement which asks for a place of the result on the line over the circle of rankings (Section 8c). Where the contexts state bounds, as the majority cycle does, the tests are the totals in which no context is counted backwards, and the obstruction of "above" in full has no size (Section 8d). Where the values have to be whole numbers the one-sided totals are rounded, which brings a remainder back in; Arrow's scenario needs both (Section 8e). The tie that answers a majority cycle and the ties at which equality of voters is suspended are of two kinds, and a rule that keeps both equalities may not turn the first into the second (Section 8f). Propositions are proved here unless marked; the steps named are checked in Lean, `lean/Loops/MoreThanLoops.lean` and for Section 1a `lean/Loops/TwoLoops.lean`, and computed in `scripts/contextuality/more_than_loops.py` and, for Section 8a, `scripts/contextuality/three_contexts.py`. The scenarios themselves are known in quantum foundations as arrangements in which every observable lies in two contexts (Arkhipov 2012; Okay and others 2017), and readings are marked.*

## 1. On a sphere, values at points show nothing

The first attempt is to keep the loop's construction. Put a variable at every corner of a surface, a context on every line, and let the contexts be one-to-one steps. On a loop the steps need not close. On a surface ask that they close around every face, since otherwise the paradox is already in the loop around that face.

**Proposition 1.** On a sphere, steps that close around every face have a section through every value at every corner.

*Proof.* Every closed path on a sphere is made of boundaries of faces, so the steps close around every closed path. Carry a value from one corner to all others; the result does not depend on the path. ∎ *(Lean, `steps_close`, from the step on: what closes around every closed path has a section.)*

So a sphere has no monodromy in the old sense. On other surfaces there is one, for the ways around that no faces fill, and then the paradox is again one of loops, though of more than one (Section 1a). What is new in dimension two has to sit elsewhere.

## 1a. Two ways around: the torus

On a torus the steps can close around every face and still fail to close around the two ways that no faces fill. Carried back to one corner, the root, these are two monodromies m and n on its values. That the steps close around the faces says that m and n commute. A section is a value that both leave in place. Let the steps be one-to-one and the values finitely many.

**Proposition 1a.** (a) Each of two commuting loops can have a section while they have none in common.

(b) The turns that close form a lattice and not a pair of numbers. Going i times around the one and j times around the other returns at a value x exactly for the pairs (i, j) of a subgroup of the pairs of whole numbers. The subgroup is the same along the orbit of x, and its index is the number of values in the orbit. On a cover of the torus there is a section exactly when the closed ways of the cover lie in the subgroup of some value.

(c) The subgroup is not determined by what each loop does alone.

*Proof.* (a) Four values; m exchanges the first two and n the last two. (b) The two monodromies generate a commutative group that acts on the values. What leaves x in place leaves m(x) and n(x) in place, because the group is commutative, and the index is the size of the orbit. A section on a cover is a value left in place by all closed ways of the cover. (c) Two values, with both loops the exchange: the subgroup is "i + j even", of index 2. Four values, the pairs of two bits, with m exchanging the first bit and n the second: the subgroup is "i and j even", of index 4. In both, each loop alone closes after two turns and not after one. ∎ *(Lean, `lean/Loops/TwoLoops.lean`: `apart`, `stab_orbit`, `swap_pair`, `two_swaps`. The statement on covers is standard.)*

So two loops say more than each alone, in two ways. A common section can fail where each loop has one. And where neither has one, the price of telling the turns apart, the logarithm of the number of values in the orbit (*Numbers on Loops*, Proposition 3), is log 2 in the first example of (c) and log 4 in the second, though the single loops are the same. In the first, going around both at once returns.

**Inside a system.** In *Loops inside a System* a program b realises a loop with monodromy m if on every program a it returns m of what a returns on itself, and what b returns on itself is then a section.

**Proposition 1b.** (a) A program that realises both loops returns on itself a common section. So two loops have a common section exactly when some system has one program for both.

(b) Let b realise m and c realise n in one system, with m and n commuting. Then what b returns on c is again a section of n. If the loops have no common section, it is another one than what c returns on itself.

*Proof.* (a) As for one loop. (b) Let y be what c returns on itself, so n(y) = y. Then b returns m(y) on c, and n(m(y)) = m(n(y)) = m(y). If m(y) = y, the value y is common. ∎ *(Lean, `common`, `cross_section`, `cross_ne`.)*

So in a system with a program for each loop and none for both, each program is right about itself, and its account of the other is a section of the other's loop that the other does not hold. The first loop runs on the sections of the second and does not rest there. A torus without section is in this sense a loop whose values are the sections of another loop. *(The last two sentences are a reading.)*

**Loops that do not commute.** If the steps do not close around a face, the way around the face is a loop of its own: by m, by n, back by m, back by n. Whether it has a section does not follow from the sections of m and n. Take three values, let m exchange the first two and n the last two. Each leaves one value in place. The way around the face leaves none in place and returns after three turns. So two loops with sections have between them a turn of three, as the majority cycle has. *(Lean, `face_turn`.)* This is the smallest case of the open point of *Agreement between Views*, Section 3, on loops that do not commute.

## 2. One dimension up

In the Liar the variables are the corners of a polygon and the contexts its sides, and every variable lies in exactly two contexts. Move both up by one: **the variables are the lines of a closed surface, the contexts its faces**, and again every variable lies in exactly two contexts. Let the variables have values in a commutative group A, and let each face v ask that the values on its lines, counted with the orientation, add up to a given c_v. For a loop this says x_{i+1} − x_i = c_i, the loops with steps in a group of *Loops of Relations*, Section 2.

**Proposition 2.** Let finitely many contexts be connected by shared variables, each variable lying in two of them, once with + and once with −. All contexts can be satisfied exactly when the total Σ c_v is zero. All but any one can always be satisfied.

*Proof.* Each variable counts once with + and once with −, so the sums of any assignment have the total zero. Conversely, changing one variable by a moves the amount a from one of its contexts to the other, and by connection from any context to any other. Move all that is asked for into one context. There it is c_o − Σ c_v, which is c_o exactly when the total is zero. ∎ *(Lean, `sum_total`, `move`, `all_but_one`, `solvable_iff`.)*

So the total is what the monodromy becomes. Three remarks.

- *It is seen by sweeping.* Let a growing patch of faces start at nothing and end at the whole sphere. The total over the patch is told by the variables on its rim. At the end the rim has shrunk to nothing and should tell zero, but it tells the total. On a loop the patch is a path and its rim the two ends. A sphere swept in this way is a loop whose points are loops. *(Elementary; the last sentence is a reading.)*
- *The shape does not matter for sections.* The proposition holds for any connected arrangement: loop, sphere, torus, or a graph that is drawn on no particular surface, with contexts as points and variables as lines. A loop is the case in which every context has two variables.
- *The order is gone.* Around a loop the steps come in an order, and their group need not be commutative. The lines of a face and the faces of a sphere come in no order, so only a commutative group can be used. This is the known fact that loops in a space form a group that may be non-commutative and spheres in it one that never is.

On a surface with only one side no choice of signs gives every line a + and a −. A line can then be counted twice with the same sign, and the total counts only up to doubles. For A = ℤ/2, signs do not matter, and there is no difference.

**The smallest case.** Four contexts, the faces of a tetrahedron, with six variables on its edges, each true or false. Three faces ask for an even number of "true", the fourth for an odd number. Any three can be satisfied and all four cannot. It is the Liar of the sphere.

## 3. What carries over: the loss and the turns

**Proposition 3.** Let A be finite, let the arrangement have n contexts and no section, and let it stay connected when any one context is taken out. With the uniform lottery on the allowed values in each context, the loss is log (n/(n − 1)) per context, also in the context that loses most.

*Proof.* Every assignment misses a context, which gives "at least" (*Numbers on Loops*, Section 1, Proposition 1). For "at most", draw a context at random and then, uniformly, an assignment that satisfies all others. It shows in every other context C the uniform lottery: the assignments form a coset of those with all sums zero, and every choice of values in C with sum zero extends to such an assignment, by Proposition 2 for the arrangement without C. So every context is shown correctly with probability (n − 1)/n. ∎ *(Proved here; checked in Lean for n ≥ 2 contexts, `arrangement_loss` in `lean/Loops/ArrangementLoss.lean`, with the extension of a choice in one context as `extend`. That the whole arrangement is connected is assumed there too; for n ≥ 3 it follows from the other condition, for n = 2 it does not. Computed for the tetrahedron, the cube, the octahedron and the magic square.)*

The cube and the magic square, a sphere and a torus with six contexts each, lose the same. The loss counts contexts and does not see the shape.

**Proposition 4.** Take j copies of every context and connect them in any way that lies over the old arrangement and leaves the copies in one piece. All can be satisfied exactly when j times the total is zero. *(Lean, `cover_iff`, which has the connectedness as a hypothesis. It is needed: j separate copies of the arrangement can be satisfied only when the total itself is zero.)*

So an arrangement closes after j "turns" exactly when the order of its total divides j, as for loops, and the price of telling the turns apart is log of this order. There is one difference in the picture. A sphere has no covers that are everywhere like itself. The copies of a sphere are joined like the sheets over a branch point: they wind around a corner. Since no variable sits at a corner, this does no harm. *(Elementary.)*

**The line.** With whole numbers a total that is not zero closes after no number of turns. The lotteries that add up over finitely many pieces do here what they do for the line (*Where the Fixed Point Goes*, Section 5b), since whole-number assignments again form a commutative group †.

## 4. What does not carry over: the bound for every model

For loops the loss is at most log (n/(n − 1)) for every model, because a loop with one context taken out is a line, and on a line everything fits (*Numbers on Loops*, Section 1). A sphere with one face taken out is a disc, and discs still contain loops.

*Example.* On the tetrahedron let the three edges of one face be certain to have the value 0. The other three faces then each have two open variables and form a Liar of three sentences. The loss per context is 3/4 · log (3/2) = 0.304, more than log (4/3) = 0.288. *(Computed, and immediate from the loss of the loop.)*

So a paradox on the sphere can be worse than the sphere's own, when it hides a shorter loop.

## 5. Loops go into spheres and not back

Translations are those of *Numbers on Loops*, Section 3. A variable may also be a constant that reads nothing. For loops of one-to-one steps this changes nothing, since a constant at one place gives constants around the loop, and they are a section.

**Proposition 5.** Let S be an arrangement as in Proposition 3, and T one with n′ contexts and without section, of any shape. If S translates into T, then n ≤ n′.

*Proof.* The largest loss over all weights of the contexts does not rise under a translation. For S it is log (n/(n − 1)) by Proposition 3, and for T it is at least log (n′/(n′ − 1)). ∎ A second proof needs no losses, and of S only that it is connected. For every context C of S some assignment misses C alone. Carried to T it misses some context, and the variables of this one read variables of a context that was missed, which is C. So every context of S is read by some context of T. *(Lean, `reads_every_context` and `prop5` in `lean/Loops/ArrangementTranslations.lean`, by the second proof.)*

**Proposition 6.** (a) Let T be an arrangement with the total c′, in which some closed path of contexts, none repeated, has at least n members. A loop of n contexts with steps in a group and the total c translates into T whenever a homomorphism sends c to c′. (b) If every context of S asks for a sum of three or more variables, S translates into no loop of one-to-one steps without section.

*Proof.* (a) Off the path choose constants. By Proposition 2, with the path taken as one context, they can be chosen so that all contexts off the path are satisfied, and what is left to the contexts of the path then has the total c′. Along the path let the variables read those of the loop, some of them twice if the path is longer, through the homomorphism, and add constants to make the single steps agree. (b) Let two neighbouring variables of the loop read different variables of S. These lie in a context with a third, so they take all pairs of values. The step between the two is a function of the first and has an inverse, so both are constant, and then all are, which is a section. If no two neighbours read different variables, all read one, and any value of it gives a section. ∎ *(Lean, `prop6a` and `prop6b` in `lean/Loops/ArrangementTranslations.lean`. There (b) is shorter and wider: T may be any system without section whose contexts have at most two variables. Give every variable of S one value a. In each context a third variable can take up what the sum asks for, and the two that are read keep the value a; so the assignment of T that comes from a alone satisfies every context.)*

*(Computed for the tetrahedron by trying all maps: the Liars of three and four sentences go into it, that of five does not, and it goes into no Liar with three to six.)*

So the Liar of the sphere is not a loop in disguise. In the order of translations, where what comes first is harder to satisfy, it stands below the loops: each of its contexts asks for less, one condition on three variables instead of two. For the tetrahedron the two conditions, as many contexts and a total that can be sent on, decide for loops. In general the length of the paths through T matters as well.

## 6. Where the shape matters: amplitudes

For sections, the loss and the turns the shape is invisible. It is visible in what quantum measurements can do. Let the values be ±1 and ask for operators in place of values, such that those in one context commute and multiply to the sign asked for.

**Theorem (Arkhipov 2012).** For a connected arrangement in which every variable lies in exactly two contexts, with total −1, such operators exist exactly when the graph with contexts as points and variables as lines cannot be drawn in the plane without crossings. *(Cited.)*

A graph drawn in the plane is one drawn on the sphere. So the Liar of the sphere, and every loop, has no such operators, and the magic square of Mermin and Peres, which is drawn on a torus, has them. Okay and Raussendorf (2020) give the reason in a form that covers more: a paradox of this kind needs a space in which some loop cannot be contracted. Going round a sphere the operators can be rearranged until they cancel, as numbers do, and on a torus they cannot.

So the two kinds of going around meet here. The total, which is of dimension two, makes the paradox. A loop that cannot be filled, which is of dimension one, lets amplitudes resolve it. On a sphere only the first is there. *(A reading of the two theorems.)* This is for operators that work in every state. With a particular state amplitudes can go beyond distributions on loops as well, from four contexts on, and what they can do on the sphere's Liar with a particular state is not looked at here.

## 7. In voting

**Comparisons and triples.** Four alternatives are the corners of a tetrahedron, their six comparisons its edges, their four triples its faces. Let m_ab be the margin of a over b, with m_ba = −m_ab. The *circulation* of a triple is c_abd = m_ab + m_bd + m_da. It is zero when the margins are differences of utilities, and at a Condorcet cycle all three terms have one sign.

**Proposition 7.** Let a number c_abd be claimed for every triple, changing its sign with the orientation. There are margins with these circulations exactly when the claims add up to zero around every four alternatives.

*Proof.* Every comparison lies in two of the four triples, with opposite signs. Conversely, choose an alternative o and put m_ab = c_oab. ∎ *(Lean, `circulation`. Standard: it is the second step of the calculus of gradient and curl that Jiang, Lim, Yao and Ye 2011 use for rankings.)*

So there is a ladder, and on each step the same thing happens.

| Views | Whole | What fails | It is a view on the next step, with the law |
|---|---|---|---|
| margins claimed for pairs | utilities of the alternatives | the circulation of a triple | the circulations of every four add up to zero |
| circulations claimed for triples | margins of the pairs | the total of a quadruple | the totals of every five add up to zero |

The first row is the majority cycle. The second is the Liar of the sphere: four claims about four triples, of which any three can hold. For instance, seen from outside the tetrahedron, not all four triples can have a positive circulation, however small. On the integers or the reals this does not close on any number of copies, as with "above" for the cycle.

What is a paradox on one step, a circulation that should be zero and is not, is an ordinary quantity on the next, where it obeys a law of its own. This is the law of *Agreement between Views*, Section 2a, that there is always a next level, with numbers: the hole in the triangle is filled by a face that carries the circulation. *(The last two sentences are a reading.)*

**Cycles of four alternatives.** The law restricts the majority relation itself. Two cycles that share a pair run through it in the same direction, so seen from outside they turn opposite ways. Any two of the four triples share a pair, so at most one of them cycles one way and at most one the other way. This is why four alternatives have at most two cycles of three (*How Cycles Compose*, Section 3). *(Proved; checked on all 64 tournaments.)*

**The degree of a rule.** For a local rule on four alternatives let one voter's ballot run over the sphere of rankings, with its 14 faces. Count for each face how often the result runs around one chosen face of the target. The total of these counts is the degree of that voter (*Equivariant Obstructions*, Section 6.5). It plays the part that the winding plays on the hexagon for three alternatives: it does not depend on the others' ballots, and the Pareto condition makes the degrees add up to 1.

So far circle and sphere agree. They part when two voters are taken together. On the circle several degrees can differ from zero, as (1, 1, −1) for a local unanimous rule of three voters. On the sphere two degrees cannot both differ from zero (Theorem 10 there). A single total does not show this. It is a statement about products of two totals, which have their place in dimension four, on the product of two spheres. This is where the normed division algebras enter (*A Ladder of Lost Properties*). *(Proved there; the placement is a reading.)*

## 8. The comparison in one table

| | Loop | Sphere |
|---|---|---|
| Variables, contexts | points, lines | lines, faces |
| What decides | the monodromy, in any group | the total, in a commutative group |
| Loss with uniform lotteries | log (n/(n − 1)) | the same, n the number of faces |
| Bound for every model | the same number | larger, up to that of the loops inside |
| Closes after j turns | when the order divides j | the same; the sheets wind around corners |
| Translations | into spheres with long enough paths | not into loops |
| Operators for every state | none | none; on the torus they exist |
| In voting | margins that are not differences | circulations that are not those of margins |
| Two voters | degrees can be combined | at most one is not zero |

In higher dimensions Propositions 2 to 5 hold as they stand, for variables on cells of one dimension less than the contexts.

## 8a. Variables in three or more contexts: several totals, and a fault with a place

*(Propositions 8 to 10 are proved here; the steps named are checked in Lean, `lean/Loops/MoreThanLoops.lean` and `lean/Loops/LoopMeasures.lean`. The numbers are computed in `scripts/contextuality/three_contexts.py`, for values mod 2.)*

On a loop and on a surface every variable lies in two contexts. A comparison of two among m alternatives lies in m − 2 triples, so from five alternatives on this is no longer so. Let there be n contexts, and let context v ask that its variables, each taken with a whole number M_ve, add up to a claimed c_v.

**Proposition 8 (several totals).** A *total* is a choice of weights λ_v for the contexts such that every variable cancels: Σ_v λ_v M_ve = 0 for every e.
(a) What any assignment shows is zero on every total. So claims with Σ_v λ_v c_v ≠ 0 for some total cannot all be satisfied. *(Lean, `totals_vanish`, for values in any commutative ring.)*
(b) If the values form a field, the converse holds, and the totals are a space of dimension n minus the rank of M. *(Standard linear algebra.)*

For a connected arrangement with every variable in two contexts there is one total, that of Proposition 2. For comparisons and triples there is one for every four alternatives, by Proposition 7, and those that contain a fixed alternative are independent: 1, 4 and 10 for four, five and six alternatives, and (m − 1)(m − 2)(m − 3)/6 in general *(the first three computed; the general count is that of the sets of three among the other m − 1 alternatives)*. For values that are not a field a total may count only up to a multiple, as on a surface with one side (Section 2).

So the monodromy, which became one total on a surface, becomes a whole group of them. Claims that differ by what some assignment shows have the same totals, and two sets of claims are one *class* if they do.

**The fault.** With two contexts per variable all contexts but any one can be satisfied (Proposition 2): one context has to be given up, and it can be any. Both parts fail now. Let d be the least number of contexts that an assignment misses.

| arrangement | variable lies in | contexts | totals | largest d | one wrong claim |
|---|---|---|---|---|---|
| four alternatives | 2 triples | 4 | 1 | 1 | could be any of the four |
| five alternatives | 3 triples | 10 | 4 | 2 | the triple is named |
| six alternatives | 4 triples | 20 | 10 | 5 | the triple is named |
| Fano plane, points and lines | 3 lines | 7 | 3 | 1 | the line is named |

*(Computed over all classes of claims mod 2. "Named": the context is the only one that can be given up alone.)*

**Proposition 9 (the loss counts what has to be given up).** Let the values be finite, with the uniform lottery on the allowed values in each context. Then the loss is at least log (n/(n − d)) per context. It is equal to this exactly when some lottery over assignments misses every context with the same chance d/n and shows the uniform lottery in each context where it does not miss.

*Proof.* An assignment agrees with at most n − d contexts, so the probabilities that a whole gives to the allowed values add up to at most n − d over the contexts. The mean of log (1/q) is then at least log (n/(n − d)), with equality only if all are (n − d)/n and the whole is uniform on the allowed values. ∎ *(Lean, `loss_ge_missed` for the bound, and `prop9` in `lean/Loops/MissedContexts.lean` for the equality, with the loss as the least value over all lotteries on assignments and any lottery on the allowed values in place of the uniform one. For d = 1 it is the bound of* Numbers on Loops, *Section 1.)*

With two contexts per variable the miss can be put anywhere, and Proposition 3 says that the bound is reached. With three or more it need not be *(computed)*:

| arrangement | d | ways to miss only d | loss | log (n/(n − d)) |
|---|---|---|---|---|
| five alternatives | 1 | 1 | 0.256 | 0.152 |
| five alternatives | 2 | 3 | 0.351 | 0.322 |
| six alternatives | 1 | 1 | 0.155 | 0.074 |
| six alternatives | 2 | 1, 1 or 2 | 0.311, 0.277, 0.200 | 0.152 |
| six alternatives | 5 | 28 | 0.415 | 0.415 |
| Fano plane | 1 | 1 | 0.365 | 0.222 |

Where the least miss is at one set of contexts only, a whole that always gave up that set would never show those contexts, at an infinite loss. So it has to give up others as well, and more than d on average. The loss is larger the fewer ways there are to miss little. For six alternatives the worst claims, with d = 5, can be missed in 28 ways, evenly, and the bound is reached.

**Proposition 10 (the fault has a place).** Let claims about the triples of m ≥ 5 alternatives come from margins, but for one triple T, whose claim is off by a ≠ 0. Then the totals of the sets of four that contain T fail, by ±a, and no others. T is the intersection of these sets, so the totals name the triple and the amount.

*Proof.* The total of a set of four is the signed sum of the claims on its four triples, and it is zero on claims that come from margins (Proposition 7). So it fails exactly where T is one of the four. There are m − 3 ≥ 2 such sets, and for every alternative outside T one of them leaves it out. ∎ *(Lean, `total_wrong` and `named` in `lean/Loops/MissedContexts.lean`.)*

With four alternatives there is one set of four, and the failing total says that one of the four claims is off and not which. With five there are two sets of four through every triple, and they meet in it. On the Fano plane every inconsistent set of claims is one wrong line, and the totals say which: the claims that can be satisfied form the Hamming code of length seven, which corrects one error *(computed; the code is standard)*.

*Reading.* On a loop, and on a surface, a paradox has no place. Every context is locally in order, every one can be blamed, and the blame can be moved. This was the content of "any n − 1 can be satisfied", and it is why the loss counted contexts and nothing else. When a variable is read in three or more contexts, the other contexts testify, and a fault can be found: the views no longer only fail to combine, they say which of them is wrong. So there are two kinds of disagreement. One can be shared out evenly and has a price, log (n/(n − 1)). The other points at a member, and then the best whole costs more than its count, because the member it points at cannot always be the one given up. In voting the first is the majority cycle among three or four alternatives; the second begins with five, where the comparisons are read often enough to check each other. *(Interpretation. The least number of contexts missed is known as the degree of contextuality, de Boutray and others 2022†; that the satisfiable claims form a code is immediate, and one search found no use of its decoding for contextuality.)*

**Turns.** Let every context and every variable be taken j times, so that each copy of a variable lies in one copy of each of its contexts. If all contexts can be satisfied there, then j times every total of the claims is zero: add up the values over the j copies of each variable, and apply Proposition 8 (a). Whether every such condition is also enough, as in Proposition 4, is not examined.

## 8b. Arrow's scenario: an arrangement, but not of sums

*(Propositions 11 and 12 are proved here and checked in Lean, `lean/Loops/MoreThanLoops.lean`. The scenario is that of* Contextuality and Symmetry, *Section 1, and of* Four Levels of Obstruction, *Section 5; the theorem of Dokow and Holzman is cited.)*

For three alternatives and n voters the scenario has a variable for each pair and each column, the social comparison of the pair when exactly these voters rank it one way: 3 · 2ⁿ variables with two values. It has a context for each profile, 6ⁿ of them, with the three variables of its columns, and the context asks that the three comparisons are not all equal, that is, that they form a ranking. A variable lies in 3ⁿ contexts, since each voter's comparison of one pair leaves three rankings. With more alternatives there is such a context for every triple.

So it is an arrangement in which variables lie in many contexts, as in Section 8a. What it is not is an arrangement of sums.

**Proposition 11 ("not all equal" is not a sum).** Give each of three variables two values in a commutative group. For no choice of the values and of a claim c do the three add up to c exactly when they are not all the first or all the second. *(Lean, `nae_not_sum`.)*

*Proof.* Let the second values differ from the first by δ₁, δ₂, δ₃, and let the first values add up to U. The patterns "first only changed" and "first and second changed" are both allowed, so δ₂ = 0. Then "second only changed", which is allowed, has the sum U, so U = c, and "none changed" would be allowed. ∎

A ranking allows six of the eight patterns of three comparisons. Counted round the triple, with +1 and −1 for the two directions, a sum would fix the circulation, and "not all equal" only bounds it: it is +1 or −1 and not 3 or −3.

**Proposition 12 (for sums the voters can be treated alike).** Let the contexts ask for sums, with values in a group in which k times every element is zero. Let each of n voters hold a view that satisfies every context, and let k divide n − 1. Then the sum of the views, taken variable by variable, satisfies every context. This rule decides each variable from the views on that variable alone, returns a view that all voters share, and treats the voters alike. For values mod 2 it is the parity of an odd number of voters. *(Lean, `sum_rule`.)*

*Proof.* The sum of the views shows in each context n times the claim, which is the claim; and n times a shared value is that value. ∎

So among arrangements with variables in many contexts, those of Section 8a have rules without a dictator, and Arrow's has none, and Proposition 11 says that Arrow's is not one of the first kind in other clothes. This is the dividing line of a known theorem: for sets of admissible views that are totally blocked, every rule that decides issue by issue and respects unanimity is a dictatorship exactly when the set is not given by sums mod 2 (Dokow and Holzman 2010†). *(Cited.)* The present section adds only where that line runs in the terms of this note: a sum fixes what goes round a context, and transitivity bounds it.

**What takes the place of the totals.** For sums the obstruction is a group of totals, each a weighted sum of claims (Proposition 8). Arrow's scenario has sections, the dictators, so nothing obstructs it; what it has is a whole number for each voter, the degree, with the law that the degrees add up to 1 under unanimity, and under independence all of it lies with one voter (*The Global Form*, Proposition 1). It comes from the circle of rankings and from no linear condition. With lotteries the 1 can be shared out in any proportions, and every model is such a sharing (*Theorem 5 for any number of alternatives*). *(Cited from those notes.)* So the two kinds of Section 8a are here again in another place: what the voters' symmetry asks to be spread evenly can be spread only by a lottery, and without one it sits at a member. *(Reading.)*

**Whether the ladder of lost properties is involved.** Three things can be said, and none of them is a connection.

- *One number is shared.* A comparison lies in m − 2 triples, two satisfiable sets of claims differ on at least m − 2 triples *(proved for every m; checked in Lean, `lean/Loops/TriplesApart.lean`, `apart`, and `apart_reached` for the change of one comparison, which reaches it: the triples on which the two differ are an even number among any four alternatives, so if abc is one of them, every further alternative d is in another one, and these are different for different d, which makes 1 + (m − 3))*, and m − 2 is the dimension of the sphere of rankings. By the count of witnesses a further wrong claim can be named with every two more alternatives, at five, seven, nine. The ladder has its steps at three, five and nine. The two agree at five and part after it.
- *The two are of different kinds.* Section 8a is additive: totals add, and nothing in it tells five from seven. The steps of the ladder come from products of two totals, the degrees of two voters (Section 7), which is where the multiplications on spheres enter.
- *Arrow's scenario is outside the ladder.* For rules that satisfy independence every voter has degree 1, −1 or 0 at every number of alternatives, so the multiplications do not help there (*A Ladder of Lost Properties*, "Scope").

## 8c. The degree and the totals as one notion

*(Proposition 13 is proved here from standard facts and checked in Lean apart from the number of independent totals (`lean/Loops/TorusPaths.lean`), which is computed in `scripts/symmetry/degree_as_total.py` for one to three voters. Proposition 14 is a restatement of definitions. The mathematics is that of cycles and boundaries, which is standard; what is claimed is only that the totals of this note and the degree of* The Global Form *are the same thing in it.)*

**Proposition 14 (totals are closed paths).** Let the variables sit on the cells of one dimension of a complex and the contexts on the cells of the next, and let each context ask for the sum of the variables on its boundary. Then the totals of Proposition 8 are exactly the chains of contexts without boundary, the *cycles*. On claims that obey the laws of the next dimension, a cycle that is itself a boundary gives zero, so only the cycles up to boundaries count.

*Proof.* "Every variable cancels" is "the boundary is zero". If a cycle bounds a chain of cells of the next dimension, its value on the claims is the sum of the laws of those cells. ∎

| Arrangement | Variables | Contexts | Cycles that count |
|---|---|---|---|
| loop | points | lines | the loop: one |
| closed surface (Section 2) | lines | faces | the surface: one |
| comparisons and triples (Section 8a) | pairs | triples | the surfaces of the sets of four; nothing fills them, since claims about sets of four are not part of the arrangement |
| heights of a rule (below) | profiles | single steps of one voter | one loop for each voter; the squares fill the rest |

**The heights of a rule.** Take three alternatives, so that the rankings are the six points of a hexagon, and a rule that gives every profile of n voters a ranking and moves its result by at most one place when one voter moves one place. Rules that satisfy independence are of this kind (*The Global Form*, Section 1). Ask for a whole number h for every profile, the height of the result on the line that lies over the hexagon, and let every single step of one voter be a context that asks h to change by the step of the result, −1, 0 or 1. This is an arrangement of sums with 6ⁿ variables and n · 6ⁿ contexts, and every variable lies in 2n of them.

**Proposition 13 (the degree is a total).**
(a) The claims add up to zero around every square, in which two voters take one step each. *(Lean, `square_total` and `rule_flat`.)*
(b) The arrangement has n · 6ⁿ − 6ⁿ + 1 independent totals. All of them are combinations of the squares and of n more, the loops in which one voter goes once round the hexagon. The total of such a loop is six times the degree of that voter, and it does not depend on where the others stand. *(Lean, `closed_total`, `deg_const`, `deg_eq`; not the number.)*
(c) So heights exist exactly when every voter has degree zero. Under independence and unanimity the degrees add up to 1, and no heights exist. Without independence the same holds for at most four voters. *(Lean, `heights_iff`, `no_heights_iia`, `no_heights`.)*

*Proof.* (a) Four steps of at most one place that lead back to the same ranking add up to a multiple of six of size at most four. (b) The profiles with their steps and squares are a torus of dimension n, and its closed paths, up to those that squares fill, are generated by the n loops; the number of independent closed paths of a connected graph is its lines less its points plus one. Moving a loop of voter i by a step of voter j changes its total by the totals of six squares. The degree is by definition the winding of the result round the loop. (c) The first statement is by Proposition 8, with (a) and (b), and the second by Lemma 2 of *The Global Form*. For the third let all voters go round together. At each place the height changes by 1 up to a multiple of six, and by at most 1 for every voter, so for at most four voters by exactly 1, and after six places it would be six higher than at the start. ∎ *Another proof of (b), the one in Lean.* Let a step of voter i act on the pairs of a profile and a height, by moving the profile and adding the claim. That the squares add up to zero says that these actions commute. So the end of a path depends only on how often each voter steps forward less back, and a whole turn of voter i adds the total of that loop, which commutes with every step and is therefore the same everywhere. *(Computed for one to three voters and rules with degrees such as (1, 0, 0), (1, 1, −1) and (0, 0, 0): 1, 37 and 433 totals, of which 1, 2 and 3 are left when the squares are taken out; the heights exist for the constant rule alone. Part (b) is Lemma 1 of* The Global Form *in other words.)*

*Small steps are not enough in (c).* For six voters there is a unanimous rule with small steps that treats all voters alike (*Equivariant Obstructions*, Proposition 18). Its degrees are all the same number d. When all voters go round together, the height changes at each place by 1 or by −5, so in all by a number between −30 and 6, and this is 6 · 6d. So d = 0, and the rule has heights although it is unanimous. *(Proved, from that proposition; this last step is not in Lean.)* Which degrees occur is settled by the next statement, for every number of voters.

**Proposition 13a (which degrees occur).** For three alternatives and n voters, a unanimous rule with small steps and the degrees d₁, …, dₙ exists exactly when every |dᵢ| ≤ 1 and the number n₀ of voters of degree 0 is at least 0, 5, 5, 4, 3 or 4, according as the sum D of the degrees is 1, 0, 2, 3, 4 or 5 modulo 6. *(Proved here; checked in Lean for any number of voters, `degrees_iff` in `lean/Loops/DegreeVectors.lean`, with the sums for five voters (`five_sums`) and the rules with equal degrees (`equal_degrees`, `build_symm`); and in `scripts/symmetry/degree_vectors.py` for up to six voters: every vector allowed has a rule, built as in the proof and checked on every profile, and for every vector excluded a SAT solver finds none.)*

*Proof.* By Proposition 13 a rule with small steps is the same as heights h on the integer points ℤⁿ, read modulo 6, that change by at most 1 in each step and satisfy h(p + 6eᵢ) = h(p) + 6dᵢ. A whole turn of voter i is six steps, so |dᵢ| ≤ 1. Unanimity asks h(a, …, a) ≡ a. Let H(a) = h(a, …, a), so that H(a + 6) = H(a) + 6D. A function that changes by at most 1 per step on a set of points extends with this property to all of ℤⁿ exactly when its values on the set differ by at most the number of steps between the points, by McShane's extension h(p) = min over s of the value at s plus the number of steps from s. The extension of values that repeat with the period 6 does too. So the rule exists exactly when H can be chosen with |H(a + t) − H(a) + 6Σ dᵢkᵢ| ≤ Σ |t + 6kᵢ| for all whole numbers a, t and k₁, …, kₙ. For each voter the worst kᵢ gives −t when dᵢ = 1, t when dᵢ = −1, and −δ(t) when dᵢ = 0, where δ(t) is the distance of t from the nearest multiple of 6. So the condition is |E(a + t) − E(a)| ≤ n₀δ(t) for E(a) = H(a) − Da. That function E repeats with the period 6 and satisfies E(a) ≡ (1 − D)a, and the condition need only be asked for neighbours, t = 1. So the six steps of E around the hexagon are whole numbers congruent to 1 − D modulo 6, at most n₀ in size, with sum zero. If 1 − D ≡ 0 they can all be 0. If it is 3 they are ±3, which needs n₀ ≥ 3. If it is 2 or 4, numbers from 2, −4, 8, … (or their negatives) add up to zero only with a −4, and four 2s and two −4s do, so n₀ ≥ 4 is needed and enough. If it is 1 or 5, the same with 1 and −5 gives n₀ ≥ 5. ∎ *A proof of necessity without heights, the one in Lean.* A voter of degree ±1 steps the result by exactly ±1 at every step, since six steps of at most one add up to ±6 on every loop of that voter. So when the voters go from the common ranking a to a + 1 one at a time, the result moves by D plus at most n₀, and by 1 modulo 6 by unanimity; the six such moves add up to 6D. These moves less D are the steps of E.

So for at most four voters D = 1, which is (c) again. From five voters on the sum can be other numbers. For five they are 1, 0, −1, −2 and −5: all voters of degree 0 is possible, and so is the rule that sends a profile to minus the sum of the places, with every degree −1. A rule that treats all voters alike has equal degrees. Such a rule exists exactly for one voter and from five voters on: degrees 0 need n₀ ≥ 5, degrees 1 or −1 need D ≡ 1. The rule built in the proof is then symmetric itself. So for three alternatives five voters suffice, where Proposition 18 of *Equivariant Obstructions* takes m(m − 1) = 6. What separates small steps from continuity is the diagonal. A continuous unanimous map has D = 1. Under small steps, when all voters go from one ranking to the next one by one, the result takes up to n steps of its own, and from five voters on it can go the other way round the hexagon. *(The search for prior work found nothing on this question; the tools, liftings and McShane's extension, are standard.)*

So the degree of a voter is the monodromy of a loop in the plainest sense of this note: the loop is the voter's hexagon, the step is the step of the result, and the question is whether the result can be given a place on the line and not only on the circle. This is the majority cycle's question (*The Line and the Circle*) asked of a rule. Arrow's theorem then says how the n totals of this arrangement can be distributed: under independence and unanimity one of them is 6 and the others are 0.

**What is one notion, and what is not.** The totals of Sections 2 and 8a and the degree are all cycles read against claims. They differ in where the claims come from. In Sections 2 and 8a the claims are given, any claims can be made, and the totals say whether they can be kept. For a rule the claims are not free: they are the steps of a result that is itself a section of Arrow's scenario, and the condition "not all equal" of Section 8b limits which claims occur. The linear part, Proposition 13, is the same for every rule with small steps. That only one voter carries the degree is not in it; it comes from the relation.

**Where products come in.** The condition that two voters' degrees multiply to zero for four alternatives (Section 7; *Equivariant Obstructions*, Proposition 5) is of the same kind one step on. There the claims live in dimension two, the square of a claim is a claim in dimension four, and it must be one that can be kept, because on the sphere of rankings it is. So the ladder of lost properties is reached from this side through the product of a claim with itself and not through any single total. Whether that product can be written as an arrangement in the sense of this note, with contexts that ask for something of their variables, is not examined. *(The facts are cited; the placement is a reading.)*

## 8d. Bounds in place of sums

*(The majority cycle says "above", which is a bound and not a sum. This section puts the test for bounds beside the test for sums. Propositions 15 and 16 are known theorems in the terms of this note, checked in Lean (`lean/Loops/BoundsCovers.lean`, and `lean/Loops/MissedContexts.lean` for 16 (c)) and the equalities computed; Proposition 17 is proved here and computed (`scripts/contextuality/bounds.py`). The readings are marked.)*

Let the variables be heights on a line, and let every context ask that a weighted sum of its variables is at least a given number, or more than it. The claim "x is above y by at least c" is of this kind, and an equation is two such claims.

**Proposition 15 (the test).** Call a combination of contexts with weights that are not negative, in which every variable cancels, a *one-sided total*, and its value the same combination of the claims. Heights that meet all claims exist exactly when every one-sided total has a value of at most zero, and below zero if a strict claim has positive weight in it. *(Farkas' lemma, and Motzkin's form of it for strict claims †. Lean, `heights_iff`.)* For claims between two variables the one-sided totals are the combinations, with weights that are not negative, of the closed chains of claims that run one way round †. So the test is: round every closed chain of claims that all point the same way, the claimed steps add up to at most zero. *(Lean, `chain_iff`, from the longest chains and without the decomposition of totals.)*

Beside Proposition 8 this reads as follows. For sums the totals are a group and every total has to vanish. For bounds only the totals in which no context is counted backwards are tests, they form a cone, and each has to be at most zero. Where a context states an equation it may be counted either way, and Proposition 8 is the case in which all do.

**Proposition 16 (the size of the obstruction, and what it lacks).**
(a) The least amount by which all claims have to be lowered for heights to exist is the largest value of a one-sided total whose weights add up to one. For claims between two variables it is the largest mean of the claimed steps round a closed chain that runs one way. *(Duality of linear programmes; for the mean round a chain, Karp 1978 †. Computed on 2000 random sets of claims, with no difference. Lean, `size_iff` and `size_attained`, and for the mean `mean_iff` and `mean_attained`.)*
(b) Round a chain run j times the mean is the same. So an obstruction to bounds is found on every cover of finitely many turns, with the same size, while a total mod k vanishes on the cover of k turns. With infinitely many turns it is gone: on the line that covers the chain there are always heights, falling all the way. *(Lean, `cover_heights`, for any cover with finitely many copies of every variable, strict claims included: where the copies have heights, the largest of them is a height below. `cover_size` for the size, `turns` for the chain, `unrolled` for the line; `cover_sum` for the totals.)*
(c) For the majority cycle with steps of at least one the size is 1. With steps of at least δ it is δ. With "above" in full, a step of any height, the size is zero and there are still no heights: every lowering, however small, is enough, and at zero the claims read as "not below" are met by equal heights, the tie. *(Lean, `cycle_size` and `above_size`, for closed chains of any length.)*

So the obstruction of the majority cycle in full is not a quantity. Whatever measures it by heights gives zero. What is left of it is one bit, that the claims are strict, at the one place where the largest mean is exactly zero. This is why it shows no trace in any system with finitely many values (*Numbers on Loops*, Proposition 11) and closes on no cover of finitely many turns: a total in a finite group is a remainder, and a bound has none. *(Reading.)*

**The arithmetic of the steps.** In *Loops of Relations*, Section 2, the motions allowed round the majority cycle are a set, all steps down, and the question was left what takes the place of the single element of a group. A set of the form "down by at least c" is given by its end c and by whether the end belongs to it. Going on from one context to the next adds the ends, and where two chains of claims lead between the same two variables both hold, so the larger end counts. These are the two operations of the arithmetic of the largest and the sum (Cuninghame-Green 1979 †), in which the largest mean round a chain is the one number that a square table of steps has in place of an eigenvalue. So for values with an order the coefficients are ends of rays with those two operations, the invariant is the largest mean, and the further bit is whether its chain contains a strict claim. A cohomology in the sense asked for there is not claimed. *(The facts are standard; the placement is a reading. Empirical models with weights in this arithmetic appear in Gogioso's survey of toy theories; we found no treatment of the majority cycle or of contextual loops in these terms, after a short search.)*

**Proposition 17 (whether a wrong claim is named).** Let m alternatives stand in a ranking, with the claim "above" for every pair as the ranking has it, and let the claim between the places i and j be reversed. If the places are next to each other, the claims are those of another ranking, and nothing fails. If one place lies between them, one cycle of three appears, and reversing any of its three claims repairs it. If two or more lie between them, the reversed claim is the only single claim whose reversal leaves no cycle. *(Computed for five and seven alternatives. Lean, for any number of alternatives: `rev_cycles`, the cycles of three after a reversal are those through a place between the two, and `rev_adjacent`, `rev_one_between` and `rev_named` for the three statements.)*

*Proof.* The cycles of three after the reversal are those of i, j and a place t between them, one for each t. Two of them share the claim between i and j and no other. A single claim that lies in all of them, when there are two or more, is that one. ∎

With sums, a wrong claim about a triple is named from five alternatives on, wherever it is (Proposition 10). With bounds it depends on how far apart the two alternatives stand: a wrong claim about distant ones is named, about neighbours it cannot be noticed. The least number of claims to give up, which for sums was a distance in a code, is here the least number of comparisons to reverse for a ranking (Slater 1961 †), and weighted by the margins it is Kemeny's rule †. Finding it is hard in general (Alon 2006 †), where for sums over a field with two elements it is the decoding of a linear code.

| | sums | bounds |
|---|---|---|
| the tests | all totals, a group | one-sided totals, a cone |
| each must be | zero | at most zero |
| size of the obstruction | a remainder | the largest mean round a chain; none for "above" in full |
| on covers of finitely many turns | vanishes on the cover of its order | stays |
| least number of contexts to give up | distance in a code | comparisons to reverse (Slater) |
| a single wrong claim | named from five alternatives on | named if the alternatives are far apart |

**What this does not cover.**
- *Whole-number values.* "Not all equal" on a triple (Section 8b) is a pair of bounds once the comparisons are +1 and −1: what goes round is at least −1 and at most 1. The test of Proposition 15 is for heights that may take any value, and with it the three comparisons could all be zero. The difficulty of Arrow's scenario is that they may not.
- *Orders that are not a line.* Values in a cone of several dimensions, or in a partial order.
- *The positivity of chances.* That a model is a lottery over sections is also a system of bounds (the weights are not negative), and this is where the cohomological test is known to miss cases (*Agreement between Views*, Section 11). It is a different place for the same kind of condition and is not treated here.

## 8e. Bounds on whole-number values

*(Section 8d left out values that have to be whole numbers, and with them transitivity and Arrow's scenario. The frame of this section is a known theorem. Proposition 18 is elementary; Propositions 19 and 20 are proved and checked in Lean (`lean/Loops/ArrowAlike.lean`, `lean/Loops/ArrowBounds.lean`), and computed for small numbers of voters (`scripts/contextuality/whole_values.py`). Arrow's theorem as a system of bounds on whole numbers is due to Sethuraman, Teo and Vohra (2003 †), and the solution of ties below is in Sato and Yamamoto (2009); what is added is the place of both in the table of Section 8d.)*

**The test.** With whole-number values a one-sided total can be used a second time. If the weights make all coefficients whole numbers, the value may be rounded: whole numbers that add up to at most 3/2 add up to at most 1. The bound so obtained is a new context, and it can enter further totals. Repeating this finitely often gives every bound that the whole-number solutions satisfy (Chvátal 1973 †). So the test for whole numbers is the cone of Section 8d closed under rounding, and a rounding is a statement about a remainder: this is where the test for sums comes back into the test for bounds.

**Proposition 18 (the smallest case).** Let an odd number n of variables with values 0 or 1 stand in a loop, each excluding the next: x_i + x_{i+1} ≤ 1. With values between 0 and 1 the sum can be n/2, at one half everywhere. With whole values it is at most (n − 1)/2: add the n bounds, halve, and round. For an even number there is no difference. *(Lean, `odd_exclusions_n` for every odd number, with whole values of any size, and `odd_exclusions_n_half`, `even_exclusions` for the two other statements; computed for three to eight.)*

This is the Liar with bounds. An odd loop of "is the negation of" has no solution in two values and the solution one half between them (*Where the Fixed Point Goes*, Section 3). An odd loop of "not both" has solutions, and what the half adds is counted: one half.

*An earlier example, read again.* The shares of *How Cycles Compose*, Proposition 3, which no triple shows to be impossible, are of this kind. With b_j over a_i for i ≠ j, the conditions on triples give that any two of the claims "a_i over b_i" exclude each other, three exclusions in a loop. Shares that only meet the conditions on triples can be one half each, in all 3/2; rankings, and so electorates, give at most 1. *(Computed.)* So what is hidden there from every triple is one rounding. The conditions on shares that come from one halving are known as a class (Caprara and Fischetti 1996 †), and for one family of them the derivation is reported to draw a band with a twist *(seen in a search summary; the source was not read)*.

**Proposition 19 (Arrow's scenario with the voters treated alike).** Take three alternatives and n voters, and let the result on a pair depend only on the number k of voters who rank it one way, with +1 and −1 for a pair on which all agree. Let the values lie between −1 and 1, with the bound of every profile that the three values add up to between −1 and 1.
(a) For two voters the value of a split vote is 0 on every pair. For three voters the value of two against one is the same on every pair and lies between 0 and 1/3. *(Proved; checked in Lean from the bounds of all profiles of rankings, `two_alike` and `three_alike` in `lean/Loops/ArrowAlike.lean`. That the values lie between −1 and 1 is not needed there.)*
(b) For every number n of voters the values other than those for none and all lie between −(n − 2)/n and (n − 2)/n, a group of at least half of the voters has a value of at least 0, and an even split has the value 0. So no value can be +1 or −1, no whole-number solution exists, and one rounding of any single value shows it. The bound (n − 2)/n is reached, by the even mixture of all dictators. *(Proved below; checked in Lean, `alike_bounds`, `alike_half`, `share_height` in `lean/Loops/ArrowBounds.lean`.)*

*Proof of (a).* Two voters: the profiles abc, bca and cba, acb give that the values of the split vote on two of the pairs add up to at most 0 and at least 0; so do the others, and three numbers of which every two add up to 0 are 0. Three voters: the profiles with two voters for one pair and one for another, taken both ways, make the value of two against one equal on all pairs, say s, and that of one against two −s. The profile abc, bca, cab gives 3s ≤ 1, and cab, bca, cba gives 1 − 2s ≤ 1. ∎

So for voters treated alike the bounds do not contradict each other. They hold the rule near the tie, and the contradiction is that a tie is no value. For two voters it is the Liar itself: the three values are each the negative of the next, round a loop of three.

**Proposition 20 (Arrow's scenario without that).** Take the same bounds and a value for every pair and every division of the voters. Write the value for the set A of voters on one side as 2w(A) − 1, and call w(A) the *height* of A.
(a) The solutions are the same on every pair, and they are exactly the functions w on sets of voters with w(∅) = 0, w(Aᶜ) = 1 − w(A), w(A) ≤ w(B) for A ⊆ B, and w(A ∪ B) ≤ w(A) + w(B) for disjoint A and B.
(b) For two voters they are exactly the mixtures of the two dictators. For three voters they are exactly the mixtures of the three dictators and the rule of ties, in which every pair on which the voters disagree gets the value 0.
(c) For any number of voters and every set T of at least three of them, the rule of ties among T is a solution and no mixture of dictators. And if one side of every division is called the larger one, so that a side stays larger when voters join it, then the heights 2/3 for the larger and 1/3 for the smaller side, with 0 for none and 1 for all, are a solution.
(d) A solution with the values +1 and −1 only is a dictator.
*(Proved; checked in Lean, `lean/Loops/ArrowBounds.lean`: `bounds_iff`, `two_voters`, `three_voters`, `tie_height`, `tie_not_mixture`, `third_height`, `whole`.)*

*Proof.* (a) Three sets of voters are the sides of a profile exactly if every voter is in one of them and none in all three. If all voters agree on one pair, the bounds say that two disjoint sets on the two other pairs have values that add up to at most 0, and two sets that cover all voters values that add up to at least 0. So the value of Aᶜ on the next pair is the negative of the value of A, and going round the loop twice shows that the pairs have the same values. The first statement, for A and Bᶜ, is that w is monotone. For disjoint A and B the profile with the sides A, B and (A ∪ B)ᶜ gives w(A) + w(B) + 1 − w(A ∪ B) ≥ 1. Conversely, if three sets cover all voters, their heights add up to at least w of the union, which is 1; this is the lower bound of a profile, and for the complements it is the upper one.
(b) For two voters w({1}) + w({2}) = 1. For three let x, y, z be the heights of the single voters. The conditions are that each is at least 0, that any two add up to at most 1, and that all three add up to at least 1. This is a tetrahedron with the corners (1, 0, 0), (0, 1, 0), (0, 0, 1) and (½, ½, ½): the tie has the weight 2(x + y + z − 1), and the first dictator the weight 1 − y − z.
(c) The four conditions are checked directly. In a mixture of dictators the heights of the single voters add up to 1, and in the rule of ties among T they add up to |T|/2.
(d) By subadditivity the heights of the single voters add up to at least 1, so some voter i has the height 1. By monotony every set with i has it, and so every set without i has the height 0.
Proposition 19 (b) follows: if the height depends on the number of voters only, the single voters have at least 1/n each, so every set other than none has at least that, and by the complement every set other than all at most 1 − 1/n. ∎

For four voters there are 13 corners: the four dictators, the five rules of ties among three or four voters, and four rules in thirds, in which the larger side is the one with the majority among three of the voters. *(Computed, part 5 of the script; that such a rule is no mixture of rules of ties is checked in Lean, `third_not_mixture`.)* In it the fourth voter counts only for unanimity. The corners for more voters were not looked at.

So with two voters Arrow's theorem for three alternatives is a statement about bounds alone, and no rounding is needed. With three voters the bounds leave the dictators and the rule of ties, and what whole numbers do is to remove the ties. One round is enough: any two single voters have heights that add up to at most 1, so all three add up to at most 3/2, and with whole numbers to at most 1, which leaves the tie no weight. From four voters on the bounds leave more, the ties among some of the voters and the rules in thirds. The rule of ties is the solution with one half everywhere of Sato and Yamamoto (2009, Example 5.8), who show that from six alternatives and three voters on it comes from no lottery over rankings that is independent pair by pair. In the terms of *Contextuality and Symmetry*, Section 4, it is the point that the relaxation always has and that cannot be rounded.

| | sums | bounds on heights | bounds on whole numbers |
|---|---|---|---|
| the tests | all totals | one-sided totals | one-sided totals, rounded, and again |
| what lies between | nothing | the tie, at the edge | the half, inside |
| the majority cycle | closes mod 3 | size zero, one bit | — |
| Arrow, voters alike | | bounds hold the rule near the tie | none: one rounding |
| Arrow | not a sum (Section 8b) | dictators, rules of ties, from four voters on more | dictators |

*Reading.* The three tests are one test with more and more allowed in the certificate, and the examples of the notes sort by what the certificate needs. The Liar needs a remainder. The majority cycle in full needs a bound and one bit. Arrow's theorem needs both, a bound and then a remainder, and in the smallest case the remainder is that of the Liar. That "a tie is no value" does the last step in each of them is the same fact that Section 8d met at the edge.

**What is not covered.** How many rounds Arrow's scenario needs without treating the voters alike, from four voters on. More than three alternatives. All corners of the set of solutions from five voters on.

## 8f. "Above" and the tie

*(Proposition 16 (c) left one bit of the majority cycle: that its claims are strict. *Equality of Voters and Alternatives* has ties of its own, the profiles at which a ballot and its reverse can change the outcome, and two exceptions are forced there. This section asks whether these are the same ties. They are not, and Proposition 23 says how the two are related. Proposition 21 consists of known theorems in the terms of this note. Propositions 22 and 23 are proved here for three alternatives and computed (`scripts/symmetry/above_and_tie.py`). All three are checked in Lean, `lean/Loops/AboveAndTie.lean` and, for Proposition 23 (c) and (d), `lean/Loops/TieRules.lean`. The readings are marked.)*

Take a profile with margins G, and let its claims be: x is not below y when the margin of x against y is not negative. Where the margin is zero both claims hold, and the two are level. *"Above" in full* asks in addition that x is strictly above y where the margin is positive. A *closed chain* is a closed chain of these claims that runs one way, as in Section 8d.

**Proposition 21 (the tie as an answer).**
(a) Heights that meet "above" in full exist exactly when no closed chain contains a strict step. *(Proposition 15 for these claims. As a statement on relations it is Suzumura's theorem (1976): a relation extends to an order exactly when no closed chain of it has a strict step. For a relation in which every pair is compared, as here, the condition is transitivity.)*
(b) Heights that meet the claims always exist. Two alternatives are on a common closed chain or not, the classes of this relation stand in a line, each class beating every lower one, and the orders with ties that meet the claims are exactly those that arise from this line of classes by putting neighbouring classes on one level. So there is a finest one, the line of classes itself, and in it two alternatives are level exactly when they lie on a common closed chain. Its top level is the top cycle (Good 1971 †; Smith 1973 †).
(c) The finest order does not change when voters or alternatives are renamed, and it depends only on which margins are positive. Whether it puts two alternatives level depends on the others: with a beating b, the two are level exactly when some chain leads back from b to a.

*Proof.* (b) Between two alternatives one of the two claims holds, so of two classes one has a claim towards the other; it cannot have claims both ways, or the two would be one class; so every member of the one strictly beats every member of the other, and this relation between classes has no closed chain, so it is a line. Heights that meet the claims are equal along a closed chain, so every class is on one level, and a class that beats another is not below it. Conversely every order with ties that has these two properties meets all claims. (a) follows: if some closed chain has a strict step, the two ends of that step are on one level in every such order; if none has, the line of classes is strict wherever a margin is positive. (c) is read off. ∎ *(Computed for three and four alternatives, all 27 and 729 patterns of signs of the margins against all 13 and 75 orders with ties, part 1 of the script. Lean, for (b), on any finite set and heights in any order: `reach_total`, `class_beats`, `finest_eq_iff`, `meets_iff_coarsening`, with the line of classes as the number of alternatives reached, and "putting neighbouring classes on one level" as a height that does not fall along that number; `top_cycle` for the top level, the least non-empty set whose members strictly beat everyone outside it; `above_iff` and `no_strict_back_iff_trans` for (a); `finest_perm` and `level_iff_back` for (c).)*

*Reading.* So a rule that may answer with a tie has heights at every profile. For the single profile nothing is left of the second level of obstruction: the cycle of three is answered by three alternatives on one level. Two things are not gained by this. The answer for a pair is no longer a matter of that pair, by (c), so it is no section of Arrow's scenario; Arrow's theorem admits ties in the outcome from the start and is not escaped by them. And a choice has still to be made within the top level. At the cycle of three with equal margins a renaming that turns the three alternatives, together with a renaming of the voters, leaves the profile as it is, so no rule that treats voters and alternatives alike can choose one of the three, and a lottery can. That is the third level, and the tie has moved the cycle there. *(Reading; the last step is the argument of *Where the Symmetry Goes*.)*

For three alternatives write x, y, z for the margins of a against b, of b against c and of c against a, as in *Equality of Voters and Alternatives*, Section 2. The *cycle cones* are the two sets in which x, y, z are all positive or all negative. Let B be the set of triples of margins at which "above" in full has no heights, and U the set at which the maximal lottery is not unique. For a rule that gives the maximal lottery where it is unique and breaks ties as in that note, U contains the ties of the criterion.

**Proposition 22 (two sets of profiles).**
(a) B is the two closed cycle cones without the origin: no margin goes against the cycle, and at least one is not zero.
(b) U is the set where some margin is zero and no alternative beats both others.
(c) So B without U is the strict cycles, the open cones. U without B is the full tie together with the profiles in which two alternatives tie and both beat the third. The two sets share the faces and edges of the cycle cones, where a beats b, b beats or ties c, and c ties a.

*Proof.* (a) By Proposition 21 (a): with three alternatives a closed chain with a strict step that is not a pair of opposite claims runs through all three. (b) If a beats both others, the condition of a maximal lottery p at a reads −p_b G_ab − p_c G_ac ≥ 0, so p is a alone. If no margin is zero and nobody beats both others, the profile is a strict cycle, where the maximal lottery is (y, z, x)/(x + y + z). There remains: a and b tie, and c does not beat both. If c beats neither, every lottery on a and b is maximal. If c beats a, then b beats c or ties it; in the first case the lotteries on a and b with p_a z ≤ p_b y are maximal, in the second all lotteries on b and c. Each time there is more than one. (c) is read off. ∎ *(Computed on all triples of margins from −3 to 3, with the maximal lotteries from a linear programme, part 2: 54 triples in B alone, 28 in U alone, 72 in both. Lean, for (b), `prop22b`, for any skew-symmetric real margins: the maximal lottery is unique exactly when no margin is zero or some alternative beats both others; `prop22a` for (a), and `prop22c_cycles`, `prop22c_ties`, `prop22c_both` for the three parts of (c), for the same margins.)*

**Proposition 23 (what equality of voters asks at a cycle).** Let L be an anonymous and neutral rule on profiles of strict rankings of three alternatives, with *settled* and *tie* as in *Equality of Voters and Alternatives*, Section 3.
(a) Two profiles have the same margins exactly when they become equal after reversal pairs are added to each. So two settled profiles with the same margins have the same lottery: on the settled profiles L is a function of the margins.
(b) At a settled cycle with three equal margins L is the uniform lottery.
(c) If every tie of L becomes settled by one ballot (condition 2 of the criterion), then every strict cycle with margins of two or more is settled or becomes a settled strict cycle by one ballot.
(d) Two rules that answer a cycle with a tie both fail the criterion. The uniform lottery on the top level is settled at every strict cycle and is not independent of clones: the cycle of three gets one third each, and with one alternative replaced by two clones the top level has four members, so the clones get one half together. A drawn voter's favourite on the top level is independent of clones, and every strict cycle is a tie for it that one ballot does not settle when the margins are two or more.

*Proof.* (a) For each of the three pairs of a ranking and its reverse let d be the number of voters with the ranking less the number with its reverse. The margins are x = d₁ + d₂ − d₃, y = d₁ − d₂ + d₃, z = −d₁ − d₂ − d₃ for the pairs of abc, acb and bac, and this map has determinant 4, so the margins determine the three differences. Two profiles with the same differences differ by whole multiples of reversal pairs. If p and p′ are settled and p + Q = p′ + Q′ with Q, Q′ balanced, then L(p) = L(p + Q) = L(p′ + Q′) = L(p′). (b) Let σ turn the three alternatives. By neutrality σp is settled and L(σp) = σL(p). The margins of σp are those of p in turned order, so the same, and by (a) L(σp) = L(p). So L(p) is left in place by the turn. (c) A ballot changes every margin by one. (d) For the first rule: it depends only on the margins. For the second: the top level as a set is independent of clones (a clone lies on a closed chain with an outsider exactly when the original did, and where the original was a class of its own, the clones' top class takes its place), so the remark on sets of winners in that note applies. Adding the pair r, r̃ gives the tops of r and of r̃ one voter more each, and for some r this changes the shares of the three tops. ∎ *(Computed: (a) for all 1716 profiles of up to seven voters, part 3; (d) for all 182 strict cycles of three to nine voters, part 4. Lean: `margins_three`, `D_of_margins`, `margins_eq_iff` and `settled_eq_of_margins` for (a), which needs neither anonymity beyond the count of ballots nor neutrality; `uniform_of_equal_margins` for (b), for every settled profile with three equal margins, the full tie included; in `lean/Loops/TieRules.lean` `prop23c` for (c), and for (d) `uniformTop_settled` and `uniformTop_not_indep` for the first rule, `drawn_indep`, `drawn_tie` and `drawn_not_settled` for the second, where the top level is shown independent of clones for any number of alternatives.)*

*What does not follow.* It is not "above" alone that fails. The maximal lottery of the signs of the margins (the bipartisan set as a lottery; Laffond, Laslier and Le Breton 1993 †) uses only which margins are positive. It is uniform on every strict cycle of three, is unique in an odd electorate †, and the lemma on clones of *Equality of Voters and Alternatives*, Section 4, uses of the margins only that clones have the same entries against every outsider, which holds for signs. So with the tie-breaker of Proposition 6 there it meets both conditions by the same proofs. *(The proofs are not written out for signs. Computed for odd electorates, where no tie-breaker is needed: unique, and the clones together keep the share of the original, on 3000 random profiles of three to nine voters with three or four alternatives, part 5.)* And nothing in Proposition 23 fixes the lottery at a settled cycle with unequal margins beyond its being a function of the margins that turns with them.

*Reading: two kinds of tie.* The tie of Proposition 16 (c) is in the answer. The data are strict, the margins may be large, no ballot removes it, and it has no size. The ties of the criterion are in the data: a margin is zero, one ballot decides it, and the answer is not a tie but has to be completed by a tie-breaker. The strict cycles are in B and not in U; two alternatives tied above a third are in U and not in B. So the exceptions of the criterion are not places where the bit of Proposition 16 (c) is decided. What joins the two is Proposition 23: the criterion forbids a rule to turn the first kind into the second. A rule that takes the level of a cycle for something to be handed on, to a count of the alternatives or to a drawn voter, loses one of the two equalities. A rule that passes divides the level by the margins themselves, and the cycle is then no tie for it at all; the maximal lottery does this with the sizes of the margins, which is what the obstruction as a bound does not have. On the faces of the cycle cones both kinds are present at once: there the maximal lotteries are the segment between the lottery of the cycle and the alternative that wins on the other side (*Equality of Voters and Alternatives*, Section 2). *(Reading.)*

## 9. What is not covered

- Arrangements in which a variable lies in three or more contexts are taken up in Section 8a for sums. Not covered there: a formula for the loss when the least miss cannot be spread evenly, the converse for turns, values that are not a field, and amplitudes.
- Relations in place of sums, beyond Sections 8b, 8d and 8e: relations that are neither sums nor bounds.
- A scenario of the same relation outside Arrow's: the joins of electorates at eight voters, where every loop closes and three arms that meet in one join do not (*Covers and Division*, Section 4a). Tests in the manner of the table for such figures.
- The product of a claim with itself as an arrangement (Section 8c, end). The degree and the totals are one notion as cycles read against claims (Section 8c); that one voter carries the degree is not a fact about totals.

## References

How far each was read is said in brackets. † cited from memory, not looked up.

- Alon, N. (2006). Ranking tournaments. *SIAM Journal on Discrete Mathematics* 20, 137–142. †
- Arkhipov, A. (2012). Extending and characterizing quantum magic games. arXiv:1209.3819. [Definitions and the statements of the main theorems.]
- Caprara, A. and Fischetti, M. (1996). {0, 1/2}-Chvátal–Gomory cuts. *Mathematical Programming* 74, 221–235. †
- Chvátal, V. (1973). Edmonds polytopes and a hierarchy of combinatorial problems. *Discrete Mathematics* 4, 305–337. †
- Cuninghame-Green, R. A. (1979). *Minimax Algebra*. Lecture Notes in Economics and Mathematical Systems 166. Springer. †
- de Boutray, H., Holweck, F., Giorgetti, A., Masson, P.-A. and Saniga, M. (2022). Contextuality degree of quadrics in multi-qubit symplectic polar spaces. *Journal of Physics A* 55, 475301. †
- Dokow, E. and Holzman, R. (2010). Aggregation of binary evaluations. *Journal of Economic Theory* 145, 495–511. †
- Gogioso, S. (2019). Fantastic quantum theories and where to find them. Preprint, *Applied Category Theory 2019*. [Seen in a search summary.]
- Good, I. J. (1971). A note on Condorcet sets. *Public Choice* 10, 97–101. †
- Jiang, X., Lim, L.-H., Yao, Y. and Ye, Y. (2011). Statistical ranking and combinatorial Hodge theory. *Mathematical Programming* 127, 203–244. arXiv:0811.1067. [Abstract.]
- Karp, R. M. (1978). A characterization of the minimum cycle mean in a digraph. *Discrete Mathematics* 23, 309–311. †
- Laffond, G., Laslier, J.-F. and Le Breton, M. (1993). The bipartisan set of a tournament game. *Games and Economic Behavior* 5, 182–201. †
- Motzkin, T. S. (1936). *Beiträge zur Theorie der linearen Ungleichungen*. Dissertation, Basel. †
- Okay, C., Roberts, S., Bartlett, S. D. and Raussendorf, R. (2017). Topological proofs of contextuality in quantum mechanics. *Quantum Information and Computation* 17, 1135–1166. arXiv:1701.01888. [Extracts; the square on a torus.]
- Okay, C. and Raussendorf, R. (2020). Homotopical approach to quantum contextuality. *Quantum* 4, 217. arXiv:1905.03822. [Introduction and the statement of Theorem 4.6.]
- Sato, K. and Yamamoto, Y. (2009). A study on linear inequality representation of social welfare functions. *Journal of the Operations Research Society of Japan* 52, 112–130. [Abstract, introduction and Example 5.8.]
- Sethuraman, J., Teo, C. P. and Vohra, R. V. (2003). Integer programming and Arrovian social welfare functions. *Mathematics of Operations Research* 28, 309–326. †
- Slater, P. (1961). Inconsistencies in a schedule of paired comparisons. *Biometrika* 48, 303–312. †
- Smith, J. H. (1973). Aggregation of preferences with variable electorate. *Econometrica* 41, 1027–1041. †
- Suzumura, K. (1976). Remarks on the theory of collective choice. *Economica* 43, 381–390. [Not read; the extension theorem as stated in Bossert, Cato and Kamaga (2023), *Social Choice and Welfare*, and other secondary sources.]
- *Loops of Relations*; *Loops inside a System*; *Numbers on Loops*; *Agreement between Views*; *Where the Fixed Point Goes*; *How Cycles Compose*; *Equivariant Obstructions*; *The Global Form*; *A Ladder of Lost Properties*; *Contextuality and Symmetry*; *How Cycles Compose*; *Where the Fixed Point Goes*; *Theorem 5 for any number of alternatives* (working notes, this repository).
