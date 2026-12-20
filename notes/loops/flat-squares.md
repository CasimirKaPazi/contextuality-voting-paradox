# Flat Squares: What a Product of Loops Keeps

*Working note for key question K3 of the roadmap, of whose remainder it takes "products of loops". Two arguments in the notes rest on squares. In the proof of the Gibbard–Satterthwaite theorem from the winding, a strategy-proof rule has no winding around the square made of one step of one voter and one step of another, and from this each voter has a winding of her own (*The Global Form*, Section 7; *Loops inside a System*, Section 9). In the division of a game, the part that goes around vanishes exactly when the gains add up to zero around every square of two participants' changes (*The Three Parts of a Game*, Proposition 8). This note states the one lemma behind both, says what the squares measure when they are not flat, and says where the lemma stops: it is a statement about steps that are numbers, and fails for steps that are permutations of a set of values. Lotteries repair the failure when the squares are flat, at a price that is a number (Section 4).*

## 1. The lemma

Let there be finitely many *factors*, each a connected graph: the rankings of one voter with the swaps of neighbours as edges, or the choices of one participant with every pair as an edge. A *place* names a point in every factor. A *step* changes the point of one factor along an edge, the others staying; we speak of the *context* of the step for the points of the others. To every step a number f is given, a whole number or a real one, with the step back given the negative.

A *square* is made of an edge a → a′ in one factor and an edge b → b′ in another, in a context for the rest: the four steps (a, b) → (a′, b) → (a′, b′) → (a, b′) → (a, b). Its *sum* K is the sum of f over the four steps. The squares are *flat* if every K is zero. For a closed path γ in one factor and a context c, the *total* T_γ(c) is the sum of f over the steps of γ taken in the context c.

**Proposition 1 (the strip).** Let γ be a closed path in the factor i, and let the context change by one step b → b′ of another factor. Then T_γ(b) − T_γ(b′) is the sum of K over the squares made of the steps of γ and the step b → b′. *(Proved.)*

*(Lean, `strip`.)* *Proof.* Add the sums of these squares. Each square contributes its step of γ in the context b, its step of γ backwards in the context b′, and the two steps b → b′ and back at the two ends of the step of γ. Since γ is closed, every step b → b′ occurs once in each direction. ∎

**Proposition 2 (flat squares).** Let the squares be flat.
(a) The total of a closed path in one factor does not depend on the context.
(b) The sum of f around any closed path is the sum, over the factors, of the totals of the paths it traces in each factor.
(c) f is the difference of a function on the places, f(s → s′) = φ(s′) − φ(s), exactly when the total of every closed path in every factor is zero.
(d) A closed path that goes once around a given closed path in each factor, in any order of the steps, has the sum of the totals.
*(Proved; Lean, `context`, `sum_factors` and `potential_iff` in `lean/Loops/FlatProducts.lean`; standard: it is the statement that the first cohomology of a product is the sum of those of the factors, with the squares as the faces that join them.)*

*Proof.* (a) Proposition 1 and the connectedness of the factors. (b) A flat square says that a step of i followed by a step of j has the same sum as the step of j followed by the step of i. So the steps of a closed path can be sorted by factor without changing the sum. The steps of each factor then form a closed path in that factor, in some context, and by (a) the context does not matter. (c) If f is a difference, every closed path has sum zero. Conversely, by (b) every closed path has sum zero, and φ is the sum of f along any path from a fixed place. (d) is a case of (b). ∎

So flat squares say that the factors do not interfere: what each factor's loops carry is its own, and the whole carries the sum.

## 2. The cases

**The winding of a voter.** Factors: for each voter the hexagon of the rankings of three alternatives. The outcome of a rule moves on the triangle of the alternatives, and f is the step of the outcome, +1, 0 or −1. The total of a voter's hexagon is three times her winding. A strategy-proof rule has flat squares (*The Global Form*, Lemma 5, "Squares": of the four steps at most two go the same way). So by Proposition 2 (a) the winding of a voter does not depend on the others' reports, and by (d) the windings add up to that of the staircase in which the voters take each step in turn, which under unanimity follows the common top once around. That is Lemma 5 there. *(Checked in Lean as a case of Proposition 2, `lean/Symmetry/FlatVoters.lean`: `flat_of_sp`, `W3_step`, `closed_sum`; that the staircase follows the common top is in `lean/Symmetry/GlobalFormSP.lean`.)* What is special to strategy-proofness beyond flat squares is Lemma 6, that a winding is 0 or 1; with it, one voter has the whole.

For a rule that is not strategy-proof the squares need not be flat, and Proposition 1 says by how much a voter's winding changes when another voter moves: by a third of the sum over the six squares of the strip. For two voters, Borda's rule and plurality, with ties broken by the alphabet, each have two squares of the 36 that are not flat, and a voter's winding is 1 in two neighbouring contexts of the other voter and 0 in the four others: the two squares are where it changes. *(Computed, `scripts/contextuality/flat_squares.py`, with the strip on 2000 random rules and the flat squares of the strategy-proof rules that depend on the two tops.)*

**Real degrees.** For a lottery-valued rule that is strategy-proof in the sense of stochastic dominance, f is the signed probability moved at a step, and the squares are flat (*The Global Form*, Section 7, "Real degrees"). The same two statements follow: a degree for each voter, and degrees that add up to one under unanimity.

**Games.** Factors: for each participant her choices, every pair an edge. f is the gain of the participant who changes. Within one factor the gains telescope, so every total is zero whatever the squares do. Proposition 2 (c) then says: the gains are the differences of one function exactly when the squares are flat. This is the criterion of Monderer and Shapley (1996) for a game to have a potential, and Proposition 8 (a) of *The Three Parts of a Game*. By Proposition 1 with zero on the left, the sums K of a game add up to zero over every strip, which is a condition on which tables of numbers can be the squares of a game.

| | factor | f | totals of the factors | squares |
|---|---|---|---|---|
| strategy-proof rule | a voter's rankings | step of the outcome | the windings: 0 or 1, adding up to 1 | flat |
| strategy-proof lottery rule | the same | probability moved | the degrees: adding up to 1 | flat |
| game with a potential | a participant's choices | her gain | zero | flat |
| any game | the same | her gain | zero | their means are the part that goes around |
| rule that is not strategy-proof | a voter's rankings | step of the outcome | depend on the others | their strips are the dependence |

So the two halves of the notes meet in the lemma from opposite sides. A game has nothing on the loops of its factors, and everything that goes around in it sits on squares. A strategy-proof rule has nothing on its squares, and everything that goes around in it sits on the loops of its factors, where it cannot be divided. *(The table is a summary of the statements above.)*

## 3. Where the lemma stops

Proposition 2 (c) tests the factors one at a time. That is right for steps that are numbers and wrong for steps that act on a set of values.

Let every step carry a one-to-one map of a finite set of values, and let the squares be flat: going around a square gives the identity. For two factors that are loops this is the torus of *More than Loops*, Section 1a: the two loops have monodromies m and n that commute, and a section is a value that both leave in place. Each can have a section while they have none in common (Proposition 1a (a) there: four values, m exchanges the first two, n the last two).

**Proposition 3.** With steps that are numbers, the monodromy of a loop is the shift x ↦ x + T by its total, and a shift that leaves one value in place is the identity. So a loop with a section carries nothing, and a product with flat squares has a section exactly when each factor's loops have one. With steps that are one-to-one maps of a set, a map can leave a value in place without being the identity, and the conclusion fails. *(Proved; immediate from Proposition 2 and the example cited.)*

In the words of *The Line and the Circle*: the lemma holds on the line, where the monodromy is a slide, and a slide that rests anywhere rests everywhere. Gibbard's theorem from the winding and the potential of a game are both statements on the line. The common section that can fail on a torus is a matter of turns and exchanges, where resting somewhere says little about the rest.

## 4. Steps that are channels: lotteries on a product

Section 3 leaves a product of loops without a common section where each loop has one. On a single loop a lottery repairs the missing section: a product of channels always leaves some lottery in place, and that lottery is a model (*Runs, Models and Grounds of a Loop*, Proposition 5). The question is whether the same holds on a product.

Take two loops through one root, with every step a channel, and write M and N for the products of the channels around the first and the second, both channels on the values of the root. As on a loop, lotteries at all places with the tables they give form a model exactly when the lottery at the root is left in place by every closed way, here by M and by N. The squares are *flat* if going around a square is the same channel either way, which makes MN = NM.

**Proposition 4 (models on a product).**
(a) With flat squares a model exists: commuting channels have a lottery that both leave in place. If π is left in place by M, the average of π, πN, πN², … is left in place by both.
(b) For steps that are one-to-one maps m and n, the models are the mixtures of the uniform lotteries on the orbits of the group that m and n generate. So the product of Section 3 without a common section has models, as a loop without section has.
(c) Without flat squares there may be none: let M send every value to one value and N every value to another.
(d) For one-to-one maps and a model π, the noncontextual fraction of the product is the weight f of the values that both leave in place, and that of each loop alone is the weight f₁, f₂ of the values that its map leaves in place. So

  f₁ + f₂ − 1 ≤ f ≤ min(f₁, f₂),

and both bounds are reached. Where the loops have no common section, f₁ + f₂ ≤ 1: a model can make either loop noncontextual, at the price of making the other strongly contextual, and what the two can have together is one.
(e) The same with channels at the root, all other steps being copies: f = Σ_x π(x) min(M(x, x), N(x, x)), against f₁ = Σ_x π(x) M(x, x) and f₂ = Σ_x π(x) N(x, x), and the bounds of (d) hold.
*(Proved; (a) is the theorem of Markov and Kakutani in its finite case, which* Where the Fixed Point Goes, *Section 3, has in its fourth row. Computed, `scripts/contextuality/torus_models.py`: (a) on 200 pairs of commuting channels; (d) on 300 pairs of commuting permutations, the lower bound reached in 259 and the upper in 239; (e) by linear programming on a torus of 3 × 3 variables in 12 cases. Lean: (a), for any finite family of channels that commute in pairs, (b) for what a map leaves in place, and (c), in `lean/Loops/CommutingChannels.lean`; (d) in `lean/Loops/TorusFraction.lean`, with the fractions as the largest weights below the model; (e) in `lean/Loops/CopiesFraction.lean`.)*

*Proof.* (a) The averages of π, πN, …, πN^(k−1) are lotteries, each left in place by M since πN^j M = πM N^j = πN^j, and moved by N by at most 2/k; a limit of them is left in place by both. (b) A lottery left in place by both maps is constant on every orbit. (c) A lottery left in place by M sits on the one value and by N on the other. (d) With maps for channels a global assignment inside the supports is a common section, fixed by its value at the root, and its weight is at most π of that value; the single loops are the case of *Runs, Models and Grounds*, Section 4. The bounds are those for the weight of the intersection of two sets; for the example of Section 3, π with weight a on the first two values and 1 − a on the last two has f₁ = 1 − a, f₂ = a, f = 0. (e) The copies force one value at all places, and a constant assignment x has weight at most π(x) M(x, x) and π(x) N(x, x). ∎

So the answer is yes with a condition and a price. With flat squares, lotteries give a product of loops a point left in place one level up, as they do for a loop; the family of ways around is commutative, and that is what the lemma on a point left in place needs. Without flat squares the family need not have one. And where there is no common section, the model exists but cannot be noncontextual on both loops: the sum of the two fractions is the number that the missing common section costs. This gives the fourth row of the table of *Where the Fixed Point Goes*, a family without a common fixed point, a number in the commuting case: 1 + f − f₁ − f₂ is at least zero, and it is the weight on which the loops cannot both rest. *(The last sentence is a reading of (d).)*

For channels on every step and not only at the root, the noncontextual fraction of a loop is not a function of the product M alone (*Runs, Models and Grounds*, Theorem 6 and the remark on memory), and (e) does not cover that case.

## 5. The squares that are not flat, as a measure

*The Three Parts of a Game*, Section 6, found that the size of the part that goes around depends on the standpoint, and that the sums around squares do not. This section asks what the squares measure, for games and for rules.

**Games.** Let κ be the largest size of a sum K around a square. It is zero exactly when the game has a potential.

**Proposition 5 (changes that cannot go around).** (a) In a game of two participants with κ > 0, every closed path of single changes has a change that gains less than κ/2. So play by single changes that each gain at least κ/2 ends, at a profile at which no change gains that much.
(b) With n participants the same holds with (n − 1) κ in place of κ/2.
(c) A square reaches κ/4, in the game with two choices in which one wants to match and the other not; the game with three or more choices in which one wants to match and the other to be one ahead reaches κ/3.
*(Proved; computed, `scripts/contextuality/flat_squares.py`: on 3000 random games of two participants the largest gain that goes around was at most 0.24 κ, and the cyclic games give the values of (c). Whether a value between κ/3 and κ/2 is reached is not known. Lean: (a) for any path and (b) for any number of participants, in `lean/Loops/GainingPaths.lean`. The statement is of the kind of the near-potential games of Candogan, Ozdaglar and Parrilo (2013), where the distance to the nearest game with a potential bounds what play by improving changes can do; that paper is cited from memory and was not reread, and for two participants κ and the largest difference in gains from a nearest such game bound each other within a factor of four.)*

*Proof.* (a) Changes of the same participant that follow one another add up to one change, and if each gains at least g > 0 so does the sum. So let the path alternate: (a₁, b₁) → (a₂, b₁) → (a₂, b₂) → … → (a₁, b_k) → (a₁, b₁), with 2k changes. Replacing the first two changes by (a₁, b₁) → (a₁, b₂) → (a₂, b₂) alters the sum by one square, and then two changes of the first participant follow one another and add up. So the sum around the path is the sum of k − 1 squares, at most (k − 1) κ. If every change gained g or more, 2kg ≤ (k − 1) κ. (b) Fix a profile s⁰ and let φ(s) be the sum of the gains along the way from s⁰ to s that changes the participants' choices in turn. A change of participant i differs from the change of φ by the squares that carry it past the later participants, at most n − 1 of them. So changes that each gain more than (n − 1) κ raise φ. (c) By computing. ∎

For the votes among three sides of *The Three Parts of a Game*, with utilities between 0 and 1, κ is 3 under plurality with a cycle and 2 with two ends and a middle, and zero in the four other cases. No change can gain more than 1 there, so (b) says nothing for these games: the number orders the two cases as the cycles of improving changes do (four profiles on such a cycle in the first, none in the second), and the bound is too weak to explain it.

**Rules.** For rules on rankings the count of squares that are not flat is a measure of something else than manipulation.

**Proposition 6.** For a rule of two voters on three alternatives, call a step *open to manipulation* if the outcome changes at it otherwise than from the alternative lowered to the alternative raised.
(a) Such a step is a profile at which the voter gains by reporting the neighbouring ranking, or the neighbouring profile at which she gains by reporting this one.
(b) A square that is not flat has a step open to manipulation, so the squares that are not flat number at most twice such steps.
(c) The converse fails altogether: the rule that takes the first voter's second choice has no square that is not flat and 18 of its 72 steps open to manipulation.
*(Proved; Lean, `open_iff`, `flat_of_closed`, `count` and `second` in `lean/Symmetry/FlatOrOpen.lean`, with the numbers for Borda's rule and plurality; (b) from the lemma on squares of* The Global Form *and each step lying in two squares; computed in the same script: (b) on 3000 random rules; Borda's rule with ties by the alphabet has 2 squares not flat and 14 steps open to manipulation, plurality 2 and 4.)*

So flat squares do not say that a rule is close to strategy-proof. They say that the voters do not interfere: each has a winding of her own. A rule in which one voter decides badly has flat squares. What the squares count is the places where one voter's winding depends on another's report, which by Section 2 is where the degree stops being a number of the voter. For a measure of manipulation the steps themselves are the thing to count, and that is the known count of manipulable profiles.

*In sum.* For games the squares give a number that needs no standpoint, with a theorem for two participants and a weak one beyond. For rules they measure interference between voters and not manipulation. In neither case is the number a replacement for the two shares that *The Three Parts of a Game* proposed for thread T7: it says how far a procedure is from having a potential, in units of payoff, and nothing about the part without strategic effect.

## 6. What is not shown

- Proposition 2 is standard and is not claimed as new; what is noted is that Lemma 5 of *The Global Form* and the criterion for a potential are its two cases, with the roles of loops and squares exchanged.
- Which tables of sums K occur as the squares of a game, beyond the condition on strips. The best constant in Proposition 5 (a), between 1/3 and 1/2, and a bound for three or more participants that says something for the votes among three sides.
- For more than three alternatives the factor is not a loop but the sphere of rankings, and the degree is a total over faces (*More than Loops*); the lemma for products of spheres, where the squares become products of a line with a face, is not written. The reduction to triples makes it unnecessary for the theorem.
- For channels on every step of a product, the noncontextual fraction and its relation to those of the factors, beyond Proposition 4 (e); the analogue of Theorem 6 of *Runs, Models and Grounds* for a product, as the largest probability that a run returns on both loops. Steps that are relations: whether commuting relations that can be run have a model.

## For Lean

`lean/Loops/FlatSquares.lean`, for two factors and steps with values in any commutative group. Proposition 1 (`strip`), as an identity that needs no edges and no negative for the step back. Proposition 2 (a) relative to two graphs (`total_eq_of_flat`: flat squares of edges, a loop along edges, contexts joined by a path). Proposition 2 (c) where every pair is an edge, with "steps add up within a factor" for "every total is zero" (`exists_potential_iff`), and from it the criterion for games of two participants in both directions (`game_potential_iff`). `lean/Loops/FlatProducts.lean`: Proposition 2 for any number of factors with any edges, by sorting the steps (`sort`, `sum_factors`, `context`, `potential_iff`); a step back need not carry the negative, and for (c) every place has to be reachable from every other along the edges. `lean/Loops/FlatSquaresBound.lean`, for two participants: of Proposition 5, the function of the proof of (b), which the second participant's gain changes exactly and the first's up to one square (`gain₂_eq`, `gain₁_eq`), so that changes each gaining more than κ cannot return and end (`not_closed_improving`, `improving_ends`); of (a), the sum of the gains around a closed alternating path as the sum of k − 1 named squares (`walk_altPath`), with 2kg ≤ (k − 1)κ and no such path with every change gaining κ/2 or more (`two_mul_le_of_alt`, `not_all_half_of_alt`). `lean/Loops/GainingPaths.lean` has (a) for any path of single changes (`two_no_return`, `two_ends`), without reducing it to an alternating one: let D(a, b) be the gain of the first participant from the start a₁ to a at b₁, plus the gain of the second from b₁ to b at a. A change of the second moves D by its gain; changes of the first that follow one another are one change, and move D by their gain up to one square, and exactly so at b₁. So D is at least g after every change of the second and positive whenever the path is back at b₁. The same file has (b) for any number of participants (`phi_step`, `many_no_return`, `many_ends`). Of Proposition 4 (d) only the arithmetic of the bounds (`fixWeight_lower`, `fixWeight_le_left`, `fixWeight_le_right`, `fixWeight_sum_le_one`): that the three weights are the noncontextual fractions is in `lean/Loops/TorusFraction.lean`: for one-to-one maps on any connected system of places the fraction is the weight of the values at the root from which a section starts (`fraction`), and on a product of two loops with flat squares these are the values that both maps leave in place (`torus_section`, `torus_fraction`, `torus_bounds`). `lean/Loops/CommutingChannels.lean` has Proposition 4 (a) to (c) (`common`, `common_two`, `rest_perm`, `none`). `lean/Loops/CopiesFraction.lean` has Proposition 4 (e) for any places joined by copies (`fraction`, `bounds`), where M and N need not commute. `lean/Symmetry/FlatOrOpen.lean` has Proposition 6. Not in Lean: Proposition 3, Proposition 5 (c).

## References

- Candogan, O., Ozdaglar, A. and Parrilo, P. A. (2013). Near-potential games: geometry and dynamics. *ACM Transactions on Economics and Computation* 1(2), article 11. Cited from memory, not reread.
- Monderer, D. and Shapley, L. S. (1996). Potential games. *Games and Economic Behavior* 14, 124–143. For the criterion by closed paths of four steps; cited from memory of its Theorem 2.8 and Corollary 2.9, not reread.
- *The Global Form*; *Loops inside a System*; *More than Loops*; *The Three Parts of a Game*; *The Line and the Circle*; *Runs, Models and Grounds of a Loop*; *Where the Fixed Point Goes* (working notes, this repository).
