# Flat Squares: What a Product of Loops Keeps

*Working note for key question K3 of the roadmap, of whose remainder it takes "products of loops". Two arguments in the notes rest on squares. In the proof of the Gibbard–Satterthwaite theorem from the winding, a strategy-proof rule has no winding around the square made of one step of one voter and one step of another, and from this each voter has a winding of her own (*The Global Form*, Section 7; *Loops inside a System*, Section 9). In the division of a game, the part that goes around vanishes exactly when the gains add up to zero around every square of two participants' changes (*The Three Parts of a Game*, Proposition 8). This note states the one lemma behind both, says what the squares measure when they are not flat, and says where the lemma stops: it is a statement about steps that are numbers, and fails for steps that are permutations of a set of values.*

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
*(Proved; standard: it is the statement that the first cohomology of a product is the sum of those of the factors, with the squares as the faces that join them.)*

*Proof.* (a) Proposition 1 and the connectedness of the factors. (b) A flat square says that a step of i followed by a step of j has the same sum as the step of j followed by the step of i. So the steps of a closed path can be sorted by factor without changing the sum. The steps of each factor then form a closed path in that factor, in some context, and by (a) the context does not matter. (c) If f is a difference, every closed path has sum zero. Conversely, by (b) every closed path has sum zero, and φ is the sum of f along any path from a fixed place. (d) is a case of (b). ∎

So flat squares say that the factors do not interfere: what each factor's loops carry is its own, and the whole carries the sum.

## 2. The cases

**The winding of a voter.** Factors: for each voter the hexagon of the rankings of three alternatives. The outcome of a rule moves on the triangle of the alternatives, and f is the step of the outcome, +1, 0 or −1. The total of a voter's hexagon is three times her winding. A strategy-proof rule has flat squares (*The Global Form*, Lemma 5, "Squares": of the four steps at most two go the same way). So by Proposition 2 (a) the winding of a voter does not depend on the others' reports, and by (d) the windings add up to that of the staircase in which the voters take each step in turn, which under unanimity follows the common top once around. That is Lemma 5 there. What is special to strategy-proofness beyond flat squares is Lemma 6, that a winding is 0 or 1; with it, one voter has the whole.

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

## 4. What is not shown

- Proposition 2 is standard and is not claimed as new; what is noted is that Lemma 5 of *The Global Form* and the criterion for a potential are its two cases, with the roles of loops and squares exchanged.
- Which tables of sums K occur as the squares of a game, beyond the condition on strips, and whether a measure of how far a procedure fails to settle can be made of them (thread T7 of the alignment roadmap).
- For more than three alternatives the factor is not a loop but the sphere of rankings, and the degree is a total over faces (*More than Loops*); the lemma for products of spheres, where the squares become products of a line with a face, is not written. The reduction to triples makes it unnecessary for the theorem.
- Steps that are relations, or channels, on a product: when a product of loops with a model in each factor has a model. For lotteries on a torus of commuting one-to-one maps the uniform lottery is left in place by both; for channels in general nothing is shown.
- Where the squares that are not flat lie for a rule, and whether their number or place says how far the rule is from strategy-proof, beyond the two examples.

## For Lean

`lean/Loops/FlatSquares.lean`, for two factors and steps with values in any commutative group. Proposition 1 (`strip`), as an identity that needs no edges and no negative for the step back. Proposition 2 (a) relative to two graphs (`total_eq_of_flat`: flat squares of edges, a loop along edges, contexts joined by a path). Proposition 2 (c) where every pair is an edge, with "steps add up within a factor" for "every total is zero" (`exists_potential_iff`), and from it the criterion for games of two participants in both directions (`game_potential_iff`). Not in Lean: Proposition 2 (b) and (d), (c) for graphs in general, more than two factors, Proposition 3.

## References

- Monderer, D. and Shapley, L. S. (1996). Potential games. *Games and Economic Behavior* 14, 124–143. For the criterion by closed paths of four steps; cited from memory of its Theorem 2.8 and Corollary 2.9, not reread.
- *The Global Form*; *Loops inside a System*; *More than Loops*; *The Three Parts of a Game*; *The Line and the Circle* (working notes, this repository).
