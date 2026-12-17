# How Cycles Compose

*Working note for thread C and key question K3 of the roadmap. A tie is a question between two alternatives, a Condorcet cycle one between three, and larger structures are composed of these in several ways. The note separates the questions that were one in "what replaces the circle of rankings beyond three alternatives", says where the repository has polytopes for each (Section 1), and goes through the ways in which cycles of three compose in tournaments with up to seven alternatives (Sections 2 to 4). The statements marked as proved are short; those named are checked in Lean, `lean/Loops/CyclesCompose.lean`. The computations are in `scripts/topology/cycles_compose.py`.*

## 1. Three questions and their polytopes

**Where is the obstruction?** In the cycle of three. A tournament is a ranking exactly when it has none (standard), so nothing larger is needed to find a paradox.

**What replaces the circle of rankings?** The sphere. For m alternatives the rankings are the corners of the permutohedron, whose boundary is a sphere of dimension m − 2. Its 2-faces are hexagons, the Condorcet loops of the triples, and squares, two independent swaps, and there are no others (*Equivariant Obstructions*, Section 6.5a). Much of what the winding does for three alternatives is done there by degrees. For four alternatives every rule that is local and unanimous is a dictatorship; for more it is proved for two voters and open for three or more. What has not been carried over is the other half of *Loops inside a System*, a program that goes around and returns to its start: on a sphere there is no single way around.

**How do cycles compose?** This has no single answer, and is the subject here.

The polytopes of the repository belong to these questions as follows.

| Polytope | What its corners are | What it answers | Where |
|---|---|---|---|
| Simplex of alternatives | alternatives; an edge is a pair, a triangle three | a maximal lottery lives on a face: a point, a triangle, a face with five corners, … | *The Global Form*, Section 3a; *Equality of Voters and Alternatives*, Section 5 |
| Permutohedron | rankings | the space of one voter's ballots; degrees in place of windings | *Equivariant Obstructions*, Section 6; the ballot polytope of Borda's rule in *The Ballot Polytope* |
| Cross-polytope of comparisons | ordered pairs; its facets are the tournaments | which comparisons go together; for three alternatives an octahedron whose two cyclic faces are the Condorcet cycles | *Cycles and Twists*, Proposition 6 |
| Polytope of the models of a loop | sections, of the loop or of its covers | contextual corners are the cycles that close after two or more turns | *Covers and Division* |
| Ballot polytope | ballots that can be a best reply | what a voter can say under strategy | *The Ballot Polytope* |

In the first, a tie between two alternatives is an edge and a Condorcet cycle a triangle with the lottery inside. With no ties among the margins of an odd electorate the maximal lottery is unique and carried by an odd number of alternatives, so by a face of even dimension: the edge appears only at a tie.

## 2. Nested, tied and glued

**Nested.** A cycle takes the place of one alternative of another cycle. All members of a nested set stand alike to every alternative outside. This is the composition that independence of clones is about.

**Tied.** Two cycles stand side by side and a choice between them is needed. There are two forms.

- *Apart.* Let a, b, c and d, e, f be two cycles with equal margins inside each, and let every comparison between the two groups be tied. The maximal lotteries are the mixtures of the uniform lotteries on the two cycles, and no others. *Proof.* Such a mixture has margin zero against everything. Conversely, all margins have zero row sums, so a maximal lottery has margin exactly zero against each alternative, and inside one cycle this makes its three weights equal. ∎ So the solutions form a segment, as at a tie between two alternatives, and its ends are the centres of two triangles.
- *Overlapping.* Among four alternatives two cycles can share a pair and be tied although no comparison is. The condition is that the Pfaffian of the four vanishes, m_ab m_cd − m_ac m_bd + m_ad m_bc = 0, and the maximal lotteries are again a segment with a cycle at each end (*Equality of Voters and Alternatives*, Section 5). For larger even sets the same condition gives ties of higher order.

So deciding between cycles is a tie one level up: what is tied is two triangles and not two points.

**Glued.** Two cycles share a pair that is decided. Take every cycle of three as a triangle and glue them along shared pairs. The result is a complex, and it can have a form that no single triangle has. The next two sections are about this case.

## 3. The surfaces

*(Computed for all tournaments up to renaming, unless marked.)*

| Alternatives | Tournament | The cycles of three form |
|---|---|---|
| 3 | the cycle | a triangle |
| 4 | the only one that is strong | a disc of two triangles |
| 5 | in a circle, each beats the next two | a Möbius band of five triangles, with every pair |
| 6 | a cycle with a pair at each place | a sphere: the octahedron, with eight triangles |
| 6 | the tournament of seven below, less one alternative | a torus with a hole, with every pair |
| 7 | in a circle, each beats those 1, 2 and 4 places on | a torus of 14 triangles, with every pair |

*Strong* means that every alternative can be reached from every other along the direction of beating. With up to seven alternatives these are, with some discs and one annulus, all the strong tournaments whose cycles form a surface. In the others some pair lies in three or more cycles, or the triangles meet in single points.

**The octahedron** is nested: the two alternatives of a pair stand alike to the rest, and each triangle takes one from each pair. Its maximal lottery uses three alternatives, one from each pair. So nesting gives a sphere, on which every loop can be filled.

**The Möbius band** is the first case of something new. Two cycles that share a pair run through it in the same direction, so as discs they turn against each other. Around the ring of five cycles this cannot be kept up, since five is odd. Read "the next cycle turns the other way" as a sentence, and the ring is a Liar of length five, made of Condorcet cycles. *(The last sentence is a reading.)*

**The torus of seven.** In this tournament every two alternatives have a common superior, and it is the smallest with this property (known; the property is checked in Lean, `seven_common`). It is not nested, and its maximal lottery is uniform on all seven. The 14 cycles fall into two classes of seven, and each class has every pair exactly once, so each is a Fano plane. Every shared pair joins one cycle of each class.

**Proposition 1.** If in a tournament with at least two alternatives every pair lies in exactly two cycles of three, there are seven alternatives.

*Proof.* Let x beat d others. Each of these pairs lies in two cycles, so 2d cycles pass through x. Counted by the pairs in which x is beaten, they are twice the number of those that beat x. So x beats as many as beat it, and d is the same for all. The d alternatives that x beats themselves beat d each, d² in all: d(d − 1)/2 among themselves, and 2d among those that beat x, one for each cycle through x. So d² = d(d − 1)/2 + 2d, hence d = 3. ∎ *(Lean, `seven_only`.)*

By the computation the tournament of seven is then the only one. So a closed surface that uses every pair occurs once among all tournaments.

## 4. Do the new loops say anything?

On the Möbius band and on the torus there are loops that no triangles fill. Such a loop is a way around through the majority relation that is not composed of Condorcet cycles of three. Can it carry an obstruction that no cycle of three shows?

To ask this, put a condition on every pair, "the same" or "not", as for the Liar, or more generally a shift. A loop closes if its shifts add up to nothing.

**Proposition 2.** (a) If the conditions close on every triple, transitive ones included, they close around every loop.
(b) With five alternatives, each beating the next two, put "not" on the steps of two and "the same" on the steps of one. Every cycle of three has two steps of two and one of one, so it is consistent. The loop 0, 2, 4, 1, 3 has five nots and is a Liar.
(c) In the tournament of seven, put "not" on the steps 1 and 2 and "the same" on the step 4. Every cycle of three has one step of each kind, so it is consistent. The loop 0, 1, …, 6 has seven nots and is a Liar.

*Proof.* (a) Fix one alternative o and give each x the shift from o to x. The triple o, x, y says that the shift from x to y is the difference of their values. (b) and (c) are counts. ∎ *(Lean, `closes_on_triples`, `five_cycles`, `five_loop`, `seven_cycles`, `seven_loop`.)*

With fewer than five alternatives there is no such case. Beyond that it is the rule. *(Computed; a loop that no cycles of three fill, in the complex they form, exists exactly when such conditions do, and none of the cases has torsion at the primes up to 7.)*

| Alternatives | strong tournaments | with a loop that no cycles of three fill |
|---|---|---|
| 3 | 1 | 0 |
| 4 | 1 | 0 |
| 5 | 6 | 3 |
| 6 | 35 | 25 |
| 7 | 353 | 323 |

So the answer depends on the contexts. If only the Condorcet cycles are looked at, each can be consistent and the whole be a Liar, from five alternatives on. If every triple is looked at, nothing is hidden, and this is the sense in which three is enough. In voting all triples are there, since every pair is compared with every third alternative. Where only some comparisons are made, as on a network, the larger loops can matter. *(The last two sentences are a reading.)*

This sorts the answers of Section 1. The obstruction needs only three, if every three are seen together. The composition has forms of its own, and they are seen in which lotteries rest, which choices between cycles arise, and which loops exist that no small cycle fills.

## 5. What is open

1. **Ties between cycles in the glued case.** At which margins on the tournament of seven does the uniform lottery give way to smaller cycles, and to which? The walls are the Pfaffians of its groups of four and six.
2. **Larger tournaments in which every k alternatives have a common superior.** For k = 2 the cycles form a torus at the smallest size. Whether the next ones have a form as plain is not known here. The smallest for k = 3 has 19 alternatives †.
3. **A program on a surface.** A loop inside a system was a program applied to itself. On a torus there are two independent ways around, and it is open whether two commuting loops inside one system say more than each alone.
4. **More than two voters and five or more alternatives** for the sphere: Conjecture 13 of *Equivariant Obstructions*.

## References

- Govc, D., Levi, R. and Smith, J. P. (2021). Complexes of tournaments, directionality filtrations and persistent homology. *Journal of Applied and Computational Topology*. arXiv:2003.00324. *(Abstract only. Complexes with whole tournaments as simplices, a different construction; one search found nothing on the complex of cycles of three.)*
- Laffond, G., Laslier, J.-F. and Le Breton, M. (1997). A theorem on symmetric two-player zero-sum games. *Journal of Economic Theory* 72, 426–431.
- *The Global Form*; *Equivariant Obstructions*; *Equality of Voters and Alternatives*; *Covers and Division*; *The Ballot Polytope*; *Loops inside a System* (working notes) and *Cycles and Twists* (draft), this repository.
