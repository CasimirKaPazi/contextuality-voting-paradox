# Covers and Division

*Working note. Proposition 1 of* Four Levels of Obstruction *shows that a scenario at the level of symmetry breaking becomes contextual when only symmetric objects are allowed: division turns level 3 into level 2. This note proves the converse, first for loops of contexts (Sections 1 and 2) and then for every finite scenario (Section 3). Every empirical model is the division of a non-contextual model on a finite cover, and the cover is at level 3 for its group of deck transformations. For a loop the cover is of the loop. In general it is a cover of the graph of overlaps of the scenario, which need not come from a covering of the complex of contexts.*

*Precedent. The combinatorial core is known. Kharoof, Okay and Ipek (2024) characterise the contextual vertices of the non-signalling polytope of cycle scenarios with any finite outcome sets: they are exactly the "k-order cycle distributions" with k ≥ 2, which are the cycles of winding k used below. Since every model is a mixture of vertices, the decomposition of Proposition 2 follows from their theorem; the binary case is Kharoof, Ipek and Okay (2023), and the polytope of the binary n-cycle scenario goes back to Araújo, Quintino, Budroni, Terra Cunha and Cabello (2013). What is added here is an elementary proof by flow decomposition, which applies directly to arbitrary relations R_i, and the reading of the cycles as sections of covers, with the cover at level 3 for its deck group, so that the result becomes the converse of division. The cover reading was not found in these papers, which use simplicial homotopy instead. The script is an independent check. For Section 3 the precedent is the graph-cover characterisation of pseudo-marginals (Vontobel 2013), described there. The readings at the end are interpretation.*

## 1. Loops and their covers

A loop has variables x₀, …, x_{n−1}, indices mod n, with x_i taking values in a set V_i, and contexts C_i = {x_i, x_{i+1}}, the context C_i allowing a relation R_i ⊆ V_i × V_{i+1} (*Loops of Relations*, Section 1). Throughout, n ≥ 3, so that two contexts share at most one variable. An **empirical model** is a probability distribution e_i on R_i for each i, such that the two contexts containing x_i give it the same marginal.

The **k-fold cover** is the loop of length kn with variables y₀, …, y_{kn−1}, the variable y_j taking values in V_{j mod n} and the context {y_j, y_{j+1}} allowing R_{j mod n}. The group ℤ/k acts on it by moving every index by n, a **deck transformation**, and it is a symmetry of the cover in the sense of *Four Levels*, Section 2. A global section of the k-fold cover is the loop run k times consistently, and its restriction to the first n variables need not close up: it closes up after k rounds.

**Proposition 1 (sections).** The global sections of the loop are exactly the global sections of the k-fold cover fixed by ℤ/k.

*Proof.* A section fixed by the shift by n is periodic with period n, so its first n values form a section of the loop; conversely a section of the loop, repeated k times, is a fixed section of the cover. ∎ *(Checked in Lean, `lean/Covers.lean`.)*

An empirical model on the cover that is fixed by ℤ/k **descends** to the loop: give the context C_i the distribution of any of its k lifts, which agree by symmetry. The result is an empirical model of the loop, since overlaps of lifted contexts lie over overlaps of contexts.

## 2. Every model of a loop comes from a cover

**Proposition 2.** Let the sets V_i be finite and m = min |V_i|. A family (e_i) is an empirical model of the loop exactly when it is a mixture of descents of the following models: for some k ≤ m and some global section s of the k-fold cover, the uniform mixture of the k sections obtained from s by the deck transformations. With K = lcm(1, …, m), every empirical model is the descent of one ℤ/K-invariant distribution over global sections of the K-fold cover.

The vertex form of this statement is the theorem of Kharoof, Okay and Ipek (2024) quoted above. A restricted relation R_i only sets some probabilities to zero, so its models form a face of the polytope with all pairs allowed, and the vertices of the face are vertices of the whole.

*Proof.* Form the layered graph with a node (i, v) for each i and each v in V_i, and an edge from (i, x) to (i + 1, y) of weight e_i(x, y) for each pair in R_i. Equal marginals at x_i say that the weight entering (i, v) from layer i − 1 equals the weight leaving it towards layer i + 1: the weights form a circulation. Every circulation on a finite graph is a non-negative combination of directed simple cycles (flow decomposition). A directed cycle in the layered graph advances one layer per edge, so it has length kn for some k ≥ 1, passes through each layer k times at distinct nodes (so k ≤ m), and its values, read along the cycle, form a global section s of the k-fold cover. A cycle carrying flow w passes k times through each context, so it contributes kw to the total weight of each context. As a model it is the descent of the uniform mixture of the k rotations of s, with mixture weight kw, since that mixture gives each of the cycle's k edges in each layer the weight 1/k. The weights kw add up to 1 because each e_i is a probability distribution. Conversely, a mixture of descents of invariant models is an empirical model. For the last statement, a section of the k-fold cover, run K/k times, is a section of the K-fold cover with the same descent. ∎ *(Checked in Lean, `lean/CoversDecomp.lean`, `prop2` and `prop2_lcm`. The decomposition there uses closed walks that close at the first repeated value at a layer with the fewest values, so k ≤ m; elsewhere they may pass a node more than once, and each walk is weighted by how often it uses an edge.)*

**Corollary (the converse of division).** Let the loop be finite.

1. It has an empirical model exactly when some finite cover has a global section.
2. If it is at level 2 (empirical models, no global section), then its K-fold cover is at level 3 relative to ℤ/K: global sections exist and none is symmetric. Its empirical models are exactly the divisions of this cover in the sense of *Four Levels*, Proposition 1, and their mixtures. The hidden variable is the round of the cover.
3. If it is at level 1, no finite cover has a global section.

*Proof.* (1) is Proposition 2 in one direction and descent in the other. In (2), sections of the cover exist by Proposition 2, a symmetric one would be a section of the loop by Proposition 1, and the models are the descents. (3) follows from (1). ∎ *(Checked in Lean, `lean/CoversDecomp.lean`: part 1 as `model_iff_cover`, for relations of period n; parts 2 and 3 as `cor_level2` and `cor_level1`, with the levels stated for loops and covers directly rather than through the general scenarios of `lean/Scenarios.lean`.)*

The possibilistic part of (1) is Proposition 1(c) of *Loops of Relations*: on finite value sets a possibilistically contextual loop has a section on some finite cover. Proposition 2 is its probabilistic form, and it identifies the cover as a symmetry-breaking scenario whose division is the loop. On infinite value sets the decomposition need not exist; the Condorcet cycle on the unbounded line, which has no section on any finite cover, has no probabilistic model either (*Four Levels*, Section 3).

**Examples** (`scripts/contextuality/loop_covers.py`).

- **The Liar on a triangle**, two contexts "equals" and one "is the negation of": every vertex of its polytope of models has winding 2. These are the sections of the double cover, true and false alternating round by round.
- **The CHSH scenario** is a loop of four contexts {A₀, B₀}, {B₀, A₁}, {A₁, B₁}, {B₁, A₀} with all outcomes allowed, and its models are the no-signalling boxes. The script finds 24 vertices: 16 of winding 1, the deterministic boxes, and 8 of winding 2, the PR boxes. So the PR boxes are Liar-type sections of the double cover, which matches Abramsky, Barbosa, Kishida, Lal and Mansfield (2015, Section 2): up to rearrangement, the Liar cycle of length 4 is the PR box. In the language of Kharoof, Okay and Ipek, these are the 2-order cycle distributions. On binary values a simple cycle winds at most twice, so for every n-cycle scenario with binary outcomes the extremal non-local boxes have winding exactly 2.
- **Random loops**, and loops built from bijections whose monodromy has no fixed point, with extra pairs added at random: every sampled vertex decomposes into cover sections, and where the loop has no section every cycle winds at least twice (largest winding found: 5).

## 3. Beyond loops: covers of the graph of overlaps

The converse holds for every finite scenario, once the right graph is covered. It is not the complex of contexts.

**Definitions.** Take a scenario with finitely many variables, values and contexts. An *overlap* is a non-empty intersection of two contexts. The *graph of overlaps* has a node for every context and for every overlap, and an edge from a context C to every overlap F contained in C. A *k-fold cover* of this graph has k copies of every node and, over every edge (C, F), a bijection between the copies of C and the copies of F. A *section* of the cover gives every copy of a context an admissible joint value and every copy of an overlap a joint value of its variables, so that each copy of a context restricts to the value of the copy of the overlap it is joined to. Its *descent* gives every context the uniform distribution over the values of its k copies.

For a loop the overlaps are the single variables, the graph of overlaps is the loop with contexts and variables alternating, and its connected covers are the covers of Section 1.

**Lemma (presentation by overlaps).** Let the scenario Γ(S) have the nodes of the graph of overlaps of S as variables, a context node taking its admissible joint values and an overlap node the joint values of its variables; the edges as contexts; and as admissible pairs those in which the value of the context restricts to the value of the overlap. Then the global sections of Γ(S) are the global sections of S, and the empirical models of Γ(S) are the empirical models of S. *(Proved.)*

*Proof.* A global section of Γ(S) picks an admissible value for every context so that any two agree on their overlap, which is a global section of S, and conversely. An empirical model of Γ(S) gives every node a distribution so that the distribution of a context restricts to that of every overlap in it. Two contexts then have the same marginal on their intersection, and conversely an empirical model of S defines the distributions on the overlaps. In Γ(S) two contexts share at most one variable, so weak and full compatibility coincide. ∎

A cover of the graph of overlaps is a scenario of the same kind, with the copies as variables, and a section of the cover in the sense above is a global section of it.

**Proposition 3.**

1. The descent of a section of a finite cover is an empirical model.
2. An empirical model whose probabilities are multiples of 1/k is the descent of a section of a k-fold cover.
3. Every empirical model is a mixture of such descents.

*Proof.* (1) Over an edge (C, F) the bijection carries the k copies of C to the k copies of F, each to one with the restricted value. So the marginal on F of the descent at C is the uniform distribution over the values of the copies of F, whichever context C was. (2) Write the distribution of every context C as a list of k admissible values, each value v appearing k · e_C(v) times. By compatibility, the restrictions to an overlap F form the same list up to order for every context containing F. Fix that list as the values of the k copies of F, and over every edge (C, F) choose a bijection that joins each copy of C to a copy of F with the restricted value. (3) The empirical models form a polytope given by linear equations and inequalities with rational coefficients, so its vertices have rational coordinates, and every model is a mixture of vertices. ∎ *(Proved; the construction of (2) is run on examples in `scripts/contextuality/overlap_covers.py`.)*

**Corollary (the converse of division, any finite scenario).**

1. A scenario has an empirical model exactly when some finite cover of its graph of overlaps has a section.
2. If it is at level 2, every vertex of its polytope of models is the division, in the sense of *Four Levels*, Proposition 1, of a section of a finite cover by a group acting freely on that cover, and no section of the cover is fixed by the group.
3. If it is at level 1, no finite cover of its graph of overlaps has a section.

*Proof.* (1) and (3) are Proposition 3. For (2), let a vertex be the descent of a section of a k-fold cover. If the cover is not connected, the model is a mixture of the descents of its components, so for a vertex one component suffices. A connected finite cover of a graph is itself covered by a finite cover on which a group D acts freely with the base as quotient: the cover belonging to the kernel of the action of the loops of the base on the k copies, with D the image of that action. The section pulls back, the average of its D-translates is a D-invariant model whose descent is the given one, and a D-invariant section would descend to a global section of the scenario. ∎ *(Proved, using the standard fact about coverings of graphs.)*

**Weak compatibility.** Replace the overlaps by the single variables. The graph is then the *factor graph* of the scenario, contexts joined to their variables, and the same proof shows that the weakly compatible families are the mixtures of descents of sections of finite covers of the factor graph. Where contexts share at most one variable the two graphs agree.

**Precedent.** For the factor graph this is the graph-cover characterisation of pseudo-marginals in coding theory and graphical models: every valid configuration in a finite graph cover of a factor graph maps down to a rational point of the local marginal polytope, and every rational point has such a preimage (Vontobel 2013, after the graph-cover decoding of Vontobel and Koetter). The local marginal polytope asks for agreement on single variables, so in the terms used here it is the polytope of weakly compatible families. In the language of constraint satisfaction the same polytope is the basic linear-programming relaxation. Proposition 3 is that argument with the overlaps as nodes. What is added here is the choice of the graph of overlaps, which gives full compatibility, and the reading as the converse of division. This answers the question of precedent that the earlier version of this note left open: the cover reading is known, in another field and for another purpose.

**The graph, not the complex.** A covering of the complex of contexts induces a cover of the graph of overlaps, but not conversely, and the difference matters. The four faces of a tetrahedron, as contexts on four variables with values 0 and 1 and every value admissible, form a sphere, which has only trivial coverings. The scenario has contextual models all the same, for example the one that gives the faces {0,1,2} and {1,2,3} the values 001, 010, 111 and 010, 100, 111 with probability 1/3 each, and the faces {0,1,3} and {0,2,3} the values 000, 011, 110. It is the descent of a section of a 3-fold cover of the graph of overlaps. *(Computed, part 5 of the script.)* In a cover of the graph of overlaps the copies of an overlap are told apart, but there need not be a consistent set of k copies of each single variable. In a covering of the complex there is.

**Examples** (`scripts/contextuality/overlap_covers.py`).

- **Random scenarios with pairs as contexts:** 200 vertices of polytopes of models, 22 of them contextual, all rebuilt as sections of covers, of degree 1, 2 or 4.
- **Gibbard–Satterthwaite, one voter, three alternatives.** The contexts are the 15 pairs of rankings and share at most one variable. The random top two, which elects the voter's first or second choice with probability 1/2 each, is contextual: the scenario has seven global sections and the model is not a mixture of them. It is the descent of a deterministic strategy-proof rule on a connected double cover of the graph of rankings, in which 4 of the 15 pairs exchange the two copies.
- **Arrow's scenario, three alternatives and three voters.** The coin rule (*Four Levels*, Section 5) is weakly compatible and not fully. It is the descent of a deterministic rule on a connected double cover of the factor graph.

## 4. What this means for social choice, and what stays open

*(The first three items follow from Section 3; the rest is open.)*

- **Gibbard–Satterthwaite.** Its contexts share at most one variable (*Gibbard–Satterthwaite as a Scenario*), so every empirical model, with or without unanimity, is a mixture of divisions of deterministic strategy-proof rules on finite covers of the graph of profiles. The hidden variable of a contextual lottery rule is the sheet of the cover.
- **Level 1.** By the weak form, the theorems at level 1 say more than that no lottery rule exists. No rule that elects every Condorcet winner is consistent on any finite cover of the factor graph of joins (*Four Levels*, Theorem 4): telling apart any number of copies of the profiles and of the joins does not help.
- **The electorate scenario at eight voters.** Its models are divisions of sections of finite covers of its graph of overlaps, whose nodes are the joins and the profiles and pairs of profiles shared by two joins. The model checked in Lean (`lean/ConsistencyModels.lean`) has its rule in halves. Whether a covering of the complex of joins suffices, so that every profile has a consistent set of copies, has not been examined.
- **Arrow's scenario.** Its contexts are triples, not pairs around a loop, and the division in *Contextuality and Symmetry*, Section 2b, is by the voters' permutations, which do not act freely. A column of bits in which all voters agree is fixed by every permutation, so the quotient is not a cover in the sense above, and this is where the isotropy lemma of *Where the Symmetry Goes* enters. The converse holds there by Theorems 5 and 5′ (every model is a mixture of dictatorships), but by a different argument. Whether a common statement covers free and non-free divisions is open.
- **Contexts beyond loops.** Contextuality needs a cycle somewhere: by Vorob'ev's theorem (1962), every consistent family of measures on a complex extends to a global one exactly when the complex is regular, which for scenarios means acyclic in the sense of hypergraphs. An earlier version of this note expected that a contextual scenario on a simply connected complex would be contextual in a way that no cover removes. That holds for coverings of the complex and not for covers of the graph of overlaps, as the tetrahedron shows. The relation to the cohomological obstructions of Abramsky, Mansfield and Barbosa, which use a first cohomology group, is open: whether their classes are exactly the obstructions that a covering of the complex removes has not been checked. *Loops of Relations*, open question 2, asks the related question whether the levels reduce to loops; Proposition 3 answers it in one sense, since the loops that matter are those of the graph of overlaps.

## 5. Readings

*(Interpretation.)*

- **Naming removes the paradox.** A contextual model is consistent once the copies are told apart. The paradox is not in the data but in identifying the k copies as one. This is the same move as naming the voters in Arrow's scenario, where the hidden variable is which voter decides. Here it is which copy.
- **The paradox spread over time.** On a loop the k-fold cover is the loop run k times, and a section of it is a consistent history over k rounds. A model of the loop is the average over the rounds of such histories. On loops this makes exact the picture of a paradox that cannot be resolved at once but can be carried through time, with a definite state at every moment.
- **Two kinds of level 2.** Every contextual model is symmetry breaking in disguise, the symmetry being the identification of the copies. The two kinds that remain differ in what has copies. When a covering of the complex suffices, each variable has k copies and a context sees one of each: the perspectives can be distinguished one variable at a time. When only a cover of the graph of overlaps exists, what has copies are the overlaps, the joint appearances of variables in two contexts, and no assignment of copies to single variables fits them.

## 6. Open questions

1. A common form of Proposition 3 and of Theorems 5 and 5′ of *Four Levels*: divisions by actions that are not free.
2. For a given contextual model, the least degree of a cover, and whether a covering of the complex of contexts suffices. For the electorate scenario at eight voters both are open.
3. Whether the classes of Abramsky, Mansfield and Barbosa are exactly the obstructions that a covering of the complex removes.
4. Lean: Proposition 3 for scenarios in the frame of `lean/Scenarios.lean`. `lean/CoversDecomp.lean` has the case of loops.

## References

- Abramsky, S., Barbosa, R. S., Kishida, K., Lal, R. and Mansfield, S. (2015). Contextuality, cohomology and paradox. *24th EACSL Annual Conference on Computer Science Logic (CSL 2015)*, LIPIcs 41, 211–228. arXiv:1502.03097.
- Abramsky, S., Mansfield, S. and Barbosa, R. S. (2012). The cohomology of non-locality and contextuality. *Proceedings of the 8th International Workshop on Quantum Physics and Logic (QPL 2011)*, Electronic Proceedings in Theoretical Computer Science 95, 1–14. arXiv:1111.3620.
- Abramsky, S. and Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics* 13, 113036.
- Araújo, M., Quintino, M. T., Budroni, C., Terra Cunha, M. and Cabello, A. (2013). All noncontextuality inequalities for the n-cycle scenario. *Physical Review A* 88, 022118. arXiv:1206.3212.
- Kharoof, A., Ipek, S. and Okay, C. (2023). Topological methods for studying contextuality: N-cycle scenarios and beyond. *Entropy* 25, 1127. arXiv:2306.01459.
- Kharoof, A., Okay, C. and Ipek, S. (2024). Extremal simplicial distributions on cycle scenarios with arbitrary outcomes. arXiv:2406.19961.
- Vontobel, P. O. (2013). Counting in graph covers: a combinatorial characterization of the Bethe entropy function. *IEEE Transactions on Information Theory* 59. arXiv:1012.0065.
- Vontobel, P. O. and Koetter, R. (2005). Graph-cover decoding and finite-length analysis of message-passing iterative decoding of LDPC codes. arXiv:cs/0512078.
- Vorob'ev, N. N. (1962). Consistent families of measures and their extensions. *Theory of Probability and its Applications* 7, 147–163.
