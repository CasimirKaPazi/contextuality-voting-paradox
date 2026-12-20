# Where the Fixed Point Goes

*Working note. The fixed-point theorems say that under certain assumptions a map leaves a point in place. This note turns the question around: when an assumption is dropped and the fixed point is gone from the space, where is it? The proposal is that it is never simply absent. It lies at infinity, in a hole, in a jump, or it is split among the members of a family, and each of these has a known way of bringing it back. This gives a classification of obstructions by the assumption that fails, of which the obstructions of this repository are cases. Section 2a gives the bookkeeping: a count that is additive, so that the same total is found at every level and is only distributed differently. The theorems are cited, and the classification and all readings are proposals and are marked. Section 5a proves one statement about the new points: what a third truth value, "undefined" and the uniform lottery share, and which passages each of them survives. Section 5b finds the resting lottery of the line, at infinity, and shows that two free motions have none there either. Literature was read as abstracts or extracts in December 2026; how far is said in the references, and † marks what is cited from memory. The note continues* The Line and the Circle *and* The Switch Between Fixed Point and No Fixed Point, *and takes its starting remark from the note* Fixed Points Seen from Inside the Flow *in the repository ways-of-looking-at-physics. Section 3c gives the motion that belongs to a tear on a loop of one-to-one steps: moving the cut and jumping across it are one symmetry, the second being the first done once round the loop. Section 3d gives the condition under which the way round a face of two motions leaves nothing in place: a count that adds under composition and whose motions of count zero act without fixed points.*

## 1. The claim

Every continuous map of a closed ball to itself has a fixed point (Brouwer). A torus can be moved along itself with no point left in place. An unbounded cylinder can be shifted along its axis, and a line can be shifted, with none.

The usual reading is that the theorem fails for these spaces. The reading proposed here is another: the torus has a hole, and the fixed point is in the hole. The shift of the line has its fixed point at infinity. What a fixed-point theorem states is then not "there is a fixed point" but "this space has no place to put it other than in itself". A space without that property has a shape that allows the fixed point to be avoided, and the shape says where it went.

This is the picture of the line, the circle and the point (*The Line and the Circle*, Step 5), taken as a programme: follow the fixed point as the assumptions of the theorems are violated one at a time.

## 2. A quantity that is conserved

*(Cited theorems. The reading at the end is ours.)*

That a fixed point can be followed at all rests on a fact of topology: fixed points carry a whole number, the index, and the indices add up to a number that the space and the map determine in advance.

- For a continuous map f of a compact polyhedron to itself, the Lefschetz number L(f) is computed from what f does on homology. If L(f) is not zero, f and every map into which it can be deformed has a fixed point. For the identity, L is the Euler characteristic.
- If the fixed points are finitely many, their indices sum to L(f) (Lefschetz and Hopf). For the zeros of a vector field on a closed manifold the sum is the Euler characteristic (Poincaré and Hopf †).
- The index is additive over separate regions, does not change under deformation as long as no fixed point crosses the boundary of the region, and is the same for a composite fg as for gf.

So the closed ball has total 1, the sphere of dimension two has 2 for maps that can be deformed to the identity, and the circle and the torus have 0. A total of zero is exactly the "shape that allows avoiding it".

*Reading.* Under a deformation fixed points move, merge, and cancel in pairs of opposite index, but index does not vanish from a compact region without crossing its boundary. To ask where the fixed point goes is to ask by which way index can leave, and Section 3 lists the ways. The third property has a counterpart here: a loop of contexts can be composed starting from any of its contexts, the monodromies so obtained are composites in different orders, and whether one of them has a fixed point does not depend on the start (*Loops of Relations*, Proposition 1).

## 2a. The same total, distributed differently

*(Cited theorems and elementary sums. The reading of the sums as levels is a proposal.)*

The total of Section 2 belongs to a compact space. To follow a fixed point out of a space one needs a count that also makes sense for the pieces: for a line without its ends, for what lies between two truth values, for a space with a point removed. There is one.

**The count.** For sets that can be cut into finitely many cells (polyhedral sets, or the sets definable in an o-minimal structure) there is exactly one way of assigning whole numbers that is additive and multiplicative: the count of a set is the count of a part plus the count of the rest, and the count of a product is the product of the counts. A point counts 1 and an open cell of dimension d counts (−1)^d, so an open interval counts −1 and an open disc 1 (Hadwiger and Lenz for polyhedral sets; Schanuel 1991; van den Dries 1998). On compact sets it is the Euler characteristic. Off them it differs: a line is contractible and has Euler characteristic 1, and it counts −1.

Schanuel's reading is that this is the notion of number of elements that admits negative values, and that an open interval is a set with −1 elements. In the present terms, what separates two truth values is a negative set.

**The sums.** Each step from one level to the next adds one piece, and the counts add.

| Level | plus what is added | Sum | Next level |
|---|---|---|---|
| a line | the point at infinity | −1 + 1 | a circle: 0 |
| a line | its two ends | −1 + 2 | a closed interval: 1 |
| two truth values | what lies between them | 2 + (−1) | a closed interval: 1 |
| a circle | the open disc it bounds | 0 + 1 | a closed disc: 1 |
| a closed disc | a second open disc | 1 + 1 | a sphere: 2 |

So the relation looked for has the form

*count of the space at one level + count of what is added = count of the space at the next level,*

where what is added is the boundary in a wide sense: the part that makes the next level different, which may be a point at infinity, a filling, or whatever lies between two separate values. Nothing has to be said about what is outside the next level. That is a further step of the same kind.

The pieces added are cells of rising dimension, and their sign alternates. This is why a forced fixed point comes and goes with parity along the tower of *The Line and the Circle*, Step 6: spheres of even dimension count 2, and spheres of odd dimension count 0 and can be moved along themselves with nothing left in place.

**The same for maps.** If a map sends a closed part A of a space X into itself, the Lefschetz number of the map on X is its number on A plus its number on the pair, and if the number on the pair is not zero there is a fixed point in the closure of what lies outside A (Bowszyc 1968). For negation on the closed interval, with the two truth values as A: on A the two values are exchanged and the number is 0; on the whole interval it is 1; so the pair carries 1, and the fixed point, one half, lies between the values. This is the third row of the table of sums, for a map.

**The same total in three distributions.** On the sphere the total is 2 for every motion that can be deformed to rest. A turn has two fixed points of index 1. A flow from one pole to the other has a source and a sink, of index 1 each. A slide has one fixed point, of index 2 †. These are the three rows of the table in *The Line and the Circle*, Step 5, and the three kinds of end in *Fixed Points Seen from Inside the Flow*: one quantity, placed in three ways.

**The price of an assumption.** For the first row of the table in Section 3 the loss is now a number. Removing a point from a space lowers its count by 1, removing an open cell of dimension d changes it by (−1)^d, and adding them back restores it. For the second row it is the count of the filling. For the third row it is the index of the cut (Section 3b). For the fourth row we know of no such number.

**A complement needs a context.** The relation also holds in the form first thought of: the count of a space plus the count of its complement is the count of the context in which the complement is taken. The count of the complement then depends on the context. A line in a plane and a line in space have complements with different counts. A complement that needs no context would be a complement in everything, and "everything" has no count: a description of everything would have to include itself, which is the situation of *Agreement between Views*, Section 2. So the absolute form of the relation is undefined, and the relative form, level by level, is the theorem. *(The sums are elementary; the last two sentences are a reading.)*

**One notion of size.** That cardinality and Euler characteristic are one notion goes further. The universal count for which "the whole is a closed part plus the rest" holds takes values in the Grothendieck ring of varieties, of which the Euler characteristic with compact support is one image (Bittner 2004). Leinster's magnitude is a single definition of size for enriched categories that gives cardinality for sets, the Euler characteristic for ordered sets and for categories, and a new invariant for metric spaces, and it obeys rules of inclusion and exclusion (Leinster 2013). The last is the place to look for a count that also has degrees.

**What the count does not see.** It is a whole number, and an obstruction of order two, as for the Liar, is not fully described by one. It is not preserved by deformation: an open interval can be shrunk to a point and counts −1 against 1. What preserves it is stated in Section 3a.

## 2b. The count on a loop

*(Test 7. Elementary; the sum over faces computed for all permutations of up to six values, `scripts/contextuality/loop_measures.py`.)*

Take m values, and as the next level the lotteries over them, a closed simplex. What is added are the open faces with two or more values.

| | values | added | lotteries |
|---|---|---|---|
| count, m = 2 | 2 | −1 | 1 |
| count, m = 3 | 3 | −2 | 1 |
| count, general m | m | 1 − m | 1 |
| number for the turn, every m ≥ 2 | 0 | 1 | 1 |
| number for a monodromy with s fixed points | s | 1 − s | 1 |

The last two rows are Lefschetz numbers. On finitely many values the number is the count of fixed points, which are the sections of the loop. On the lotteries it is 1 for every map, since the simplex can be shrunk to a point. So the part that is added carries 1 − s, and it carries the whole total exactly when the loop has no section. For the turn this is "exactly one lottery is left in place, and it is not a value".

This also answers test 1. On the values nothing is fixed in advance; on the lotteries the total is 1 whatever the loop.

*The limit.* As m grows the count of what is added goes to −∞, and the numbers for the turn stay 0, 1, 1. So the total gives no warning of the line. What changes is where the resting lottery is: it gives every place 1/m, and on the line there is nothing left for it to be. The lotteries over the whole numbers are not compact and have infinitely many faces, so they have no count, and the slide leaves none of them in place. Where its resting point is, is said in Section 5b. The fixed point leaves by the first row of Section 3, through the loss of compactness, with its index unchanged up to the end.

## 3. Where it goes, by the assumption that fails

Brouwer's theorem needs four things: a space that is compact, a space without holes, a map that is continuous, and one map. Each can be dropped alone.

| Dropped | The fixed point goes | Simplest case | Brought back by | Theorem behind the repair |
|---|---|---|---|---|
| compact | to infinity, or onto a boundary that is missing | the shift of a line; halving on the interval without 0 | adding the points at the ends | compactness itself; for invariant lotteries Krylov and Bogolyubov †; for the line, lotteries that add up over finitely many pieces (Section 5b) |
| no holes | into the hole | the turn of a circle; the opposite-point map of a sphere | filling the hole | Brouwer on the filled space |
| continuous | into the jump | negation on two values | filling the jump with the values between | Kakutani, for maps whose values are convex sets |
| one map | nowhere in common | two maps that do not commute | restricting the family | Markov and Kakutani for commuting maps; Day for amenable groups |

**Compact.** The shift of the line moves every point. Add one point at infinity or two ends, and they are left in place. Halving moves every point of the interval from 0 to 1 without 0; the fixed point is the missing 0. In the flow's own measure of distance the two cases are the same, since there a point at which the flow rests is infinitely far (*Fixed Points Seen from Inside the Flow*). In this repository this is the majority cycle on an unbounded line: no section on any cover, and the lottery that would rest is approached and not attained (*The Line and the Circle*, where the tests stand, 1).

**No holes.** A turn of the circle moves every point and leaves the centre of the disc in place. The map of a sphere that sends each point to the opposite one moves every point and leaves the centre of the ball in place. Filling the hole is here the same as passing to mixtures: the centre of the disc is the average of the circle. So this row is the third placement of *Where the Symmetry Goes*, a target that keeps the symmetry and has a fixed point, and the uniform lottery over a cycle is the point in the hole.

**Continuous.** Negation on the two truth values has no fixed point, and two separate points are a space with a jump between them. Fill the jump with the interval and negation fixes one half. For maps with jumps in general, Kakutani's theorem gives a fixed point once every value is replaced by the convex set of values near it. In this repository this is the third truth value, the tie, and mixed strategies (*The Switch Between Fixed Point and No Fixed Point*, third mechanism).

The second and third rows meet in one theorem of social choice. A rule for combining preferences that is continuous, treats the voters alike and respects unanimity exists for every number of voters exactly when the space of preferences is contractible (Chichilnisky and Heal 1983). So on a space with a hole a fair rule must have a jump, and the jump is where ties are broken.

**One map.** Each map of a family may have its fixed point and the family none in common. For maps that commute and respect mixtures there is a common one (Markov and Kakutani). For a group acting in this way on a compact convex set there is always a common one exactly when the group is amenable, and the free group on two generators is not (Day 1961). In this repository this is the adversary: a strategy that is right for every answer of the others is a common fixed point of a family (*Loops of Relations*, Proposition 3), and passing to lotteries helps a rule and not a participant (*The Line and the Circle*, where the tests stand, 2). The answers of an adversary are not a group, and the condition that matters for them is not of the kind of amenability: the family is closed under choosing a member separately at each point. Then a common fixed point exists exactly when every member has one, and a common lottery exists only on a set where all members agree (*Loops of Relations*, Propositions 5 and 6). *(Open: families between a group and one of this kind.)*

### The ways out, in one list

The table says where the fixed point is. What can be done about it is a second question, and the notes have answered it several times under different names. This is the one list; the other tellings are named in the last column.

| Way out | What is kept, what is paid | Example | Elsewhere |
|---|---|---|---|
| 0. Have no loop | no obstruction arises; some contexts may not be compared | contexts without a cycle (Vorob'ev) | first mechanism of *The Switch* |
| 1. Keep the motion | the whole orbit is the answer, or a history over k rounds; no single answer | the majority relation at a cycle, the Liar as a sequence, the k-fold cover | second mechanism; placement (i) of *Where the Symmetry Goes* |
| 2. Pick a point | a definite answer; the symmetry is broken by something the views do not supply, at the price log k | an agenda, a tie-breaking order, a dictator | placement (ii) |
| 3. Add a point that stays | the symmetry and an answer, which is not one of the old values; what it still says is in Section 5a | a third truth value, "undefined", the uniform lottery | third mechanism; placement (iii); the "hole" of *Agreement between Views*, Section 2 |
| 4. Step outside | the exact views and their level; the same question returns one level up | a richer language, a stronger system, a larger electorate | the "outside" of the same section |

The four rows of the table above are four places at which way 3 puts its point or finds that it cannot: at infinity, in the hole, in the jump, or, for a family, nowhere in common. In the last case adding points does not help, and what remains is to restrict the family, which is way 0 or 2 for the adversary. For aggregation and for strategy ways 2 and 3 are not equally good: a lottery repairs a missing symmetric answer and not a missing strategy that is right whatever the others do (*Loops of Relations*, Section 5).

## 3a. The cut as an element

*(The proposal of this section is that a tear can be treated as one more element, which stays in place. One form of this is exact and is elementary; the other is a convention, and its limits are stated.)*

Take a map of a country drawn on a sheet, and a second copy laid on it. Mirror the copy in a line: the line stays where it was, point by point. Now cut the copy along the same line and exchange the two pieces. No point of either piece is where it was. But the cut is still along the same line. If the cut counts as an object, it has stayed in place.

In one dimension: the interval from −1 to 1, cut at 0, with the pieces exchanged, so that x goes to x + 1 on the left and to x − 1 on the right.

**Exact form: the filled map.** At the cut the map jumps from 1 to −1. Fill the jump, as in the third row of Section 3, by giving the cut point the whole set of values between. Then the cut point is among its own values, and it is the only fixed point of the filled map. On the sheet, every point of the cut line is among its own values. So the mirror and the cut have the same fixed set, the line: fixed point by point for the mirror, and fixed in the sense of Kakutani for the cut. *(Elementary; the filled map satisfies the conditions of Kakutani's theorem.)*

**Form as a count.** Both maps exchange the two open halves, and a piece that is moved off itself contributes nothing to a total. So in both cases the whole total sits on what divides the halves, together with the edges. For the mirror the dividing point is fixed and carries 1, the two ends are exchanged and carry 0, and the total is 1, the count of the interval. If the cut is kept as an element that stays, the same sum holds for the cut.

This second form has limits, and they show what the proposal amounts to.

- As a map of points the exchange has to send the cut point and the two ends somewhere, and it can send them around in a circle with none left in place. The total is then 0. The count does not forbid this.
- If the cut is opened, so that it has two faces, the space is two closed intervals with count 2, they are exchanged, the total is 0, and nothing is forced to stay.

So "the cut stays in place" is a theorem for the filled map, and for the count it is a choice of how the torn map is completed. The choice that keeps the total is the one that treats the cut as one element.

**What is preserved under cutting.** For spaces the count of Section 2a is preserved by more than continuous reshaping. Two definable sets can be matched by a definable one-to-one map, which need not be continuous, exactly when they have the same count and the same dimension (van den Dries 1998). So cutting into finitely many pieces and rearranging does not change the count. This is what the count is invariant under, in place of deformation.

*Reading.* The four repairs of Section 3 then have one form: something is added that was not a point of the space, and it stays in place. The point at infinity, the filling of a hole, the values in a jump and the cut are elements of this kind. Whether the fourth row has such an element is not known to us. *(Proposal; test 6.)*

## 3b. A total for maps with cuts

*(Test 6. The literature was searched, and what was found is reported first. Propositions 11 and 12 are elementary; both are in Lean (`lean/Loops/Cuts.lean`: `crossing` and `total`), where the filled graph enters by the side of the diagonal just before and just after a point; the count is also computed, `scripts/topology/cuts_total.py`. The statement on the circle is elementary.)*

**What exists.** A total of the kind asked for exists in two forms, and neither is for a cut map taken as a map of points.

- *For filled maps.* A map that gives each point a set of values, closed in the sense of Kakutani, with sets of values that have no holes (acyclic sets; convex sets are such), has a Lefschetz number, and if it is not zero some point lies among its own values (Eilenberg and Montgomery 1946; in general Górniewicz 2006). The number does not change under deformation through maps of this kind †, so for every filled map that can be reached from the identity it is the count of the space.
- *For pieces.* For a homeomorphism of a finite complex there is a Lefschetz number of each definable piece that the map sends into itself; it is additive over such pieces, and if it is not zero there is a fixed point in the closure of the piece (Majadas-Moure and Mosquera-Lois 2023, preprint). This is the form as a count of Section 3a, made exact, for maps that do not tear.
- Results that weaken continuity in Brouwer's theorem give points that are nearly fixed, with a bound by the size of the jumps (Klee 1961 †; Cromme and Diener 1991 †). They give no total.

We found no Lefschetz number for maps of points that are continuous on finitely many pieces. Section 3a says why there cannot be one that equals the count of the space: the exchange of the two halves can send the cut point and the ends round in a circle, with no fixed point.

So the answer to the test is the first form, and what remains is to say what it gives on the examples, what the cut carries, and whether it has to be one element.

**Proposition 11 (the interval, with no assumption).** Let f be any map of an interval to itself. There is a point c such that, as near to c as one likes, f is at or above the diagonal at one point and at or below it at another. So c is a fixed point, or f jumps across the diagonal at c. *(Lean, `crossing`.)*

*Proof.* Take for c the least upper bound of the points at which f is at or above the diagonal; the left end is one. Points of this kind lie as near below c as one likes, or c is one, and to the right of c there are none. ∎

**Proposition 12 (what a cut carries).** Let f carry an interval to itself, be continuous on finitely many pieces of it and have finitely many fixed points, and fill each jump with the values between. Give a fixed point or a cut the number +1 if the filled graph passes the diagonal there from above to below, −1 if from below to above, and 0 if it touches and turns back. The numbers add up to 1, the count of the interval. *(Lean, `total`, with `sides_exist` and `index_zero`; computed for 20,000 maps with up to six cuts.)*

*Proof.* The filled graph is at or above the diagonal at the left end and at or below it at the right end. The side changes only at fixed points and at cuts, and the changes downwards exceed those upwards by one. ∎

So a cut is an element with an index, as a fixed point is. A cut at which the map jumps down across the diagonal carries +1, one at which it jumps up carries −1, and a cut that stays on one side carries nothing.

| | pieces | cut |
|---|---|---|
| exchange of the two halves | 0, 0 | +1 |
| the Liar: below one half to true, above to false | 0, 0 | +1 |

In both the whole total sits on the cut. For the Liar the cut is the value between the two truth values, the third row of the table of Section 3.

**The cut has to be one element.** The condition of the first form is that the values at a cut are a set without holes. If the cut is opened into two faces, its values are the two ends of the jump and nothing between. This set has a hole, the theorem does not apply, and the exchange with an opened cut has indeed no fixed point (Section 3a). So "the cut is kept as one element" has an exact meaning: the jump is filled.

**Where the space has a loop, the cut carries a choice.** On an interval a jump is filled in one way. On a circle there are two ways across. Take the circle as the numbers from 0 to 1 with the ends joined and the map x ↦ x/2, which has one cut, at 0, where it jumps from 1/2 to 0. Filled the short way, back from 1/2 to 0, the graph does not go round, and the total is 1. Filled the long way, on from 1/2 to 1, it goes round once and the total is 0, the count of the circle. In general the total of a filled map of the circle is one less the number of times its graph goes round, and each cut can be filled so as to add a round or not. *(Elementary.)* So on a space with a loop the total is not fixed by the cut map, and "deformations and cuts from the identity" has to say which way each cut was made.

*Reading.* With this the third row of the table in Section 3 has its number, as the first two have: what a jump takes away from the fixed points it carries itself, as an index of the cut. What the test asked for beyond this, a total for cut maps as maps of points, does not exist, and the choice on the circle shows that a cut is more than a place: it is a place together with the way across.

## 3c. The cut and the jump as one symmetry

*(A point left in place raises the reverse question: what is the motion. For a tear this section answers it on loops of one-to-one steps. A tear there has two symmetries, moving the cut and jumping across it, and they are one: the first, done once all the way round, is the second. Proved here; computed on 960 random loops, `scripts/contextuality/cut_transport.py`. In Lean, `lean/Loops/Transport.lean`: Proposition 13 (a) to (c) and the step that carries Corollary 14, for assignments; the statements on lotteries, (d), the rest of Corollary 14 and Corollary 15, are not.)*

Take a loop of n contexts with one-to-one steps on a finite set of m ≥ 2 values: variables v_1, …, v_n, and for each i a context that asks v_(i+1) = g_i(v_i), the indices taken round the loop. The *monodromy at* v_i is the n steps from v_i round to v_i. An assignment gives every variable a value. The *transport* T pushes every value one step on: the new value of v_(i+1) is g_i of the old value of v_i.

**Proposition 13 (the transport).**
(a) T carries the assignments that meet the context of step i onto those that meet the context of step i + 1. So it carries the assignments that miss only one context onto those that miss only the next one.
(b) The assignments that T leaves in place are the sections.
(c) T done n times is the monodromy, at every variable its own. So T has order n·k, where k is the order of the monodromy, the least number of turns after which every value has come back.
(d) A model whose contexts show only allowed pairs is a lottery on the values of v_1 that the monodromy leaves in place, carried on by the steps; T leaves every such model in place.

*Proof.* (a) The new values of v_(i+1) and v_(i+2) are g_i(x) and g_(i+1)(y) for the old values x, y of v_i and v_(i+1); the second is g_(i+1) of the first exactly when y = g_i(x). (b) T leaves an assignment in place exactly when every value is the step of the one before. (c) After n pushes the value of v_i has gone round once. T done r times moves the value of every variable r places on, so it is the identity only if n divides r, and then it is a power of the monodromy. (d) In a context that shows only allowed pairs the second value is the step of the first, so the lottery of v_(i+1) is that of v_i carried by g_i, and round the loop the lottery of v_1 comes back to itself. T carries the pair (x, g_i(x)) to (g_i(x), g_(i+1)(g_i(x))), which is the allowed pair of the next context over a value with the lottery of v_(i+1). ∎ *(Lean: `meets_transport_iff`, `missed_transport` for (a); `transport_fixed_iff` for (b); `transport_pow_n`, with `monoAt_eq_conj` for which conjugate of the monodromy acts at each variable, and `orderOf_transport` for (c), which needs at least two values; in `lean/Loops/TransportLotteries.lean` `first_fixed`, `model_exists_unique` and `model_transport` for (d).)*

So the cut can be moved, by a motion that renames values and turns the contexts, and what it cannot be is removed: a renaming of the values of each variable changes the steps and leaves the monodromy what it was up to that renaming, and all steps but one can be made "equals" in this way, the one that is left being the monodromy (*Numbers on Loops*, proof of Proposition 7). The transport says which motion moves the cut, and that the jump is its n-th power. The two things asked of this statement follow.

**Corollary 14 (which context is given up).** For a model as in (d) and a context j, let the law that gives up j draw the value behind the cut from the model and follow the steps round to the cut. T carries the law that gives up j to the law that gives up j + 1, and what the first shows at a context to what the second shows at the next. So the chance that such a law meets the context it gives up, and its divergences from the model, taken round the loop from the cut, are the same for every j; the chance is the weight that the model gives to the values left in place by the monodromy. The mean of the n laws, which is the whole in the proof of *Numbers on Loops*, Proposition 1, is the mean of one of them over the powers of T, and T leaves it in place. The mean divergence of a model from a whole is convex in the whole and does not change when T is applied to it, so among the wholes of least loss there is one that T leaves in place, and at such a whole every context carries the same divergence. *(Lean, `lean/Loops/TransportLotteries.lean`: `law_transport`, `shown_transport`, `div_transport`, `chance_law`, `meanLaw_transport`, `meanLaw_eq`, and `least_invariant` for the last statement.)*

*Proof.* The first statement is (a) with (d): the value behind the cut of j, pushed on, is the value behind the cut of j + 1 with the model's lottery there, and following the steps commutes with pushing *(Lean, for assignments: `cut_meets`, `meets_all_but_eq_cut`, `transport_cut`, and `cut_meets_iff`: the assignment that gives up j meets j as well exactly when the value behind the cut is left in place by the monodromy there)*. The rest is read off; for the last, a whole and its images under the powers of T have the same mean divergence from a model that T leaves in place, and their mean has at most that; and T carries what a whole shows at one context, and what the model shows there, to what they show at the next. ∎

**Corollary 15 (the jump on what fills the cut).** Let the values be filled by lotteries. The jump, the monodromy at the variable behind the cut, acts on them, and leaves one in place: the mean of any lottery over the k powers of the jump. The lotteries it leaves in place are the models of (d), and those that cannot be mixed from others are the uniform lotteries on the sets of values that the jump takes round in a circle. One of them is a value exactly when the loop has a section.

*Proof.* The powers of the jump are finitely many, and the mean over them is left in place by each (*Loops of Relations*, Section 5). A lottery left in place gives equal weight to the values of one circle. ∎ *(Lean, `mean_fixed`, `extreme_iff`, `value_iff` in `lean/Loops/TransportLotteries.lean`.)*

*What the second needs beyond the first.* Corollary 14 uses the transport and nothing else. Corollary 15 uses of the transport only its n-th power, and two things more: that mixtures of values are values, and that the jump comes back after finitely many turns, or that what fills the cut is compact. This is what Section 3a had: the values between fill the jump, and the map on them is of the kind that Kakutani's theorem asks for. Without the filling the jump leaves nothing in place when there is no section, and (b) says so for the transport as well. So both follow from one statement, the second with the filling added, and the two are the two ends of one cyclic group of order n·k: the model is a mean over the subgroup of the jump, of order k, and the nearest whole built in *Numbers on Loops* is a mean over the n places of the cut, which is the group taken up to the jump. *(The last sentence is a reading of the two corollaries.)*

*Two limits.* The statement is for one-to-one steps. Where steps merge values the transport still carries the assignments meeting one context into those meeting the next, but it is no longer one-to-one and the laws that give up a context need not be carried onto each other. And the loss itself, as a number, is not obtained here: Corollary 14 gives that the cut may be put anywhere, and the value log (n/(n − 1)) per context needs the count of *Numbers on Loops*, Proposition 1.

## 3d. The third between two: when the way round a face leaves nothing in place

*(The fourth row of the table in Section 3 is a family without a common fixed point. Two motions that do not commute have a third between them, the way round the face, m n m⁻¹ n⁻¹ (*More than Loops*, Section 1a). For two exchanges on three values it leaves nothing in place, and so it does for two turns of the plane about different centres. It is not so in general: on four values it fails for 48 of the 96 pairs. This section gives the condition. Proved here; the group theory is standard; computed, `scripts/contextuality/round_the_face.py`. Not in Lean.)*

Let G be a group of one-to-one motions of a set. A *count* on G is a rule that gives every motion a member of a group in which the order of adding does not matter, such that the count of one motion after another is the sum of their counts.

**Proposition 16.**
(a) If G has a count for which every motion of count zero, other than rest, leaves nothing in place, then for any two motions of G that do not commute the way round the face leaves nothing in place.
(b) G has such a count exactly when no product of ways round faces, other than rest, leaves anything in place. The count is then the one that forgets the order of composition, and every other count is read off from it.
(c) The condition of (a) is not necessary for a single pair: on five values there are pairs whose way round the face leaves nothing in place although some product of such ways within the group they generate does.

*Proof.* (a) The count of m n m⁻¹ n⁻¹ is zero, since the counts of m and of m⁻¹ cancel, and it is not rest because m and n do not commute. (b) The ways round faces have count zero under every count, and so have their products; these products are a subgroup that is carried into itself by every motion, and G taken up to it is a group in which the order does not matter (the abelianisation of G). So the motions of count zero under this count are exactly those products, and under any other count there are at least these. (c) is by computation. ∎ *(Computed, parts 1 and 2: on three values all 6 pairs; on four 48 of 96, and these are exactly the pairs for which the condition of (b) holds in the group they generate; on five 1800 of 3180, of which 1080 with the condition and 720 without.)*

*What the count is in the cases of the notes.* *(Computed for the finite ones, part 3; the plane and the circle are standard.)*

| motions | the count | motions of count zero | the others leave in place |
|---|---|---|---|
| all motions of three values | the sign | the turns of three | one value |
| all motions of four values | the sign | include turns of three values | — (the condition fails) |
| the even motions of four values | which of three turns | the exchanges of two pairs | one value |
| turns and mirrors of a square, of six values in a circle | whether mirrored, and the turn up to the turns of count zero | turns | two values or none |
| x → a x + b on the whole numbers mod a prime | the factor a | the slides | one value |
| the same mod 9 | the factor a | the slides | one, three or none |
| turns and slides of the plane | the angle | the slides | one point |
| x → ± x + b on the line, or on a circle | the sign | the slides | one point, two on the circle |

In the plane, and for a x + b with a prime number of values, more holds: every motion whose count is not zero leaves exactly one point in place. Then the first and fourth rows of the table in Section 3 are related as the roadmap asked: two motions with a point each and none in common give a slide, which is a turn about a point at infinity. Finite groups of this kind, in which motions other than rest leave at most one value in place, are the Frobenius groups, and that the motions leaving nothing in place form with rest a subgroup is Frobenius's theorem †; the condition here asks in addition that the group taken up to that subgroup does not depend on the order. Mod 9 the slides are still the motions of count zero, but a motion with a factor other than one can leave three values in place or none, so the count separates the slides and no longer says where a fixed point is.

*The winding and the degree.* The winding of a closed walk adds when walks are joined, and the degree of a map of the circle to itself multiplies when maps are composed, so both are counts in the sense above, on walks and on maps. They do not meet the condition of (a): a map of the circle of degree one, the count of rest, can leave points in place. What holds for them is the weaker statement with the total of Section 2 in place of "nothing": a map of the circle of degree d has fixed points whose indices add up to 1 − d †, so the way round a face of two one-to-one maps of the circle, which has degree one, leaves in place a set of total zero. So there are two forms. Where the motions of count zero act without fixed points, the third between two has none. Where they only have total zero, the third between two has fixed points that cancel. The exchanges on three values and the plane are of the first form, and the circle with all its maps is of the second. *(The second half is a reading of a cited fact.)*

*What this does not give.* A count for a family that is not a group: maps that merge values cannot be undone, and the way round a face is not defined for them. The third check of the roadmap, the rows of the table as relations between motions, is not taken up here.

## 4. Where the simple picture stops

- **What comes back need not be a point.** A shift of the torus has no fixed point. Fill one of its two holes and the result is a solid ring, in which the shift leaves a closed curve in place, the core of the ring, and still no point. So a fixed point at one resolution can be a loop at the next, as in *Fixed Points Seen from Inside the Flow*. *(Elementary.)*
- **Not even a loop is promised.** On the sphere of dimension three there are smooth flows with no point at rest and no closed orbit (K. Kuperberg 1994, answering a question of Seifert).
- **A lottery is promised.** What a compact space always has is an invariant lottery †, and for a group acting on a compact space an invariant lottery exists for every such action exactly when the group is amenable (Day). So the object that the conservation of Section 2 guarantees in general is a lottery, and a point or a loop only in favourable cases. This agrees with the role of lotteries throughout the notes.
- **Zero by cancellation.** A total index of zero can also come from two fixed points that have cancelled. The shape then allows avoidance and does not say how it came about.
- **The index is for maps of spaces.** The obstructions of the notes that are relations and not maps (*Loops of Relations*, Section 1), and the scenarios that are not single loops, are not covered by Section 2.

## 5. Lawvere and Brouwer

The diagonal arguments of logic and the fixed-point theorems of topology are both about maps without fixed points, and one would like them to be one theorem. What is known is partial, and the partial results fit the classification.

**Lawvere's theorem.** In a setting where function spaces exist, if the points of some A cover all the maps from A to Y, then every map of Y to itself has a fixed point (Lawvere 1969). Read backwards it is the diagonal argument: negation has no fixed point, so no set covers its own set of subsets. Read forwards it gives fixed points, and classically it has no examples of the forward kind beyond trivial ones (Bauer 2017).

**The direct route to Brouwer is closed, and the reason is the outside.** McCallum (2020) asks in what sense Brouwer's theorem is a corollary of Lawvere's. The natural attempt is to find a space A and a continuous map of A onto the space of maps from A to the interval. He shows there is none for which that space of maps has its required topology. A version with two topologies on A, one finer than the other, does lead to Brouwer once a suitable map is constructed. *(Abstract.)* In the terms of *Agreement between Views*, Section 2: the interval has the fixed points that Lawvere's theorem would give, but not because some space takes itself in. Classically the space of maps is always outside.

**In another universe the route is open.** Bauer and Hanson (2024) construct a topos in which the real numbers are countable: a sequence of reals covers the unit interval, and it cannot be diagonalised because the maps available in that universe are restricted. There the Hilbert cube is countable as well, and Brouwer's theorem does follow from Lawvere's. *(Abstract and one extract.)* So whether the two theorems are one depends on the universe in which the question is asked, which is the statement of that Section 2 once more.

**Where the two are literally one: a value for "undefined".** Take a set of values and add one element below all others, "undefined". On the ordered sets so obtained that are complete for increasing sequences, every continuous map has a least fixed point, the limit of what the map makes of "undefined" when applied again and again (Kleene; the setting is Scott's). In synthetic computability, such ordered sets that are countably generated are countable, Lawvere's theorem applies to them, and every map on them has a fixed point (Bauer 2017). This is the hole of *Agreement between Views*, Section 2, as a construction.

*Reading.* Adding "undefined" below a set of values and filling a circle to a disc are the same kind of step: one new point is joined to every point there was, and the result has no holes †. In topology the step is called the cone, and the new point is its tip. So the second and third rows of the table and the "hole" of the logical side would be one construction, a fixed point at the tip of a cone, and the first row would be the "outside": the point at infinity, which is not in the space and is reached by no finite number of steps. *(Proposal. That a space with a least point is contractible is elementary; how far this is more than a likeness is the subject of Section 5a.)*

## 5a. The cone: one construction, and how far each new point reaches

*(Propositions 1 to 4 are elementary and proved here; checked in Lean, `lean/Loops/Cone.lean`. The readings are marked.)*

Section 5 ends with the proposal that a third truth value, "undefined" and the uniform lottery are one construction. They are, up to a point, and what separates them can be said exactly.

**The object.** An *enlargement* T gives to every set Y of values a larger set TY, and to every function from X to Y a function from TX to TY, so that composites go to composites (a functor). A loop of contexts joined by functions, and any other scenario joined by functions, is then enlarged with all its passages. Three enlargements:

- *Undefined.* TY is Y with one more point, and every function sends the new point to the new point. For the two truth values and negation this is the third truth value, read as "neither".
- *Any value.* TY is the non-empty sets of values, and a function sends a set to its image. The point to look at is the whole set Y, which for the truth values reads as "both".
- *Lotteries.* TY is the lotteries on Y, and the point to look at is the uniform one.

In each the single values are contained, as y, {y} and the certain lottery. For a loop of functions, the sections of the enlarged loop are in the second case the families of sets that give compatible models (*Loops of Relations*, Proposition 1 (b)) and in the third the probabilistic models (*Runs, Models and Grounds of a Loop*, Proposition 5).

**Proposition 1 (what they share).** For two or more values, each of the three enlargements has exactly one point that every renaming of the values leaves in place: "undefined", the whole set, the uniform lottery. *(Lean: `option_symmetric`, `set_symmetric`, `lottery_symmetric`.)*

*Proof.* A single value, a set that is not the whole, or a lottery that is not uniform is changed by exchanging two values that it treats differently. ∎

So if every passage of a loop is one-to-one and onto, as for negation and the turn, the monodromy leaves the new point in place, in all three cases and for one reason. This is the statement the test asked for.

**Proposition 2 (what separates them).** The new point is carried to the new point

| Enlargement | by a function from X to Y exactly when | Information in the new point |
|---|---|---|
| undefined | always | none: no value is named |
| any value | it is onto | which values there are |
| uniform lottery (finite sets) | it takes every value equally often | which values there are, and how many |

*(Lean: `undefined_all`, `whole_iff`, `uniform_iff`.)* And no lottery on two or more values is left in place by all functions, since the function that always gives a allows only the certain lottery on a (`no_lottery_for_all`). Two such constant functions are the smallest adversary of *Loops of Relations*, Proposition 6.

**Proposition 3 (why "undefined" reaches everywhere).** Let T be any enlargement. The ways of choosing a point in every TY such that every function carries the chosen points to each other correspond to the elements of T∅, the enlargement of the empty set. Such a choice is a section of every scenario whose contexts are joined by functions, whether or not it is a loop.

*Proof.* The empty set has exactly one function into every Y. So the chosen point in TY is the image of the chosen point in T∅, and every element of T∅ gives a choice in this way. The chosen points agree along every passage, which is what a section is. ∎ *(Lean: `natural_of_empty`, `empty_of_natural`, `natural_section`. The fact is standard, a case of Yoneda's lemma.)*

For "undefined", T∅ has one element. For non-empty sets and for lotteries it has none, since without values there is nothing to choose and nothing to draw. If the empty set is admitted as a set of values, or total probability below one as a lottery, T∅ has one element again, the empty set or the weight zero, and it is "undefined" once more.

*Reading.* A point that stays in place under every passage is made without using any value. It repairs every loop because it answers none. The uniform lottery is an answer, since a value can be drawn from it, and it is bought with a condition on the passages: they must not prefer any value. In the terms of *Agreement between Views*, Section 2, the hole that is always available is the one with nothing in it. *(Interpretation.)*

**The cone itself.** Join every value y to a new point by a segment, and let a function move along the segments and keep the tip. This cone is an enlargement in the sense above, and the tip is carried along by every function. A point of the segment of y at distance t from y can be read as a program that answers y with probability 1 − t and otherwise does not answer. Two maps lead out of it.

- *To "undefined".* Forget the probability: everything off the value itself counts as undefined. This commutes with every function.
- *To lotteries.* Complete the missing probability by the uniform lottery: (1 − t) times the certain lottery on y plus t times the uniform one. The tip goes to the uniform lottery. This commutes with renamings and not with functions in general. *(Lean, for answers with total probability at most one: `fill_zero`, `fill_perm`, `fill_not_natural`.)*

For two values the cone is the closed interval, and the second map is one-to-one and onto: the lotteries on two values are the cone. So for the Liar the jump of the third row and the hole of the second row in Section 3 are filled by the same thing. For m ≥ 3 values the cone is a star with m legs, which lies inside the lotteries as a part of them. Both contain the centre, and the turn leaves nothing else in place in either. In the count of Section 2a the sum is the same for both: m values, plus 1 − m for what is added, give 1. *(The tip and m open segments count 1 − m; the lotteries form a closed simplex, which counts 1.)*

**Steps that need not keep "undefined".** A program may answer without asking. Then the step on Y with "undefined" is not the enlargement of a function on Y, and one asks only that it respects information: more input never takes an answer back.

**Proposition 4.** Such a step leaves "undefined" in place or is constant. In the second case its constant is the only point left in place. *(Lean: `flat_step`, `flat_fixed`.)*

*Proof.* If the step gives a value on "undefined", it must give the same value on everything that says more, and everything says more than "undefined". ∎

So a loop of such steps either has "undefined" as a section, or contains a place that answers without asking, a ground in the sense of *Runs, Models and Grounds of a Loop*, Section 5, which then determines the rest. Kleene's least fixed point is the tip in the first case and the value of the ground in the second.

**Where the construction stops.** The passages are functions; relations and channels are taken up in Section 5c. For relations the three points part further. On the cycle of "greater than" on a finite chain of values, no non-empty set is carried to itself by going around, so there is no compatible model, with sets or with lotteries, and only "undefined" is left. For the slide of the unbounded line, "undefined" and the whole set stay in place and no lottery does (*The Line and the Circle*, where the tests stand, 1). The first row of Section 3 is thus seen in the third enlargement only. The fourth row is not of this kind at all: what is missing there is not a point but the agreement of the members of the family.

## 5b. A resting lottery for the line

*(Proved here or cited, as marked; the steps named are checked in Lean, `lean/Loops/LineLottery.lean`; illustrated in `scripts/contextuality/line_lottery.py`.)*

The slide of the line leaves no lottery in place (Section 2b). A lottery gives every set of whole numbers a share, and has to add up over countably many pieces. Ask only that it adds up over finitely many, and call this a *finite lottery*.

**Proposition 5.** (a) There are finite lotteries that the slide leaves in place. (b) Each of them gives every finite set the share 0 and every residue class mod m the share 1/m. (c) They do not agree on everything: the numbers from 0 on can have any share from 0 to 1.

*Proof.* (a) Take the share of a set among the numbers 0, …, N, and let N grow along an ultrafilter that contains no finite set. The limits add up over finitely many pieces, and the slide changes the share in a window by at most 1/(N + 1). *(Lean, `exists_top`. Known since Banach; it says that the whole numbers are an amenable group.)* (b) The m residue classes are carried into each other and add up to 1. A single number lies in a class of share 1/m for every m. *(Lean, `residue`, `point_null`.)* (c) The windows above give the numbers from 0 on the share 1, windows on the other side give 0 *(Lean, `exists_bottom`)*, and mixtures everything between. ∎

**Is this where the fixed point of the line is?** Yes, and it is the first row of the table. By (b) the whole share lies outside every finite set, so at infinity. The finite lotteries form a compact convex set, which the lotteries do not, and the theorem of Markov and Kakutani then gives the resting point. The windows and the grounded programs of *Runs, Models and Grounds of a Loop*, which "approach a resting lottery that is not attained", approach these: every limit of them is one. And every reduction mod m carries each of them to the uniform lottery, the centre of the circle of m places. So the point to which the centres go as m grows, in *Loops inside a System*, Section 11, is not one point but this set, and it is seen from every circle as the centre.

**A lottery at infinity, and not an end.** Adding two ends to the line also gives points left in place. But an end in the fine sense, one that answers every question "is the value in A?" by yes or no, is never left in place: the slide exchanges the even and the odd numbers *(Lean, `no_fixed_end`)*. This is the translation of the staircase into the Liar (*Numbers on Loops*, Section 3). The two ends that one draws are left in place because they do not answer the question about parity.

**"Above" in full has an end.** Here the majority cycle and the staircase part again. Let U be such a fine end at the top of the line, one that contains all numbers above any given one, and let every variable have the value "U": a set of values has the share 1 if it belongs to U and 0 otherwise.

**Proposition 6.** Let n ≥ 3 variables on the whole numbers have the contexts "x_i is above x_{i+1}".
(a) There is a model with finite lotteries in which every context is certain, and one finite lottery over assignments that agrees with it on all questions about the values of single variables, asked together in any context.
(b) No finite lottery over assignments makes all n statements certain.

*Proof.* (a) Draw the variables one after the other, the last first, each "near U" and above the one before: a set of pairs has the share 1 if, for U-most y, U-most x are paired with y. Then x is above y with share 1, since U contains all numbers above y. For a set of the form "x in A and y in B" the share is 1 exactly if A and B both belong to U, in whatever order the two are drawn. Drawing all n in this way gives a lottery over assignments that shows every context except the last, and in the last the right answers to all questions of that form. (b) Finitely many sets of share 1 have points in common, and no assignment satisfies all n statements. ∎ *(Lean, `lean/Loops/LineEnd.lean`: `prop6a`, with `near_above`, and `no_cycle`. For (a) the lottery over assignments there gives all variables one value drawn near U, which is enough for the questions about single variables; that the one drawn step by step also shows every context but the last in full is not checked.)*

So the majority cycle has a resting point at infinity as long as one asks only where each alternative stands, and not how two of them compare. All stand at the same place, at the top, and each is above the next. What exposes the cycle is the comparison itself. This is the other side of *Numbers on Loops*, Proposition 11: no finite system of questions about single values shows the cycle. *(The first three sentences are a reading.)* For the staircase this does not work, as its steps of one show in the residues.

**The loss of the staircase.** With finite lotteries the staircase has a model, and so it has a loss, if divergences are taken as the largest over all divisions of the values into finitely many sets. The loss is log (n/(n − 1)) per context, as for every loop of one-to-one steps without section. *(Proof of Proposition 1 of* Numbers on Loops*: the whole that cuts the loop at a random place exists as before, and reduction to a circle of m places, m not a divisor of n, shows that no whole does better. Lean, `lean/Loops/StaircaseLoss.lean`: `staircase_upper`, and `staircase_lower` with m = n + 1, for wholes that give a positive share wherever the model does.)* Its price log k is without bound, since the uniform lotteries on all circles are seen in it.

**"Cannot be written down".** The existence in (a) uses the axiom of choice. Without it, in set theory with dependent choices only, one cannot prove that any finite lottery on the whole numbers gives every single number the share 0 (Solovay; Pincus and Solovay 1977), so by (b) none that the slide leaves in place. Is this the form that the outside takes here? We think not, for three reasons.

1. *What the resting lotteries have in common can be written down.* A set has the same share under all of them exactly when its share in windows of N neighbouring numbers tends to one value wherever the windows stand, and this value is the share (Lorentz 1948, for the numbers from 0 on). The residue classes are such sets. The half-line is not.
2. *What cannot be written down is only the rest*, the answers to questions for which the line itself has no frequency. It has to be chosen and not found, as a section of a loop with several sections is chosen. That is way 2 of the list in Section 3, a choice that the views do not supply, and it comes after the fixed point has been brought back by way 3.
3. *The other rows have nothing of the kind.* The centre of a disc or the tip of a cone can be written down. So the feature belongs to this repair and not to repairs in general.

What the repair costs can be said exactly. Each single number has the share 0 and all together have the share 1. So the pieces agree over every finite division and do not add up over the division into single points. The failure to glue has not gone; it has moved from the loop to the division of the line into its places. *(The last sentence is a reading.)*

**Two motions.** Let the free group on two generators a and b move its own elements, which are the words in a, b and their inverses without cancellation. Here the same step does not help.

**Proposition 7.** No finite lottery on the words is left in place by both generators.

*Proof.* Let A and A′ be the words that begin with a and with its inverse, and B and B′ the same for b. Multiplying by a carries A′ onto all words outside A. So if the lottery is left in place, A and A′ have the share 1 together, and so have B and B′. But the four sets are disjoint. ∎ *(Lean, `no_share`, for any two motions with four such sets; `free_no_share` in `lean/Loops/LineEnd.lean` for the free group on two or more letters. The argument is the one behind the theorem of Banach and Tarski.)*

In the language of bets (*Loops of Relations*, Proposition 11) two bets win at every word: stake on "the next word begins with the inverse of a" against a move by that inverse, and the same for b. The gain is 2 at the empty word and 1 at every other. That proposition is for finite sets. With finite lotteries it holds for every set: *for any family of maps of a set to itself, either all members leave some finite lottery in place, or a finite combination of bets with bounded stakes wins at least a fixed amount at every value.* The proof is the same, with functions of positive lower bound in place of positive functions; for groups it is Dixmier's criterion for amenability †. *(Lean: `mean_or_bets` in `lean/Loops/BoundedBets.lean`, with a finite lottery given by its averages of bounded functions.)* With ordinary lotteries the alternative fails, and the slide is the example: it leaves no lottery in place, and no such bets win.

So finite lotteries are exactly what the first row lacks, and the first and the fourth row of the table are separated by them. For the line the fixed point is at infinity and can be brought back. For two free motions, filling in what is at infinity brings nothing back, since the bets win there as well. What is missing then is agreement and not a point.

## 5c. The cone for relations and for channels

*(Propositions 8 to 10 are elementary and proved here; checked in Lean, `lean/Loops/Cone.lean`. The theorem of Birkhoff and the existence of a resting lottery are cited. The readings are marked.)*

Section 5a took passages that are functions. A relation allows several values for one, or none. A channel gives a lottery for each value. Which point do all of them carry along?

**The enlargements.** They have to go with the passages, so there are fewer.

- *Relations.* TY is the sets of values, and a relation sends a set to the set of all values it allows for some member. The empty set has to be admitted, since a relation may allow nothing. "Undefined" with a single added point is no longer an enlargement, since a relation does not keep single values single. Its place is taken by the empty set. So the first two enlargements of Section 5a have become one, with "undefined" as its least and "any value" as its largest point.
- *Channels.* TY is the lotteries, and a channel sends a lottery to the lottery of its results.
- *Channels that may fail,* that is, give no answer with some chance. TY is the weights with a total of at most one. The cone of Section 5a lies in it, as the weights on a single value, and its tip is the weight zero.

**Proposition 8 (the point that all carry along).** Proposition 3 holds for every kind of passage for which the empty set of values has exactly one passage into each set: the choices of a point in every TY that all passages carry along correspond to the elements of T∅. So

| Passages | Enlargement | Carried along by all |
|---|---|---|
| relations, or total relations only | sets of values | the empty set, and nothing else |
| total relations | non-empty sets | nothing |
| channels | lotteries | nothing |
| channels that may fail | weights of at most one | the weight zero, and nothing else |

*Proof.* The proof of Proposition 3 uses only that passages compose and that there is one passage from the empty set. For the rows: the relation that starts from no values is total, and it sends the only set there is, the empty one, to the empty set; the channel that always fails sends every weight to zero; a function is a channel, so Proposition 2 excludes every lottery. ∎ *(Lean: `rel_natural`, `sub_natural`, and `no_lottery_for_all` of Section 5a.)*

So the answer of Section 5a stands: a point that every passage carries along is made from no value. With relations and with channels that may fail there is one, and it is the same "nothing" in two forms, no value allowed and no weight left.

**Proposition 9 (relations: the two ends).** The set of all values is carried to the set of all values by a relation exactly when the relation reaches every value. A set that every total relation onto the values leaves in place is empty or the whole. *(Lean: `rel_whole_iff`, `rel_two`.)*

*Proof.* The first is the definition. For the second, the relation that allows everything sends every non-empty set to the whole. ∎

So Proposition 1 and the first two rows of the table of Proposition 2 carry over, and the two points are the two ends of one enlargement. A relation can be read both ways, and read backwards "reaches every value" becomes "leaves no value without a partner". The whole set is kept in both directions by the relations that are total and onto; a family of sets kept in both directions round a loop is a compatible model (*Loops of Relations*, Proposition 1 (b)).

For one relation M of a set to itself, the sets it carries to themselves are closed under unions, so there is a largest. It can be the empty set alone: for "greater than" on a finite chain a set carried to itself has no largest member. This is the case named at the end of Section 5a, and it is now a statement about the least point of the enlargement and not a third truth value beside it.

**Proposition 10 (channels: the uniform lottery).** A channel from X to Y carries the uniform lottery to the uniform lottery exactly when every value of Y is reached with the same total chance: the chances K(x, y), summed over x, are |X|/|Y| for every y. *(Lean: `channel_uniform_iff`.)* For a channel of a set to itself these are the doubly stochastic ones, and those are exactly the lotteries over renamings (Birkhoff 1946†; in Mathlib as `doublyStochastic_eq_convexHull_permMatrix`).

So for channels Proposition 1 and the third row of Proposition 2 are one statement: the uniform lottery is kept exactly by renamings drawn by lot. Among the weights of at most one, the renamings leave in place a whole segment, the uniform weights of every total, from the tip of the cone to the uniform lottery.

**One loop and all loops.** A channel of a finite set to itself always leaves some lottery in place (Krylov and Bogolyubov, as cited below). So every loop of channels on finite sets has a section among lotteries (*Runs, Models and Grounds of a Loop*, Proposition 5). With Proposition 8 this says where the difficulty is for channels: never in one loop, and always in asking one lottery to serve all. It is the fourth row of Section 3, agreement, and the two constant channels of Proposition 2 are its smallest case. For relations one loop can already leave only the empty set in place. For channels that may fail the same holds: a channel that fails with a fixed chance ε > 0 at every value leaves only the weight zero in place, since the total weight is multiplied by 1 − ε. *(Lean: `fail_zero`.)* This is the contraction of Section 6 read as a passage: the ground makes every run fail to come back with the chance ε, and what returns unchanged is nothing.

| Passages | Point carried by all | Other point kept by all renamings | One loop on finite sets |
|---|---|---|---|
| functions | "undefined" | whole set, uniform lottery (in their enlargements) | a non-empty set and a lottery are always left in place |
| relations | the empty set | the whole set | possibly the empty set alone |
| channels | none | the uniform lottery | a lottery is always left in place |
| channels that may fail | the weight zero | the uniform weights of every total | possibly the weight zero alone |

*Reading.* With functions, "undefined", "any value" and the uniform lottery looked like three repairs. With relations the first two are the two ends of one scale of sets, and "undefined" cannot be told from "no value fits": a relation that allows nothing and a question that was not asked give the same point. With channels there is no repair that always works, and none is needed for a single loop. The need comes back when the passage can fail, and then the repair is the tip of the cone again. *(Interpretation.)*

## 6. Gödel and Löb

*(Cited theorems; the placement in the table is a proposal.)*

**Gödel, in the table.** In arithmetic the fixed point always exists as a sentence: for every property of sentences there is a sentence that says of itself that it has it. What fails is on the side of the values. Exchange "provable" and "refutable", two values with a jump between them, and the sentence that says "I am not provable" can take neither. It lands in the jump: undecided. Its truth is settled from outside, in a stronger system, and there the same happens again. So Gödel's sentence is the third row with the repair refused, and its truth is the first row. In the notes: the sentence that says of itself that it is not provable can only be true and not provable (*Runs, Models and Grounds of a Loop*, Proposition 12).

**Löb is another kind of theorem.** Brouwer's theorem gives a fixed point from the shape of a space and says nothing about how many. A second kind of theorem gives one from the map: a map that brings all points closer together has exactly one fixed point, provided the space is complete (Banach †). Löb's theorem is of this second kind.

- In the logic of provability, every formula in which the unknown occurs only inside "it is provable that" has a fixed point, which can be written down and is unique up to equivalence (de Jongh and Sambin; uniqueness also Bernardi). Löb's principle and the existence of these fixed points imply each other over a weak base.
- In the topos of trees there is an internal form of Banach's theorem, every contractive map on an inhabited object has exactly one fixed point, and it is proved by Löb's rule (Birkedal and others 2012).

So reference to oneself through "it is provable that" is a contraction, and what is a matter of choice in the first kind is decided in the second. This is the difference the notes found between a loop with two sections of which nothing chooses and the same loop for provability, where Löb's theorem excludes one (*Runs, Models and Grounds of a Loop*, the table after Proposition 12), and it is why two programs that cooperate if they can prove the other does need no outside to coordinate them (*Cooperation and Regard*, Proposition 1).

**The ground as a contraction.** A program that answers from a ground g with probability ε and otherwise asks one turn back has the equation x = εg + (1 − ε) xK (*Runs, Models and Grounds of a Loop*, Theorem 10). The right side, as a map on lotteries, brings any two of them closer by the factor 1 − ε, in the sum of absolute differences, because a channel does not increase that sum. For the turn, and for every channel that permutes the values, the factor is exact. The lotteries on a finite set are complete, so Banach's theorem gives exactly one solution, and k rounds from any start come within 2(1 − ε)^k of it. *(Proved; Lean, `step_contracts`, `step_contracts_iterate`, `step_perm` in `lean/Loops/LoopMeasures.lean`.)* So a rare ground stands with Löb's theorem in the second kind, and ε = 0, where no answer is grounded, is the first kind again: the map no longer brings points closer, and it has a fixed point by shape and possibly many. This answers test 4.

The second kind has its own first row. Halving on the interval without 0 is a contraction with no fixed point, because the space is not complete: the fixed point is the limit that is missing. So for both kinds, what is dropped last is the same assumption, and the fixed point goes to the same place.

| Kind | Gives | Needs | When it fails, the fixed point is |
|---|---|---|---|
| by shape (Brouwer, Lefschetz, Kakutani) | at least one, with a conserved total | compact, no holes, continuous, one map | at infinity, in the hole, in the jump, not common |
| by contraction (Banach, Löb) | exactly one | a contraction, a complete space | at the missing limit |
| by covering (Lawvere) | one for every map | something that takes itself in | outside, or the tip of a cone |

## 7. Tests

Each can fail.

1. **The index on a loop of contexts.** *(Answered, Section 2b.)* For a loop whose values are a finite set and whose monodromy is a map, the fixed points have index 1 each and the total is the number of fixed points, so nothing is conserved. Find the setting in which a loop of the notes has a total that is fixed in advance: lotteries over the values, where the total is 1, are the first candidate. Then say what "index leaving" is when the values are extended from a cycle of m places to the unbounded line.
2. **The adversary as a family.** *(Answered for the loop of two contexts: the condition is that the family is closed under choosing a member separately at each point, and it is not of the kind of amenability;* Loops of Relations, *Section 5. For any family of channels on a finite set the condition is that no combination of bets wins at every value, and for opponents who see only a cell it is that the lottery evens out the differences inside the cell; Section 5a there.)* For the loop of two contexts with an adversary (*Loops of Relations*, Section 3), write the family of maps on lotteries. Decide whether the condition for a common fixed point is a property of the family that can be stated without naming the game, and whether it is of the kind of amenability.
3. **The cone.** *(Answered for passages that are functions, Section 5a: one construction, with one symmetric point each, and the difference is which functions carry the point along. For relations and channels, Section 5c: what all carry along is the empty set, or the weight zero where a channel may fail, and nothing where it may not.)* State "adding a third truth value", "adding the uniform lottery" and "adding undefined" as one construction on one kind of object, and prove for it the one statement that the monodromy of a loop has a fixed point at the new point. If this needs different objects in the three cases, say what the difference is.
4. **Contraction in the notes.** *(Answered: it is, with the factor 1 − ε; Section 6.)* A program that grounds itself at a random depth (*Runs, Models and Grounds of a Loop*, Theorem 10) has a unique value. Decide whether this is a contraction in a suitable distance, so that it belongs with Löb in the second kind.
5. **Lawvere with two topologies.** McCallum's condition has one set with a finer and a coarser topology. Compare it with a view and the description of that view (*Agreement between Views*, Section 2), where the description is made from outside and tells fewer things apart.

6. **A total for maps with cuts.** *(Answered in Section 3b: the total is the Lefschetz number of the filled map, known since Eilenberg and Montgomery; on the interval each cut carries an index and the indices add up to 1; the cut has to be one element in the sense that its jump is filled; on a space with a loop the filling is a choice and the total depends on it.)* Define a Lefschetz number for maps that are continuous on finitely many pieces, with each cut as an element, so that it equals the count of the space for every map that can be reached from the identity by deformations and cuts. Check it on the exchange of two halves of an interval and on the Liar, and decide whether the cut must be kept as one element for this to hold. We have not found this in the literature and have not searched for it thoroughly.
7. **The count on the loops of the notes.** *(Answered, Section 2b.)* Take the values of a loop of contexts as a finite set, the lotteries over them as the next level, and compute the two counts and the count of what is added. Compare the result for a cycle of m places with the statement that the turn leaves exactly one lottery in place, and say what the sum becomes as m grows and the cycle turns into the line.
8. **Degrees.** Replace the count by a magnitude in Leinster's sense on the same examples, and see whether the relation of Section 2a survives with numbers that are not whole.

## References

How far each was read is said in brackets. † cited from memory, not looked up.

- Arkowitz, M. and Brown, R. F. (2004). The Lefschetz–Hopf theorem and axioms for the Lefschetz number. *Fixed Point Theory and Applications* 2004, 465090. arXiv:math/0403421. [Abstract and extracts; for the properties of the index.]
- Banach, S. (1922). Sur les opérations dans les ensembles abstraits et leur application aux équations intégrales. *Fundamenta Mathematicae* 3, 133–181. †
- Bauer, A. (2017). On fixed-point theorems in synthetic computability. *Tbilisi Mathematical Journal* 10(3), 167–181. [Abstract and the author's summary.]
- Bauer, A. and Hanson, J. E. (2024). The countable reals. arXiv:2404.01256. [Abstract and the statement of Theorem 7.1.]
- Bernardi, C. (1976). The uniqueness of the fixed point in every diagonalizable algebra. *Studia Logica* 35, 335–343. [Through later papers.]
- Birkedal, L., Møgelberg, R. E., Schwinghammer, J. and Støvring, K. (2012). First steps in synthetic guarded domain theory: step-indexing in the topos of trees. *Logical Methods in Computer Science* 8(4). arXiv:1208.3596. [Extract with the statement of Theorem 2.9; journal details †.]
- Birkhoff, G. (1946). Tres observaciones sobre el álgebra lineal. *Universidad Nacional de Tucumán, Revista, Serie A* 5, 147–151. †
- Bittner, F. (2004). The universal Euler characteristic for varieties of characteristic zero. *Compositio Mathematica* 140, 1011–1032. arXiv:math/0111062. [Abstract.]
- Boolos, G. (1993). *The Logic of Provability*. Cambridge University Press. Chapter 8. [Opening of the chapter, for de Jongh and Sambin.]
- Bowszyc, C. (1968). Fixed point theorems for the pairs of spaces. *Bulletin de l'Académie Polonaise des Sciences* 16, 845–850. [Through Arkowitz and Brown, Corollary 2.3, and a later statement of the theorem; title and journal details †.]
- Chichilnisky, G. and Heal, G. (1983). Necessary and sufficient conditions for a resolution of the social choice paradox. *Journal of Economic Theory* 31, 68–87. [Abstract and later statements of the theorem.]
- Cromme, L. J. and Diener, I. (1991). Fixed point theorems for discontinuous mapping. *Mathematical Programming* 51, 257–267. †
- Day, M. M. (1961). Fixed-point theorems for compact convex sets. *Illinois Journal of Mathematics* 5, 585–590. [Through lecture notes and later papers.]
- Eilenberg, S. and Montgomery, D. (1946). Fixed point theorems for multi-valued transformations. *American Journal of Mathematics* 68, 214–222. †
- van den Dries, L. (1998). *Tame Topology and O-minimal Structures*. Cambridge University Press. [Through later papers that state its Chapter 4 results.]
- Hadwiger and Lenz: the unique valuation on polyhedral sets. [Through Propp's notes; original papers not seen.]
- Higuchi, J. R. (2025). A survey on Lawvere's fixed-point theorem. arXiv:2503.13536. [Abstract and the section on topological variants.]
- Górniewicz, L. (2006). *Topological Fixed Point Theory of Multivalued Mappings*, second edition. Springer. †
- Kakutani, S. (1941). A generalization of Brouwer's fixed point theorem. *Duke Mathematical Journal* 8, 457–459. [As used in *Where the Symmetry Goes*.]
- Klee, V. (1961). Stability of the fixed-point property. *Colloquium Mathematicum* 8, 43–46. †
- Kuperberg, K. (1994). A smooth counterexample to the Seifert conjecture. *Annals of Mathematics* 140, 723–732. [Through surveys by Hurder and Rechtman; journal details †.]
- Lawvere, F. W. (1969). Diagonal arguments and Cartesian closed categories. *Lecture Notes in Mathematics* 92, 134–145. [As used in *Loops inside a System*.]
- Lefschetz, S. (1926). Intersections and transformations of complexes and manifolds. *Transactions of the American Mathematical Society* 28, 1–49. [Through accounts of the theorem; details †.]
- Leinster, T. (2013). The magnitude of metric spaces. *Documenta Mathematica* 18, 857–905. arXiv:1012.5857. [Abstract and introduction.]
- Löb, M. H. (1955). Solution of a problem of Leon Henkin. *Journal of Symbolic Logic* 20, 115–118. †
- Majadas-Moure, A. O. and Mosquera-Lois, D. (2023). Integration with respect to the Lefschetz number. arXiv:2312.02909. [Read in part.]
- McCallum, R. (2020). Brouwer fixed point theorem as a corollary of Lawvere. arXiv:2005.01563. [Abstract and introduction.]
- Propp, J. (2002). Euler measure as generalized cardinality. arXiv:math/0203289. [Introduction.]
- Lorentz, G. G. (1948). A contribution to the theory of divergent sequences. *Acta Mathematica* 80, 167–190. [Through later papers on almost convergence; details †.]
- Pincus, D. and Solovay, R. M. (1977). Definability of measures and ultrafilters. *Journal of Symbolic Logic* 42, 179–190. [Abstract; details †.]
- Schanuel, S. H. (1991). Negative sets have Euler characteristic and dimension. *Lecture Notes in Mathematics* 1488, 379–385. [Through Propp, Beke and Leinster.]
- That a compact space has an invariant lottery for every continuous map (Krylov and Bogolyubov), the theorem of Markov and Kakutani in its usual form, the theorem of Poincaré and Hopf, the index 2 of the fixed point of a slide of the sphere, and Kleene's theorem for ordered sets: standard, †.
- *Fixed Points Seen from Inside the Flow* (working note, repository ways-of-looking-at-physics).
- *The Line and the Circle*; *The Switch Between Fixed Point and No Fixed Point*; *Loops of Relations*; *Runs, Models and Grounds of a Loop*; *Agreement between Views*; *Numbers on Loops*; *Where the Symmetry Goes*; *Cooperation and Regard* (working notes, this repository).
