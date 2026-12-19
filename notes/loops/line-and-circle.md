# The Line and the Circle

*Orientation note for readers and working sessions who meet the informal language of this project ("perspective", "from inside and from outside", "one level up", "the point at infinity"). It states one geometric picture in plain steps, says which statements in the notes it corresponds to, and names what it does not cover. The picture is interpretation. The mathematical facts in it are standard and cited from memory (†). The note contains no results.*

## 1. The picture

**Step 1. From a point on a loop, the loop is a line.** Take a circle and a standpoint on it. From there the rest of the circle spreads out as a line: the standpoint is at 0, and the opposite point is infinitely far away in both directions (stereographic projection †). So there are two sides, "this way" and "that way", and they never meet. The point at infinity is not a point of the loop that is special in itself. It is the opposite of whoever looks, and every standpoint has its own.

**Step 2. From off the loop, the two ends are one point.** Seen from the plane in which the circle lies there is one loop, and all its points are alike. Passing from the line to the circle is not a change in the thing. It is a change of standpoint.

**Step 3. "Not this" is a map of the loop without a fixed point.** Send every point of the circle to the opposite point: the half turn. It exchanges each standpoint with its point at infinity. No point stays where it was. Asked on the loop, "which point is its own opposite?" has no answer.

**Step 4. One level up there are fixed points, and they are not on the loop.** Take the circle as the equator of a sphere. Turning the sphere about its axis moves the equator along itself and leaves the two poles in place, one in each half, each the mirror image of the other in the equator. From a pole all points of the equator are alike.

**Step 5. The two kinds of infinity are one, met in different places.** Move along the sphere away from one pole and toward the other, and measure distance by the motion itself. Then both poles are infinitely far and never reached, and the sphere without them is a cylinder: the distance along it and the angle around it are the real and the imaginary part of one coordinate †. Turning about the axis and flowing from pole to pole are the two parts of one motion with a complex rate, and they have the same two resting points. What the motion looks like depends on the loop one stands on:

| Loop | Carried along itself by | Resting points |
|---|---|---|
| A circle around the axis, such as the equator | The turning | None on the loop; one in each half |
| A circle through both poles | The flowing, from one pole to the other | Two on the loop: its two ends, infinitely far for anyone on it |
| The limiting case in which the two poles coincide | A slide | One on the loop: the point at infinity |

No motion of this kind is without a resting point on the sphere † (the opposite-point map of the sphere itself is not of this kind; it belongs to the next level, Step 6). So a missing fixed point, a fixed point at infinity and a fixed point one level up are not three situations. They are one situation seen from three standpoints.

**Step 6. The tower runs in both directions and has no end.** *Upward:* add a point at infinity to the plane and it is a sphere; the sphere is the equator of the next sphere; each has its opposite-point map without a fixed point, and each gets fixed points one level up †. *Downward:* a point is a line seen end on. A direction is a whole line through the observer; a point of the ordinary sphere is a whole circle in the sphere that lies in four dimensions, where two turns are independent of each other †. Seeing the line or the circle as a point is having a frame too small to resolve it. This step down exists in dimensions 1, 2, 4 and 8, which are those of the four normed division algebras, and then stops † (*A Ladder of Lost Properties*). Going up is filling in. Going down is forgetting.

## 2. How to read the project's words

- **A perspective** is a standpoint on some level: a point on a loop or on a sphere. The word is left undefined in the project on purpose, since a definition would itself be one standpoint. The picture is a model of the word and does not bound it.
- **From inside** means from a standpoint on the level in question. There the opposition is real and has no resolution (Steps 1 and 3).
- **From outside** means from one level up. There the two sides are parts of one figure, and something stays in place that the lower level does not contain (Steps 2 and 4).
- **The paradox** is the attempt to have the view from outside while standing inside: to name a point of the loop that is its own opposite. It is the same at every level.
- **No view from nowhere.** Every outside is the inside of the next level. This is the form of Tarski's theorem †: the truth of a language can be defined in a richer language and not in itself, and there is no richest one.

## 3. Dictionary to the notes

| In the picture | In the notes | How exact |
|---|---|---|
| A map of a loop, and whether it leaves a point in place | A loop of contexts has a global section exactly when its monodromy has a fixed point (*Loops of Relations*, Proposition 1) | Exact; checked in Lean. This is what makes the picture more than an image |
| The half turn, closing after two turns | The Liar: a move of order two, with a section on the double cover (*Loops of Relations*, Proposition 2) | Exact |
| A slide along a line that never returns | A Condorcet cycle on a line: a move of infinite order, no section on any cover (same) | Exact |
| The opposite-point map of a sphere | Reversing every preference, on a sphere of profiles (*Cycles and Twists*, Proposition 6; *The Global Form*) | Exact |
| A resting point off the loop | The uniform lottery over a cycle; mixed strategies; a third truth value; the random fallback of CORE (*Two Kinds of Loop*, Section 8; *Where the Symmetry Goes*, placement (iii)) | Exact in each case: a value is added that the map leaves in place |
| Unreachable from inside, an ordinary point from outside | The best course exists and cannot be computed by those whose computation it concerns (*What Cannot Be Defined from Inside*, Section 4) | A reading |
| No last level | Revising a rule by another fixed rule does not escape, to any finite depth (same note, Section 6) | A reading |

**The statements the later notes rest on.** One line each, with the note and the name in Lean, so that other notes can cite this list and not a chain of notes.

| In the picture | The statement | Where | In Lean (`lean/`) |
|---|---|---|---|
| A point the motion leaves in place | a loop has a section exactly when its monodromy has a fixed point | *Loops of Relations*, Prop. 1 | `Loops/LoopsOfRelations.lean`, `prop1a` |
| How many turns until it closes | for a free move of order k the loop closes on the k-fold cover and on no smaller one; for infinite order never | same, Prop. 2 | `prop2_section`, `prop2_cover` |
| A motion the others choose | they can leave no point in place exactly when no point stays for all their answers | same, Prop. 3 | `prop3` |
| One lemma for loop, symmetry and adversary | sections over contexts joined at junctions are the common fixed points of the motions at the root | same, Section 5 | `Loops/CommonPoint.lean`, `junctions`, `spliced_common` |
| What a lottery can repair | against opponents who see only a cell, a lottery guarantees what the best single cell does; for any family, a common lottery or a sure bet | same, Section 5a | `Loops/JointAnswers.lean`, `guarantee_cells`, `no_common_iff` |
| A symmetry at one profile | a neutral answer exists exactly when the stabiliser of the profile leaves it in place | *Where the Symmetry Goes*, Section 7 | `Symmetry/Isotropy.lean`, `isotropy` |
| The loop closed by a program run on itself | a loop has a section exactly when some system contains a program that goes around it on the diagonal; without one the diagonal leaves every system | *Loops inside a System*, Thms. 1 and 3 | `Loops/LoopsInSystems.lean`, `section_iff_realised`, `antidiagonal_not_row` |
| "Does not halt" as the added point | a program that goes around a loop without section does not halt on itself | same, Thm. 4 | `diverges_of_realises` |
| A lottery as the point off the loop | a model of a loop is a lottery that the monodromy leaves in place | *Runs, Models and Grounds of a Loop*, Prop. 5 | `Loops/LoopModels.lean`, `closes` |
| How nearly it closes | the non-contextual fraction is the largest probability that a run returns | same, Thm. 6 | `returning_mass` (one half) |
| A rare ground | an answer from a ground with probability ε gives one lottery, moved by at most 2ε | same, Thm. 10 | `Loops/GroundedLoop.lean`, `fixed_unique`, `moved_le` |
| Every model as a history | every model of a loop is a mixture of sections of finite covers, divided by the turns | *Covers and Division*, Prop. 2 | `Consistency/CoversDecomp.lean`, `prop2` |
| What kind of point is added | "undefined", any value and the uniform lottery are each the one symmetric point, and differ in the passages they survive | *Where the Fixed Point Goes*, Section 5a | `Loops/Cone.lean` |
| Every outside is the inside of the next level | what describes a level is outside it or has a value that the step leaves in place; levels are strictly ordered and there is no last one | *Agreement between Views*, Section 2a | `Loops/EveryLevel.lean`, `outside_or_fixed`, `below_irrefl`, `exists_common_extension` |
| What forcing a whole costs | at most log n/(n − 1) per context, reached exactly without any common part | *Numbers on Loops*, Section 1 | `Loops/LoopMeasures.lean`, `loss_ge`, `div_le` |
| Counting the sections step by step | the trace of the product of the tables around the loop is the number of sections; for one-to-one steps the sum of the numbers by which the resting states are multiplied; for channels, weighted by the lottery, the chance that a run returns which forgets its start | same, Section 2, Prop. 9 | `Loops/LossAsPrice.lean`, `trace_count`, `trace_sections` |
| Two loops side by side | the loss of two independent models is the sum of their losses | same, Section 2, Prop. 8 | `chain`, `loss_add` |
| One loop read as another | for one-to-one steps, a translation exists exactly when the second has no fewer contexts and closes whenever the first does (in Lean for one monodromy against another, so for loops of equal length); the staircase goes to every turn, and "above" in full to none | same, Section 3, Props. 10 and 11 | `Loops/Translations.lean`, `equivariant_iff`, `order_three_levels`, `order_any` |
| The resting point of the line | lotteries that add up over finitely many pieces only; every reduction carries them to the uniform lottery; for two free motions there is none | *Where the Fixed Point Goes*, Section 5b | `Loops/LineLottery.lean`, `exists_top`, `residue`, `no_share` |
| A sphere in place of the circle | variables on lines, contexts on faces; all can be satisfied exactly when the total is zero, and all but one always | *More than Loops*, Prop. 2 | `Loops/MoreThanLoops.lean`, `solvable_iff`, `all_but_one` |

The notes close the line of a Condorcet cycle by *wrapping* it around a circle, so that a whole number of steps returns. The picture closes a line by *adding one point*. These are different constructions.

## 4. The question this serves, and what the picture lacks

Key question K3 of the roadmap asks for one statement covering the loops of *Cycles and Twists* and the diagonal of *Walls and Strategy*. The working conviction of the project is that they are one paradox met in different ways. In hand are a common form (a loop, its monodromy, three cases) and one stated difference: the strategic obstruction concerns a fixed point for every choice of the opponents, the others a fixed point for some. In the terms of this note:

*Is every obstruction of the project a motion of a loop that leaves no point of it in place, seen from a level on which the same motion has its resting points?*

The picture lacks the adversary. A family of motions has a resting point each and need not have one in common. Tests that can fail:

1. **The reduction.** *Loops of Relations* turns a Condorcet cycle into a Liar cycle by counting mod 2. Find what this is in Step 5, where a slide is a limit of turns, or show it is nothing there.
2. **The adversary.** State the strategic diagonal as a family of motions of one loop, with the condition for a common resting point one level up. Compare with the forms on which the barrier vanishes (*What Cannot Be Defined from Inside*, Section 7).
3. **Beyond single loops.** The contexts of Arrow's theorem are triples and do not form one loop. Reduce them to loops, or find what replaces the loop.
4. **No self-reference.** Majority cycles involve no program that reads itself. If the picture is right, the monodromy does what self-application does in the diagonal. State this as a map between the two settings, or find where it breaks.

**Where the tests stand.** *(Added after the tests were tried; the statements are in* Loops inside a System *and* Runs, Models and Grounds of a Loop, *checked in Lean unless said otherwise.)*

1. **The reduction: met.** Counting mod m wraps the line around a circle of m places and carries the slide to the turn. The Liar is the turn of two places, the Condorcet staircase the slide. The turn leaves exactly one lottery in place, the uniform one, which is the centre of the circle and lies off the loop at distance m/2π; the slide leaves none, and the uniform lottery on N consecutive places is moved by 1/N at two places. As m grows the turn becomes the slide and the centre goes to infinity. So in Step 5 a fixed point one level up and a fixed point at infinity lie on one scale, and "at infinity" means approached and not attained (*Loops inside a System*, Section 11).
2. **The adversary: met on the loop, and differently one level up.** The family of motions has a common resting point on the loop exactly when some strategy is a best reply to every allowed answer, and this is the exact condition for a strategist that is always right (Theorem 5 there). Among lotteries nothing is gained against opponents who can answer anything; against opponents who must themselves reply rationally a lottery can be a common resting point where no strategy is (Section 10 there; the exact condition is in its Section 10a). So one level up helps a rule and, against arbitrary opponents, not a participant. In stages at which every side answers the last state the family reduces to the one motion the others choose, and rest needs a fixed point of that one only (*Runs, Models and Grounds of a Loop*, Theorem 3).
3. **Beyond single loops: met for three alternatives.** For the Gibbard–Satterthwaite theorem the single loop is replaced by a product of loops, one for each voter's turn around the rankings, whose squares carry no winding exactly because each report is a best reply whatever the others report; each voter then has a whole-number winding, unanimity makes them add up to one, and a whole number cannot be divided (Section 9 there; *The Global Form*, Section 7, where Arrow's theorem has the same form). For game forms with any strategies the product of loops stays, as that of the players' rankings, and its squares are flat whenever equilibria exist and have one outcome; they are not when players look ahead over stages (Section 9a there). Beyond three alternatives the rankings form a sphere and not a circle; what a loop's monodromy becomes there is in *More than Loops*.
4. **No self-reference: met.** A loop has a global section exactly when some system of programs contains a program that goes around it on the system's own diagonal. The monodromy is the relation that the diagonal argument applies, and self-application supplies only the point at which the loop closes (Theorem 1 there).

The sentence of Step 5, that a missing fixed point, a fixed point at infinity and a fixed point one level up are one situation, has this counterpart for a loop without section: no program inside a system goes around it on the diagonal; where programs need not halt, the one that tries never arrives at a value; and the function that would do it is a row of a larger system, whose own diagonal is outside again (Theorems 3 and 4 and Proposition 6 there). The picture still lacks what Section 7 of *Loops inside a System* lists: scenarios that are not products of loops, and probabilistic models.

## References

Cited from memory, not checked (†): stereographic projection, the opposite-point map of spheres, and the fibrations of spheres over spheres in dimensions 1, 2, 4 and 8, as in any textbook of topology; the motions of the sphere that preserve circles and their fixed points, as in Needham, T. (1997), *Visual Complex Analysis*, Oxford; Tarski, A. (1936), Der Wahrheitsbegriff in den formalisierten Sprachen, *Studia Philosophica* 1, 261–405.
