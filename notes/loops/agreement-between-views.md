# Agreement between Views: A First Frame

*Working note. It writes down one frame for a general theory of agreement: how limited views of something combine into a whole, and what happens when they do not. The notes of this repository show in several places that an obstruction in social choice, a logical paradox, contextuality and a diagonal argument have the same form. This note proposes what they are cases of, so that passing from one to another can become a statement and need not be argued again each time. Except in Section 7a, which computes the loss and the price on loops, nothing new is proved here, and every result is cited from the note where it is proved; the frame, the reading of Lawvere's theorem as a law in Section 2, the models of Sections 3a and 3b, the three words of Section 4 and the count in Section 7 are proposals, and each is marked. Literature was read as abstracts or extracts in December 2026, and how far is said in the references. The note is itself one view of its subject, and Section 2 says what follows from that. It continues* The Line and the Circle *and the tests named there.*

## 1. The situation

Several views are given. Each is consistent in itself, and any two that overlap agree on what they share. The question is whether there is a whole of which they are the views.

Sometimes there is none.

- A cycle of sentences, each saying of the next that it is false, with an odd number of them. Any two neighbours can be given truth values; all of them together cannot.
- Three voters with the rankings abc, bca, cab. Each pair of alternatives has a majority; the majorities together are not a ranking.
- Measurements in quantum physics. Each set of measurements that can be made together has outcomes with definite statistics; no assignment of outcomes to all measurements at once gives these statistics.
- A program that is run on itself and then contradicted. Every single computation is fine; no program computes the table of all of them.

That one mathematics describes the first three is the work of Abramsky and his co-authors. That the fourth belongs with them is, for single loops, a theorem of this repository (Section 5). The intuition behind this note is that this is no accident: these are attempts to combine limited views into one whole, and they fail for one reason. The whole does not have to be a single thing that is there independently of who looks.

## 2. The condition that comes first: a description is a view

This is the hardest part, and it constrains everything after it.

A theory of views would seem to need a place to stand from which all views are visible: the list of standpoints, what is seen from each, how they overlap. Taking that place is an act, and the act makes something: one more view, which the collection described did not contain. The collection of all sets is the familiar case. If it were a set, it would contain the set of all sets that are not members of themselves, and that set cannot exist. So there is no description from outside that is complete, and the reason is the subject matter itself and not a lack of effort.

Ordinary mathematics is written from outside, and this is how it stays clear of paradox in the usual case: what it describes does not include the describing. The paradoxes appear when mathematics speaks about itself, or about something that does. Then the limits of the view show. Going beyond them leads to a higher level, where the same thing happens, without end.

The aim is therefore not to avoid stepping outside. It is to count the step: describing is an operation, and it yields a new object. And there is a place to start, because **this limitation holds for every view**, the new one included. What all views have in common is that they are views. That is a statement which can be made from any of them. A language for the theory has to be a language that describes its own limits.

**The law.** A view that takes itself in pays in one of two ways.

- *An outside.* Something about it is not in it. This is incompleteness: the true sentence that is not provable, the function that is not a row of the table, the richer language in which truth is defined.
- *A hole.* Its values contain a point that "not" leaves in place: a sentence with no truth value, a program that does not halt, a singularity.

These are the same infinity, kept outside or kept inside. Lawvere's fixed-point theorem, read as an alternative, states exactly this: if a collection of things can be applied to itself with values in Y, then either some function into Y is not given by any of them, or every map of Y to itself has a fixed point (Lawvere 1969; Yanofsky 2003). In this repository both halves are proved for loops: the function that would go around a loop without section on the diagonal is not a row of the system, it is a row of a larger system whose own diagonal is outside again; and where programs need not halt, "does not halt" is the value that the step leaves in place (*Loops inside a System*, Theorems 3 and 4; checked in Lean). *(The theorem is standard. Reading it as "an outside or a hole", and as the central law of a theory of views, is a proposal.)*

Complete and consistent together is possible only where nothing refers to itself. Between the two payments there are degrees: where the values are chances, "not" leaves one half in place, and a hole can be as small or as spread out as the view is certain. Section 3a takes this as the model to start from.

Three consequences.

**The paradox is only visible one level up.** From inside a single view nothing is wrong. That the views do not combine is seen from a view that takes in all of them, and from there it is an ordinary fact. That view was made by the act of describing, and it has its own outside. This is the form of Tarski's theorem: the truth of a language can be defined in a richer language and not in itself, and there is no richest one.

**Every measure is taken from somewhere.** Information is what one view can learn about another. So a quantity such as "how much is lost" does not belong to a system of views by itself. It belongs to a pair: a view, and the view from which it is assessed. Section 7 makes one case of this exact.

**Every definition limits.** A definition of "view" fixes what counts as one, and so is a view of views that leaves some out. The word is left undefined in this project (*The Line and the Circle*, Section 2). What follows is a model of it and does not bound it.

So a theory under this condition is not a final description. It is a form that holds at every level and that still holds when it is applied to its own description. Section 8 comes back to this.

## 3. One view and its outside

*(The picture in this section is interpretation. It guides the rest and is not derived. The second part says what the notes have of it.)*

A view cannot be defined from outside: a definition that took it in fully would be that view. Yet it is not nothing. What it knows is how it stands to everything else, and there is no more to it than that. One may think of it as a distribution of weight over everything that could be the case; Section 3a takes this literally.

- A view with no relation to anything could not be known of and plays no part.
- With relations in one direction only, nothing returns, and so nothing can fail to close.
- With relations in both directions, paths can return, and there are cycles.

The smallest cycle is a view relating to itself, and there the law of Section 2 applies. Whether there is a cycle is a matter of yes or no. But a view that relates to "everything else", when everything else relates back, already has a cycle: out and back. So having an outside is having one basic cycle, and this cycle is the relation and the boundary between the view and the rest.

**What the notes have of this.**

- *No cycle, no obstruction.* On contexts without a cycle, views that agree where they overlap always have a whole (Vorob'ev 1962; the first of the three mechanisms in *The Switch Between Fixed Point and No Fixed Point*). So the yes or no of a cycle is exactly where a paradox can begin.
- *The cycle out and back is a loop of two contexts.* Let the view have the values V and the rest the values E, with a relation from V to E (how the rest stands, given the view) and one from E to V (how the view stands, given the rest). An agreement is a value that the composite of the two leaves in place (*Loops of Relations*, Proposition 1). This is the loop of length two of that note's Section 3, where the view is a strategist and the rest are the other players. There the rest choose their edge, and the question becomes whether a value stays in place for every choice they may make. In the terms of the picture, the strategic obstruction is the basic cycle with an outside that answers.
- *The smallest cycle.* A loop has a global section exactly when some system of programs contains a program that goes around it on the system's own diagonal: applying a program to itself supplies the point where the loop closes (*Loops inside a System*, Theorem 1).
- *A distribution over what could be.* The models of a loop are the lotteries that the loop leaves in place (*Runs, Models and Grounds of a Loop*, Proposition 5). A rigorous proposal that takes the state of an observer as primary and puts a universal distribution over what it sees next is in Section 10.

## 3a. A model to start from: a view is a distribution

*(Proposal. The single facts used are standard or cited; putting them together as a model of a view is ours, and the loss is computed for loops in Section 7a.)*

**The model.** A view is a distribution of chances over what could be observed. It does not have this distribution as something it could inspect from outside; it is this information. Three things follow.

- *Certainty has a fixed total.* What a view is sure of is exactly what its distribution carries, and the chances sum to one. This is the natural unit. A measurement is a passage to another view, and in it some things become more certain and others less.
- *A paradox is a claim to more certainty than the distribution holds.* Complete certainty about everything is the extreme case.
- *Combining views loses particulars.* A view that takes in several others cannot keep all that each of them carries. How much it loses is a quantity (below).

**Being, not knowing.** The model does not say that a view knows its own distribution. That would be the self-relation of Section 2 again, and it has the same limit: a language can contain a function that gives the probabilities of its own sentences, and can be certain of each of these probabilities to within any open interval however small, but not exactly; exact knowledge is contradicted by a sentence that says its own probability is below a bound (Christiano and others 2013). So the smallest cycle, too, is a matter of degree.

**Coordinates relative to a reference.** Chances cannot be negative only when the point of reference is "nothing happens". Measured against a reference distribution, a chance can lie below the reference as well as above it. Write each chance as the reference times a factor and take the logarithm of the factor. Then:

- every real number is allowed, and the coordinates are fixed only up to one common constant, which is the freedom in "the chances sum to one";
- changing the reference changes every coordinate and no fact, so the reference is a re-description in the sense of Section 7;
- chance zero and chance one are not points of the space. They lie infinitely far out.

*The Liar in these coordinates.* One sentence has one coordinate θ, the logarithm of the odds that it is true. "Not" is the reflection θ ↦ −θ. Its resting point is θ = 0, chance one half. True and false are the two ends of the line. The hole of Section 2 is the origin; the two truth values are the points at infinity that the reflection exchanges; a missing fixed point and a fixed point at infinity (*The Line and the Circle*) are here the same line seen from its middle and from its ends. For a turn of k places, the coordinates form a space of dimension k − 1, the turn permutes the axes, and its resting point is the origin, the uniform lottery.

**Two ways of combining.** Let views be given on overlapping contexts.

- *Adding coordinates.* The log-coordinates of the views can be added. If every view gives positive chance to everything it allows, the sum is a distribution over the whole. This always works. But what this whole shows on each context is in general not the view that was given there.
- *Demanding the views back.* Asking for a whole that shows on every context exactly the given view is the question of a global section, and it can fail.

So the two payments reappear as the two ways: a whole always exists if the views need not be recovered exactly, and the exact views can always be kept if no whole is demanded. *(The first is how a distribution is built from local factors in statistical physics and in graphical models; the comparison of the two is the subject of the work on pseudo-marginals cited in* Covers and Division, *Section 3.)* The case that fails outright is the one at infinity: where views give chance zero, as in the Liar with definite truth values, the coordinates are not finite and the sum may allow nothing at all.

**The loss as a quantity.** The least divergence between the given views and what any whole shows on their contexts measures how much combining must lose. It is zero exactly when a whole exists, it is counted in bits, and it varies continuously with the views. A measure of this kind is known as the relative entropy of contextuality (Grudka and others 2014). On a loop it is not the log k of Section 7: it counts the contexts and not the turns (Section 7a).

**Positivity as a bound.** If chances below zero are allowed, every family of views that agree on their overlaps comes from a whole: this is a theorem (Abramsky and Brandenburger 2011, for the scenarios treated there). In the present terms a deviation below the reference is not forbidden; it is limited by the size of the reference, since a chance cannot fall below zero. Contextuality is then a demand for more deviation than the reference has room for. This is the second item above, "more certainty than the distribution holds", in a form in which it is a known theorem. *(The reading is ours.)*

**The same in physics.** *(Abstracts and extracts.)*

- *Certainty with a fixed total.* Brukner and Zeilinger (1999) define the information in one measurement and sum it over a complete set of mutually complementary measurements. The sum does not depend on the set chosen and is conserved in time; an experimenter can gain certainty about one variable only at the expense of others; and an elementary system carries one bit. Their measure is quadratic in the chances and is not Shannon's; a later paper derives the quadratic form from the invariance. So if this is the right notion of total certainty, the unit of the model is the sum of squared chances, and the logarithmic measures above are a second, different way of counting. Which belongs where is open.
- *A balance of knowledge is not enough.* Spekkens (2007) builds a toy theory on the principle that in a state of maximal knowledge what is known equals what is not known. It reproduces many quantum phenomena and, being local and non-contextual, not the violation of Bell's inequalities or the Kochen–Specker theorem. A fixed total of certainty alone therefore does not give the obstruction. In the present frame the obstruction needs a cycle (Section 3).
- *Divergence from a symmetry.* For a group acting on states, the asymmetry of a state is the entropy of its average over the group minus its own entropy (Vaccaro and others 2008); it equals the relative entropy to the nearest symmetric state, and it bounds how much can be learned about the group element from the state (Gour, Marvian and Spekkens 2009). For a definite position in an orbit of k positions this is log k. So the count of Section 7 is, in the simplest case, this known measure, and its reading as information about which element of the group relates two frames is the "whose bits" of that section.
- *Translations between views without a view from outside.* In the work on quantum reference frames each system describes the others, and the theory consists of the changes of perspective (Giacomini, Castro-Ruiz and Brukner 2019). One formulation has a perspective-neutral structure that contains all perspectives at once and through which they are changed; it comes with a redundancy in the description, and a measurement can be formulated only after reduction to a perspective (Vanrietvelde and others 2020; Yang 2020). So the neutral structure is not itself a view. This is close to Section 8, and the several formulations in use do not agree in all cases (Castro-Ruiz, Galley and Loveridge 2025).

**Strategy.** *What Cannot Be Defined from Inside* states the limit of Section 2 for shared goals: a participant without a universally correct strategist is a view that cannot contain its outside when the outside answers. Its second theorem already has lotteries as outcomes. The model would add a quantity to it: how far a strategy is from safe, in bits. *(Not worked out.)*

## 3b. From distributions to amplitudes

*(Proposal. Section 3a takes a view to be a distribution. This section asks whether the amplitude of quantum theory is the better starting point, and what an amplitude is in the present terms. The single facts are standard or cited; the reading is ours; nothing is computed. Test 9 of Section 12 is the first check.)*

**What an amplitude is.** It has a size and a phase, and in this frame the two are different kinds of thing.

- *The size is the natural coordinate of a distribution.* Besides chances and logarithms (Section 3a) there is a third way to write a distribution: by the square roots of its chances. In it the distributions lie on a sphere, and the distance on the sphere counts how many distributions in between can be told apart by sampling. For the states of quantum theory this statistical distance is the angle between them (Wootters 1981). Chances and logarithms are the two coordinates that belong to the two ways of combining in Section 3a; the square root stands between them. *(The last statement is from information geometry, †.)* So the size of an amplitude is already in the model of Section 3a.
- *The phase belongs to a passage.* The phase of a single view can be changed at will without changing any fact; it is a re-description in the sense of Section 7. An amplitude is therefore not a property of a view. It is given for a pair: for one view and another to which one passes.

**Loops of amplitudes.** What re-descriptions cannot change is the product of amplitudes around a closed path.

- *Out and back.* The amplitude from a to b times the amplitude from b to a is a real number that is not negative. It is the probability. So a probability is the loop of length two, the basic cycle of Section 3 between a view and what is outside it, and this is where the square in the rule for probabilities comes from.
- *Three or more.* The product around a loop of three or more views is a complex number. Its phase is the geometric phase of the loop and does not depend on any re-description (Mukunda and Simon 1993; the products are known as Bargmann invariants). This is the twist of Section 7 in continuous form.

A view is then its amplitudes to all other views. The distribution it is, in the sense of Section 3a, is the collection of its loops of length two. What a distribution cannot hold is the phases of the longer loops.

**What changes.**

- *The hole is no longer a special point.* With chances, the resting point of "not" is one half, the state of least certainty. With amplitudes, it is a state as sharp as "true" and "false", certain of another question (compare the title of Szangolies 2020). Every sharp state is fully certain of something. This is "certainty has a fixed total" in an exact form, and it is the quadratic total of Brukner and Zeilinger.
- *Values below zero need no reference.* They are there from the start.
- *Passages can be continuous.* The reversible maps of distributions on finitely many outcomes are the permutations. Between any two sharp states of quantum theory there is a continuous reversible path, and Hardy (2001) derives quantum theory from five axioms of which this is the only one that classical probability does not satisfy.
- *The number system matters, and it is the ladder.* Amplitudes can be real, complex or quaternionic. The sharp states of the simplest system then form a circle, a sphere of dimension two, or one of dimension four †, in line with the remark on spheres in Section 11. Only with complex amplitudes is the state of a composite fixed by what is seen on its parts together with their correlations; with real amplitudes pairs of parts are needed as well (Hardy and Wootters 2012). This is a statement about combining views, and it singles out one step of the ladder.

**The state of the whole is the view.** With amplitudes a whole always exists where it need not exist for distributions: the joint state. This is not a view from nowhere. It is the view's own account of everything else, to the best of what the view is. "Global" here means: all that is outside, as seen from here. Two things follow, and both are the law of Section 2.

- The account does not contain the view itself in full (Breuer 1995, Section 10).
- Two views each have such a whole, and each whole contains the other view. That the two need not combine is the content of the thought experiment of Wigner's friend: the friend assigns a definite outcome, Wigner assigns a superposition to the friend and the system, and under assumptions of locality and free choice there is no theory in which the facts of both are jointly facts for everyone (Brukner 2018). The question of a whole returns one level up, between wholes.

**Amplitudes as weights of cycles.** An amplitude is the amplitude of a wave, a wave is a motion around a circle, and a circle is a cycle. So one may take all possible cycles, of every size, give each a weight, and call the weight an amplitude. The repository has this picture with chances in place of amplitudes: every model of a loop is a mixture of cycles that close after k turns, for various k (*Covers and Division*, Proposition 2). With amplitudes as weights the following holds. *(Elementary linear algebra and Fourier analysis; the reading is ours; nothing is computed, and tests 3 and 9 are the checks.)*

- *The place on a cycle and the number of windings are two complementary questions.* A state that is sharp in one is spread evenly over the other, as with position and momentum.
- *Every loop that closes gets resting points.* On a loop that closes after k turns, the turn acts on the amplitudes over the k places, and there are k states that it only multiplies by a phase. A phase is a re-description, so as views these k states are left in place. One of them, with phase 1, is the uniform lottery. The other k − 1 cannot be seen in a distribution. This is the third option of Section 6, enlarging until something rests, carried out completely: nothing further needs to be added.
- *The hole is the sharp state of the other question.* The uniform lottery is spread evenly over the places and sharp in the winding. This is the exact form of the first item under "What changes" above.
- *A loop that never closes has its resting points only at infinity.* For the majority cycle on an unbounded line the turn is a shift that never returns. On the space of amplitudes over the line, which has infinitely many dimensions, the shift leaves no state in place: the candidates are waves of unbounded extent, and they are not states of the space. So "closes after k turns" against "never closes" becomes "has resting states" against "has them only at infinity". This is the distinction of *The Line and the Circle*, now as a property of one operator.
- *Where infinitely many dimensions come from.* A single loop that closes after k turns needs k dimensions. "Cycles of every size" has two readings. If every finite k is meant, these are the finite covers of the loop, the phases are roots of unity, and the dimensions are countably many. If no bound is meant, it is the line that covers the circle, the phases fill a circle, and the spectrum is continuous. Infinitely many dimensions enter when no bound on k is given, which is the situation of a view that does not know the size of its outside.

Three things are open. Mixtures of windings with chances already give every model of a loop, so amplitudes add something only where some question mixes windings; in physics that question is position, and for voting we do not know what it is. With several loops that do not commute, the weights of cycles are matrices and not numbers, which may be the step from complex to quaternionic amplitudes on the ladder; this is not worked out. And the resting states are not models: that the loop of three contexts has three resting states in this sense does not make its contextual models quantum models, and the limits that follow are unchanged.

**What amplitudes do not hold.** *(Known results; the application to the loops of this repository is to be worked out.)*

- *Three.* With sharp measurements, three questions that can be asked two at a time can be asked all at once †, so a loop of three contexts has no contextual model in quantum theory. The inequalities of the cycle scenarios are violated by quantum theory from four contexts on (Araújo and others 2013). The Liar on a triangle (*Covers and Division*, Section 2) and the majority cycle of three alternatives (*Loops of Relations*, Section 2) are loops of three contexts. So, read in this way, the smallest paradox of voting lies outside what amplitudes with sharp measurements hold. Whether unsharp measurements change this for the cases needed here is part of test 9 †.
- *A bound from four on.* For each cycle there is a largest violation that quantum theory reaches, below what views that merely agree on overlaps would allow (the Tsirelson bound; Araújo and others 2013). The Liar with definite truth values is beyond it.
- So amplitudes mark a region between distributions and signed measures (Section 3a). The model makes a claim that can fail: it says how much more than a distribution a view can hold.

**Not settled.** Why complex numbers, and why these rules, has derivations from axioms and no agreed answer. We know of no formulation in which amplitudes are given only between views, with no state of the whole written down by anyone; relational quantum mechanics has the aim (Rovelli 1996 †).

## 4. Three words, tried on two paradoxes

A language for this needs few words at first. Three are tried here.

- **View.** Left undefined.
- **Describing.** From a view that takes some views as a whole, a new view. Never the last one.
- **The same, as seen from.** Two things are the same for a view if that view cannot tell them apart. Sameness is relative to who compares.

**Russell.** Let U be any universe of sets, and let R_U be the members of U that are not members of themselves. Then R_U is not in U: if it were, it would be a member of itself exactly when it is not. So describing U yields an object outside U. What that object looks like depends on U. If no member of U contains itself, R_U is all of U. If every member of U contains itself, R_U is empty. "The set of all sets that are not members of themselves" is therefore everything in one view and nothing in another, and in every view it is outside. The paradox arises only when a single view is asked to be the last one. *(The first statement is the standard proof that there is no universal set, and the standard example of an indefinitely extensible concept, Section 9. The reading is ours.)*

**The Liar.** Take the two truth values and the sentence that says of itself that it is false.

- *Paying with a hole:* a third value that "not" leaves in place, or no value.
- *Paying with an outside:* the sentence is not true in the view it speaks about, and that fact belongs to a larger view, about which a new such sentence can be made.
- *Kept as it is:* the sentence is a sequence, true, false, true, false, and so on, each step the "not" of the one before. Nothing is wrong with the sequence.

The third word then says what the paradox was. A view that looks at every second step sees a constant: always true. The view that looks at the other steps sees always false. Each is consistent, and for each the sentence has a definite value. A view that looks at every step sees the two apart and has no single value to report. The demand for one value at once is the demand that these three views be the same view. This is the loop that closes after two turns, of *Loops of Relations*, Proposition 2, and the single "not" that no description makes smaller.

**What the trial shows.** Both paradoxes come out as one sentence each, and the same two payments and the same relativity appear in both. The three ways with the Liar are three known theories of truth (Section 6). What the three words do not yet carry is degree: how far apart two views are, and how certain. The words are discrete; the thing is not.

## 5. The frame

**A shape of standpoints.** There are standpoints, and ways of passing from one to another: restricting to a smaller view, going one step around a loop, renaming things by a symmetry, moving one stage forward in time, answering what another has done. Passages can be followed one after another.

**Values.** Each standpoint has a space of values: what can be the case from there. A passage carries values of one standpoint to values of the next. It may be a function, a relation, or a channel with probabilities.

**Agreement.** A choice of a value at every standpoint that every passage respects. Where passages return to where they started, this is a value that they leave in place.

In this frame four central statements of the repository are one question: something acts on a space of values; does it leave a point in place? Only what acts is different.

| What acts | A point left in place is | Where |
|---|---|---|
| One turn around a loop of contexts | a global section of the loop | *Loops of Relations*, Proposition 1 (Lean) |
| The renamings under which a profile stays the same | an answer that respects the symmetry | *Where the Symmetry Goes*, the isotropy lemma (Lean) |
| Every reply the opponents are allowed | a strategy that is right whatever they do | *Loops of Relations*, Proposition 3 (Lean) |
| The loops of a scenario, acting on the consistent histories over a cover | a non-contextual model | *Covers and Division*, Propositions 2 to 4 (partly Lean) |

*Status.* Each row is proved where named. The first three rows are instances of one lemma about a common fixed point (*Loops of Relations*, Section 5, Lemma 4; checked in Lean). The third differs from the second in the family that acts: the renamings are tied together by a group, and the opponents' answers to different strategies are independent of each other, so that one function already defeats every strategy if no strategy is right against all (Proposition 5 there). The lemma does not reach scenarios whose loops share contexts in which a value is left open. That the fourth row is an instance is not shown.

## 6. What can be done when nothing stays in place

When a motion has no resting point there are three things to do on its own level.

1. **Keep the orbit.** The answer is the whole set of positions and the motion among them. The majority relation at a cycle is this, and so is the Liar as a sequence.
2. **Pick a point.** One position is chosen. Nothing in the views justifies which, so something from outside them decides: an agenda, a tie-breaking order, a dictator.
3. **Enlarge the space until something rests.** The uniform lottery over a cycle is left in place by the turn; so is the centre of a disc by a rotation, a third truth value by negation, "does not halt" by the step of a diagonal program. This is the hole of Section 2, kept inside.

These are the three placements of *Where the Symmetry Goes*, where the known impossibility theorems are sorted by them. The fourth thing is to step outside, which is the other payment of Section 2 and leads to the next level. *Where the Fixed Point Goes* sorts these ways by the assumption of a fixed-point theorem that fails.

The third does not end the matter. The enlarged space has motions of its own without resting points, and the step repeats. A missing fixed point, a fixed point infinitely far away and a fixed point one level up are one situation seen from three standpoints (*The Line and the Circle*, with its tests, most of which are met by statements checked in Lean).

Running through the orbit in time is the first option spread out. A loop that closes after k turns is a consistent history over k rounds, and a model of it is the average of such histories (*Covers and Division*, Section 5).

**The same moves, found separately.** The theory of truth has them as rival schools for the Liar: Tarski's hierarchy of languages is the outside; Kripke's construction with sentences that are neither true nor false is the hole; the revision theory of Herzberger, Gupta and Belnap follows the sequence of revised values and is the orbit. The calculus of indications has two of them for a form that re-enters itself: Spencer-Brown reads it as an oscillation in time, and Varela adds a third, "autonomous" value beside marked and unmarked. *(From the Stanford Encyclopedia entry on the revision theory and from accounts of the other two, Section 10. That they are one set of moves is our reading.)*

## 7. Compression, and a measure that knows where it stands

Finding one explanation for many views is compression: one thing from which each view can be read off. The ideal compression keeps everything that cannot be reduced to something else and nothing twice.

What is redundant can be said exactly. A view can be re-described, its values renamed, without changing how it meets its neighbours. Whatever such re-descriptions can remove was never information about the whole. What they cannot remove is the twist that is found on going around: the motion of Section 5. A loop in the data that returns turned is an irreducible symmetry. Two programs each defined as the opposite of the other are not two things and not one thing; they are one "not" that no description makes smaller.

A lossy compression goes below this. It can do so only by option 2 of the last section, and has to choose what to break.

**How much.** Take the simplest case: finitely many positions, and the motion moves every one of them. Let k be the size of an orbit. Then the three options have the same price in three currencies:

- picking a point needs log k bits that the views do not supply;
- the lottery that the motion leaves in place has entropy log k;
- running through the orbit needs a memory of k states, that is log k bits.

One bit for the Liar. log n for a dictator among n voters, and for the random dictatorship that is their average. No finite amount for a majority cycle placed on an unbounded line, where the motion never returns. *(Proved for orbits of equal size in Section 7a, Proposition 3. The third item is Proposition 6 of* Loops inside a System. *A memory cost of this kind is defined for quantum contextuality by Kleinmann and others 2011.)*

**Whose bits.** By Section 2 this number cannot belong to the system alone, and it does not. A view that respects the symmetry sees one orbit and has no question to ask. A view that names the positions sees a definite one and has no paradox. The log k is what the second knows and the first does not: it is information of one view relative to another. It exists between them and in neither. This is the sense in which naming the copies removes a paradox (*Covers and Division*, Section 5). In physics the same number is the asymmetry of a state with respect to a group (Section 3a).

So the natural measures of this theory sit on passages between views and add up along a path of passages. Whether such a measure comes from a quantity that each view has by itself, so that only differences are ever seen, is once more the question whether a whole exists. A theory of agreement should therefore expect its own measures to lack an absolute form, and should treat a measure that has one as a special case. *(Proposal.)* There is a precedent to check against: in the information cohomology of Baudot and Bennequin, Shannon entropy is characterised by such a rule of addition along refinements of observables, on an object of the same kind as Abramsky's scenarios. *(Abstracts only.)* Wolpert's inference devices make a related point from physics: information is always that of some device about the universe that contains it.

For a measure that varies smoothly the repository has one case: the non-contextual fraction of a model of a loop is the largest probability with which a path around it returns (*Runs, Models and Grounds of a Loop*, Theorem 6).

## 7a. Three numbers on a loop: the loss, the price and the resting states

*(Tests 2, 3 and 8, for finite loops. Proved here unless marked; the steps named are checked in Lean, `lean/Loops/LoopMeasures.lean`; computed in `scripts/contextuality/loop_measures.py`.)*

**The loss.** Take a loop of n contexts on finite value sets and a model e of it, a distribution e_C for every context, agreeing on shared variables. A whole is a distribution p over global assignments, with marginals p_C. The *loss* of e is the least mean, over the contexts, of the divergence of e_C from p_C, in bits. It is the uniform relative entropy of contextuality of Grudka and others (2014).

**Proposition 1.** Let φ be the non-contextual fraction of e. Then

loss(e) ≤ (1 − φ) · log (n / (n − 1)),

and the loss reaches log (n / (n − 1)) exactly when φ = 0.

*Proof.* *Every model stays within the bound.* Cut the loop at one context C. What is left is a line, and on a line there is a law of assignments that shows e on every context other than C (*Runs, Models and Grounds of a Loop*, Section 4). Let p be the average of these laws over the n places to cut. In every context p_C is at least (n − 1)/n times e_C, so each divergence is at most log (n/(n − 1)) *(Lean, `div_le`)*. *With the fraction.* Write e as φ times a model with a whole plus 1 − φ times a model e′. Mix the whole of the first with the p just built for e′. Divergence is convex in both arguments together, so the bound follows. *If φ = 0.* Then every global assignment misses the support of e in at least one context, so the probabilities that p gives to the supports add up to at most n − 1. A distribution carried by a set of probability q under p_C has divergence at least log (1/q), and the mean of these is least when all q are (n − 1)/n *(Lean, `div_ge`, `loss_ge`)*. If φ > 0 the first part gives less. ∎

For two values and one reversed context the value log (n/(n − 1)) is in Grudka and others (2014, Appendix D), with the observation that it tends to zero as n grows. The argument above is for any number of values and any model.

The four numbers asked for, for a loop of one-to-one steps that closes after k ≥ 2 turns, with uniform lotteries:

| | Liar on three sentences | three steps that close after k turns | n contexts, k turns |
|---|---|---|---|
| log k | 1 | log k | log k |
| loss per context | log 3/2 = 0.585 | 0.585 | log n/(n − 1) |
| non-contextual fraction | 0 | 0 | 0 |
| quadratic loss per context | 1/9 | 2/(9k) | 2/(n²k) |

*(The last row is computed for seven cases with n ≤ 5 and k ≤ 5; that it is not more follows from the whole that misses one context at random. The quadratic loss is the sum of squared differences in a context.)*

None of them is log k. The loss does not depend on k at all, and it agrees with the non-contextual fraction on the two ends, no loss and full loss, and is smaller than in proportion between them: with three sentences, each the opposite of the next with probability 0.9, it is 0.216 and the bound 0.410. So the loss counts contexts: one of n has to be given up, and it does not matter which. Log k counts turns.

**Adding coordinates gives the nearest whole.** Soften the views, so that each context gives the pairs it forbids a small chance ε, and add the log-coordinates (Section 3a). An assignment that misses j contexts then has a weight proportional to ε^j, up to factors that tend to one. As ε goes to zero the sum is spread evenly over the assignments that miss exactly one context, and this is a whole with the least loss. So the two ways of combining in Section 3a meet here: the whole that always exists is the best one when the views cannot be kept. *(For loops of one-to-one steps with uniform lotteries.)*

**The majority cycle.** On the line the cycle has no model, so it has no loss either. On m places its three steps close after k = m/gcd(3, m) turns: for m = 3 there is a whole, and for every m that 3 does not divide the loss is log 3/2, whatever m. The cycle has another reading, which is closer to voting. Let the three views be "a above b", "b above c" and "c above a", each certain, and let a whole be a distribution over rankings, which is an electorate.

**Proposition 2.** The electorate nearest to a certain majority cycle is the Condorcet electorate: one third each of abc, bca and cab, and no other. Each of the three statements then holds for two thirds of the voters, and the loss is log 3/2 per statement.

*Proof.* A ranking satisfies at most two of the three statements. So the shares of voters who agree with them add up to at most 2, and the mean of log (1/share) is least when each is 2/3 *(Lean, `loss_ge`)*. This needs an electorate of rankings that satisfy two of them, which are abc, bca and cab, and shares of 2/3 for all three statements make their weights equal. ∎

So the profile that shows the paradox is also the best that any electorate can do for it. The majority relation says with certainty what its electorate says with two thirds, and log 3/2 is the certainty it adds. This is "a claim to more certainty than the distribution holds" of Section 3a, with a number. *(The last sentence is a reading.)*

**The price.** Section 7 proposed that for a motion with orbits of size k three prices are log k.

**Proposition 3.** Let a motion act on a finite set so that every orbit has k points.
(a) A certain position has divergence log k from the average over its orbit, and a lottery p on one orbit has log k minus the entropy of p.
(b) Every lottery that the motion leaves in place has entropy at least log k, with equality exactly for the uniform lottery on one orbit.
(c) A machine that gives out the positions of an orbit in turn has at least k states, and k suffice.

*Proof.* (a) is a computation *(Lean, `div_uniform`)*. (b) A lottery left in place gives all points of an orbit the same weight, so it is a mixture of uniform lotteries on orbits, and its entropy is log k plus the entropy of the mixture. *(Lean, `entropy_ge`, for the inequality.)* (c) Different positions need different states. ∎

So the three currencies agree, and the divergence in (a) is the asymmetry of Section 3a. For the Liar this is one bit, and for a dictator among n voters, with random dictatorship as the resting lottery, log n. If the orbits differ in size, the price belongs to an orbit and not to the motion: it is zero at a point left in place, and one counter that serves orbits of two and three points needs six states.

**Two different prices.** Forcing the views into one whole costs at most log n/(n − 1) per context, never more than a bit. Keeping them all exact and telling the turns apart costs log k and has no bound. The first is paid by changing the views and the second by adding to them. These are the two payments of Section 2 with amounts. *(The last sentence is a reading.)*

**Resting states.** With amplitudes in place of chances, let the turn act on the amplitudes over m places.

**Proposition 4.** (a) Up to a factor, exactly m states are only multiplied by a number: the waves with the value λ^x at the place x, one for each λ with λ^m = 1. (b) On the line the shift multiplies no state by a phase. *(Lean: `circle_states`, `circle_state_exists`, `line_states`.)*

*Proof.* If a step multiplies the amplitudes by λ, they are λ^x times the amplitude at 0. Going once around gives λ^m = 1. On the line all places have the same size of amplitude, so the squares have no finite total unless all vanish. ∎

Does the reduction mod m carry resting states to resting states? Not downwards: on the line there are none to carry. Upwards a resting state on the circle becomes a wave on the line that the shift still only multiplies *(Lean, `pull_back`)*, and it is no longer a state, since its total is infinite. The Liar has two resting states, the constant and the alternating one, and the staircase has none. So resting states tell the two apart, as test 3 asked, and a translation "each into the other" that had to preserve them does not exist.

## 8. When two paradoxes are the same

To say that the paradox of voting and the paradox of physics are one needs a meaning for "the same". So far the notes show that things have the same shape. The one place where a map carries an obstruction from one setting to another is the reduction that counts steps mod 2 and turns a majority cycle into a Liar cycle (*Loops of Relations*, Section 2).

The proposal is to take such maps as the basic notion: a translation from one system of views to another that carries agreements to agreements. An obstruction that survives a translation is then shared, and two systems are the same when each translates into the other. Work of this kind exists for the physical case: Abramsky, Barbosa, Karvonen and Mansfield (2019) define simulations between empirical models and show that they match the operations that a resource theory counts as free. Abramsky and Carù (2019) go the other way round and start from disagreement: in the general setting of valuation algebras, contextuality is the case of sources of information that agree locally and disagree globally, and theorems and algorithms pass between the two fields.

This, too, is from a standpoint. Which translations are admitted is a choice, and with other translations other things are the same. And it is where the frame meets itself: formalisations of agreement are views, translations are the passages between them, and nothing promises a formalisation into which all others translate. If the frame is right, the general theory will be a way of passing between descriptions and not a description that replaces them.

## 9. Pieces of a language that exist

Each piece below does one of the things the language has to do. None has been tried on the material of this repository, so this is a list of places to look. Entries marked † are from memory.

| The language must | A piece that exists |
|---|---|
| say something once for every level, with no top level | universe polymorphism in type theory, which Lean has †; Russell's typical ambiguity † |
| treat describing as an operation that yields a new object | *Indefinite extensibility:* a concept such that from any definite totality of things falling under it one can form a further thing falling under it (Dummett 1963, after Russell's "self-reproductive" classes of 1906). *The inclosure schema* of Priest: a totality Ω and a diagonaliser δ which, applied to a subset x of Ω, gives something not in x (transcendence) and in Ω (closure). *Productive sets* in the theory of computation † |
| let a thing be given by its relations, loops included, with "the same" meaning "not told apart by any observation" | non-well-founded sets (Aczel 1988), where a set may be a member of itself, and coalgebra with bisimulation †, where the Liar is a sequence |
| make truth relative to a situation, with no total situation | Barwise and Etchemendy (1987): a proposition is about a situation, and on this account the Liar is a diagonal argument. That the Liar's falsity is then a fact outside the situation it is about is how we remember the book † |
| say that the whole has no property that sets it apart | reflection principles in set theory: whatever holds of the universe already holds of a part of it † |
| have degrees between the discrete values | a language cannot contain its own truth predicate, but it can contain its own probability function, which knows its own values up to open intervals (Christiano, Yudkowsky, Herreshoff and Barasz 2013); reflective oracles (cited in *Where the Symmetry Goes*); in this repository, a program that grounds itself at a random depth (*Runs, Models and Grounds of a Loop*, Theorem 10) |

What none of them has is the boundary that is at once a relation, with certainty as a continuous quantity on it. For the discrete skeleton there are tools. For degrees, Section 3a proposes the model, and physics has most of its parts. The pieces do not yet form one language.

## 10. Related work

*(Abstracts, extracts or summaries only, unless said otherwise. The search was several queries per topic and is not exhaustive.)*

**Disagreement as a general notion.** Abramsky and Carù (2019), named above, is the closest in aim: a general theory of disagreement between sources of information, with quantum contextuality as a special case. A talk by the same authors announces a complete cohomological invariant for contextuality built on this framework; if it holds, it bears on the gap named first in Section 11. Abramsky (2017) and Abramsky and others (2015) relate contextuality to Liar cycles; the notes build on these.

**Self-reference as the limit of an observer.** Breuer (1995) shows that an observer cannot distinguish all states of a system in which it is contained, whether the system is classical or quantum; he cites Dalla Chiara (1977) on self-reference and the measurement problem. Szangolies (2018, 2020) applies Lawvere's theorem to measurement and obtains bounds on what can be known of a system, which he calls epistemic horizons, and discusses the paradoxes of Hardy and of Frauchiger and Renner as inconsistent combinations of information from incompatible contexts. Wolpert (2008) defines inference devices, proves impossibility results for them that do not depend on the laws of physics and are akin to the halting theorem, and remarks that two devices cannot both observe everything. These are the law of Section 2 met in physics. None of them, as far as we saw, joins it to aggregation.

**The first person as the starting point.** Müller (2020) starts from the state of an observer and one postulate, that universal induction gives the chances of what the observer sees next, and derives that it appears to observers as if there were a world with simple laws. This is the nearest formal counterpart we found to "a distribution over everything that could be the case" (Section 3). In philosophy, the fragmentalism of Fine (2005) holds that reality is constituted by facts that are incompatible across perspectives and do not compose one coherent whole, with no perspective privileged; Dieks (2022) uses it for quantum mechanics.

**The structure of the paradoxes.** Lawvere (1969) and Yanofsky (2003) for the diagonal argument as one theorem. Priest's inclosure schema claims one structure for the paradoxes of self-reference; it is disputed whether the Liar fits it, and one alternative puts self-negation, a statement equivalent to its own negation, at the centre (Janzen), which is the move of order two of *Loops of Relations*. For the three theories of truth see Section 6.

**A calculus that begins with a distinction.** Spencer-Brown (1969) takes the drawing of a distinction as the only primitive and lets a form re-enter its own space; the value of such a form oscillates. Varela (1975) extends the calculus by a third value for self-reference. Kauffman develops both, with the fixed point of an observer's operation as an "eigenform" and the oscillation between +1 and −1, seen from its two starting points, as a model of the imaginary unit. Of everything found, this is closest to the picture of Section 3, where a boundary and a relation are one thing; it is discrete, and we have not worked in it.

**In physics.** Observation as an operation, symmetry as what is the same across passages, and divergence from a symmetry as a measure are all present there; the sources are in Section 3a.

**Not found.** A theory that has all of: describing as an operation, sameness relative to a view, measures on passages, and degrees, and that covers aggregation as well as measurement. Physics comes closest. The pieces exist in separate fields that mostly do not cite one another.

## 11. Where the frame is expected to break

- **Positivity.** The motion of a majority cycle on a line is a whole cone of steps downward and not one step (*Loops of Relations*, open question 1). The well-developed mathematics of twists uses numbers that can be subtracted, and the standard cohomological test of contextuality is known to miss cases, Hardy's paradox among them. Section 3a turns positivity into a bound on deviations from a reference, with certainty at infinity. Whether this gives a theory for values with an order or a cone, and whether the invariant announced by Abramsky and Carù closes the gap, is to be checked.
- **Motions that fix some points.** The count of Section 7 needs every position to move. The permutations of voters already leave the unanimous profiles in place.
- **"For every" against "for some".** Aggregation fails when no agreement exists; strategy fails when none survives every reply. Read as a family that acts (Section 5), both ask for a common fixed point, and the difference lies in the family. The reading as the basic cycle with an outside that answers (Section 3) is the same loop with one motion for each answer.
- **More than loops.** Beyond three alternatives the rankings form a sphere and not a circle (*Loops inside a System*, Section 7). A sphere of dimension two is a loop one dimension higher: what a turn around a circle is for three alternatives, a wrapping of the sphere is for four. This is where the normed division algebras enter. The circle is the unit complex numbers and carries a multiplication; the sphere of dimension two carries none, and a unanimous continuous rule on it has a homological dictator; the next spheres with a multiplication are those of five and nine alternatives (*A Ladder of Lost Properties*, "The dimensions in the sphere of rankings"). What the monodromy of a loop becomes one dimension up, and whether the law of Section 2 has a form there, is open. *(The facts are in that note; that this is the right continuation of the frame is a conjecture.)*
- **Degrees.** The law of Section 2 and the three words of Section 4 are discrete. Sections 3a and 3b are models with degrees; they are not yet joined to the three words. There are two candidate measures of certainty, a quadratic and a logarithmic one, and two candidates for what a view is, a distribution and a collection of amplitudes. The second holds less than agreement on overlaps allows, and at three contexts no more than a distribution.
- **Counting the step.** The note is written from outside. That is not a fault in itself (Section 2), but the frame does not yet treat its own describing as the operation it says describing is. Test 4 below is the first attempt.
- **What it does not say.** The frame describes how combining fails. It does not decide whether the world is one thing. It is compatible with the claim that it need not be.

## 12. First tests

Each can fail.

1. *Done.* Propositions 1 (a) and 3 of *Loops of Relations* and the isotropy lemma follow from one lemma about a point left in place (Section 5 there); Proposition 3 needs in addition that the opponents choose their answers independently.
2. *Done (Section 7a, Proposition 3).* Prove the count of Section 7 for motions that move every point, state it as information of one view relative to another, and check it on the Liar, the turn of m places and random dictatorship.
3. *The resting states are done (Section 7a, Proposition 4); the translations are open.* State the reduction mod 2 and the division by a cover as translations, and see whether "each translates into the other" keeps the Liar and the unbounded staircase apart, as it should. Section 3b gives a sharper form to check against: with amplitudes over the places of a loop, the turn of the Liar has two states it leaves in place up to a phase, and the shift of the staircase has none. Write both down, with the k resting states of a loop that closes after k turns, and see whether a translation in the sense of Section 8 carries resting states to resting states.
4. Turn the frame on itself: take two formalisations of one paradox as two views and find what, if anything, is not carried by the translation between them. Then say which of the two payments of Section 2 the frame itself makes.
5. State the law of Section 2 once for every level, in Lean, with the description of a system one level above the system.
6. Find the smooth form of the two payments: a family between "an outside" and "a hole" in which the values are chances. Starting points are in the last row of the table in Section 9.
7. Write the loop of two contexts of Section 3 in the calculus of indications, and see whether re-entry and the monodromy of *Loops of Relations* are the same operation.
8. *Done for loops (Section 7a, Propositions 1 and 2); whether the quadratic loss has a meaning of its own is open.* Compute the model of Section 3a on the Liar and on the majority cycle of three: the views in coordinates relative to a reference, the whole obtained by adding coordinates, and the least divergence between the views and any whole. Compare this loss with the log k of Section 7 and with the non-contextual fraction (*Runs, Models and Grounds of a Loop*, Theorem 6). If they differ, say which measure belongs to which pair of views. Do the same with the quadratic measure of Brukner and Zeilinger.
9. For the loops of this repository (the Liar, the majority cycles of three and of four alternatives, the loop of two contexts with an adversary), find which models amplitudes can hold: with sharp measurements, with unsharp ones, and with real, complex and quaternionic amplitudes. Compare the largest violation they reach with the loss of test 8.

## References

How far each was read is said in brackets. † cited from memory, not looked up.

- Abramsky, S. (2017). Contextuality: at the borders of paradox. In *Categories for the Working Philosopher*, ed. E. Landry, Oxford University Press. arXiv:2011.04899. [As used in the other notes.]
- Abramsky, S. and Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics* 13, 113036. [As used in the other notes.]
- Abramsky, S., Barbosa, R. S., Kishida, K., Lal, R. and Mansfield, S. (2015). Contextuality, cohomology and paradox. *CSL 2015*. arXiv:1502.03097. [Abstract.]
- Abramsky, S., Barbosa, R. S., Karvonen, M. and Mansfield, S. (2019). A comonadic view of simulation and quantum resources. *LICS 2019*. arXiv:1904.10035. [Abstract and extracts.]
- Abramsky, S. and Carù, G. (2019). Non-locality, contextuality and valuation algebras: a general theory of disagreement. *Philosophical Transactions of the Royal Society A* 377, 20190036. arXiv:1911.03521. [Abstract and introduction. The complete invariant: abstract of a talk by the authors.]
- Aczel, P. (1988). *Non-Well-Founded Sets*. CSLI Lecture Notes 14. [Through accounts of its use by Barwise.]
- Barwise, J. and Etchemendy, J. (1987). *The Liar: An Essay on Truth and Circularity*. Oxford University Press. [Publisher's synopsis and two secondary accounts.]
- Araújo, M., Quintino, M. T., Budroni, C., Terra Cunha, M. and Cabello, A. (2013). All noncontextuality inequalities for the n-cycle scenario. *Physical Review A* 88, 022118. arXiv:1206.3212. [Abstract and the statement of Theorem 3.]
- Baudot, P. and Bennequin, D. (2015). The homological nature of entropy. *Entropy* 17, 3253–3318. [Abstract; and the abstracts of Vigneaux's papers on it.]
- Breuer, T. (1995). The impossibility of accurate state self-measurements. *Philosophy of Science* 62, 197–214. [Abstract.]
- Brukner, Č. (2018). A no-go theorem for observer-independent facts. *Entropy* 20, 350. arXiv:1804.00749. [Abstract and introduction.]
- Brukner, Č. and Zeilinger, A. (1999). Operationally invariant information in quantum measurements. *Physical Review Letters* 83, 3354–3357. arXiv:quant-ph/0005084. And Brukner, Č. and Zeilinger, A. (2009). Information invariance and quantum probabilities. *Foundations of Physics* 39, 677–689. arXiv:0905.0653. [Abstracts and extracts; journal details of the second †.]
- Castro-Ruiz, E., Galley, T. D. and Loveridge, L. (2025). Interpreting quantum reference frame transformations through a simple example. arXiv:2508.09540. [Abstract.]
- Christiano, P., Yudkowsky, E., Herreshoff, M. and Barasz, M. (2013). Definability of truth in probabilistic logic. Manuscript, Machine Intelligence Research Institute. [The institute's summary and a walkthrough.]
- Dalla Chiara, M. L. (1977). Logical self-reference, set theoretical paradoxes and the measurement problem. *Journal of Philosophical Logic* 6, 331–347. [Title, through Breuer.]
- Dieks, D. (2022). Perspectival quantum realism. arXiv:2211.05674. [Extract.]
- Dummett, M. (1963). The philosophical significance of Gödel's theorem. *Ratio* 5, 140–155. [Through later accounts of indefinite extensibility.]
- Fine, K. (2005). Tense and reality. In *Modality and Tense: Philosophical Papers*, Oxford University Press, 261–320. [Through accounts by Lipman and others.]
- Giacomini, F., Castro-Ruiz, E. and Brukner, Č. (2019). Quantum mechanics and the covariance of physical laws in quantum reference frames. *Nature Communications* 10, 494. [Through Vanrietvelde and others and Yang; title †.]
- Gour, G., Marvian, I. and Spekkens, R. W. (2009). Measuring the quality of a quantum reference frame: the relative entropy of frameness. *Physical Review A* 80, 012307. arXiv:0901.0943. [Abstract and extracts.]
- Grudka, A., Horodecki, K., Horodecki, M., Horodecki, P., Horodecki, R., Joshi, P., Kłobus, W. and Wójcik, A. (2014). Quantifying contextuality. *Physical Review Letters* 112, 120401. arXiv:1209.3745. [Abstract; the definition through later papers.]
- Gupta, A. and Belnap, N. (1993). *The Revision Theory of Truth*. MIT Press. [Through the entry "The Revision Theory of Truth", *Stanford Encyclopedia of Philosophy*.]
- Hardy, L. (2001). Quantum theory from five reasonable axioms. arXiv:quant-ph/0101012. [Abstract.]
- Hardy, L. and Wootters, W. K. (2012). Limited holism and real-vector-space quantum theory. *Foundations of Physics* 42, 454–473. arXiv:1005.4870. [Abstract and introduction; journal details †.]
- Janzen, A. Thesis on the inclosure schema and self-negation, University of Amsterdam, ILLC. [Abstract; year not seen.]
- Kauffman, L. H. Eigenform; Reflexivity and eigenform (arXiv:1109.1892); Laws of Form: an exploration in mathematics and foundations. [Extracts.]
- Kleinmann, M., Gühne, O., Portillo, J. R., Larsson, J.-Å. and Cabello, A. (2011). Memory cost of quantum contextuality. *New Journal of Physics* 13, 113011. [Abstract and conclusions.]
- Kripke, S. (1975). Outline of a theory of truth. *Journal of Philosophy* 72, 690–716. [Through the same encyclopedia entry.]
- Lawvere, F. W. (1969). Diagonal arguments and Cartesian closed categories. *Lecture Notes in Mathematics* 92, 134–145. [As used in *Loops inside a System*.]
- Mukunda, N. and Simon, R. (1993). Quantum kinematic approach to the geometric phase. *Annals of Physics* 228, 205–268. [Through later papers by Mukunda and co-authors; details †.]
- Müller, M. P. (2020). Law without law: from observer states to physics via algorithmic information theory. *Quantum* 4, 301. arXiv:1712.01826. [Abstract.]
- Priest, G. (2002). *Beyond the Limits of Thought*, second edition. Oxford University Press. [Through a review and later papers.]
- Rovelli, C. (1996). Relational quantum mechanics. *International Journal of Theoretical Physics* 35, 1637–1678. †
- Russell, B. (1906). On some difficulties in the theory of transfinite numbers and order types. *Proceedings of the London Mathematical Society* 4, 29–53. [One quoted sentence.]
- Spekkens, R. W. (2007). Evidence for the epistemic view of quantum states: a toy theory. *Physical Review A* 75, 032110. arXiv:quant-ph/0401052. [Abstract and extracts; journal details †.]
- Spencer-Brown, G. (1969). *Laws of Form*. Allen and Unwin. [Through Kauffman and Varela.]
- Szangolies, J. (2018). Epistemic horizons and the foundations of quantum mechanics. *Foundations of Physics* 48, 1669–1697. arXiv:1805.10668. And (2020): Epistemic horizons: this sentence is (|true⟩ + |false⟩)/√2. arXiv:2007.14909. [Abstracts and an extract.]
- Tarski, A. (1936). Der Wahrheitsbegriff in den formalisierten Sprachen. *Studia Philosophica* 1, 261–405. †
- Vaccaro, J. A., Anselmi, F., Wiseman, H. M. and Jacobs, K. (2008). Tradeoff between extractable mechanical work, accessible entanglement, and ability to act as a reference system, under arbitrary superselection rules. *Physical Review A* 77, 032114. [Through Gour and others; title †.]
- Vanrietvelde, A., Höhn, P. A., Giacomini, F. and Castro-Ruiz, E. (2020). A change of perspective: switching quantum reference frames via a perspective-neutral framework. *Quantum* 4, 225. arXiv:1809.00556. [Abstract.]
- Varela, F. J. (1975). A calculus for self-reference. *International Journal of General Systems* 2, 5–24. [Abstract.]
- Vorob'ev, N. N. (1962). Consistent families of measures and their extensions. *Theory of Probability and Its Applications* 7, 147–163. [As used in the other notes.]
- Wolpert, D. H. (2008). Physical limits of inference. *Physica D* 237, 1257–1281. arXiv:0708.1362. [Abstract and extracts.]
- Yanofsky, N. S. (2003). A universal approach to self-referential paradoxes, incompleteness and fixed points. *Bulletin of Symbolic Logic* 9, 362–386. [As used in *Loops inside a System*.]
- Wootters, W. K. (1981). Statistical distance and Hilbert space. *Physical Review D* 23, 357–362. [Abstract.]
- Yang, J. M. (2020). Switching quantum reference frames for quantum measurement. *Quantum* 4, 283. arXiv:1911.04903. [Abstract.]
- That the cohomological test misses Hardy's paradox: stated in arXiv:2212.09382, Section 2.4.4, with reference to Carù.
- *Loops of Relations*; *Loops inside a System*; *Runs, Models and Grounds of a Loop*; *The Line and the Circle*; *The Switch Between Fixed Point and No Fixed Point*; *Where the Symmetry Goes*; *Covers and Division*; *A Ladder of Lost Properties*; *What Cannot Be Defined from Inside* (working notes, this repository); *Four Levels of Obstruction in Social Choice* (draft, this repository).
