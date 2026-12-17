# Agreement between Views: A First Frame

*Working note. It writes down one frame for a general theory of agreement: how limited views of something combine into a whole, and what happens when they do not. The notes of this repository show in several places that an obstruction in social choice, a logical paradox, contextuality and a diagonal argument have the same form. This note proposes what they are cases of, so that passing from one to another can become a statement and need not be argued again each time. Except in Section 2a, which states the law for every level, Sections 7a and 7b, which compute the loss and the price on loops, and Section 8a, on translations between loops, nothing new is proved here, and every result is cited from the note where it is proved; the frame, the reading of Lawvere's theorem as a law in Section 2, the models of Section 3, the three words of Section 4 and the count in Section 7 are proposals, and each is marked. Literature was read as abstracts or extracts in December 2026, and how far is said in the references. The note is itself one view of its subject, and Section 2 says what follows from that. It continues* The Line and the Circle *and the tests named there.*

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

Complete and consistent together is possible only where nothing refers to itself. Between the two payments there are degrees: where the values are chances, "not" leaves one half in place, and a hole can be as small or as spread out as the view is certain. Section 3 takes this as the model to start from.

Three consequences.

**The paradox is only visible one level up.** From inside a single view nothing is wrong. That the views do not combine is seen from a view that takes in all of them, and from there it is an ordinary fact. That view was made by the act of describing, and it has its own outside. This is the form of Tarski's theorem: the truth of a language can be defined in a richer language and not in itself, and there is no richest one.

**Every measure is taken from somewhere.** Information is what one view can learn about another. So a quantity such as "how much is lost" does not belong to a system of views by itself. It belongs to a pair: a view, and the view from which it is assessed. Section 7 makes one case of this exact.

**Every definition limits.** A definition of "view" fixes what counts as one, and so is a view of views that leaves some out. The word is left undefined in this project (*The Line and the Circle*, Section 2). What follows is a model of it and does not bound it.

So a theory under this condition is not a final description. It is a form that holds at every level and that still holds when it is applied to its own description. Section 2a makes this exact, and Section 8 comes back to it.

## 2a. The law at every level

*(Test 5. Everything in the propositions is proved and checked in Lean, `lean/Loops/EveryLevel.lean`. The proofs are short; the diagonal step is the standard one, and the parts about levels are elementary. The readings are marked.)*

Let a system be a set A of programs, which are also the inputs, with the value T(a, a′) that a returns on a′. A *level* is any set S of programs. Let N be a step on the values, such as "not", given as a relation. A program b *describes* the level S if, for every a in S, its value on a is one that N allows after the value of a on itself. So b goes one step beyond everything that S says about itself.

**Proposition 1 (the law).** If b describes S, then b is not in S, or N leaves the value of b on itself in place.

*Proof.* If b is in S, the condition for a = b says that N allows T(b, b) after T(b, b). ∎

No level is mentioned, so the statement holds for a system, for the description of the system, and for the description of that. "An outside" is the first half and "a hole" the second.

**Proposition 2 (the levels).** Let N leave no value in place, and allow some value after every value. Write S < S′ if S is part of S′ and some program in S′ describes S.
(a) This is a strict order: what describes a description describes what was described, and no level is below itself. The level of all programs is below none.
(b) Every system is part of a larger one in which it is described. So is every family of systems, one for each member of any set, all by one program.

*Proof.* (a) The program that describes S′ describes every part of S′. The rest is Proposition 1. (b) Add one program whose value on a is one that N allows after T(a, a), and any value on itself. ∎

So there is always a next level, also after infinitely many, and never a last. A program that describes a whole hierarchy is outside the whole of it.

**Proposition 3 (the hole, and what it cannot say).** Let M be a step that leaves no value in place and allows some value after every value. Add the value "undefined".
(a) Let the step leave "undefined" in place. Then a program in the level it describes is undefined on itself. And every system is part of one with a program that describes everything, itself included, in which no value is undefined that was not so before, apart from values of the new program and values on it.
(b) Let the step answer "undefined" with a value. Then no program is in the level it describes.

*Proof.* (a) "Undefined" is the only value left in place, so the first part is Proposition 1. For the second, add one program as before and let it be undefined on itself. (b) Nothing is left in place. ∎

So the hole is cheap and has a condition. One undefined point pays for a complete description, as long as the description passes over what is undefined. A view that also reports where it is undefined has only the outside left. This is the form of the strengthened Liar, "this sentence is false or undefined", known in the literature as the revenge problem (Murzi and Rossi 2020 †). In the terms of *Where the Fixed Point Goes*, Section 5a: "undefined" survives the passages that carry it along, and reporting it is one that does not.

**What "level" has to mean.** In Proposition 2 a lower level is contained in the higher one, the same programs with the same values. If a copy is enough, the order is lost.

**Proposition 4 (copies).** Let N be "not" on two values.
(a) There is an infinite system that contains an exact copy of itself and a program that describes the copy.
(b) No finite system does, for any step that leaves no value in place.
(c) If programs with the same value on themselves may be identified, one system with three programs describes every system with values true and false, itself included.

*Proof.* (a) Take the whole numbers from 0 on, and let a return "true" on a′ exactly when a′ ≤ a. Moving every program up by one changes no value. Every program is true on itself, and 0 is false on all the others, which are the copy. (b) A copy of a finite system inside itself is the whole system, so the describing program is in it. (c) Take one program that is always true, one that is always false, and one that returns the opposite of these on them. Send every program to the one with its value on itself. ∎

The law is not broken in (a): the describing program is outside the copy. But the outside need not lie on another level. It can be one place further along in the same system, and then a system describes something of exactly its own form, as a staircase has the same staircase above its first step. *(Reading.)* So "no view describes itself" is true of this very view and not of its form, unless the view is finite. This is the exact sense in which a theory of views can hold for its own description: the description is one more view, of the same form, and outside the one described.

## 3. One view and its outside: the model

*(The picture with which the section begins is interpretation. The model is a proposal: the facts used are standard or cited, and putting them together as a model of a view is ours. What is proved about it is in Section 7a. The sources in physics are in Section 10.)*

### The picture

A view cannot be defined from outside: a definition that took it in fully would be that view. Yet it is not nothing. What it knows is how it stands to everything else, and there is no more to it than that.

- A view with no relation to anything could not be known of and plays no part.
- With relations in one direction only, nothing returns, and so nothing can fail to close.
- With relations in both directions, paths can return, and there are cycles.

The smallest cycle is a view relating to itself, and there the law of Section 2 applies. A view that relates to "everything else", when everything else relates back, already has a cycle: out and back. So having an outside is having one basic cycle, and this cycle is the relation and the boundary between the view and the rest.

Of this the notes have three things.

- *No cycle, no obstruction.* On contexts without a cycle, views that agree where they overlap always have a whole (Vorob'ev 1962). A cycle is exactly where a paradox can begin.
- *Out and back is a loop of two contexts.* Let the view have the values V and the rest the values E, with a relation each way. An agreement is a value that the composite of the two leaves in place (*Loops of Relations*, Proposition 1). In strategy the view is a strategist and the rest are the other players, who choose their edge, and the question is whether a value stays in place for every choice they may make.
- *A view relating to itself.* A loop has a global section exactly when some system of programs contains a program that goes around it on the system's own diagonal (*Loops inside a System*, Theorem 1).

### A view is a distribution

**The model.** A view is a distribution of chances over what could be observed. It does not have this distribution as something it could inspect from outside; it is this information. Three things follow.

- *Certainty has a fixed total.* What a view is sure of is what its distribution carries, and the chances sum to one. A measurement is a passage to another view, in which some things become more certain and others less.
- *A paradox is a claim to more certainty than the distribution holds.* Complete certainty about everything is the extreme case.
- *Combining views loses particulars.* A view that takes in several others cannot keep all that each of them carries.

The model does not say that a view knows its own distribution. That would be the self-relation of Section 2 again, with the same limit: a language can contain a function that gives the probabilities of its own sentences and can be certain of each to within any open interval however small, but not exactly, since a sentence that says its own probability is below a bound contradicts exact knowledge (Christiano and others 2013). So the smallest cycle, too, is a matter of degree.

**Coordinates.** Write each chance as a reference chance times a factor and take the logarithm of the factor. Then every real number is allowed, and the coordinates are fixed up to one common constant, which is the freedom in "the chances sum to one". Changing the reference changes every coordinate and no fact, so the reference is a re-description in the sense of Section 7. Chance zero and chance one lie infinitely far out.

*The Liar in these coordinates.* One sentence has one coordinate θ, the logarithm of the odds that it is true, and "not" is the reflection θ ↦ −θ. Its resting point is θ = 0, chance one half; true and false are the two ends of the line. The hole of Section 2 is the origin, the two truth values are the points at infinity that the reflection exchanges, and a missing fixed point and a fixed point at infinity are the same line seen from its middle and from its ends. For a turn of k places the coordinates form a space of dimension k − 1, and the resting point is again the origin, the uniform lottery.

### Two ways of combining

Let views be given on overlapping contexts.

- *Adding coordinates.* If every view gives positive chance to everything it allows, the sum of the log-coordinates is a distribution over the whole. This always works, but what the whole shows on a context is in general not the view that was given there. It can fail outright only at infinity: where views give chance zero, as in the Liar with definite truth values, the sum may allow nothing at all, and the views have to be softened first.
- *Demanding the views back.* Asking for a whole that shows on every context exactly the given view is the question of a global section, and it can fail.

These are the two payments of Section 2 in another form: a whole always exists if the views need not be recovered exactly, and the exact views can always be kept if no whole is demanded. *(The first is how a distribution is built from local factors in statistical physics and in graphical models; the comparison of the two is the subject of the work on pseudo-marginals cited in* Covers and Division, *Section 3.)*

**What each costs.** For loops both prices are known (Section 7a).

- *Forcing the views into one whole.* The loss is the least divergence between the given views and what any whole shows on their contexts. On a loop of n contexts it is at most log n/(n − 1) per context, for every family of views that agree on overlaps, and it reaches this exactly when the views cannot be combined even in part. It counts contexts and not turns.
- *Keeping them exact.* Telling the turns of the loop apart takes log k for a loop that closes after k turns, and no finite amount for one that never closes.
- *The sum is the best whole.* On loops of one-to-one steps, adding the coordinates of slightly softened views leads to a whole with the least loss. So the first way of combining gives the best that the second allows.
- *For voting:* the electorate nearest to a certain majority cycle is the Condorcet electorate, one third each of abc, bca and cab. The majority relation claims with certainty what its electorate holds with two thirds.

**Positivity as a bound.** If chances below zero are allowed, every family of views that agree on their overlaps comes from a whole (Abramsky and Brandenburger 2011, for the scenarios treated there). In the present terms a deviation below the reference is limited by the size of the reference. Contextuality is then a demand for more deviation than the reference has room for, which is "more certainty than the distribution holds" in the form of a known theorem. *(The reading is ours.)*

### From chances to amplitudes

Whether the amplitude of quantum theory is the better starting point is open (test 9). An amplitude has a size and a phase, and in this frame the two are different kinds of thing.

- *The size is a coordinate of a distribution*, the square root of the chance. In it the distributions lie on a sphere, and the distance there counts how many distributions in between can be told apart by sampling. For the states of quantum theory this is the angle between them (Wootters 1981).
- *The phase belongs to a passage.* The phase of a single view can be changed without changing any fact; it is a re-description. So an amplitude is given for a pair of views, and what re-descriptions cannot change is the product around a closed path. Out and back this product is real and not negative: it is the probability, so a probability is the basic cycle of length two. Around three or more views it is a complex number, whose phase is the geometric phase of the loop (Mukunda and Simon 1993). This is the twist of Section 7 in continuous form.

A view is then its amplitudes to all other views. A distribution is the collection of its loops of length two, and what it cannot hold is the phases of the longer ones.

**What changes.**

- *The hole is no longer a special point.* With chances the resting point of "not" is one half, the state of least certainty. With amplitudes it is a state as sharp as "true" and "false", certain of another question (compare the title of Szangolies 2020). Every sharp state is fully certain of something, which is "certainty has a fixed total" in an exact form.
- *Values below zero need no reference*, and *passages can be continuous*: the reversible maps of distributions on finitely many outcomes are the permutations, while between any two sharp states of quantum theory there is a continuous reversible path (Hardy 2001).
- *The number system matters, and it is the ladder.* Amplitudes can be real, complex or quaternionic, and the sharp states of the simplest system form a circle, a sphere of dimension two, or one of dimension four †, in line with the remark on spheres in Section 11. Only with complex amplitudes is the state of a composite fixed by what is seen on its parts together with their correlations (Hardy and Wootters 2012).

**Resting states.** One may take all cycles, of every size, give each a weight, and call the weight an amplitude. With chances as weights the repository has this picture: every model of a loop is a mixture of cycles that close after k turns, for various k (*Covers and Division*, Proposition 2). With amplitudes a loop that closes after k turns has exactly k states that the turn leaves in place up to a phase, and the shift of the unbounded line has none (Section 7a, Proposition 4). One of the k is the uniform lottery; the other k − 1 cannot be seen in a distribution. So enlarging until something rests, the third way out of Section 6, is here carried out completely. Place and number of windings are two complementary questions, and the hole is the sharp state of the second. "Closes after k turns" against "never closes" becomes "has resting states" against "has them only at infinity". If every finite k is meant, the phases are roots of unity; if no bound on k is given, they fill a circle and the spectrum is continuous, which is the situation of a view that does not know the size of its outside.

**The state of the whole is the view.** With amplitudes a whole always exists, the joint state. It is not a view from nowhere but the view's own account of everything else. The account does not contain the view itself in full (Breuer 1995). And two views each have such a whole, which need not combine: in the thought experiment of Wigner's friend, under assumptions of locality and free choice, the facts of both are not jointly facts for everyone (Brukner 2018). The question of a whole returns one level up, between wholes.

**What amplitudes do not hold.** *(Known results; the application to the loops here is test 9.)* With sharp measurements, three questions that can be asked two at a time can be asked all at once †, so a loop of three contexts has no contextual model in quantum theory, and the inequalities of the cycle scenarios are violated only from four contexts on, up to a bound below what agreement on overlaps allows (Araújo and others 2013). The Liar on a triangle and the majority cycle of three alternatives are loops of three contexts. So the smallest paradox of voting lies outside what amplitudes with sharp measurements hold. Amplitudes mark a region between distributions and signed measures.

### What is open in the model

- Mixtures of windings with chances already give every model of a loop. Amplitudes add something only where some question mixes windings; in physics that question is position, and for voting we do not know what it is. Resting states are not models.
- With several loops that do not commute the weights are matrices and not numbers, which may be the step from complex to quaternionic amplitudes.
- Whether unsharp measurements change the statement on three contexts †.
- A quadratic and a logarithmic measure of certainty are both in use, and which belongs where is not settled.
- For strategy, the model would say how far a strategy is from safe, in bits; this is not worked out. (*What Cannot Be Defined from Inside* states the limit of Section 2 for shared goals, with lotteries as outcomes in its second theorem.)
- Why complex numbers, and why these rules, has derivations from axioms and no agreed answer. We know of no formulation in which amplitudes are given only between views, with no state of the whole written down by anyone; relational quantum mechanics has the aim (Rovelli 1996 †).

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

The ways out are listed once, in *Where the Fixed Point Goes*, Section 3: have no loop, keep the motion, pick a point, add a point that stays, step outside. Adding a point is the hole of Section 2, kept inside; stepping outside is the other payment.

Adding a point does not end the matter. The enlarged space has motions of its own without resting points, and the step repeats. A missing fixed point, a fixed point infinitely far away and a fixed point one level up are one situation seen from three standpoints (*The Line and the Circle*, with its tests, most of which are met by statements checked in Lean).

Running through the orbit in time is keeping the motion, spread out. A loop that closes after k turns is a consistent history over k rounds, and a model of it is the average of such histories (*Covers and Division*, Section 5).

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

**Whose bits.** By Section 2 this number cannot belong to the system alone, and it does not. A view that respects the symmetry sees one orbit and has no question to ask. A view that names the positions sees a definite one and has no paradox. The log k is what the second knows and the first does not: it is information of one view relative to another. It exists between them and in neither. This is the sense in which naming the copies removes a paradox (*Covers and Division*, Section 5). In physics the same number is the asymmetry of a state with respect to a group (Section 3).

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

*(The quadratic loss is the sum of squared differences in a context. The loops of the table are single orbits; in general the last row has the number of values in place of k, Section 7b, Proposition 7.)*

None of them is log k. The loss does not depend on k at all, and it agrees with the non-contextual fraction on the two ends, no loss and full loss, and is smaller than in proportion between them: with three sentences, each the opposite of the next with probability 0.9, it is 0.216 and the bound 0.410. So the loss counts contexts: one of n has to be given up, and it does not matter which. Section 7b makes this precise. Log k counts turns.

**Adding coordinates gives the nearest whole.** Soften the views, so that each context gives the pairs it forbids a small chance ε, and add the log-coordinates (Section 3). An assignment that misses j contexts then has a weight proportional to ε^j, up to factors that tend to one. As ε goes to zero the sum is spread evenly over the assignments that miss exactly one context, and this is a whole with the least loss. So the two ways of combining in Section 3 meet here: the whole that always exists is the best one when the views cannot be kept. *(For loops of one-to-one steps with uniform lotteries.)*

**The majority cycle.** On the line the cycle has no model, so it has no loss either. (With lotteries that add up only over finitely many pieces it has both, and the loss is the usual one; *Where the Fixed Point Goes*, Section 5b.) On m places its three steps close after k = m/gcd(3, m) turns: for m = 3 there is a whole, and for every m that 3 does not divide the loss is log 3/2, whatever m. The cycle has another reading, which is closer to voting. Let the three views be "a above b", "b above c" and "c above a", each certain, and let a whole be a distribution over rankings, which is an electorate.

**Proposition 2.** The electorate nearest to a certain majority cycle is the Condorcet electorate: one third each of abc, bca and cab, and no other. Each of the three statements then holds for two thirds of the voters, and the loss is log 3/2 per statement.

*Proof.* A ranking satisfies at most two of the three statements. So the shares of voters who agree with them add up to at most 2, and the mean of log (1/share) is least when each is 2/3 *(Lean, `loss_ge`)*. This needs an electorate of rankings that satisfy two of them, which are abc, bca and cab, and shares of 2/3 for all three statements make their weights equal. ∎

So the profile that shows the paradox is also the best that any electorate can do for it. The majority relation says with certainty what its electorate says with two thirds, and log 3/2 is the certainty it adds. This is "a claim to more certainty than the distribution holds" of Section 3, with a number. *(The last sentence is a reading.)*

**The price.** Section 7 proposed that for a motion with orbits of size k three prices are log k.

**Proposition 3.** Let a motion act on a finite set so that every orbit has k points.
(a) A certain position has divergence log k from the average over its orbit, and a lottery p on one orbit has log k minus the entropy of p.
(b) Every lottery that the motion leaves in place has entropy at least log k, with equality exactly for the uniform lottery on one orbit.
(c) A machine that gives out the positions of an orbit in turn has at least k states, and k suffice.

*Proof.* (a) is a computation *(Lean, `div_uniform`)*. (b) A lottery left in place gives all points of an orbit the same weight, so it is a mixture of uniform lotteries on orbits, and its entropy is log k plus the entropy of the mixture. *(Lean, `entropy_ge`, for the inequality.)* (c) Different positions need different states. ∎

So the three currencies agree, and the divergence in (a) is the asymmetry of Section 3. For the Liar this is one bit, and for a dictator among n voters, with random dictatorship as the resting lottery, log n. If the orbits differ in size, the price belongs to an orbit and not to the motion: it is zero at a point left in place, and one counter that serves orbits of two and three points needs six states.

**Two different prices.** Forcing the views into one whole costs at most log n/(n − 1) per context, never more than a bit. Keeping them all exact and telling the turns apart costs log k and has no bound. The first is paid by changing the views and the second by adding to them. These are the two payments of Section 2 with amounts. *(The last sentence is a reading.)*

**Resting states.** With amplitudes in place of chances, let the turn act on the amplitudes over m places.

**Proposition 4.** (a) Up to a factor, exactly m states are only multiplied by a number: the waves with the value λ^x at the place x, one for each λ with λ^m = 1. (b) On the line the shift multiplies no state by a phase. *(Lean: `circle_states`, `circle_state_exists`, `line_states`.)*

*Proof.* If a step multiplies the amplitudes by λ, they are λ^x times the amplitude at 0. Going once around gives λ^m = 1. On the line all places have the same size of amplitude, so the squares have no finite total unless all vanish. ∎

Does the reduction mod m carry resting states to resting states? Not downwards: on the line there are none to carry. Upwards a resting state on the circle becomes a wave on the line that the shift still only multiplies *(Lean, `pull_back`)*, and it is no longer a state, since its total is infinite. The Liar has two resting states, the constant and the alternating one, and the staircase has none. So resting states tell the two apart, as test 3 asked, and a translation "each into the other" that had to preserve them does not exist.

## 7b. The loss as a price

*(Proved here unless marked; the steps named are checked in Lean, `lean/Loops/LossAsPrice.lean`; computed in `scripts/contextuality/loop_prices.py`. Logarithms are natural in this section, and the unit is the nat, 1.44 bits. Propositions are numbered on from Section 7a.)*

Section 7a gives the loss as a mean over the contexts. Added up over the n contexts of a loop without any common part it is n log (n/(n − 1)): 1.216 for three contexts, 1.116 for five, and it falls to 1 as the loop grows. This section says what the one unit is, how the loss behaves when turns are added and when loops are combined, and what the other numbers of the table count.

**One nat for one context.** A whole for such a loop gives up context C with some probability t_C, and these add up to at least 1, since every assignment misses a context. The divergence in C is at least log (1/(1 − t_C)), which is t_C for small t_C and more than t_C always. So the total is more than 1 for every loop, and it approaches 1 when the one miss is spread over many contexts. The nat is the unit in which a small chance of a miss costs exactly that chance. In the same way, if every assignment misses at least m of n contexts, the total loss is at least n log (n/(n − m)), which is more than m; for m Liars side by side with l sentences each it is m · l log (l/(l − 1)). So the total loss in nats counts the contexts that have to be given up, with a surplus for spreading them over few.

Is it the price of not knowing which context to give up? Not in the sense of a whole that is told which one to miss: a whole that always misses the same context has an infinite divergence there, and for every model without a common part the total is the same. But there is a second chance in the loss, that with which the contexts are asked. Let context C be asked with probability w_C, known in advance, and weight the divergences by w.

**Proposition 5.** For a loop of n ≥ 3 contexts without any common part, if no w_C exceeds 1/(n − 1), the weighted loss is

H(w) − log (n − 1),

where H(w) is the entropy of w, and the best whole keeps context C with probability (n − 1) w_C. If some w_C is larger, such contexts are never given up, and the same formula holds for the others among themselves.

*Proof.* The chances q_C = 1 − t_C of being kept add up to at most n − 1, and for such numbers the mean of log (1/q_C) is at least H(w) − log (n − 1), with equality at q_C = (n − 1) w_C *(Lean, `weighted_loss_ge`)*. The whole that reaches it cuts the loop at C with probability t_C, as in Proposition 1. If some (n − 1) w_C exceeds 1, set q_C = 1 there. With r such contexts the others share n − r − 1 in the same way; this is repeated until none exceeds 1. That it is the minimum is the condition for a convex function on a simplex. ∎

With equal chances this is log n − log (n − 1). So the loss is the uncertainty about which of n contexts will be asked, less the uncertainty that n − 1 contexts can hold. If one context is never asked, it can be given up, and the loss is zero. The reading "one of n has to be given up, and it is not known which" holds in this form: what is not known is which context will be asked. *(The last two sentences are a reading.)*

**The exchange between the two prices.** Section 7a has two payments: changing the views, at most log (n/(n − 1)) per context, or adding to them, log k for a loop that closes after k turns. They can be mixed. Tell j turns apart, so that the whole lives on the cover of j turns, and let each view be compared with what that whole shows in it.

**Proposition 6.** For a loop of one-to-one steps with uniform lotteries, all of whose orbits close after k turns, the loss per context on the cover of j turns is zero if k divides j, and log (nj/(nj − 1)) otherwise. It is the same whether every lift of a context is compared or the mean of the j lifts.

*Proof.* The cover is a loop of nj contexts whose monodromy is the j-th power, and this has a fixed point only if k divides j. So Proposition 1 applies to it. For the mean of the lifts the loss is not larger, by convexity. It is not smaller either: the chances of being kept, averaged over lifts, add up over the n contexts to at most (nj − 1)/j = n − 1/j, and the mean of log (1/q) is then at least log (n/(n − 1/j)). ∎

| three contexts, loss per context in nats | j = 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| k = 2 | 0.405 | 0 | | | | |
| k = 3 | 0.405 | 0.182 | 0 | | | |
| k = 4 | 0.405 | 0.182 | 0.118 | 0 | | |
| k = 6 | 0.405 | 0.182 | 0.118 | 0.087 | 0.069 | 0 |

*(The cases with up to 20,000 assignments also by the iteration.)*

So the loss does not depend on what j and k have in common, only on whether the loop has closed. Three turns of a loop of six, which are half of it, are worth as much as three turns of a loop of four. Until it closes, the whole cover gives up one context, one nat for all its turns together, and each added turn dilutes it. A loop that closes late can be brought near to a whole by adding turns, but the last step is a jump. If the two payments are added as they stand, total loss and log j, then for three contexts a mixture is never the cheapest: for k = 2 and 3 it is best to add all turns (0.693 and 1.099 against 1.216), and from k = 4 on to change the views. With two contexts and k ≥ 4 the mixture j = 2 is the cheapest (1.268 against 1.386). *(That the two may be added one to one is a choice and not a result.)*

**The quadratic loss** counts something else.

**Proposition 7.** For a loop of n ≥ 2 contexts on m values, with one-to-one steps, uniform lotteries and no section, the quadratic loss per context is 2/(n² m).

*Proof.* Rename the values so that every step but the last is "equals" and the last is the monodromy h, which moves every value. The whole that cuts the loop at a random context and is uniform there reaches the number: in each context it lacks 1/(nm) on each of the m allowed pairs, and has 1/(nm) too much on each of the m pairs that are off by exactly the turn. For the lower bound take any whole p and look only at these 2m pairs in each context. By r² ≥ 2cr − c² with c = 1/(nm), the sum of the squared differences is at least 2c times the sum of what is lacking on the first and what is too much on the second, less 2nm c². What is lacking adds up, over the contexts, to the mean number of contexts missed; what is too much to the mean number missed by exactly the turn. An assignment that misses one context misses it by exactly the turn, and counts 1 + 1; one that misses more counts at least 2. So the sum is at least 4c − 2nm c² = 2/(nm), and per context 2/(n² m). ∎

So the number in the table of Section 7a is the number of values and not that of turns. The two agree there because the loop is a single orbit; two Liars side by side close after two turns and have four values, and their quadratic loss is 2/(4n²). The factor 1/m is the chance that two draws from the lottery of a context coincide. The quadratic loss is therefore 2/n², which counts contexts as the loss does, times a measure of how spread out the lotteries are, which has nothing to do with the paradox. For lotteries that are not uniform, 2 Σπ²/n² is an upper bound and is not always reached *(computed)*. This speaks for the logarithmic measure: it gives the same loss to the same obstruction whatever the number of values. *(The last sentence is a reading.)*

**When is it a price?** In the theory of tensors a price is a number that does not rise when each site acts on its own index, and that adds up over independent pieces (Strassen's asymptotic spectrum, through Christandl, Vrana and Zuiddam, who state it in the multiplicative form). The loss has both properties, the first in one of its two readings.

**Proposition 8.** (a) The loss does not rise when the values of a variable are renamed or merged in all contexts that contain it. (b) It can rise when a single context renames its values alone. (c) For any two models, not only on loops, let the contexts of the pair be all pairs of contexts, with independent outcomes. Then the loss of the pair is the sum of the two losses. This holds for equal weights, for the product of any fixed weights, and for the largest loss over all weights.

*Proof.* (a) Apply the same map to the whole; a divergence does not rise when both its arguments are sent through one map. (b) The Liar is the loop of three "equals" with one context renamed alone: the loss goes from 0 to log 3/2. (c) The product of the two best wholes loses the sum. For the other direction let p be any whole for the pair. The divergence in a pair of contexts (C, D) is that of the first model from p in C, plus the mean, over the outcomes x in C, of the divergence of the second model from p in D given x *(Lean, `chain`)*. The first part is a whole for the first model, and for fixed C and x the conditional p is a whole for the second, the same for every D. So the mean over C and D is at least the sum *(Lean, `loss_add`)*. For the largest loss over all weights the products of weights give "at least", and "at most" holds because it is also the least, over the wholes, of the largest divergence in a context, for which the product of two wholes has the sum. ∎

Grudka and others (2014) prove (c) for two copies of a family of symmetric boxes and for any number of copies of the extreme ones, and state it for that whole family as a conjecture. The proof above needs no symmetry. We found no general proof in print, after a short search; a later paper, on preparations and measurements, has "at most the sum". In the corresponding quantity for entangled states the step fails, as there is no conditional state given an outcome of the kind used here †.

So the sites of the analogy are the variables and not the contexts. A variable is an index that two contexts share, and an action on it has to reach both; a context that acts alone on its copy changes what the two agree about, and this is how a paradox is made. *(A reading.)* That these prices decide which model can be turned into which, as in Strassen's theorem, is not claimed.

**Sections as a trace.** Write the relation of each context as a table of zeros and ones, and multiply the tables around the loop.

**Proposition 9.** (a) The trace of the product is the number of sections. (b) If the steps are one-to-one, it is also the sum of the numbers by which the resting states of Proposition 4 are multiplied, taken over all orbits: 0 for a turn without fixed point, m if every value stays. (c) For channels, the trace is the sum over all assignments of the products of their transition chances. If every value has positive probability, it is positive exactly when the non-contextual fraction is.

*Proof.* (a) and the first part of (c) expand the product *(Lean, `trace_sections`, `trace_count`)*. (b) is the trace as the sum of the eigenvalues. For the rest of (c), a term is positive exactly when the assignment is in the support in every context. ∎

The trace for channels is not the largest chance of return, in either direction. For a Liar of three sentences in which each step fails with chance 0.1 the trace is 0.488 and the fraction 0.3; if each fails with chance 1/3 the trace is 0.963 and the fraction 1. What the diagonal gives is the chance that a run returns which forgets its start: Σ π(x) K(x, x), the trace weighted by the lottery at the start and, with uniform lotteries on m values, the trace divided by m. It is at most the fraction, which is the same chance for a run that remembers as much as it likes (*Runs, Models and Grounds of a Loop*, Theorem 6). So counting sections is linear and can be done step by step, and measuring how nearly there is one is not.

**Two counts of a triangle.** Put a weight on each edge of a triangle, and ask for the least total that gives every corner at least 1. It is 3/2, by adding the conditions at the three corners, and equally: with total weight 1 some corner has at most 2/3. This one count has two readings.

- *Votes.* The corners are the three statements of a majority cycle, and the edges the rankings abc, bca and cab, each of which satisfies two statements. Total weight 1 is an electorate, and 2/3 is the share in Proposition 2.
- *Wires.* The corners are three parties and the edges the wires between them. For each bit that all three are to share, every party needs wires of one bit in all, so the three wires together have at least 3/2. That this is also enough in the long run is Strassen's result on the tensor of matrix multiplication †.

The difference is in the unit. For wires the total 3/2 is itself an amount of information; for votes it is the inverse of a probability, and its logarithm is the loss. In general, for a model without any common part, let an assignment be the set of contexts that it keeps. The least total weight on assignments that keeps every context with weight at least 1 is a fractional covering number ρ, and the loss in the context that loses most is at least log ρ, for the loops above exactly log ρ. For a loop of n contexts ρ is n/(n − 1).

**The inequalities of entropy.** If a loop has a whole, the uncertainty of one variable given its neighbour is at most the sum of these uncertainties over the other contexts (Braunstein and Caves; Chaves 2013). A violation shows that the loss is positive. The converse fails. Three sentences, each opposite to the next with chance 0.9, have a loss of 0.150 and satisfy the inequalities with room to spare, since each of the three conditional entropies is 0.325. The Liar itself satisfies them, all its conditional entropies being zero. The reason is in Proposition 8 (b): entropy does not change when a context renames its values alone, and the loss does. For two values this can be repaired: mixed with a suitable model that has a whole, every contextual model of a loop violates an inequality (Chaves 2013). On the example this is what we find, for chances of opposition down to 0.7, and no violation at 2/3, where the loss is zero *(computed)*. For more than two values the question is open in that paper.

## 8. When two paradoxes are the same

To say that the paradox of voting and the paradox of physics are one needs a meaning for "the same". So far the notes show that things have the same shape. The one place where a map carries an obstruction from one setting to another is the reduction that counts steps mod 2 and turns a majority cycle with steps of exactly one into a Liar cycle (*Loops of Relations*, Section 2; Section 8a says why the steps have to be of one height).

The proposal is to take such maps as the basic notion: a translation from one system of views to another that carries agreements to agreements. An obstruction that survives a translation is then shared, and two systems are the same when each translates into the other. Work of this kind exists for the physical case: Abramsky, Barbosa, Karvonen and Mansfield (2019) define simulations between empirical models and show that they match the operations that a resource theory counts as free. Abramsky and Carù (2019) go the other way round and start from disagreement: in the general setting of valuation algebras, contextuality is the case of sources of information that agree locally and disagree globally, and theorems and algorithms pass between the two fields.

This, too, is from a standpoint. Which translations are admitted is a choice, and with other translations other things are the same. And it is where the frame meets itself: formalisations of agreement are views, translations are the passages between them, and nothing promises a formalisation into which all others translate. If the frame is right, the general theory will be a way of passing between descriptions and not a description that replaces them.

## 8a. Translations between loops

*(Proved here; the steps named are checked in Lean, `lean/Loops/Translations.lean`; computed in `scripts/contextuality/translations.py`. Propositions are numbered on from Section 7b.)*

**The class.** Let S and T be systems of contexts with relations. A *translation* from S to T says for every variable of T which variable of S it reads, so that the variables of a context read variables that lie in one context, and how the value read is turned into a value of its own, so that allowed pairs become allowed pairs. A variable may also be a constant that reads nothing. These are the deterministic maps between scenarios of Abramsky and others (2019), in the simplest form, in which a variable reads one variable. Two maps of the notes are of this kind:

- *reduction mod m*: the variables stay, and the values are read mod m;
- *passing to a cover*: the values stay, and the variables of the cover read those below them.

A translation goes from what is harder to satisfy to what is easier. A section of S is turned into a section of T. So a paradox in T comes from one in S, and a paradox in S need not arrive. With chances, a model of S becomes a model of T. The non-contextual fraction does not fall. The largest loss over all weights does not rise: send the best whole along, and read the weights of the contexts of T as weights on those of S. With Proposition 8 (c) this has a short consequence: no contextual model on finite values can be translated into two independent copies of itself, since these lose twice as much. *(That contextuality cannot be copied is known, for the wider class with protocols that adapt; Karvonen 2021.)*

**Two things decide for loops of one-to-one steps.** Say that a loop *closes after j turns* if the loop run j times has a section.

**Proposition 10.** Let S and T be loops of n and n′ contexts, at least three each, with one-to-one steps, finitely or infinitely many values, and without section. A translation from S to T exists exactly when

1. T has at least as many contexts as S, n ≤ n′, and
2. T closes after every number of turns after which S closes.

*Proof.* Write h and g for the monodromies. *Same length, variables kept.* Since the steps are one-to-one, the value map at one variable fixes the others, and a translation is a map f with f ∘ h = g ∘ f. If one exists and h^j x = x, then g^j f(x) = f(x), so condition 2 holds. Conversely choose a value x in every orbit of h. If the orbit has k values, then g^k has a fixed point w, by condition 2; if it is infinite, take any w. Send h^i x to g^i w. This is well defined and as required *(Lean, `equivariant_iff`)*. *More contexts.* If n′ > n, let the variables of T that are too many read the same variable of S as a neighbour. *Necessity.* The variables read by T, taken around, are a closed walk on the cycle of S that goes around some number d of times, with |d| n ≤ n′. If d = 0, the steps of S taken along the walk cancel, and any value of S gives a section of T. So d ≠ 0, which gives n ≤ n′, and f ∘ h^d = g ∘ f. If S closes after j turns, h^j fixes a value, so does h^{dj}, and so does g^j. ∎

The first condition is the loss and the second the turns: by Proposition 1 the loss of a loop without section is log (n/(n − 1)), so condition 1 says that T loses no more per context than S. The two numbers of Section 7a, which had nothing to do with each other there, are together all that a translation respects.

For single orbits condition 2 says that the turns of T divide those of S. So for loops of equal length the order is that of divisibility, with the staircase, which never closes, before all others:

- the staircase translates into every turn, and no turn into the staircase;
- a turn of six places translates into the Liar and into the turn of three, and these two do not translate into each other;
- two loops translate into each other exactly when they close after the same numbers of turns. So the Liar and the staircase are not the same, as Proposition 4 found for resting states.

**What is preserved.** The closings, forwards. Lotteries left in place also go forwards, and the staircase has none to send, unless they need to add up only over finitely many pieces: then it has many, and all go to the uniform lottery (*Where the Fixed Point Goes*, Section 5b). The numbers by which waves are multiplied go backwards: a wave on the places of T, read through f, is a wave on S with the same number. For single orbits the numbers of T are then among those of S, the m-th roots of one among all numbers of size one for the reduction mod m. So the reduction is a translation, and what it preserves is the number of a wave and not the property of being a state. This settles what Proposition 4 left open.

**The majority cycle in full.** The staircase has steps of exactly one. A majority cycle says only "above", and allows steps of any height.

**Proposition 11.** Let S be the cycle of n ≥ 3 statements "x_i is above x_{i+1}" on an ordered set of levels.
(a) If there are at least three levels and the steps of T are functions, a translation from S to T along the same loop exists only if T has a section.
(b) If the levels are infinitely many, and T is any system with finitely many variables and values, on a loop or not, a translation exists only if T has a section. If T is on the same loop, n|W| + 1 levels are enough, where W is the set of values at one variable of T.

*Proof.* (a) Let 0, 1, 2 be levels in rising order, f_i the value maps and σ_i the steps of T. Since 2 is above 0 and above 1, f_{i+1}(0) = σ_i(f_i(2)) = f_{i+1}(1), for every i. Since 1 is above 0, f_{i+1}(0) = σ_i(f_i(1)). Together f_{i+1}(1) = σ_i(f_i(1)), which is a section *(Lean, `order_three_levels`)*. (b) Give each level the list of the values into which the variables of T turn it. There are finitely many lists, so two levels have the same one, and this list is a section of T: a context of T reads "x above y", the higher of the two levels can stand at x and the lower at y, and the image is the part of the list in this context *(Lean, `order_any`)*. *The number on the same loop.* Among the levels 0, n, 2n, …, |W| n two have the same value under f₀, say x and y with y ≤ x − n. Go down from x by single steps, and with the last one to y. This is a path of allowed pairs, and its image returns to where it started *(Lean, `order_finite`, for the whole numbers)*. ∎

So the Liar is a translation of the staircase and not of the majority cycle. *(By computation: on two levels the majority cycle of three still translates into the Liar, on three it does not. Into loops of three arbitrary relations on two values without section it translates on at most four levels.)* The staircase does translate into the majority cycle, since a step of exactly one is a step down. The two paradoxes have a common source, and neither is an image of the other: the Liar keeps of the staircase that it turns, the majority cycle that it goes down. The one that turns can be repaired by counting turns, and closes on a cover; the one that goes down cannot, and shows no trace in any system with finitely many values. *(The last two sentences are a reading.)*

**Where the closings do not decide.** If the steps are not one-to-one, condition 2 is still necessary and no longer enough. "Different" on four values closes after the same numbers of turns as "different" on three, namely all but one, and a translation from the first to the second, with all other steps "equals", would be a colouring of four points, all joined, with three colours. In general the translations of such loops are the homomorphisms of directed graphs, for which no list of simple invariants is to be expected. *(That deciding them is hard in general is known; Hell and Nešetřil 1990.)*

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

What none of them has is the boundary that is at once a relation, with certainty as a continuous quantity on it. For the discrete skeleton there are tools. For degrees, Section 3 proposes the model, and physics has most of its parts. The pieces do not yet form one language.

## 10. Related work

*(Abstracts, extracts or summaries only, unless said otherwise. The search was several queries per topic and is not exhaustive.)*

**Disagreement as a general notion.** Abramsky and Carù (2019), named above, is the closest in aim: a general theory of disagreement between sources of information, with quantum contextuality as a special case. A talk by the same authors announces a complete cohomological invariant for contextuality built on this framework; if it holds, it bears on the gap named first in Section 11. Abramsky (2017) and Abramsky and others (2015) relate contextuality to Liar cycles; the notes build on these.

**Self-reference as the limit of an observer.** Breuer (1995) shows that an observer cannot distinguish all states of a system in which it is contained, whether the system is classical or quantum; he cites Dalla Chiara (1977) on self-reference and the measurement problem. Szangolies (2018, 2020) applies Lawvere's theorem to measurement and obtains bounds on what can be known of a system, which he calls epistemic horizons, and discusses the paradoxes of Hardy and of Frauchiger and Renner as inconsistent combinations of information from incompatible contexts. Wolpert (2008) defines inference devices, proves impossibility results for them that do not depend on the laws of physics and are akin to the halting theorem, and remarks that two devices cannot both observe everything. These are the law of Section 2 met in physics. None of them, as far as we saw, joins it to aggregation.

**The first person as the starting point.** Müller (2020) starts from the state of an observer and one postulate, that universal induction gives the chances of what the observer sees next, and derives that it appears to observers as if there were a world with simple laws. This is the nearest formal counterpart we found to "a distribution over everything that could be the case" (Section 3). In philosophy, the fragmentalism of Fine (2005) holds that reality is constituted by facts that are incompatible across perspectives and do not compose one coherent whole, with no perspective privileged; Dieks (2022) uses it for quantum mechanics.

**The structure of the paradoxes.** Lawvere (1969) and Yanofsky (2003) for the diagonal argument as one theorem. Priest's inclosure schema claims one structure for the paradoxes of self-reference; it is disputed whether the Liar fits it, and one alternative puts self-negation, a statement equivalent to its own negation, at the centre (Janzen), which is the move of order two of *Loops of Relations*. For the three theories of truth see Section 6.

**A calculus that begins with a distinction.** Spencer-Brown (1969) takes the drawing of a distinction as the only primitive and lets a form re-enter its own space; the value of such a form oscillates. Varela (1975) extends the calculus by a third value for self-reference. Kauffman develops both, with the fixed point of an observer's operation as an "eigenform" and the oscillation between +1 and −1, seen from its two starting points, as a model of the imaginary unit. Of everything found, this is closest to the picture of Section 3, where a boundary and a relation are one thing; it is discrete, and we have not worked in it.

**In physics.** Observation as an operation, symmetry as what is the same across passages, and divergence from a symmetry as a measure are all present there.

- *Certainty with a fixed total.* Brukner and Zeilinger (1999) define the information in one measurement and sum it over a complete set of mutually complementary measurements. The sum does not depend on the set chosen and is conserved in time, and an elementary system carries one bit. Their measure is quadratic in the chances and is not Shannon's; a later paper derives the quadratic form from the invariance. If this is the right notion of total certainty, the unit of the model of Section 3 is the sum of squared chances, and the logarithmic measures are a second way of counting.
- *A balance of knowledge is not enough.* Spekkens (2007) builds a toy theory on the principle that in a state of maximal knowledge what is known equals what is not known. It reproduces many quantum phenomena and, being local and non-contextual, not the violation of Bell's inequalities or the Kochen–Specker theorem. A fixed total of certainty alone does not give the obstruction, which in the present frame needs a cycle.
- *Divergence from a symmetry.* For a group acting on states, the asymmetry of a state is the entropy of its average over the group minus its own entropy (Vaccaro and others 2008); it equals the relative entropy to the nearest symmetric state, and it bounds how much can be learned about the group element from the state (Gour, Marvian and Spekkens 2009). For a definite position in an orbit of k positions this is log k, the price of Section 7.
- *The loss.* The least divergence between a family of views and any whole is the relative entropy of contextuality (Grudka and others 2014).
- *Translations between views without a view from outside.* In the work on quantum reference frames each system describes the others, and the theory consists of the changes of perspective (Giacomini, Castro-Ruiz and Brukner 2019). One formulation has a perspective-neutral structure that contains all perspectives at once; it comes with a redundancy in the description, and a measurement can be formulated only after reduction to a perspective (Vanrietvelde and others 2020; Yang 2020). So the neutral structure is not itself a view. This is close to Section 8, and the several formulations in use do not agree in all cases (Castro-Ruiz, Galley and Loveridge 2025).

**Not found.** A theory that has all of: describing as an operation, sameness relative to a view, measures on passages, and degrees, and that covers aggregation as well as measurement. Physics comes closest. The pieces exist in separate fields that mostly do not cite one another.

## 11. Where the frame is expected to break

- **Positivity.** The motion of a majority cycle on a line is a whole cone of steps downward and not one step (*Loops of Relations*, open question 1). The well-developed mathematics of twists uses numbers that can be subtracted, and the standard cohomological test of contextuality is known to miss cases, Hardy's paradox among them. Section 3 turns positivity into a bound on deviations from a reference, with certainty at infinity. Whether this gives a theory for values with an order or a cone, and whether the invariant announced by Abramsky and Carù closes the gap, is to be checked.
- **Motions that fix some points.** The count of Section 7 needs every position to move. The permutations of voters already leave the unanimous profiles in place.
- **"For every" against "for some".** Aggregation fails when no agreement exists; strategy fails when none survives every reply. Read as a family that acts (Section 5), both ask for a common fixed point, and the difference lies in the family. The reading as the basic cycle with an outside that answers (Section 3) is the same loop with one motion for each answer.
- **More than loops.** Beyond three alternatives the rankings form a sphere and not a circle (*Loops inside a System*, Section 7). A sphere of dimension two is a loop one dimension higher: what a turn around a circle is for three alternatives, a wrapping of the sphere is for four. This is where the normed division algebras enter. The circle is the unit complex numbers and carries a multiplication; the sphere of dimension two carries none, and a unanimous continuous rule on it has a homological dictator; the next spheres with a multiplication are those of five and nine alternatives (*A Ladder of Lost Properties*, "The dimensions in the sphere of rankings"). What the monodromy of a loop becomes one dimension up is answered in *More than Loops*: variables on lines, contexts on faces, and a total over the faces. The law of Section 2a has a form there, in which the failure on one step is a view on the next. *(The facts are in that note; that this is the right continuation of the frame is a conjecture.)*
- **Degrees.** The law of Section 2 and the three words of Section 4 are discrete. The models of Section 3 have degrees; they are not yet joined to the three words. There are two candidate measures of certainty, a quadratic and a logarithmic one, and two candidates for what a view is, a distribution and a collection of amplitudes. The second holds less than agreement on overlaps allows, and at three contexts no more than a distribution.
- **Counting the step.** The note is written from outside. That is not a fault in itself (Section 2), but the frame does not yet treat its own describing as the operation it says describing is. Test 4 below is the first attempt.
- **What it does not say.** The frame describes how combining fails. It does not decide whether the world is one thing. It is compatible with the claim that it need not be.

## 12. First tests

Each can fail.

1. *Done.* Propositions 1 (a) and 3 of *Loops of Relations* and the isotropy lemma follow from one lemma about a point left in place (Section 5 there); Proposition 3 needs in addition that the opponents choose their answers independently.
2. *Done (Section 7a, Proposition 3).* Prove the count of Section 7 for motions that move every point, state it as information of one view relative to another, and check it on the Liar, the turn of m places and random dictatorship.
3. *Done (Section 7a, Proposition 4, for the resting states; Section 8a for the translations).* State the reduction mod 2 and the division by a cover as translations, and see whether "each translates into the other" keeps the Liar and the unbounded staircase apart, as it should. Section 3 gives a sharper form to check against: with amplitudes over the places of a loop, the turn of the Liar has two states it leaves in place up to a phase, and the shift of the staircase has none. Write both down, with the k resting states of a loop that closes after k turns, and see whether a translation in the sense of Section 8 carries resting states to resting states.
4. Turn the frame on itself: take two formalisations of one paradox as two views and find what, if anything, is not carried by the translation between them. Then say which of the two payments of Section 2 the frame itself makes.
5. *Done (Section 2a).* State the law of Section 2 once for every level, in Lean, with the description of a system one level above the system.
6. *Done in one case, where both payments have numbers (Section 7b, Proposition 6): the loss falls with every turn added, and drops to zero when the loop closes.* Find the smooth form of the two payments: a family between "an outside" and "a hole" in which the values are chances. Starting points are in the last row of the table in Section 9.
7. Write the loop of two contexts of Section 3 in the calculus of indications, and see whether re-entry and the monodromy of *Loops of Relations* are the same operation.
8. *Done for loops (Section 7a, Propositions 1 and 2; for the quadratic loss Section 7b, Proposition 7: it counts contexts and the spread of the lotteries).* Compute the model of Section 3 on the Liar and on the majority cycle of three: the views in coordinates relative to a reference, the whole obtained by adding coordinates, and the least divergence between the views and any whole. Compare this loss with the log k of Section 7 and with the non-contextual fraction (*Runs, Models and Grounds of a Loop*, Theorem 6). If they differ, say which measure belongs to which pair of views. Do the same with the quadratic measure of Brukner and Zeilinger.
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
- Braunstein, S. L. and Caves, C. M. (1988). Information-theoretic Bell inequalities. *Physical Review Letters* 61, 662–665. [Through Chaves; details †.]
- Chaves, R. (2013). Entropic inequalities as a necessary and sufficient condition to noncontextuality and locality. *Physical Review A* 87, 022102. arXiv:1301.5714. [Read.]
- Christandl, M., Vrana, P. and Zuiddam, J. (2018). Universal points in the asymptotic spectrum of tensors. *STOC 2018*. arXiv:1709.07851. [Sections 1 to 4; Strassen's theorem through it. The value for the tensor of matrix multiplication is †.]
- Christiano, P., Yudkowsky, E., Herreshoff, M. and Barasz, M. (2013). Definability of truth in probabilistic logic. Manuscript, Machine Intelligence Research Institute. [The institute's summary and a walkthrough.]
- Dalla Chiara, M. L. (1977). Logical self-reference, set theoretical paradoxes and the measurement problem. *Journal of Philosophical Logic* 6, 331–347. [Title, through Breuer.]
- Dieks, D. (2022). Perspectival quantum realism. arXiv:2211.05674. [Extract.]
- Duarte, C. and Amaral, B. (2018). Resource theory of contextuality for arbitrary prepare-and-measure experiments. *Journal of Mathematical Physics* 59, 062202. arXiv:1711.10465. [Extract, for "at most the sum"; journal details †.]
- Dummett, M. (1963). The philosophical significance of Gödel's theorem. *Ratio* 5, 140–155. [Through later accounts of indefinite extensibility.]
- Fine, K. (2005). Tense and reality. In *Modality and Tense: Philosophical Papers*, Oxford University Press, 261–320. [Through accounts by Lipman and others.]
- Giacomini, F., Castro-Ruiz, E. and Brukner, Č. (2019). Quantum mechanics and the covariance of physical laws in quantum reference frames. *Nature Communications* 10, 494. [Through Vanrietvelde and others and Yang; title †.]
- Gour, G., Marvian, I. and Spekkens, R. W. (2009). Measuring the quality of a quantum reference frame: the relative entropy of frameness. *Physical Review A* 80, 012307. arXiv:0901.0943. [Abstract and extracts.]
- Grudka, A., Horodecki, K., Horodecki, M., Horodecki, P., Horodecki, R., Joshi, P., Kłobus, W. and Wójcik, A. (2014). Quantifying contextuality. *Physical Review Letters* 112, 120401. arXiv:1209.3745. [Main text and Appendix B; the appendices on additivity and monotonicity in extracts.]
- Gupta, A. and Belnap, N. (1993). *The Revision Theory of Truth*. MIT Press. [Through the entry "The Revision Theory of Truth", *Stanford Encyclopedia of Philosophy*.]
- Hardy, L. (2001). Quantum theory from five reasonable axioms. arXiv:quant-ph/0101012. [Abstract.]
- Hardy, L. and Wootters, W. K. (2012). Limited holism and real-vector-space quantum theory. *Foundations of Physics* 42, 454–473. arXiv:1005.4870. [Abstract and introduction; journal details †.]
- Janzen, A. Thesis on the inclosure schema and self-negation, University of Amsterdam, ILLC. [Abstract; year not seen.]
- Hell, P. and Nešetřil, J. (1990). On the complexity of H-coloring. *Journal of Combinatorial Theory, Series B* 48, 92–110. †
- Karvonen, M. (2021). Neither contextuality nor nonlocality admits catalysts. *Physical Review Letters* 127, 160402. arXiv:2102.07637. [Abstract, and the author's slides for the statement on copies; journal details †.]
- Kauffman, L. H. Eigenform; Reflexivity and eigenform (arXiv:1109.1892); Laws of Form: an exploration in mathematics and foundations. [Extracts.]
- Kleinmann, M., Gühne, O., Portillo, J. R., Larsson, J.-Å. and Cabello, A. (2011). Memory cost of quantum contextuality. *New Journal of Physics* 13, 113011. [Abstract and conclusions.]
- Kripke, S. (1975). Outline of a theory of truth. *Journal of Philosophy* 72, 690–716. [Through the same encyclopedia entry.]
- Lawvere, F. W. (1969). Diagonal arguments and Cartesian closed categories. *Lecture Notes in Mathematics* 92, 134–145. [As used in *Loops inside a System*.]
- Mukunda, N. and Simon, R. (1993). Quantum kinematic approach to the geometric phase. *Annals of Physics* 228, 205–268. [Through later papers by Mukunda and co-authors; details †.]
- Murzi, J. and Rossi, L. (2020). Generalized revenge. *Australasian Journal of Philosophy* 98, 153–177. *(Found in a search, not read; † for the citation.)*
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
