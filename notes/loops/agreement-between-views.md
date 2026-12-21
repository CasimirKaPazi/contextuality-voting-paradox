# Agreement between Views: A First Frame

*Working note. It writes down one frame for a general theory of agreement: how limited views of something combine into a whole, and what happens when they do not. The notes of this repository show in several places that an obstruction in social choice, a logical paradox, contextuality and a diagonal argument have the same form. This note proposes what they are cases of, so that passing from one to another can become a statement and need not be argued again each time. Except in Section 2a, which states the law for every level, and Section 2b, which puts three standard facts about constraints side by side, nothing new is proved here, and every result is cited from the note where it is proved; the frame, the reading of Lawvere's theorem as a law in Section 2, the models of Section 3, the three words of Section 4 and the count in Section 7 are proposals, and each is marked. Literature was read as abstracts or extracts in December 2026, and how far is said in the references. The note is itself one view of its subject, and Section 2 says what follows from that. It continues* The Line and the Circle *and the tests named there.*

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

## 2b. Constraints: what is defined, what is left open, and where it breaks

*(The three propositions are standard and elementary; they are checked in Lean, `lean/Loops/Constraints.lean`, and their sources are named. Putting them together as a reading of "every definition limits" is a proposal, and the readings are marked.)*

Section 2 ends with the remark that every definition limits. This section takes it as a statement: to be defined is to be constrained, a set of axioms is a set of constraints, and what a system leaves undefined can be read off from them. Two things have to be kept apart on the way: what is left open, and what cannot be had at all.

**The object.** There are variables, each with a set of values, and *assignments*, which give a value to every variable. A *constraint* is anything that an assignment satisfies or does not. A context of Section 5 is one: it allows some joint values of its variables. An axiom is one: it allows some truth values of the sentences it speaks of. So a theory is a scenario whose variables are sentences, a model of the theory is a section, and the theory is consistent exactly when it has a section. *(This reading is standard for paradoxes, which Abramsky and co-authors (2015) treat as scenarios; for theories in general it is the usual pair of models and theories.)*

**Proposition 5 (constraints and what they leave).** For a set C of constraints let Mod(C) be the assignments that satisfy all of them, and for a set S of assignments let Th(S) be the constraints that all of them satisfy. Then S ⊆ Mod(C) exactly when C ⊆ Th(S). So more constraints leave fewer assignments and the other way round, and without constraints every assignment is left. *(Lean: `galois`, `models_anti`, `models_none`. Such a pair is a polarity in the sense of Birkhoff 1940†; for theories and models, Lawvere 1969b†.)*

This is the sense in which a set of axioms is an object like any other in the frame: it is a point of an ordered set, and the order is the reverse of the order of what it leaves. One level up it can be the value of a variable, "which constraints hold", and Section 2a applies to that level as to every other.

**Proposition 6 (the value of a variable).** Let the value of a variable x under C be the set of values that x takes on Mod(C).
(a) More constraints leave fewer values. With no constraint it is the set of all values of x.
(b) It is empty for one variable exactly when it is empty for every variable, namely when no assignment is left.

*(Lean: `value_anti`, `value_none`, `value_empty_iff`.)* For a sentence there are four cases:

| Value under C | Reading | In the law of Section 2 |
|---|---|---|
| {true} or {false} | defined | |
| {true, false} | left open: the constraints do not decide it | an outside: the answer is not in the system |
| empty | impossible: the constraints cannot all hold | a hole would be needed |

A sentence that is true when it is in {true} is the supervaluation of van Fraassen (1966†). The four sets are the four values of Belnap (1977†) and Dunn (1976†), "told true", "told false", "told neither" and "told both", read from the other side: a value has been told when the other one is excluded. The correspondence reverses the order, takes "all values possible" to "told nothing" and "none possible" to "told both", and is its own inverse. *(Lean: `told_invol`, `told_anti`, `told_univ`, `told_empty`, `told_single`.)*

So "undefined" has two meanings that the order keeps at opposite ends. Left open is the largest set, and impossible the least. And (b) says that they differ in kind: being left open belongs to one variable, while being impossible belongs to the whole set of constraints and to no variable in particular.

**Where it breaks.** By (b) a system does not break at a sentence. It breaks at a set of constraints that leaves nothing, and the place is found by taking parts: every smaller set of constraints has its own values, and the break is at the sets that leave nothing while each of their parts leaves something. For the scenarios of this repository these are the loops without a section. On such a loop the two meanings meet. Each context alone allows every value of its variables; if the steps are one-to-one, as for the Liar and the majority cycle, the sets of all values even agree all round the loop (*Loops of Relations*, Proposition 1 (b); *Where the Fixed Point Goes*, Section 5a, Proposition 1). So seen from each part the sentence is left open, with "any value" as its value, and seen from the whole nothing is left. This is local consistency with global inconsistency (Abramsky and co-authors 2015), and it is what the word "undefined" names for a paradox: open in every part, impossible in the whole. *(Reading.)*

**Proposition 7 (forwards and backwards).** Let R be a relation from X to Y. Forwards it sends a set S of values of X to the set R[S] of values it allows for some member. Backwards it sends a set P of values of Y to the set R⁻[P] of values of X from which it allows only members of P. Then R[S] ⊆ P exactly when S ⊆ R⁻[P]. Forwards the empty set is always kept, and the set of all values exactly when R reaches every value. Backwards the set of all values is always kept, and the empty set exactly when R allows something for every value. *(Lean: `image_subset_iff`, `must_univ`, `must_empty_iff`, and for the forward half `image_empty`, `rel_whole_iff` in `Loops/Cone.lean`. The pair is that of the strongest postcondition and the weakest precondition of a program; for functions it is image and preimage.)*

What is possible travels forwards, and what is required travels backwards. So each end of the scale is the point that all passages keep, in one of the two directions: "nothing is possible" forwards (*Where the Fixed Point Goes*, Section 5c, Proposition 8), and "nothing is required" backwards. The second is the exact form of the thought that what is constrained by nothing includes everything. It includes everything of a given set of values, and the set of values is itself a constraint, laid down before any other. A point that needs not even that is "undefined" in the sense of Section 5a there, made from no value. *(Reading.)*

**Naming the open.** That a sentence is left open under C is a statement about C, so it is a constraint one level up. Adding it to the system is the step of Section 2a, Proposition 3 (b): a view that reports where it is undefined has only the outside left. In the present terms, "nothing constrains this" cannot be among the constraints it speaks of. *(Reading.)*

## 3. One view and its outside: the model

*(The picture with which the section begins is interpretation. The model is a proposal: the facts used are standard or cited, and putting them together as a model of a view is ours. What is proved about it is in *Numbers on Loops*. The sources in physics are in Section 10.)*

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

*The Liar in these coordinates.* One sentence has one coordinate θ, the logarithm of the odds that it is true, and "not" is the reflection θ ↦ −θ. Its resting point is θ = 0, chance one half; true and false are the two ends of the line. The hole of Section 2 is the origin, the two truth values are the points at infinity that the reflection exchanges, and a missing fixed point and a fixed point at infinity are the same line seen from its middle and from its ends. What becomes of this when the two ends are glued, and when a third answer is allowed, is in *A Map inside the Map* (`a-map-inside-the-map.md`). For a turn of k places the coordinates form a space of dimension k − 1, and the resting point is again the origin, the uniform lottery.

### Two ways of combining

Let views be given on overlapping contexts.

- *Adding coordinates.* If every view gives positive chance to everything it allows, the sum of the log-coordinates is a distribution over the whole. This always works, but what the whole shows on a context is in general not the view that was given there. It can fail outright only at infinity: where views give chance zero, as in the Liar with definite truth values, the sum may allow nothing at all, and the views have to be softened first.
- *Demanding the views back.* Asking for a whole that shows on every context exactly the given view is the question of a global section, and it can fail.

These are the two payments of Section 2 in another form: a whole always exists if the views need not be recovered exactly, and the exact views can always be kept if no whole is demanded. *(The first is how a distribution is built from local factors in statistical physics and in graphical models; the comparison of the two is the subject of the work on pseudo-marginals cited in* Covers and Division, *Section 3.)*

**What each costs.** For loops both prices are known (*Numbers on Loops*, Section 1).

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

**Resting states.** One may take all cycles, of every size, give each a weight, and call the weight an amplitude. With chances as weights the repository has this picture: every model of a loop is a mixture of cycles that close after k turns, for various k (*Covers and Division*, Proposition 2). With amplitudes a loop that closes after k turns has exactly k states that the turn leaves in place up to a phase, and the shift of the unbounded line has none (*Numbers on Loops*, Proposition 4). One of the k is the uniform lottery; the other k − 1 cannot be seen in a distribution. So enlarging until something rests, the third way out of Section 6, is here carried out completely. Place and number of windings are two complementary questions, and the hole is the sharp state of the second. "Closes after k turns" against "never closes" becomes "has resting states" against "has them only at infinity". If every finite k is meant, the phases are roots of unity; if no bound on k is given, they fill a circle and the spectrum is continuous, which is the situation of a view that does not know the size of its outside.

**The state of the whole is the view.** With amplitudes a whole always exists, the joint state. It is not a view from nowhere but the view's own account of everything else. The account does not contain the view itself in full (Breuer 1995). And two views each have such a whole, which need not combine: in the thought experiment of Wigner's friend, under assumptions of locality and free choice, the facts of both are not jointly facts for everyone (Brukner 2018). The question of a whole returns one level up, between wholes.

**What amplitudes do not hold.** *(Known results; the application to the loops here is test 9.)* With sharp measurements, three questions that can be asked two at a time can be asked all at once †, so a loop of three contexts has no contextual model in quantum theory, and the inequalities of the cycle scenarios are violated only from four contexts on, up to a bound below what agreement on overlaps allows (Araújo and others 2013). The Liar on a triangle and the majority cycle of three alternatives are loops of three contexts. So the smallest paradox of voting lies outside what amplitudes with sharp measurements hold. Amplitudes mark a region between distributions and signed measures.

### What is open in the model

- Mixtures of windings with chances already give every model of a loop. Amplitudes add something only where some question mixes windings; in physics that question is position, and for voting we do not know what it is. Resting states are not models.
- With several loops that do not commute the weights are matrices and not numbers, which may be the step from complex to quaternionic amplitudes.
- Unsharp measurements change the statement on three contexts, and by how much depends on their sharpness (*What Amplitudes Hold*): a question of sharpness η read twice contradicts itself with chance up to 1 − η², against 1 − η for noise alone, and three such questions form a Liar to that degree.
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

One bit for the Liar. log n for a dictator among n voters, and for the random dictatorship that is their average. No finite amount for a majority cycle placed on an unbounded line, where the motion never returns. *(Proved for orbits of equal size in *Numbers on Loops*, Proposition 3. The third item is Proposition 6 of* Loops inside a System. *A memory cost of this kind is defined for quantum contextuality by Kleinmann and others 2011.)*

**Whose bits.** By Section 2 this number cannot belong to the system alone, and it does not. A view that respects the symmetry sees one orbit and has no question to ask. A view that names the positions sees a definite one and has no paradox. The log k is what the second knows and the first does not: it is information of one view relative to another. It exists between them and in neither. This is the sense in which naming the copies removes a paradox (*Covers and Division*, Section 5). In physics the same number is the asymmetry of a state with respect to a group (Section 3).

So the natural measures of this theory sit on passages between views and add up along a path of passages. Whether such a measure comes from a quantity that each view has by itself, so that only differences are ever seen, is once more the question whether a whole exists. A theory of agreement should therefore expect its own measures to lack an absolute form, and should treat a measure that has one as a special case. *(Proposal.)* There is a precedent to check against: in the information cohomology of Baudot and Bennequin, Shannon entropy is characterised by such a rule of addition along refinements of observables, on an object of the same kind as Abramsky's scenarios. *(Abstracts only.)* Wolpert's inference devices make a related point from physics: information is always that of some device about the universe that contains it.

For a measure that varies smoothly the repository has one case: the non-contextual fraction of a model of a loop is the largest probability with which a path around it returns (*Runs, Models and Grounds of a Loop*, Theorem 6).

**For loops the numbers are known** (*Numbers on Loops*). Forcing the views into one whole costs at most log (n/(n − 1)) per context for a loop of n contexts, reached exactly when the views have no common part. Added over the loop this is about one natural unit, for one context that has to be given up. Keeping the views and telling the turns apart costs log k, as above. The first is paid by changing the views and the second by adding to them, and they can be mixed. The loss adds over independent loops and does not rise when a variable is renamed in all its contexts. The electorate nearest to a certain majority cycle is the Condorcet electorate.

## 8. When two paradoxes are the same

To say that the paradox of voting and the paradox of physics are one needs a meaning for "the same". So far the notes show that things have the same shape. The one place where a map carries an obstruction from one setting to another is the reduction that counts steps mod 2 and turns a majority cycle with steps of exactly one into a Liar cycle (*Loops of Relations*, Section 2; *Numbers on Loops*, Section 3, says why the steps have to be of one height).

The proposal is to take such maps as the basic notion: a translation from one system of views to another that carries agreements to agreements. An obstruction that survives a translation is then shared, and two systems are the same when each translates into the other. Work of this kind exists for the physical case: Abramsky, Barbosa, Karvonen and Mansfield (2019) define simulations between empirical models and show that they match the operations that a resource theory counts as free. Abramsky and Carù (2019) go the other way round and start from disagreement: in the general setting of valuation algebras, contextuality is the case of sources of information that agree locally and disagree globally, and theorems and algorithms pass between the two fields.

This, too, is from a standpoint. Which translations are admitted is a choice, and with other translations other things are the same. And it is where the frame meets itself: formalisations of agreement are views, translations are the passages between them, and nothing promises a formalisation into which all others translate. If the frame is right, the general theory will be a way of passing between descriptions and not a description that replaces them.

**For loops this is worked out** (*Numbers on Loops*, Section 3). With translations that let each variable read one variable and turn its value, reduction mod m and passing to a cover are translations. For loops of one-to-one steps one loop translates into another exactly when the second has no fewer contexts and closes after every number of turns after which the first closes. So the Liar and the staircase are not the same, and the staircase is the source of both the Liar and the majority cycle, which do not translate into each other.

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
- **More than loops.** Beyond three alternatives the rankings form a sphere and not a circle (*Loops inside a System*, Section 8, the third test, and Section 9a). A sphere of dimension two is a loop one dimension higher: what a turn around a circle is for three alternatives, a wrapping of the sphere is for four. This is where the normed division algebras enter. The circle is the unit complex numbers and carries a multiplication; the sphere of dimension two carries none, and a unanimous continuous rule on it has a homological dictator; the next spheres with a multiplication are those of five and nine alternatives (*A Ladder of Lost Properties*, "The dimensions in the sphere of rankings"). What the monodromy of a loop becomes one dimension up is answered in *More than Loops*: variables on lines, contexts on faces, and a total over the faces. The law of Section 2a has a form there, in which the failure on one step is a view on the next. *(The facts are in that note; that this is the right continuation of the frame is a conjecture.)*
- **Degrees.** The law of Section 2 and the three words of Section 4 are discrete. The models of Section 3 have degrees; they are not yet joined to the three words. There are two candidate measures of certainty, a quadratic and a logarithmic one, and two candidates for what a view is, a distribution and a collection of amplitudes. The second holds less than agreement on overlaps allows, and at three contexts no more than a distribution.
- **Counting the step.** The note is written from outside. That is not a fault in itself (Section 2), but the frame does not yet treat its own describing as the operation it says describing is. Test 4 below is the first attempt.
- **What it does not say.** The frame describes how combining fails. It does not decide whether the world is one thing. It is compatible with the claim that it need not be.

## 12. First tests

Each can fail.

1. *Done.* Propositions 1 (a) and 3 of *Loops of Relations* and the isotropy lemma follow from one lemma about a point left in place (Section 5 there); Proposition 3 needs in addition that the opponents choose their answers independently.
2. *Done (*Numbers on Loops*, Proposition 3).* Prove the count of Section 7 for motions that move every point, state it as information of one view relative to another, and check it on the Liar, the turn of m places and random dictatorship.
3. *Done (*Numbers on Loops*, Proposition 4 for the resting states, Section 3 for the translations).* State the reduction mod 2 and the division by a cover as translations, and see whether "each translates into the other" keeps the Liar and the unbounded staircase apart, as it should. Section 3 gives a sharper form to check against: with amplitudes over the places of a loop, the turn of the Liar has two states it leaves in place up to a phase, and the shift of the staircase has none. Write both down, with the k resting states of a loop that closes after k turns, and see whether a translation in the sense of Section 8 carries resting states to resting states.
4. Turn the frame on itself: take two formalisations of one paradox as two views and find what, if anything, is not carried by the translation between them. Then say which of the two payments of Section 2 the frame itself makes.
5. *Done (Section 2a).* State the law of Section 2 once for every level, in Lean, with the description of a system one level above the system.
6. *Done in one case, where both payments have numbers (*Numbers on Loops*, Proposition 6): the loss falls with every turn added, and drops to zero when the loop closes.* Find the smooth form of the two payments: a family between "an outside" and "a hole" in which the values are chances. Starting points are in the last row of the table in Section 9.
7. Write the loop of two contexts of Section 3 in the calculus of indications, and see whether re-entry and the monodromy of *Loops of Relations* are the same operation.
8. *Done for loops (*Numbers on Loops*, Propositions 1 and 2; for the quadratic loss Proposition 7: it counts contexts and the spread of the lotteries).* Compute the model of Section 3 on the Liar and on the majority cycle of three: the views in coordinates relative to a reference, the whole obtained by adding coordinates, and the least divergence between the views and any whole. Compare this loss with the log k of Section 7 and with the non-contextual fraction (*Runs, Models and Grounds of a Loop*, Theorem 6). If they differ, say which measure belongs to which pair of views. Do the same with the quadratic measure of Brukner and Zeilinger.
9. *First step done (*What Amplitudes Hold*): the loop of three contexts with unsharp questions.* For the loops of this repository (the Liar, the majority cycles of three and of four alternatives, the loop of two contexts with an adversary), find which models amplitudes can hold: with sharp measurements, with unsharp ones, and with real, complex and quaternionic amplitudes. Compare the largest violation they reach with the loss of test 8.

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
- Belnap, N. D. (1977). A useful four-valued logic. In *Modern Uses of Multiple-Valued Logic*, ed. J. M. Dunn and G. Epstein, Reidel, 5–37. †
- Birkhoff, G. (1940). *Lattice Theory*. American Mathematical Society. [For polarities.] †
- Breuer, T. (1995). The impossibility of accurate state self-measurements. *Philosophy of Science* 62, 197–214. [Abstract.]
- Brukner, Č. (2018). A no-go theorem for observer-independent facts. *Entropy* 20, 350. arXiv:1804.00749. [Abstract and introduction.]
- Brukner, Č. and Zeilinger, A. (1999). Operationally invariant information in quantum measurements. *Physical Review Letters* 83, 3354–3357. arXiv:quant-ph/0005084. And Brukner, Č. and Zeilinger, A. (2009). Information invariance and quantum probabilities. *Foundations of Physics* 39, 677–689. arXiv:0905.0653. [Abstracts and extracts; journal details of the second †.]
- Castro-Ruiz, E., Galley, T. D. and Loveridge, L. (2025). Interpreting quantum reference frame transformations through a simple example. arXiv:2508.09540. [Abstract.]
- Christiano, P., Yudkowsky, E., Herreshoff, M. and Barasz, M. (2013). Definability of truth in probabilistic logic. Manuscript, Machine Intelligence Research Institute. [The institute's summary and a walkthrough.]
- Dalla Chiara, M. L. (1977). Logical self-reference, set theoretical paradoxes and the measurement problem. *Journal of Philosophical Logic* 6, 331–347. [Title, through Breuer.]
- Dieks, D. (2022). Perspectival quantum realism. arXiv:2211.05674. [Extract.]
- Dummett, M. (1963). The philosophical significance of Gödel's theorem. *Ratio* 5, 140–155. [Through later accounts of indefinite extensibility.]
- Dunn, J. M. (1976). Intuitive semantics for first-degree entailments and 'coupled trees'. *Philosophical Studies* 29, 149–168. †
- Fine, K. (2005). Tense and reality. In *Modality and Tense: Philosophical Papers*, Oxford University Press, 261–320. [Through accounts by Lipman and others.]
- van Fraassen, B. C. (1966). Singular terms, truth-value gaps, and free logic. *Journal of Philosophy* 63, 481–495. †
- Giacomini, F., Castro-Ruiz, E. and Brukner, Č. (2019). Quantum mechanics and the covariance of physical laws in quantum reference frames. *Nature Communications* 10, 494. [Through Vanrietvelde and others and Yang; title †.]
- Gour, G., Marvian, I. and Spekkens, R. W. (2009). Measuring the quality of a quantum reference frame: the relative entropy of frameness. *Physical Review A* 80, 012307. arXiv:0901.0943. [Abstract and extracts.]
- Grudka, A., Horodecki, K., Horodecki, M., Horodecki, P., Horodecki, R., Joshi, P., Kłobus, W. and Wójcik, A. (2014). Quantifying contextuality. *Physical Review Letters* 112, 120401. arXiv:1209.3745. [Main text and Appendix B; the appendices on additivity and monotonicity in extracts.]
- Gupta, A. and Belnap, N. (1993). *The Revision Theory of Truth*. MIT Press. [Through the entry "The Revision Theory of Truth", *Stanford Encyclopedia of Philosophy*.]
- Hardy, L. (2001). Quantum theory from five reasonable axioms. arXiv:quant-ph/0101012. [Abstract.]
- Hardy, L. and Wootters, W. K. (2012). Limited holism and real-vector-space quantum theory. *Foundations of Physics* 42, 454–473. arXiv:1005.4870. [Abstract and introduction; journal details †.]
- Janzen, A. Thesis on the inclosure schema and self-negation, University of Amsterdam, ILLC. [Abstract; year not seen.]
- Karvonen, M. (2021). Neither contextuality nor nonlocality admits catalysts. *Physical Review Letters* 127, 160402. arXiv:2102.07637. [Abstract, and the author's slides for the statement on copies; journal details †.]
- Kauffman, L. H. Eigenform; Reflexivity and eigenform (arXiv:1109.1892); Laws of Form: an exploration in mathematics and foundations. [Extracts.]
- Kleinmann, M., Gühne, O., Portillo, J. R., Larsson, J.-Å. and Cabello, A. (2011). Memory cost of quantum contextuality. *New Journal of Physics* 13, 113011. [Abstract and conclusions.]
- Kripke, S. (1975). Outline of a theory of truth. *Journal of Philosophy* 72, 690–716. [Through the same encyclopedia entry.]
- Lawvere, F. W. (1969). Diagonal arguments and Cartesian closed categories. *Lecture Notes in Mathematics* 92, 134–145. [As used in *Loops inside a System*.]
- Lawvere, F. W. (1969b). Adjointness in foundations. *Dialectica* 23, 281–296. †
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
- *Loops of Relations*; *Numbers on Loops*; *More than Loops*; *What Amplitudes Hold*; *Loops inside a System*; *Runs, Models and Grounds of a Loop*; *The Line and the Circle*; *The Switch Between Fixed Point and No Fixed Point*; *Where the Symmetry Goes*; *Covers and Division*; *A Ladder of Lost Properties*; *What Cannot Be Defined from Inside* (working notes, this repository); *Four Levels of Obstruction in Social Choice* (draft, this repository).
