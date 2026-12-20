# Loops inside a System

*Working note. It states the link between contextuality and undecidability as one statement: a loop of contexts has a global section exactly when some system of programs can go around it on its own diagonal. The loops of* Cycles and Twists *and the diagonal of* Walls and Strategy *are then cases of the same theorem, and the levels of* Four Levels of Obstruction *have a counterpart for systems. The theorems are elementary; their core is Cantor's diagonal in Lawvere's form, stated for relations. They are proved here and checked in Lean (`lean/Loops/LoopsInSystems.lean`; Section 9, which joins Gibbard's theorem for three alternatives to the diagonal, in `lean/Loops/WindingToDiagonal.lean`). The readings are marked. It continues* Loops of Relations, *whose notation it uses.*

## 1. What is joined

On one side stands a loop of contexts: variables x₀, …, x_{n−1}, a relation R_i for each consecutive pair, and the monodromy M = R₀ ; R₁ ; … ; R_{n−1}, a relation on the values of x₀. A global section is a point x with x M x (*Loops of Relations*, Proposition 1). In the sheaf-theoretic terms of Abramsky and Brandenburger the loop is contextual when the contexts agree where they overlap and no global section exists.

On the other side stands a diagonal argument: a program is run on itself, something is done to the result, and the conclusion is that some program does not halt, or that some function is not computed by any program. Cantor's theorem, the halting problem and Lemma 2 of *Walls and Strategy* are of this kind.

So far the two shared a form. Here the loop enters the diagonal argument as its monodromy, and each side becomes a statement about the other.

## 2. Systems

A **system** is a set A of programs, which are also the inputs, a set V of values, and an application T: for programs a and a′, T(a, a′) ∈ V is what a returns on a′. The function T(a, ·) is the *row* of a. Programs that need not halt are treated in Section 4; until then every program returns a value on every input.

Let M be a relation on V, to be thought of as the monodromy of a loop. We write M(x) for the set of values that M allows after x.

- A program b **realises** M if T(b, a) ∈ M(T(a, a)) for every program a. On each input a, the program b looks at what a returns on itself and returns a value one turn further around the loop.
- The system is **closed under steps** if for every program a there is a program b with T(b, a′) ∈ M(T(a, a′)) for every input a′: the row of b is one turn further than the row of a, at every input.
- The loop **can be run** if there is a non-empty set S of values in which every value has a successor: for every x in S some y in S with x M y.

A program that realises M does on the diagonal what closure under steps does row by row. Lawvere's hypothesis, that every function from A to V is a row, gives both for every M that contains a function; the definitions ask only for what the argument uses.

## 3. The three theorems

**Theorem 1 (sections are what a system can realise).** If b realises M, then x = T(b, b) satisfies x M x. Conversely, if x M x, the system with one program that returns x realises M. So a loop has a global section exactly when some system realises its monodromy.

*Proof.* Put a = b in the definition: T(b, b) ∈ M(T(b, b)). The converse is immediate. ∎

**Theorem 2 (loops that can be run).** A loop can be run exactly when some non-empty system is closed under steps.

*Proof.* Given S, let the programs be the elements of S, with T(a, a′) = a, and let the step of a be a successor of a in S. Given a non-empty system closed under steps, let S be the set of all values T(a, a′). ∎

The monodromy of a compatible model can be run: the values that the model allows x₀ form such a set S (*Loops of Relations*, Proposition 1(b)). On a finite set of values the converse holds as well. A loop that can be run has a cycle x M x′ M … M x, which is a section of the loop run k times, and the values taken on the k turns form a compatible model. On infinite sets of values "can be run" asks for successors only and is the weaker condition.

**Theorem 3 (without a section the diagonal leaves every system).** Let M have no fixed point. Then in every system, a function d from A to V with d(a) ∈ M(T(a, a)) for all a is not a row. In particular no program realises M.

*Proof.* If d were the row of b, then T(b, b) = d(b) ∈ M(T(b, b)). ∎

Together the theorems give each level of a loop a counterpart for systems.

| The loop | Systems |
|---|---|
| cannot be run (on finite value sets: no compatible model, level 1) | no non-empty system is closed under steps |
| can be run and has no section (on finite value sets: contextual, level 2) | systems closed under steps exist, and in each of them every function that steps the diagonal is a new function, outside the system |
| has a section | some system closed under steps contains a program that steps its own diagonal |

The middle row is the diagonal argument. A contextual loop is one that a system can follow row by row and that no system can follow on its diagonal. Cantor's theorem is the case of the Liar loop on two values, with M(x) the negation of x: the sets of programs are closed under complement, and the complement of the diagonal is no row (`cantor` in the Lean file).

*Reading.* The usual statement of Lawvere's theorem takes an object of values with a map that has no fixed point and concludes that no object enumerates its own functions into it. Theorem 3 is that statement. What Theorems 1 and 2 add is the other two rows and the relation in place of the map. A fixed-point-free map is a loop without section, and the question whether the diagonal comes back into the system is the question whether the loop has a section. *(Interpretation of elementary statements.)*

## 4. Programs that need not halt

Now let T(a, a′) be a value or undefined, and say that b **realises M where the diagonal is defined** if, whenever a halts on itself with x, b halts on a with a value in M(x).

**Theorem 4.** Let M have no fixed point. A program that realises M where the diagonal is defined does not halt on itself. So no program that halts on itself realises M, and none that halts on every input.

*Proof.* If b halted on itself with x, it would halt on itself with a value in M(x), and that value is x. ∎

This is Theorem 1 for the loop with one more value. Read "undefined" as a value ⊥ and extend M by allowing everything after ⊥ and ⊥ only after ⊥. The extended monodromy has the fixed point ⊥, and Theorem 1 says that the value of b on itself is a fixed point. So the third mechanism of *The Switch Between Fixed Point and No Fixed Point*, adding a value that the monodromy fixes, is here what a program does that has no other fixed point to return.

For the partial recursive functions (Mathlib's `Nat.Partrec.Code`) every computable function h is realised: the program that runs its input on itself and applies h to the result (`exists_realiser`). The loops of the drafts then give three familiar facts.

- **The staircase.** A Condorcet cycle on the integers has the monodromy "n steps down", a function without fixed point. For any computable h without fixed point, the program that runs its input on itself and applies h does not halt on itself (`selfDiverges`).
- **No table of the total computable functions.** If a computable U(b, n) listed every total computable function as a row, the system would be closed under "one step up" and would realise it; by Theorem 3 the function U(n, n) + 1 is no row (`no_universal_total`).
- **Halting.** Take as values of a program on an input "halts" and "does not halt", and as loop the Liar on these two values. A procedure that decides halting would give a program that halts on a exactly when a does not halt on itself, and this program would realise the Liar loop. It has no section, so there is no such procedure (`halting_from_liar`).

The second and third are the two loops of *Cycles and Twists* in the same role: the holonomy of infinite order excludes a table of the total functions, the holonomy of order two a decision of halting. Reduction mod 2 carries one to the other as it does for the loops. If φ maps values to values and x M y implies φ(x) M′ φ(y), then a program realising M in a system realises M′ in the system with the values φ(T(a, a′)); so where M′ cannot be realised, neither can M.

*Reading: the recursion theorem.* Kleene's recursion theorem says that for every total computable h there is a program e such that e and h(e) compute the same function. In the present terms the loop has two edges, the function h and the relation "computes the same function as", and the theorem says that every such loop has a section. It is obtained in the way of Theorem 1, with T(a, a′) a program that runs a on a′ and then behaves as the result does, which is defined for all a and a′ (Owings 1973; Yanofsky 2003). The second edge is a relation and not a function, which is where the relational form is needed. *(Cited; the derivation in the present frame is not checked in Lean. Mathlib has the theorem as `Nat.Partrec.Code.fixed_point`.)*

## 5. An edge chosen by an adversary

The diagonal of *Walls and Strategy* has two nodes (*Loops of Relations*, Section 3). A strategist S returns a strategy S(e) ∈ B on every input e; the opponents return opp(e) ∈ C. One edge is the requirement BR, where c BR b means that b is a best reply to c. The other is chosen by the opponents, a function f from B to C inside an allowed relation Al ⊆ B × C. The strategist is **correct** if opp(e) BR S(e) on every input. The opponents **can answer** if for every f inside Al there is an input e with opp(e) = f(S(e)).

**Theorem 5.** Let the opponents be able to answer. If the strategist is correct, then for every f inside Al the loop with the edges f and BR has a section, namely S(e) at the input on which the opponents answer by f. Consequently some strategy b is a universal fixed point: c BR b for every c that Al allows after b. Conversely, a universal fixed point, played on every input, is correct against all opponents inside Al.

*Proof.* At the input e for f, correctness says f(S(e)) BR S(e). If no strategy were a universal fixed point, every b would have an allowed answer r(b) to which it is no best reply, and the loop with the edge r would have no section. ∎

With Al everything, a universal fixed point is a dominant strategy and Theorem 5 is Lemma 2 of *Walls and Strategy* (`dominant_of_correct`). With two players and Al the opponent's best replies it is the rational diagonal: a correct strategist exists exactly where the player has a strict Nash strategy in Canning's sense.

Theorems 1 and 5 have the same core: values that a system produces at one of its points, and that satisfy every context of a loop, are a section of it. The two differ in how the point is produced. In Theorem 1 it is the program b run on itself. In Theorem 5 it is an input that contains both programs, and one edge holds by construction (the opponents compute their answer from the strategist's), the other by specification (the strategist is required to be correct). A loop without section therefore leaves three ways out, and each occurs:

- the point does not exist, because the system cannot realise the loop (the finite table of a game seen by an outside analyst; the total functions);
- a program does not halt there (Theorem 4);
- the specification fails there (the strategist is wrong; a truth predicate is wrong about one sentence).

## 6. How many rows a loop needs

Let a group G act on V, let the action be free, and let the monodromy be the single move x ↦ h·x, as in Proposition 2 of *Loops of Relations*.

**Proposition 6.** Stepping a row k times gives the same row exactly when the order of h divides k. So the smallest non-empty system closed under steps has as many rows as the order of h: two for the Liar, infinitely many for the staircase.

*Proof.* The step of a row r is the row h·r, taken at every input. If h^k·r = r, then h^k fixes a value and is the identity, since the action is free. ∎

The rows r, h·r, h²·r, … are the levels of a hierarchy (read one after another they are a process, and two programs that each run the other one level down both claim the upper one: *Runs, Models and Grounds of a Loop*, Propositions 2 and 9): each is the previous one seen through one more turn of the loop. The hierarchy is the cover of the loop, laid out in the system. It closes after k levels exactly when the loop has a section on the k-fold cover (Proposition 2 there), and never when the holonomy has infinite order. *(The proposition is proved; the direction used is in Lean, `row_orbit`. That hierarchies of truth predicates are of this kind is a reading: there each level speaks about the one below and no level about itself, which is the loop unrolled into a line, where sections exist.)*

## 7. What is needed, and what the statement does not cover

Each assumption of Theorem 1 is needed.

- **Programs as inputs.** If the inputs are not the programs, no input is the program itself, and a system can follow a loop without section at every input. This is closure under steps, and Theorem 2 says exactly which loops allow it.
- **A value on the diagonal.** Without it, Theorem 4 takes the place of Theorem 1.
- **Every input.** If the requirement on b is dropped at the one input b itself, nothing follows: to any system closed under steps a program can be added that goes around the loop on every other input.

The statement has four limits.

- It concerns single loops and their monodromy. Scenarios whose contexts do not form a loop, as in Arrow's theorem, are not covered; whether they reduce to loops is open question 2 of *Loops of Relations*; for surfaces in place of loops see *More than Loops*.
- It is possibilistic. For probabilistic models of a single loop see *Runs, Models and Grounds of a Loop*, Sections 4 and 6: the noncontextual fraction is the largest probability with which a run returns, and a program that draws at random and goes around the loop on its own diagonal answers with at most that probability.
- In Theorem 3 of *Walls and Strategy* the diagonal is the smaller part. That a procedure without a dictator leaves some participant without a dominant strategy is Gibbard's theorem. For three alternatives it is itself a statement about loops, though not about a single one, and Section 9 joins it to the diagonal; Section 9a does the same for game forms with any strategies and three outcomes. For more alternatives it is not derived here.
- It gives the direction from a diagonal argument to a loop for arguments of this form only. That every undecidability result is of this form is not claimed.

## 8. The tests of *The Line and the Circle*

*The Line and the Circle* states the picture behind the question in geometric steps and names four tests that can fail. The present statement bears on them as follows.

- **Test 4, no self-reference.** A majority cycle involves no program that reads itself, and the test asks for a map between the two settings. Theorem 1 is that map. The monodromy of the loop is the relation that a diagonal argument applies to the diagonal, and self-application supplies only the point at which the loop is closed. Every loop goes to the systems that realise it, and every diagonal argument of the form of Theorem 3 goes to the loop of its relation. For single loops and possibilistic models nothing breaks. In one direction the map is cheap: a section is realised by a system with a single program.
- **Test 2, the adversary.** The strategic diagonal is the family of loops with the edges f and BR, one for every function f that the opponents are allowed. A common resting point on the loop is a universal fixed point, and Theorem 5 says that this is the exact condition for a correct strategist. One level up, with the value "does not halt" added, the family always has a common resting point, and where there is no universal fixed point it is the only one: a strategist that is right wherever it halts does not halt on the input on which the opponents answer by a refuting f (the argument of Theorem 4; for unrestricted opponents it is `Diagonal.diagonal_lemma`, which allows a strategist that does not halt). Lotteries over strategies give no further common resting point against arbitrary opponents, and give some against rational opponents in some forms (Section 10).
- **Test 1, the reduction.** Met (Section 11). Reduction mod m is the wrapping of the line around the circle of m places, which carries the slide to the turn. The turn leaves exactly one lottery in place, the uniform one, and the slide none, though windows of N places are moved by as little as 1/N. As m grows the turn becomes the slide and its resting point moves off to infinity.
- **Test 3, beyond single loops.** For the Gibbard–Satterthwaite theorem with three alternatives, what replaces the single loop is a product of loops, one for each voter, whose squares carry no winding (Section 9). Arrow's theorem for three alternatives has the same form in *The Global Form*. For game forms with any strategies the product stays, as a product of the players' loops of rankings over which the form lies, and the squares carry no winding whenever equilibria exist and have one outcome (Section 9a). Beyond three alternatives the rankings no longer form a circle; what takes the place of the winding of one loop there is in *More than Loops*, and the theorems are not derived from it here.

*Reading.* The picture says that a missing fixed point, a fixed point at infinity and a fixed point one level up are one situation seen from three standpoints. For a loop without section the three have counterparts here, and they are the same monodromy in each. Inside a system no program realises the loop (Theorem 3, the missing fixed point). Where programs need not halt, the program that tries does not halt on itself, so its value is never reached (Theorem 4, the fixed point at infinity). And the function that steps the diagonal exists as a row of a larger system, whose own diagonal step is again outside it (Theorem 3 and Proposition 6, one level up, with no last level). *(Interpretation.)*

## 9. The loop behind Gibbard's theorem

Theorem 3 of *Walls and Strategy* has two halves: without a dictator some participant has no dominant strategy (Gibbard), and without a dominant strategy no strategist is correct (the diagonal). The second half is Theorem 5. For three alternatives the first half is a statement about loops as well. It is proved in *The Global Form*, Section 7, as a statement about windings; here it is placed in the present frame and joined to Theorem 5.

**One voter's loop.** Let the alternatives be a, b, c, placed on a triangle a → b → c → a, and let one voter's ranking go once around the hexagon abc → bac → bca → cba → cab → acb → abc while the others' reports stay fixed. The variables are the outcomes at the six rankings. Each step swaps two neighbours in the ranking, raising y over x, and its context allows the outcome to stay or to change from x to y. This is what strategy-proofness for this voter asks at this step (the swap lemma of *The Global Form*).

**Proposition 7.** (a) The loop has exactly seven global sections: for each non-empty set O of alternatives, the voter's best alternative in O. (b) Unrolled along the triangle, six of them return to where they started, and one, with O all three alternatives, returns three steps higher. So the winding is 0 or 1, and it is 1 exactly when the outcome is the voter's top at every ranking. (c) If the contexts allow a change within the swapped pair in either direction, there are 18 sections, with windings from −2 to 1. *(Computed, `scripts/strategy/voter_loop_sections.py`; (b) is Lemma 6 of* The Global Form *and is checked in Lean, `lean/Symmetry/GlobalFormSP.lean`.)*

The section with winding 1 is a staircase. Lifted to the integers it climbs three steps in one turn and has no section there, as a Condorcet cycle on the integers; on the triangle, where three steps return, it closes. This is reduction mod 3 in the table of *Loops of Relations*.

**Many voters: loops and squares.** With n voters the profiles are a product of n hexagons, and the contexts are the single steps of single voters. This is not one loop. There are n loops, and between the steps of any two voters there are squares. For a strategy-proof rule the outcome has no winding around any square, so the winding around a closed path of profiles depends only on how often each voter goes around: every voter i has a whole number d_i, the same at every report of the others. Unanimity fixes the winding along the path on which all voters go around together, and gives d₁ + … + d_n = 1. By Proposition 7 each d_i is 0 or 1. So one voter has winding 1, the outcome is that voter's top everywhere, and the others have winding 0 (*The Global Form*, Lemmas 5 and 6 and Proposition 3; checked in Lean for any finite set of voters).

In the terms of *Four Levels*: the sections exist and each privileges one voter, since a whole number 1 cannot be divided among n voters. If the voters are to be treated alike, n·d = 1 has no solution in whole numbers and there is no section. It has the solution d = 1/n in real numbers, which is the lottery that lets a randomly drawn voter decide. The holonomy takes values in the integers, as for the Condorcet staircase, and the exits are the same.

**Where the adversary enters.** The squares carry no winding because the swap lemma holds for voter i before and after the other voter's step, that is, because the voter's report is a best reply whatever the others report. So the universal fixed point of Theorem 5 makes the windings one class. It is enough for this and not needed (Section 9a). For a rule that is not strategy-proof they are not: under Borda's rule and under plurality a voter's winding is 0 at some reports of the others and 1 at others, and some squares have winding *(computed, same script)*.

**Theorem 8 (from the winding to the diagonal).** Let the voters report rankings of three alternatives, and let the rule take all three as outcomes. If no voter can produce every outcome whatever the others report, then some voter with some ranking has no dominant report, and so no strategist for that voter is correct against opponents who can answer its report by any function.

*Proof.* Suppose every voter with every ranking had a dominant report. The rule composed with these reports is strategy-proof. It is unanimous: start from reports that give the outcome x and let the voters, one after another, change to their dominant reports for a ranking with x on top; each change gives that voter an outcome at least as good as x, so the outcome stays x. By the windings one voter's top is the outcome of the composed rule at every profile. That voter's dominant report for a ranking with x on top then produces x whatever the others report: if some reports of the others gave y, moving the others to their dominant reports for a ranking with y on top would keep y, and the composed rule gives x there. The last step is Theorem 5. ∎

*(Checked in Lean, `lean/Loops/WindingToDiagonal.lean`: `gibbard3` and `no_correct_strategist`, with `stay` for the step used twice. The proof uses `GlobalFormSP.gs` and `LoopsInSystems.dominant_of_correct` and not Arrow's theorem. For any finite set of at least three outcomes, with rankings of the outcomes as reports: `lean/Loops/WindingToDiagonalMany.lean`, `gibbard`, `no_correct_strategist`, from `GibbardMany.gs`, which reduces to the degree on triples.)*

So for these procedures both halves of the dichotomy are statements about loops, and they meet in one notion. A dominant strategy is the universal fixed point of the strategist's loop, and it is what gives every voter a whole-number winding that does not depend on the others. Without a dictator the windings cannot all exist, some strategist's loop has no universal fixed point, and the strategist does not halt or is wrong. *(The theorem is proved. That the two halves are "of the same kind" is a reading: one is a loop with holonomy in the integers, the other a loop with an edge chosen by an adversary, and the theorem joins them without making them one loop.)*

The limits are those of the winding. With more than three alternatives *The Global Form* reduces the Gibbard–Satterthwaite theorem to triples by the usual steps, which are not in this frame. Strategy sets other than rankings are in Section 9a. For rankings with ties the first half is Gibbard's theorem by way of Arrow's (`lean/Strategy/Gibbard73.lean`, `lean/Strategy/Dichotomy.lean`).

## 9a. Game forms in general

*(Proved here; checked in Lean, `lean/Loops/GameForms.lean`, where said, and for any finite set of at least three outcomes in `lean/Loops/WindingToDiagonalMany.lean`, `gibbard_forms`, `nash`, `reaches`, where the step from equilibria with one outcome to strategy-proofness is a single change of ranking, the deviator's gain lifted to the top, in place of the walk around the hexagon; computed in `scripts/strategy/game_form_windings.py`. Theorem 8b follows from two known theorems, Maskin's on what equilibria implement and Muller and Satterthwaite's on monotone rules; what is added is the proof by windings for three outcomes and the place in this frame.)*

Section 9 took the rankings as strategies. Let now every player have any set of strategies, and let the form give every profile of strategies one of three outcomes, each of which occurs.

**The loops are loops of rankings, not of strategies.** A set of strategies has no steps, and a form alone puts no condition on how the outcome changes when a strategy does. The steps come from the rankings. Each player's ranking goes around the hexagon, and the profiles of rankings are the product of loops of Section 9. The form lies over this product: over each profile of rankings lie the profiles of strategies that are in equilibrium there, in whatever sense is asked, like the sheets over a point. *(A way of putting it.)*

**A winding in the form itself.** Fix the strategies of the others. Player i can then reach a set O of outcomes, and its best outcome, as its ranking goes around, is the section "best in O" of Proposition 7. So the winding of player i at these strategies is 1 when i can reach every outcome there, and 0 otherwise. This needs no assumption on the form. In general it depends on the others' strategies, and it can be 1 for several players at once: in a table for two players in which every row and every column contains all outcomes, both have winding 1 everywhere. *(From Proposition 7; computed for the forms named below.)*

**Theorem 8a.** Theorem 8 holds for any sets of strategies. If every player with every ranking has a dominant strategy, one player has for every outcome a strategy that produces it whatever the others do.

*Proof.* That of Theorem 8, step by step. The form composed with the dominant strategies is a rule on rankings, strategy-proof and unanimous, and no step uses what the strategies are. ∎ *(Lean, `gibbard3`.)*

So for dominant strategies nothing has to replace the product of loops. The dominant strategies carry each player's loop of rankings into that player's strategies, and the product goes with them.

**What makes the squares flat.** Section 9 names one reason: a report is a best reply whatever the others report. Less is enough. Call a profile of strategies an *equilibrium* at given rankings if no player gains by changing its own strategy.

**Theorem 8b.** Let every profile of rankings have an equilibrium, and let all equilibria of a profile have one outcome. Then:

(a) a step of one player's ranking that raises y over x keeps the outcome or changes it from x to y;

(b) the outcome is one player's top at every profile;

(c) that player can reach every outcome against all strategies of the others, and with two players has for every outcome a strategy that forces it.

*Proof.* (a) An equilibrium stays one when no outcome rises above its outcome in anyone's ranking. If the outcome z before the step is not x, nothing rises above z, so the equilibrium stays and the outcome after the step is z. If the outcome w after the step is not y, the same holds for the step back, and again z = w. What is left is z = x and w = y. (b) By (a) the outcome, as a function of the rankings, obeys the swap lemma. Walking the permitted moves around one player's loop is then strategy-proof, by Proposition 7 (a). It is unanimous, since a profile with the outcome x is an equilibrium when x is everyone's top. Section 9 applies. (c) Fix the others' strategies and an outcome x. Let the player of (b) have x on top and play a best reply, with outcome y, and let everyone else have y on top. This is an equilibrium, so y is that player's top, which is x. With two players let the other have x last. At an equilibrium the outcome is x, and the other, who would take anything else, can reach nothing else; so the strategy played there forces x. ∎ *(Lean: `nash_mono`, `swap_of_nash`, `loopSP`, `nash3`, `reaches`, `forces_two`.)*

In the terms above, the player of (b) is one whose winding in the form is 1 everywhere. With three players "forces" fails. Let the first name an outcome, and let the other two, if both say so, turn it one place further on the triangle. Every equilibrium gives the first player's top, and the first player forces nothing. *(Computed.)*

So the first half of the dichotomy has three exits. For a form with three outcomes, either some rankings have no equilibrium, or some have equilibria with different outcomes, or one player's top is the outcome everywhere. These are the three cases of a loop: no section, several sections among which nothing chooses, or one that privileges a participant. *(The first sentence is Theorem 8b; the second is a reading.)*

*Computed.* Of the 18 150 tables for two players with three strategies each and all three outcomes, 5 214 have an equilibrium at all rankings. Twelve of these have one outcome at all rankings. They are the twelve in which one player's strategies are the three outcomes, and the same twelve are the forms with dominant strategies throughout. For tables of two by three the numbers are 540, 258 and 6. For three players with two strategies each there are 2 592 forms with equilibria everywhere and none with one outcome.

**Sets of outcomes.** Where equilibria exist and their outcomes differ, (a) holds for the set of outcomes: across a step that raises y over x the set can lose x and can gain y, and nothing else changes. Each outcome then enters and leaves by a rule of its own, and no whole number is attached to the sets here. *(Proved as (a); computed for the forms above.)*

**What does not make them flat: looking ahead.** Let the first player strike one of three outcomes and the second choose between the other two. Both know the rankings, and the first foresees the second's choice. The outcome is unique at all rankings: it is the first player's best among all outcomes but the second's last. No player's top is the outcome everywhere. Each player has winding 0 at every ranking of the other, both together have winding 1, and 6 of the 36 squares carry it. The steps against (a) are the second player's: exchanging its last two alternatives changes what the first can get. *(Computed.)*

So what flattens the squares is not that a reply is best against everything, and not that play is rational. It is that an equilibrium stays in place when rankings change below its outcome. A table read as one move has this. A table solved from its last stage backwards does not: a change below the outcome changes what the earlier player expects. This is the difference between a table and stages of *Runs, Models and Grounds of a Loop*, Theorem 3, seen in the windings. *(A reading of Theorem 8b (a) and the computation.)* In the literature the first is the monotonicity of what equilibria in one move implement (Maskin 1999 †), and the second is the known fact that equilibria over stages implement rules that are not monotone (Moore and Repullo 1988 †).

**The diagonal.** The second half of the dichotomy, Theorem 5, concerns dominant strategies, and it joins Theorem 8a as it joins Theorem 8. Theorem 8b has no second half of this kind here. A strategist who replies to what the others do is one side of an equilibrium, and what such a strategist can be right about is the subject of Sections 10 and 10a.

**More than three outcomes.** For dominant strategies the steps of Theorem 8 that concern the form, unanimity and forcing, do not depend on the number of outcomes, and the rule on rankings is dictatorial by the reduction to triples of *The Global Form*, Section 7. For equilibria (a) holds as it stands, and a rule that obeys it and takes three or more outcomes is dictatorial by the theorem of Muller and Satterthwaite (1977). Neither is a winding of its own, since the rankings form a sphere there (*More than Loops*, Section 7). *(The first by the steps named; the second cited.)*

## 10. Strategists who randomise

The second test of *The Line and the Circle* asks for the condition under which the family of loops of Theorem 5 has a common resting point one level up. For aggregation the level up is the lottery. So let the strategist return a lottery β over its strategies. The opponents read its program, so they know β and not the draw. A lottery is a best reply to c exactly when every strategy in its support is one, since its expected utility is an average over the support.

**Theorem 9.** If the answers allowed to the opponents do not depend on β, a lottery is a universal fixed point exactly when every strategy in its support is one. So a universal fixed point exists among lotteries exactly when one exists among strategies. With opponents unrestricted this is Lemma 2 of *Walls and Strategy* for strategists who randomise: without a dominant strategy none is correct. *(Proved; checked in Lean, `mixed_universal_iff`, with a lottery given by its support and "best reply" meaning that every strategy in the support is one; with lotteries as weights and expected utilities in `lean/Strategy/LotteryLists.lean`, `lottery_best`, `universal_iff`, `universal_exists`.)*

So against opponents who can answer anything, lotteries give the family no common resting point that the loop did not have. This differs from aggregation, where the lottery is fixed by a monodromy that had no fixed point. There the lottery is a new value of the rule. Here it is a new value of one participant, and the others answer it.

A lottery can help only where the allowed answers depend on it. That is the case for rational opponents. Let there be two players, and let the opponent have utilities for lotteries over outcomes and answer β with a best reply. Then β is a universal fixed point exactly when, at every pure best reply c of the opponent to β, every strategy in the support of β gives the strategist its best outcome in column c.

**Proposition 10.** (a) Let the strategist choose the row and the opponent the column of

| | c₁ | c₂ | c₃ |
|---|---|---|---|
| T | z | y | y |
| M | y | y | x |
| B | y | y | y |

The strategist has no strategy that is a best reply to every best reply to it at exactly four of the 36 pairs of strict preferences, those at which y is the opponent's best and the strategist's worst outcome. At these, every lottery that gives positive probability to T and to M is a universal fixed point, whether or not it gives some to B, and whatever the opponent's utilities: against it the column c₂ gives y for certain and the other columns do not, so c₂ is the opponent's only best reply, and in c₂ every row gives y. So this form has a rational diagonal for the row player against strategists that do not randomise, and none against strategists that do. *(Proved by the argument given; the four pairs and the argument are checked exactly, `scripts/strategy/mixed_strategists.py`, Part 1; in Lean, `prop10a` and `prop10a_lottery` in `lean/Strategy/LotteryLists.lean`.)*

(b) Among all forms of size 2 × 2, 2 × 3 and 3 × 2 with exactly three outcomes, every form with a rational diagonal for the row player keeps it against lotteries at some preferences and utilities; in 126 of the 426 such forms of size 2 × 3 a lottery is a universal fixed point at some preferences where no strategy is. In a sample of 227 forms of size 3 × 3 with a rational diagonal, four lose it against lotteries at all utilities tried. *(Computed, Part 2 of the script, with three utilities for the opponent's middle outcome.)*

In (a) the lottery works by steering. A pure T is answered by c₃ and a pure M by c₁, each to the strategist's cost; the mixture makes the opponent prefer the column in which it can impose y, and there the strategist has nothing to choose. The strategist is correct and receives its worst outcome. In the form of (a), y is a common veto: either player can impose it. Among the four forms of the sample there are some in which only the opponent can.

For the test this gives: against arbitrary opponents the common resting point exists one level up exactly when it exists on the loop (Theorem 9). Against rational opponents the level of lotteries has resting points of its own in some forms, and in most forms examined the diagonal remains. Section 10a gives an exact criterion that separates the two, and Section 10b takes up two opponents who answer each other. This is a first answer to open problem 2 of *Walls and Strategy*.

*Relation to Canning (1992).* Canning works with pure strategies and remarks, where he defines his algorithms, that allowing mixed strategies with rational weights "does not change the results and complicates the analysis without adding any additional insights". In form this is so, and it agrees with the above: his Theorem 3 gives dominant strategies and his Theorem 5 strict Nash strategies, and both criteria read the same for lotteries. Theorem 9 is his Theorem 3 in that reading, since a lottery is dominant only if the strategies in its support are. What the remark leaves out is that the second criterion is met by more games once lotteries count as strategies: the form of Proposition 10 (a) has no strict Nash strategy among the row player's pure strategies and has one among its lotteries. So with rational opponents the class of solvable games grows under randomisation, and with arbitrary opponents it does not. *(The quotation is from Section 2 of the paper; the example was not found there or elsewhere.)*

## 10a. Which forms keep the rational diagonal

*(Theorem 1 and Propositions 2 and 3 are proved and checked in Lean, `lean/Strategy/LotteryLists.lean`; the minimality in Proposition 3 and the uniqueness are computed, `scripts/strategy/lottery_lists.py`. The propositions of this section are numbered by themselves.)*

Section 10 left open which forms keep the rational diagonal against lotteries, and suggested that those which lose it are the ones in which the opponent can impose an outcome. There is an exact criterion, and the suggestion is wrong.

Let the strategist choose the row and have the strict preference P, and let the opponent have the strict preference Q and any utility that fits it. Call a lottery *right* if it is a best reply to every best reply of the opponent to it. A *steering list* for y is a list of rows b₁, b₂, … with these properties:

- in every column, the first entry of the list that differs from y is worse than y for the opponent, or all entries are y;
- the second case occurs, and wherever it does, y is the strategist's best outcome in the column.

**Theorem 1.** At given P and Q, some lottery is right for every utility of the opponent that fits Q exactly when there is a steering list. One utility decides: if none is right for every utility, none is right at v(o) = Mʳ, where M is larger than the number of rows and r is the rank of o in Q.

*Proof.* *A list gives a lottery.* Give b₁ nearly all the weight, b₂ nearly all of the rest, and so on. In a column that is not all y, the rows before the first different entry give y, that entry is worse for the opponent, and what follows has too little weight to make up for it. So the opponent's mean there is below v(y), and it is v(y) in the columns that are all y. These are the best replies, and in them y is the strategist's best outcome. *A lottery gives a list.* Let β be right at the utility named. In a best reply every row of the support gives the strategist's best outcome of the column, so all give the same one, y, and the opponent's best mean is v(y). Order the support by falling weight. Suppose that in some column the first entry different from y is better for the opponent. It gains its weight times at least (M − 1)v(y), and the later rows, fewer than M − 1 of them and none heavier, lose less than that. So the mean would exceed v(y). Where all entries are y, the column is a best reply, and y is the strategist's best there. ∎

A list of one row is a pure strategy that is right. The later rows are threats carried out rarely: each closes columns in which the strategist would otherwise be wrong. Whether there is a list is decided by adding rows as long as any can be added, so the criterion is easy to check. A form keeps the rational diagonal against lotteries, at some preferences and utilities, exactly when at some pair of orders there is no steering list.

**Proposition 2.** A form that is not tight keeps the rational diagonal against lotteries.

*Proof.* Let S be a set of outcomes such that the strategist cannot keep the outcome in S and the opponent cannot keep it out. Let the strategist prefer all of S to all the rest, and let the opponent have the reverse order. Take a steering list for y. The entries of b₁ are y or worse for the opponent, so y or better for the strategist. In a column where the list is all y, every entry is y or worse for the strategist. If y is in S, then b₁ keeps the outcome in S. If not, that column keeps it out. ∎

So lotteries can remove the diagonal only on tight forms, as for pure strategies (*Walls and Strategy*, Section 3).

**Proposition 3 (strike out, then choose).** The opponent strikes out one of three outcomes, and the strategist has four ways to choose between the other two:

| | a struck out | c struck out | b struck out | |
|---|---|---|---|---|
| | b | b | c | chooses by the ranking bca |
| | c | a | c | by the ranking cab |
| | b | a | a | by the ranking abc |
| | c | b | a | c over b, b over a, a over c |

The opponent can impose no outcome, and the strategist can impose none. There is a rational diagonal for the strategist: without a lottery no strategy is right when the opponent has one of the orders abc, bca, cab and the strategist the reverse. With lotteries, some lottery is right at every pair of strict preferences and every utility. With three outcomes this is the smallest such form: there is none with fewer rows, whatever the number of columns, none with fewer columns, whatever the number of rows, and up to renaming it is the only one of its size.

*Proof.* If the strategist has one of the orders abc, bca, cab, the row of this order is right in every column. The form is unchanged by the rotation a → b → c → a with its rows and columns, so let the strategist have the order acb. The row of abc is then wrong only in the first column, the row of cab only in the third, and the last row only in the second. If the opponent prefers a to b, it answers the row of abc elsewhere than in the first column. If it prefers a to c, it answers the row of cab in the second column. If its order is cba, it answers the last row in the first column. There remains bca, the reverse of acb. There the list is the row of cab and then the last row, with y = c. In the first column both give c, which is the strategist's best there. In the second the first entry is a, the opponent's worst. In the third the entries are c and a. ∎ *(That no single row is right at this pair is checked in Lean for this pair; the statement on size is computed.)*

In the last case the lottery works as follows. The strategist chooses by the ranking cab, and rarely by the cycle. Against the ranking alone the opponent could strike out b, get c, and leave the strategist wrong, since a was to be had. The rare a makes this a little worse for the opponent than striking out a, where it gets c for certain. So it strikes out a, and there c is right.

With all eight ways to choose, the strategist has a dominant strategy at every order. With the three rankings of the Condorcet electorate alone there is a diagonal that lotteries do not remove. The cyclic choice is of no use by itself at the pairs named and is what makes the threat possible.

**What this says.** The example of Section 10 steers the opponent to an outcome that either player can impose. That is not needed: what is needed is a column in which the list is constant, and not a column that is constant. Preferences in plain opposition are the hardest case, both in Proposition 2 and in Proposition 3. *(Reading.)* A condition on the form alone, which does not go through the pairs of orders, is not known, as for pure strategies with six or more outcomes.

## 10b. Two opponents who answer each other

*(Propositions 4 to 6 are proved here and checked in Lean, `lean/Strategy/TwoOpponents.lean`, for all utilities without ties; Proposition 4 (a) in `lean/Strategy/LotteryLists.lean`. The counts are computed, `scripts/strategy/several_opponents.py`, for forms with two rows, two opponents with two actions each and three outcomes, at the utilities 9, 3, 1. The numbering continues that of Section 10a.)*

With one opponent an answer to a lottery is a best reply. With two, each of whom chooses an action of its own, an answer has to hold between them as well: call a pair of actions an *answer* to β if neither opponent gains by changing alone, ties included. A lottery is *right* if there is an answer and, at every answer, every row of its support gives the strategist its best outcome. Lotteries of the opponents are left out.

**Proposition 4.** (a) Let the two opponents have the same utility. Every answer of one opponent who chooses both actions is an answer of the two. So a lottery that is right against the two is right against the one. *(Lean, `best_is_answer`.)*
(b) Let a list of rows be given, and let each opponent compare two pairs of actions by the first row of the list in which the outcomes differ. If this game has an answer, and at every answer every row of the list gives the strategist its best outcome, then the lotteries on the list whose weights fall fast enough are right, whatever the utilities. For one opponent this is the steering list of Theorem 1. *(Lean, `prop4b`, with `falling` for the weights.)*

*Proof.* (a) What is best among all pairs is best among those that differ in one action. (b) Let each row weigh more, measured in the least difference of utilities, than all later rows together in the largest. Then each opponent's mean utilities at two pairs of actions compare as the first difference along the list does, and they are equal where there is none. So the answers to the lottery are the answers of the game of lists. ∎

The converse of (a) fails, and so does that of (b), which for one opponent is the second half of Theorem 1.

**Proposition 5 (a lottery that must not be lopsided).** Let the first opponent choose L or R and the second l or r, and let the outcomes be

| | Ll | Lr | Rl | Rr |
|---|---|---|---|---|
| T | c | b | a | b |
| B | b | c | c | b |

Let the strategist have the order a, c, b and both opponents the order a, b, c, with any utility u. Write p for the weight of T. The lottery is right exactly when

(u(b) − u(c)) / (u(a) + u(b) − 2u(c)) < p < (u(b) − u(c)) / (u(a) − u(c)),

which at the utilities 9, 3, 1 is 1/5 < p < 1/4. Neither row is right, and no list is. Against one opponent who chooses both actions T is right, and so is every lottery below the upper bound that gives T some weight. *(Lean, `prop5`, `prop5_rows`, `prop5_lists`, `prop5_one`; the computation gives the same at 9, 3, 1.)*

*Proof.* Rr gives b for certain. Rl gives a with probability p and c otherwise, which is better than b from the upper bound on. Ll gives c with probability p and b otherwise, and the first opponent gains by moving from it to Rl exactly above the lower bound. Lr is worse than Rr. So between the bounds Rr is the only answer, and there both rows give b. At and below the lower bound Ll is an answer, where the strategist prefers T, and both rows are in the support, or B alone. From the upper bound on Rl is an answer, where the strategist prefers T, and B is in the support; at p = 1 the pair Lr is an answer as well, by a tie, and there the strategist prefers B. ∎

What the lottery does here is new. Against B alone the opponents can be stuck at Ll: both would be better off at Rr, and neither gets there alone. That is an answer at which B is wrong. A little of T makes the first opponent leave Ll for the chance of a, and the second then follows to Rr. Too much of T, and the first opponent stays at Rl for that chance. So the lottery removes a failure of the opponents to agree, and it has to be dosed. With one opponent the weights that are right, if there are any, include all sufficiently lopsided ones on some list, and the order of the utilities is enough to find them (Theorem 1). Here they lie between two bounds that move with the utilities: at 9, 8, 1 the bounds are 7/15 and 7/8, so no weight serves both.

**Proposition 6 (opponents with different aims can make it easier).** In the form

| | Ll | Lr | Rl | Rr |
|---|---|---|---|---|
| T | a | b | a | c |
| B | a | a | c | a |

let the strategist have the order a, c, b, the first opponent b, c, a and the second c, a, b. Against the two, T is right. Against either of them choosing both actions no lottery is right. *(Lean, `prop6`.)*

*Proof.* Under T the first opponent would go to Lr for b, and from there the second moves to Ll. The second would go to Rr for c, and from there the first moves to Lr. The only answer is Ll, with a. One opponent alone answers T with Lr or with Rr, where B gives a. It answers B with Rl, where T gives a, and a lottery with both rows is wrong wherever the rows differ, which they do at every pair but Ll; and Ll, which gives a for certain, is never best for one opponent alone, since Rl or Rr is better for the second and Lr or Rl for the first. ∎

| Over all 5796 forms and all preferences | cases | |
|---|---|---|
| one preference for both: a right lottery against one who chooses both | 171,768 of 208,656 | |
| the same against the two | 164,688 | never where the one has none |
| a right lottery against the two | 975,504 of 1,251,936 | |
| of these without a list | 1,248 | a list without a right lottery: none |
| different preferences: right against the two, against neither alone | 3,024 of 1,043,280 | |
| a single row to which there is no answer | 29,592 of 417,312 | |

*(Computed.)*

**For the test.** With one rational opponent the condition for a common resting lottery was a list, which depends on the two orders alone. With two the list is still enough and no longer needed. What is missing is an exact condition: at given utilities the question is decided by finitely many linear conditions on the weights, as the script does it, and we have no description that does without the utilities. Two things enter that one opponent does not have: answers that are no best choice of the opponents taken together, which make it harder (Proposition 4 (a)), and opponents who hold each other in check, which make it easier (Proposition 6). The setting is that of a leader who commits to a lottery and followers who play a pure equilibrium of the game that it leaves, taken at its worst for the leader; finding the leader's best lottery there is hard already with two followers (Coniglio, Gatti and Marchesi 2020†). *(The comparison is with the abstract of that paper; "right at every answer" is not its criterion.)*

**What is not covered.** Lotteries of the opponents, which are needed where a row has no answer in the sense used here, and which would ask for utilities of the strategist as well. More than two rows or two opponents. Answers without ties.

## 11. The reduction in the picture

The first test of *The Line and the Circle* asks what reduction mod 2 is in its Step 5, where a slide is a limit of turns, or whether it is nothing there. It is the wrapping of the line around a circle, and the picture's three standpoints appear along it with exact counterparts.

Take the line of whole numbers with the **slide** x ↦ x + 1, and for every m ≥ 2 the circle of m places with the **turn** by one place. The wrapping x ↦ x mod m carries the slide to the turn. These are the holonomies of *Loops of Relations*: the Condorcet staircase with unit steps is the slide; the Liar is the turn for m = 2; the staircase of the dictator in Section 9 is the turn for m = 3, on the triangle of outcomes; a Condorcet m-cycle on m equally spaced places is the turn for m.

**Proposition 11.** (a) Wrapping carries sections to sections and a program that realises the slide to one that realises the turn (Section 4). The turn has order m and the slide infinite order, so the rows needed are m and infinitely many (Proposition 6). (b) On the circle of m places exactly one lottery is left in place by the turn, the uniform one. (c) On the line no lottery is left in place by the slide. The uniform lottery on a window of N consecutive places is moved at two places only, by 1/N at each. So lotteries that the slide moves as little as one likes exist, and none that it leaves in place. *(Proved; (b) and (c) checked in Lean, `invariant_circle`, `no_invariant_lottery_line`, `window_moved`; (a) is `realises_map` and `row_orbit`.)*

*Proof of (b) and (c).* A weighting that the step leaves in place gives neighbouring places the same weight, so it is constant. On m places the constant is 1/m. On the line constant weights add up to nothing or to no finite number. The window and its image differ at the place that leaves and the place that enters. ∎

In the plane the m places lie at unit distance on a circle of circumference m, and the turn is a rotation about its centre, which is at distance m/2π from every place. The centre is the uniform lottery of (b), the average of the places: a resting point that is not on the loop. As m grows, the circle near any place becomes a line and the turn a slide, and the centre moves off without bound. Reduction mod m is the way back, the line rolled onto the circle of circumference m. *(Standard geometry; the identification is a reading.)*

So the test is met, and the reduction is something in the picture. In the coordinate of Step 5, in which the sphere without its poles is a cylinder, the turn and the flow are both slides, and the turn is the slide in the direction that closes. Reduction mod m says after how many steps it closes. The three standpoints are then three places on one scale:

| | Resting point on the loop | Resting point among lotteries |
|---|---|---|
| Turn of order m (the Liar for m = 2, the dictator's staircase for m = 3) | none | exactly one, the uniform lottery, at distance m/2π |
| Slide (the Condorcet staircase on the line) | none | none; the windows approach one as 1/N |

A missing fixed point on the loop is a fixed point one level up for every finite m, and for the slide it is at infinity: there it can be approached and is not attained. *The Line and the Circle* notes that the notes close a line by wrapping and the picture by adding one point. Both occur here. Wrapping gives the turn of order m, and the one point added to the line is where the centres go as m grows. (What lies there is a set of lotteries that add up over finitely many pieces only; *Where the Fixed Point Goes*, Section 5b.) *(Interpretation, resting on the proposition.)*

## 12. Relation to the literature

Lawvere (1969) gave the diagonal argument in the form of a fixed-point theorem, and Yanofsky (2003) collected its instances, among them Cantor's theorem, the halting problem and the recursion theorem. Theorem 3 with M a function is their statement. Abramsky and Zvesper (2015) gave a relational form of Lawvere's argument for the paradox of Brandenburger and Keisler, in which a relation of belief between two players takes the place of the application; this is the nearest precedent for a diagonal with a relation and with more than one participant. Abramsky, Barbosa, Kishida, Lal and Mansfield (2015) showed that Liar cycles are contextual models and that a class of contextuality arguments has a cohomological origin. The strategic case is Canning (1992). The winding of Section 9 is in substance Baryshnikov's homological proof of Arrow's theorem carried to strategy-proof rules, as Baryshnikov and Root do by another route (*The Global Form*, Section 11, for the sources); joining it to the diagonal was not found. No statement was found that takes the monodromy of a loop of contexts as the relation of a diagonal argument, or that sorts systems by the levels of the loop as in Section 3; a recent note treats diagonal arguments and failures of gluing as addressing different structures (Ghose 2025). The search was not exhaustive.

## References

† cited from memory, not looked up.

- Abramsky, S., Barbosa, R. S., Kishida, K., Lal, R. and Mansfield, S. (2015). Contextuality, cohomology and paradox. *24th EACSL Annual Conference on Computer Science Logic*, LIPIcs 41, 211–228. arXiv:1502.03097.
- Abramsky, S. and Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics* 13, 113036.
- Abramsky, S. and Zvesper, J. (2015). From Lawvere to Brandenburger–Keisler: interactive forms of diagonalization and self-reference. *Journal of Computer and System Sciences* 81, 799–812. arXiv:1006.0992.
- Canning, D. (1992). Rationality, computability, and Nash equilibrium. *Econometrica* 60, 877–888.
- Coniglio, S., Gatti, N. and Marchesi, A. (2020). Computing a pessimistic Stackelberg equilibrium with multiple followers: the mixed-pure case. *Algorithmica* 82, 1189–1238. †
- Ghose, P. (2025). The quantum Rashomon effect as a failure of gluing. arXiv:2512.23325.
- Lawvere, F. W. (1969). Diagonal arguments and Cartesian closed categories. *Lecture Notes in Mathematics* 92, 134–145.
- Maskin, E. (1999). Nash equilibrium and welfare optimality. *Review of Economic Studies* 66, 23–38. †
- Moore, J. and Repullo, R. (1988). Subgame perfect implementation. *Econometrica* 56, 1191–1220. †
- Muller, E. and Satterthwaite, M. A. (1977). The equivalence of strong positive association and strategy-proofness. *Journal of Economic Theory* 14, 412–418.
- Owings, J. C. (1973). Diagonalization and the recursion theorem. *Notre Dame Journal of Formal Logic* 14, 95–99.
- Yanofsky, N. S. (2003). A universal approach to self-referential paradoxes, incompleteness and fixed points. *Bulletin of Symbolic Logic* 9, 362–386.
- *Loops of Relations*; *The Switch Between Fixed Point and No Fixed Point*; *The Global Form: Arrow's Theorem as a Degree*; *The Line and the Circle* (working notes, this repository); *Cycles and Twists*; *Walls and Strategy*; *Four Levels of Obstruction in Social Choice* (drafts, this repository).
