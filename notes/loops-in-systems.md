# Loops inside a System

*Working note. It states the link between contextuality and undecidability as one statement: a loop of contexts has a global section exactly when some system of programs can go around it on its own diagonal. The loops of* Cycles and Twists *and the diagonal of* Walls and Strategy *are then cases of the same theorem, and the levels of* Four Levels of Obstruction *have a counterpart for systems. The theorems are elementary; their core is Cantor's diagonal in Lawvere's form, stated for relations. They are proved here and checked in Lean (`lean/LoopsInSystems.lean`). The readings are marked. It continues* Loops of Relations, *whose notation it uses.*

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

The rows r, h·r, h²·r, … are the levels of a hierarchy: each is the previous one seen through one more turn of the loop. The hierarchy is the cover of the loop, laid out in the system. It closes after k levels exactly when the loop has a section on the k-fold cover (Proposition 2 there), and never when the holonomy has infinite order. *(The proposition is proved; the direction used is in Lean, `row_orbit`. That hierarchies of truth predicates are of this kind is a reading: there each level speaks about the one below and no level about itself, which is the loop unrolled into a line, where sections exist.)*

## 7. What is needed, and what the statement does not cover

Each assumption of Theorem 1 is needed.

- **Programs as inputs.** If the inputs are not the programs, no input is the program itself, and a system can follow a loop without section at every input. This is closure under steps, and Theorem 2 says exactly which loops allow it.
- **A value on the diagonal.** Without it, Theorem 4 takes the place of Theorem 1.
- **Every input.** If the requirement on b is dropped at the one input b itself, nothing follows: to any system closed under steps a program can be added that goes around the loop on every other input.

The statement has four limits.

- It concerns single loops and their monodromy. Scenarios whose contexts do not form a loop, as in Arrow's theorem, are not covered; whether they reduce to loops is open question 2 of *Loops of Relations*.
- It is possibilistic. For probabilistic models nothing is said.
- In Theorem 3 of *Walls and Strategy* the diagonal is the smaller part. That a procedure without a dictator leaves some participant without a dominant strategy is Gibbard's theorem, and the present statement does not derive it. The two obstructions there are of different kinds, one of symmetry breaking among strategy-proof rules (*Gibbard–Satterthwaite as a Scenario*) and one of a loop without universal fixed point, and they are joined by Gibbard's theorem, not by a common loop.
- It gives the direction from a diagonal argument to a loop for arguments of this form only. That every undecidability result is of this form is not claimed.

## 8. The tests of *The Line and the Circle*

*The Line and the Circle* states the picture behind the question in geometric steps and names four tests that can fail. The present statement bears on them as follows.

- **Test 4, no self-reference.** A majority cycle involves no program that reads itself, and the test asks for a map between the two settings. Theorem 1 is that map. The monodromy of the loop is the relation that a diagonal argument applies to the diagonal, and self-application supplies only the point at which the loop is closed. Every loop goes to the systems that realise it, and every diagonal argument of the form of Theorem 3 goes to the loop of its relation. For single loops and possibilistic models nothing breaks. In one direction the map is cheap: a section is realised by a system with a single program.
- **Test 2, the adversary.** The strategic diagonal is the family of loops with the edges f and BR, one for every function f that the opponents are allowed. A common resting point on the loop is a universal fixed point, and Theorem 5 says that this is the exact condition for a correct strategist. One level up, with the value "does not halt" added, the family always has a common resting point, and where there is no universal fixed point it is the only one: a strategist that is right wherever it halts does not halt on the input on which the opponents answer by a refuting f (the argument of Theorem 4; for unrestricted opponents it is `Diagonal.diagonal_lemma`, which allows a strategist that does not halt). Whether lotteries over strategies give another common resting point is the open problem of randomised strategists in *Walls and Strategy*, and is not settled here.
- **Test 1, the reduction.** On the side of systems, reduction mod 2 carries a program that would realise the staircase to one that would realise the Liar (Section 4). What the reduction is in the picture of turns and slides is not addressed.
- **Test 3, beyond single loops.** Not addressed.

*Reading.* The picture says that a missing fixed point, a fixed point at infinity and a fixed point one level up are one situation seen from three standpoints. For a loop without section the three have counterparts here, and they are the same monodromy in each. Inside a system no program realises the loop (Theorem 3, the missing fixed point). Where programs need not halt, the program that tries does not halt on itself, so its value is never reached (Theorem 4, the fixed point at infinity). And the function that steps the diagonal exists as a row of a larger system, whose own diagonal step is again outside it (Theorem 3 and Proposition 6, one level up, with no last level). *(Interpretation.)*

## 9. Relation to the literature

Lawvere (1969) gave the diagonal argument in the form of a fixed-point theorem, and Yanofsky (2003) collected its instances, among them Cantor's theorem, the halting problem and the recursion theorem. Theorem 3 with M a function is their statement. Abramsky and Zvesper (2015) gave a relational form of Lawvere's argument for the paradox of Brandenburger and Keisler, in which a relation of belief between two players takes the place of the application; this is the nearest precedent for a diagonal with a relation and with more than one participant. Abramsky, Barbosa, Kishida, Lal and Mansfield (2015) showed that Liar cycles are contextual models and that a class of contextuality arguments has a cohomological origin. The strategic case is Canning (1992). No statement was found that takes the monodromy of a loop of contexts as the relation of a diagonal argument, or that sorts systems by the levels of the loop as in Section 3; a recent note treats diagonal arguments and failures of gluing as addressing different structures (Ghose 2025). The search was not exhaustive.

## References

- Abramsky, S., Barbosa, R. S., Kishida, K., Lal, R. and Mansfield, S. (2015). Contextuality, cohomology and paradox. *24th EACSL Annual Conference on Computer Science Logic*, LIPIcs 41, 211–228. arXiv:1502.03097.
- Abramsky, S. and Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics* 13, 113036.
- Abramsky, S. and Zvesper, J. (2015). From Lawvere to Brandenburger–Keisler: interactive forms of diagonalization and self-reference. *Journal of Computer and System Sciences* 81, 799–812. arXiv:1006.0992.
- Canning, D. (1992). Rationality, computability, and Nash equilibrium. *Econometrica* 60, 877–888.
- Ghose, P. (2025). The quantum Rashomon effect as a failure of gluing. arXiv:2512.23325.
- Lawvere, F. W. (1969). Diagonal arguments and Cartesian closed categories. *Lecture Notes in Mathematics* 92, 134–145.
- Owings, J. C. (1973). Diagonalization and the recursion theorem. *Notre Dame Journal of Formal Logic* 14, 95–99.
- Yanofsky, N. S. (2003). A universal approach to self-referential paradoxes, incompleteness and fixed points. *Bulletin of Symbolic Logic* 9, 362–386.
- *Loops of Relations*; *The Switch Between Fixed Point and No Fixed Point*; *Gibbard–Satterthwaite as a Scenario* (working notes, this repository); *Cycles and Twists*; *Walls and Strategy*; *Four Levels of Obstruction in Social Choice* (drafts, this repository).
