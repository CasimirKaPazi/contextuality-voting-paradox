# The Ground of a Loop

*Working note for the item "cooperation as a loop with sections" under key question K3 of the main roadmap, and for key question 5 of the alignment roadmap, which asks for the diagonal and the fixed point of cooperation on shared definitions. Two programs that answer what the other does to them form a loop of contexts. The note asks which of the loop's sections such programs reach, and finds that the loop does not say: a section is reached from a ground, a place where an answer is given without asking, and the known ways of cooperating between programs are three kinds of ground. The statements are elementary; they are proved here and checked in Lean (`lean/LoopGround.lean`). Results on programs that draw at random and on Löb's theorem are cited from* Cooperation and Regard. *The readings are marked. The note continues* Loops inside a System *and* A Loop Placed in Time.

## 1. Two programs as a loop

Two programs p and q each give one of the values of a set V, for the prisoner's dilemma C or D. Suppose each is known through a **response**, a function r from V to V: the program gives r(v) if the other gives v to it. The two contexts "p gives r_p of what q gives" and "q gives r_q of what p gives" form a loop with monodromy h = r_p ∘ r_q, and an outcome that agrees with both programs is a section, a value x with h(x) = x (*Loops of Relations*, Proposition 1).

On two values there are four responses: copy, reverse, always C, always D.

| p, q | the loop | sections |
|---|---|---|
| copy, reverse | the negation | none |
| anything, always the same | constant | one |
| copy, copy; reverse, reverse | the identity | two |

So the three cases of a loop all occur among pairs of programs. The first row is Proposition 1 of *Cooperation and Regard*: against the opponent that runs it and reverses it, no answer of a program is right. The second row holds no question. The third is the case of cooperation: both C and both D agree with two programs that copy, and the loop does not choose. *(Immediate.)*

A program that cooperates with exactly those that cooperate with it would be a program whose loop with every opponent has the section it plays. This is the fixed point for every choice of the opponent of *Loops inside a System*, Theorem 5, and the reversing opponent shows that there is none. The obstruction to cooperation is therefore in the first row and in "every"; the third row has a different question, which section.

## 2. A section is not reached by running the loop

Let each program find the other's answer by running the other, which runs it in turn.

**Proposition 1.** If both responses need the other's answer, nested runs give no answer at any bound, whether the loop has no section, one or several. If one response does not need the other's answer, both programs have their answers after two runs. *(Proved; Lean, `run_none`, `run_of_const`.)*

*Loops inside a System*, Theorem 4, says that on a loop without section a program that goes around it does not halt. The converse does not hold: on the identity loop, with two sections, two copying programs do not halt either. Whether running ends depends on whether some program in the loop answers without asking, and not on whether a section exists. Call such a place a **ground** of the loop.

## 3. A ground at the bottom

Give each program a bound on nested runs and a default d that it answers when no run is left. Write A_k and B_k for the answers of p and q at bound k: A₀ = d_p, B₀ = d_q, A_{k+1} = r_p(B_k), B_{k+1} = r_q(A_k).

**Proposition 2.**
(a) A_{2m} = h^m(d_p), and A_{2m+1} = r_p(h′^m(d_q)) with h′ = r_q ∘ r_p. The answer at bound k is the default at the bottom carried k times around the loop: a run of the loop in the sense of *A Loop Placed in Time*, started at the ground.
(b) If the default is a section, it is the answer at every even bound.
(c) If the answer is the same at bounds 2m and 2m + 2, it is a section. So on a loop without section the answer changes with every two further runs, whatever the defaults.
(d) Against a program that answers the same to everything, the answer from bound 2 on does not depend on bounds or defaults.
*(Proved; Lean, `ans_even_fst`, `ans_odd_fst`, `ground_of_section`, `section_of_stable`, `never_stable`, `ans_of_const`.)*

So a bounded program on a loop without section has an answer at every bound and none that a larger bound confirms: the Liar's alternation, with the bound in the place of time. On a loop with several sections the answer is the ground, carried up unchanged.

**Proposition 3 (two programs that copy).** Let p and q copy, with defaults d_p and d_q, and let p be asked at bound k and q at bound k′. Then p plays d_p if k is even and d_q if k is odd, and q plays d_q if k′ is even and d_p if k′ is odd. So:
- with the same default both play it, at all bounds: two copying programs whose default is D never cooperate with each other, and two whose default is C always do;
- with defaults C and D they agree when the bounds have different parity, on the default of the one whose bound is even, and when the bounds have the same parity one is exploited: p if both are even, q if both are odd.
*(Proved; Lean, `mirror`, `mirror_same`, `mirror_exploited`.)*

Three things follow.

- **Recognition by running fails with the cautious default.** *Cooperation and Regard*, Section 3.1c, left undecided whether programs that cooperate on evidence obtained by running the opponent recognise each other, and expected not. In this model they do not: each reaches a default D at the bottom.
- **The default is the choice of section.** Which default a bounded program should fall back on is asked in *Outside Work and Possible Lean Targets*, Section 2.1. Here the default is what the pair plays. It is not a safeguard for the case that modelling fails; on the identity loop modelling always ends at the bottom.
- **Neither default protects.** The program with default D is exploited as well, when both bounds are odd: it reaches the other's ground C, and the other, asked at its own bound, reaches D. Exploitation comes from the difference between the opponent as run inside and the opponent as it plays. Each program runs the other one level below itself, and both cannot be below. This is the tower of *Loops inside a System*, Proposition 6, each level speaking about the one beneath, with two programs that each claim the upper place. *(The last two sentences are a reading.)*

## 4. Three kinds of ground

*(This section sets known results side by side. The reading is interpretation; the results are proved where cited.)*

**At the bottom.** A default at a fixed depth, Section 3. The pair plays the ground it reaches. Which ground that is depends on the bounds, and with different defaults one side can be exploited.

**At a random depth.** A program that cooperates outright with a small probability ε and otherwise runs its opponent and copies it (*Cooperation and Regard*, Proposition 2d, after Oesterheld). The outright answer is a ground met at a random depth. It is met with probability one, its value is C, and two such programs cooperate for certain. The price is ε to an opponent that never cooperates. A random depth removes the parity of Proposition 3: there is no last level. For any loop the answer is then the run from the ground averaged with geometric weights (*A Loop with a Ground at a Random Depth*).

**None: a proof.** A program that cooperates if it finds a proof that the other cooperates with it never runs the other. Two such programs cooperate by Löb's theorem (*Cooperation and Regard*, Proposition 1a, after Barasz et al.). Here a section is certified without a descent.

How a proof selects a section can be read off with three values. A sentence in a sound proof system is provable, or true and not provable, or false.

**Proposition 4.** The sentence that says of itself that it is provable can have the values provable and false, and not the value true and not provable. The sentence that says of itself that it is not provable can only be true and not provable. *(Proved; Lean, `henkin_values`, `goedel_values`. That the first sentence is in fact provable is Löb's theorem, cited †.)*

| the loop | plain | with "provable" in it |
|---|---|---|
| negation ("I am not …") | no section (the Liar) | one section, on the added value: true and not provable (Gödel's sentence) |
| identity ("I am …") | two sections, and nothing chooses (the truth-teller) | two candidates, of which Löb's theorem excludes "false" |

So provability does two things to a loop. To the loop without section it gives a section on a value that was added, which is the second of the three standpoints of *The Line and the Circle*, a fixed point one level up; the search for the proof of Gödel's sentence is the program that does not halt of *Loops inside a System*, Theorem 4. To the loop with two sections it gives a choice, and the choice is the section that can be reached: a proof of "if I am provable then I am true" is a ground. Incompleteness and cooperation between programs are the first and the third row of the table of Section 1 under one operation.

## 5. What this answers, and what it leaves

- **Is cooperation the third row?** Yes for programs that are given by a response: two copying programs are the identity loop with its two sections. The choice between sections is made by a ground and not by the loop. The loop frame, which speaks of sections only, has nothing to say about which is reached; what it adds is that the ways of reaching one are grounds at the bottom, at a random depth, or by proof.
- **Both faces on shared definitions.** The diagonal face is the pair copy and reverse, the fixed-point face the pair copy and copy. What separates them is the response of the opponent, a negation or none. What separates a program that cooperates with its copy from one that does not is the ground.
- **Programs are more than responses.** A program reads the other's source and may do anything with it. A program that cooperates only with its own text, or one that first tests the opponent against an unconditional cooperator (the PrudentBot of Barasz et al.), is not given by a response, and the section applies to those that are. The statements here are about the table of answers and do not need the programs to be responses in every pairing, only in the one considered.
- **Bounds count nested runs here, not steps.** With steps, a program that runs its opponent for k steps cannot be run by the opponent within k steps. The model with nested runs is the favourable case for running, and recognition fails already there.
- **Three or more programs**, and loops of responses that are not functions, are not treated.
- **Literature.** The three ways of cooperating are from the sources named; setting them side by side as grounds, and Proposition 3, were not looked for beyond one search, which found the bounded proof search of Critch (2016) and the simulation-based programs of Oesterheld and of Cooper, Oesterheld and Conitzer (2025) and no statement of the parity of bounds. The statements are simple enough to be known.

## References

- Barasz, M. et al. (2014), Critch, A. (2016), Oesterheld, C. (2019, 2022): as cited in *Cooperation and Regard*, Section 5.
- Cooper, E., Oesterheld, C. and Conitzer, V. (2025). Characterising simulation-based program equilibria. AAAI. Seen in a search result only.
- † Löb, M. H. (1955). Solution of a problem of Leon Henkin. *Journal of Symbolic Logic* 20, 115–118. Cited from memory, not checked.
- *Loops of Relations*; *Loops inside a System*; *A Loop Placed in Time*; *The Line and the Circle*; *Cooperation and Regard*; *Outside Work and Possible Lean Targets* (working notes, this repository).
