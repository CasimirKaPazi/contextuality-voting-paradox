# Cooperation and Regard

*Working note for key question 5 of the alignment roadmap, first draft. It records an argument about participants who take each other into account, and separates from it the pieces that can be checked one at a time. Section 2 is the argument and is interpretation throughout. Section 3 states four elementary propositions, with additions to the first two of which some rest on Löb's theorem as a hypothesis, proved here and checked in Lean (`lean/ProgramCooperation.lean`, `lean/Regard.lean`); where the formalisation changed a statement or a proof, the text says so. Section 4 lists what is open. Nothing here is a result about the procedures of the other notes yet; the propositions are about two simple models, programs that read each other and goals that give weight to each other. Section 5 places the propositions in the literature. Sources marked † are cited from memory.*

## 1. The question

The other notes of this thread take every participant at their most self-interested, with a fixed goal defended by every strategic means (roadmap, Section 3, "Whom the argument reaches"). This note asks what can be said about participants who do not: who cooperate with whoever cooperates, or who do not put their own goal above the goals of others. Two forms of the question are used.

- **Conduct as a program.** A participant is a program that reads the other's program and then cooperates or defects, as in the literature on cooperation by Löb's theorem (`lean-targets.md`, Section 2.1).
- **Regard as a weight.** A participant acts on a mixture of its own utility and the utilities of the others. This is the smooth form, and the one that connects to consent and to the widths of *Agreement and Width*.

## 2. The argument

*(Interpretation. The numbers in brackets point to the pieces of Sections 3 and 4.)*

1. **A program that plays its own copy asks whether it is aligned with itself.** With a negation in the loop the question has no stable answer, which is the diagonal of *What Cannot Be Defined from Inside*. Without one it has a fixed point, which is cooperation by Löb's theorem. The two are one construction (*The Switch Between Fixed Point and No Fixed Point*).
2. **The ideal conduct is well defined and no program has it.** Cooperating with exactly those who cooperate in return means never being exploited and never exploiting. No program does this against all others [P1]. Bounded programs approximate it against restricted classes of opponents. The ideal is defined and not reached, as in step 3 of the roadmap.
3. **What can be had is a conduct, not a ranking.** Programs can be ranked by the opponents with whom they reach cooperation and by whom they are exploited. Over all opponents such a ranking says nothing: there is no best program [P2], and every program that cooperates with an opponent cooperating only with it is unbeaten [P2a]. What can be stated is a conduct: never be exploited, and cooperate with everyone whose cooperation with you can be proved [P2b]. It lies between two bounds. A program with this conduct cooperates with at least the provable cooperators and at most the true ones, and the ideal of step 2 is the upper bound, which is not reached. Programs that halt on every input have the conduct with any sound test in place of proof, and what such a test must earn is only that those who have the conduct recognise each other [P2c]. A program that cooperates outright with a small probability and otherwise copies its opponent earns it without a proof system, at the price of that probability [P2d]. The conduct settles the case of the opponent who cooperates unconditionally: such an opponent is not exploited. Three things stay with the choice. What can be proved depends on the proof system, so the conduct is one for each system, and a stronger system cooperates with more. It is a conduct between two, and does not see whether an opponent's cooperation is paid for by a third party, as in a cartel; for three or more its counterpart is to take part only in agreements that are conditional on everyone and that everyone accepts, which is consent above a fallback [P2e]. And it has a cost: it gives up what could be taken from unconditional cooperators, and lets them spread [P2b, the point on the cost].
4. **Cooperation alone has no content.** That two programs cooperate does not say on what. With several outcomes that both prefer to conflict, the choice between them returns as a bargaining problem. What fills it in this repository is the fallback and consent: the random ballot as what each holds, and agreements that everyone prefers to it (*When the Refusal of Takeover Is Forced*, Section 5).
5. **Regard is the smooth form of the same conduct.** A participant who gives weight to the goals of others reduces the conflict, and one who does so alone is exploited [P3]. Regard that is returned in kind leads to the plain average of the goals, with no further coordination, and a participant who regards no one is left with its own goal and is followed by no one [P4]. This is "be at least as kind to the other as they are to you", and "force only to prevent force" is what remains towards the participant who regards no one.
6. **Agreement at full uncertainty cannot be reached from one side.** If nobody knows which position is theirs, everybody has the same goal and agreement is trivial. Giving weight to another's goal is the same as assigning a probability to being in their position [P3, remark]. One participant lowering its own certainty moves the outcome towards the others without producing agreement. The same was found for the widths in *Agreement and Width*: letting go is mutual, and one loose participant among tight ones changes little.
7. **Participants who can verify each other's rules can vote sincerely.** Strategic voting is defection and sincere voting is cooperation. Among voters each of whom votes sincerely if it can verify that the others' rules do, the vote is sincere, and the ideal of honest utilities that strategy puts out of reach is then within reach. Whether each of them prefers that outcome is a further question [O3].
8. **A goal that holds other goals is larger than they are, and no goal holds all.** Order goals by extension: one is larger than two others if it includes both without contradiction. Goals that fit in pairs need not fit together, which is contextuality. A goal that included every goal would have to include one defined as opposing it (for programs, P1). So what holds all goals is not one of them. It is a process of extension in which every stage is definite and none is the last, and two runs of it can end in different places [O5]. It includes every holder of a goal and not every claim: a goal that demands the exclusion of others keeps its share and is refused its demand, which is the two floors.

**What the argument does not reach.** It describes conduct and compares it. It does not say why a participant would have the conduct, and steps 5 and 6 take regard as given. A participant moved by the process itself and by no stage of it has, in these models, only one counterpart: a conduct defined for all games that favours no outcome. Whether that is all there is to it is outside this note (roadmap, Section 2, "A reason beyond interest").

## 3. Pieces proved here

### 3.1 Programs

A *program* reads the source of an opponent and outputs C or D, halting on every input. For programs p and q, write p(q) for the output of p on the source of q. The pair is *mutual cooperation* if p(q) = q(p) = C, and q *exploits* p if p(q) = C and q(p) = D.

**Proposition 1 (no ideal cooperator).** There is no program p with p(q) = C exactly when q(p) = C, for every program q. *(Proved here; Lean, `no_ideal_cooperator`. It was not found in the sources read, Section 5.)*

*Proof.* Let q be the program that on every input runs p on the source of q and outputs the opposite of the result. Such a program exists by Kleene's recursion theorem (Lean, `exists_reverser`), and it halts on every input because p does. Then q(p) = C exactly when p(q) = D. If p had the property, p(q) = C exactly when q(p) = C, so p(q) = C exactly when p(q) = D. ∎

- *On the choice of q.* An opponent that runs its input x on its own source, whatever x is, would serve against every p at once, but it does not halt on inputs that do not halt, so it is not a program in the sense above. The opponent of the proof is built for the given p. Proposition 1 thus holds among programs that halt on every input, with one opponent for each p. *(Found in formalising.)*
- This is the diagonal step of Lemma 2 of *Walls and Strategy*, with the others running the participant's own program and answering against it. *(Lean, `not_ideal_of_canSimulate`, from the lemma of `lean/Diagonal.lean`: the ballots are the two actions and the best reply is to answer as the other does.)*
- A program that is never exploited must defect against this q, and q then cooperates. So a program that is never exploited exploits some opponent. Being unexploitable and exploiting no one cannot both be had. *(Lean, `unexploited_exploits`.)*
- The proof needs only that the class of programs contains, with each p, the opponent that runs p and reverses it (Lean, `not_ideal_of_reverses`, for any table of answers). For programs with a bound on their steps, where no answer within the bound counts as D: for every program p and bound k there are an opponent q and a bound k′ such that at every bound from k′ on, q answers p with the opposite of what p answers q within k. Each bounded program then meets the obstruction at a higher level, and no level is the last. *(Lean, `bounded_meets_reverser`. How much larger k′ must be than k is not measured; that it is only slightly larger is not shown.)*

### 3.1a The fixed point beside the diagonal

Step 1 of the argument says that the diagonal and cooperation by Löb's theorem are one construction with and without a negation. Here both are stated for the same table of answers, so that they can be compared. Löb's theorem is taken as a hypothesis.

Let a proof system be given with sentences c(p, q) that say "p cooperates with q" and are true exactly when it does, in which only true sentences are provable, and for which Löb's theorem holds: if the system proves "if A is provable then A", it proves A. Call a program *fair* if
- it cooperates with q only if the system proves c(q, fb), and
- the system proves: if c(q, fb) is provable, then c(fb, q).

**Proposition 1a (the fixed point).**
1. A fair program cooperates with itself, and two fair programs cooperate with each other.
2. A fair program is never exploited.
3. A fair program defects against the opponent of Proposition 1 that runs it and reverses it, and that opponent cooperates.

*(Proved here from Löb's theorem as a hypothesis; Lean, `Fair.self`, `Fair.mutual`, `Fair.unexploited`, `Fair.exploits_reverser`. Parts (1) and (2) are Barasz et al. 2014, Theorem 3.1 and the remark after it, in this abstract form. That a fair program exists is not shown here; it is their FairBot.)*

*Proof.* (1) With A = c(fb, fb), fairness gives a proof of "if A is provable then A", so A is provable by Löb's theorem, and true. For two fair programs take A = c(fb₁, fb₂) and c(fb₂, fb₁) together. (2) If fb cooperates with q there is a proof of c(q, fb), which is then true. (3) By (2) the fair program is not exploited by the opponent that reverses it, and by the remark under Proposition 1 one of the two exploits the other. ∎

- **The same loop with and without the negation.** The opponent of Proposition 1 answers "what you do to me, reversed", and no answer of p to it is stable. The fair program answers "what you provably do to me", and against itself this has the stable answer C. Part (3) shows the two meeting: the fair program is one of those that cannot be exploited and therefore fail someone who cooperates with them.
- **The two halves live in different classes of programs.** Proposition 1 is about programs that halt on every input. A program that searches for a proof without a bound does not halt when there is none, so the fair program of the literature is not in that class; with a bound on the length of proofs it is, and then Löb's theorem has to be replaced by a bounded form (Critch 2016; Section 5). Proposition 1a avoids the question by speaking of a table of answers. A statement of both halves for one class of programs that halt needs the bounded form. *(Found in formalising.)*

**Proposition 2 (no best cooperator).** Call a program a *copy-cooperator* if it cooperates with an opponent exactly when the opponent's source is its own. No program reaches mutual cooperation with two copy-cooperators that have different sources. So the order of programs by the set of opponents with which they reach mutual cooperation has no greatest element. *(Proved here; Lean, `no_two_copy_cooperators` and `no_best_cooperator`, with `exists_two_copy_cooperators` for the existence of two such programs, again by the recursion theorem. That no program is best against all opponents is in Barasz et al. (2014, Section 5), by a different opponent; programs of this kind are their CliqueBot, which they trace to Howard (1988), McAfee (1984) and Tennenholtz (2004). See Section 5.)*

*Proof.* Mutual cooperation with a copy-cooperator requires it to cooperate, which it does only with its own source. A program cannot have two different sources. ∎

Each such program is unexploitable and cooperates with its copies, so leaving it out of the comparison is a choice. Among the programs of the literature, FairBot reaches mutual cooperation with a program that always cooperates, and PrudentBot defects against it (Barasz et al. 2014, Section 3 and Theorem 3.2). They count the second as the improvement: FairBot "wastes utility by cooperating even with CooperateBot".

### 3.1b Comparing conduct

Step 3 of the argument compares programs by the opponents with whom they reach cooperation and by whom they are exploited, and leaves open whether exploiting an unconditional cooperator counts against a program (O1). Three orders are compared, each asking that p′ do at least as well as p against *every* opponent:
- *by payoff,* with the usual order of the four outcomes, in which exploiting is best;
- *by cooperation:* p′ reaches mutual cooperation wherever p does and is exploited only where p is;
- *by fairness:* the same, and p′ exploits only where p does. This is the reading of the note.

A *fan* of p is a program that cooperates with p and with nobody else.

**Proposition 2a (the orders over all opponents say nothing).** If p cooperates with its fan, no other program does at least as well as p in any of the three orders. Every program that halts on every input has a fan that does. *(Proved here; Lean, `undominated_of_fan`, `exists_fan`. The observation behind it, that an opponent can reward or punish any feature of the code, is Barasz et al. 2014, Section 5.)*

*Proof.* Against the fan, p has mutual cooperation. Another program meets defection there, so it has no mutual cooperation and a lower payoff. ∎

- So the order has maximal elements, and too many: a fair program is one, provided its fan's cooperation is provable, as it should be for an opponent that only compares sources, and so is the program that always cooperates, which everyone can exploit. Being maximal carries no information, whichever way O1 is decided. This sharpens Proposition 2: there is no best program, and every program that cooperates with its fan is unbeaten.
- An order with content has to leave out opponents that tell programs apart by their source alone, or compare on a named set of opponents. On the set of the literature (always cooperate, always defect, FairBot, PrudentBot), FairBot does at least as well as PrudentBot by cooperation and by fairness, and PrudentBot does at least as well as FairBot by payoff; they differ only against the program that always cooperates. *(From Barasz et al. 2014, Theorems 3.1 and 3.2; not formalised.)* So on this set the choice of O1 matters only against the order by payoff: the order of step 3 already puts FairBot first without it.

**Proposition 2b (between the provable and the true).** In the setting of Proposition 1a, consider the conduct
- (i) never be exploited, and
- (ii) cooperate with everyone whose cooperation with you is provable.

A fair program has it, and cooperates with exactly those whose cooperation is provable. Every program with this conduct cooperates with all of those and only with opponents who in fact cooperate. If some opponent reverses it, the program defects against an opponent whose cooperation is true and not provable. *(Proved here from Löb's theorem as a hypothesis; Lean, `Fair.iff_provable`, `true_not_provable`.)*

*Proof.* By fairness, necessitation and soundness, a fair program cooperates where the cooperation is provable; it cooperates only there by definition. For the last part, by Proposition 1 the program and its reverser do not both cooperate or both defect; by (i) the program is not the one exploited, so the reverser cooperates and the program defects; by (ii) that cooperation is not provable. ∎

- **This is the answer proposed for O1.** In place of an order, a conduct: (i) and (ii). Condition (ii) is "deal fairly with everyone who verifiably cooperates", and it is what PrudentBot gives up, since the cooperation of the program that always cooperates is provable. The ideal of Proposition 1 would be (i) with "in fact cooperates" in place of "provably cooperates". What can be had is the provable, and the distance between the two conducts is the distance between truth and provability. Among the programs with the conduct, the fair ones cooperate least.
- **The conduct is relative to a proof system.** Condition (ii) speaks of what one system proves. A program that uses a stronger system has the conduct for the weaker one too and cooperates with more opponents. So there is a family of conducts, ordered as the systems are, with none the last. *(Interpretation of the statement; not formalised.)*
- **It does not see third parties.** Conditions (i) and (ii) concern two programs. An opponent that provably cooperates with the program while exploiting a third falls under (ii). Whether that cooperation should count is O2.
- **The cost.** Among programs that do not exploit unconditional cooperators, unconditional cooperators do as well as anyone, and a population in which they have spread is one a defector can live on. Barasz et al. (2014, Section 3) make the case for PrudentBot from the payoff that FairBot gives up against such an opponent; the argument from which programs spread is the one known from repeated games, where unconditional cooperators among reciprocators open the way for defectors †, and it is not worked out here for programs. In the terms of this repository the protection of those who cannot protect themselves is the task of the floors, not of each participant's dealings with them. *(Interpretation.)*
- What (ii) becomes for programs that halt is Section 3.1c: the conduct and Proposition 1 are there statements about one class of programs. Open: whether an order with content exists on a restricted class of opponents.

### 3.1c The conduct among programs that halt

Proposition 2b speaks of a table of answers, and its fair program does not halt on every input if it searches for proofs without a bound (Section 3.1a). Here the conduct is stated for programs that halt, with the proof system replaced by any test that can be computed.

An *evidence relation* V is a computable test on pairs of programs; V(q, p) says that there is evidence, within some fixed budget, that q cooperates with p. It is *sound* if it accepts only where q does cooperate with p. Examples: running q on the source of p for k steps and seeing it cooperate; finding a proof of at most k symbols that q cooperates with p, in a system that proves only true sentences.

**Proposition 2c (the conduct with evidence).** Let V be a computable evidence relation.
1. There is a program that halts on every input and cooperates with exactly those q for which V(q, p) holds, p being the program itself.
2. If V is sound, this program is never exploited and cooperates with everyone for whose cooperation there is evidence.
3. If V is sound, it defects against some opponent that halts on every input and cooperates with it, and for whose cooperation there is no evidence.
4. A program of this kind for a V′ that accepts wherever V does cooperates with everyone for whose cooperation V has evidence.
5. The program cooperates with itself exactly when V(p, p) holds.

*(Proved here; Lean, `exists_conduct`, `HasConduct.conduct`, `HasConduct.gap`, `HasConduct.mono`, `HasConduct.self_iff`, and `exists_sim_conduct` for evidence by running the opponent for k steps. No proof system and no form of Löb's theorem is used.)*

*Proof.* (1) By the recursion theorem there is a program that computes V(x, p) on input x with p its own source, and answers accordingly; it halts because V is computable. (2) Soundness. (3) By (2) the program is never exploited, and by the remark under Proposition 1 it then exploits a program that halts on every input; there is no evidence for that one, or it would have cooperated. (4) and (5) are the definition. ∎

- **The conduct has instances among programs that halt, one for every sound test.** Conditions (i) and (ii) of Proposition 2b, with "evidence" in place of "provable", do not depend on Löb's theorem. The family of conducts, ordered by how much the test accepts, is part (4), and by part (3) none of them reaches all the true cooperators.
- **What Löb's theorem is needed for is part (5) alone.** Whether the program cooperates with its own copy, and with other programs of the same conduct, is the question whether the test finds evidence for a cooperation that itself depends on the test. For evidence by bounded proofs this is what the bounded form of Löb's theorem provides, for large budgets (Critch 2016, in the corrected form; formalised by Duclaux et al. 2026; Section 5). For evidence by running the opponent it is not decided here; the expectation is that it fails, since running the opponent for k steps when the opponent does the same cannot finish within k steps *(not shown)*. The repair known for that case is to cooperate outright with a small probability, which is Section 3.1d.
- So the conduct separates into a part that is free, which is never being exploited and being fair to verified cooperators, and a part that has to be earned, which is that those who have the conduct recognise each other. *(Interpretation.)*

### 3.1d Recognition without proofs: a program that draws at random

Section 3.1c left open whether programs with the conduct recognise each other when the test is to run the opponent. The repair known from the literature is a program that cooperates outright with a small probability ε and otherwise runs its opponent on its own source and copies the answer, the ε-grounded Fair Bot (Oesterheld 2019 †, as given in Oesterheld 2022, Section 3). Here its conduct is stated in the terms of this note.

*Setting.* Programs may draw at random. They are known through a table c, where c(p, q) is the probability that p, reading q, ends with C. Two programs play with independent draws, so q exploits p with probability c(p, q) (1 − c(q, p)). A program g is *grounded* with ε if c(g, q) = ε + (1 − ε) c(q, g) for every opponent q, which is what copying an independent run of q gives.

**Proposition 2d (the grounded program).** Let g be grounded with 0 ≤ ε ≤ 1.
1. *At least as kind, and by at most ε.* c(g, q) − c(q, g) = ε (1 − c(q, g)). So g cooperates at least as often as the opponent does with it, and at most ε more often. The probability that g is exploited exceeds the probability that it exploits by the same amount.
2. *Against opponents that do not draw.* If q cooperates with g for certain, g cooperates for certain. If q never does, g cooperates with probability ε, and that is all q can take.
3. *Recognition.* Two grounded programs, not both with ε = 0, cooperate with each other with probability 1. The probability that their play has ended with C within 2m nested runs is 1 − ((1 − ε₁)(1 − ε₂))^m. With ε₁ = ε₂ = 0 the runs never end.
4. *Against the opponent that reverses it,* c(r, g) = 1 − c(g, r), the grounded program cooperates with probability 1 / (2 − ε).
5. *Any* program and an opponent that reverses it end in an unequal outcome, one exploiting the other, with probability at least 1/2.

*(Proved here; Lean, `lean/GroundedCooperation.lean`: `Grounded.sub`, `Grounded.exploited_sub`, `Grounded.of_one`, `Grounded.of_zero`, `Grounded.mutual`, `approx_even`, `tendsto_approx_even`, `approx_zero`, `Grounded.vs_reverser`, `unequal_vs_reverser`. Part (3) is Oesterheld 2022, Proposition 6, which he cites from his 2019 paper, there with the condition for an equilibrium added; the other parts were not looked for in the literature. The table and the equation of a grounded program are the starting point; a model of programs that draw at random, from which they would follow, is not given.)*

*Proof.* (1) and (2) are the equation. (3) The two equations x = ε₁ + (1 − ε₁) y and y = ε₂ + (1 − ε₂) x give (1 − x)(ε₁ + ε₂ − ε₁ ε₂) = 0. From below: each pair of nested runs ends with probability 1 − (1 − ε₁)(1 − ε₂), and always with C. (4) x = ε + (1 − ε)(1 − x). (5) With x = c(p, r), the program is exploited with probability x² and exploits with probability (1 − x)², and x² + (1 − x)² ≥ 1/2. ∎

- **The earned part of the conduct, without a proof system.** Grounded programs recognise each other, by part (3). What they pay is part (2): an opponent that never cooperates gets ε. The conduct of Section 3.1b holds up to ε against opponents that do not draw: exploited with probability at most ε, and fully fair to a certain cooperator.
- **It is the conduct of regard.** Part (1) is "be at least as kind to the other as they are to you", with the offer ε on top, and it has the form of regard for two participants, read for actions in place of goals: weight 1 − ε on what the other does, and ε on cooperation outright *(a reading)*. The remark there, that offering a little more than one receives risks only that little, is part (1).
- **What ε does to the loop.** With ε = 0 two such programs ask each other without end, and the equations admit every answer: a loop without a negation and without a ground. Any ε > 0 gives it one answer, cooperation. With a negation in the loop, part (4), drawing at random also gives one answer where Proposition 1 had none, but it is a mixture, and by part (5) the two programs then end unequally at least half the time. So with random draws the diagonal no longer forbids an answer; it forbids an answer in which neither exploits the other. *(Interpretation.)*
- **Against opponents that draw, less is guaranteed.** If q cooperates with probability 1/2, g is exploited with probability about 1/4 and exploits with about the same; part (1) bounds only the difference. A conduct that is never exploited by more than ε needs the two draws to be coupled, which independent runs do not give.

### 3.1e Three or more: agreements and those they leave out

The conduct of Section 3.1b is between two programs and does not see a third (O2). Here the fixed point is stated for a group, and the question is which agreements come about by it.

*Setting.* A population of programs plays one game. If nobody does anything else, the outcome is the fallback. An *agreement* of a group I, the whole population or a part of it, gives every member a part to play; the others play as in the fallback. A member *accepts* the agreement if the outcome in which all members play their parts is at least as good for it as the fallback. The proof system has sentences "i plays its part", true exactly when it does, and E for "every member of I plays its part".

**Proposition 2e (agreements in a group).**
1. *Any group, any agreement.* If of every member it is provable that it plays its part once "E is provable" holds, all members play. With Löb's theorem this is the group form of Proposition 1a. It also holds without Löb's theorem, in every normal modal logic, for members that play once "it is provable that E follows from the provability of E" holds (Payor's lemma).
2. *Consent of all.* Let I be the whole population, and let each member play its part only if it accepts the agreement and E is provable, and provably so if it accepts. Then all play if all accept, and if one member does not accept, nobody plays and the outcome is the fallback.

*(Proved here; Lean, `lean/GroupCooperation.lean`: `payor`, `group_payor`, `group_loeb`, `consent_all`, `consent_none`. Payor's lemma is proved there from necessitation and distribution, not assumed; Löb's theorem is a hypothesis where it is used. Payor's lemma and the group form are from Critch's posts cited in `lean-targets.md`, Section 3.4; no formalisation of the lemma in a proof assistant was found in one search. The game is described here and is not part of the Lean file, where acceptance is a condition on members.)*

*Proof.* (1) The assumptions give a proof that E follows from its own provability, for the conjunction of the members' sentences, and Löb's theorem gives E; for Payor's lemma: from x one has "if x is provable then x", so the provability of x gives the provability of that sentence, which by assumption gives x; so "if x is provable then x" is itself provable, and applying the assumption once more gives x. (2) If all accept, this is (1). If a member plays, E is provable and therefore true, so every member plays, and each of them accepts. ∎

- **The fixed point does not care who is left out.** Part (1) holds for a part of the population as for the whole, and for every agreement: one that pushes the others below what the fallback gives them comes about in exactly the same way as one that does not. This is the cartel, and it is why cooperation between some is no measure of conduct (step 4 of the argument: cooperation alone has no content).
- **The two candidates of O2 are one.** Cooperation that is conditional on everyone, with each member free not to accept, leaves the outcome at the agreement or at the fallback, and at the agreement only if nobody is below the fallback. So "conditional on everyone" and "nobody is pushed below its share" coincide, with the share read as the fallback. This is consent above a fallback, the rule of CORE, reached here from the side of programs; what the fallback should be is the question the random ballot answers there.
- **What the conduct between two becomes.** Condition (ii) of Proposition 2b asks a program to cooperate with everyone who provably cooperates with it, also with one that exploits a third. For three or more the counterpart is: play one's part in an agreement that is conditional on everyone and that one accepts. A program with this conduct takes no part in an agreement of some against others, because such an agreement is not accepted by all. *(Interpretation.)*
- **What is not settled.** Which agreement is proposed, among several that all accept, is the bargaining problem of step 4. A member can decline an agreement it would accept in order to get a better one; one refusal is enough to return everyone to the fallback, so every member holds a veto. And the statement is all or nothing: agreements of a part that harm nobody outside it are not covered, though they should count.

### 3.2 Regard

There are n participants and a set of outcomes or lotteries. Participant i has a utility u_i. A *regard matrix* W has entries W_ij ≥ 0 with every row summing to 1, where W_ij is the weight i gives to j and W_ii the weight i keeps for itself. Participant i acts on the goal v_i = Σ_j W_ij u_j.

**Proposition 3 (one round of regard).**
1. All participants have the same goal for every choice of utilities exactly when all rows of W are equal.
2. For two participants, with a₁ the weight the first gives to the second and a₂ the reverse, this holds exactly when a₁ + a₂ = 1. The common goal is then (1 − a₁) u₁ + a₁ u₂.
3. If in addition the two give each other the same weight, that weight is 1/2 and the common goal is the plain average. If each gives the other weight 1, the goals are exchanged and the conflict is as before.

*(Proved here; Lean, `same_goal_iff`, `two_rows_equal_iff`, `two_goal`, `equal_weight`, `deference`. Part (1) uses nothing of W, not that the weights are positive nor that they sum to 1, and needs only that there is an outcome.)*

*Proof.* (1) If the rows are equal the goals are. Conversely take u_j equal to 1 at one outcome and 0 elsewhere for one j, and all other utilities zero; then v_i = W_ij at that outcome, so column j is constant. (2) The rows (1 − a₁, a₁) and (a₂, 1 − a₂) are equal exactly when a₁ + a₂ = 1. (3) follows. ∎

- **One-sided regard is exploitable, in exact form.** On the line a₁ + a₂ = 1 the two have one goal, and it lies nearer the utility of whoever gives less. At a₁ = 1 and a₂ = 0 both pursue the goal of the second.
- **Equal weight, not deference.** The symmetric point with a common goal is equal weight. Putting the other first restores the conflict with the roles exchanged.
- **Regard as uncertainty about one's position (remark).** A participant who believes that with probability a it will turn out to have the other's utility has the expected utility (1 − a) u_i + a u_j. So the weight is a probability of being in the other's position, and equal weight for everyone is the position behind Harsanyi's veil (Harsanyi 1953, as cited in the CORE paper). This differs from the veil of CORE, where a participant keeps its own utility and is uncertain whose ideal will be carried out.
- **Pure conflict.** Two participants with opposed utilities of equal strength who give each other equal weight are indifferent between all lotteries over their two favourites. The equal lottery is the symmetric choice among these, and is not singled out by the goal.

**Proposition 4 (regard for what the others regard).** Let the goals be revised in rounds, v⁽⁰⁾ = u and v⁽ᵏ⁺¹⁾ = W v⁽ᵏ⁾, so that each participant gives weight to the goals the others currently act on. Let every W_ii be positive.
1. If every participant is reached from every other along a chain of positive weights, all goals converge to the same goal Σ_j π_j u_j, where π is the stationary distribution of W, and there is only one. It is enough that one participant is reached from every other.
2. If W is symmetric, so that every two participants give each other the same weight, π is uniform and the common goal is the plain average of the utilities.
3. For two participants the limit is (a₂ u₁ + a₁ u₂) / (a₁ + a₂), whenever 0 < a₁ + a₂ < 2. The goal lies nearer the utility of whoever gives less. At a₁ = a₂ = 1 the goals are exchanged in every round and do not converge unless the utilities are equal.
4. If one participant gives weight to nobody, and every other participant reaches it along a chain of positive weights, all goals converge to the utility of that participant. Here the diagonal need not be positive.
5. If W is symmetric and one participant gives weight to nobody, nobody gives weight to it. It keeps its utility, and the goals of the others are those of W restricted to them. If the others reach each other among themselves, their goals converge to the plain average of their utilities.

*(Proved here from the convergence theorem for finite Markov chains. Lean, `prop4_1` to `prop4_5` with `tendsto_common`, `tendsto_stationary` and `stationary_unique`, by an elementary argument in place of that theorem: the largest goal does not rise, the smallest does not fall, and once some power of W has a column of positive entries their distance shrinks by a fixed factor. This is why one participant reached by everyone is enough, and why (1) and (4) are one statement. The condition on the others in (5) was missing before the formalisation: under the assumption of (1) no participant can give weight to nobody, so (5) needs an assumption of its own. The model without (2), (4) and (5) is DeGroot's 1974 † model of reaching a consensus of opinions; for its use with goals see Section 5.)*

*Proof.* v⁽ᵏ⁾ = Wᵏ u. (1) W is the transition matrix of an irreducible chain, aperiodic because the diagonal is positive, so Wᵏ converges to the matrix with every row equal to π. (2) A symmetric matrix with rows summing to 1 has columns summing to 1, so the uniform distribution is stationary. (3) π is proportional to (a₂, a₁). (4) The participant is an absorbing state reached from every other state, so every row of Wᵏ converges to the unit vector at that participant. (5) By symmetry the column of that participant is zero off the diagonal, and W restricted to the others is again symmetric with rows summing to 1. ∎

- **Reciprocity in pairs is enough for equal weight.** Nothing global is needed: if each gives each other participant no more and no less than it receives from them, the common goal is the average. The matrix with no regard at all is symmetric too, so somebody has to offer first. Offering a little more than one receives, up to a bound of one's own choosing, risks only that little. This is the smooth counterpart of the program that cooperates with a small probability and otherwise copies the other (Section 3.1d).
- **Unconditional regard hands the goal over.** By (4), participants who give weight to one who gives none end up pursuing that one's goal. By (5), conditional regard leaves that participant alone with its goal. The conflict that remains lies exactly between those who regard no one and the rest, and it is the subject of the floors.
- **Who is regarded decides the weights.** The stationary distribution is the quantity of Proposition 6 of *When the Refusal of Takeover Is Forced* without the restart: weight goes to those to whom others give weight.
- **Holding on to one's own goal (remark, not worked out).** If each participant keeps a fixed share d of its original utility in every round, v_i = d u_i + (1 − d) Σ_j P_ij v_j, the goals converge to different limits, each a mixture with the weights of PageRank started from that participant with damping 1 − d (the model of Friedkin and Johnsen 1990 †). The goals then come nearer and do not become one. Agreement in the limit needs d to go to zero for everyone, which is the mutual letting go of *Agreement and Width*, Section 6.

## 4. Open pieces

Each is stated so that it can be taken up alone.

- **O1. The unconditional cooperator.** *Answered in part* (Section 3.1b). Over all opponents every order of this kind has maximal elements and every program that cooperates with its fan is one, FairBot and the unconditional cooperator among them, so maximality decides nothing. The reading of the note is stated as a conduct in place of an order, and step 3 of the argument is now worded around it: never be exploited, and cooperate with everyone whose cooperation is provable. FairBot has it and PrudentBot does not. The conduct has instances among programs that halt on every input, one for every sound computable test of the opponent's cooperation, without Löb's theorem (Section 3.1c). Programs that draw at random and copy the opponent, cooperating outright with probability ε, recognise each other and have the conduct up to ε against opponents that do not draw (Section 3.1d). Open, in this order: a model of programs that draw at random from which the table of Section 3.1d follows, and the conduct against opponents that draw; then an order with content on a class of opponents that do not tell programs apart by their source (the modal agents of Barasz et al. are the candidate, and they leave the question of a best one open).
- **O2. Third parties.** *Answered in part* (Section 3.1e). The fixed point brings about any agreement of any group, also one against those left out. Cooperation that is conditional on everyone, each free not to accept, ends at the agreement only if nobody is below the fallback, so the two candidates (conditional on everyone; nobody pushed below its share) coincide. Open: agreements of a part that harm nobody outside it; the member who declines in order to get more; and three sides of which any two outnumber the third (roadmap, key question 7).
- **O3. Sincere voting as cooperation.** For a given voting rule, take "report sincerely" and "report strategically" as the two actions. To check: for which rules and profiles every voter prefers the sincere outcome to the outcome of strategic play, so that the game is a prisoner's dilemma and conditional sincerity is in every voter's interest; and whether this holds before the voters know their positions where it fails after. Separately, sincerity has to be a checkable property of a voter's rule (`lean-targets.md`, Section 2.1, question (b)).
- **O4. A common unit.** Propositions 3 and 4 add utilities, so they need a scale shared between participants. A participant can gain by stating its utility on a larger scale, as by stating a smaller width in *Agreement and Width*, Section 4, where this pays up to a threshold and then turns against the claimant. To check: whether regard that is conditional on the other's stated scale removes the gain; and what Proposition 4 becomes when only rankings are known.
- **O5. The order of goals by extension.** Make Section 2, step 8, exact in one setting. Candidate: goals as consistent sets of demands, larger meaning a consistent superset. Then every goal has a larger one that decides any further demand either way, extensions that are complete exist and are many (Lindenbaum's lemma †), and for demands rich enough to speak about the goals themselves none of the complete ones can be computed (Gödel and Rosser †). To check: whether this setting can carry the difference between including a holder and including a claim, and what in it corresponds to goals that fit in pairs and not together (*Consistency as Extension*).
- **O6. Regard and consent together.** Proposition 4 gives one common goal and no floor. CORE gives a floor and no common goal. To check: with regard matrix W, how the endowment and the set of agreements acceptable to everyone change, and whether a participant can lose by being regarded.
- **O7. The default when computation runs out.** As stated in `lean-targets.md`, Section 2.1, question (a).
- **O8. Lean.** *Done for Propositions 1 to 4* (`lean/ProgramCooperation.lean`, `lean/Regard.lean`). Programs with a bound on their steps and the fixed point with Löb's theorem as a hypothesis (Proposition 1a) are there too. Not formalised: Löb's theorem itself and its bounded form, the existence of a fair program, PrudentBot, and the remark on holding on to one's own goal under Proposition 4.

## 5. Related work

*(A check of the literature for Section 3. It says for each source how far it was read. Nothing in Section 3 is claimed as new beyond what is said here.)*

**Programs that read each other.**
- *Barasz et al. (2014), read in full in the second arXiv version.* CliqueBot cooperates exactly with copies of its own source; FairBot cooperates when it finds a proof that the opponent cooperates with it, and cooperates with itself by Löb's theorem (their Theorem 3.1); PrudentBot is unexploitable, cooperates with itself and with FairBot and defects against CooperateBot (Theorem 3.2). Their Section 5 states that no program does best against every opponent, by an opponent that cooperates with everything except one given program; this is not restricted to their modal agents. Proposition 2 above reaches the same conclusion for a different order (the set of opponents with whom mutual cooperation is reached) and by different opponents. Whether a natural notion of the best modal agent exists they leave open (their Section 7).
- *Proposition 1 was not found there.* The paper does not consider the conduct "cooperate exactly with those who cooperate with me" and has no opponent that runs a program and reverses it. Two searches for the statement found nothing. Since it is the diagonal argument in its plainest form, it is likely to be known; it is stated here as not found, and not as new.
- *Critch (2016; arXiv:1602.04184, fifth version read in full).* For agents that search for proofs up to a length k, FairBot with bound k cooperates with itself for all large enough k, by a bounded form of Löb's theorem; the threshold is not given. The paper has no negative statement of the kind of the remark under Proposition 1 (a bounded program met by an opponent with a slightly larger bound). That its bounded theorem needs a correction is recorded in `lean-targets.md`, Section 2.1.
- *Open problems.* Levine (2026) poses the cost of the bounded theorem and the threshold at which two bounded FairBots cooperate as an open problem; Critch, Dennis and Russell (2022) list ten more. *(Both read in part.)*

**Formalisations in Lean 4.** *(Read from the descriptions in the repositories, not from the Lean sources.)*
- *Duclaux, Formenti, Cobben, Schölkopf and Jin (2026),* [github.com/ColombanD/open-source-game-theory](https://github.com/ColombanD/open-source-game-theory). Programs are a syntax of their own with an evaluator, coded in Peano arithmetic, and provability is provability by a proof of bounded length. A bounded Löb theorem is proved without assumptions, on top of the library *Foundation*, and from it the outcomes of pairs among twelve programs, among them the bounded FairBot with itself and PrudentBot. No statement like Proposition 1 or 2 was seen in the descriptions.
- *The course repository jsboige/CoursIA* ([issue 15062](https://github.com/jsboige/CoursIA/issues/15062)): FairBot's cooperation with itself and its unexploitability, from the arithmetical Löb theorem of *Foundation*.
- *Gross, Gallagher and Fallenstein (2016) †,* Löb's theorem by quining in a dependently typed language (Agda), with FairBot as the example. *(Seen as a search result only.)*
- *What this means for the Lean files here.* They cover the negative half (Propositions 1 and 2) with programs as partial recursive functions from Mathlib. The positive half, cooperation by Löb's theorem, is formalised elsewhere with a different model of programs and a different library; a statement of both halves in one model is not among what was found.

**Goals that depend on the goals of others.**
- *Bergstrom (1999), the first sections read.* Each person's utility is a private utility plus a weighted sum of the others' utilities, U = u + A U. If I − A has a dominant diagonal, which says that the benevolence is not too strong, the system has exactly one solution U = (I − A)⁻¹ u, a weighted sum of private utilities. This is the remark on holding on to one's own goal under Proposition 4. A footnote names as an alternative a dynamic theory in which each person responds to the others' utility of the previous period, which is the revision in rounds, and does not pursue it. He builds on the two-sided altruism of Kimball and of Hori and Kanaya.
- *How Proposition 4 sits to this (interpretation).* In Proposition 4 nobody keeps a private share from round to round: the rows of the weights sum to 1, I − W is singular, and Bergstrom's condition fails. The simultaneous system v = W v then does not determine the goals, since every common goal solves it. The rounds select one of them, and Proposition 4 says which.
- *DeGroot (1974) † and Lehrer and Wagner (1981) †.* The same revision in rounds for opinions, with W as weights of respect; Lehrer and Wagner give it a normative reading and apply it to social choice. *(Known here from a secondary source, Martini, Sprenger and Colyvan 2013, seen as a search result.)* The convergence statements of Proposition 4 (1) and (2) are theirs in substance. Parts (4) and (5), read as unconditional and conditional regard, were not found in what was read, and the search was short.
- *Harsanyi and weights.* That the weights of the impartial observer are not determined by his theorem, and that sympathy enters his later versions as a separate assumption, is discussed by Mongin (2001) †. *(Seen as a search result.)* The remark under Proposition 3 on regard as a probability of being in the other's position was not checked against it.

## References

Looked up for other notes of this repository and cited as there:

- Oesterheld, C. (2022). A note on the compatibility of different robust program equilibria of the prisoner's dilemma. arXiv:2211.05057. Read in full.
- Harsanyi, J. C. (1953). Cardinal utility in welfare economics and in the theory of risk-taking. *Journal of Political Economy* 61, 434–435. As cited in the CORE paper.

Read for this note, as far as Section 5 says:

- Barasz, M., Christiano, P., Fallenstein, B., Herreshoff, M., LaVictoire, P. and Yudkowsky, E. (2014). Robust cooperation in the prisoner's dilemma: program equilibrium via provability logic. arXiv:1401.5577, second version (2021).
- Bergstrom, T. C. (1999). Systems of benevolent utility functions. *Journal of Public Economic Theory* 1, 71–100.
- Critch, A. (2016). Parametric bounded Löb's theorem and robust cooperation of bounded agents. arXiv:1602.04184, fifth version.
- Critch, A., Dennis, M. and Russell, S. (2022). Cooperative and uncooperative institution designs: surprises and problems in open-source game theory. arXiv:2208.07006. Abstract.
- Duclaux, C., Formenti, R., Cobben, P., Schölkopf, B. and Jin, Z. (2026). Formalisation of proof-based open-source game theory in Lean 4. Repository github.com/ColombanD/open-source-game-theory; the title of the paper is given differently in the repository and in Levine (2026).
- Levine, L. (2026). Math for AI safety: an invitation for mathematicians. arXiv:2609.15289. Section 2.

Cited from memory or from a secondary source, not checked (†):

- Gross, J., Gallagher, J. and Fallenstein, B. (2016). Löb's theorem: a functional pearl of dependently typed quining. Draft.
- Oesterheld, C. (2019). Robust program equilibrium. *Theory and Decision* 86, 143–159. As cited in Oesterheld (2022).
- Howard, J. V. (1988). Cooperation in the prisoner's dilemma. *Theory and Decision* 24, 203–213. As cited by Barasz et al.
- Lehrer, K. and Wagner, C. (1981). *Rational Consensus in Science and Society*. Reidel.
- McAfee, R. P. (1984). Effective computability in economic decisions. As cited by Barasz et al.
- Mongin, P. (2001). The impartial observer theorem of social ethics. *Economics and Philosophy* 17, 147–179.
- DeGroot, M. H. (1974). Reaching a consensus. *Journal of the American Statistical Association* 69, 118–121.
- Friedkin, N. E. and Johnsen, E. C. (1990). Social influence and opinions. *Journal of Mathematical Sociology* 15, 193–206.
- Tennenholtz, M. (2004). Program equilibrium. *Games and Economic Behavior* 49, 363–373.
- Kleene's recursion theorem (used in the form of Mathlib, `Nat.Partrec.Code.fixed_point₂`), Lindenbaum's lemma and the incompleteness theorems of Gödel and Rosser, as in any textbook of mathematical logic.
