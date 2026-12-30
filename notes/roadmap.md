# Roadmap: Impossibility, Self-Reference and Collective Choice

*Status overview of the work in progress, December 2026. It follows the outline of `OVERVIEW.md`: Section 1 says what matters most now and what can be finished soon; Sections 3 to 5 go through the threads under the overview's headings, each with what is open first and what is in hand after it. All documents named here are drafts. Where a statement is checked in Lean this is said; the files are indexed in `lean/README.md`, and what is still to be formalised is in `lean/roadmap.md`. The alignment argument has a roadmap of its own, `notes/alignment/roadmap.md`, organised in the same way.*

## 1. What matters now

### Key questions

These decide the shape of the whole. Each entry gives the question, what is answered and where, and what is open; the results, with their proofs, limits and status in Lean, are in the notes named. Three questions that are precise enough to hand to someone outside are written out in `notes/open-problems.md`: the convergence under K1, the existence of maximal lottery-lotteries (answered in its main part) and, apart from the key questions, apportionment for four states. The alignment roadmap takes up K1 and K2 from its side and has further key questions of its own (Section 4 there).

**K1. Does a strategic attractor exist, and under which conditions?** Honest reports of utilities would be ideal and invite exaggeration. Is there a state, be it a poll, a profile of reports or a lottery, that strategic play reaches and does not leave, and what is lost there? Existence is no longer the open point.
  - *Where play rests.*
    - Under the leader rule with remembered polls the play is fictitious play of the game of majority margins, and the frequencies of the leaders approach the maximal lottery for any number of candidates (*The Leader Rule with Memory as Fictitious Play*). For a neighbouring play this holds with a rate in all cases (*Who Can Compute Whom*, Proposition 5).
    - Every assumption of that play is needed. What held throughout is that no candidate leads whom everyone ranks below another (*The Leader Rule without Its Assumptions*).
    - A lottery can be the resting state without a list of all polls, if the draws come from where the urn is heading (*An Urn with K Draws*, Section 5).
    - Reports at rest against all coalitions are on the sincere Condorcet winner or, for the maximal lottery with three candidates, on the uniform lottery (*Where Strategic Reports Can Rest*).
    - With noise in the form of a strictly convex penalty there is always exactly one resting lottery, close to a maximal one when the noise is small, and the urn of two draws then comes to rest (*What Smoothing Keeps of the Maximal Lottery*, Propositions 1 and 2 and Section 8).
    - With exact best replies under approval the play is about level with the maximal lottery in welfare (*Strategy and the Maximal Lottery*; computed).
    - A self-confirming poll exists for every profile in a smooth model. For approval with three candidates it usually is a single poll with a leader; with uniform values the maximal lottery is the limit of what voters believe about ties, where all three stay in contention (*Self-Confirming Polls as Fixed Points*). Polls can rest under other methods too (*The Smooth Model across Methods*).
  - *What is lost.*
    - *Rankings alone, done.* Every maximal lottery loses at most half the utility scale per voter, which is sharp. Without memory, or with a memory of a fixed number of polls, there is no such bound (*Bounds on the Loss from Rankings*).
    - *Approval.* The loss of the leader is bounded by how likely it is to tie with the best candidate. The honest poll can be a bad one at which exact play stays (*What a Leader Can Lose under Approval*).
    - *Plurality and instant runoff* (*What Decides the Loss: Plurality and Instant Runoff*). Plurality can lose nearly the whole scale. Instant runoff is not pursued further, since the bounds are case analysis for one method.
    - *Ties of three.* Voters who take a race of three as one thing (*Ties of Three*; *The Rule of the Mean with Memory*). No first poll is always good for them.
  - *Open.*
    - Away from the leader rule, and for exact play: what decides between resting, cycling and locking on one candidate.
    - The self-confirming polls of the smooth model beyond approval with three candidates and beyond uniform values, and whether the walk of polls reaches them. Whether the resting states of exact play are maximal lotteries of some altered comparison, which for the smooth model they are not in the plain sense.
    - Bounds: how much can be lost where no start helps; whether a self-confirming approval poll reaches 1 − 1/(m − 1)²; the smooth model, whose errors differ between candidates; the exact play with memory; an independent challenger and a weight on the challenger and the less liked front-runner.
    - Ties of three: more than three candidates; who wins in a tie of three; errors that go together between candidates.
    - Where strategic reports rest when the rule is the maximal lottery with noise; only the gains of a single voter are bounded.
    - The urn: a finite one, and voters who answer the trend strategically.
    - A rate in rounds under the leader rule when four or more candidates form one strong component; every computation shows 1/√t. A gap in a result whose content is clear; it comes last.

**K2. Delegation across levels, for unanimous agreement and for CORE.** Majority decisions do not compose across levels of delegation. The lotteries that do are classified, with the random ballot as the only neutral one (thread E). Does agreement by consent above a proportional share compose?
- *Answered for two levels, and for more as far as stated* (*Consent across Levels of Delegation*). Unanimity with a fixed default gives the same result under every division into groups. Consent composes when a group passes on what all its members accept, and loses agreements when it passes on a decision. For CORE's one-shot variant the endowment is the same under every division, and holdings are the endowment plus the groups' surpluses weighted by their shares plus the surplus at the top. Groups have to count by size.
- *Open.* With the sequential variant among the groups, the floor against rational others; the same floor for three or more levels; what a group ends with under a given rule of choice among the agreements of the whole; what the drift of a body by passing seats does to the agreements of smaller groups (thread T4 of the alignment roadmap).

**K3. The link between contextuality and undecidability as a theorem** (threads C and D). The working conviction of the project is that the obstructions are one paradox met in different ways, and nothing should be built on that until it is a statement. Wanted was one statement that covers the loops of *Cycles and Twists* and the diagonal of *Walls and Strategy*.
  - *Answered for single loops* (*Loops inside a System*). A loop has a global section exactly when some system of programs contains one that goes once around the loop on the diagonal, and it can be run exactly when some system follows it row by row. So a contextual loop is one that systems can follow row by row and none on its diagonal. The Liar loop gives the undecidability of halting, and the loop with an edge chosen by the opponents the strategist's diagonal. The geometric picture, with a dictionary to the notes and its tests, is in *The Line and the Circle*.
  - *Beyond single loops.* The Gibbard–Satterthwaite theorem from the winding, in one chain to the diagonal, and general game forms with three outcomes (same note, Sections 9 and 9a). Lotteries as common resting points, with an exact criterion against a rational opponent (Sections 10 and 10a). More than three alternatives (*How Cycles Compose*). Runs of a loop, probabilistic models and grounds (*Runs, Models and Grounds of a Loop*). Products of loops (*Flat Squares*).
  - *Open.* Ties between glued cycles. For game forms, rankings with ties and the diagonal for equilibria. For lotteries, a condition on the form alone. For runs, which lottery a run approaches as a function of what each stage answers; programs that are not given by a response, that draw at random in general, or whose bounds count steps; three or more programs. For products, channels on every step, products of spheres, and the constant for games.

**K4. Consistency and independence of irrelevant alternatives** (thread A). How do conditions over electorates and over agendas relate?
- *Answered in a first form* (*Electorates and Agendas: Two Directions of Gluing*). Each condition has a full form and a weak one. Both in full leave the rules that follow the first present voter of one order. Arrow's theorem is agendas in full with voters weakly, the theorem of Young and Levenglick the reverse. For lotteries and four or more alternatives, both in full leave the draw of a voter by fixed weights, with the random ballot as the only anonymous one.
- *Open.* Three alternatives with four or more voters; which rules the corner of Young and Levenglick has besides its two known families; the place of consistency with respect to clones.

**K5. One frame for the obstructions, with its analogies made into statements** (threads B, C and D; continues K3). What the obstructions are cases of is proposed in two notes: *Agreement between Views*, in which a view that takes itself in pays with an outside or with a hole, and *Where the Fixed Point Goes*, in which a fixed point that a theorem no longer forces lies at infinity, in a hole, in a jump, or is not common to a family. The task was to turn each likeness into a statement. It is set aside in this state; readings remain readings, and each note lists its own tests.
  - *What the frame has.* One lemma for a point left in place (*Loops of Relations*, Section 5). The table by the assumption that fails, added points as one construction, and the family without a common fixed point as a statement on bets (*Where the Fixed Point Goes*). Constraints and what they leave (*Agreement between Views*, Sections 2a and 2b). The loss, the price and the translations between loops (*Numbers on Loops*). One table of tests beyond loops, by what a certificate needs (*More than Loops*). What amplitudes hold on the loop of three contexts (*What Amplitudes Hold*). The adversary as a family (*Loops of Relations*, Sections 5 to 5c; *Loops inside a System*, Sections 10 to 10b). What has to be forgotten for views to fit, for one-to-one steps and for majorities (*Widening until It Fits*; *Widening the Majority Cycle*).
  - *What it lacks.* A number for families that do not commute. For obstructions that are neither loops nor sums, such as the three arms at eight voters, anything in place of a monodromy or a total. The readings that join the two notes are not statements.
  - *Left open, none of it pressing.* Amplitudes beyond three contexts. Degrees in the count (*Where the Fixed Point Goes*, test 8). Lawvere with two topologies (test 5 there). The frame turned on itself and the calculus of indications (*Agreement between Views*, tests 4 and 7). An exact condition for two rational opponents. Whether triples decide the loss of every tournament. Orders that are not a line, the positivity of chances, and the number of roundings that Arrow's scenario needs from three voters on (*More than Loops*, Sections 8d and 8e).
  - *Where things are told once.* The ways out in *Where the Fixed Point Goes*, Section 3; the statements with their names in Lean in the dictionary of *The Line and the Circle*, Section 3; the model with its results in *Agreement between Views*, Section 3, and the survey of physics in its Section 10.

### Bridges between the threads

Places where two threads use one object. The aim is one way of approaching them in which the passages from one to another are statements; the frame for it is *Agreement between Views*. Most are answered.

- **The maximal lottery as a model of a loop** (K1 with K3). *Answered, with one qualification* (*The Maximal Lottery as a Model of a Loop*): it is left in place by a channel that depends on it, where in the other cases the channel is given beforehand. *Open:* whether the choice among several maximal lotteries meets an obstruction one level up, and the cross flow on a set of them of dimension two or more; the noncontextual fraction of this loop of stages; a statement that joins the maximal lottery to the loop of the Condorcet paradox itself, with the pairs as contexts; whether "a lottery that is its own model" is a case of the statement on programs applied to themselves (K3).
- **A point left in place, one level up** (K3, K5, thread B, K1). One lemma covers the loop, the renamings and the opponents' replies (*Loops of Relations*, Section 5). *Not answered:* the strategic case as a case of that lemma, since what acts there depends on the point. For games the division from a standpoint is known (Abdou and others 2022; Legacci and others 2024; *The Three Parts of a Game*, Section 6). *Open:* the same for standpoints that leave choices out, and whether the loop, the renamings and this division have one statement.
- **The diagonal of a family** (K5 with K1 and K3). *Answered* (*Loops of Relations*, Section 5b): the rows of the table are one definition, and naming the member by the lottery turns the fourth row into the third, where equilibria stand. *Open:* more than two sides.
- **"Above" and the tie** (thread C and K5 with *Equality of Voters and Alternatives*). *Answered for three alternatives* (*More than Loops*, Section 8f): the tie of a cycle is in the answer, at strict data, and the ties of the criterion are in the data. *Open:* four or more alternatives, where profiles with the same margins differ by more than reversal pairs.
- **Fixed points and their symmetries** (K5, with thread B). If everything moves but one point, what is the motion? *Answered:* when the way round a face leaves nothing in place, and the cut as the context that carries the monodromy (*Where the Fixed Point Goes*, Sections 3c and 3d). *Not answered,* the rows as relations between motions. To infinity: a turn becomes a slide as its centre recedes. Into a hole: the way round the hole is a new motion, and the space unwinds into a cover. Into a jump: a motion that stands alone becomes part of a continuous family, as negation becomes a half turn. Not common: the way round the face. To restate Section 5a there in this form, as the family of passages that keep each added point, and to say what remains of "symmetry" for passages that cannot be undone. Done when the table has a column for it, or the rows that do not fit are named.
- **A map inside the map** (K5, with key question 8 of the alignment roadmap). *Answered* (*A Map inside the Map*). *Open:* reactions with jumps; a translation to self-reference in logic, where uniqueness comes from Löb's theorem.
- **Degree as the common number** (K3, thread B, K4). *Answered* (*Runs, Models and Grounds of a Loop*, Section 4a): the degree and the turns are not one quantity, and it is known when they agree. *Open:* a number that separates shares from turns when the order is not kept.
- **What the other side can see** (thread D with A, and K2). *Answered, with the rational opponent outside* (*Loops of Relations*, Section 5c): floors, sections, local consistency and contextuality as cases of one game. *Open:* whether fewer than m − 1 rules do for four or more alternatives.
- **Electorates and loops** (K4 with K3). *Answered* (*Covers and Division*, Section 4a): the obstruction to consistency at eight voters is not a loop but a figure of three arms. *Open:* what such figures have in place of a monodromy or a total.

### Gaps in what is in hand

Found by reading every note against the others and against the Lean files. They are not new questions: each is a place where a statement above or in Sections 3 to 5 rests on less than its wording suggests. The notes say so at each place; `lean/roadmap.md`, "Open", has the full list of what Lean lacks, with the step and the size of each.

- *Where Lean has less than the note.* In `lean/roadmap.md` under "Open": Corollary 4 of *Self-Confirming Polls as Fixed Points* (K1); the coin rule for four and five alternatives, not planned (K4); the coefficients of Section 8 of *The Global Form* as degrees on faces (thread B); the rule of the hub on six voters (*More than Loops*, Proposition 13 (c)) and the second construction of *What Amplitudes Hold*, Proposition 3 (K5); the period and the shares of the leader rule in continuous time for three candidates (K1); and lotteries over lotteries with noise (*What Smoothing Keeps of the Maximal Lottery*, Proposition 8). Not listed there: *How Much Has to Be Let Go*, of which nothing is in Lean.
- *Resting on a search, without a proof.*
  - That below unanimity some electorates have no lottery that nobody can block (*Power and Rest with Lotteries*; a grid and a local search).
  - One rescue in the second round under instant runoff (K1; not pursued, see there).
  - That the methods at the frontier are not ordered (*The Smooth Model across Methods*; 40 profiles per setting).
  - That agreement on a line needs both members at the edges to be at least risk-neutral, for more than three members (*CORE and the Formal Results*, Section 3b).
  - For totally tight forms, the observation on absorbed lines and the position lemma, checked for three and four outcomes; the theorem does not depend on them.
  - That the set of maximal lotteries has the dimension of the nullity less one (*Equality of Voters and Alternatives*, Section 5), and that none of the ten profiles of the certificate at eight voters can be left out (shown), not that no smaller certificate exists.
- *Proved or checked for a fixed number only.* Where the general statement would carry weight; thresholds and examples are not meant.
  - Open for more, as questions for the notes: reports at rest on the uniform lottery under the maximal lottery, proved for three candidates, where with five the weights are products of margins (K1); the rate for a strong component of four or more under the leader rule (K1, "Open"); the pivot lottery and the tallies of one half at a self-confirming poll, three candidates (K1); ties of three and the rule of the mean, three candidates (K1); degrees in place of windings for five or more alternatives with more than two voters (K3, thread B); the rational diagonal from six outcomes on (thread D); all corners of Arrow's scenario as bounds from five voters on (K5); three or more programs that answer each other (K3); the rational floor for three or more levels and bargaining among three sides (K2); both conditions for three alternatives and four or more voters (K4).
- *Possibly new: what a search found.* Four statements of the notes on the frame were not found in print. The search is recorded in the notes at each statement; it read the papers named and did not go through everything that cites them, so "not found" is what can be said, and none of the four is to be called new without that qualification.
  - That the loss adds up over any two independent models (*Numbers on Loops*, Proposition 8 (c)). In print as a property of the quantity (Amaral and Terra Cunha 2017; Amaral 2019), with reference to Grudka and others (2014), who prove cases and conjecture it for a family; Horodecki and others (2015) ask for it as an axiom. A proof for any two models, or a counterexample, was not found. The proof here is checked in Lean.
  - That a translation between loops of one-to-one steps exists exactly when the target has no fewer contexts and closes whenever the source does (same note, Proposition 10). Not found: the frame of simulations (Abramsky and others 2019) treats no family of scenarios, and the work on wirings (Santos and others 2024) stays within one cycle. Checked in Lean for translations without constants.
  - The quadratic loss 2/(n² m) (same note, Proposition 7). For two values it is the ℓ₂ case of a formula of Amaral and Terra Cunha (2017) in other coordinates. For more values not found.
  - That two readings of one question of sharpness η differ with chance at most 1 − η² (*What Amplitudes Hold*, Proposition 2). For a two-level system it follows, at equal axes, from the conditions of Kunjwal and Ghosh (2014) for joint measurements of two unsharp questions, where it is not stated. For systems of any size and for the commuting case, not found.
- *Not settled between the notes.* Whether the theorem of Brandt, Dong and Peters at eight voters is for every Condorcet extension or for anonymous ones; the notes say both, and the check in Lean is for anonymous rules. Which condition "Moulin's condition" names in the table of *Equivariant Obstructions*, Section 5.

### Can be finished soon

- **The follow-up to the CORE paper** (thread G): every piece listed for it is done, notation and title are decided, and what remains is drafting.
- **The draft *Representative Consistency with Lotteries*** (thread E): its statements are now checked in Lean, apart from one corollary cited from Chambers, and it was waiting for that to be refined.
- **The drafts that are almost finished**, as far as their formalisation goes: see the section of that name in `lean/roadmap.md`.
- **Small items of the alignment threads**: listed in `notes/alignment/roadmap.md`, Section 4.
- **For the frame**: the third check on fixed points and their symmetries, the rows of the table as relations between motions.

### Longer, or open-ended

- **B.** Local rules for five or more alternatives; five and nine alternatives without neutrality; the lower stages for discrete rules.
- **C.** A counterpart of the Klein bottle gluing for four or more alternatives.
- **K5.** Set aside; what is left open is listed under the key question. If it is taken up again, a place to start is the figure of three arms at eight voters (bridges, "Electorates and loops"): its condition is Arrow's "not all equal" with one variable exchanged, and for Arrow's scenario the test by bounds and rounding is known. Whether the same test shows the three arms has not been asked.
- **D.** Whether forms with six or more outcomes need a common veto to lack a rational diagonal; randomised strategists against more than one rational opponent; sequential voting in random order.
- **H.** The open questions other than existence: the matching of polls, ranked methods with more than three candidates, a bound from the strategic count, the corners.
- **A, the double covering at eight voters** (*Covers and Division*, Section 4). A rule that depends only on the class of a profile needs 13 crosswise pairs, with or without participation, and eight of them hold a Condorcet cycle of three voters (computed). Open: whether rules on profiles rather than classes need as few, why the crossings gather at the cycles, and a proof of the lower bound without a search.
- **A, four alternatives** (*Consistency as an Extension Problem*, Section 3f). Whether one tie-break gives a neutral lottery rule with joins and participation at every size up to six, where the rule in Lean uses two; for five and more alternatives, whether a deterministic rule exists up to four voters.
- **B and K3, totals and degrees** (*More than Loops*, Proposition 13). Unanimity alone does not make the degrees add up to one; independence does, and so do at most four voters. For three alternatives the degree vectors of unanimous rules with small steps are now known for every number of voters (Proposition 13a): every degree is −1, 0 or 1, and the sum may differ from 1 modulo 6 only when at least three voters have degree 0. With five voters the sum can be 1, 0, −1, −2 or −5. Open: the number of independent totals, and four or more alternatives.
- **K1, the leader rule in continuous time** (*The Leader Rule with Memory as Fictitious Play*, Section 2). For three candidates in a cycle the play is periodic and shares the leads of each turn as the maximal lottery does. Open: four and more candidates, where a weighted sum of the distances below the leaders need not be constant.
- **K1, polls that stay separated** (*What a Leader Can Lose under Approval*, after Proposition 9). Shown for small normal errors when 3 s_r < 1 + s_x for every third candidate x. Where the closest rival lies above the middle between the leader and a third, the third's ties split between the two in the limit by κ = (2T_c − T_r − T_x)/(T_c + T_r − 2T_x), and the Condorcet winner need not keep the lead: in an electorate of three camps the third leads one poll in three, and loses 0.07 per voter there. Open: more than three candidates, and a condition on intensities sharper than the one stated there.
- **K1, ties of three in large electorates** (*Ties of Three*, Section 2). The binomial limit is proved without an estimate of the error, so how large an electorate must be is not known. Where the second is not expected to reach the level of the three, ρ₂ > 1, the cut is the leader rule in the limit (Proposition 1b, checked in Lean); the boundary ρ₂ = 1 is argued and computed, not proved.

### Closed or set aside

- **K2.** Answered in its main part, above; what remains is listed there.
- **A.** Done for three and four alternatives: whole electorates as contexts, which contain the covers by more than two overlapping sub-electorates, and the thresholds for four alternatives (thread A, above). What remains in A is what remains of K4.
- **E.** The part of independent use is done (independence of the grouping, classified). The rest of E is speculative and has no next step that is clearly needed; E is closed as far as this list goes.
- **F.** Settled for now, with a negative result.

## 2. The overall picture

The impossibility theorems of social choice share a common form with the Liar paradox, incompleteness and the halting problem: local pieces that each make sense fail to fit into a consistent whole, and every attempt to force a fit either produces a contradiction, imposes an arbitrary choice, or introduces chance. In current form (*Contextuality and Symmetry*, Section 3a, and the draft *Four Levels of Obstruction in Social Choice*), the obstructions sort into four levels:
- local inconsistency: no locally consistent model at all, for instance Young–Levenglick read for joint draws of winners;
- contextuality: locally consistent models without a global one;
- symmetry breaking: global solutions exist but none is symmetric, as in Arrow's theorem;
- consistency.

These are the levels of sheaf-theoretic contextuality with symmetry breaking added, and they match the bounded line, unbounded line and circle of *Cycles and Twists*, with one qualification: the unbounded line is contextual only possibilistically, and the probabilistic second level appears on the circle for tournaments that are not locally transitive.

The threads below develop different parts of this picture. They are grouped under the headings of the overview. Threads A and B carry the general description; the others are applications, special cases or speculative extensions.

## 3. How perspectives combine

### A. Consistency as non-contextuality (the heart)

**Claim.** Aggregation is a local-to-global problem in the sense of sheaf-theoretic contextuality, with sub-electorates (and, separately, subsets of alternatives) as contexts. The consistency criterion of voting is a gluing condition; demanding it at the level of winners amounts to assuming non-contextuality. Young–Levenglick, Moulin's no-show theorem and Arrow's theorem are then obstructions to gluing of different kinds, and Kemeny's rule is the case in which gluing holds for full sections (rankings) but fails after projection to a winner.

**Open.** What remains of K4, above. Covers by more than two overlapping parts and four alternatives are done.

**In hand.**
- *Condorcet against consistency.* Every Condorcet extension fails consistency at every profile without a Condorcet winner, by an elementary proof; consistency is convexity of winner regions (*Consistency as an Extension Problem*). The paradoxes and their patterns are in *A Map of Voting Paradoxes*.
- *Joining A and B.* Aggregation as a constraint network, with independence of irrelevant alternatives as non-contextuality. The solutions of Arrow's scenario are the dictators, and its empirical models exactly the mixtures of dictatorships. Conflicts without any solution are told apart from those without a symmetric one (*Contextuality and Symmetry*; *Four Levels*, Theorems 5 and 5′).
- *Electorates.* With electorates as contexts and winners drawn jointly, no Condorcet rule is consistent, and the failure is local. Relative to the renamings the scenario passes through all four levels as the electorate grows: level 4 up to two voters, 3 from three to seven, 2 at eight, 1 from nine. The certificates at eight and nine voters are known (*Consistency as an Extension Problem*, Sections 3b to 3d). With whole electorates as contexts there is no empirical model at eight voters either (Section 3e). For four alternatives deterministic rules exist up to four voters and lotteries up to six (Section 3f).
- *Gibbard–Satterthwaite as a scenario.* It sits with Arrow's theorem at level 3 (*Gibbard–Satterthwaite as a Scenario*).
- *The two directions.* K4, above.

**Documents.** *Consistency as an Extension Problem* (the current formulation); *Electorates and Agendas: Two Directions of Gluing*; *Contextuality and Symmetry*; *Gibbard–Satterthwaite as a Scenario*; *A Map of Voting Paradoxes*; *Two Kinds of Loop*; Sections 3–4 of *Cycles and Twists*.

### B. Where the symmetry goes (the question that follows)

**Claim.** Aggregation into a rigid total order must dispose of a fixed-point-free symmetry of the profile. The symmetry ends up in the output (a paradox), in the rule (a dictator, tie-breaker or agenda), or in a fixed point that is not a single alternative (a lottery). Incompatible combinations of criteria are different decisions about where it goes.

**Open.** (All in *Equivariant Obstructions*.)
- Local rules without Pareto. For every m ≥ 4 a local Pareto rule is a dictatorship (Theorem 17). With unanimity alone this holds for two voters (Proposition 14) and fails from m(m − 1) voters on (Proposition 18). How few voters are enough is open, and so is whether a local rule for m ≥ 5 can have two voters of non-zero degree (Conjecture 13).
- Five and nine alternatives without neutrality, for voter groups with neither a fixed voter nor a transposition, such as cyclic groups of prime order (mod-p Steenrod powers; Iriye on cyclic maps).
- The lower stages for discrete rules with four or more alternatives; an equivariant form of positivity.

**In hand.**
- *At a single profile.* A neutral rule must send each profile to an output fixed by its stabiliser, and the three placements are the cases "an admissible fixed output exists", "only an inadmissible one exists", "none exists". Known theorems are classified by placement (*Where the Symmetry Goes*).
- *Equality of voters and of alternatives.* The Equality Criterion excludes every unanimous fully independent lottery and every strategy-proof Pareto-optimal one (*The Equality Criterion and Reversal*). Together with independence of clones it can be had except at ties. Of fifteen common rules on strict rankings only ranked pairs and Schulze pass; maximal lotteries, approval and score voting pass with suitable tie-breaks (*Equality of Voters and Alternatives*).
- *The global form.* Arrow's and Gibbard–Satterthwaite's theorems as degrees along loops, integer for rules and real for lotteries; for strategy-proof lotteries the negative degrees measure contextuality (*The Global Form*).
- *The stages.* For three alternatives the symmetry problem taken apart by equivariant obstruction theory; from four alternatives on, a continuous unanimous rule symmetric under a voter group exists exactly when the group fixes a voter, with neutrality needed only for five and nine (*Equivariant Obstructions*, Theorem 7). Its relation to Chichilnisky (1996), Juárez-Anguiano (2024) and Chèze is stated there.

**Documents.** *Where the Symmetry Goes*; *Contextuality and Symmetry*; *The Global Form*; *Equivariant Obstructions*; *The Equality Criterion and Reversal*; *Equality of Voters and Alternatives*; Section 4 of *Walls and Strategy*; the draft *Four Levels of Obstruction in Social Choice*.

### C. Cycles and twists

**Open.** K3 and K5, above; a counterpart of the Klein bottle gluing for n ≥ 4 (open problem 1); review by a reader from topology or social choice.

**In hand.** The integer winding obstruction of Condorcet cycles against the parity obstruction of the Liar; the seam of the Klein bottle as the place of non-orientability; for more than three alternatives the space on all comparisons at once (*Cycles and Twists*). Sections of a loop as fixed points of its monodromy, with the strategic diagonal as the case of an edge chosen by an adversary (*Loops of Relations*). The common statement for single loops (*Loops inside a System*; K3).

**Documents.** *Cycles and Twists*; *Loops inside a System*; *Loops of Relations*; *The Switch Between Fixed Point and No Fixed Point* (literature for the common statement).

### E. A ladder of lost properties

**Open.** A form of grouping dependence for deterministic rules, and any use of the upper rungs. Refining the draft *Representative Consistency with Lotteries*.

**In hand.** The normed division algebras as a frame for successive breakdowns: ordering, commutativity, associativity. This is speculative, except for two parts. The dimensions of the algebras are those of the space of ballots at two, three, five and nine alternatives, where Adams' theorem decides which continuous rules exist. And the rules that give the same lottery under every grouping of the voters are classified: the priority rules and a one-parameter family around the random ballot, which is the only neutral one (*Consistency as an Extension Problem*, Section 3g; the draft). The deterministic rules are those of Chambers (2008); the lottery rules were not found in the literature.

**Document.** *A Ladder of Lost Properties.*

## 4. Strategy and undecidability

### D. Strategy as a halting problem

**Open.** Whether a form with six or more outcomes needs a common veto to lack a rational diagonal; veto procedures; a hand proof for the totally tight forms beyond three outcomes; randomised strategists against more than one rational opponent; sequential voting in random order with private preferences.

**In hand.** The dichotomy between dictatorship and non-computable best replies, with its lottery version (*Walls and Strategy*, Theorems 3 and 6), also without a bound on the length of the procedure if every play ends (*What Cannot Be Defined from Inside*, Section 6; the draft *A Shared Goal Cannot Be Defined from Inside*); the diagonal lemma is in substance Canning (1992). For two players every form that is not tight and every totally tight one has a rational diagonal (*The Rational Diagonal on Totally Tight Game Forms*; the searches for more than three outcomes are not in Lean). Some tight forms with a common veto have none, for every number of outcomes from three on, and up to five outcomes a common veto is necessary (*A Tight Form without a Rational Diagonal*).

### H. Strategic information

**Claim.** Below the frontier described by the impossibility theorems, methods can be ordered by the information their ballots carry when every voter follows the same strategic rationale, in a best and a worst case.

**Open.** K1, above, and the questions of the README of `notes/strategy/strategic-information/`, Section 7: what replaces a self-confirming poll in a corner without one; which matching of polls the order should rest on; ranked methods with more than three candidates; a bound, computed from the strategic count, on the error of every rule that reads it; under which beliefs the order of ties holds, and which polls with a clear leader can be at rest.

*Sincerity near ties.* Is there an agreement on honest voting that voters would reach? In the cases computed it is accepted by everyone only at exact ties, whatever the ballot, and vaguer beliefs give an incentive to honesty back (*Cooperation and Regard*, Section 3.3; *The Smooth Model across Methods*, Section 6a). To check: whether, under uncertainty, every voter prefers the outcome of sincere ballots to that at a resting poll, and whether the gain from agreed sincerity follows the order of this thread.

**In hand** (`notes/strategy/strategic-information/`).
- Under a shared poll strategic plurality reveals one pairwise count and strategic approval the whole row of the leader (*Plurality and Approval under a Common Rationale*).
- The comparison has two stages: what ballots and count can carry, and what the strategic count keeps. Best replies are vertices of the ballot polytope, so a change of ballot design matters only if it adds vertices.
- The bounds form a ladder: one comparison, the leader's row, the whole majority relation. Each level takes uncertainty in the voters' beliefs (*Limits from Statistics and Coding*).
- Reinforcement confines a method to counts of totals, hence to the second level at most (*Bounds from Criteria*).
- In a smooth model plurality is far behind approval, Borda, instant runoff and BTR-plurality, and those are not ordered. Among the methods on the top level no order was found, and none is looked for (*The Smooth Model across Methods*).

## 5. What can be built

### G. Positioning consensus with a random fallback

**Open.** What remains of K2, above. Drafting the follow-up to the CORE paper, for which everything listed is in hand and notation and title are decided (*Outline of a Follow-up to the CORE Paper*). Then its open questions: a closed form of the floor below the endowment; the game in which one member proposes an outcome, with private ideals; polls of many strategic voters with a fall-back.

**In hand.**
- *The fallback.* The uniform random ballot is singled out from strategy (Gibbard, Hylland) and from aggregation (*Four Levels*, Theorems 5 and 5′), but not by electorate conditions alone. It avoids the strategic regress at the cost of efficiency; deliberation recovers efficiency and carries the regress. This is exact for deliberation as a finite game form, not for open deliberation.
- *The mechanism* (*CORE and the Formal Results*, Sections 2 to 3i). The draw as a martingale, holdings as the endowment plus the surpluses of the groups, when the floor equals the endowment, the mean rule and safe agreements, the call as a game, private ideals, and what a false position can do. The CORE paper itself stays a standalone introduction.
- *Widths.* How tightly positions are held decides how far the draw is revealed before the group acts (*Agreement and Width*; *Order from Splits*).
- *Between a vote and the lottery.* A poll whose result stands unless a share of the voters calls for the random ballot (*A Poll with a Fall-back*; *Calling against a Vote*).

**Documents.** *CORE and the Formal Results*; *Outline of a Follow-up to the CORE Paper*; *Agreement and Width*; *Consent across Levels of Delegation*; `papers/CORE.md`.

### F. Applied: rules weighted by measured inconsistency

A voting rule combining a gradient signal (score differences) with pairwise margins, weighted by the measured local inconsistency of the pairwise data (curl on triangles). Tested in the Ballot Front Finder Lab, with a negative result. Weighting by Hodge curl loses Condorcet winners even without any majority cycle, because curl is cardinal and the Condorcet property ordinal: transitive triangles circulate too (honest Condorcet efficiency 88.8 against 91.3 for Smooth-MM-D; under full strategy WME\* 90.9). Re-deciding only the part of a margin that a majority cycle contests (the smaller of the margin and the strongest beatpath back) is Condorcet-consistent, but then it can differ from Smith//Score only in elections without a Condorcet winner, and it ties with it. Under strategy the lever is exaggeration: a per-voter clip on score differences helps, and widening the clip lowers WME\* steadily without raising VSE\*. What resists strategy is bounded influence per voter, not an acyclic second signal. Under full strategy all good methods sit just below "Condorcet winner, else utility winner"; finer distinctions wait on the lab's strategy model.

### The alignment argument

Which part of the alignment question these results can make precise, and the threads T1 to T7 that follow from it, are set out in the working note *Towards a Mathematics of Alignment: Roadmap* (`notes/alignment/roadmap.md`). Results and open problems from outside the repository that bear on those threads, with possible targets for formalisation, are collected in *Outside work and possible Lean targets* (`notes/alignment/lean-targets.md`). That roadmap follows the same outline: the argument step by step with the status of each step, its own key questions and what can be finished soon (Section 4 there), and the threads T1 to T7.
