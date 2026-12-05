# A Table of Conflicts by Level and Exit

*Working note. It collects the known incompatibilities of social choice that the other notes treat, places each at one of the four levels of* Four Levels of Obstruction in Social Choice, *and names the exits that the level admits and what each costs. It adds no theorem. For every row it says on what the placement rests: a result of this repository, a cited theorem read in the frame of the levels, or a short argument given here. Three conflicts could not be placed, and the table says so. Section 4 is interpretation; Section 5 states how the level changes under restriction, division and covers.*

## 1. What a placement is

A **scenario** has variables, values, contexts and admissible joint values on each context; a symmetry is a group G acting on it (*Four Levels*, Section 2). Relative to G a scenario is at

1. **local inconsistency**: no empirical model;
2. **contextuality**: empirical models, no global section;
3. **symmetry breaking**: global sections, none symmetric;
4. **consistency**: a symmetric global section.

A placement is therefore a statement about a scenario and a group, not about a theorem by itself. The same theorem can be read as more than one scenario, and then has more than one row: Arrow's theorem is at level 3 relative to the voters' permutations and at level 2 once these are divided out (*Four Levels*, Proposition 1). Each row below names its scenario.

A conflict is **pointwise** if it arises at single profiles (the variables of different profiles are not linked) and **across profiles** if it arises from conditions that link them.

## 2. The table

In the column "rests on", *repository* means a statement proved or checked in the notes named, *read* means a cited theorem whose statement gives the placement once the scenario is written down, and *here* refers to Section 3.

### Level 1: no empirical model

| Conflict | Scenario | Rests on | Exits and their cost |
|---|---|---|---|
| A majority cycle, when one alternative is to be on top | values on a bounded line, each alternative above those it beats | repository (*Cycles and Twists*, Proposition 1; *Four Levels*, Section 3) | a circle of values (a cyclic order in place of a ranking); a lottery |
| Condorcet principle with consistency over electorates (Young and Levenglick) | winners at vote shares; contexts are two electorates and their join, read for joint draws | repository (*Four Levels*, Theorems 2 and 4): every candidate that receives probability is blocked | maximal lotteries, consistent for lotteries as wholes (the drawn winner is not consistent); electing nobody without a Condorcet winner; giving up the Condorcet principle (scoring rules, level 4) |
| Condorcet principle with participation (Moulin's no-show theorem), four or more alternatives | winners with and without one voter, read for joint draws | read (Brandt, Geist and Peters, via *Four Levels*, Section 4) | maximal lotteries with lotteries compared by independent draws (SD-participation fails); with three alternatives there is no conflict (maximin) |
| Electorate scenario, three alternatives, eight or more voters | whole electorates and all their sub-electorates as contexts | repository (*Consistency as an Extension Problem*, Section 3e; Lean) | as for Young and Levenglick |
| Rights with the Pareto principle (Sen) | the social comparisons at Sen's profile, each fixed by a right or by unanimity | here (3.1): the forced comparisons form a cycle, which is the first row | weaken a right or the Pareto principle at that profile; a cyclic social relation without a choice from the whole set |
| Spatial majority rule without a median in all directions (McKelvey) | choice of a point that no other point beats | read: every point is beaten, the first row with a continuum of alternatives; outside the finite frame | an agenda setter, who then decides (level 3 pattern); a lottery |

### Level 2: empirical models, no global section

| Conflict | Scenario | Rests on | Exits and their cost |
|---|---|---|---|
| Arrow's conditions for voters who cannot be told apart | Arrow's scenario divided by the voters' permutations | repository (*Four Levels*, Proposition 1 and Theorems 5 and 5′; *Contextuality and Symmetry*, Section 2b): random dictatorship is the only model | accept the lottery; name the voters (back to level 3) |
| Strategy-proofness with unanimity for voters who cannot be told apart | the Gibbard–Satterthwaite scenario divided in the same way | repository (*Four Levels*, Section 5; Gibbard 1977) | the same |
| A cycle on an unbounded line, possibilities only | values on a line without end | repository (*Cycles and Twists*, Proposition 3) | tell the rounds of a cover apart |
| Electorate scenario, three alternatives, eight voters, single joins as contexts | joins of two electorates | repository (*Consistency as an Extension Problem*, Section 3d; *Covers and Division*, Section 4) | a rule on a double cover; it does not survive whole electorates as contexts |
| Any scenario at level 2 | | repository (*Covers and Division*): every model is an average over the copies of a finite cover of the graph of overlaps | a rule that exists only on the cover |

### Level 3: global sections, none symmetric

| Conflict | Scenario | Symmetry | Rests on | Exits and their cost |
|---|---|---|---|---|
| Independence, unanimity and transitivity (Arrow) | social comparison of each pair at each profile; contexts are triples of pairs | voters | repository (*Four Levels*, Theorems 5 and 5′; Lean) | the average, random dictatorship (level 2 among symmetric objects); weak orders do not help |
| Strategy-proofness with unanimity (Gibbard–Satterthwaite) | winners at profiles; contexts are pairs of profiles differing in one ballot | voters | repository (*Gibbard–Satterthwaite as a Scenario*; Lean) | random dictatorship; without unanimity, constant rules (level 4, no use) |
| Anonymity, neutrality and a single winner (Moulin), where m is a sum of divisors of n above 1 | winners at profiles, pointwise | voters and alternatives | repository (the isotropy lemma, *Where the Symmetry Goes*, Section 7; Lean) | a value fixed by the stabiliser: a tie, a weak order, a lottery (level 4); or a tie-breaking order (a broken symmetry) |
| The same for two alternatives and an even number of voters (the tied profiles in May's theorem) | the same | the same | here (3.2), a case of the row above | a tie as a value; with an odd number of voters there is no conflict |
| Aggregation of judgments on connected propositions (List and Pettit; Dokow and Holzman) | collective judgment on each proposition; contexts are the sets of propositions bound by a logical constraint | voters | read: on the agendas that Dokow and Holzman call totally blocked and not affine, the independent and unanimous rules are the dictatorships; Arrow is a case | the premise-based procedure (independence fails for conclusions); a lottery over the individuals |
| Strategy-proofness with efficiency before the draw (Gibbard 1978; Hylland) | game forms with lotteries as outcomes, utilities | participants | read (*Walls and Strategy*, Theorem 6) | random dictatorship is no exit here: the average of efficient rules is not efficient before the draw. What is given up is that efficiency, or straightforwardness |
| One expected-utility preference for a group whose members differ in beliefs and in tastes, with Pareto indifference, or with the weak Pareto condition and some agreement on consequences (Mongin) | the observer's comparisons of acts at one profile of Savage preferences; outside the finite frame | those symmetries of the profile that exchange individuals | read (Mongin 1995, Proposition 5 and the observations after it): if the members' probabilities are linearly independent and their utilities affinely independent, the solutions are the members' own preferences (under Pareto indifference alone also their reversals on consequences). Solutions exist and each names a member; pointwise. For profiles with dependent probabilities or utilities other solutions can exist (his Example 4) | the Pareto condition only for acts on whose probabilities all agree, which allows averaging beliefs and utilities separately (Gilboa, Samet and Schmeidler); a lottery over the members |
| Continuous, unanimous aggregation on a circle of directions (Chichilnisky) | a continuous map from pairs of directions to directions | voters | read; outside the finite frame. The projections are continuous and unanimous; the degrees of the voters are whole numbers that add up to 1 and would have to be equal (*Where the Symmetry Goes*, Section 6; *The Global Form*) | fill the circle: the centre is the fixed point (level 4); a lottery |
| Electorate scenario, three alternatives, three to seven voters, whole electorates as contexts | as at level 1 | renamings of alternatives | repository (*Consistency as an Extension Problem*, Section 3e; Lean) | lotteries |

### Level 4: no conflict, for comparison

| Conditions | Why there is a symmetric section | Rests on |
|---|---|---|
| Consistency over electorates without the Condorcet principle | scoring rules | cited (Young) |
| A majority cycle with values on a circle | the evenly spaced placement | repository (*Cycles and Twists*, Proposition 2) |
| Anonymity and neutrality with lotteries, weak orders or ties as values | the stabiliser fixes a value | repository (isotropy lemma) |
| Strategy-proofness without unanimity | constant rules; there are contextual models all the same | repository (*Four Levels*, Section 5) |

### Not placed

| Conflict | What is known | What would place it |
|---|---|---|
| Quota with population monotonicity in apportionment (Balinski and Young) | no method has both, so there is no global section; no symmetry is at issue, so the level is 1 or 2 | whether the finite set of populations in their proof admits jointly drawn apportionments that are monotone on every pair: a linear program. Apportionment by lot satisfies quota for every draw and monotonicity only in expectation, which is the exit of Young and Levenglick's row and suggests level 1 |
| The same with the strong Pareto condition (Mongin 1995, Proposition 7) | under the same independence assumptions there is no solution unless the members agree in tastes or in beliefs, so there is no global section; no symmetry is at issue, so the level is 1 or 2 | a finite set of acts on which Savage's postulates, each of which concerns a few acts at a time, already contradict the comparisons that the Pareto condition fixes would give level 1. Mongin's proof goes through the expected-utility representation and does not provide one (`alignment/lean-targets.md`, Section 2.2) |
| Rules that give the same result directly and through districts (Chambers) | classified in *Consistency as an Extension Problem*, Section 3g: with districts counted by size the random ballot is the only neutral lottery rule; with districts counted once each there is no lottery rule | the classification is not stated there as a scenario with contexts; the second half has the form of level 1 |

## 3. The two placements made here

**3.1 Sen.** Two persons each have a right over one pair: person 1 over x and y, person 2 over z and w. At the profile where person 1 ranks w, x, y, z and person 2 ranks y, z, w, x, the rights give x over y and z over w, and unanimity gives w over x and y over z. All four comparisons are forced, and they form the cycle x, y, z, w, x. A social choice from the four alternatives has to be an alternative that none of the forced comparisons puts below another, and there is none: this is a cycle with values on a bounded line (*Cycles and Twists*, Proposition 1), at level 1. No symmetry enters, and no lottery over social relations helps, since every variable has one admissible value. *(Sen's theorem is cited; the reduction is immediate.)*

**3.2 The tie in May's theorem.** Let there be two alternatives and n voters with strict ballots, a single winner at every profile, and as symmetry the permutations of the voters together with the exchange of the alternatives. If n is even, take a profile with half of the voters on each side. Exchanging the alternatives and then the two halves of the voters gives the profile back, and exchanges the two possible winners. So no symmetric section exists, while sections exist: level 3. If n is odd, no profile is fixed by an element of the group that exchanges the alternatives, and majority rule is a symmetric section: level 4. This is Moulin's condition for m = 2, since 2 is a sum of divisors of n above 1 exactly when n is even. *(Elementary; the general statement is the isotropy lemma. The case n = 4 is checked in Lean, `lean/Merging.lean` (`may4_level3`).)*

## 4. What the table shows

*Interpretation.*

**The level says what kind of thing can be given up.**
- At level 1 nothing inside the scenario helps: no lottery, no cover, no named participant. Every exit changes what counts as a value or as a condition: the lottery read as a whole in place of the drawn winner, a circle in place of a line, no decision in place of a decision, or one of the two conditions dropped. These are the agreement-type conflicts.
- At level 2 the conditions can be met locally and on average. The exit is to tell apart what the scenario identifies: the rounds of a cover, or the participants.
- At level 3 the conditions can be met by naming someone. The exits are to name (a dictator, a tie-breaking order, an agenda setter), to average over the names (a lottery, which among symmetric objects is level 2), or to enlarge the values until the symmetry has a fixed point (a tie, a weak order, the centre of the disc).

**Pointwise and across profiles.** Moulin's row, the tie in May's theorem and Mongin's row are pointwise: the conflict is the symmetry of a single profile, and a fixed value for that profile resolves it. Arrow, Gibbard–Satterthwaite and the judgment-aggregation row are across profiles: at no single profile is anything wrong, and enlarging the values does not help (weak orders for Arrow), because the conditions that link profiles carry the break from one profile to the next.

**An average is an exit only if the conditions survive averaging.** Proposition 1 of *Four Levels* turns level 3 into a symmetric model because admissibility is a condition on supports. Efficiency before the draw is a condition on the lottery as a whole and is lost by averaging, which is why the row of Gibbard 1978 has no lottery among its exits. The same distinction, read in the other direction, is the exit at level 1: consistency for lotteries as wholes can be met where consistency for drawn winners cannot.

**The same conditions change level with size.** The electorate scenario appears at levels 4, 3, 2 and 1 as the number of voters grows, and Moulin's row appears or not with the arithmetic of m and n. A conflict between two conditions is thus not at one level once and for all; the table gives the level of a scenario.

## 5. How the level changes when the scenario is changed

Three operations on a scenario recur in the notes. The first is stated here; the other two are in *Four Levels*, Section 2.

**Lemma (restriction).** Let a scenario S with symmetry G be given. Let S′ keep some of the variables and some of the contexts of S that lie within them, with the same admissible values, and let H be a subgroup of G that takes S′ to itself. Then the level of S′ relative to H is at least the level of S relative to G. *(Proved here; checked in Lean, `lean/Restriction.lean`, for an injection of the variables in place of a subset, with only the direction from S to S′ of the admissible values used, and with the electorate scenario for fewer voters as an instance.)*

*Proof.* An empirical model of S, restricted to the contexts of S′, is an empirical model of S′: the distributions are the same and so are their marginals on shared variables. A global section of S restricts to one of S′, and if G fixes the first, H fixes the second. So each of the three existence statements that define the levels passes from S to S′. ∎

| Operation | What it does to the level | Example |
|---|---|---|
| Restriction: fewer variables and contexts, a smaller group | the level stays or rises (the lemma) | the electorate scenario for fewer voters is a restriction of the one for more, and its level falls as voters are added (row at levels 1, 3 and 4) |
| Division by the symmetry: only symmetric objects count | level 3 becomes level 2; the other levels stay (*Four Levels*, Proposition 1 and the corollary after it) | Arrow's rows at levels 3 and 2 |
| Passage to a finite cover: copies of the contexts are told apart | above level 1, some finite cover is at level 4; level 1 stays (*Four Levels*, Section 2; *Covers and Division*) | the double cover at eight voters |

**Merging participants is a restriction.** Let some voters be merged into one composite voter. The profiles in which the merged voters cast the same ballot, with the contexts among them, form a restriction, and the permutations of voters that take the merged set to itself form the subgroup. So merging never lowers the level. Two cases show both outcomes.
- *Two alternatives, four voters.* The scenario is at level 3 (Section 3.2). Merge two of the voters. The tied profiles are now those in which the composite voter stands against the other two, and no remaining symmetry exchanges the composite voter with the others: the rule that follows the composite voter at a tie is a symmetric section, level 4. The symmetry was not kept; the merging removed the part of it that stood in the way.
- *Arrow's scenario.* Merging voters gives Arrow's scenario for the smaller number of voters, since it takes no account of how many stand behind a ballot. It remains at level 3 as long as two voters are left, and is at level 4 when all are merged into one: the one composite voter decides. The conflict has then moved inside the composite voter, whose members face the same scenario among themselves (*Where the Symmetry Goes*, Section 3).

*(The lemma and the two cases are elementary. That the conflict reappears inside is the reading of the note cited. Both cases are checked in Lean, `lean/Merging.lean`: in Arrow's scenario merging along a surjection of the voters is a restriction (`merge`), and the level is 3 while two voters are left and 4 with one (`level_left`); with two alternatives and four voters the level is 3 (`may4_level3`), and with two voters merged and the permutations that keep the composite voter it is 4 (`may_merged_level4`). The first case needs a qualification. After the merging there are three voters, an odd number, and by Section 3.2 the scenario for three voters is at level 4 even with all their permutations, since majority rule is a symmetric section. So the rise to level 4 comes as much from the number of voters becoming odd as from the loss of the symmetry that exchanged the composite voter with the others. A case in which only the loss of symmetry acts would merge to an even number of voters, for instance three of six into one composite voter with three single ones, which is not checked.)*

So of the three operations only division can lower a level, and only from 3 to 2; restriction and covers raise it, and nothing leads out of level 1 except a change of values or conditions (Section 4).

## 6. What is not done

- The three rows that are not placed.
- For merging, Section 5 gives the direction only. Which part of the symmetry a merging removes, and when that suffices for level 4, is the question of the strata in *Equivariant Obstructions* and is not treated here.
- Conflicts outside the notes of this repository (fair division, matching, mechanism design with transfers) are not in the table.

## References

Entries marked † are cited from the abstract or from memory and not read in full.

- Balinski, M. L. and Young, H. P. (1982). *Fair Representation: Meeting the Ideal of One Man, One Vote*. Yale University Press. †
- Chichilnisky, G. (1980). Social choice and the topology of spaces of preferences. *Advances in Mathematics* 37, 165–176. †
- Dokow, E. and Holzman, R. (2010). Aggregation of binary evaluations. *Journal of Economic Theory* 145, 495–511. †
- Gilboa, I., Samet, D. and Schmeidler, D. (2004). Utilitarian aggregation of beliefs and tastes. *Journal of Political Economy* 112, 932–938. †
- List, C. and Pettit, P. (2002). Aggregating sets of judgments: an impossibility result. *Economics and Philosophy* 18, 89–110. †
- May, K. O. (1952). A set of independent necessary and sufficient conditions for simple majority decision. *Econometrica* 20, 680–684. †
- McKelvey, R. D. (1976). Intransitivities in multidimensional voting models and some implications for agenda control. *Journal of Economic Theory* 12, 472–482. †
- Mongin, P. (1995). Consistent Bayesian aggregation. *Journal of Economic Theory* 66, 313–351. Read in full.
- Sen, A. (1970). The impossibility of a Paretian liberal. *Journal of Political Economy* 78, 152–157. †
- The other results are cited in the notes named in the table: *Four Levels of Obstruction in Social Choice* (`papers/drafts/levels-of-obstruction.md`), *Cycles and Twists*, *Consistency as an Extension Problem*, *Covers and Division*, *Where the Symmetry Goes*, *Contextuality and Symmetry*, *Gibbard–Satterthwaite as a Scenario*, *The Global Form*, *Walls and Strategy*.
