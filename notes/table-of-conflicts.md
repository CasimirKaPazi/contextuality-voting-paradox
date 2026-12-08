# A Table of Conflicts by Level and Exit

*Working note. It collects the known incompatibilities of social choice that the other notes treat, places each at one of the four levels of* Four Levels of Obstruction in Social Choice, *and names the exits that the level admits and what each costs. It adds no theorem. For every row it says on what the placement rests: a result of this repository, a cited theorem read in the frame of the levels, or a short argument given here. One case of one conflict could not be placed, and the table says so. Section 4 is interpretation; Section 5 states how the level changes under restriction, division and covers.*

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
| Quota with freedom from the population paradox in apportionment (Balinski and Young), for rules that give a larger state no fewer seats; four or more states, at least three more seats than states | apportionments within quota that respect the order of the populations, at two populations; the one context is the pair | here (3.3; Lean): every pair of admissible apportionments shows a paradox, so the context has no admissible joint value | a divisor rule, which leaves the quota; a rule within quota that is monotone in the size of the house only (Balinski and Young's Quota Method); a lottery over apportionments, with either condition in every draw and proportionality in expectation, not both conditions |
| The same without the condition on larger states; five states, ten seats | apportionments within quota at eleven populations; contexts are the pairs of one of them with each of the others | here (3.3; Lean), from Gölz, Peters and Procaccia: every apportionment at the central population is excluded by one of the others, as every candidate is in Young and Levenglick's row | the same |
| One expected-utility preference for a group whose members differ in beliefs and order some pair of consequences oppositely, with the strong Pareto condition (Mongin 1995, Proposition 7, in this case) | the observer's comparisons among the acts on four states with three consequences; contexts are the sets of acts that one instance of a postulate concerns | here (3.5; Lean): eleven acts suffice. The Pareto condition fixes five comparisons in which one member is indifferent, and each of the three ways to compare two consequences then contradicts one postulate | the weak Pareto condition, or Pareto indifference (level 3, the members' own preferences); the Pareto condition only for acts on whose probabilities all agree (Gilboa, Samet and Schmeidler); a state space on which the first member has no ties, where following the first member and then the second is a solution |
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
| A single winner that is the same directly and through every division into districts (Chambers' representative consistency), districts counted by size | winners at profiles of votes for one alternative each, among the alternatives voted for; a context is a profile with a division: the profile, the districts, and the profiles that the districts' winners can produce | voters and alternatives | here (3.4; Lean): following the first voter in a fixed order of the voters is a section, and so is electing the first alternative voted for in a fixed order of the alternatives; no section is symmetric, already at one vote each for two alternatives (the next row) | the average over the orders of the voters, which is the random ballot; the average over the orders of the alternatives, the uniform lottery over the alternatives voted for, which ignores the counts |
| The same for voters who cannot be told apart (profiles as counts) | the same with counts | alternatives | repository (*Consistency as an Extension Problem*, Section 3g, with Chambers; Lean): the sections are the priority rules. Here (3.4): where two alternatives are voted for, the winner in every model is the winner at one vote each, so the random ballot is not a model (Lean) | the uniform lottery over the alternatives voted for; the random ballot only for lotteries as wholes, with districts that draw anew (Section 3g there). With districts counted once each the sections are the same and that exit is lost |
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
| Mongin's conflict under the strong Pareto condition, for members who order all consequences alike and differ in how much they prefer one to another | under his independence assumptions there is no solution (Mongin 1995, Proposition 7), so there is no global section | the certificate of Section 3.5 needs a pair of consequences that the members order oppositely. Whether finitely many acts suffice without one is not examined; Mongin's proof goes through the expected-utility representation |

## 3. The placements made here

**3.1 Sen.** Two persons each have a right over one pair: person 1 over x and y, person 2 over z and w. At the profile where person 1 ranks w, x, y, z and person 2 ranks y, z, w, x, the rights give x over y and z over w, and unanimity gives w over x and y over z. All four comparisons are forced, and they form the cycle x, y, z, w, x. A social choice from the four alternatives has to be an alternative that none of the forced comparisons puts below another, and there is none: this is a cycle with values on a bounded line (*Cycles and Twists*, Proposition 1), at level 1. No symmetry enters, and no lottery over social relations helps, since every variable has one admissible value. *(Sen's theorem is cited; the reduction is immediate.)*

**3.2 The tie in May's theorem.** Let there be two alternatives and n voters with strict ballots, a single winner at every profile, and as symmetry the permutations of the voters together with the exchange of the alternatives. If n is even, take a profile with half of the voters on each side. Exchanging the alternatives and then the two halves of the voters gives the profile back, and exchanges the two possible winners. So no symmetric section exists, while sections exist: level 3. If n is odd, no profile is fixed by an element of the group that exchanges the alternatives, and majority rule is a symmetric section: level 4. This is Moulin's condition for m = 2, since 2 is a sum of divisors of n above 1 exactly when n is even. *(Elementary; the general statement is the isotropy lemma. The case n = 4 is checked in Lean, `lean/Merging.lean` (`may4_level3`).)*

**3.3 Balinski and Young.** A population vector p gives state i the quota q_i = h p_i / Σ p of the h seats. An apportionment is *within quota* if every state has its quota rounded down or up. Between an apportionment a at p and an apportionment a′ at p′, two states i and j show a *population paradox* if i has lost seats and j has gained although i's population has not fallen and j's has not risen, one of the two having changed. This is the narrowest definition in use. Balinski and Young compare the ratio p_i / p_j in place of the two populations, and Gölz, Peters and Procaccia count unchanged populations as well; a paradox in the sense used here is one in theirs. Balinski and Young's theorem is that for four or more states and at least three more seats than states no rule stays within quota and avoids the paradox. *(Cited; the book was not at hand, so the populations below are chosen here and are not theirs.)*

*Where the symmetry enters.* Their rules treat the states alike. A rule that commutes with the permutations of the states and shows no paradox gives a larger state no fewer seats: exchange the two states, and if the smaller had more seats, the state that has grown loses and the one that has shrunk gains. So in their setting every admissible apportionment respects the order of the populations, and this is a condition on single values; no symmetry is left in the scenario. *(Proved; Lean, `orderPres_of_symmetric`.)*

*With the order condition: one context.* Take four states and seven seats, and populations in the proportions

p = (601, 81, 80, 78), p′ = (479, 239, 60, 62),

both adding up to 840, so that the quotas are (5.01, 0.68, 0.67, 0.65) and (3.99, 1.99, 0.50, 0.52). At p the first state has at least five seats, so the other three share at most two, and the fourth, the smallest of them, has none. At p′ the first state has at most four seats and the second at most two, so the last two share at least one, and the fourth, the larger of them, has one. From p to p′ the first state's population falls by the factor 479/601 ≈ 0.797 and the fourth's by 62/78 ≈ 0.795. Scale p by 31 and p′ by 39, which changes no quota: the fourth state then has 2418 inhabitants in both, and the first has grown from 18631 to 18681. It loses a seat and the fourth gains one. So no apportionment within quota and in the order of the populations at p goes together with one at p′, whichever are chosen: the context of the two populations has no admissible joint value. That is level 1 in the plainest form, as in Sen's row, and before any question of drawing apportionments jointly arises. For s states and h = s + c seats, c ≥ 3, the same holds with 120 (c + 2) + 1 and 120 (c + 1) − 1 in place of 601 and 479 and a population of 120 for each further state, whose quota is then exactly one; for c = 2 these populations leave six pairs without a paradox. *(Proved; Lean, `lean/Apportionment.lean`, `two_populations`, for every number of further states and every c ≥ 3. Checked by computation for up to seven states, `scripts/contextuality/apportionment_levels.py`.)*

*Without the order condition: a star.* Gölz, Peters and Procaccia (2024, Theorem 1) show that the conflict does not need the order condition, with five states and ten seats. Their populations, changed by one unit so that the paradoxes are of the narrow kind: A = (824, 44, 44, 44, 44); B_m, in which the first state has 825 and the small state m has 222; and C_jk, in which the first state has 823, the small states j and k keep 44 and the other two have 1. At A the first state has eight or nine seats. If it has nine and the tenth is at m, then at B_m the first state has at most seven and state m at most two, so another small state gains its first seat while the first state, which has grown, loses. If it has eight and the other two are at j and k, then at C_jk the first state has nine, so one of j and k loses its seat with an unchanged population while the first state, which has shrunk, gains. So every apportionment within quota at A is excluded by one of ten other populations, and in a family of jointly drawn apportionments on the pairs (A, B_m) and (A, C_jk) with one distribution at A, every value at A has probability zero. There is no empirical model: level 1, in the form of Young and Levenglick's row, where every candidate that receives probability is blocked. Here each single context has admissible joint values, and the conflict needs the star. *(The theorem is theirs, with one population of each kind and the others by renaming the states; the reading as a scenario is made here. Lean, `star`; the linear program for a model on the eleven populations is infeasible, same script.)*

*By the lemma on restriction (Section 5),* every scenario that contains one of these two, such as all populations with all pairs as contexts, is at level 1 as well.

*Four states without the order condition.* Whether a rule exists there is open (Gölz, Peters and Procaccia). The two populations above do not decide it: without the order condition they admit eight pairs. A rule within quota and without a paradox, in Balinski and Young's wider sense, exists on the 48 populations obtained from them by permuting the states, and none that commutes with the permutations; and one exists on all 2925 populations of four states with total 28, and on all 5984 with total 35. *(Checked by computation, same script; a search, which does not settle the question. It is stated for a reader from outside in* Open Problems, *`notes/open-problems.md`, Problem 3.)*

*The exits.* A lottery does not help inside the scenario, as at every row of level 1. What a lottery over apportionments can do is to keep one of the two conditions in every draw and be proportional in expectation: within quota in every draw (Grimmett), or free of the paradox in every draw (Gölz, Peters and Procaccia, Theorem 2), and by their Theorem 1 not both. Monotonicity then holds for expected seats, which is the condition read for the lottery as a whole, as with maximal lotteries in Young and Levenglick's row. *(Cited.)*

**3.4 Regrouping.** Every voter votes for one alternative, and a rule names a winner among the alternatives voted for. The voters are divided into districts, every member of a district is counted as voting for the district's winner, and the rule is applied again; the result is to be the winner of the votes themselves, for every division. This is Chambers' representative consistency (2008), and *Consistency as an Extension Problem*, Section 3g, classifies the lotteries that pass it as lotteries. Here it is read for drawn winners. A context is a profile with a division; its variables are the profile, the districts and every profile that the districts' winners can produce, and a joint value is admissible if the winner of the profile is the winner of the profile that the districts' winners do produce.

*Voters told apart.* A variable is then a set of voters with their votes. Two families of sections:
- with the voters in a fixed order, follow the first voter present. The first voter of the whole is the first of its district, so the district returns that voter's vote, and after the regrouping the first voter still casts it;
- with the alternatives in a fixed order, elect the first one voted for. It is the winner of some district, and no district returns one before it.

Each is a section for every division. *(Elementary; Lean, `lean/Regrouping.lean`, `first_consistent` and `prio_consistent`.)* There are others: with three voters and two alternatives 20 rules pass every division, with four voters 138, and with three voters and three alternatives 690. *(Computed, `scripts/contextuality/regrouping_scenario.py`.)* No section is unchanged by the permutations of the voters together with the renamings of the alternatives, by the tie in Section 3.2. So the scenario is at level 3, and its two families of sections break the symmetry on one side each. Their averages are symmetric models that have a hidden variable:
- over the orders of the voters, the random ballot. Its draw is consistent through every division because one order of the voters serves all districts at once;
- over the orders of the alternatives, the uniform lottery over the alternatives voted for, which takes no account of how many voted for each.

This is the pattern of Arrow's row, with the order of the voters in the place of the dictator and the random ballot in the place of random dictatorship.

*Voters not told apart.* Let a variable be a profile of counts, as in Chambers' setting and in Section 3g. The sections are then the priority rules of the second family (Chambers 2008, Corollary 1; Section 3g), and the scenario is still at level 3 relative to the renamings. The first family is gone, and with it the random ballot:

**Proposition.** Let p be a profile of counts in which exactly two alternatives a and b are voted for, and e the profile with one vote for each. In every empirical model, and in the context of p divided into one pair with a vote for each and single voters, the winner at p is the winner at e with probability one. So the law of the winner at p does not depend on the counts.

*Proof.* Let n be the number of voters of p, write t for the profile with t votes for a and n − t for b, and c_t for the context of t divided into one mixed pair and single voters, 0 < t < n. Its variables are t, e, t + 1 and t − 1, and admissibility says that the winner at t is the winner at t + 1 if e elects a, and at t − 1 if e elects b. In c_{n−1} the profile t + 1 is unanimous, so the event that e elects a and n − 1 does not has probability zero. The contexts c_t and c_{t+1} share e and t + 1, so they give that event for t + 1 the same probability; and in c_t, where e elects a, the winner at t is the winner at t + 1. By induction downwards the event that e elects a and t does not has probability zero in c_t, for every t. The same from the other end for b. ∎ *(Proved here; Lean, `lean/Regrouping.lean`, `Chain.winner`, for the chain of contexts c_t with the marginals they share. By linear programming for two alternatives and up to six voters, and for three alternatives and up to four, also where three are voted for: the law at a profile is the law at one vote each, same script.)*

So the random ballot, which gives a the share t/n, is not an empirical model on counts, and neither is any geometric rule of Section 3g. Their independence of the grouping holds for the lottery as a whole, with districts that draw anew at every use; for one winner drawn at every profile it holds only when the voters are told apart, and then by an order of the voters. This is the distinction of Young and Levenglick's row, between a lottery that is consistent as a whole and a drawn winner that is not, at a place where the drawn winner does exist. For two alternatives and up to six voters every model on counts is a mixture of priority rules; for three alternatives there are models that are not, from three voters on, although the law at every single profile is that of a mixture. *(Computed, same script, by random objectives; not examined further.)*

*Districts counted once each.* With counts, the sections are again the priority rules, and no lottery passes even as a whole (Section 3g). So this half is at level 3 as well, and not at level 1 as its form suggested: what it lacks is the exit through the random ballot.

**3.5 Mongin with the strong Pareto condition.** Members have expected-utility preferences over acts, which assign a consequence to every state. An observer is to have a preference over acts that satisfies Savage's postulates and the strong Pareto condition: if no member prefers g to f and some member prefers f to g, the observer prefers f to g. Mongin (1995, Proposition 7) shows that under his independence assumptions there is none unless the members agree in beliefs or in tastes. His proof uses the expected-utility representation of the observer, which rests on all the postulates at once. The question for the table was whether finitely many acts already suffice, each postulate being a condition on a few acts.

They do when the members order some pair of consequences oppositely. Of Savage's postulates the argument uses that the preference is a weak order and two others, for consequences x, y and events E, F, writing x_E f for the act that gives x on E and agrees with f elsewhere:
- (P3′) if x and y are indifferent, then x_E f and y_E f are indifferent. This follows from P3 if E is not null and from the definition of a null event if it is;
- (P4) if x is better than y and x′ better than y′, then x_E y is at least as good as x_F y exactly when x′_E y′ is at least as good as x′_F y′.

**Proposition.** Let two members have expected-utility preferences, and suppose there are
- an event A that the first finds as likely as its complement and the second finds more likely, and an event A′ that the second finds as likely as its complement and the first finds more likely;
- consequences a, b, c such that both prefer a to b, the first prefers b to c and the second c to b.

Then no weak order on the acts satisfies (P3′), (P4) and the strong Pareto condition.

*Proof.* The Pareto condition fixes five comparisons. Both prefer a to b, so (1) a is better than b. On the acts a_A b and a_{Aᶜ} b the first member is indifferent, the two events being equally likely to it, and the second prefers the first act; so (2) a_A b is better than a_{Aᶜ} b. In the same way (3) b_{Aᶜ} c is better than b_A c, since the second member prefers c and finds A more likely. With the members exchanged, (4) a_{A′} b is better than a_{A′ᶜ} b and (5) b_{A′} c is better than b_{A′ᶜ} c. Now compare b and c.
- If b is better than c, (P4) with (1) and (2) gives that b_A c is at least as good as b_{Aᶜ} c, against (3).
- If c is better than b, (P4) with (1) and (4), for the pair c, b, gives that c_{A′} b is at least as good as c_{A′ᶜ} b. These are the acts b_{A′ᶜ} c and b_{A′} c, against (5).
- If they are indifferent, (P3′) gives that b_A c and b_{Aᶜ} c are each indifferent to c, hence to each other, against (3). ∎

*(Proved here. Lean, `lean/ParetoActs.lean`, `no_observer`, for four states with the members' weights (3, 2, 3, 2) and (3, 3, 2, 2) and utilities (2, 1, 0) and (2, 0, 1) of a, b, c. For the same example, by a search over all relations on the 81 acts, there is none under the strong Pareto condition and there is one under the weak condition together with Pareto weak preference: `scripts/contextuality/bayesian_aggregation_acts.py`.)*

*As a scenario.* The variables are the observer's comparisons of pairs of acts, the contexts the sets of pairs that one instance of transitivity, (P3′) or (P4) concerns, and the Pareto condition fixes some values. The proof uses eleven acts. Every comparison in it is fixed, or is the comparison of b with c, or follows from that one with certainty; and each value of b against c is excluded by one context given the fixed values (the third after two steps). So no value of b against c can have positive probability in an empirical model: level 1, in the form of Sen's row with one case split. No symmetry is involved.

*Where the events come from.* In Savage's setting the probabilities have no atoms, and then two members with different beliefs always have such events A and A′, since the pairs of probabilities of events form a convex set that is symmetric about (1/2, 1/2) (Lyapunov's theorem; Mongin's Proposition 3 is of this kind). With more members one needs events on which all but one are divided evenly, which independent probabilities provide by the same theorem. *(Cited; the step is not checked here.)*

*What the conflict rests on.* The comparisons (2) to (5) are fixed only by the strong condition: one member is indifferent, and the other decides. Under the weak Pareto condition and under Pareto indifference none of them is fixed, and a member's own preference is a solution, which is the row at level 3. The other ingredient is a tie in a member's beliefs. On a finite state space where the first member finds no two events equally likely and no two consequences indifferent, and every member gives every state positive probability, the observer who follows the first member and takes the second's preference where the first is indifferent satisfies Savage's P1 to P5 and the strong Pareto condition: differences of expected utility between the acts compared in P2, P3 and P4 are products of a difference of probabilities and a difference of utilities, member by member, and the first member's is never zero where P4 applies. *(Proved here in this outline; checked on an example with three states and three consequences, same script.)* Such an observer has no expected-utility representation, since it is lexicographic. So on finitely many states the conflict needs the ties, and Savage's postulate of divisibility is what guarantees them.

*What is not covered.* Members who order all consequences alike and differ only in how much they prefer one to another: the proposition needs the pair b, c. That case stays in the table as not placed.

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

- The case that is not placed (Mongin with the strong Pareto condition for members who order all consequences alike), and for apportionment the case of four states without the condition on larger states (Section 3.3).
- For merging, Section 5 gives the direction only. Which part of the symmetry a merging removes, and when that suffices for level 4, is the question of the strata in *Equivariant Obstructions* and is not treated here.
- Conflicts outside the notes of this repository (fair division, matching, mechanism design with transfers) are not in the table.

## References

Entries marked † are cited from the abstract or from memory and not read in full.

- Balinski, M. L. and Young, H. P. (1977). Apportionment schemes and the quota method. *American Mathematical Monthly* 84, 450–455. Read in full; it defines the Quota Method and does not contain the theorem on the population paradox.
- Balinski, M. L. and Young, H. P. (1982). *Fair Representation: Meeting the Ideal of One Man, One Vote*. Yale University Press. †
- Chichilnisky, G. (1980). Social choice and the topology of spaces of preferences. *Advances in Mathematics* 37, 165–176. †
- Dokow, E. and Holzman, R. (2010). Aggregation of binary evaluations. *Journal of Economic Theory* 145, 495–511. †
- Gölz, P., Peters, D. and Procaccia, A. D. (2024). In this apportionment lottery, the house always wins. arXiv:2202.11061, the version accepted by *Operations Research*. Read in part (Sections 1 to 3).
- Grimmett, G. (2004). Stochastic apportionment. *American Mathematical Monthly* 111, 299–307. †
- Chambers, C. P. (2008). Consistent representative democracy. *Games and Economic Behavior* 62, 348–363. Read in the working-paper version.
- Gilboa, I., Samet, D. and Schmeidler, D. (2004). Utilitarian aggregation of beliefs and tastes. *Journal of Political Economy* 112, 932–938. †
- List, C. and Pettit, P. (2002). Aggregating sets of judgments: an impossibility result. *Economics and Philosophy* 18, 89–110. †
- May, K. O. (1952). A set of independent necessary and sufficient conditions for simple majority decision. *Econometrica* 20, 680–684. †
- McKelvey, R. D. (1976). Intransitivities in multidimensional voting models and some implications for agenda control. *Journal of Economic Theory* 12, 472–482. †
- Mongin, P. (1995). Consistent Bayesian aggregation. *Journal of Economic Theory* 66, 313–351. Read in full.
- Sen, A. (1970). The impossibility of a Paretian liberal. *Journal of Political Economy* 78, 152–157. †
- The other results are cited in the notes named in the table: *Four Levels of Obstruction in Social Choice* (`papers/drafts/levels-of-obstruction.md`), *Cycles and Twists*, *Consistency as an Extension Problem*, *Covers and Division*, *Where the Symmetry Goes*, *Contextuality and Symmetry*, *Gibbard–Satterthwaite as a Scenario*, *The Global Form*, *Walls and Strategy*.
