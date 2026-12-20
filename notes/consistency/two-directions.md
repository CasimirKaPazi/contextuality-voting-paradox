# Electorates and Agendas: Two Directions of Gluing

*Working note. It takes up the question how consistency over electorates relates to independence of irrelevant alternatives (roadmap, K4), of which* Contextuality and Symmetry *(Section 5) gave a reading and no theorem. Both conditions are stated for one object, a rule defined on every electorate and every agenda, where they are the same kind of condition in two directions. Each has a full form and a weak form, the weak one asking for agreement only where the smallest parts are unanimous. Theorem 1 says which rules satisfy both in full: the rules that follow the first present voter of one fixed order of the voters. Arrow's theorem and the theorem of Young and Levenglick are then the two mixed cases, one direction in full and the other weakly. Theorem 1 and Propositions 2 to 5 are proved here, with Arrow's theorem cited; all are checked by a search over all rules on small cases (`scripts/contextuality/two_directions.py`), and Lemma 1, Theorem 1, Propositions 2 and 3 and Proposition 4 (a) and (b) are checked in Lean (`lean/Consistency/BothDirections.lean`, `lean/Consistency/TwoDirections.lean`). Section 4a takes rules that give lotteries: for two voters both conditions in full leave a weight, and with four or more alternatives both in full leave exactly the rules that draw a voter by fixed weights (Theorem 2, from a theorem of Pattanaik and Peleg), so that the random ballot is the only rule there that treats voters alike; with three alternatives this fails. Section 5 is interpretation. No claim is made that the statements are new; what was found in the literature is said in Section 7.*

## 1. The frame

There is a finite set V of potential voters and a finite set A of alternatives. An **electorate** is a non-empty N ⊆ V, an **agenda** a set B ⊆ A with at least two elements. A **profile** on (N, B) gives every voter of N a strict ranking of B. A profile P on (N, B) restricts in two directions: to a smaller electorate N′ ⊆ N, by leaving voters out, and to a smaller agenda B′ ⊆ B, by leaving alternatives out of every ranking. A **rule** C gives every profile P on every (N, B) a non-empty set C(P) ⊆ B of winners.

A rule is **faithful** if a single voter's first alternative is the only winner when that voter is the whole electorate.

**The direction of voters.**
- *In full* (consistency; Smith 1973, Young 1975): if N is the union of disjoint electorates N₁ and N₂, and C(P|N₁) and C(P|N₂) have an alternative in common, then C(P) = C(P|N₁) ∩ C(P|N₂).
- *Weakly*: if every voter of N alone has the same single winner x, then C(P) = {x}.

**The direction of agendas.**
- *In full* (Arrow's choice axiom; Arrow 1959): if B′ ⊆ B and some winner of P lies in B′, then C(P|B′) = C(P) ∩ B′.
- *Weakly*: if x is the only winner on every pair {x, y} with y in B, then C(P) = {x}.

In each direction the full condition says that the whole and its parts determine each other wherever they can, and the weak one asks this only where the smallest parts, single voters or single pairs, all say the same.

**Lemma 1.** In each direction the full condition implies the weak one.

*Proof.* Voters: by induction on the size of N, splitting off one voter. Agendas: let x be the only winner on every pair, and z a winner on B other than x. Then z lies in {x, z}, so the winners on {x, z} are the winners on B in it, among them z. ∎ *(Lean: `voters_weak`, `agendas_weak`.)*

For a faithful rule the weak condition on voters says that an alternative which everyone puts first wins alone; on a pair this is the Pareto condition. The weak condition on agendas is the Condorcet principle with the rule's own verdicts on pairs in the place of majorities; Proposition 3 says when these are the majority's.

## 2. Both directions in full

**Theorem 1.** Let A have at least three alternatives. A rule is faithful and satisfies the full condition in both directions exactly when there is a linear order of V such that, at every profile on every (N, B), the only winner is the first alternative of the voter of N who comes first in the order.

*Proof.* Such a rule is faithful. If the first voters of N₁ and of N₂ have the same first alternative, so has the first voter of their union, who is one of the two. And a voter's first alternative in B, if it lies in B′, is that voter's first alternative in B′.

Conversely, let C be faithful with both conditions in full.

*Step 1 (a social ordering).* Fix an electorate N and a profile P on (N, A). By the full condition on agendas the sets C(P|B), for all agendas B, form a choice function that satisfies Arrow's choice axiom. Write x R y if x is a winner on {x, y}. Then R is complete and transitive, and C(P|B) is the set of the R-greatest elements of B (Arrow 1959). For transitivity let x R y and y R z, and take a winner on {x, y, z}. If it is x, then x wins on {x, z}. If it is y, the winners on {x, y} are those on the triple that lie in it, and x is among the former, so x wins on the triple. If it is z, the same argument makes y, and then x, a winner on the triple. *(Lean: `rel_total`, `rel_trans`, `choice_eq_greatest`.)*

*Step 2 (Arrow's theorem).* The map from profiles on (N, A) to the orderings R depends, for each pair, only on the voters' rankings of that pair, since C(P|{x, y}) is the value of C at the restricted profile. If every voter of N ranks x above y, then x is the only winner on {x, y}, by faithfulness and the weak condition on voters, which holds by Lemma 1. So the map is independent and satisfies the Pareto condition, and by Arrow's theorem there is a voter d(N) in N whose strict preferences R follows. As rankings are strict, R is the ranking of d(N), and C(P|B) is the first alternative of d(N) in B. Every profile on (N, B) is the restriction of one on (N, A).

*Step 3 (one order).* Let N be the union of disjoint N₁ and N₂. Take a profile in which d(N₁) and d(N₂) put x first and all other voters put y first. The winner is x at N₁ and at N₂, hence at N, so d(N) puts x first: d(N) is d(N₁) or d(N₂). Now let j be in N and different from f = d(N). If N has further voters, write N as the union of {f, j} and the rest. The dictator of the rest is not f, so f is the dictator of {f, j}. Hence d(N) is the dictator of every pair it forms with another voter of N. Say that i comes before j if i is the dictator of {i, j}. For three voters i, j, k with i before j and j before k, the dictator of {i, j, k} is before the other two, so it is i, and i is before k. So "before" is a linear order of V, and d(N) is the first voter of N. ∎ *(Lean: `glue_of_consistent`, `first_of_glue`, `before_trans`, `first_unique`; the converse, `min_glue`, `min_consistent`. the whole theorem, with Arrow's theorem proved: `theorem1`. By search over all rules: n! rules, the ones described, for two, three and four voters with three alternatives and for three voters with four alternatives; the same with sets of winners allowed. Script, Part 1.)*

The rule need not be assumed to elect single winners: Step 1 gives weak orderings, and Arrow's theorem for these, with strict rankings of the voters, gives the same dictator.

The condition on agendas alone gives a dictator for every electorate, with nothing to connect them (Proposition 2). The condition on voters ties them into one order. It asks for more than naming a voter: every group that may ever decide must have its first member, coherently, and that is a ranking of all voters.

## 3. One direction in full, the other weakly

**Proposition 2 (agendas in full, voters weakly: Arrow).** Let A have at least three alternatives. A faithful rule satisfies the full condition on agendas and the weak one on voters exactly when every electorate N has a voter d(N) whose first alternative is the only winner at every profile on (N, B). The voters d(N) can be chosen freely.

*Proof.* Steps 1 and 2 above use of the direction of voters only the weak condition. Conversely every choice of the d(N) gives such a rule. ∎ *(Lean: `prop2`. For three voters and three alternatives the search finds the 24 rules; script, Part 2.)*

**Proposition 3 (pairs).** Let a rule be faithful, consistent over electorates in full, anonymous and neutral. Then on every pair the winner is the alternative that more voters rank first, and both win at a tie.

*Proof.* Two voters who rank a pair oppositely form a profile that goes into itself when the voters and the alternatives are exchanged, so both alternatives win. An electorate with k voters for x and l < k for y is the union of l such pairs of voters and k − l single voters for x. The pairs give {x, y}, the single voters {x}, and consistency gives {x}; with k = l it gives {x, y}. ∎ *(Lean, for rules that depend on the two numbers of voters: `pair_majority`. This is May's theorem (1952) with consistency in the place of positive responsiveness.)*

So for anonymous and neutral rules that are faithful and consistent, the weak condition on agendas is the Condorcet principle: a candidate who beats every other by a majority wins alone.

**Proposition 4 (voters in full, agendas weakly: Young and Levenglick).**
(a) The rules of Theorem 1 are faithful and satisfy the full condition on voters and the weak one on agendas.
(b) Fix an order of the alternatives, and elect from every agenda the latest alternative that every voter prefers to all earlier alternatives of the agenda. This rule elects single winners, is anonymous and faithful, and satisfies the full condition on voters and the weak one on agendas.
(c) If A has at least three alternatives and V at least five voters, no anonymous and neutral rule does.

*Proof.* (a) is Lemma 1. (b) Let U be the set of the alternatives of the agenda that every voter prefers to all earlier ones; the first alternative of the agenda is in U. For a single voter the latest element of U is the first alternative of that voter, since a later one would be preferred to it. For a union of two electorates U is the intersection of the two sets, so if both have the same latest element, it is the latest element of the intersection. And if x is the only winner on every pair, every voter prefers x to each earlier alternative, and no later alternative is preferred to x by all, so x is the latest element of U. (c) By Proposition 3 such a rule elects every Condorcet winner alone and is consistent, and its restriction to five voters and three alternatives is again such a rule. For three alternatives there is none on electorates of up to five voters (Brandt, Dong and Peters 2024, Theorem 4, with sets of winners allowed). ∎ *(Lean, for (b): `default_rule`. (a), (b) and the case of five voters and three alternatives by search, where anonymous and neutral rules are found for two, three and four voters and none for five, and where every such rule is the majority's on pairs: script, Part 3. For electorates of every size the conflict is the theorem of Young and Levenglick (1978).)*

The rule of (b) is unanimity with a default: the first alternative stands unless all agree on moving away from it, and so on along the order. On a pair it is unanimity with a default in the sense of *Consent across Levels of Delegation*, Section 2: the later alternative wins if all vote for it, and the earlier one otherwise. It does not satisfy the full condition on agendas, by Theorem 1.

**Proposition 5 (both weakly).** The rule that elects a candidate who beats every other by a majority, and otherwise the whole agenda, is faithful, anonymous and neutral and satisfies the weak condition in both directions. *(Immediate; script, Part 4.)*

Together, for faithful rules, at least three alternatives and enough voters:

| | voters in full (consistency) | voters weakly (unanimity) |
|---|---|---|
| **agendas in full** (the choice axiom, which gives independence) | the first present voter of one order of the voters (Theorem 1) | a dictator for every electorate (Arrow; Proposition 2) |
| **agendas weakly** (the Condorcet principle, for the rule's own pairs) | among others the rules of Theorem 1, and unanimity with a default along an order of the alternatives; no anonymous and neutral rule (Young and Levenglick; Proposition 4) | anonymous and neutral rules exist (Proposition 5) |

## 4. Without the assumptions

- **Two alternatives.** There is only one agenda, the direction of agendas is empty, and majority rule satisfies everything (Proposition 3). Theorem 1 needs three alternatives through Arrow's theorem.
- **Faithfulness.** Without it, both full conditions are satisfied by the rule that elects the whole agenda at every profile, which is anonymous and neutral, and by the rules that elect the first alternative of the agenda in a fixed order of the alternatives, whatever the votes. The second family is the mirror image of Theorem 1: an order of the alternatives in the place of an order of the voters, anonymous and not neutral. There are others; they were not classified. *(Script, Part 5; the search finds more than fifty for two voters.)*
- **Single winners.** Not assumed anywhere.
- **The weak condition on agendas with majorities built in.** If the Condorcet principle is taken as a condition by itself, with majorities and not the rule's own verdicts on pairs, the rules of Proposition 4 (a) and (b) do not satisfy it, and with consistency there is no anonymous rule once the electorate is large enough, eight voters for three alternatives (Brandt, Dong and Peters 2024; `lean/Consistency/ConsistencyCertificates.lean` for single winners). That is the theorem of Young and Levenglick as it is usually stated.

## 4a. Rules that give lotteries

*(Proved here; Propositions 6 and 7 are checked in Lean, `lean/Consistency/WeightsAcrossElectorates.lean` and `lean/Consistency/TwoDirectionsLotteries.lean`, and Theorem 2 from the cited theorem in `lean/Consistency/LotteriesBothDirections.lean`; computed in `scripts/contextuality/two_directions_lotteries.py`. For the corner of Arrow's theorem with lotteries there is a known theorem (Pattanaik and Peleg 1986), on which Theorem 2 rests; Propositions 6 and 7 do not.)*

Let a rule now give every profile on every (N, B) one lottery on B. It is faithful if a single voter's first alternative is certain. Each direction again has a full form.

- **Voters, in full** (*between*): if N is the union of disjoint N₁ and N₂, the lottery at N lies on the segment between the lotteries at N₁ and at N₂.
- **Agendas, in full** (*one lottery over rankings*): for every profile P on (N, A) there is a lottery over the rankings of A such that, for every agenda B, the chance of x at P|B is the chance that x is first in B.

The weak forms are as before, with "certain" for "the only winner", and each full form implies its weak one. For rules without chance the second is the choice axiom, since a choice function comes from one ranking exactly when it satisfies that axiom (Step 1 of Theorem 1). The first says for them that the winner of a union is the winner of one of its parts, which is more than consistency asks of single winners and holds for the rules of Theorem 1. The second is the condition under which choice with chances can be explained by one random ranking (Block and Marschak 1960 †); it implies that a chance does not rise when the agenda grows, and for three alternatives is the same as that (cited from Pattanaik and Peleg 1986, Lemma 3.13). In the terms of this repository it asks for a whole behind the views of the agendas.

**Proposition 6 (two voters).** Let A have at least three alternatives. A faithful rule with both conditions in full has, for every two voters i and j, a number λ such that at every profile on every agenda the lottery of the two is: the first alternative of i with chance λ, that of j with chance 1 − λ. Every λ occurs.

*Proof.* On a pair {x, y} let λ_xy be the chance of x when i is for x and j for y. Take the profile in which i has x over y over z and j has y over z over x. On the triple the lottery lies between x and y, so z is never chosen. Both have y over z, so y is certain on {y, z}, and the random ranking has y over z. Then x is first in the triple exactly when it is over y, with chance λ_xy. That x is over z has the chance λ_xz and follows from x being first. So λ_xz ≥ λ_xy, and with y and z exchanged the two are equal: the chance does not depend on the alternative of j. Seen from j, it does not depend on the alternative of i. So λ_xy is one number λ. On an agenda B with first alternatives s of i and t of j, the lottery is λ′ s + (1 − λ′) t. That s is first in B has at most the chance that s is over t, so λ′ ≤ λ, and likewise 1 − λ′ ≤ 1 − λ. Conversely, drawing i with chance λ satisfies both conditions. ∎ *(Lean: `two_voters`, `two_voters_conv`. The step from λ_xy to λ_xz does not need that z is never chosen on the triple: y is over z in the random ranking, so x over y gives x over z. By a linear programme over all such rules for three alternatives: the chance is the same in all 78 cases with different first alternatives, and can be any number. Script, Part 1.)*

So for two voters both conditions in full leave exactly the choice of a weight. Without chance the weight is 0 or 1, the two orders of Theorem 1.

**Proposition 7 (weights across electorates).** Let A have at least three alternatives, and let the rule at every electorate N draw a voter with chances w_N and take that voter's first alternative. The condition on agendas then holds in full, by the drawn voter's ranking. The condition on voters holds in full exactly when the chances inside a part are in proportion to those in the whole:

  w_N(i) = w_N(N₁) · w_{N₁}(i) for i in N₁ ⊆ N.

If every voter has a positive chance at the largest electorate, this says that there is a weight ω_i for every voter and w_N(i) = ω_i / ω(N).

*Proof.* Let N be the union of N₁ and N₂, and take a profile in which i in N₁ puts x first, the others of N₁ put y first and N₂ puts z first. The lottery at N₂ is z, so "between" makes the lottery at N the mixture of z and the lottery at N₁ with the chances w_N(N₂) and w_N(N₁), and the chance of x gives the equation. Conversely the equation makes the lottery at N that mixture at every profile. For the last statement take N = V. ∎ *(Lean: `between_iff` for "between" and the proportion, `drawn_agendas` for the condition on agendas, `luce` and `luce_between` for the weights of the voters. Script, Part 2.)*

This is Luce's rule (1959 †), on the side of the voters: the chance of being drawn from a group is in proportion to a fixed weight. Where some weights vanish, the voters fall into classes one after the other, each with weights of its own, and the first class with a voter present decides among its members. If every class is a single voter, this is the order of Theorem 1. If all voters are to count alike, the weights are equal:

**Corollary.** Among the rules of Proposition 7 the only anonymous one is the random ballot. *(Lean: `anonymous`.)*

**Three voters, and a theorem of geometry.** For three voters with three different first alternatives the proportion follows without assuming a drawn voter. By "between" the lottery lies on three lines, each from one voter's first alternative to the lottery of the other two, which Proposition 6 gives. Three such lines in a triangle meet in one point exactly when the product of the three ratios is 1 (Ceva), which says that the weights of the pairs come from one weight for each voter, and they meet in the lottery with these weights. *(Lean: `ceva_iff`, `ceva_weights`; script, Part 3: pairs with the chances 1/2, 1/2 and 4/5 allow no lottery for the three.)*

**Theorem 2 (four or more alternatives).** Let A have at least four alternatives. A faithful rule that gives lotteries satisfies both conditions in full exactly when it is a rule of Proposition 7 with weights in proportion: at every electorate a voter is drawn, by one weight for each voter where all weights are positive, and the drawn voter's first alternative is taken. The only anonymous such rule is the random ballot.

*Proof.* Such rules satisfy both conditions by Proposition 7. Conversely, by "between" and faithfulness the lottery at any (N, B) lies in the hull of the voters' first alternatives in B, so no alternative is chosen to which all prefer another. One lottery over rankings makes the chance of an alternative fall, or stay, when the agenda grows. The rule depends on the rankings of the agenda only. These are the three assumptions of the theorem of Pattanaik and Peleg (1986, Theorem 4.11), which gives for every electorate N weights w_N such that on every agenda other than A a voter is drawn with these chances. Proposition 7, whose proof needs only an agenda of three alternatives, makes the weights proportional.

It remains to show the same on A itself, by induction on the number of voters; for one voter it is faithfulness. Let c be the lottery at a profile on (N, A), w = w_N, and T(x) the voters who put x first.

- If a voter k with first alternative a has w(k) = 1: for x ≠ a take a third alternative y. On A without y the chance of x is 0, so c_x = 0.
- Otherwise let k be any voter, with first alternative a. By "between" for k and the others, by induction and by proportion, c_x = τ_k w(T(x)) for all x ≠ a, with a number τ_k. Let Q be the alternatives with w(T(x)) > 0. An alternative outside Q has c_x = 0, by a voter whose first alternative is in Q. If Q has one member, it has c_x = 1 and all the weight.
- If Q has two members a and b, then c_a + c_b = 1, and c_a is at most the chance of a on {a, b}, which is w(T(a)) since the voters with other first alternatives have no weight; likewise for b. So both are equal.
- If Q has three or more, two voters k and l with different first alternatives in Q have τ_k = τ_l, by a third member of Q. So c_x = τ w(T(x)) for all x in Q with one number τ, and τ = 1 since the chances add up to 1. ∎

*(Proved from the cited theorem, which was read in full; checked in Lean with that theorem as a hypothesis, `theorem2`, with `pareto` and `regular` for its assumptions, `proportional` and `whole`. The paper shows by examples that its theorem needs four alternatives, and for the whole of A more alternatives than voters by two; "between" removes the second need, since the example there gives a chance to an alternative that nobody puts first.)*

**Three alternatives.** The theorem fails. Let V have three voters, and let the rule draw with equal chances among the first alternatives that are named, however many voters name each. It is faithful, anonymous and neutral and satisfies both conditions in full, and it is not the random ballot: two voters for a and one for b give a and b the chance 1/2 each. With four voters this rule is no longer "between". *(Script, Part 5: checked for all profiles; a linear programme over all rules for three voters with equal weights on the pairs shows the chance at such a profile free between 1/2 and 2/3. Whether rules other than those of Proposition 7 exist for three alternatives and four or more voters is not settled here.)*

**Maximal lotteries** satisfy neither condition in full. Three voters with the rankings cab, bca, bca elect b, two with abc elect a, and together they have a majority cycle and the lottery 3/5, 1/5, 1/5, which is not between a and b. On the pairs of a majority cycle each winner is certain, and the three chances add up to 3, where one lottery over rankings allows 2. *(Script, Part 4.)* They satisfy both weak forms, and in the direction of voters the form "if two electorates have the same lottery, so has their union" (Brandl, Brandt and Seedig 2016 †). That form puts almost nothing on the weights of Proposition 7, since two parts seldom have the same lottery.

So with lotteries the table of Section 3 has an upper left corner in which voters can count alike, and with four or more alternatives it contains one rule.

| | voters in full (between) | voters weakly |
|---|---|---|
| **agendas in full** (one lottery over rankings) | with four or more alternatives a voter drawn by fixed weights, alike only in the random ballot (Theorem 2) | with four or more alternatives a voter drawn by weights for every electorate, on every agenda but the whole (Pattanaik and Peleg) |
| **agendas weakly** | among others maximal lotteries, with the weaker form for voters | |

*Reading.* Without chance both directions in full leave an order of the voters. With chance they leave a weight for every voter, and the order is the case in which each weight is beyond comparison with the next. The condition that ties the electorates together is then the same as the one that ties the agendas together in Luce's theory of choice: what is chosen from a part is chosen in proportion to its chance in the whole. The random ballot is in this corner what the average over the orders was said to be in Section 5, now as a statement about lottery rules and not about joint draws. *(Interpretation.)*

## 5. Reading

*Interpretation.*

- **The two theorems are mirror images.** Arrow's theorem takes the direction of agendas in full and the direction of voters only at unanimity. The theorem of Young and Levenglick takes the direction of voters in full and the direction of agendas only at unanimity. The Pareto condition and the Condorcet principle are the same condition in the two directions: where the smallest parts all agree, the whole agrees with them. A single voter is the smallest electorate, and its verdict is fixed by faithfulness. A pair is the smallest agenda, and its verdict is fixed by consistency and symmetry (Proposition 3). This is the relation between consistency and independence that the roadmap asked for: neither implies the other, each is the full form of what the other theorem uses weakly, and each of the two classical theorems says that one direction in full leaves room for the other only at the price of naming voters or alternatives.
- **In this frame both conflicts are of the same kind.** In all three corners of the table other than the lower right there are rules, and none that treats both the voters and the alternatives alike. Relative to the permutations of the voters and the renamings of the alternatives these are conflicts of symmetry breaking, level 3 in the terms of *Four Levels*. The place of Young and Levenglick's theorem at level 1 in *A Table of Conflicts* belongs to the scenario in which the Condorcet principle is a condition by itself. Majorities count voters and treat the alternatives alike, so that condition has both symmetries built in; Proposition 3 shows where the majorities come from when it is not. This agrees with the rule of that table that a placement concerns a scenario and a group, not a theorem.
- **The two corners differ in which symmetry can be broken.** With agendas in full, every rule names voters, one for each electorate, and none names alternatives: faithfulness and unanimity leave no room for it. With voters in full, a rule may name voters (an order of them) or name alternatives (a default and an order of departure from it) and treat the voters alike. So an exit from Young and Levenglick's conflict that keeps the voters equal is unanimity with a default, which *Consent across Levels of Delegation* (Proposition 1) reaches from another side: for two alternatives the two unanimity rules are the only deterministic, anonymous and unanimous rules that give the same result under every division into groups. Whether it is the only such exit is open (Section 6).
- **What the direction of voters adds to Arrow's theorem.** A dictator is a broken symmetry at one electorate. Consistency carries the break from every electorate to its parts and back, and the outcome is a ranking of all potential voters. The same two kinds of order appear where a result must not depend on the division into districts (*A Table of Conflicts*, Section 3.4; *Consistency as an Extension Problem*, Section 3g): the sections found there follow the first voter of a fixed order of the voters, or, as Chambers' priority rules, a fixed order of the alternatives. Here the order of the alternatives appears twice, without faithfulness (Section 4) and as the order of departure from a default (Proposition 4).
- **The symmetric average.** Drawing the order of the voters uniformly, once for all electorates, gives at every electorate the random ballot, and the draws at different electorates then satisfy consistency as drawn winners. This is the random ballot's consistency for joint draws (*CORE and the Formal Results*, Section 2) seen as the average over the sections of Theorem 1, in the way random dictatorship is the average over Arrow's.

## 6. What is not shown

- **The rules of the lower left corner.** With the full condition on voters and the weak one on agendas, which rules there are besides the two families of Proposition 4, and whether for large electorates every rule names voters or alternatives in one of these two ways, is not settled. The search finds many rules for two and three voters, and anonymous rules up to nine voters.
- **Lotteries.** Section 4a gives both conditions a full form for lotteries and finds the rules for two voters and, among rules that draw a voter, for all electorates. With four or more alternatives these are all the rules (Theorem 2); with three alternatives there are others for three voters, and four or more voters are not settled. Maximal lotteries meet neither full form; which rules meet the weak form on agendas with "between" on voters is not examined.
- **Clones.** Consistency with respect to clones is another condition in the direction of agendas. Its relation to the choice axiom is not treated.
- **Rules without faithfulness.** Not classified (Section 4); for social orderings this is the ground of Wilson's theorem (1972).
- **Voters with indifferences**, and infinitely many voters.

## 7. For Lean, computations, literature

**Lean.** `lean/Consistency/BothDirections.lean` has rules on electorates and agendas as defined in Section 1, with Lemma 1 in both directions (`voters_weak`, `agendas_weak`), Step 2 (`dictator`), Proposition 2 (`prop2`), Theorem 1 (`theorem1`) and Proposition 4 (b) (`default_rule`); Proposition 4 (a) is Theorem 1 with Lemma 1. Arrow's theorem is not cited there but taken from `lean/Consistency/Arrow.lean`, where voters and society may be indifferent; a rule for strict rankings is extended to such profiles by breaking ties in one fixed order. The steps that do not need profiles are in `lean/Consistency/TwoDirections.lean`: Step 1 for one choice function (`rel_total`, `rel_trans`, `choice_eq_greatest`), Step 3 (`glue_of_consistent`, `first_of_glue`, `before_trans`, `first_unique`) and Proposition 3 for rules that depend on the two numbers of voters (`pair_majority`). Not in Lean: Proposition 4 (c), which is a search and a cited theorem.

**Computations** (`scripts/contextuality/two_directions.py`). All rules with given conditions, by satisfiability, for up to four voters with three alternatives and three voters with four; for anonymous and neutral rules with profiles as counts, up to five voters, and for anonymous rules up to nine.

**Literature.** Arrow's choice axiom and Step 1 are Arrow (1959). That Arrow's conditions, stated for every electorate, allow a different dictator for each is noted by Holliday and Pacuit (2021). Proposition 3 is close to May (1952) and to the case of two alternatives in Smith (1973) and Young (1975). The conflict of Proposition 4 (c) is Young and Levenglick (1978), with the sizes from Brandt, Dong and Peters (2024). Theorem 1 and the reading of the two theorems as mirror images were not found; both are close to known results, and they may well be known.

## References

Entries marked † are cited from memory or through another source and were not read for this note.

- Arrow, K. J. (1959). Rational choice functions and orderings. *Economica* 26, 121–127. †
- Arrow, K. J. (1963). *Social Choice and Individual Values*, 2nd ed. †
- Block, H. D. and Marschak, J. (1960). Random orderings and stochastic theories of responses. In *Contributions to Probability and Statistics*, Stanford University Press, 97–132. †
- Brandl, F., Brandt, F. and Seedig, H. G. (2016). Consistent probabilistic social choice. *Econometrica* 84, 1839–1880. †
- Brandt, F., Dong, C. and Peters, D. (2024). Condorcet-consistent choice among three candidates. arXiv:2411.19857. (Theorem 4: no anonymous and neutral Condorcet-consistent rule satisfies reinforcement from five voters; rules may return sets.) Cited as in *Consistency as an Extension Problem*.
- Holliday, W. H. and Pacuit, E. (2021). Axioms for defeat in democratic elections. *Journal of Theoretical Politics* 33, 475–524. †
- Luce, R. D. (1959). *Individual Choice Behavior*. Wiley. †
- May, K. O. (1952). A set of independent necessary and sufficient conditions for simple majority decision. *Econometrica* 20, 680–684. †
- Pattanaik, P. K. and Peleg, B. (1986). Distribution of power under stochastic social choice rules. *Econometrica* 54, 909–921. (Read in full: Theorems 4.11 and 4.14, Lemma 3.13, Examples 5.5 and 5.6.)
- Smith, J. H. (1973). Aggregation of preferences with variable electorate. *Econometrica* 41, 1027–1041. †
- Wilson, R. (1972). Social choice theory without the Pareto principle. *Journal of Economic Theory* 5, 478–486. †
- Young, H. P. (1975). Social choice scoring functions. *SIAM Journal on Applied Mathematics* 28, 824–838. †
- Young, H. P. and Levenglick, A. (1978). A consistent extension of Condorcet's election principle. *SIAM Journal on Applied Mathematics* 35, 285–300. †
- *Contextuality and Symmetry*, *Consistency as an Extension Problem*, *A Table of Conflicts by Level and Exit*, *CORE and the Formal Results*, *Consent across Levels of Delegation* (working notes, this repository); *Four Levels of Obstruction in Social Choice* (draft, this repository).
