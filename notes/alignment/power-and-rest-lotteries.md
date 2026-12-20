# Power and Rest with Lotteries: From Majority to Unanimity

*Working note, continuing* Power and Rest*. There the outcome is one candidate, and candidates that no coalition can block exist at every profile exactly when no coalition can exclude more than its proportion. Here the outcome is a lottery, and a family of rules is examined that runs from majority rule to unanimity: a group of at least k of the n voters decides, and when no such group agrees, the decision falls to a voter drawn at random. A majority below the threshold counts as a tie, and a tie is broken in proportion. Propositions 1 and 2 are proved here; Proposition 1 is known in the literature on fair mixing (cited from memory); the rest is computed (`scripts/strategy/lottery_cores.py`) and Section 5 is interpretation. Propositions 1 and 2 are checked in Lean (`lean/Alignment/PowerLotteries.lean`), with the two examples of three voters that show what the shares in Proposition 1 do not give, and with the same for blocking with weak gains. The comparison of the core with the lotteries acceptable over the random ballot, at the end of Section 2, is proved for its examples, checked in Lean and otherwise computed (`scripts/strategy/core_and_acceptance.py`).*

## 1. The rule and the power it gives

There are n voters and m candidates. Voter i has utilities u_i with the worst candidate at 0 and the best at 1, extended to lotteries by expectation. The rule with threshold k, for n/2 < k ≤ n: if k voters agree on a lottery, it is the outcome; otherwise one voter is drawn and decides (the random ballot).

What a coalition T of t voters can secure whatever the others do:

- if t ≥ k, any lottery;
- if n − k < t < k, the others cannot assemble k voters, and T holds the share t/n of the probability: it can secure that with probability t/n the outcome is drawn from a lottery r of its choice. In the worst case for the rest this is worth (t/n) u_i(r) to its member i;
- if t ≤ n − k, nothing.

A lottery p is *blocked* by T if T can secure something that every member strictly prefers to p, and the *core* is the set of lotteries that no coalition blocks, as in *Power and Rest*, Section 2. At k just above n/2 this is majority power: a majority has everything and a minority nothing. At k = n it is the shape of CORE: unanimity, with the random ballot behind it, and every coalition of any size holds its share.

The valuation of a share is the most cautious one, so blocking is as hard as it can be and the core as large as it can be. Where the core is empty below, it is empty for every less cautious valuation as well.

## 2. Unanimity with the proportional fallback

**Proposition 1.** For k = n the core is non-empty at every profile: the lottery that maximises the product of the voters' utilities is in it. Every lottery of the core gives each voter at least 1/n, and some member of a coalition of t voters with a common favourite at least t/n. At the product-maximising lottery the utilities of the members of such a coalition have a harmonic mean of at least t/n, and so an average of at least t/n. In neither case does every member have t/n. *(Proved here; checked in Lean as `nash_in_core`, `core_one_over_n`, `core_favourite`, `nash_favourite`, `not_every_member` and `nash_not_every_member`; the first statement checked by exact linear programs on 160 random electorates. That the product-maximising lottery cannot be improved on by any coalition with its proportional share is known for fair mixing: Aziz, Bogomolnaia and Moulin 2020†; Fain, Goel and Munagala 2016†.)*

*Proof.* Let p maximise Σ log u_i. Every voter has a positive utility at p, and the condition for a maximum is Σ_i u_i(r)/u_i(p) ≤ n for every lottery r. If T blocked p through r, then (t/n) u_i(r) > u_i(p) for its t members, so the sum over T alone would exceed n. The same inequality with t = n covers the whole electorate. For the second statement, a coalition whose members share a favourite secures t/n for each, so it blocks every lottery that gives all of them less. For the third, take the common favourite as r in the condition for a maximum: the members have u_i(r) = 1, so Σ_{i ∈ T} 1/u_i(p) ≤ n.

Two examples with three voters and candidates A, B, C show the limits. With utilities (1, 1/4, 0), (1, 1/2, 0) and (0, 1, 7/8), the lottery 1/3 A + 2/3 B is in the core; the first two voters share the favourite A, the first has 1/2 and the second 2/3, so the first is below 2/3 and their harmonic mean is 4/7. With utilities (1, 0, 0), (1, 0, 1) and (0, 0, 1), the product is largest at 1/2 A + 1/2 C; the first voter has 1/2 and the second 1, and the inverses add up to exactly 3. ∎

So a coalition with a common favourite is protected as a group and not member by member: one who values the compromise less than the others can be left below the coalition's share, as long as the others are above it.

**Blocking with weak gains.** Let a coalition block already when it can secure something that no member likes less and one member strictly prefers, and call the lotteries that no coalition blocks in this sense the *strong core*. It lies in the core. For k = n little changes *(proved here; checked in Lean as `nash_strong`, `strong_core_nonempty`, `strong_core_favourite`, `ex3_not_strong` and `ex4_strong`)*:

- The product-maximising lottery is in the strong core, by the proof of Proposition 1: if (t/n) u_i(r) ≥ u_i(p) for all members and strictly for one, the sum over T still exceeds n. So the strong core is not empty either.
- In the strong core a coalition of t voters with a common favourite has a member with more than t/n, or all its members have exactly t/n. This removes the first example above, where one member has exactly 2/3 and the other less: the two block it weakly through A.
- It does not give every member t/n. The second example is the product-maximising lottery, so it is in the strong core, and its first voter has 1/2.

Proposition 2 holds for the strong core as stated, since the lotteries it names are not blocked weakly either: where a side has everything, its members cannot gain; where both sides hold their shares, a weak block would need a lottery that gives one side more than its share and the other no less, and the shares add up to 1 *(proved here; Lean, `two_candidates_strong`: with two candidates the strong core is the core, for every threshold)*. So protection as a group is not a matter of how blocking is defined. It comes from the condition for the maximum, which bounds a sum over the members.

This is for lotteries what Moulin's theorem is for candidates: power in proportion to size is compatible for all coalitions at once. The random ballot itself is in the core in 45 to 55 of 60 random electorates and not always, since a coalition can use its share for a compromise that all its members prefer to drawing among their favourites; that is the room that agreement has above the fallback.

**The core and consent over the random ballot.** CORE asks something else of an agreement: that every participant likes it at least as much as the random ballot, in which each voter's favourite has the chance 1/n. Call such lotteries *acceptable*. The random ballot gives every member of a coalition of t voters with a common favourite at least t/n, so every acceptable lottery does; this is the statement that fails in the core. For k = n the two sets compare as follows.

- *A lottery of the core need not be acceptable.* In the second example above the product-maximising lottery leaves the first voter at 1/2, and the random ballot gives 2/3.
- *An acceptable lottery need not be in the core,* the random ballot itself included (Section 4).
- *The two sets can be disjoint.* Take four voters and candidates A, B, C with utilities (4/5, 0, 1), (4/5, 1, 0), (4/5, 1, 0) and (0, 1/2, 1). The random ballot is 1/2 B + 1/2 C, worth 1/2 to each of the first three voters and 3/4 to the fourth. It is the only acceptable lottery: the second voter needs (4/5)a + b ≥ 1/2 and the fourth needs a + b/2 ≤ 1/4, with a and b the chances of A and B, and together these give a = 0 and b = 1/2. The first three voters block it: their share 3/4 put on A is worth 3/5 to each.

*(Proved here; checked in Lean as `acceptable_favourite`, `ex5_only`, `ex5_blocked` and `ex5_disjoint`.)*

On random electorates with uniform utilities *(computed, `scripts/strategy/core_and_acceptance.py`, 200 electorates per size)*:

| voters, candidates | random ballot in the core | random ballot the only acceptable lottery | product-maximising lottery acceptable | no acceptable lottery in the core |
|---|---|---|---|---|
| 3, 3 | 175 | 175 | 43 | 0 |
| 4, 3 | 186 | 188 | 13 | 1 |
| 5, 3 | 175 | 178 | 13 | 3 |
| 6, 3 | 188 | 189 | 2 | 1 |
| 4, 4 | 148 | 153 | 19 | 3 |
| 5, 4 | 152 | 159 | 6 | 7 |

"The only acceptable lottery" means that no acceptable lottery is worth more to anyone. The two sets count as disjoint when, at every lottery, either some coalition can secure a gain above 0.001 or some voter is more than 0.001 below the random ballot, by a grid and a local search.

*Interpretation.* In the example the first three voters have a compromise, A, that the fourth rejects. The fourth can veto A as an agreement of all, and then nothing can be agreed. But the three hold three quarters of the draw, and nothing in the fallback keeps them from using it for A; the fourth would then be left with 1/4 in place of 3/4. So the random ballot with everyone's favourite is not what the fourth voter holds, once groups can agree among themselves. This is the harm of a group to an outsider of *CORE and the Formal Results*, Section 3b, where a participant's guarantee against rational groups can fall below the endowment. The core takes the groups' power as given and so allows this harm; consent over the random ballot ignores it. Where the two sets are disjoint, each participant's claim to the endowment and each group's claim to its share cannot both be met. In the random electorates that is rare: most often the random ballot is already in the core and nothing acceptable improves on it.

## 3. Two candidates

**Proposition 2.** With two candidates, a for A and n − a for B: if a ≥ k the core is the sure election of A, if n − a ≥ k that of B, and otherwise it is the single lottery that gives A the chance a/n. *(Proved here; Lean, `two_candidates` in `lean/Alignment/PowerLotteries.lean`, for any numbers of voters and any threshold; checked for ten voters and four thresholds by the script.)*

*Proof.* If a ≥ k the supporters of A block everything else, and the others, at most n − k, hold nothing. If both sides are below k, both are above n − k, so each holds its share and the lottery must give A at least a/n and B at least (n − a)/n. A coalition with members of both sides needs a lottery that gives both more, weighted by a factor of at most 1, which does not exist. ∎

So with two candidates the family is exactly a threshold with a proportional tie: a majority that reaches the threshold decides, and one that does not is treated as a tie and resolved by the shares.

## 4. Three and four candidates

Sixty random electorates per size, utilities uniform. A core counts as empty if the largest gain that some coalition can secure for all its members stays above 0.001 at every lottery, by a grid and a local search with exact linear programs.

| voters, candidates | threshold k | cores empty (of 60) | random ballot in the core | product-maximising lottery in the core |
|---|---|---|---|---|
| 5, 3 | 3 | 10 | 1 | 13 |
| 5, 3 | 4 | 3 | 14 | 35 |
| 5, 3 | 5 | 0 | 52 | 60 |
| 6, 3 | 4 | 10 | 5 | 15 |
| 6, 3 | 5 | 1 | 29 | 43 |
| 6, 3 | 6 | 0 | 55 | 60 |
| 7, 3 | 4 | 13 | 0 | 2 |
| 7, 3 | 5 | 3 (1 unclear) | 7 | 23 |
| 7, 3 | 6 | 0 | 32 | 49 |
| 7, 3 | 7 | 0 | 55 | 60 |
| 5, 4 | 3 | 18 | 0 | 11 |
| 5, 4 | 4 | 3 | 8 | 39 |
| 5, 4 | 5 | 0 | 45 | 60 |

For three groups with the rankings abc, bca and cab the core is empty at a bare majority for every size and every value of the middle candidate tried, and for groups of 3, 2 and 2 with a middle candidate worth 0.3 also at k = 5 of 7.

- **Lotteries do not rescue majority power.** At a bare majority no lottery in the core was found (by a grid and a local search, which is no certificate that none exists) in a sixth to a third of the random electorates, at least as often as a Condorcet winner is missing in electorates of this size, since a majority can also move to a lottery. This is the condition of *Where Strategic Reports Can Rest*, Proposition 4, failing.
- **Empty cores occur below unanimity, also at k = n − 1.** One of the electorates with five voters and k = 4: three voters favour a; one favours c; one favours b and values c at 0.89. Four of them prefer to move probability from c to b, so a lottery that four cannot improve on gives c nothing; the two who value c hold a share of 0.4 and block any such lottery unless b has at least 0.36; and with b that high another four gain by moving probability from b to a and c. The largest gain some coalition can secure is about 0.02 at the best lottery found.
- **They become rarer as the threshold rises,** and at k = n there are none, as Proposition 1 says.

## 5. Reading

*Interpretation.* The family joins two things that the repository treats in different places. At an exact tie of a majority rule, the notes on equality let a drawn voter decide what the count has left undecided (*Equality of Voters and Alternatives*, Sections 6 and 8). CORE lets a drawn participant decide whenever agreement is not unanimous. The threshold k says how large a majority must be before it counts as a decision, and everything below it is a tie in this sense; the two are the ends k just above n/2 and k = n.

With two candidates the family behaves as that description suggests, at every threshold. With three or more it does not: a group large enough to decide and groups large enough to hold a share can make claims that no lottery meets, and lotteries that nobody can block are proved to exist at every profile only at the end where nothing short of everyone decides; below it, profiles without one were found by search at every threshold tried except six of seven voters, and no proof says that some profile fails for every threshold and size. In the terms of *Power and Rest*: a threshold below unanimity gives some coalition more than its proportion, namely everything, and with lotteries as with candidates that is what stability does not allow. How often it fails falls quickly with the threshold.

So for this family the safe end is the one CORE occupies, and the proportional share is what makes it safe. What a higher threshold costs is the other side of the same thing: at k = n the core is large, and which of its lotteries is reached is a matter of agreement.

## 6. What is not shown

- **A rule in place of a power structure.** The family here is the power that the rule "k voters agree, or a voter is drawn" gives. Another reading of the same idea is a rule on rankings: a candidate is counted as beating another only by k votes, and what this leaves undecided is settled by a drawn voter, for instance by the tie-breaker in which the voter votes again (*Equality of Voters and Alternatives*, Proposition 15). Its strategic behaviour, its criteria and its relation to the family here were not examined.
- **Which thresholds are stable for given numbers of voters and candidates.** Only that k = n always is, and that empty cores were found for every smaller k tried except k = 6 with seven voters.
- **Less cautious valuations of a share,** for instance at what the others would do with theirs.
- **The relation to CORE's holdings.** The core at k = n and the lotteries that every participant weakly prefers to the random ballot are compared in Section 2: neither contains the other, and they can be disjoint. Not examined: a condition on the utilities under which they meet, for which the criterion of *CORE and the Formal Results*, Section 3b, that no group can harm an outsider, is the candidate; and where the holdings of *Consent across Levels of Delegation* lie.
- **Paths.** Whether blocking moves lead into the core where it exists, as they did for candidates.
- **Private information, and coalitions that cannot commit.**

## Computations

`scripts/strategy/lottery_cores.py`; `scripts/strategy/core_and_acceptance.py` (the core against the acceptable lotteries, Section 2).

## References

Entries marked † are cited from memory and not checked against the source.

- Aziz, H., Bogomolnaia, A. and Moulin, H. (2020). Fair mixing: the case of dichotomous preferences. *ACM Transactions on Economics and Computation* 8. †
- Fain, B., Goel, A. and Munagala, K. (2016). The core of the participatory budgeting problem. *WINE 2016*. †
- Moulin, H. (1981); Moulin, H. and Peleg, B. (1982); Peleg, B. (1978): as in *Power and Rest*.
