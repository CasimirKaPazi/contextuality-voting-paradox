# Power and Rest with Lotteries: From Majority to Unanimity

*Working note, continuing* Power and Rest*. There the outcome is one candidate, and candidates that no coalition can block exist at every profile exactly when no coalition can exclude more than its proportion. Here the outcome is a lottery, and a family of rules is examined that runs from majority rule to unanimity: a group of at least k of the n voters decides, and when no such group agrees, the decision falls to a voter drawn at random. A majority below the threshold counts as a tie, and a tie is broken in proportion. Propositions 1 and 2 are proved here; Proposition 1 is known in the literature on fair mixing (cited from memory); the rest is computed (`scripts/strategy/lottery_cores.py`) and Section 5 is interpretation. Propositions 1 and 2 are checked in Lean (`lean/PowerLotteries.lean`), the second statement of Proposition 1 for single voters and for some member of the coalition; for every member it fails, by an example of three voters there (`not_every_member`).*

## 1. The rule and the power it gives

There are n voters and m candidates. Voter i has utilities u_i with the worst candidate at 0 and the best at 1, extended to lotteries by expectation. The rule with threshold k, for n/2 < k ≤ n: if k voters agree on a lottery, it is the outcome; otherwise one voter is drawn and decides (the random ballot).

What a coalition T of t voters can secure whatever the others do:

- if t ≥ k, any lottery;
- if n − k < t < k, the others cannot assemble k voters, and T holds the share t/n of the probability: it can secure that with probability t/n the outcome is drawn from a lottery r of its choice. In the worst case for the rest this is worth (t/n) u_i(r) to its member i;
- if t ≤ n − k, nothing.

A lottery p is *blocked* by T if T can secure something that every member strictly prefers to p, and the *core* is the set of lotteries that no coalition blocks, as in *Power and Rest*, Section 2. At k just above n/2 this is majority power: a majority has everything and a minority nothing. At k = n it is the shape of CORE: unanimity, with the random ballot behind it, and every coalition of any size holds its share.

The valuation of a share is the most cautious one, so blocking is as hard as it can be and the core as large as it can be. Where the core is empty below, it is empty for every less cautious valuation as well.

## 2. Unanimity with the proportional fallback

**Proposition 1.** For k = n the core is non-empty at every profile: the lottery that maximises the product of the voters' utilities is in it. Every lottery of the core gives each voter at least 1/n, and each member of a coalition of t voters with a common favourite at least t/n. *(Proved here; the first statement checked by exact linear programs on 160 random electorates. That the product-maximising lottery cannot be improved on by any coalition with its proportional share is known for fair mixing: Aziz, Bogomolnaia and Moulin 2020†; Fain, Goel and Munagala 2016†.)*

*Proof.* Let p maximise Σ log u_i. Every voter has a positive utility at p, and the condition for a maximum is Σ_i u_i(r)/u_i(p) ≤ n for every lottery r. If T blocked p through r, then (t/n) u_i(r) > u_i(p) for its t members, so the sum over T alone would exceed n. The same inequality with t = n covers the whole electorate. For the second statement, a coalition whose members share a favourite secures t/n for each. ∎

This is for lotteries what Moulin's theorem is for candidates: power in proportion to size is compatible for all coalitions at once. The random ballot itself is in the core in 45 to 55 of 60 random electorates and not always, since a coalition can use its share for a compromise that all its members prefer to drawing among their favourites; that is the room that agreement has above the fallback.

## 3. Two candidates

**Proposition 2.** With two candidates, a for A and n − a for B: if a ≥ k the core is the sure election of A, if n − a ≥ k that of B, and otherwise it is the single lottery that gives A the chance a/n. *(Proved here; checked for ten voters and four thresholds.)*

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

- **Lotteries do not rescue majority power.** At a bare majority the core is empty in a sixth to a third of the random electorates, at least as often as a Condorcet winner is missing in electorates of this size, since a majority can also move to a lottery. This is the condition of *Where Strategic Reports Can Rest*, Proposition 4, failing.
- **Empty cores occur below unanimity, also at k = n − 1.** One of the electorates with five voters and k = 4: three voters favour a; one favours c; one favours b and values c at 0.89. Four of them prefer to move probability from c to b, so a lottery that four cannot improve on gives c nothing; the two who value c hold a share of 0.4 and block any such lottery unless b has at least 0.36; and with b that high another four gain by moving probability from b to a and c. The largest gain some coalition can secure is about 0.02 at the best lottery found.
- **They become rarer as the threshold rises,** and at k = n there are none, as Proposition 1 says.

## 5. Reading

*Interpretation.* The family joins two things that the repository treats in different places. At an exact tie of a majority rule, the notes on equality let a drawn voter decide what the count has left undecided (*Equality of Voters and Alternatives*, Sections 6 and 8). CORE lets a drawn participant decide whenever agreement is not unanimous. The threshold k says how large a majority must be before it counts as a decision, and everything below it is a tie in this sense; the two are the ends k just above n/2 and k = n.

With two candidates the family behaves as that description suggests, at every threshold. With three or more it does not: a group large enough to decide and groups large enough to hold a share can make claims that no lottery meets, and lotteries that nobody can block exist at every profile only at the end where nothing short of everyone decides. In the terms of *Power and Rest*: a threshold below unanimity gives some coalition more than its proportion, namely everything, and with lotteries as with candidates that is what stability does not allow. How often it fails falls quickly with the threshold.

So for this family the safe end is the one CORE occupies, and the proportional share is what makes it safe. What a higher threshold costs is the other side of the same thing: at k = n the core is large, and which of its lotteries is reached is a matter of agreement.

## 6. What is not shown

- **A rule in place of a power structure.** The family here is the power that the rule "k voters agree, or a voter is drawn" gives. Another reading of the same idea is a rule on rankings: a candidate is counted as beating another only by k votes, and what this leaves undecided is settled by a drawn voter, for instance by the tie-breaker in which the voter votes again (*Equality of Voters and Alternatives*, Proposition 15). Its strategic behaviour, its criteria and its relation to the family here were not examined.
- **Which thresholds are stable for given numbers of voters and candidates.** Only that k = n always is, and that empty cores were found for every smaller k tried except k = 6 with seven voters.
- **Less cautious valuations of a share,** for instance at what the others would do with theirs.
- **The relation to CORE's holdings and to agreement above the fallback.** The core at k = n is defined by what coalitions can secure in the worst case; the lotteries that every participant weakly prefers to the random ballot are defined differently, and the two sets were not compared. Where the holdings of *Consent across Levels of Delegation* lie was not computed.
- **Paths.** Whether blocking moves lead into the core where it exists, as they did for candidates.
- **Private information, and coalitions that cannot commit.**

## Computations

`scripts/strategy/lottery_cores.py`.

## References

Entries marked † are cited from memory and not checked against the source.

- Aziz, H., Bogomolnaia, A. and Moulin, H. (2020). Fair mixing: the case of dichotomous preferences. *ACM Transactions on Economics and Computation* 8. †
- Fain, B., Goel, A. and Munagala, K. (2016). The core of the participatory budgeting problem. *WINE 2016*. †
- Moulin, H. (1981); Moulin, H. and Peleg, B. (1982); Peleg, B. (1978): as in *Power and Rest*.
