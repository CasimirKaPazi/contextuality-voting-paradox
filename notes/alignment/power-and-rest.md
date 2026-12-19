# Power and Rest: Where Strategic Voting Can Settle

*Working note. The question: for a voting method, does strategic play settle on some fixed set of candidates, or does it degenerate so that any candidate wins at some point; and can this be answered at once for many methods and for different assumptions on who can act together? The note collects what a known chapter of social choice says about it (Peleg 1978; Moulin 1981; Moulin and Peleg 1982, all read), places the earlier notes on strategic play in it, and adds computations on small electorates. Sections 2 and 3 are cited, with the sources named; Proposition 1 is elementary and proved here; Section 4 is computed (`scripts/strategy/veto_cores.py`); Sections 5 and 6 are interpretation. Nothing here is new mathematics except possibly the observations of Section 4, which are computed and not proved. Proposition 1 is checked in Lean (`lean/Alignment/PowerRest.lean`), for any game form in which every majority can elect any candidate.*

## 1. Three meanings of "strategic"

A method is a game form: every voter chooses a ballot and the ballots give a candidate. What strategic play can settle on depends on who is taken to choose against whom.

**(a) Each voter alone, whatever the others do.** If every voter has a ballot that is best against all ballots of the others, the method with these ballots is a rule on the true preferences that nobody can gain by misreporting. Such a rule with three or more outcomes is a dictatorship (Gibbard; Satterthwaite), and with lotteries a mixture of rules in which one voter decides or only two outcomes are possible (Gibbard 1977). So a place where play ends that does not depend on what voters believe about each other exists only for these rules. The same holds for any outcome of strategic play that would be the same function of the true preferences under every way of forming beliefs: it would be such a rule. This is why the maximal lottery could come out of strategic approval voting only under exact assumptions on behaviour (*The Leader Rule without Its Assumptions*).

**(b) Each voter alone, given what the others do.** Here nearly everything is at rest. Under plurality every candidate is the outcome of an equilibrium, and the rule is even "exactly consistent": for every profile some equilibrium gives the sincere outcome (Peleg 1978, Example 2.8). Under every rule that elects a reported Condorcet winner every candidate is at rest against all coalitions of fewer than half of the voters, also a candidate that everyone ranks last (*Where Strategic Reports Can Rest*, Proposition 1). At this level play does not settle on a set: which candidate it rests on is decided by what voters expect of each other, and this is where polls and their dynamics enter (*Strategic Information*; *The Leader Rule with Memory as Fictitious Play*; *Self-Confirming Polls as Fixed Points*). A restriction to ballots that are not dominated excludes a little, for approval a candidate ranked last by all (*Strategy and the Maximal Lottery*, Proposition 3).

**(c) All coalitions, with the same capabilities.** A profile of ballots is at rest if no set of voters can change its members' ballots so that all of them gain (a strong equilibrium). This is the case in which every voter and every group can do the same things, and it is the one for which a classification exists.

## 2. Power, and the candidates that nobody can block

*Cited from Moulin and Peleg (1982), Sections 2 to 6, and Moulin (1981).*

A coalition T is *effective* for a set B of candidates if it has ballots that put the outcome in B whatever the others do. The list of all such pairs is the *effectivity function* of the method; it records the distribution of power and nothing else. A candidate a is *blocked* at a profile if some coalition is effective for a set B of which every member is preferred to a by all members of the coalition. The *core* is the set of candidates that are not blocked.

- Every outcome at rest in the sense (c) is in the core (Moulin and Peleg, Lemma 2.36; for rules where coalitions of a given size are winning, Peleg 1978, Lemma 3.1).
- No rule other than a dictatorship has, at every profile, exactly one outcome at rest (Maskin 1979 with Muller and Satterthwaite 1977, as cited there, Remark 6.14). So at this level too there is no safe point. There can be a safe set.
- A distribution of power is *stable* if its core is non-empty at every profile, and *maximal* if a coalition that cannot force the outcome into B leaves its complement able to force it out of B. A distribution of power is that of some game form with outcomes at rest at every profile exactly when it is stable and maximal, and the game form can be chosen so that the outcomes at rest are exactly the core (Theorem 5.3).
- For power that depends only on the size of the coalition and treats candidates alike, power is a *veto function*: v(t) is the number of candidates that t voters can exclude. Such power is stable exactly when v(t) is at most the proportional veto function, the largest whole number below m t / n, for every t (Moulin 1981, Theorem). So a coalition of a tenth of the voters may exclude up to a tenth of the candidates, and any allocation that gives some coalition more than its proportion has a profile at which every candidate is blocked. Among the stable allocations the proportional one has the smallest core.
- A simple game, in which a coalition has all power or none, is stable only if the number of candidates is small against the quota: with a quota q, exactly when q > n − n/m (Nakamura, as cited in Moulin 1981). For majority, q just above n/2, that means two candidates.
- Symmetric power that is both stable and maximal exists only when the numbers of voters and of candidates have no common divisor, and is then the proportional veto function (Moulin and Peleg, Theorem 4.24).
- Procedures that realise proportional veto power are voting by veto, in which voters in turn strike out candidates (Moulin 1981, Section 2), and Peleg's elimination procedures (Peleg 1978, Lemma 4.1). The latter have, at every profile, an outcome at rest in the sense (c) that is also their sincere outcome.

## 3. Where the usual methods stand

**Proposition 1.** Let the number of voters be odd, and let every set of more than half of the voters have ballots that elect any candidate of its choice whatever the others do. Then the veto function of the method is the majority function: more than half of the voters can exclude all candidates but one, and fewer than half can exclude none. The core is the sincere Condorcet winner where there is one and is empty otherwise. *(Proved here; the second statement is Proposition 2 of* Where Strategic Reports Can Rest *in other words.)*

*Proof.* If fewer than half could exclude a candidate, the others, who are more than half, could not elect it. A candidate a is blocked by the voters who prefer b to it when they are more than half, and by no coalition of fewer than half. ∎

Plurality, approval, instant runoff and every method that elects a reported Condorcet winner satisfy the assumption. So at level (c) these methods are the same game, whatever their ballots look like: the way preferences are expressed does not enter, only that a bare majority decides. The differences between them that the strategic-information notes measure belong to level (b).

The scoring rules differ in power. By exhaustive search over ballots, with all candidates of highest score as winners, the number of candidates that 1, 2, ..., n voters can exclude (*computed*):

| voters, candidates | proportional | plurality (= majority) | Borda | antiplurality |
|---|---|---|---|---|
| 5, 3 | 0 1 1 2 2 | 0 0 2 2 2 | 0 0 1 2 2 | 0 1 1 2 2 |
| 7, 3 | 0 0 1 1 2 2 2 | 0 0 0 2 2 2 2 | 0 0 0 1 2 2 2 | 0 0 1 1 1 2 2 |
| 11, 3 | 0 0 0 1 1 1 1 2 2 2 2 | 0 0 0 0 0 2 … | 0 0 0 0 0 1 2 2 … | 0 0 0 1 1 1 1 2 2 2 2 |
| 7, 4 | 0 1 1 2 2 3 3 | 0 0 0 3 3 3 3 | 0 0 0 2 3 3 3 | 0 1 1 2 2 3 3 |
| 9, 5 | 0 1 1 2 2 3 3 4 4 | 0 0 0 0 4 … | 0 0 0 0 2 4 4 4 4 | 0 1 1 2 2 3 3 4 4 |

Antiplurality, in which a ballot names one candidate to reject, has the proportional veto function or slightly less in every case computed: t voters who all reject the same k candidates give each of them t/k rejections, and the others cannot give every remaining candidate that many when t m > k n. Plurality is the majority function. Borda lies between: nothing below half, a partial veto just above half, everything from about two thirds on (Moulin 1981, formula 7, gives bounds). Borda's power exceeds the proportional one in the cases with 8 or 11 voters and three candidates, and with 7 or 9 voters and four or five candidates, and not for 5 or 7 voters with three candidates or 5 with four; Moulin states that it is not stable for four or more candidates and seven or more voters.

So the methods form a line by how power grows with the size of a coalition: all at once at one half (plurality, approval, Condorcet methods), in steps (Borda and other scoring rules), in proportion (antiplurality, voting by veto). By Moulin's theorem only the last end of the line has candidates that nobody can block at every profile.

## 4. What is computed

On 1000 random profiles for each size, with the veto function in the role of the method. A candidate a *can be followed* by any member of a set B through which it is blocked; the *ultimate set* is the set of candidates in which sequences of such moves can stay for ever (the terminal classes).

| voters, candidates | veto function | core empty | size of the core | ultimate set is all candidates | every sequence ends in the core | a Condorcet winner is in the core |
|---|---|---|---|---|---|---|
| 7, 3 | majority | 0.08 | 0.9 | 0.08 | 0.92 | 1 |
| 7, 3 | Borda | 0 | 1.9 | 0.17 | 1 | 1 |
| 7, 3 | proportional | 0 | 1.5 | 0 | 1 | 0.95 |
| 11, 3 | majority | 0.08 | 0.9 | 0.08 | 0.92 | 1 |
| 11, 3 | Borda | 0.001 | 1.7 | 0.12 | 0.999 | 1 |
| 11, 3 | proportional | 0 | 1.4 | 0 | 1 | 0.90 |
| 7, 4 | majority | 0.16 | 0.8 | 0.07 | 0.84 | 1 |
| 7, 4 | Borda | 0 | 2.0 | 0.04 | 1 | 1 |
| 7, 4 | proportional | 0 | 1.6 | 0 | 1 | 0.81 |
| 9, 5 | majority | 0.19 | 0.8 | 0.07 | 0.81 | 1 |
| 9, 5 | Borda | 0.001 | 2.1 | 0.003 | 0.999 | 1 |
| 9, 5 | proportional | 0 | 2.1 | 0 | 1 | 0.83 |

(Five further sizes are in the script's output and show the same.)

- **Majority power.** The core is the Condorcet winner or empty. When it is empty the moves go round the top cycle, and with an odd number of voters that is every candidate in 6 to 8 per cent of the profiles.
- **Proportional power.** The core is never empty, as the theorem says, and holds on average 1.3 to 2.4 of three to five candidates. In every profile computed every sequence of moves ends in the core: no cycle of moves outside it was found. *(Computed; whether this holds in general was not examined.)*
- **The Condorcet winner is not always in the proportional core.** In 5 to 19 per cent of the profiles that have one it is blocked, by a minority that ranks it near the bottom. With an odd number of voters the core contains a candidate of the support of the maximal lottery in 83 to 96 per cent of the profiles.
- **Borda's power** gives a non-empty core in all but a few profiles per thousand even where it exceeds the proportional one, and a larger core than proportional power for three candidates.
- In the mean rank that voters give them, the candidates of the proportional core are slightly below those of the top cycle (for five candidates and nine voters, rank 1.64 against 1.43, with 0 the best and 4 the worst).

## 5. The classification as it stands

| who acts | a bare majority decides | power in proportion to size |
|---|---|---|
| (a) each voter, whatever the others do | no rule but dictatorships | the same |
| (b) each voter, given the others | every candidate can be where play rests; beliefs select | not examined here |
| (c) all coalitions alike | the sincere Condorcet winner, or nothing; without one the moves run through the top cycle | a non-empty set at every profile, and in the computations every sequence of moves ends in it |

Against the question of this note:

- *Is there a safe set only for strategy-free rules?* At level (a), yes, and this is a theorem. At level (c), no: a single safe outcome exists only for dictatorships, but safe sets exist for rules that are not strategy-free, and which rules have them is known exactly. The condition is on power and not on honesty: no coalition may be able to exclude more than its proportion.
- *Does play degenerate until any candidate can win?* At level (b), for methods in which a majority decides, yes. At level (c) with majority power, only where the top cycle is everything. With proportional power the core is never empty (the theorem above); that sequences of moves end in it is computed for nine sizes and impartial culture only.
- *How preferences are expressed* matters at level (c) only through the power it gives. Ballots that let a majority concentrate on one candidate give majority power; ballots that reject give proportional power.

What a stable distribution of power costs, as far as the sources and the computations show: the safe object is a set and not a candidate; it needs coalitions that can commit; a majority no longer gets its way, and a Condorcet winner can be excluded; and full symmetry together with decisiveness is possible only when the numbers of voters and candidates have no common divisor, so that in general some tie remains to be broken.

## 6. Relation to the rest of the repository

*Interpretation.* The two columns are the two fair lotteries of the overview seen as distributions of power. The maximal lottery belongs to the first: it is defined from majority comparisons, a majority holds all of it and a minority none (*Where Strategic Reports Can Rest*, Proposition 5). The random ballot belongs to the second: every coalition holds a share of the probability in proportion to its size. Moulin's theorem says for candidates what the constructive half of the overview says for lotteries: a share in proportion to size is what can be given to every coalition at once, and not more.

Whether this is more than a parallel is open. The sources treat one candidate as outcome. With lotteries as outcomes, the corresponding object would be the set of lotteries that no coalition can improve on with the probability it holds, and the holdings of *Consent across Levels of Delegation* (the endowment plus the surpluses of groups) look like points of it. This is not shown.

## 7. What is not shown

- **Lotteries as outcomes.** Everything cited is for a single winning candidate and strict rankings.
- **Levels between (b) and (c):** coalitions up to a given size. For rules that elect a reported Condorcet winner the threshold is one half (*Where Strategic Reports Can Rest*); for proportional power it was not examined.
- **Level (b) for veto methods.** Whether every candidate can be where single voters rest under antiplurality or voting by veto, as under plurality.
- **That sequences of moves end in the proportional core** is computed for nine sizes and impartial culture only. The moves are also a choice: a coalition that forces the outcome into a set does not choose its member.
- **Private information.** Coalitions here know each other's preferences and can commit.
- **Ties.** The veto functions of the scoring rules are computed with all candidates of highest score as winners; another convention changes them at the margins.
- **The sources beyond what was read.** Moulin and Peleg (1982) was read in its introduction and Sections 4 (end) to 7, Peleg (1978) and Moulin (1981) in full. Peleg's later book and the work on Nash implementation that these papers cite were not consulted, and what is said here about Maskin, Nakamura and Muller and Satterthwaite is taken from these three papers.

## Computations

`scripts/strategy/veto_cores.py`.

## References

- Gibbard, A. (1977). Manipulation of schemes that mix voting with chance. *Econometrica* 45, 665–681.
- Moulin, H. (1981). The proportional veto principle. *Review of Economic Studies* 48, 407–416. Read in full.
- Moulin, H. and Peleg, B. (1982). Cores of effectivity functions and implementation theory. *Journal of Mathematical Economics* 10, 115–145. Read in part.
- Peleg, B. (1978). Consistent voting systems. *Econometrica* 46, 153–161. Read in full.
