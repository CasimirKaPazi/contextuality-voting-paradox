# Where Strategic Reports Can Rest

*Working note. Under a rule that elects the Condorcet winner of the reported rankings, burial can turn a sincere Condorcet winner into a reported cycle. Does strategic voting bottom out, in a set of candidates that is never left, or can every candidate come in? The note answers for all Condorcet-consistent rules at once, for any numbers of candidates and of voters (odd), by what coalitions of each size can force. Proposition 2 is known (Sertel and Sanver 2004); Propositions 1, 3, 4 and 5 are proved here and are elementary; the examples are proved and confirmed by computation; Section 6 is interpretation. The statements are checked on small cases by `scripts/strategy/majority_rest.py`.*

## 1. The setting

There are n voters, n odd, with sincere strict rankings of m candidates. Each reports a ranking. A rule assigns to every profile of reports a candidate or a lottery over candidates, and is **Condorcet-consistent**: if some candidate beats every other by a majority of the reports, it is elected for certain. Nothing else is assumed of the rule; in particular it need not respect the Smith set of the reports. Deterministic Condorcet methods, the uniform lottery on the reported Smith set and maximal lotteries are all of this kind.

Voters compare outcomes by their sincere preferences: candidates by the ranking, lotteries by the expectation of a utility that agrees with the ranking. A profile of reports is **at rest against coalitions of size up to k** if no set of at most k voters can change its members' reports so that every member strictly gains. For k = 1 this is a Nash equilibrium and for k = n a strong equilibrium. Preferences are known to all.

Two facts hold for every such rule.

**Lemma (what a majority can force).** A set of more than half of the voters who all report x first makes x the Condorcet winner of the reports, whatever the others report. *(Immediate.)*

**Burial** (*Walls and Strategy*, Proposition 1, in general form). If a candidate a beats y in one profile of reports and not in another, some voter who reported a above y now reports y above a. So an outcome can change from the sure election of a reported Condorcet winner only if more than half of the voters report some other candidate above it.

## 2. Coalitions smaller than half: everything can rest

**Proposition 1.** Let n ≥ 3 and let d be any candidate. The profile in which every voter reports d first is at rest against all coalitions of fewer than half of the voters, and elects d. This includes a d that every voter ranks last. *(Proved here.)*

*Proof.* After a change by fewer than half of the voters, more than half still report d first, so d is still elected. ∎

So without coordination by majorities there is no protected set: every candidate, and with it every reported Smith set of one member, can be where the reports rest. The dark horse whom nobody wants is the usual illustration: once everyone has buried their rivals under it, nobody can undo that alone.

## 3. All coalitions, deterministic rules: the sincere Condorcet winner or nothing

**Proposition 2.** Let the rule be deterministic. If the sincere profile has a Condorcet winner a, the outcomes at rest against all coalitions are exactly a. If it has none, no profile of reports is at rest. *(Known: Sertel and Sanver 2004 show this for a class of rules that contains the Condorcet-consistent ones. Proved here in three lines.)*

*Proof.* Let a profile of reports elect z, and let x beat z in the sincere profile. The voters who prefer x to z are more than half, and by reporting x first they elect x: the profile is not at rest. So only a sincere Condorcet winner can be elected at rest. If a is one, let everyone report a first. By burial a change of outcome needs more than half of the voters to move, and if the new outcome is z, all of them prefer z to a, against a beating z. ∎

Sincere reports are in general not the profile at rest, since a minority can bury a and gain by the rule's choice in the cycle. The profile at rest is the one in which a is everyone's reported favourite. Hoang (2017) shows that no rule that elects existing Condorcet winners is immune to manipulation by groups; the proposition says where such manipulation ends when every group can answer.

The threshold is sharp. Against coalitions below half any candidate can rest; once majorities can act together, exactly the sincere Condorcet winner can, and without one nothing does. With a deterministic rule strategic voting therefore neither bottoms out in a set nor fills one up: it rests on a point or it does not rest.

## 4. All coalitions, lotteries as outcomes

With lotteries as outcomes, intensities enter, and both halves of Proposition 2 change.

**Proposition 3 (what cannot rest).** If more than half of the voters prefer some candidate x to the lottery p, no profile of reports with outcome p is at rest against all coalitions. *(Proved here: those voters report x first.)*

Call a lottery **majority-stable** if no candidate is preferred to it by more than half of the voters. A sure candidate is majority-stable exactly when it is the sincere Condorcet winner. Outcomes at rest are majority-stable, for every Condorcet-consistent rule.

**Proposition 4 (what does rest).** Let a be the sincere Condorcet winner, and suppose that no set of more than half of the voters has a lottery that all its members prefer to a. Then the profile in which everyone reports a first is at rest against all coalitions, under every Condorcet-consistent rule. *(Proved here.)*

*Proof.* As for Proposition 2: a change of outcome needs more than half of the voters to move, and all of them would have to prefer the new lottery to a. ∎

Between the two propositions lies a sincere Condorcet winner that some majority would exchange for a lottery. What happens then depends on the rule. Three examples, each for three voters and for any rule that is Condorcet-consistent, anonymous, neutral and gives a lottery on the reported Smith set; such a rule gives the uniform lottery on a reported cycle of three. *(Each is proved by the short calculation given and confirmed by the script for the uniform lottery on the Smith set and, with three candidates, for maximal lotteries.)*

- *A Condorcet winner exchanged by two of three.* Rankings bac, cab and abc. The Condorcet winner a is the second choice of the first two voters, worth v to each on a scale from 0 to 1. Reporting bca and cab, against abc, they produce a cycle and the uniform lottery, worth (1 + v)/3 to each. They gain exactly when v < 1/2. For v > 1/2 the condition of Proposition 4 holds and a rests.
- *A Condorcet winner exchanged by everyone.* Four candidates, rankings axbc, bxca and cxab, utilities 1, 0.3, 0.2 and 0. The Condorcet winner x is worth 0.3 to everyone, and the uniform lottery on a, b, c, which the three obtain by reporting the cycle with x last, is worth 0.4 to everyone. Here the sincere Condorcet winner is not even efficient.
- *A cycle.* Rankings abc, bca and cab, the middle candidate worth v to each. A majority-stable lottery exists exactly when v ≤ 1/2, and the uniform lottery is then one, and is at rest. For v > 1/2 nothing is majority-stable, so nothing rests, whatever the rule: for every lottery some two voters prefer a sure candidate. *Proof of the criterion.* Against a lottery p that is not a sure candidate, the voter whose favourite is x prefers x, so the voter for whom x is second must not: each voter's utility of p is at least v. Adding the three conditions gives 1 + v ≥ 3v. A sure candidate is not majority-stable since there is no Condorcet winner. ∎

So with lotteries the answer to the opening question is a region and not a point: reports can rest only on majority-stable lotteries. A Condorcet winner that enough voters value highly is such a lottery and rests. A Condorcet winner that is a lukewarm compromise can be left for a cycle by a majority, and a cycle rests only if the middle candidates are worth little, that is, if the voters would sooner take the draw than settle for their second choice.

## 5. A fallback computed from reports

The same two facts bear on the choice between random ballot and a Condorcet-consistent lottery, such as the maximal lottery, as the fallback behind an agreement, where the fallback matters as a threat point.

**Proposition 5 (who holds the fallback).** Under the random ballot on reported favourites, a set of k voters gives probability k/n to candidates of its choice, whatever the others report, and has no influence on the remaining probability. Under a Condorcet-consistent rule a set of more than half of the voters determines the whole outcome, and a set of fewer than half can secure no probability for any candidate against the others. *(Proved here: the first is the definition, the second is the lemma.)*

Under the random ballot the hold of a coalition on the fallback is additive in its size, as in the proportionality statements of *Contextuality and Symmetry*, Section 2a. Under a Condorcet-consistent fallback it is all or nothing, with the threshold at half. A participant outside a majority that acts together has, from the fallback, no floor at all.

The examples of Section 4 show a second thing. What everyone, or a majority, would agree on in place of the Condorcet winner is there obtained by reporting a cycle. With a fallback computed from reports, part of what an agreement would do can be done inside the reports, by those who can form the needed majority and without the consent of the rest.

## 6. Reading

*Interpretation.* Whether strategic voting under a Condorcet rule bottoms out is decided less by the rule than by who can coordinate. Voters who cannot coordinate in majorities can be stuck anywhere, also on a candidate nobody wants. Voters who can are led to the sincere Condorcet winner, by any deterministic Condorcet rule alike, and have nowhere to rest without one. The reported Smith set is not the protected object in either case: below half it can be any single candidate, and above half the question is whether a majority-stable outcome exists, which the sincere Smith set does not decide.

For lotteries the three examples turn on one comparison, a sure middle candidate against a draw that includes one's favourite and one's last choice, with the threshold at the mean of the two. This is an attitude to risk. Voters who are averse to the draw keep a compromise and have no rest in a cycle; voters who would take the draw can rest in a cycle and will leave a compromise for it.

For the choice of fallback (thread T5 of the alignment roadmap) the comparison of a maximal lottery with the random ballot under truthful rankings is not the relevant one once reports are strategic. What then stands behind an agreement is whatever the reports rest on, if anything, and a majority holds all of it.

## 7. What is not shown

- **Paths.** The statements are about profiles at rest. Whether a sequence of gainful changes from the sincere profile reaches the profile at rest, or can circle, is not examined.
- **Existence for lottery rules.** When the sincere Condorcet winner fails the condition of Proposition 4, or when there is none, whether anything rests depends on the rule. In the computed samples a Condorcet winner that fails the condition was still elected at rest in a third to two thirds of the cases, and in 62 of the 65 sampled profiles without a Condorcet winner nothing was at rest, under the uniform lottery on the Smith set or the maximal lottery; these counts depend on how utilities are drawn.
- **The majority-stable lotteries.** No description beyond the definition and the examples. For three candidates and any odd number of voters a criterion like that of the cycle example should be within reach.
- **Even numbers of voters, ties, weak rankings.**
- **Private preferences.** Coalitions here know each other's preferences and can commit to joint reports.
- **Rules that are not Condorcet-consistent.** Sertel and Sanver (2004) treat a wider class with other quotas.

## 8. For Lean

Not checked. Propositions 1 to 5 are short and would build on `lean/Burial.lean`; see `lean/roadmap.md`.

## Computations

`scripts/strategy/majority_rest.py`: Propositions 1 to 4 for three candidates with three voters (all sincere profiles) and five voters (a sample), and four candidates with three voters (a sample), over all profiles of reports; deterministic rules with three ways of resolving a cycle, the uniform lottery on the Smith set, and maximal lotteries for three candidates.

## References

Entries marked † are cited from the abstract and not read in full.

- Hoang, L. N. (2017). Strategy-proofness of the randomized Condorcet voting system. *Social Choice and Welfare* 48, 679–701. †
- Sertel, M. R. and Sanver, M. R. (2004). Strong equilibrium outcomes of voting games are the generalized Condorcet winners. *Social Choice and Welfare* 22, 331–347. †
