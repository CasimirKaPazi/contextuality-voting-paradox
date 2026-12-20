# Where Strategic Reports Can Rest

*Working note. Under a rule that elects the Condorcet winner of the reported rankings, burial can turn a sincere Condorcet winner into a reported cycle. Does strategic voting bottom out, in a set of candidates that is never left, or can every candidate come in? The note answers for all Condorcet-consistent rules at once, for any numbers of candidates and of voters (odd), by what coalitions of each size can force. Proposition 2 is known (Sertel and Sanver 2004); Propositions 1 and 3 to 8 are proved here and are elementary; Theorem 9, on maximal lotteries, is proved here for three candidates only; the examples are proved and confirmed by computation; Section 7 is interpretation. The statements are checked on small cases by `scripts/strategy/majority_rest.py`; the lemma, Propositions 1 to 8 and Theorem 9 are checked in Lean (`lean/Alignment/RankingsDecide.lean` for Proposition 6, `lean/Alignment/ReportsRest.lean`, `lean/Alignment/MaximalRest.lean`).*

## 1. The setting

There are n voters, n odd, with sincere strict rankings of m candidates. Each reports a ranking. A rule assigns to every profile of reports a candidate or a lottery over candidates, and is **Condorcet-consistent**: if some candidate beats every other by a majority of the reports, it is elected for certain. Nothing else is assumed of the rule; in particular it need not respect the Smith set of the reports. Deterministic Condorcet methods, the uniform lottery on the reported Smith set and maximal lotteries are all of this kind.

Voters compare outcomes by their sincere preferences: candidates by the ranking, lotteries by the expectation of a utility that agrees with the ranking. A profile of reports is **at rest against coalitions of size up to k** if no set of at most k voters can change its members' reports so that every member strictly gains. For k = 1 this is a Nash equilibrium and for k = n a strong equilibrium. Preferences are known to all.

Two facts hold for every such rule.

**Lemma (what a majority can force).** A set of more than half of the voters who all report x first makes x the Condorcet winner of the reports, whatever the others report. *(Immediate; `lean/Alignment/ReportsRest.lean`, `majority_forces`.)*

**Burial** (*Walls and Strategy*, Proposition 1, in general form). If a candidate a beats y in one profile of reports and not in another, some voter who reported a above y now reports y above a. So an outcome can change from the sure election of a reported Condorcet winner only if more than half of the voters report some other candidate above it.

## 2. Coalitions smaller than half: everything can rest

**Proposition 1.** Let n ≥ 3 and let d be any candidate. The profile in which every voter reports d first is at rest against all coalitions of fewer than half of the voters, and elects d. This includes a d that every voter ranks last. *(Proved here; checked in Lean, `prop1`, for every n.)*

*Proof.* After a change by fewer than half of the voters, more than half still report d first, so d is still elected. ∎

So without coordination by majorities there is no protected set: every candidate, and with it every reported Smith set of one member, can be where the reports rest. The dark horse whom nobody wants is the usual illustration: once everyone has buried their rivals under it, nobody can undo that alone.

## 3. All coalitions, deterministic rules: the sincere Condorcet winner or nothing

**Proposition 2.** Let the rule be deterministic. If the sincere profile has a Condorcet winner a, the outcomes at rest against all coalitions are exactly a. If it has none, no profile of reports is at rest. *(Known: Sertel and Sanver 2004 show this for a class of rules that contains the Condorcet-consistent ones. Proved here in three lines; checked in Lean, `prop2_rest`, `prop2_winner`, `prop2_none`.)*

*Proof.* Let a profile of reports elect z, and let x beat z in the sincere profile. The voters who prefer x to z are more than half, and by reporting x first they elect x: the profile is not at rest. So only a sincere Condorcet winner can be elected at rest. If a is one, let everyone report a first. By burial a change of outcome needs more than half of the voters to move, and if the new outcome is z, all of them prefer z to a, against a beating z. ∎

Sincere reports are in general not the profile at rest, since a minority can bury a and gain by the rule's choice in the cycle. The profile at rest is the one in which a is everyone's reported favourite. Hoang (2017) shows that no rule that elects existing Condorcet winners is immune to manipulation by groups; the proposition says where such manipulation ends when every group can answer.

The threshold is sharp. Against coalitions below half any candidate can rest; once majorities can act together, exactly the sincere Condorcet winner can, and without one nothing does. With a deterministic rule strategic voting therefore neither bottoms out in a set nor fills one up: it rests on a point or it does not rest.

## 4. All coalitions, lotteries as outcomes

With lotteries as outcomes, intensities enter, and both halves of Proposition 2 change.

**Proposition 3 (what cannot rest).** If more than half of the voters prefer some candidate x to the lottery p, no profile of reports with outcome p is at rest against all coalitions. *(Proved here: those voters report x first. Checked in Lean for outcomes of any kind, `prop3`, `atRest_stable`.)*

Call a lottery **majority-stable** if no candidate is preferred to it by more than half of the voters. A sure candidate is majority-stable exactly when it is the sincere Condorcet winner. Outcomes at rest are majority-stable, for every Condorcet-consistent rule.

**Proposition 4 (what does rest).** Let a be the sincere Condorcet winner, and suppose that no set of more than half of the voters has a lottery that all its members prefer to a. Then the profile in which everyone reports a first is at rest against all coalitions, under every Condorcet-consistent rule. *(Proved here; checked in Lean for outcomes of any kind, `prop4`.)*

*Proof.* As for Proposition 2: a change of outcome needs more than half of the voters to move, and all of them would have to prefer the new lottery to a. ∎

Between the two propositions lies a sincere Condorcet winner that some majority would exchange for a lottery. What happens then depends on the rule. Three examples, each for three voters and for any rule that is Condorcet-consistent, anonymous, neutral and gives a lottery on the reported Smith set; such a rule gives the uniform lottery on a reported cycle of three. *(Each is proved by the short calculation given and confirmed by the script for the uniform lottery on the Smith set and, with three candidates, for maximal lotteries. Checked in Lean, `lean/Alignment/RestExamples.lean`: in the first example the cycle and the gain for v < 1/2, and for 1/2 < v ≤ 1 the rest of a under every Condorcet-consistent lottery rule (`ex1_rest`); in the second the two Condorcet winners and the values 0.3 and 0.4 (`ex2_all`); in the third the criterion v ≤ 1/2 for a majority-stable lottery (`ex3`). That for v ≤ 1/2 the sincere reports of the third example are at rest, with the uniform lottery as outcome, is `ex3_rest`, for every Condorcet-consistent rule that gives the uniform lottery when the three reports have no Condorcet winner; the maximal lottery is such a rule, `three_voters` and `ex3_rest_maximal` in `lean/Alignment/CycleRest.lean`.)*

- *A Condorcet winner exchanged by two of three.* Rankings bac, cab and abc. The Condorcet winner a is the second choice of the first two voters, worth v to each on a scale from 0 to 1. Reporting bca and cab, against abc, they produce a cycle and the uniform lottery, worth (1 + v)/3 to each. They gain exactly when v < 1/2. For v > 1/2 the condition of Proposition 4 holds and a rests.
- *A Condorcet winner exchanged by everyone.* Four candidates, rankings axbc, bxca and cxab, utilities 1, 0.3, 0.2 and 0. The Condorcet winner x is worth 0.3 to everyone, and the uniform lottery on a, b, c, which the three obtain by reporting the cycle with x last, is worth 0.4 to everyone. Here the sincere Condorcet winner is not even efficient.
- *A cycle.* Rankings abc, bca and cab, the middle candidate worth v to each. A majority-stable lottery exists exactly when v ≤ 1/2, and the uniform lottery is then one, and is at rest. For v > 1/2 nothing is majority-stable, so nothing rests, whatever the rule: for every lottery some two voters prefer a sure candidate. *Proof of the criterion.* Against a lottery p that is not a sure candidate, the voter whose favourite is x prefers x, so the voter for whom x is second must not: each voter's utility of p is at least v. Adding the three conditions gives 1 + v ≥ 3v. A sure candidate is not majority-stable since there is no Condorcet winner. ∎

So with lotteries the answer to the opening question is a region and not a point: reports can rest only on majority-stable lotteries. A Condorcet winner that enough voters value highly is such a lottery and rests. A Condorcet winner that is a lukewarm compromise can be left for a cycle by a majority, and a cycle rests only if the middle candidates are worth little, that is, if the voters would sooner take the draw than settle for their second choice.

### Which lotteries a majority would not leave

Majority-stability is a property of a lottery and the voters' utilities, and does not involve the rule. Two statements bound it, for any number of candidates.

**Proposition 6 (what the rankings decide).** Let p have support S.
1. p is majority-stable for all utilities that agree with the rankings exactly when p is the sure election of the sincere Condorcet winner.
2. p is majority-stable for some such utilities exactly when no candidate x is ranked above all of S other than x by more than half of the voters. The utilities can be taken so that each voter values every candidate below their best one in S at less than the chance, under p, of that best one.
3. The support of the maximal lottery of the sincere profile satisfies the condition of part 2, in every profile.

*(Proved here; checked in Lean, `lean/Alignment/RankingsDecide.lean` (`prop6_1`, `prop6_2`, with the utilities of the second sentence `prop6_2_low`, `prop6_3`). In part 2 the condition is meant for S other than x alone: for S = {x} no voter prefers x to the sure election of x. Part 1 is proved there for an odd number of voters, and from two members x, y of S directly: under utilities near 1 down to x and near 0 below it, every voter who ranks x above y prefers x to p, so at most half do, and likewise for y.)*

*Proof.* A voter prefers x to p for every utility exactly when x is above all of S other than x, and for no utility exactly when x is below all of them. (1) If two candidates x and y are in S, stability for all utilities needs a majority that ranks x below the rest of S and a majority that ranks y below the rest of S; the two share a voter. So S is one candidate, and no majority prefers another. (2) The voters of the condition prefer x whatever their utilities. Conversely, let each voter value the candidates from their best one in S upwards near 1 and the others near 0; then the voter prefers x to p only if x is above their best one in S. (3) Let p be the maximal lottery. If a majority ranks x in S above the rest of S, then x beats every other candidate of S, and the margin of p against x is negative unless S is x alone. If a majority ranks x outside S above all of S, x beats all of S and the margin of p against x is negative. Both contradict maximality. ∎

So the rankings never rule the maximal lottery out, and never rule any lottery in: whether a lottery is majority-stable is a matter of intensities, in the direction the next statement gives.

**Proposition 7 (only long shots are stable).** If p is majority-stable, then, on average over the voters, the probability under p of a candidate that the voter prefers to p itself is less than one half. *(Proved here; checked in Lean, `prop7`.)*

*Proof.* Let N(x) be the number of voters who prefer x to p. Stability gives N(x) < n/2 for every x, so the sum of p(x) N(x) over x is less than n/2. This sum is also the sum over the voters of the probability, under p, of the candidates they prefer to p. ∎

For the typical voter a majority-stable lottery is thus a draw that more often than not turns out worse than its own expected value: a small chance of something much better than the rest. Conversely, a lottery of which every voter finds at least half better than its value is not majority-stable. The uniform lottery on a cycle of three is the example of Section 4: a voter finds two thirds of it better than its value when the middle candidate is worth more than the mean of the three, and one third otherwise.

## 5. Maximal lotteries under strategic reports

Is the maximal lottery of the sincere profile what strategic voters end up with when the rule is the maximal lottery? By Proposition 6 the rankings do not exclude it and by Proposition 7 it needs voters who favour long shots. For three candidates more can be said, and the answer is no: what rests is not the maximal lottery of the sincere profile but the uniform lottery.

With three candidates and an odd number of voters the maximal lottery of a reported cycle gives each candidate a weight proportional to the margin between the other two (*Consistency as an Extension Problem*, "The cycle inside a maximal lottery"). Write w(x) for that margin, taken positive along the cycle. A voter's report adds 1 to or takes 1 from each of the three weights, and the six rankings give exactly the six combinations of signs that are not all equal: reporting abc in the cycle of a over b over c over a adds to a and c and takes from b.

**Proposition 8 (sincere reports do not rest).** Let the reports form a cycle and let a voter's report add to the weight of the candidate x that the voter ranks last. If w(x) is at least 3, the voter has another report that is better for every utility. *(Proved here; checked in Lean, `lean/Alignment/MaximalRest.lean`, `prop8`.)*

*Proof.* If the voter's report does not take from both other candidates, the report with the sign at x reversed is a ranking; it lowers w(x) by 2 and leaves the other weights, so probability moves from the voter's last candidate to the other two in proportion. Otherwise the voter reports the ranking that adds to their favourite alone, which moves 2 from w(x) to the favourite. ∎

A sincere voter whose ranking runs along the reported cycle is in this position: abc adds to c. So wherever the margins leave room, a sincere profile with a cycle is not at rest even against single voters, and the change lowers the margin that the voter's own ranking supports.

**Theorem 9 (strategy erases the margins; three candidates).** Let there be three candidates, let the rule be the maximal lottery, and let no voter be indifferent between a candidate and a lottery that the rule can give. If a profile of reports is at rest against single voters and against majorities, its outcome is the sincere Condorcet winner for certain or the uniform lottery. *(Proved here. Confirmed over all profiles of reports for three and five voters. Not found in the literature searched. Checked in Lean, `lean/Alignment/MaximalRest.lean`, `theorem9`, for every rule that gives a maximal lottery of the reported margins; the indifference is excluded there only between the outcome of the profile and the candidates.)*

*Proof.* Let the outcome p not be a sure candidate; then the reports form a cycle, and by Proposition 3 p is majority-stable. Suppose w(x) ≥ 3 for some x. Consider a voter whose report adds to w(x). If the voter ranks x last, Proposition 8 gives a gain. If the voter ranks x in the middle and prefers p to x, then lowering w(x) by 2 is a gain, by a report with the sign at x reversed, or, if that is no ranking, by the report that adds to the favourite alone. So at rest every voter whose report adds to w(x) ranks x first or ranks it in the middle and prefers it to p: each of them prefers x to p. Since w(x) ≥ 3 they are more than half of the voters, against majority-stability. So all three weights are 1. A sure candidate at rest is the sincere Condorcet winner by Proposition 3. ∎

The uniform lottery in turn can rest only if it is majority-stable, which for three candidates says: for every candidate, those who rank it first, together with those who rank it second and value it above the mean of the three, are fewer than half. In the computations it did rest whenever this held and there was no sincere Condorcet winner; that it always does is not proved.

So for three candidates, voters who can act in majorities take from the maximal lottery everything that distinguishes it from the uniform lottery on the reported cycle. The margins, which are what the maximal lottery adds to the Smith set, do not survive: a margin above the least possible is an invitation to the voters who uphold it against their interest.

## 6. A fallback computed from reports

The same two facts bear on the choice between random ballot and a Condorcet-consistent lottery, such as the maximal lottery, as the fallback behind an agreement, where the fallback matters as a threat point.

**Proposition 5 (who holds the fallback).** Under the random ballot on reported favourites, a set of k voters gives probability k/n to candidates of its choice, whatever the others report, and has no influence on the remaining probability. Under a Condorcet-consistent rule a set of more than half of the voters determines the whole outcome, and a set of fewer than half can secure no probability for any candidate against the others. *(Proved here: the first is the definition, the second is the lemma. The second is checked in Lean, `prop5_majority`, `prop5_minority`, `prop5_lottery`.)*

Under the random ballot the hold of a coalition on the fallback is additive in its size, as in the proportionality statements of *Contextuality and Symmetry*, Section 2a. Under a Condorcet-consistent fallback it is all or nothing, with the threshold at half. A participant outside a majority that acts together has, from the fallback, no floor at all.

The examples of Section 4 show a second thing. What everyone, or a majority, would agree on in place of the Condorcet winner is there obtained by reporting a cycle. With a fallback computed from reports, part of what an agreement would do can be done inside the reports, by those who can form the needed majority and without the consent of the rest.

## 7. Reading

*Interpretation.* Whether strategic voting under a Condorcet rule bottoms out is decided less by the rule than by who can coordinate. Voters who cannot coordinate in majorities can be stuck anywhere, also on a candidate nobody wants. Voters who can are led to the sincere Condorcet winner, by any deterministic Condorcet rule alike, and have nowhere to rest without one. The reported Smith set is not the protected object in either case: below half it can be any single candidate, and above half the question is whether a majority-stable outcome exists, which the sincere Smith set does not decide.

For lotteries the three examples turn on one comparison, a sure middle candidate against a draw that includes one's favourite and one's last choice, with the threshold at the mean of the two. This is an attitude to risk. Voters who are averse to the draw keep a compromise and have no rest in a cycle; voters who would take the draw can rest in a cycle and will leave a compromise for it.

For the choice of fallback (thread T5 of the alignment roadmap) the comparison of a maximal lottery with the random ballot under truthful rankings is not the relevant one once reports are strategic. What then stands behind an agreement is whatever the reports rest on, if anything, and a majority holds all of it. For three candidates that is a sincere Condorcet winner or the uniform lottery on the candidates of a cycle, and the second only among voters who favour long shots; the weights of the maximal lottery play no part in it.

## 8. What is not shown

- **Paths.** The statements are about profiles at rest. Whether a sequence of gainful changes from the sincere profile reaches the profile at rest, or can circle, is not examined.
- **Existence for lottery rules.** When the sincere Condorcet winner fails the condition of Proposition 4, or when there is none, whether anything rests depends on the rule. In the computed samples a Condorcet winner that fails the condition was still elected at rest in a third to two thirds of the cases, and in 62 of the 65 sampled profiles without a Condorcet winner nothing was at rest, under the uniform lottery on the Smith set or the maximal lottery; these counts depend on how utilities are drawn.
- **More than three candidates under maximal lotteries.** Theorem 9 uses that the weights are the margins themselves. With four candidates the support of a maximal lottery still has one or three members, but a report also moves the fourth candidate; with five, the weights are products of margins. Erased margins and the uniform lottery are then no longer the same thing: for the rankings abcde, bdeca and ecdab every margin is 1, all five candidates are in the support, and the maximal lottery gives a and b one third each and the others one ninth each (checked by multiplying out). What the outcomes at rest are for more than three candidates is open; an attempt to carry the proof of Theorem 9 over did not succeed, because a voter can in general not lower a single margin without moving others, and because those who uphold a margin no longer have one candidate that they all prefer to the lottery.
- **That the uniform lottery rests** whenever it is majority-stable and there is no sincere Condorcet winner (three candidates): computed for three and five voters, not proved.
- **The majority-stable lotteries.** Propositions 6 and 7 bound them; no description beyond that.
- **Even numbers of voters, ties, weak rankings.**
- **Private preferences.** Coalitions here know each other's preferences and can commit to joint reports.
- **Rules that are not Condorcet-consistent.** Sertel and Sanver (2004) treat a wider class with other quotas.

## 9. For Lean

The lemma and Propositions 1 to 5 and 7 are checked (`lean/Alignment/ReportsRest.lean`), for any Condorcet-consistent rule into outcomes of any kind with strict preferences between them; Propositions 3 and 4 are stated there in that generality, so that Proposition 2 is their case for deterministic rules. Proposition 8 and Theorem 9 are checked for any rule that gives a maximal lottery of the reported margins (`lean/Alignment/MaximalRest.lean`), with the weights of a cycle derived there from the definition of maximal lotteries. In the proof of Theorem 9 the two kinds of voters who add to w(x) need not be told apart: a voter who ranks x last prefers p to x, so the one condition "prefers p to x" covers both. Proposition 6 is checked as well (`lean/Alignment/RankingsDecide.lean`), and so are the examples of Section 4 (`lean/Alignment/RestExamples.lean`); in part 2 the condition is to be read for S other than x alone. See `lean/roadmap.md`.

## Computations

`scripts/strategy/majority_rest.py`: Propositions 1 to 4 and 7, and Theorem 9, for three candidates with three voters (all sincere profiles) and five voters (a sample), and four candidates with three voters (a sample), over all profiles of reports; deterministic rules with three ways of resolving a cycle, the uniform lottery on the Smith set, and maximal lotteries for three candidates.

## References

Entries marked † are cited from the abstract and not read in full.

- Hoang, L. N. (2017). Strategy-proofness of the randomized Condorcet voting system. *Social Choice and Welfare* 48, 679–701. †
- Sertel, M. R. and Sanver, M. R. (2004). Strong equilibrium outcomes of voting games are the generalized Condorcet winners. *Social Choice and Welfare* 22, 331–347. †
