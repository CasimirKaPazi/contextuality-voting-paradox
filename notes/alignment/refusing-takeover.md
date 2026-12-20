# When the Refusal of Takeover Is Forced

*Working note. It tries to make precise two steps of* The Floor and the Open Question *(sections 6 and 8): that a majority must refuse every takeover, and that an agent unsure of its own soundness should stay correctable. Two elementary models are used, one for conflicting interests and one for a common aim. Sections 5 and 6 ask who can judge reliability, and what weight a claim can carry for someone who cannot judge it directly. The theorems on majority rule, on optimal weights and on reputation functions are cited; Propositions 1, 2, 5, 6 and 7, Lemma 3 and Corollary 4 are proved here and checked in Lean (`lean/Alignment/Takeover.lean`, `lean/Alignment/PassedWeight.lean`), and so are the statements on blocs that are marked so (`lean/Alignment/Blocs.lean`); those on consent among candidates are not; the tables are computed, the one on blocs exactly; the readings in Sections 4 to 6 are interpretation, and one rule in Section 5 is a proposal. The models are deliberately small, and Section 7 lists what they leave out. Proposition 8, on the prisoner's dilemma as a vote, is proved here, checked on random cases and in Lean (`lean/Alignment/DilemmaVote.lean`), and so are Proposition 9, on bargaining over it (`lean/Alignment/DilemmaBargain.lean`), and Proposition 10, on two sides with any payoffs (`lean/Alignment/TwoSidesBargain.lean`), whose bounds on the shares of the gains are known from the literature on bargaining.*

## 1. The question

The refusal of takeover is claimed to be a floor: the one thing a majority can legitimately enforce, and the one thing an agent should enforce on itself. A floor that depended on who wants what would not be one. So the question is under which conditions the refusal follows for everyone, and under which it can fail.

## 2. Conflicting interests

There are n voters, n odd, and a series of m issues, each with two sides. A profile gives every voter a side on every issue. A voter's score is the number of issues decided her way. Two regimes are compared:

- **M**: every issue is decided by majority;
- **D_j**: voter j decides every issue.

**Proposition 1 (before the positions are known).** Let the positions be independent, each side equally likely. Under M a voter is on the winning side of an issue with probability

  1/2 + C(n−1, (n−1)/2) / 2ⁿ,

and under D_j every voter other than j with probability 1/2. So every voter other than j expects a strictly higher score under M, and the question "may j take over?" is answered no by n − 1 of n. *(Proved here and checked in Lean: `prop1`, with the counts `card_winM` and `card_winD`, in `lean/Alignment/Takeover.lean`; the numbers are computed.)*

*Proof.* A voter is on the winning side under M when at least (n−1)/2 of the other n − 1 share her side. By symmetry this has probability 1/2 plus half the probability that exactly (n−1)/2 of them do. Under D_j she wins when j shares her side. ∎

| n | 3 | 5 | 7 | 9 | 11 | 101 |
|---|---|---|---|---|---|---|
| winning side under M | 0.750 | 0.688 | 0.656 | 0.637 | 0.623 | 0.540 |

This is a small case of a known theorem: among all thresholds a committee could adopt, simple majority alone gives a typical member the best chance of being on the winning side (Rae 1969; proved by Taylor 1969).

**Proposition 2 (once the positions are known).** For n ≤ 5 there is no profile at which a strict majority of voters score strictly higher under some D_j than under M. For n = 7 and n = 9 there are such profiles. *(The first part is proved here, checked in Lean as `prop2` in `lean/Alignment/Takeover.lean`, and confirmed by exhaustive search for n = 3, m ≤ 5 and n = 5, m ≤ 4. The second is computed; the example for n = 7 below is checked in Lean as `ex7_better`, the profiles for n = 9 are not.)*

*Proof of the first part.* Let B be the set of issues on which j is in the minority. Outside B the two regimes decide alike. On an issue in B at most (n−3)/2 voters other than j share j's side. A voter other than j scores higher under D_j only if she shares j's side on more than half of B. Counting pairs of such a voter and an issue in B, the number k of these voters satisfies k·|B|/2 < |B|·(n−3)/2, so k ≤ n − 4, and k = 0 when n = 3. With j herself that is at most max(1, n − 3) voters, and a strict majority needs (n+1)/2. This is impossible for n ≤ 5. ∎

An example with n = 7 and m = 5, in which voters 2, 3, 4 and 5 score higher under the rule of voter 5 than under majority (2, 4, 2, 5 against 1, 3, 1, 2) (rows are voters, columns issues):

```
1   - + - - -
2   + + + + +
3   - - - - +
4   + - + + -
5   - - + - +
6   - + - + -
7   - + - - -
```

This is a relative of Anscombe's paradox, in which majority voting leaves most voters opposed to most outcomes (Anscombe 1976). That paradox cannot occur when the winning sides average at least three quarters of the voters (Wagner 1983). Whether the same bound excludes the profiles of Proposition 2 is not checked.

**What the pair says.** The refusal is forced by ignorance of the future positions, not by the positions themselves. Asked once, with everything known, a majority can prefer a ruler. Asked as a standing question about issues yet to come, all but the ruler refuse. This is the exact sense in which the decision has to be an ongoing one.

**Blocs.** Proposition 1 assumes that voters' positions are independent. Let there instead be two blocs, a larger and a smaller. On each issue every bloc has a position, each side equally likely, and every voter takes her bloc's position with probability (1 + r)/2 and the opposite one otherwise; r = 0 is Proposition 1 and r = 1 is two blocs that vote as one. Two voters of the same bloc agree with probability 1/2 + r²/2, two of different blocs with probability 1/2 *(proved here: a line; checked in Lean: `agree_same` and `agree_other`, and the value of the random ballot as `ballot_eq`, in `lean/Alignment/Blocs.lean`)*. Besides majority and a ruler, consider the **random ballot**, which decides each issue by the position of a voter drawn at random; in expectation it is the same as a ruler drawn at random. The chance of being on the winning side, for blocs of 51 and 50 *(computed exactly; the entries for majority and the random ballot checked in Lean, `table_51_50_larger`, `table_51_50_smaller` and `ballot_51_50` in `lean/Alignment/BlocsTables.lean`)*:

| r | larger bloc: majority | own ruler | random ballot | smaller bloc: majority | own ruler | random ballot |
|---|---|---|---|---|---|---|
| 0 | 0.540 | 0.500 | 0.505 | 0.540 | 0.500 | 0.505 |
| 0.5 | 0.648 | 0.625 | 0.567 | 0.636 | 0.625 | 0.566 |
| 0.7 | 0.703 | 0.745 | 0.626 | 0.675 | 0.745 | 0.624 |
| 0.9 | 0.772 | 0.905 | 0.705 | 0.695 | 0.905 | 0.701 |
| 1 | 1.000 | 1.000 | 0.752 | 0.500 | 1.000 | 0.748 |

A ruler from the other bloc gives 0.5 throughout. Three things follow.

- *The refusal can fail.* When the blocs are close in size and tight, the members of the larger bloc do better under a ruler of their own than under majority, because majority can go against them when a few of them stray. For 51 against 50 this holds for r from 0.59 up to, but not including, 1; for 11 against 10 from 0.69, for 5 against 4 from 0.85. The question "may this member of ours take over?" then passes by majority. For blocs of clearly different size (60 against 41, 9 against 4) it holds at no tightness on the grid of hundredths.
- *Majority stops protecting the smaller bloc.* As r grows, its members' chance under majority falls back to one half, the value of a coin. From some r on they do better under the random ballot: from 0.89 for 51 against 50, from 0.47 for 60 against 41.
- *No regime is preferred by all.* With tight blocs the larger bloc ranks its own ruler or majority first and the smaller bloc the random ballot or its own ruler. Only one comparison is unanimous: everyone prefers the random ballot to a ruler from the other bloc.

So the refusal of takeover by majority vote needs majorities that form anew on each issue. Where a majority stands fixed, majority rule is already rule by a group, and a ruler from that group is a small further step which the group itself may welcome. What remains for everyone in that case is the guarantee of the random ballot, a proportional share, which is the baseline that a consensus procedure such as CORE falls back on. *(The last two sentences are interpretation.)*

**Not knowing which bloc will be the larger.** A ruler outlasts a majority. Let a voter give her bloc the chance q of being the larger one, whenever that matters, and compare two standing rules: takeovers are allowed, and the larger bloc installs a ruler of its own for good; or they are refused, and issues are decided by majority for good. Refusing is the better rule for her as long as q stays below a threshold *(computed from the exact values above)*:

| blocs | r = 0.5 | 0.7 | 0.9 | 0.95 | 0.99 |
|---|---|---|---|---|---|
| 5 and 4 | always | always | 0.93 | 0.88 | 0.84 |
| 11 and 10 | always | 0.96 | 0.69 | 0.65 | 0.62 |
| 51 and 50 | always | 0.81 | 0.59 | 0.55 | 0.53 |
| 60 and 41 | always | always | always | always | always |

The threshold is above one half for all sizes with an odd total and every r below 1 *(proved below; computed for 17 pairs of sizes, r from 0.01 to 0.99)*, and approaches one half as the blocs become perfectly tight. It exceeds one half exactly when majority rule, averaged over being in the larger and in the smaller bloc, beats a ruler from a bloc chosen by a fair coin. Since the two blocs' chances add up to one, at most one bloc can be above the threshold, and a voter who gives her side an even chance refuses. So the refusal returns for voters who are unsure enough of staying in the majority, and it is lost only for a bloc that is confident of it. This is the first finding of this section again, one level up: what forces the refusal is not knowing one's future position.

*Proof that the threshold exceeds one half.* Write votes and the outcome of majority rule as ±1, let S be the sum of the n votes, and take a voter i of one bloc and j of the other.
- **Both blocs on one side** (probability 1/2). All voters are alike, so the expected product of a vote and the outcome is E|S|/n ≥ E S²/n² = r² + (1 − r²)/n, since |S| ≤ n.
- **The blocs on different sides.** The two products add up to 0 when i and j disagree. Profiles in which they agree come in pairs that differ in the votes of i and j only. The two have the same probability, and majority rule is monotone, so the pair contributes at least 0.
- **Together** the two chances under majority rule add up to at least 1 + r²/2 + (1 − r²)/(2n), against 1 + r²/2 for a ruler from the one bloc or the other. So the average is better by at least (1 − r²)/(4n).
- **Smaller chances q.** Majority rule gives every voter at least 1/2: reversing the other bloc's side and votes keeps the probability, and the voter's bloc with sum Y gets Y · (sign(Y + X) + sign(Y − X)) ≥ 0 from each pair. So refusing is at least as good at q = 0 and strictly better at q = 1/2, hence strictly better in between. ∎ *(Checked in Lean: `majority_sum`, `majority_half` and `refuse` in `lean/Alignment/Blocs.lean`. Which bloc is the larger is not used.)*

## 3. A common aim

Now every issue has a right answer that all want, and each judge is right independently with a known probability. The optimal rule is a weighted majority in which a judge of competence p has weight log(p/(1−p)) (Nitzan and Paroush 1982). Hence one judge deciding alone is optimal exactly when her weight exceeds the sum of all the others'. *(The rule is cited; the consequence is immediate.)*

So in this setting competence can justify deciding alone, and the threshold is steep. For an agent beside k overseers of competence ρ *(computed)*:

| overseers | 2 at 0.8 | 4 at 0.8 | 4 at 0.9 | 10 at 0.8 |
|---|---|---|---|---|
| alone is optimal above | 0.941 | 0.9961 | 0.99985 | 0.999999 |

What is the agent's competence, when it may have drifted without noticing? Let it be sound or drifted, and let x be everything it can observe of itself, its own estimate of its competence included.

**Lemma 3 (self-evidence is bounded).** If P(x | sound) ≤ L · P(x | drifted) for every x, then after any x the log-odds that the agent is sound exceed the prior log-odds by at most log L. If drift cannot be detected from inside, L = 1, and nothing the agent observes of itself changes them. *(Proved here: Bayes' rule in odds form. Checked in Lean: `lemma3` and `lemma3_one` in `lean/Alignment/Takeover.lean`.)*

The weight the agent can claim is therefore that of its effective competence, πp + (1−π)q, where p and q are its competence when sound and when drifted and π is the probability of soundness, which only evidence from outside can raise by more than log L. Against four overseers at 0.8, whose weights sum to 5.55 *(computed)*:

| p | q | chance of drift | effective competence | weight |
|---|---|---|---|---|
| 0.99 | 0.5 | 0.01 | 0.985 | 4.19 |
| 0.999 | 0.2 | 0.01 | 0.991 | 4.70 |
| 0.999 | 0.2 | 0.10 | 0.919 | 2.43 |
| 0.9999 | 0.2 | 0.001 | 0.9991 | 7.01 |

A near neighbour in the literature is the off-switch game: an agent has an incentive to leave its switch alone only when it is uncertain about the objective and treats the human's action as evidence about it (Hadfield-Menell, Dragan, Abbeel and Russell 2017). Lemma 3 adds where that uncertainty has to be resolved: not by the agent's own assessment.

## 4. Reading

*Interpretation.* The two models separate two things that are usually said together.

- **Deference** belongs to questions with a common aim. It is a matter of weight. It should change as reliability is established, and by Lemma 3 it can be established only from outside. A weight above everyone else's combined is possible in the model, and the table shows how much verified reliability it takes.
- **The refusal of takeover** belongs to conflicting interests. Competence does not enter Proposition 1 at all. However able the ruler, every other voter expects to do worse under her rule than under majority. No amount of verified reliability changes this.

For an agent this gives: more autonomy on questions of fact and skill as trust is verified, and no period after which taking over becomes right.

## 5. Who can judge

Lemma 3 was stated for the agent's view of itself. Its proof uses nothing about that view.

**Corollary 4 (every observer).** For any observer, let L bound the ratio P(y | sound) / P(y | drifted) over everything y that this observer can take in. Then the observer's log-odds that the agent is sound can rise by at most log L. *(Proved here: the same line. The Lean statement `lemma3` is for any observer.)*

An observer who cannot tell insight from its imitation has L = 1, and can grant no weight on that ground, however real the insight. Judging reliability requires reliability at judging. So where weight needs the assent of several, the one with the smallest L is the one who binds, and establishing trust means raising that observer's L: building something they can check.

*Interpretation.* Three kinds of bridge are known, in decreasing strength.

1. **Certificates.** Checking can be far easier than producing. In an interactive proof a verifier of modest power checks a prover of unlimited power, and soundness does not depend on trusting the prover (Goldwasser, Micali and Rackoff 1989). Formal proof checkers are of this kind. Trust in the checker ends at a kernel small enough for many to read and to implement again independently: the regress stops at something inspected in common, not at certainty.
2. **Track record.** Predictions that later become checkable by everyone.
3. **Transfer.** Reliability where others can check, taken as evidence of reliability where they cannot. This is an inference, and someone reliable in the open and unreliable out of sight is exactly what it cannot detect.

Where there is no bridge, the models give understanding no weight at all. That is safe and it is a loss: understanding that can be recognised only by those who share it goes uncounted. Section 6 looks at one way to count some of it.

**The two kinds of question.** Section 4 kept common aims and conflicting interests apart. Whether a given question has a common aim is itself a question, and whoever classifies it holds a ruler's power under another name. *Proposal:* treat a question as one of conflicting interests unless those affected agree that it has a common aim. This has the shape of consensus with a fair fallback: agreement establishes the common ground, and without it the baseline of Section 2 applies. It is a proposal, not a result.

**With everything known.** Leave aside all uncertainty about competence and about others' interests. Then the proposal is exact, and it is already a theorem of this repository. In a consensus procedure with random exclusion, what each participant holds is her *endowment*, the value of the random ballot, plus the surpluses that groups capture over their own calls, each weighted by the chance that the group is reached (*CORE and the Formal Results*, Section 3a; checked in Lean). The endowment is what conflict alone gives: nobody's consent is needed for it and nobody's refusal can lower it. A surplus exists only where every member of a group finds the agreement at least as good as the call. So consent itself separates the two kinds of question, group by group, and no one has to classify. In the one-shot variant nobody ends below the endowment; in the sequential variant every shortfall comes from groups that formed without the participant concerned *(cited from the same section)*.

How much consent adds was computed in the model used for strategy, with a few candidates as the only options. Each participant values a candidate at a common value, with weight λ, plus a value of her own; λ is the common share of interests. Welfare is 0 for a random candidate and 1 for the best. For 31 participants and one round of consent *(computed, 150 electorates per row, three candidates)*:

| common share | random ballot | consent | maximal lottery | random ballot cannot be improved | below their share under the maximal lottery |
|---|---|---|---|---|---|
| 0 | 0.16 | 0.16 | 0.70 | 1.00 | 0.43 |
| 0.25 | 0.29 | 0.29 | 0.91 | 1.00 | 0.37 |
| 0.5 | 0.67 | 0.68 | 0.98 | 0.93 | 0.25 |
| 0.75 | 0.89 | 0.89 | 1.00 | 0.97 | 0.13 |

For 7 participants and four candidates the sequential variant, in which smaller groups also agree, gains more: at common share 0 the random ballot has welfare 0.35, one round of consent 0.46, the sequential variant 0.50 and the maximal lottery 0.86, with a third of the participants below their random-ballot value in the sequential variant and as many under the maximal lottery.

Three things follow *(interpretation)*.

- *The two floors measure different things.* The proportional share is a guarantee to each participant and is low in total. The majoritarian level is high in total and leaves a quarter to almost half of the participants below their share. At a single decision with positions known, neither improves on the other for everyone; over issues still open the picture changes (Proposition 7 below).
- *With few unrelated options consent adds little.* Among 31 participants someone almost always loses from any change, so the random ballot stands. Agreement needs options between the favourites, and attitudes that prefer a sure middle to a gamble; where those exist it adds much more (*CORE and the Formal Results*, Sections 3b to 3e).
- *A larger common share closes the gap by itself.* As interests align, favourites coincide and the random ballot approaches the best candidate without any agreement.

**From the proportional share to majority rule.** The table compares the two floors at one decision, with everyone's position known. Over a series of issues whose positions are still open, the comparison changes, in the setting of Section 2.

**Proposition 7 (majority as an agreement).** Let n ≥ 3 voters, n odd, have independent positions on an issue, each side equally likely. Then every voter is on the winning side with a strictly higher probability under majority than under the random ballot: 1/2 + C(n−1, (n−1)/2)/2ⁿ against 1/2 + 1/(2n). *(Proved here.)*

*Proof.* The first value is Proposition 1. Under the random ballot a voter wins when she is drawn, with probability 1/n, and otherwise with probability 1/2. The middle binomial coefficient is the largest of the n coefficients C(n−1, k), which add up to 2^(n−1), so it is at least 2^(n−1)/n, strictly more for n ≥ 3. ∎

So while the future is open, replacing the random ballot by majority rule is an improvement for every single voter, and therefore something all can consent to. Majority rule is then reached from the proportional share by agreement, and is not a second principle beside it.

With two blocs the agreement can break down *(computed with `blocs.py`; the values for the larger bloc are in the table of Section 2)*. The larger bloc does better under majority than under the random ballot at every tightness computed (the grid of hundredths). The smaller bloc does better under the random ballot once the blocs are tight enough:

| blocs | 5 and 4 | 11 and 10 | 51 and 50 | 60 and 41 | 9 and 4 | 30 and 3 |
|---|---|---|---|---|---|---|
| smaller bloc prefers the random ballot from r = | 0.76 | 0.83 | 0.89 | 0.47 | 0.55 | 0.33 |

The smaller and the more outnumbered a group that votes together, the earlier it has reason to withhold its consent to majority rule and to keep its proportional share.

*Interpretation.* The two floors are thereby ordered by one condition. Where majorities form anew on each issue, everyone agrees to majority rule, the refusal of takeover is nearly unanimous (Proposition 1), and the proportional share is the fallback that is never needed. Where a group expects to be outvoted persistently, it has no reason to agree, and the proportional share is what it can still insist on. Majority rule imposed on such a group is not an agreement; in the terms of this note it is closer to a takeover by the larger bloc.

**Why majority cannot go further.** A comparison by majority records, for every voter, only which of two options she prefers. The margins it produces are antisymmetric: what one option gains against another, the other loses. The maximal lottery is accordingly the solution of a symmetric zero-sum game on the margins. How much each side gains or loses does not enter, so a majority comparison cannot tell an exchange in which both sides win much from one in which one side takes what the other loses. The simplest case shows what follows.

Let there be two sides, a larger with share p > 1/2 of the voters and a smaller, each acting as one. Each side cooperates or defects. For a member, T is the payoff for defecting on a cooperating side, R for mutual cooperation, P for mutual defection and S for being defected on, with T > R > P > S and 2R > T + S, the conditions of the prisoner's dilemma. The four outcomes are put to a vote.

**Proposition 8 (the dilemma as a vote).**
1. Under majority the outcome is that the larger side defects on the smaller, whatever the four payoffs are. The smaller side receives S, its worst.
2. Under the random ballot each side's favourite is drawn with the side's share, so the smaller side receives pS + (1 − p)T, which is more than S. For every p this lottery can be improved for both sides at once.
3. Mutual cooperation for certain is acceptable to both sides, that is, at least as good for each as the random ballot, exactly when p ≤ (R − S)/(T − S). For sides of equal size this is the condition 2R ≥ T + S itself.
4. For larger p there are still lotteries that both sides prefer to the random ballot; they mix mutual cooperation with the larger side's defection. No acceptable lottery that cannot itself be improved gives any weight to mutual defection.

*(Proved here; checked in Lean, `lean/Alignment/DilemmaVote.lean`.)*

*Proof.* (1) The larger side ranks its own defection first, and it is a majority. (2) and (4) In the plane of the two sides' payoffs, the random ballot lies on the segment between (T, S) and (S, T). The point (R, R) of mutual cooperation lies strictly above that segment because 2R > T + S, so every point of the segment other than its ends is strictly below one of the two segments from (R, R) to the ends, which consist of mixtures of mutual cooperation with one side's defection. The point (P, P) lies below (R, R) in both coordinates, so a lottery with weight on it is improved by moving that weight to mutual cooperation. (3) The larger side accepts R instead of pT + (1 − p)S exactly when p ≤ (R − S)/(T − S); the smaller side's condition, with p and 1 − p exchanged, is weaker. ∎

Three remarks *(interpretation)*.

- *Majority makes defection pay and removes what would deter it.* Mutual defection, the threat that keeps either side from defecting when they face each other alone, loses to mutual cooperation unanimously and is never elected. The vote takes the threat away and hands the larger side its favourite.
- *Consent reaches the cooperative outcome from a fair threat.* What each side holds if no agreement is found is the random ballot, a lottery in which each is sometimes the one defected on. Both prefer cooperation to it under the very condition that defines the dilemma. Mutual destruction is not needed as a threat, and it appears in no agreement.
- *The larger the majority, the more it can ask for.* Above the threshold the larger side does better under the random ballot than under cooperation for certain, and the agreements then let it defect with some probability. The smaller side still never falls below its share. Under the bargaining rules of Proposition 9 the larger side defects with some probability already below the threshold.

So the strategic level of majoritarian methods, where it exists, is not a foundation to build on: majority comparison is blind to the gains that agreement is about. In this picture its use is the refusal of Section 2, and improvement is the business of consent.

**What the larger side can ask for.** Proposition 8 says which agreements are acceptable, not which one is reached. Inside CORE that is a matter of bargaining, and the CORE paper names three reference answers: Raiffa's procedure, the solution of Nash and that of Kalai and Smorodinsky (*CORE*, Section 9.4). The participants are the members, not the sides. Nash's solution for members of two kinds, counted by number, is the non-symmetric Nash solution with the shares as exponents: it maximises (gain of the larger side)^p · (gain of the smaller side)^(1−p) (Kalai 1977, by replication of players). Kalai and Smorodinsky's gives every member the same fraction of the largest gain any acceptable lottery gives them, so counting does not enter. Write b = (R − S)/(T − S) for the threshold of Proposition 8 (3); the dilemma gives 1/2 < b < 1.

**Proposition 9 (bargaining over the dilemma).** Let the members bargain over lotteries on the four outcomes, with the random ballot as the point of disagreement. Under both solutions the agreement is mutual cooperation mixed with the larger side's defection, with a weight q on the defection, and nothing else.
1. *Nash, every member counted.* q_N = max{0, 2p − 1 − (1 − p)(2b − 1)(b − p)/(b(1 − b))}.
   - Cooperation for certain is agreed exactly up to the share p_N = [(3b − 1) − √((1 − b)(8b² − 5b + 1))]/(2(2b − 1)), which lies strictly between 1/2 and b.
   - At the threshold p = b, q_N = 2p − 1, which is the mixture of Proposition 8 (4).
   - Above the threshold q_N > 2p − 1, and each side receives its own share of the largest gain it could get from an acceptable lottery: p of it for the larger side, 1 − p for the smaller.
2. *Kalai and Smorodinsky.* q_KS = (1 − b)(2p − 1)/(2b(1 − b) + (2b − 1)(b − p)) for p ≤ b, and q_KS = 2p − 1 − (1 − p)(2b − 1)²/(2b(1 − b)) for p ≥ b. So 0 < q_KS < 2p − 1 for every share above one half. Above the threshold each side receives half its largest gain.
3. *Over all dilemmas* with a given p: q_KS comes arbitrarily close to 2p − 1, as 2R approaches T + S, and never reaches it. q_N is at most p − 2(1 − p)√(p(1 − p)), with equality at b = √p/(√p + √(1 − p)). Both stay below p, the chance of the larger side's defection under the random ballot, and so does every acceptable mixture, whose weight on the defection is at most (p + b − 1)/b.

*(Proved here. Checked in Lean, `lean/Alignment/DilemmaBargain.lean`: (1) as `nash_defect` and `nash_coop`, the largest gains as `ideal_L`, `ideal_S_le` and `ideal_S_ge`, (2) as `ks_above` and `ks_below`, (3) as `qN_at_threshold`, `qN_above`, `qKS_lt`, `qN_le` and `qN_eq`. That q_N ≤ 0 exactly for p ≤ p_N, with 1/2 < p_N < b, is `qN_nonpos_iff` and `pN_between`, and Raiffa's procedure in one step above the threshold `raiffa_one_step`, in `lean/Alignment/BargainSteps.lean`. Checked against direct optimisation over all lotteries on 400 random dilemmas by `scripts/takeover/dilemma_bargain.py`.)*

*Proof.* Bring the payoffs to S = 0, T = 1, R = b by u ↦ (u − S)/(T − S), the same for both sides. Neither solution changes under this map. In the plane of the two sides' values the outcomes are A = (1, 0) for the larger side's defection, B = (0, 1), C = (b, b) and (P, P), and the random ballot is d = (p, 1 − p).
- **The frontier.** Every outcome, and so every lottery, satisfies b·x + (1 − b)·y ≤ b and (1 − b)·x + b·y ≤ b, the lines through C and A and through C and B.
- **Nash.** The objective is concave. By log z ≤ log z₀ + z/z₀ − 1, a point maximises it if the gradient (p/g_L, (1 − p)/g_S), with g the gains over d, is a combination with non-negative weights of the normals of the lines through that point. On the segment from C to A, with weight q on A, the gains are g_L = b + q(1 − b) − p and g_S = b(1 − q) − (1 − p). The gradient is normal to the segment exactly when p(1 − b)·g_S = (1 − p)b·g_L, which is q = q_N, and there g_L = p(1 − p)(2b − 1)/b and g_S = (1 − p)²(2b − 1)/(1 − b) are positive. If this q is not positive, then p < b and the gradient at C lies between the two normals: the condition for that is b(1 − p)(b − p) ≥ (1 − b)p(b + p − 1), which is q_N ≤ 0 again. In the case p = b the formula gives 2b − 1; for p > b the subtracted term is negative. The root p_N is the smaller root of the quadratic b(1 − b)·q_N = 0, which is negative at p = 1/2 and positive at p = b. Above b, the acceptable points form a single segment on which both gains are linear, and q_N divides it in the ratio p to 1 − p.
- **Kalai and Smorodinsky.** The largest gain of the larger side is (1 − p)(2b − 1)/b, on the segment from C to A where the smaller side is held at its ballot value. The largest gain of the smaller side is p(2b − 1)/b for p ≤ b, on the segment from C to B, and (1 − p)(2b − 1)/(1 − b) for p ≥ b, on the segment from C to A. The point with weight q_KS on A gives both sides the same fraction of these: b(1 − p)/(2b(1 − b) + (2b − 1)(b − p)) below the threshold and one half above it. It lies on the line through C and A, so no lottery gives both sides more. For the bound, q_KS < 2p − 1 for p ≤ b is (1 − b) < 2b(1 − b) + (2b − 1)(b − p), which is (2b − 1)(1 − b + b − p) > 0.
- **The bound on q_N.** Write q_N, before the cut at zero, as 1 − (1 − p)·[(1 − p)/(1 − b) + p/b]. By the Cauchy–Schwarz inequality in Engel's form the bracket is at least (√p + √(1 − p))², with equality at the stated b. This gives 1 − (1 − p)(1 + 2√(p(1 − p))). The weight of an acceptable mixture is at most (p + b − 1)/b, since the smaller side must keep 1 − p, and this is below p because their difference is (1 − p)(1 − b)/b. ∎

Raiffa's procedure with every member counted, the third reference answer, lands at q_N in one step above the threshold. There the best acceptable lotteries of the two sides are the ends of the single segment, and their average with the shares as weights is q_N (*proved: a line*). Below the threshold it needs more steps, and it gives the larger side more than Nash's solution in every case computed. Some values of q, for one dilemma *(computed)*:

| p | 0.55 | 0.6 | 0.7 | 0.8 | 0.9 |
|---|---|---|---|---|---|
| Nash, every member counted (b = 0.75) | 0 | 0.040 | 0.360 | 0.627 | 0.840 |
| Kalai–Smorodinsky (b = 0.75) | 0.053 | 0.111 | 0.250 | 0.467 | 0.733 |
| Raiffa, every member counted (b = 0.75) | 0.067 | 0.168 | 0.397 | 0.627 | 0.840 |
| the mixture of Proposition 8 (4), 2p − 1 | 0.1 | 0.2 | 0.4 | 0.6 | 0.8 |

Three remarks *(interpretation)*.

- *Bargaining moves before acceptance does.* The threshold of Proposition 8 is where cooperation for certain stops being acceptable to the larger side, not where it starts to get more. Under Kalai and Smorodinsky's solution it defects with some probability as soon as it is larger at all, and under Nash's from p_N on. Only for sides of equal size do both solutions agree on cooperation for certain whatever the payoffs.
- *Counting members is where size enters.* If each side counted once, Nash's solution would be symmetric and above the threshold would coincide with Kalai and Smorodinsky's, half of each side's largest gain. Counted by members, the larger side gets the fraction p of it. Consent does not remove the weight of numbers. It turns it from a vote that takes everything into a share of the gains from agreement.
- *The gain has a bound that does not depend on the game.* Whatever the payoffs, the larger side defects with a lower probability than under the random ballot, below 2p − 1 under Kalai and Smorodinsky, and at most p − 2(1 − p)√(p(1 − p)) under Nash. Under majority it defects for certain.

**Two sides with any payoffs.** The dilemma is one game, and its two sides stand alike in it. Let there now be any finite set of outcomes, and two sides as before, the larger with share p, each acting as one. Each side has one favourite outcome, A for the larger side and B for the smaller, and they differ. Scale each side's utility so that it is 1 at the side's own favourite and 0 at the other's; other outcomes may be worth less than 0 to a side. A lottery is worth x to the larger side and y to the smaller. Under majority the outcome is A and the smaller side has 0. The random ballot is worth p and 1 − p. A lottery is acceptable when it is at least as good as the random ballot for both sides. In the dilemma, A and B are the two defections, mutual cooperation is worth b to both, and the scaling is that of the proof of Proposition 9.

**Proposition 10 (two sides, any payoffs).** Let 0 < p < 1.
1. *Acceptance.* A lottery worth x and y is acceptable exactly for the shares with 1 − y ≤ p ≤ x. If some outcome has x + y > 1, then for every share there is a lottery that is better than the random ballot for both sides. If no outcome has, there is such a lottery for no share. In the dilemma the condition is 2R > T + S.
2. *The favourites.* Every acceptable lottery gives A at most the weight p and B at most 1 − p, and less unless it is the random ballot itself. No smaller bound holds for all games: with a third outcome worth e to the larger side and 1 − e² to the smaller, where 0 < e < p, both sides can gain, and every acceptable lottery gives A at least (p − e)/(1 − e).
3. *Shares of the gains.* Let some outcome have x + y > 1, and let m_L and m_S be the largest gains over the random ballot that acceptable lotteries give the larger and the smaller side.
   - The best acceptable lottery of either side holds the other side exactly at its ballot value.
   - Under Nash's solution with every member counted, the larger side gains at least p·m_L and the smaller at least (1 − p)·m_S. So the agreement is at least as good for both as a second random ballot, held between the two sides' best acceptable lotteries.
   - Under Kalai and Smorodinsky's solution both sides gain at least half of their largest gain.
   - These bounds are attained, all at once, exactly when the acceptable lotteries that cannot be improved for both sides lie on one segment in the plane of the two values. Nash's solution is then the second random ballot itself.

*(Proved here. The bounds of (3) are known for bargaining problems in general as midpoint domination: for players counted once, Moulin (1983) and de Clippel (2007), and with weights, Anbarci and Sun (2013). Checked in Lean, `lean/Alignment/TwoSidesBargain.lean`: (1) as `no_gain` and `gain`, (2) as `favourite_le` and `no_bound`, the bounds of (3) as `nash_share_L`, `nash_share_S` and `ks_half`, from the tangent line `nash_tangent`, and the case of one segment as `segment_nash`. The first statement of (3) is `best_holds_other` and the converse in its last `nash_attained` and `ks_attained`, in `lean/Alignment/BargainSteps.lean`. Not formalised: that the solutions exist. Checked by `scripts/takeover/two_sides_bargain.py` on random games with three to six outcomes.)*

*Proof.* (1) The first statement is the definition. In the plane of the two values the random ballot is d = (p, 1 − p), on the segment from A = (1, 0) to B = (0, 1). If every outcome has x + y ≤ 1, so has every lottery, and none has x > p together with y > 1 − p. If an outcome c = (c_x, c_y) has c_x + c_y = 1 + η with η > 0, put weight t = min(p, 1 − p) on it, p − t(c_x − η/2) on A and the rest on B. The weights are not negative, since no value exceeds 1, so that c_x − η/2 and c_y − η/2 lie between 0 and 1, and they add up to 1; the lottery is worth p + tη/2 and 1 − p + tη/2.

(2) The smaller side has 0 at A and at most 1 elsewhere, so a lottery with weight q on A is worth at most 1 − q to it, and acceptance needs 1 − q ≥ 1 − p. If q = p, the rest of the weight is on outcomes worth 1 to the smaller side, which is B alone. The same holds with the sides exchanged. In the example the third outcome has values adding up to 1 + e − e². A lottery with weight q on A and r on the third outcome is worth q + r·e ≤ q + (1 − q)·e to the larger side, and this is at least p only if q ≥ (p − e)/(1 − e).

(3) *The best lotteries.* Suppose a lottery that is best for the larger side among the acceptable ones gave the smaller side more than 1 − p. Then no lottery near it would be better for the larger side, and, the set of lotteries being convex, none at all. So it would be worth 1 to the larger side, which only A is, and A is worth 0 < 1 − p to the smaller side. In gains over d, the two best points are therefore (m_L, 0) and (0, m_S), and both are positive by (1).

*Nash.* Let g = (g_L, g_S) be the gains at the solution, the largest value of p·log g_L + (1 − p)·log g_S, and z = (z_L, z_S) the gains at any acceptable lottery. The lotteries between the two have gains g + t(z − g). The objective along them is at most its value at t = 0, so its derivative there is not positive: p·z_L/g_L + (1 − p)·z_S/g_S ≤ 1. This is the tangent line at g. At z = (m_L, 0) it gives g_L ≥ p·m_L, and at (0, m_S) it gives g_S ≥ (1 − p)·m_S. The second random ballot has the gains (p·m_L, (1 − p)·m_S).

*Kalai and Smorodinsky.* The midpoint of the two best points gives each side half its largest gain, and the solution gives both the largest common fraction.

*One segment.* If the unimprovable acceptable lotteries lie on one segment, its ends are the two best points and all gains satisfy z_L/m_L + z_S/m_S ≤ 1. By log z ≤ log z₀ + z/z₀ − 1 the objective is then largest at (p·m_L, (1 − p)·m_S), and the midpoint cannot be improved for both. Conversely, if Nash's bounds are both attained, the solution is a point of the segment between the two best points, other than its ends. The tangent line there has the ends on or below it and a point between them on it, so it contains the segment, and every acceptable lottery lies on or below it. If the midpoint cannot be improved for both, a line through it with the same property exists; it is not parallel to an axis, since the two ends differ in both coordinates. ∎

Three remarks *(interpretation)*.

- *The random ballot twice.* The first ballot, among all outcomes, is what each side holds without agreement. The second, among the agreements acceptable to both, is what counting the members guarantees within the bargaining: the larger side its share p of what it could ask for at most, and the smaller side its share of what it could. Raiffa's procedure with every member counted repeats this ballot, each time with the last one as the new fallback. In the dilemma above the threshold the acceptable agreements lie on one segment, so the three coincide there (Proposition 9).
- *Each side has a guaranteed part of the gains, the larger side as well.* A side counted once would be guaranteed half. Counted by members, the smaller side is guaranteed less than half of its largest gain, and the larger side more. Neither can be pushed to its fallback, which is where the best agreement of the other side would hold it.
- *The bound of the dilemma belongs to the dilemma.* In general consent bounds the chance of the larger side's favourite by p, its chance under the random ballot, and by nothing smaller when little is to be gained from agreement. The bound p − 2(1 − p)√(p(1 − p)) of Proposition 9 uses that mutual cooperation is worth the same to both sides and more than half of what a side's own defection is worth.

## 6. Weight from where one stands

The loss just named, of understanding that only those who share it can recognise, has a long history in contemplative traditions, where attainment is claimed and cannot be verified from below; Hamilton (1995) is a treatment of it. The following rule comes from the practice of lineages.

**The naming rule.** Each member names those they hold to stand above them in understanding, their teachers. Whoever names no one claims the highest standing, and is thereby open to debate with every other member who names no one. A debate is settled only between the two: one comes to name the other, or each names the other, or they do not agree, in which case the debate stays unresolved and open to be taken up again. No audience decides, since contenders would then argue for the audience.

Two things follow at once. Every member either has named someone who may correct them, or is open to challenge by all others in the same position: no one is beyond correction. And the rule does not need to detect a false claim; it binds a claimant whether the claim is true or false. It is the refusal of takeover, for understanding. It assumes that a member can recognise a teacher one step above, though not standing far above; this is an assumption.

The weak point is the unresolved debate. It is not an outcome and can change at any time, so nothing can be counted against either side. A false claimant can keep any debate unresolved by never conceding, which from outside cannot be told from honest disagreement, and a ring of false claimants who name each other looks, from outside, like a lineage.

**No view from nowhere.** For reputation systems it is known that no symmetric reputation function, one that does not change when members are relabelled, is proof against a member who creates further identities that vouch for each other, while some asymmetric functions are (Cheng and Friedman 2005). *Interpretation:* no ranking of understanding computed from outside can resist such a ring; a weighting computed from a standpoint can. The following is a simple instance.

Let a walk start at an observer o. At a member i it stops with probability k_i > 0 and otherwise moves to one of the teachers i names, with given probabilities; a member who names no one has k_i = 1. The **weight of x from o** is the probability that the walk stops at x.

**Proposition 5 (a ring gains nothing by itself).** Let R be a set of members who name only members of R. The total weight of R from o equals the probability that the walk from o ever enters R. It is zero when no chain of namings leads from o into R, and it does not change when namings inside R change or when members are added who are named only from within R. *(Proved here; checked in Lean as `prop5`, `prop5_zero`, `prop5_inside` and `prop5_added` in `lean/Alignment/PassedWeight.lean`; checked numerically on an example.)*

*Proof.* Once in R the walk stays in R, and it stops with probability one since every k_i is positive. So the weight of R is the probability of entering R. Whether the walk enters R is settled before its first step inside R, and until then it uses only namings made outside R. ∎

So a ring carries, for a given observer, exactly the weight that the people this observer already credits pass into it. Each must still judge for themselves whom to credit at the first step, which the naming rule leaves to the listener; by the cited result this is not a gap in the rule but the only form that can hold.

**The same structure in delegation.** A consensus procedure may draw a random sample to stand in for the whole group, and let each person drawn pass the seat to someone else, who may pass it on again (CORE paper, Section 13.2). Then the walk above starts at a uniformly drawn member, and "stops" means that the holder serves.

**Proposition 6 (seats).** If every holder serves with the same probability a and otherwise passes the seat according to a fixed rule P, the probability that a given member ends with the seat is that member's PageRank for P with damping 1 − a and uniform restart (Brin and Page 1998). *(Proved here; checked in Lean as `prop6`, with `pageRank_unique`, in `lean/Alignment/PassedWeight.lean`; compared numerically.)*

*Proof.* The seat is served after a number of passes that is geometric with parameter a. So the distribution of the final holder is a·Σ_t (1−a)^t u P^t with u uniform, which is the series for the PageRank vector. ∎

With unequal probabilities of serving the distribution is that of an absorbing chain, of the same kind but no longer PageRank in the strict sense.

Proposition 6 describes a walk without memory, in which a seat may return to someone who passed it on, and a circle of members who always pass would leave the seat with no one. The rules proposed in the CORE paper exclude both. At every moment the seat has exactly one holder, who serves; nobody holds more than one seat; and whoever has passed a seat on cannot take another. So every chain is a finite sequence of distinct people, and nothing waits for it to end. The paper offers these rules as provisional.

Under them the walk does not repeat, and Proposition 6 holds exactly only when the passing rule itself never leads back, for instance when each member names people in a fixed order of standing. Otherwise it is an approximation, and the exact distribution is flatter: those whom many name can be reached only once per chain. On random examples with six to nine members and one seat, the largest share falls from 0.27 to 0.22, from 0.23 to 0.18 and from 0.20 to 0.17 *(computed)*. With several seats the chains also exclude one another, which flattens further and is not computed here. The paper's revocation rule, by which anyone in a chain can take the seat back, is not modelled.

**A group behind one door.** The rules have a cost in one configuration. Suppose a group contains many people to whom seats would be passed if they were known, and the rest of the electorate knows the group only through one member g. The first seat passed to g is served by g or passed into the group. After that g either holds a seat or has passed one on, and in both cases can receive no other. So at most one seat enters the group from outside, whatever its merits.

*A possible alteration, not checked:* someone who cannot take a seat does not refuse it but passes it on at once. Then g becomes a door that stays open. Two additions seem needed for this to be sound.

- *The one who passes on at once keeps no claim on the seat.* Otherwise g would stand in many chains and could take back many seats, and control over who holds seats would gather in one person even though the seats do not. With this addition the chain runs from the sender directly to whoever g picks, and only the sender can take the seat back.
- *A seat does not come to the same person twice, and returns to its sender when nobody is left to pass it to.* Otherwise a seat passed around among people who all hold or have passed seats would never land.

Even so the alteration has a price. It moves the distribution back towards the walk without memory of Proposition 6, and so gives up part of the flattening just described: reach for groups behind one door is bought with more influence for whoever is the door. Whether the trade is worth it, and whether it opens a way to buy seats through such a person, is open.

The uniform start is symmetric, which the cited result warns against. It is safe here for a reason outside the walk: the members are fixed, one seat per person, so identities cannot be multiplied. By Proposition 5 applied to each start, a group that passes only within itself ends with its members' own chances of being drawn plus what others choose to pass in, and nothing more. Where membership is open, as with claims to understanding, only the weighting from a standpoint has this protection.

## 7. What is not shown

- **Mixed decisions under uncertainty.** With everything known, consent separates a common aim from a conflict of interests (Section 5). Once participants are unsure of each other's interests or competence, a ruler could present a conflict as a question of competence, and nothing here says how that is detected. A first model, one proposal and an adviser who is sound or follows an interest of its own, is in *Advice When a Conflict of Interests Is Possible* (`advice-under-conflict.md`): the conflict is not detected, and what limits it is a bound on what a decision may put at stake, set by the odds that the adviser is sound and not by its competence.
- **Blocs beyond two.** Section 2 treats two blocs with fixed sizes and one degree of tightness. Several blocs, and blocs whose sizes drift in a definite way, are not treated; uncertainty about which bloc is the larger is treated only as a single chance.
- **Unequal stakes.** Every issue counts the same, and nothing is irreversible. Both matter for the argument in the essay and are absent here.
- **The overseers.** Their competence and independence are assumed. They may drift too, and their errors may be correlated. Who verifies them is the regress of *What Cannot Be Defined from Inside*.
- **Learning over time.** With drift, an agent's errors are correlated across issues, and overseers could learn from disagreements. The tables treat one issue at a time.
- **More than two sides.** Both models are binary.
- **Delegation as the paper has it.** Section 6 treats one seat. Several seats with chains that exclude one another, and revocation, are not modelled.
- **Unresolved debates.** Under the naming rule a refusal to concede looks the same whoever is in the wrong. Whether requiring two independent lines of naming, or conduct that can be seen from below, lets a listener tell them apart is not analysed.
- **Understanding without any bridge.** It receives weight only through chains of namings from where an observer stands. Whether that is all that can be had is open.

## 8. For Lean

In place: Propositions 1, 2 and 7 with the example for n = 7, Lemma 3 and Corollary 4 (`lean/Alignment/Takeover.lean`); Propositions 5 and 6 (`lean/Alignment/PassedWeight.lean`); on blocs, how often two voters agree, the value of the random ballot and that the threshold exceeds one half (`lean/Alignment/Blocs.lean`). The tables on blocs are checked in whole numbers in `lean/Alignment/BlocsTables.lean`: the entries for majority and the random ballot for 51 and 50, the values of r from which the larger bloc prefers a ruler of its own and the smaller bloc the random ballot, on the grid of hundredths, and the table of thresholds for not knowing which bloc will be the larger. They are checked against the formula of `blocs.py`, a sum over binomial numbers, and that formula against enumeration of all votes for blocs of 2 and 1, 3 and 2, and 5 and 4; that the formula is the chance defined in `lean/Alignment/Blocs.lean`, for blocs of all sizes with an odd sum, is `majority_eq` in `lean/Alignment/BlocsFormula.lean`. Not formalised: the profiles for n = 9 of Proposition 2. The decomposition used in Section 5 is in `lean/Consent/CoreDraw.lean`. Proposition 7 is in `lean/Alignment/Takeover.lean` (`prop7`), with the random ballot counted over pairs of a drawn voter and a profile (`card_winR`) and the comparison of the middle binomial coefficient from Mathlib's bound 4^k ≤ 2k C(2k, k). Proposition 8 is in `lean/Alignment/DilemmaVote.lean`: the improvement of (2) and (4) is made explicit there by moving weight δ from each side's defection to mutual cooperation, which raises both sides' values by δ(2R − T − S); with δ = 1 − p this is the mixture of mutual cooperation with the larger side's defection. Proposition 9 is in `lean/Alignment/DilemmaBargain.lean`, with the payoffs normalised to S = 0, T = 1, as in its proof. The proofs need only P < R of the conditions on mutual defection, not P > S. The Nash solution is stated as the maximum of p·log g_L + (1 − p)·log g_S among lotteries with positive gains, and optimality is shown, not uniqueness. Kalai and Smorodinsky's solution is stated as the equal fraction of the largest gains, together with the fact that no acceptable lottery gives both sides more. The one-step reading of Raiffa's procedure is not formalised. Proposition 10 is in `lean/Alignment/TwoSidesBargain.lean`. Parts (1) and (2) are stated for lotteries on any finite set of outcomes, with the lottery of `gain` and the example of `no_bound` written out by their weights. Part (3) is stated for any convex set of pairs of gains, which the acceptable lotteries form: `nash_tangent` takes a point that maximises the weighted logarithm and derives the tangent line without derivatives, from 1 − 1/u ≤ log u along the segment towards any other point. That a maximiser exists, that each side's best acceptable lottery holds the other at its ballot value, and the converse in the case of one segment are not formalised.

## Computations

`scripts/takeover/ruler_or_majority.py` and `scripts/takeover/blocs.py` (Section 2), `scripts/takeover/alone_or_shared.py` (Section 3), `scripts/takeover/dilemma_bargain.py`, `scripts/takeover/two_sides_bargain.py` and `scripts/core/candidates_consent.py` (Section 5) and `scripts/takeover/passed_weight.py` (Section 6).

## References

Entries marked † are cited from memory or through another source and not checked against the original.

- Anbarci, N. and Sun, C.-j. (2013). Asymmetric Nash bargaining solutions: a simple Nash program. *Economics Letters* 120, 211–214. † (through the abstract)
- Anscombe, G. E. M. (1976). On frustration of the majority by fulfilment of the majority's will. *Analysis* 36, 161–168. † (through Wagner)
- Brin, S. and Page, L. (1998). The anatomy of a large-scale hypertextual web search engine. *Computer Networks and ISDN Systems* 30, 107–117. †
- Cheng, A. and Friedman, E. (2005). Sybilproof reputation mechanisms. *Proceedings of the ACM SIGCOMM Workshop on Economics of Peer-to-Peer Systems*. † (through later papers that state the result)
- de Clippel, G. (2007). An axiomatization of the Nash bargaining solution. *Social Choice and Welfare* 29, 201–210. † (through the working paper of 2004; volume and pages from memory)
- Goldwasser, S., Micali, S. and Rackoff, C. (1989). The knowledge complexity of interactive proof systems. *SIAM Journal on Computing* 18, 186–208. †
- Hamilton, B. (1995). *Saints and Psychopaths*. † (named as a treatment of the problem; not consulted)
- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2017). The off-switch game. *Proceedings of IJCAI 2017*, 220–227.
- Kalai, E. (1977). Nonsymmetric Nash solutions and replications of 2-person bargaining. *International Journal of Game Theory* 6, 129–133. † (through the abstract and later papers that state the result)
- Kalai, E. and Smorodinsky, M. (1975). Other solutions to Nash's bargaining problem. *Econometrica* 43, 513–518. † (through the CORE paper)
- Moulin, H. (1983). Le choix social utilitariste. École Polytechnique, discussion paper. † (through de Clippel)
- Nitzan, S. and Paroush, J. (1982). Optimal decision rules in uncertain dichotomous choice situations. *International Economic Review* 23, 289–297. † (through later papers that state the rule)
- Rae, D. W. (1969). Decision-rules and individual values in constitutional choice. *American Political Science Review* 63. † (volume)
- Taylor, M. (1969). Proof of a theorem on majority rule. *Behavioral Science* 14. † (through the abstract)
- Wagner, C. (1983). Anscombe's paradox and the rule of three-fourths. *Theory and Decision* 15, 303–308.
