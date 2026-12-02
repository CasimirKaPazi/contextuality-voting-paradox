# When the Refusal of Takeover Is Forced

*Working note. It tries to make precise two steps of* The Floor and the Open Question *(sections 6 and 8): that a majority must refuse every takeover, and that an agent unsure of its own soundness should stay correctable. Two elementary models are used, one for conflicting interests and one for a common aim. The theorems on majority rule and on optimal weights are cited; Propositions 1 and 2 and Lemma 3 are proved here by hand and are not checked in Lean; the tables are computed; the reading in Section 4 is interpretation. The models are deliberately small, and Section 5 lists what they leave out.*

## 1. The question

The refusal of takeover is claimed to be a floor: the one thing a majority can legitimately enforce, and the one thing an agent should enforce on itself. A floor that depended on who wants what would not be one. So the question is under which conditions the refusal follows for everyone, and under which it can fail.

## 2. Conflicting interests

There are n voters, n odd, and a series of m issues, each with two sides. A profile gives every voter a side on every issue. A voter's score is the number of issues decided her way. Two regimes are compared:

- **M**: every issue is decided by majority;
- **D_j**: voter j decides every issue.

**Proposition 1 (before the positions are known).** Let the positions be independent, each side equally likely. Under M a voter is on the winning side of an issue with probability

  1/2 + C(n−1, (n−1)/2) / 2ⁿ,

and under D_j every voter other than j with probability 1/2. So every voter other than j expects a strictly higher score under M, and the question "may j take over?" is answered no by n − 1 of n. *(Proved here; the numbers are computed.)*

*Proof.* A voter is on the winning side under M when at least (n−1)/2 of the other n − 1 share her side. By symmetry this has probability 1/2 plus half the probability that exactly (n−1)/2 of them do. Under D_j she wins when j shares her side. ∎

| n | 3 | 5 | 7 | 9 | 11 | 101 |
|---|---|---|---|---|---|---|
| winning side under M | 0.750 | 0.688 | 0.656 | 0.637 | 0.623 | 0.540 |

This is a small case of a known theorem: among all thresholds a committee could adopt, simple majority alone gives a typical member the best chance of being on the winning side (Rae 1969; proved by Taylor 1969).

**Proposition 2 (once the positions are known).** For n ≤ 5 there is no profile at which a strict majority of voters score strictly higher under some D_j than under M. For n = 7 and n = 9 there are such profiles. *(The first part is proved here and confirmed by exhaustive search for n = 3, m ≤ 5 and n = 5, m ≤ 4; the second is computed.)*

*Proof of the first part.* Let B be the set of issues on which j is in the minority. Outside B the two regimes decide alike. On an issue in B at most (n−3)/2 voters other than j share j's side. A voter other than j scores higher under D_j only if she shares j's side on more than half of B. Counting pairs of such a voter and an issue in B, the number k of these voters satisfies k·|B|/2 < |B|·(n−3)/2, so k ≤ n − 4. With j herself that is at most n − 3 voters, and a strict majority needs (n+1)/2. This is impossible for n ≤ 5. ∎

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

## 3. A common aim

Now every issue has a right answer that all want, and each judge is right independently with a known probability. The optimal rule is a weighted majority in which a judge of competence p has weight log(p/(1−p)) (Nitzan and Paroush 1982). Hence one judge deciding alone is optimal exactly when her weight exceeds the sum of all the others'. *(The rule is cited; the consequence is immediate.)*

So in this setting competence can justify deciding alone, and the threshold is steep. For an agent beside k overseers of competence ρ *(computed)*:

| overseers | 2 at 0.8 | 4 at 0.8 | 4 at 0.9 | 10 at 0.8 |
|---|---|---|---|---|
| alone is optimal above | 0.941 | 0.9961 | 0.99985 | 0.999999 |

What is the agent's competence, when it may have drifted without noticing? Let it be sound or drifted, and let x be everything it can observe of itself, its own estimate of its competence included.

**Lemma 3 (self-evidence is bounded).** If P(x | sound) ≤ L · P(x | drifted) for every x, then after any x the log-odds that the agent is sound exceed the prior log-odds by at most log L. If drift cannot be detected from inside, L = 1, and nothing the agent observes of itself changes them. *(Proved here: Bayes' rule in odds form.)*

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

## 5. What is not shown

- **Mixed decisions.** Real decisions combine a common aim with conflicting interests. The models treat them apart, and nothing here says how to separate the two in a given case. A ruler could present a conflict of interests as a question of competence.
- **Blocs.** Proposition 1 assumes independent positions. With stable blocs a minority can lose on every issue, and majority rule then gives it no more than a ruler from the majority would.
- **Unequal stakes.** Every issue counts the same, and nothing is irreversible. Both matter for the argument in the essay and are absent here.
- **The overseers.** Their competence and independence are assumed. They may drift too, and their errors may be correlated. Who verifies them is the regress of *What Cannot Be Defined from Inside*.
- **Learning over time.** With drift, an agent's errors are correlated across issues, and overseers could learn from disagreements. The tables treat one issue at a time.
- **More than two sides.** Both models are binary.

## 6. For Lean

All three statements are small: the formula of Proposition 1 as a count over the other voters' positions; the first part of Proposition 2 by the counting argument, with the example for n = 7 as a decidable check; Lemma 3 from Bayes' rule on a finite space.

## Computations

`scripts/takeover/ruler_or_majority.py` (Section 2) and `scripts/takeover/alone_or_shared.py` (Section 3).

## References

Entries marked † are cited from memory or through another source and not checked against the original.

- Anscombe, G. E. M. (1976). On frustration of the majority by fulfilment of the majority's will. *Analysis* 36, 161–168. † (through Wagner)
- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2017). The off-switch game. *Proceedings of IJCAI 2017*, 220–227.
- Nitzan, S. and Paroush, J. (1982). Optimal decision rules in uncertain dichotomous choice situations. *International Economic Review* 23, 289–297. † (through later papers that state the rule)
- Rae, D. W. (1969). Decision-rules and individual values in constitutional choice. *American Political Science Review* 63. † (volume)
- Taylor, M. (1969). Proof of a theorem on majority rule. *Behavioral Science* 14. † (through the abstract)
- Wagner, C. (1983). Anscombe's paradox and the rule of three-fourths. *Theory and Decision* 15, 303–308.
