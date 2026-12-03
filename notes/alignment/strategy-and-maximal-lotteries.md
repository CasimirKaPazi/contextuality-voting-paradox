# Strategy and the Maximal Lottery

*Working note. It concerns section 4 of* The Floor and the Open Question, *which conjectures that strategic voting settles on the maximal lottery. A simple model of strategic approval voting with a memory of polls is set up. The rule by which voters answer a poll, the leader rule, is an assumption about their behaviour and not a consequence of rationality; Section 2 says why. Propositions 1 and 2 are proved here by hand and are not checked in Lean; the convergence is computed, on 240 random profiles and a few cyclic ones, and is not proved; it does not survive when voters depart from the leader rule (Section 4, computed); Section 5 is interpretation.*

## 1. The question

Honest score voting would elect what is best for all, and it invites exaggeration. If everyone exaggerates as far as it pays, ballots become approval ballots chosen with an eye on who is likely to win. Does this strategic play have a resting point, and is it the maximal lottery, the lottery that no other lottery beats by majority?

## 2. The model

There are n voters with strict rankings of m candidates, and m_xy is the number who prefer x to y minus the number who prefer y to x. The election is by approval.

A **poll** names a leader L and a challenger R. A voter answers a poll by the **leader rule**: she approves every candidate she prefers to L, and approves L itself if she prefers L to R. The rule is due to Laslier (2009), who derives it for a large electorate with small independent mistakes in the recording of ballots. The derivation is not available here as a foundation, for two reasons. His voters reason on ties of two candidates only: that ties of three or more are neglected is an explicit assumption of the paper, and its appendix shows by an example that it cannot be derived. And the order of ties on which the rule rests fails in his model for candidates ranked third or lower, so that exact best replies weigh such a candidate against a mixture of the front-runners and not against the leader alone (*The Common Rationale*, `notes/strategic-information/rationale.md`, Sections 1 and 3, where the order is stated as assumption (T)). The leader rule is therefore taken here as a rule of behaviour: voters who hold (T). What follows from it is proved below from the rule itself.

Under the leader rule, without a Condorcet winner no single poll confirms itself. The poll (L, R) returns as the next poll only if R is the candidate whom most voters prefer to L and L still beats R, and then L loses to no one. So the play has to go on, and there are rounds. In each round every voter recalls one earlier poll, drawn uniformly from all polls so far, and answers it. The electorate is large, so the scores are their expectations. The two highest scores give the next poll, which joins the history. The history starts with one poll for every ordered pair.

## 3. What can be proved

Let π(L, R) be the frequency of the poll (L, R) in the history and q_L = Σ_R π(L, R) the frequency with which L has led. Write

- g_x = Σ_L q_L m_xL, the margin of x against the lottery q, and
- h_x = Σ_R π(x, R) m_xR, the margin of x against its own challengers, weighted by how often x has led.

**Proposition 1 (scores).** The expected score of x is n/2 + (g_x + h_x)/2. *(Proved here.)*

*Proof.* A voter who recalls a poll led by L ≠ x approves x when she prefers x to L; there are (n + m_xL)/2 such voters. A voter who recalls a poll (x, R) approves x when she prefers x to R; there are (n + m_xR)/2. Summing with the frequencies gives the claim. ∎

**Proposition 2 (maximal lotteries can rest).** Let q be a maximal lottery. If its support has more than one candidate, challengers can be assigned so that h_x = 0 for every x, and with any such history all candidates in the support have score n/2 and all others at most n/2. If its support is a single candidate, that candidate has the highest score whoever the challenger is. *(Proved here.)*

*Proof.* Maximality means g_y ≤ 0 for every y, with g_x = 0 on the support. For x in the support, g_x = 0 is a weighted sum of the margins of x against the other candidates of the support, with positive weights. So either all these margins vanish, or x beats one and loses to another, and a mixture of those two as challengers gives h_x = 0. Candidates outside the support never lead, so their h is zero and their score is n/2 + g_y/2. A single candidate x in the support loses to no one, so h_x ≥ 0 and g_y = m_yx ≤ 0 for all others. ∎

**The converse fails.** Scores also tie when g_x + h_x is the same for all candidates. In the profile with 7 voters ranking ABC, 6 ranking BCA and 5 ranking CAB, the lottery (0.5, 0.2, 0.3) is not maximal, yet with the polls (A,B), (A,C), (B,A), (B,C), (C,A), (C,B) at frequencies 0.2, 0.3, 1/14, 9/70, 1/6, 2/15 all three scores are equal. So a tie of scores alone does not single out the maximal lottery. What singles it out, if anything does, is the way the play moves: who actually comes second.

## 4. What is computed

For cyclic profiles with a voters ranking ABC, b ranking BCA and c ranking CAB, the long-run frequencies of the winner after 20,000 rounds:

| a, b, c | maximal lottery | voters recall a past poll | voters answer only the latest poll |
|---|---|---|---|
| 4, 3, 2 | 0.556, 0.111, 0.333 | 0.556, 0.113, 0.331 | 0.4, 0.4, 0.2 |
| 5, 4, 2 | 0.636, 0.091, 0.273 | 0.635, 0.091, 0.274 | 0.4, 0.4, 0.2 |
| 7, 6, 5 | 0.444, 0.222, 0.333 | 0.444, 0.220, 0.336 | 0.4, 0.4, 0.2 |

For random profiles of 31 voters, 60 profiles for each number of candidates, the largest difference between the frequencies and the maximal lottery after 20,000 rounds:

| candidates | profiles without a Condorcet winner | median | worst |
|---|---|---|---|
| 3 | 8 | 0.0000 | 0.005 |
| 4 | 14 | 0.0000 | 0.009 |
| 5 | 17 | 0.0000 | 0.011 |
| 6 | 16 | 0.0000 | 0.039 |

The median is zero because most profiles have a Condorcet winner, who then always wins. For the profile 7, 6, 5 the difference falls from 0.012 after a thousand rounds to 0.0005 after four hundred thousand, and both g and h approach zero for every candidate.

**Away from the leader rule.** Since the leader rule is an assumption, the same play was run for voters who depart from it in the direction that exact best replies take. Voters have utilities, drawn uniformly, and weigh a candidate other than the leader against a mixture of leader and challenger, with a fixed weight on the challenger; weight 0 is the leader rule. Of 40 profiles of 31 voters without a Condorcet winner, after 6,000 rounds:

| candidates | weight on the challenger | within 0.03 of the maximal lottery | locked on a single candidate |
|---|---|---|---|
| 3 | 0 / 0.05 / 0.1 / 0.25 | 40 / 10 / 5 / 1 | 0 / 4 / 10 / 20 |
| 4 | 0 / 0.05 / 0.1 / 0.25 | 40 / 2 / 1 / 1 | 0 / 10 / 13 / 24 |
| 5 | 0 / 0.05 / 0.1 / 0.25 | 40 / 6 / 3 / 0 | 0 / 5 / 9 / 13 |

A weight of one twentieth is enough to lose the maximal lottery on most profiles, and with larger weights the play increasingly comes to rest on one candidate, who is not a Condorcet winner since there is none. That agrees with the finding of the strategic-information thread that voters who weigh all ties have self-confirming polls that the leader rule excludes (*Plurality and Approval*). The fixed weight is a crude stand-in for the exact weights, which depend on the scores.

Two variants of the play under the leader rule do not reach the maximal lottery either.

- **Only the latest poll.** The play runs into a fixed cycle whose frequencies do not depend on the margins. That iterating the leader rule can cycle, and badly, is known (Kloeckner 2022).
- **A challenger drawn independently.** If voters recall a past leader and take as challenger another past leader at random, the play is often caught on a single candidate who is not a Condorcet winner, because a leader paired with weak challengers keeps its score. The poll has to report who actually came second.

## 5. Reading

*Interpretation.* For voters who follow the leader rule exactly, the maximal lottery is where strategic approval voting comes to rest, in the sense of long-run frequencies, provided voters remember. The result belongs to that corner. It uses only rankings, as the maximal lottery does, and it is lost as soon as intensities of preference enter the voters' replies, which for exact best replies they do. So the claim that strategy as such settles on the maximal lottery is not supported: what is supported is that one idealised form of strategic behaviour does. Nothing is at rest in any single round: someone wins each time. The lottery exists only over the course of the play. This agrees with the essay's claim that the strategic outcome is contextual, and adds that memory is what turns a cycle into a lottery.

The term g is what the classical procedure of fictitious play would use in the game of majority margins, whose equilibrium is the maximal lottery; that procedure is known to converge in such games (Robinson 1951). The term h is the correction that comes from the leader's own treatment under the leader rule. In the computations it dies out.

## 6. What is not shown

- **Convergence.** It is observed, not proved. A proof would have to show that h vanishes, which Proposition 2 only shows to be possible.
- **The voters' rule.** It is assumed (Section 2), and the result depends on it (Section 4). Where the play goes when voters weigh all ties, with weights that depend on the scores, is not examined beyond the crude version of Section 4; nor whether its resting points are maximal lotteries of some altered comparison between candidates.
- **Mixed beliefs.** Even under (T), a voter who holds a belief over several polls would weigh them together. Recalling one poll and answering it is a simpler behaviour, of the kind studied as best replies to a sample (Osborne and Rubinstein 1998).
- **Finite electorates and noise.** Scores are taken at their expectations.
- **Ballots finer than approval.** Whether exaggeration under score voting reduces to this model is assumed, not shown.
- **Ties.** With an odd number of voters the maximal lottery is unique. Ties in margins or scores are broken by the order of the candidates and not examined.
- **Lotteries over lotteries.** The refinement treated in *Maximal Lottery-Lotteries after the Counterexample* is not touched.

## 7. For Lean

Propositions 1 and 2 are small: a count, and an intermediate-value argument on finitely many margins.

## Computations

`scripts/strategy/leader_history.py`.

## References

Entries marked † are cited from memory and not checked against the source.

- Kloeckner, B. R. (2022). Cycles in synchronous iterative voting: general robustness and examples in approval voting. arXiv:2001.04216.
- Laslier, J.-F. (2009). The leader rule: a model of strategic approval voting in a large electorate. *Journal of Theoretical Politics* 21(1), 113–136. Read in full.
- Osborne, M. J. and Rubinstein, A. (1998). Games with procedurally rational players. *American Economic Review* 88. †
- Robinson, J. (1951). An iterative method of solving a game. *Annals of Mathematics* 54, 296–301. †
