# Strategy and the Maximal Lottery

*Working note. It concerns section 4 of* The Floor and the Open Question, *which conjectures that strategic voting settles on the maximal lottery. A simple model of strategic approval voting with a memory of polls is set up. The rule by which voters answer a poll, the leader rule, is an assumption about their behaviour and not a consequence of rationality; Section 2 says why. Propositions 1 to 3 are proved here and checked in Lean (`lean/Alignment/StrategyLottery.lean`); the convergence is computed here, on 240 random profiles and a few cyclic ones; it has since been proved in continuous time, and in rounds for three candidates and for any number whose majority relation has strong components of at most three (*The Leader Rule with Memory as Fictitious Play*, Propositions 1, 2, 6 and 7), and without a rate for any number of candidates (there, Proposition 8); it does not survive when voters depart from the leader rule (Section 4, computed). Section 5 runs the play with exact best replies and compares its welfare with the maximal lottery (computed, on samples of 40 profiles); Section 6 asks how badly exact play can turn out (one small statement proved, the rest computed, with short searches that can show what exists and not what does not); Section 7 is interpretation.*

## 1. The question

Honest score voting would elect what is best for all, and it invites exaggeration. If everyone exaggerates as far as it pays, ballots become approval ballots chosen with an eye on who is likely to win. Does this strategic play have a resting point, and is it the maximal lottery, the lottery that no other lottery beats by majority?

## 2. The model

There are n voters with strict rankings of m candidates, and m_xy is the number who prefer x to y minus the number who prefer y to x. The election is by approval.

A **poll** names a leader L and a challenger R. A voter answers a poll by the **leader rule**: she approves every candidate she prefers to L, and approves L itself if she prefers L to R. The rule is due to Laslier (2009), who derives it for a large electorate with small independent mistakes in the recording of ballots. The derivation is not available here as a foundation, for two reasons. His voters reason on ties of two candidates only: that ties of three or more are neglected is an explicit assumption of the paper, and its appendix shows by an example that it cannot be derived. And the order of ties on which the rule rests fails in his model for candidates ranked third or lower, so that exact best replies weigh such a candidate against a mixture of the front-runners and not against the leader alone (*The Common Rationale*, `notes/strategy/strategic-information/rationale.md`, Sections 1 and 3, where the order is stated as assumption (T)). The leader rule is therefore taken here as a rule of behaviour: voters who hold (T). What follows from it is proved below from the rule itself.

Under the leader rule, without a Condorcet winner no single poll confirms itself. The poll (L, R) returns as the next poll only if R is the candidate whom most voters prefer to L and L still beats R, and then L loses to no one. So the play has to go on, and there are rounds. In each round every voter recalls one earlier poll, drawn uniformly from all polls so far, and answers it. The electorate is large, so the scores are their expectations. The two highest scores give the next poll, which joins the history. The history starts with one poll for every ordered pair.

## 3. What can be proved

Let π(L, R) be the frequency of the poll (L, R) in the history and q_L = Σ_R π(L, R) the frequency with which L has led. Write

- g_x = Σ_L q_L m_xL, the margin of x against the lottery q, and
- h_x = Σ_R π(x, R) m_xR, the margin of x against its own challengers, weighted by how often x has led.

**Proposition 1 (scores).** The expected score of x is n/2 + (g_x + h_x)/2. *(Proved here; checked in Lean as `prop1`.)*

*Proof.* A voter who recalls a poll led by L ≠ x approves x when she prefers x to L; there are (n + m_xL)/2 such voters. A voter who recalls a poll (x, R) approves x when she prefers x to R; there are (n + m_xR)/2. Summing with the frequencies gives the claim. ∎

**Proposition 2 (maximal lotteries can rest).** Let q be a maximal lottery. If its support has more than one candidate, challengers can be assigned so that h_x = 0 for every x, and with any such history all candidates in the support have score n/2 and all others at most n/2. If its support is a single candidate, no candidate has a higher score than that one, whoever the challenger is; scores can be equal when margins are zero. *(Proved here; checked in Lean as `prop2_many` and `prop2_single` in `lean/Alignment/StrategyLottery.lean`.)*

*Proof.* Maximality means g_y ≤ 0 for every y, with g_x = 0 on the support. For x in the support, g_x = 0 is a weighted sum of the margins of x against the other candidates of the support, with positive weights. So either all these margins vanish, or x beats one and loses to another, and a mixture of those two as challengers gives h_x = 0. Candidates outside the support never lead, so their h is zero and their score is n/2 + g_y/2. A single candidate x in the support loses to no one, so h_x ≥ 0 and g_y = m_yx ≤ 0 for all others. ∎

**The converse fails.** Scores also tie when g_x + h_x is the same for all candidates. In the profile with 7 voters ranking ABC, 6 ranking BCA and 5 ranking CAB, the lottery (0.5, 0.2, 0.3) is not maximal, yet with the polls (A,B), (A,C), (B,A), (B,C), (C,A), (C,B) at frequencies 0.2, 0.3, 1/14, 9/70, 1/6, 2/15 all three scores are equal *(checked in Lean as `converse_fails`)*. So a tie of scores alone does not single out the maximal lottery. What singles it out, if anything does, is the way the play moves: who actually comes second.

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

## 5. Exact best replies

The leader rule is the simplification; exact best replies are the strategic play proper. To see where that play goes, the model of ballot mistakes of the strategic-information thread is used with its exact arithmetic: each mark on a ballot is lost with probability 1/20, independently, the winner is drawn among the highest realised tallies, and a voter with given utilities chooses the ballot of highest expected utility, counting every tie. The electorate is 31 voter types, each replicated four times. A poll is now the whole vector of intended tallies. As before every voter recalls one earlier poll at random, so each new poll is the average of the replies to all earlier ones. The outcome is the lottery of winners that the mistakes produce at the polls of the second half of 600 rounds.

Welfare is measured as 0 for a random candidate and 1 for the candidate best for the sum of utilities. For 40 profiles in each row:

| candidates | Condorcet winner | maximal lottery | leader rule | exact replies | exact better / worse than the lottery | winner not elected (leader rule / exact) |
|---|---|---|---|---|---|---|
| 3 | no | −0.013 | 0.029 | 0.176 | 26 / 13 | |
| 4 | no | 0.330 | 0.291 | 0.486 | 26 / 12 | |
| 3 | yes | 0.816 | 0.796 | 0.759 | 6 / 11 | 0.027 / 0.085 |
| 4 | yes | 0.901 | 0.885 | 0.890 | 5 / 10 | 0.025 / 0.036 |

Three things can be read off.

- **Without a Condorcet winner, exact play is better than the maximal lottery on average**, by about 0.15 to 0.19, and better in about two profiles of three. It is worse in the remaining third.
- **With a Condorcet winner, exact play is slightly worse**, because it sometimes fails to elect that candidate. Part of this is the noise of the model, which the leader rule shows too (the candidate is not elected with probability 0.025); the rest, up to 0.06 more, is the effect found in *Plurality and Approval*, where a lukewarm Condorcet winner loses.
- **Over all profiles the two roughly cancel.** Most random profiles have a Condorcet winner, so the small loss there weighs about as much as the larger gain elsewhere.

In this model the leader rule does not reproduce the maximal lottery exactly, since the outcome is the lottery of mistakes at nearly tied polls and not the frequency of leaders; it stays close. A rule with the limiting weights of the mistakes model lies between the leader rule and the exact replies.

## 6. How badly can it turn out?

Some voting rules have strategic runaways. The best known is the dark horse under Borda-type rules: three rivals are each ranked below an unknown fourth candidate by the others' supporters, in order to hurt the rivals, and the candidate nobody wants wins. Can exact strategic play under approval run away like this, or is there a limit?

**Proposition 3 (no dark horse).** Let voters use only ballots that approve their favourite and not their least preferred candidate. Then a candidate's intended tally is at most the number of voters who do not rank that candidate last. A candidate whom everyone ranks last gets no approval, and a candidate ranked last by more than the fraction 1 − 1/m of the voters cannot have the highest intended tally. *(Proved here; checked in Lean as `prop3_bound` and `prop3`.)*

*Proof.* The first claim is the definition. Every voter approves at least her favourite, so the tallies sum to at least the number n of voters and the highest is at least n/m. ∎

Exact best replies are of this kind, since approving the least preferred candidate, or leaving out the favourite, can only hurt; the computations restrict to such ballots. The dark horse arises under Borda because lowering a rival means raising someone else. Under approval, withholding a mark raises no one.

That excludes the extreme case only. What happens short of it was computed.

*Random profiles.* On 60 profiles with four candidates, the outcome of exact play is worse than a random candidate in one. The candidate with the lowest total utility receives probability 0.02 on average and 0.43 at most; a Condorcet loser, where there is one, 0.008 on average and 0.15 at most; candidates ranked last by a majority, none at all. The honest starting poll has welfare 0.90 and the play ends at 0.81: it descends to a level and stays there.

*Searches for bad electorates.* Starting from a random electorate, one voter type at a time was redrawn and the change kept when the outcome was at least as bad.

| searching for | candidates | what was found | utility lost per voter, exact play / maximal lottery |
|---|---|---|---|
| utility lost | 3 | a Condorcet winner with low total utility is elected over a candidate whom a minority values far more | 0.219 / 0.233 |
| utility lost | 4 | the same kind of electorate | 0.145 / 0.129 |
| a Condorcet loser winning | 3 | a candidate who loses both comparisons by one voter type in 31 wins with probability 0.82, and is not worse in total utility | 0.017 / 0.034 |

Utility lost is measured against the best candidate, as a fraction of the utility scale.

So the worst electorates the searches found are not strategic runaways. They are electorates in which a majority outvotes an intense minority, and there the maximal lottery loses as much. A Condorcet loser can win, but in what was found only when the comparisons it loses are as close as they can be. In no electorate found does exact play lose much more than the maximal lottery does. The searches were short, 200 and 70 steps from one start, and prove nothing about what was not found.

## 7. Reading

*Interpretation.* For voters who follow the leader rule exactly, the maximal lottery is where strategic approval voting comes to rest, in the sense of long-run frequencies, provided voters remember. The result belongs to that corner. It uses only rankings, as the maximal lottery does, and it is lost as soon as intensities of preference enter the voters' replies, which for exact best replies they do. So the claim that strategy as such settles on the maximal lottery is not supported: what is supported is that one idealised form of strategic behaviour does.

Is the maximal lottery then a lower bound on what strategic voters achieve? Section 5 says: not case by case. Exact strategic play uses intensities, which rankings discard, and where no Condorcet winner exists this helps more often than it hurts; where one exists, the same sensitivity occasionally loses it. In welfare the maximal lottery is about the level of exact strategic play, a little below it on profiles with a cycle and a little above it on the others. It is better described as the ordinal idealisation of the strategic outcome than as its floor.

Section 6 suggests that a floor of another kind may exist. Under approval the play has no way to run away to a candidate nobody wants, and in the searches its loss stayed close to that of the maximal lottery even where both are large. The conjecture this supports is that exact strategic play under approval never loses much more than the maximal lottery, and that what both lose is the price of majority over intensity and not of strategy. As a statement about every poll at which exact play can stay it is false: there are electorates in which a Condorcet winner comes last in a poll that confirms itself, with a loss above one half where the maximal lottery loses nothing (*What a Leader Can Lose under Approval*, Proposition 7). For plays that start from the honest poll, as all plays here do, it is false as well: candidates whom nobody values lower the mean that an honest approval is measured by, and can make the honest poll such a poll (the same note, Proposition 8). What is left is that the searches and random electorates show no such case, and the question which first poll is safe. Nothing is at rest in any single round: someone wins each time. The lottery exists only over the course of the play. This agrees with the essay's claim that the strategic outcome is contextual, and adds that memory is what turns a cycle into a lottery.

The term g is what the classical procedure of fictitious play would use in the game of majority margins, whose equilibrium is the maximal lottery; that procedure is known to converge in such games (Robinson 1951). The term h is the correction that comes from the leader's own treatment under the leader rule. In the computations it dies out; in continuous time the play is exactly a path of that procedure (*The Leader Rule with Memory as Fictitious Play*, Proposition 1).

## 8. What is not shown

- **Convergence.** In continuous time it is proved, and h is zero for every candidate but the leader; in rounds it is proved for three candidates, at the rate 1/√t, for any number of candidates whose majority relation has strong components of at most three as well, and for any number without a condition and without a rate (*The Leader Rule with Memory as Fictitious Play*, Propositions 1 to 3 and 6 to 8).
- **The voters' rule.** It is assumed (Section 2), and the result depends on it (Section 4). Whether the resting points of exact play (Section 5) are maximal lotteries of some altered comparison between candidates is not examined.
- **A bound on the loss.** The short searches suggested that exact play never loses much more than the maximal lottery. It can, also from the honest poll (*What a Leader Can Lose under Approval*, Sections 3 and 4). The maximal lottery itself loses at most half the utility scale per voter, and this is sharp (*Bounds on the Loss from Rankings*, Proposition 2); for approval voters who reply to beliefs about ties of two candidates the loss of the leader is bounded by how likely it is to tie with the best candidate (*What a Leader Can Lose under Approval*, Propositions 1 and 2), but for the exact play of Section 5 neither a proof nor a thorough search exists, and methods other than approval are not examined; under rules that allow a dark horse the answer is different at least in the corner (T): the strategic walk of the Borda count with four or more candidates lets a middle candidate overtake the leader without beating it, and a Condorcet winner then ends as the steady leader in only 45 to 69 per cent of walks (*Borda and Score under a Common Rationale*, Section 4, computed there). Exact play under Borda is not examined.
- **The exact play is one model.** One kind of mistake (marks lost at one rate), one size of electorate, utilities drawn uniformly, 600 rounds from one starting poll, samples of 40. Whether the plays have converged was not checked, and no errors of estimation are given. Other models of uncertainty, for instance weights of ties taken from how often two candidates were in fact the top two, are not examined.
- **Mixed beliefs.** Even under (T), a voter who holds a belief over several polls would weigh them together. Recalling one poll and answering it is a simpler behaviour, of the kind studied as best replies to a sample (Osborne and Rubinstein 1998).
- **Finite electorates and noise.** Scores are taken at their expectations.
- **Ballots finer than approval.** Whether exaggeration under score voting reduces to this model is assumed, not shown.
- **Ties.** With an odd number of voters the maximal lottery is unique. Ties in margins or scores are broken by the order of the candidates and not examined.
- **Lotteries over lotteries.** The refinement treated in *Maximal Lottery-Lotteries after the Counterexample* is not touched.

## 9. For Lean

In place: Propositions 1 to 3 and the example showing that the converse of Proposition 2 fails (`lean/Alignment/StrategyLottery.lean`). The convergence holds only under the leader rule; what is proved of it is in *The Leader Rule with Memory as Fictitious Play* and its Lean files, which cover the convergence in rounds for any number of candidates; the rate for a strong component of four or more is open in the notes and so not a target.

## Computations

`scripts/strategy/leader_history.py` (Section 4) and `scripts/strategy/exact_play.py` (Section 5), which uses `scripts/information/ballot_mistakes.py`, and `scripts/strategy/worst_cases.py` (Section 6).

## References

Entries marked † are cited from memory and not checked against the source.

- Kloeckner, B. R. (2022). Cycles in synchronous iterative voting: general robustness and examples in approval voting. arXiv:2001.04216.
- Laslier, J.-F. (2009). The leader rule: a model of strategic approval voting in a large electorate. *Journal of Theoretical Politics* 21(1), 113–136. Read in full.
- Osborne, M. J. and Rubinstein, A. (1998). Games with procedurally rational players. *American Economic Review* 88. †
- Robinson, J. (1951). An iterative method of solving a game. *Annals of Mathematics* 54, 296–301. †
