# The Rule of the Mean with Memory

*Working note, part of [Strategic Information](README.md). Under the leader rule, voters who remember all polls end at the maximal lottery, from every start (*The Leader Rule with Memory as Fictitious Play*). Voters who count ties of three follow another rule, the rule of the mean (*[Ties of Three](ties-of-three.md)*). This note asks where they end, for three candidates. The play is again a fictitious play, but of another game: what counts is who is last in the poll (Proposition 1). A quadratic form decides whether the end depends on the start. It has a simple expression in the voters' rankings and middle candidates (Proposition 2), and where it is positive there is one end, reached from every start in continuous time (Proposition 3). Roughly, this is so where middle candidates are well liked, and never where they are not (Corollary 4). The end is one leader or a tie of all three, and no lottery with other weights. In utility it is no better than the maximal lottery. So the rule of the mean gives no tool to put in the place of the maximal lottery. Nor is there a first poll that is always good: in one electorate the only end is a poll at rest with the Condorcet winner last, who also has the largest total, and exact play reaches it from the honest poll, the poll of total utilities and the poll of the maximal lottery alike (Proposition 5). A Condorcet winner leads at some end if one of the two others is approved by at most half of the voters when it is last (Proposition 6). Propositions 2 to 6 are checked in Lean (`lean/Strategy/MeanMemory.lean`); computations are in `scripts/strategy/memory_of_the_mean.py` and `scripts/strategy/every_start.py`.*

## 1. Only the last counts

There are three candidates and a large electorate, and all tallies are shares. A poll orders the candidates. By the rule of the mean a voter approves the better of the two first, and the last one if she likes it better than the mean of the two others. Write s(x ≻ y) for the share that prefers x to y, and M_z for the share that likes z better than the mean of the two others.

**Proposition 1.** The replies depend only on which candidate z is last: z gets M_z, and each of the others gets its share against the other. *(Immediate from the rule: the two first share the voters between them whoever of the two leads.)*

Let A be the matrix with these tallies, A(x, z) for the tally of x when z is last. If voters answer the average of all polls so far, and q(z) is the frequency with which z was last, the average poll approaches Aq, and the next to be last is a candidate with the least entry of Aq. This is fictitious play of the game with the matrix −A against itself. Under the leader rule the winner was the one to be answered; here it is the loser.

An *end* is a lottery q over the last candidate that lies on the least entries of Aq only. Every such game has one (Nash). There are three kinds, if no two tallies agree by accident:

- q on one candidate: a poll at rest, as in *Ties of Three*, Section 4;
- q on two candidates, who take turns in being last. Their tallies are equal, and the third leads;
- q on all three: a tie of all candidates.

So the end has one leader, or it is a tie of three. A tie of two on top does not occur.

## 2. When the start is forgotten

**Proposition 2 (the form).** Let l_z be the share of the voters who rank z last, and k_z the share of those who have z in the middle and like it better than the mean of the others. For every vector ξ with sum zero

  ξᵀAξ = Σ_z ξ_z² (l_z + k_z − 1/2).

*(Proved here; checked in Lean, with the form of the matrix derived from the voters' replies under strict utilities (`T_eq_A`, `form_tallies` in `lean/Strategy/MeanMemory.lean`); also computed on 2000 random electorates.)*

*Proof.* A(z, z) = f_z + k_z, with f_z the share that ranks z first. For x ≠ z and y the third candidate, A(x, z) + A(z, x) = s(x ≻ y) + s(z ≻ y) = 2 − B_y, where B_y = s(y ≻ x) + s(y ≻ z). With 2ξ_xξ_z = ξ_y² − ξ_x² − ξ_z² and ΣB = 3 the coefficient of ξ_z² is f_z + k_z + 1/2 − B_z. A candidate beats both others for those who rank it first and one for those who have it in the middle, so B_z = 1 + f_z − l_z. ∎

The majorities have dropped out. What is left is the share of voters who approve z when z is last although they rank it second, and the share who rank z last.

**Proposition 3 (one end).** 1. If the form is positive for all ξ ≠ 0 with sum zero, there is exactly one end. 2. Then play with memory reaches it from every start, in continuous time, and the gap V(q) = qᵀAq − min_x (Aq)_x falls at least as fast as 1/(number of rounds). *(Proved here; checked in Lean, the existence of the end included, for any number of pure choices (`existsUnique_end`, `gap_le_rounds`, `play_tendsto` in `lean/Strategy/MeanMemoryPlay.lean`); there is a play from every start, as the limit of the plays in rounds with ever smaller steps (`exists_play`, `every_start` in `lean/Strategy/MeanMemoryStart.lean`). That this class of games has such a Lyapunov function is known: Hofbauer and Sandholm 2009†, for stable games.)*

*Proof.* (1) The function qᵀAq − pᵀAq is convex in q, since the form is not negative, and linear in p. So it has a saddle point (Sion's minimax theorem), and its value is at most 0, as p = q shows; the q of the saddle point is an end. If p and q are ends, pᵀAp ≤ qᵀAp and qᵀAq ≤ pᵀAq, so (p − q)ᵀA(p − q) ≤ 0 and p = q. (2) In logarithmic time q moves by e_z − q, with z last. While z stays last, V' = (e_z − q)ᵀAq + qᵀA(e_z − q) − e_zᵀA(e_z − q) = −V − (e_z − q)ᵀA(e_z − q) ≤ −V. The last candidate may change infinitely often in a finite time, and where several tallies are least the play may move towards a lottery m on these candidates. So a play is taken to be absolutely continuous, with q' = m − q at almost every time. At almost every time the least tally has a derivative too, and all candidates on which m lies have tallies with that same derivative, since each tally minus the least is at its minimum, zero. So V' is as above with m in place of e_z, and V, being absolutely continuous, falls at the rate stated. It is zero at ends only, so q approaches the one end. ∎

**Corollary 4.**

1. If all voters like their middle candidate better than the mean of the other two, and no candidate is ranked first by half of the voters or more, the form is positive. So there is one end.
2. If no voter does, the form is not positive. A poll then rests, but often there are several.

*(Proved here; the statements on the form are checked in Lean, and so is that a poll rests, for a Condorcet winner and for a cycle, unless the shares named tie (`rests_condorcet`, `rests_cycle`).)*

*Proof.* (1) The coefficient of z is l_z + k_z − 1/2 = 1/2 − f_z. (2) The coefficients l_z − 1/2 add up to −1/2; the values of the form at the three differences of two unit vectors add up to twice that. That a poll rests, ties in the tallies aside: for a cycle the same chain of inequalities as in the next sentences applies around the cycle (Proposition 4 of *Ties of Three* gives it for three camps only, which is not enough here; the Lean proof, `rests_cycle`, is for any rankings). If a beats b and c, the poll (a, b, c) rests when f_c < s(b ≻ a), and (a, c, b) when f_b < s(c ≻ a). If both failed, then f_c ≥ s(b ≻ a) ≥ f_b and f_b ≥ s(c ≻ a) ≥ f_c, and all would be equal. ∎

In general the sum of the coefficients is K − 1/2, with K the share of the voters who like their middle candidate better than the mean. So K > 1/2 is necessary. It is the same divide as for the cycles that rest and turn in *Ties of Three*, Section 4: where a cycle turns, memory brings it to one end; where it can rest, it can rest in more than one place, and the start decides.

## 3. Examples and numbers

**A cycle that turns.** Camps abc, bca and cab with 0.40, 0.35 and 0.25 of the voters and the middle candidate at 0.7. The end is a tie of three at the tally 0.555, with a, b, c last in 0.13, 0.38 and 0.49 of the rounds. In 100,000 rounds the average poll agrees to four digits. The leaders are a, b, c in 0.65, 0.31 and 0.05 of the rounds; the maximal lottery is 0.5, 0.2, 0.3. The rule fixes who is last, not who leads: the replies do not depend on it. *(Computed.)*

**The electorate in which no poll rests** (*Ties of Three*, Proposition 5). The two others take turns in being last, with tallies 0.55, and the Condorcet winner leads with 0.60. Here memory holds a Condorcet winner whom voters without memory lose. *(Computed.)*

**Random electorates** with three candidates and 101 voters, 1500 of each kind *(computed)*. Utilities are uniform, or the middle one is drawn towards the best or the worst. Losses are per voter and count the electorates with one end only; a tie of three is counted as an equal lottery.

| | form positive | one end | end is a tie of three | Condorcet winner leads, where there is one and one end | mean loss at the end | mean loss of the maximal lottery |
|---|---|---|---|---|---|---|
| uniform | 135 | 1310 | 28 | 1217 of 1223 | 0.0037 | 0.0039 |
| middle liked | 1500 | 1500 | 765 | 735 of 1368 | 0.0097 | 0.0050 |
| middle disliked | 0 | 38 | 0 | 38 of 38 | 0.0037 | 0.0037 |

The last row compares 38 electorates only. With uniform utilities the two losses are nearly the same, and which is smaller changes with the sample. Where the middle candidates are liked, the end does not depend on the start, but it is a tie of three in half of the electorates, also with a Condorcet winner, and the mean loss is about twice that of the maximal lottery. Where they are disliked, nearly every electorate has several ends.

**Exact replies** that count every tie, with memory, 400 voters and one mark in 100 lost, 300 rounds from three starts *(computed)*. In the cycle above the average poll is within four votes of the predicted tie (221.8) from each start, and the lottery of winners under the mistakes is 0.47, 0.27 to 0.29 and 0.25 to 0.26. With the middle candidate at 0.3 the play rests, at two different polls for different starts. In the electorate without a resting poll the Condorcet winner wins from each start, while the two others stay at 162 to 167 in place of 220. Near a tie the marks are no longer rare against the gaps, and the rule of the mean is only an approximation there.

## 3a. An electorate in which no start helps

*What a Leader Can Lose under Approval*, Section 4, asks for a first poll that is always good: a start from which a method could play the strategic vote for the voters and lose not much more than the maximal lottery. For three candidates and the rule of the mean there is none, since the end can be one and bad.

**Proposition 5 (one end, with the Condorcet winner last).** Let 400 voters value the candidates c, x and y as follows.

| voters | c | x | y |
|---|---|---|---|
| 84 | 1 | 0.75 | 0 |
| 76 | 1 | 0 | 0.75 |
| 70 | 0.9 | 1 | 0.96 |
| 66 | 0.9 | 0.96 | 1 |
| 54 | 0.4 | 1 | 0 |
| 50 | 0.4 | 0 | 1 |

Then c beats x by 210 to 190 and y by 214 to 186, and has the largest total utility, 0.81 per voter against 0.63 and 0.60. The tallies are

| | c last | x last | y last |
|---|---|---|---|
| c | 160 | 214 | 210 |
| x | 208 | 274 | 190 |
| y | 192 | 186 | 262 |

and the only end is the poll at rest with x at 208, y at 192 and c last at 160. The leader loses 0.184 per voter, and the maximal lottery, the sure c, loses nothing. *(That the end is the only one is proved here and checked in Lean, `only_end`. The play with memory comes within a tenth of a vote of it in 20,000 rounds from each corner and from 200 random starts: computed.)*

*Proof.* Let q be an end. If x is last with a positive frequency, its tally is at most that of c, which says 48q_c + 60q_x ≤ 20q_y. So y is last with a positive frequency as well, and q_y ≥ 3q_x. Then the tally of y is at most that of c, which says 32q_c + 52q_y ≤ 28q_x, and that contradicts q_y ≥ 3q_x. So q_x = 0. If y were last with a positive frequency, 32q_c + 52q_y ≤ 0. ∎

What happens is this. When c leads, one of the others is last, and it is approved by two thirds of the voters: by its own camps, by those who rank c last and like both others, and by the supporters of c for whom it is the second choice. It passes c, and the other falls to the last place and is treated in the same way. Over the polls that the voters remember, x and y stand at about 228 each and c at 212. So c becomes last, and there it has only the 160 who rank it first: for everybody else it is below the mean of the two ahead. Nobody acts against a preference between the two first of a poll. The majority for c is never asked, because the poll in which it would count does not come up.

**In exact play** the same holds if the supporters of c like their second choice well enough. With one mark in 100 lost, every tie counted, and memory, 150 rounds *(computed)*:

| second choice of c's supporters | first poll (c, x, y) | last poll | winner | loss |
|---|---|---|---|---|
| 0.75 | honest approval: 160, 274, 262 | 160, 208, 192 | x | 0.184 |
| 0.75 | total utilities: 324, 250, 240 | 166, 209, 194 | x | 0.184 |
| 0.75 | maximal lottery: 200, 190, 186 | 163, 208, 193 | x | 0.184 |
| 0.75 | c far ahead: 300, 150, 100 | 164, 207, 193 | x | 0.184 |
| 0.6 | honest approval: 160, 274, 262 | 160, 208, 192 | x | 0.216 |
| 0.6 | total utilities, maximal lottery, c far ahead | 209 to 211, 190, 186 | c | 0 |

With the second choice at 0.6 the exact play has a second resting poll, which the rule of the mean does not have. There x and y are four votes apart behind c. A voter then compares the last candidate mostly with the leader and not with the mean (*Ties of Three*, Proposition 1, with ρ₂ near one), and at 0.6 the supporters of c do not approve their second choice against c. At 0.75 they do, and the three good starts end where the honest one ends. So this answers the question left open in *What a Leader Can Lose under Approval*, Section 7: the exact play from the poll of total utilities, and from that of the maximal lottery, can lose 0.18 per voter where the maximal lottery loses nothing.

**Proposition 6 (when a Condorcet winner can lead).** Let c be a Condorcet winner and a, b the two others. If a is approved by at most half of the voters when it is last, or b is, then there is an end at which c leads. This is so in particular if no voter who ranks c last likes her middle candidate better than the mean. *(Proved here; checked in Lean, `winner_leads` for the numbers and `winner_leads_tallies`, `half_of_no_middle` for the tallies of the voters and the last sentence.)*

*Proof.* Write M_a and M_b for the tallies of a and b when they are last. If M_b is at most the share that prefers a to c, the poll with c first, a second and b last rests; likewise with a and b exchanged. Otherwise let a and b be last with frequencies in the proportion of M_b − s(a ≻ c) to M_a − s(b ≻ c). Their tallies are then equal. The common tally is a mean of M_a and s(a ≻ c), and also a mean of s(b ≻ c) and M_b; the shares against c are below one half, so it is at most one half if M_a or M_b is. The tally of c is a mean of its two majorities and above one half. For the last statement: a voter counts in both M_a and M_b only if a and b are her first and second and she likes the second better than the mean, so M_a + M_b is at most one plus the share of such voters. ∎

In Proposition 5 the two tallies are 274 and 262 of 400, and 136 voters rank c last and like both others. Of 94,434 random electorates with a Condorcet winner, drawn by the shares of the twelve classes of voters (ranking, and middle candidate above or below the mean), 225 have no end at which it leads, and in 22 of these the only end is a poll at rest with it last. In 91,971 the condition of Proposition 6 holds, and none of these is without an end led by c. Where there is such an end, the play from a poll with c far ahead ended there in 3000 of 3000 electorates. *(Computed.)* So the case is rare, and where the Condorcet winner can lead at all, a start that puts it ahead seems to do, which is not proved.

**What is known nearby.** That iterating the leader rule on the latest poll can cycle without electing an existing Condorcet winner is known (Kloeckner 2022†). Here the voters remember all polls, the play comes to rest, and the start does not matter. For approval voting with an uncertain number of voters it is reported that a Condorcet winner is always elected at some equilibrium (Durand, Macé and Núñez†); the uncertainty there moves all tallies together, which the model of lost marks does not have (*Ties of Three*, Section 7). Two searches found no electorate of the present kind.

## 4. Reading

*Interpretation.* Is there a lottery that plays the part of the maximal lottery for voters who weigh intensities and count ties of three? There is a game and an end, but it does not do what the maximal lottery does.

- The lottery in the game is about who is last and not about who wins. The outcome is a leader or a tie, so nothing is graded by intensities.
- The end is free of the start only where most voters like their middle candidate. The maximal lottery is so, up to ties, in every electorate.
- Where it is free of the start, it is worse in utility on average and loses Condorcet winners to a tie of three. Voters who approve their middle candidate freely make all tallies alike.

- The start cannot always be chosen well. Where the only end has a Condorcet winner last (Proposition 5), a method that plays this strategy for the voters does not elect it from any first poll.

So the maximal lottery keeps its place as the idealised outcome, and the way proposed in *What a Leader Can Lose under Approval*, Section 4, to let strategic play correct it by intensities, gains nothing on average in these computations. What the form does tell is when strategic play has an outcome at all that a method could compute from honest utilities without choosing a start: if K, the share of voters who like their middle candidate better than the mean, is large enough.

## 5. What is not shown

- **Rounds.** Proposition 3 is for continuous time. In rounds the approach is computed, and so is the approach to the one end of Proposition 5, where the form is not positive.
- **How much can be lost** where no start helps. Proposition 5 gives 0.18 per voter; the largest value is not known.
- **Reaching the end of Proposition 6.** That the play from a poll with the Condorcet winner ahead ends with it leading, where such an end exists, is computed and not proved.
- **More than three candidates.** The replies then depend on the whole order of the poll from the third place on, and Proposition 1 has no direct analogue.
- **Who wins in a tie of three.** The rule leaves it open. In exact play a lottery appears that does not depend on the start in the one example computed. Whether it can be described is open.
- **The cut of Proposition 1 in *Ties of Three*,** with weights that depend on the tallies. Near a tie it differs from the rule of the mean.
- **Literature.** The game of the last candidate was not found in one search, which was about the dynamics.

## For Lean

`lean/Strategy/MeanMemory.lean`: `form_identity` (Proposition 2, from the shares), `ends_unique` and `gap_rate` (Proposition 3, for any number of pure choices), `liked_middle`, `disliked_middle` (Corollary 4), `only_end` (Proposition 5, for the matrix of tallies as numbers), `winner_leads` (Proposition 6, from the shares). From the voters' replies, in the encoding of `TiesOfThree.lean`: the matrix of tallies and its form (`T_eq_A`, `form_tallies`), that the matrix of Proposition 5 is that of its electorate of six camps (`tallies_six`, `only_end_six`), Proposition 6 with its last sentence (`winner_leads_tallies`, `half_of_no_middle`), and that a poll rests in Corollary 4 (2) (`rests_condorcet`, `rests_cycle`). `lean/Strategy/MeanMemoryPlay.lean`: the existence of an end where the form is not negative (`exists_end`, `existsUnique_end`), the gap and its zeros (`gap_nonneg`, `gap_eq_zero_iff`), the rate along a play and the limit (`gap_le`, `gap_le_rounds`, `play_tendsto`), and Corollary 4 (1) from the voters (`liked_middle_reached`). `lean/Strategy/MeanMemoryStart.lean`: a play from every start, for any matrix of tallies (`exists_play`). The polygons of the play in rounds move at most at rate 1, so they have a limit. Near a time at which a candidate is not last in the limit, no polygon close to it adds at this candidate, so the limit is constant there in this coordinate; hence wherever it has a derivative, this is a lottery on the least tallies. Not checked: the rate of the play in rounds.

## Computations

`scripts/strategy/memory_of_the_mean.py`. Section 3a: `scripts/strategy/every_start.py`.

## References

Entries marked † are cited from the abstract or from memory.

- Durand, F., Macé, A. and Núñez, M. Voter coordination in elections: a case for approval voting. Working paper, HAL halshs-03162184. †
- Hofbauer, J. and Sandholm, W. H. (2009). Stable games and their dynamics. *Journal of Economic Theory* 144(4), 1665–1693. †
- Kloeckner, B. R. (2022). Cycles in synchronous iterative voting: general robustness and examples in approval voting. arXiv:2001.04216. †
- *Ties of Three*; *The Leader Rule with Memory as Fictitious Play*; *What a Leader Can Lose under Approval* (working notes, this repository).
