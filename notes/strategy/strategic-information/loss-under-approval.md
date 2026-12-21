# What a Leader Can Lose under Approval

*Working note, part of [Strategic Information](README.md). Voters under approval voting know their utilities, hold beliefs about which candidates may tie, and give the ballot that is best for these beliefs. How much utility can the leader of such a poll lose against the best candidate? The answer depends on their contact κ, the share of what is at stake for either that is at stake between the two. The loss is at most 1/(1 + κ) (Proposition 1), and at a poll that confirms itself, with three candidates and errors of one shape, at most three quarters (Corollary 3). With m candidates it is at most 1 − 1/(m − 1)², and two camps in a tie of all candidates lose nearly 1 − 1/(m − 1) (Propositions 4 and 5). With separated tallies it is at most 1 − κ/2, where κ is the share of the best candidate's ties that are with the leader, unless many voters are nearly indifferent between the two first (Proposition 6); if they are, a Condorcet winner can come last in a poll that confirms itself, with a loss near 1 − 1/m (Proposition 7). So the first poll matters, also for a method that plays the strategic vote on the voters' behalf. The honest approval poll can be a bad one (Proposition 8), a poll led by a Condorcet winner stays with it if the tallies are separated (Proposition 9), and can lose it to a third candidate whose ties split between the leader and a close rival (Section 4), and honest scores on a fine scale are a better start, without a guarantee (Section 5). The propositions are proved here and checked in Lean (`lean/Alignment/ApprovalLoss.lean`), and so is what follows Proposition 9 (`lean/Alignment/SeparatedPolls.lean`, `lean/Alignment/SplitTies.lean`). Voters here weigh ties of two candidates; ties of three are the subject of* [Ties of Three](ties-of-three.md)*.*

## 1. Replies to beliefs about ties

Utilities lie between 0 and 1. The loss of a candidate is the utility per voter of the candidate with the largest total less its own, as in *Bounds on the Loss from Rankings*, Section 1. There the bounds are for outcomes that depend on rankings. Here the voters know their utilities, and the bounds come from their beliefs about ties.

A voter believes that x and y tie for first place with weight P(x, y) = P(y, x), and values a ballot by these ties. Approving y then gains Σ_z P(y, z)(u_y − u_z), so she approves y if this is positive, does not if it is negative, and may do either at zero. Let a be a candidate and b the candidate with the largest total utility. The *contact* of a and b is κ, the smaller of the two shares P(a, b)/Σ_z P(a, z) and P(a, b)/Σ_z P(b, z): how much of what is at stake for either is at stake between them.

**Proposition 1 (any number of candidates).** Let every voter reply in this way, with κ > 0, and let a have at least the tally of b. Then a loses at most 1/(1 + κ) per voter against b. With four candidates it is reached for κ = 1/2 and κ = 1/3. *(Proved here, checked in Lean; with four candidates the largest loss over all electorates with utilities on a grid, a linear program, is 2/3 and 3/4 there, and stays below it for 40 random choices of ties.)*

*Proof.* A voter who approves a values it at least at the average of its rivals, weighted with the ties, and that average is at least κu_b. So u_a ≥ κu_b. Likewise one who does not approve b has 1 − u_b ≥ κ(1 − u_a). Let A and B be 1 or 0 as she approves a and b, and λ = κ/(1 + κ). Then u_b − u_a + λ(A − B) ≤ 1/(1 + κ) in each of the four cases: if she approves b only, the left side is at most 1 − λ; if both, u_b − u_a ≤ 1 − κ, and if neither the same, and 1 − κ ≤ 1 − λ; if a only, both inequalities hold, adding them gives (1 + κ)(u_b − u_a) ≤ 1 − κ, and the left side is at most 1/(1 + κ). Averaged over the voters the term with λ is λ times a's tally less b's, which is not negative. ∎

The proof uses the ties of one voter at a time. So voters may hold different beliefs, if each has at least the contact κ.

**Proposition 2 (three candidates).** Let all voters hold the same beliefs, with every tie possible, and let a have at least the tally of b; call the third candidate c.

1. a loses at most max(1/2, 1 − κ) against b.
2. If b has the lowest tally, and a tie of b with a is at least as likely as a tie of b with c, then a loses at most 3/4 against b.

For given ties neither bound can be lowered in general. *(Proved here, checked in Lean; the linear program gives 0.5000 for equal ties, 0.8000 for κ = 1/5, and 0.7495 for part 2 when a tie of a with c is 10,000 times as likely as the others.)*

*Proof.* A voter who approves a and not b does not prefer b to a. If she did, approving a would require u_a > u_c, and then b, above both, would be approved. (1) So u_b − u_a + (A − B)/2 is at most 1/2 for voters who approve one of the two, and at most 1 − κ for the others, as in the last proof. (2) One who does not approve b has u_b − u_a ≤ 1/2, since b is worth at most the weighted average of u_a and u_c, with at least half the weight on u_a. One who approves all three does not prefer b to a: otherwise approving a would require u_a > u_c, and then c, below both, would not be approved. With this, u_b − u_a + (A + C − 2B)/4 ≤ 3/4 in each of the eight cases, and the average of the second term is not negative. ∎

**Corollary 3 (self-confirming polls).** Take a self-confirming poll of approval with three candidates, where the beliefs about the tallies have independent errors of one shape, as in Proposition 3 of *Self-Confirming Polls as Fixed Points*. Its leader loses at most 3/4 per voter, and at most 1/2 unless the candidate with the largest total utility comes last in the poll. This holds for every electorate, every distribution of values and every sharpness of beliefs. *(Proved here from Proposition 2 and that proposition; checked in Lean from the errors on, `loss_three` in `lean/Alignment/TiesFromErrors.lean`.)*

*Proof.* By that proposition the pivot lottery q is ordered as the tallies, and P(x, y) is proportional to q_x q_y. If b is second, the tie of a and b is the likeliest of the three, so κ ≥ 1/2, and Proposition 2 (1) gives 1/2. If b is last, q_a ≥ q_c gives P(a, b) ≥ P(c, b), and Proposition 2 (2) applies. ∎

**The smooth model itself.** Its beliefs are those of approval ballots drawn at random, whose errors differ in size between candidates, so Corollary 3 does not cover it, but Proposition 2 applies to every poll with the ties found there. On random electorates, 368 self-confirming polls with beliefs from vague to sharp (s = 20, 85 and 1000), the ties are ordered as the tallies at 256. The bound that Proposition 2 gives is above 3/4 at 3, all of them at s = 1000, and the largest loss is 0.30. A search for bad electorates finds losses of 0.45, 0.46 and 0.46 at the three sharpnesses, at polls where the bound is one half. The maximal lottery loses 0.43, 0.46 and 0.45 in the same electorates. *(Computed.)* So the half seems to be nearly reached, and what reaches it is again a bare majority with a slight preference against a minority with a strong one.

The bounds of this section were not found in two searches of the literature, which is strong on the distortion of approval voting with given thresholds and on equilibria in large elections, but not on the two together. The proofs are elementary.

## 2. Any number of candidates

Corollary 3 does not depend on there being three candidates. What it uses is that the ties are ordered as the tallies, and that holds for any number.

**The order of the ties.** Let the beliefs about the m tallies have independent errors of one shape, with a reverse hazard that does not increase, as in Proposition 3 of *Self-Confirming Polls as Fixed Points*. If T_x ≥ T_y, then P(x, z) ≥ P(y, z) for every third candidate z. *(Proved here: the proof there holds with the density of z multiplied by the chance that all the others are below. In Lean this is `tie_order` with that product for g, carried out as `tie_order_all` in `lean/Alignment/TiesFromErrors.lean`. That log-concave densities have such a reverse hazard is `shape` in `lean/Alignment/LogConcaveErrors.lean`.)*

**Proposition 4 (ties ordered as the tallies).** Let m ≥ 3, let all voters hold the same beliefs with every tie possible, and let the ties be ordered as the tallies. Then the leader loses at most 1 − 1/(m − 1)² per voter. In particular this holds for the leader of every self-confirming poll with errors of one shape, for every electorate and every sharpness of beliefs. *(Proved here, checked in Lean for given ties and, for errors of one shape, from the errors on (`loss_self_confirming`). For m = 3 it is the 3/4 of Corollary 3.)*

*Proof.* Let a lead and let b have the largest total utility. Let S be the set of the other candidates with at least b's tally, q their number, and l = m − 1 − q the number of those below b. Three facts hold for each voter.

1. *If she does not approve b, then u_b − u_a ≤ 1 − 1/(m − 1).* The tie with the leader is b's likeliest, so a has at least the weight 1/(m − 1) in the average of b's rivals, and that average is at least u_b.
2. *If she approves everything in S, then u_b − u_a ≤ 1 − 1/(l + 1).* Let x be the one in S she likes least. Approving x cannot pay against S, so it must pay against the candidates below b. Each of these ties with x at most as often as b does, so l·u_x ≥ u_b − u_x, and u_a ≥ u_x ≥ u_b/(l + 1).
3. *Otherwise* she leaves out somebody in S, and u_b − u_a ≤ 1.

Candidates in S have at least b's tally, so the average over the voters of (approvals in S)/q less (approval of b) is not negative. Give it the weight μ = q/(m − 1)². A voter who approves b and leaves out one of S contributes at most −μ/q = −1/(m − 1)² to it; one who approves b and all of S contributes 0; one who does not approve b contributes at most μ(q − 1)/q, or μ if she approves all of S, where fact 2 applies as well. In each case u_b − u_a plus the contribution is at most 1 − 1/(m − 1)². ∎

**The bound is reached for given ties.** Write q = m − 1, and let the candidates besides b tie with one another with weight 1 and with b with weight δ. Take q camps of size 1/q. For each candidate s other than the leader a and b, one camp values b at 1, s at 0 and the rest at ε > δ; the last camp values a at 0, the others at 1 and b at 1 − 1/q − η. A camp of the first kind approves everybody but s, since a candidate valued at ε gains ε against s and loses δ(1 − ε) against b. The last camp approves everybody but a and b, since b gains δ(1 − 1/q − η) against a and loses δ(1/q + η) against each of the q − 1 others, which is −δqη in all. So a and b have the tally 1 − 1/q each and the others at least as much, and a loses

  1 − 1/q² − ((q − 1)ε + η)/q

against b: 0.749 for three candidates, 0.888 for four, 0.937 for five. Mixing in a small share of voters who value the first k candidates at 1 and the others at 0, for each k, makes the tallies strictly ordered and changes the loss as little as wanted. *(Proved here; checked in Lean as a statement about electorates, for every number of candidates from three on, with the small groups mixed in, strict tallies and replies that are the only best ones, `ordered_reached` in `lean/Alignment/OrderedTies.lean`; the arithmetic also in `scripts/information/corner_checks.py`, part 3, for three to eight candidates. For four candidates the linear programme over all ordered patterns of ties at five levels gives 0.888 as its largest loss.)* An earlier statement in Section 7, that nothing above 1 − 1/m was found for four candidates, came from twelve random sets of ties and is withdrawn.

These ties do not confirm themselves: the tallies of a and b are level, so errors of one shape would give a and b the same ties. What a self-confirming poll can lose is therefore still between the families of Propositions 5 and 7 and this bound.

So a bound below the whole scale exists for every number of candidates, but it approaches the whole scale as the number grows. This cannot be avoided.

**Proposition 5 (two camps).** Let there be k ≥ 1 candidates c₁, …, c_k besides a and b, and 0 < ε < k/(k + 1). One half of the voters value every c at 1, b at k/(k + 1) − ε and a at 0. The other half value b at 1, a at 1/(k + 1) + ε and every c at 0. If all ties are equally likely, the only best reply of the first camp is to approve the c's, and that of the second to approve a and b. All tallies are then one half, so with errors of one shape all ties are equally likely, and the poll confirms itself. Everybody prefers b to a, and a loses 1 − 1/(m − 1) − ε against b, with m = k + 2. *(Proved here; the replies, the tallies, the preference and the loss are checked in Lean.)*

*Proof.* Approving y gains in proportion to Σ_z (u_y − u_z). In the first camp this is −(k/(k + 1) − ε) − k for a, −(k + 1)ε for b, and positive for every c. In the second it is (k + 2)ε − ε for a, positive for b, and negative for every c. ∎

Since the replies are strict, they stay the same if the poll or the utilities are moved a little, for fixed errors. So with a few more voters who approve a alone, a leads outright; and with the second camp a little larger, b is the Condorcet winner and the maximal lottery loses nothing. *(Computed for three to eight candidates with equal normal errors: with 0.2 per cent of such voters a leads and loses 0.49, 0.65, 0.74, …, 0.84.)* The leader of a self-confirming poll can therefore be a candidate below whom everybody agrees there is a better one, and lose nearly the whole scale where the maximal lottery loses nothing.

What carries this is the tie of all candidates. The second camp approves a only because it thinks that a may have to stop a c, when b stands in the same place and would do it better. How far the camps may differ is set by the size of the errors.

It also needs errors that are independent between candidates, such as errors in the count of marks. If the voters are unsure instead how large the two camps are, the tallies of a and b rise and fall together, a ties with b at every turn, and the second camp drops a. This fits the result of Myerson (2002†) that in large elections with a random number of voters and only two types of voters, approval voting elects what the majority wants.

**The exact play corrects it.** In the exact play of *Strategy and the Maximal Lottery*, Section 5, marks are lost independently, so near a tie of all candidates the errors are nearly equal, but with 124 voters they are small, with a standard deviation of 1.7 votes. Three candidates, ε = 0.1, from the honest poll:

| second camp larger by | last poll (a, b, c) | chance that a wins | loss, exact play | loss, maximal lottery |
|---|---|---|---|---|
| 0 | 60, 62, 62 | 0.08 | 0.125 | 0 to 0.200 (not unique) |
| 2 | 56, 63, 61 | 0.00 | 0.046 | 0 |
| 4 | 53, 64, 60 | 0.00 | 0.014 | 0 |
| 8 | 50, 66, 58 | 0.00 | 0.000 | 0 |

*(Computed; the same from starts in which a and b are moved by 1, 2 and 6 votes, and similar for four candidates and for ε = 0.25, where with equal camps the tie of all candidates does not move.)* As soon as b is ahead by about one standard deviation, the second camp sees that a ties with b more often than with c, some of it drops a, and a falls out. So this family is no counterexample to the conjecture that exact play never loses much more than the maximal lottery; Section 3 has another one. It shows one place where the danger lies: polls where more candidates are level than the voters' knowledge can separate.

## 3. Separated tallies

The two camps need a tie of all candidates. What can a leader lose when the voters' knowledge separates the tallies? Let a lead, r be the runner-up, and b, the candidate with the largest total utility, have at most the tallies of both; b may be r itself.

**Proposition 6 (separated tallies).** Let all voters hold the same beliefs. Let the ties of a and of r with any others be at most η times as likely as the tie of a and r, and let κ be the share of b's ties that are with a. Let ν be the share of the voters whose utilities for a and r differ by at most η. Then a loses at most

  1 − κ/2 + κν/2

per voter, for any number of candidates. *(Proved here, checked in Lean; largest losses by linear programs for four candidates stay below it.)*

*Proof.* A voter who approves both a and r is nearly indifferent between them: approving a pays only if u_r − u_a ≤ η, since nearly all its ties are with r, and the other way round. So the tallies of a and r add up to at most 1 + ν, and b, which has at most either, is approved by at most (1 + ν)/2. For a voter who does not approve b, u_b − u_a ≤ 1 − κ, as in Proposition 1; for one who does it is at most 1. The loss is at most 1 − κ(1 − T_b), and T_b ≤ (1 + ν)/2. ∎

**When the tallies are separated in this sense.** If errors are of one shape, κ is at least 1/(m − 1) by the order of the ties. How large it is depends on the law of the errors.

- *Double exponential (Gumbel) errors of scale σ.* P(x, y) is proportional to exp((T_x + T_y)/σ) for any number of candidates, so the beliefs have a pivot lottery, the one with weights exp(T_x/σ). With a gap g between the first three tallies, η ≤ (m − 2)e^(−g/σ) and κ ≥ 1/(1 + (m − 2)e^(−g/σ)). As the gaps grow, the bound tends to 1/2 + ν/2. *(Proved here: the density of x at t over its distribution function is exp((T_x − t)/σ)/σ, so in the integral for P(x, y) the two tallies come out as a factor and the rest is the same for all pairs. Checked in Lean, `gumbel_product`.)*
- *Normal errors.* η falls to zero as the gaps grow, but κ need not rise to one. If r lies above the middle between a and b, then b can win only if a and r fall short together, and then it ties with either. With equal gaps of four standard deviations κ is 0.86 for the third and 0.76 for the fourth candidate; for one far behind two others it is 0.49; if the leader is far ahead of all others it is above 0.98. *(Computed.)*

So with separated tallies and few voters who are indifferent between the two first, the number of candidates matters only through κ. Where the voters expect b to tie with the leader if with anybody, the loss is at most about one half, the same as for the maximal lottery. This is the bounded form of a known result: under the leader rule of Laslier (2009), the limit κ = 1 and η = 0, a leader with a runner-up is the Condorcet winner if there is one, and then Proposition 2 of *Bounds on the Loss from Rankings* gives the half.

**Proposition 7 (everybody leaves out one).** The condition on ν cannot be dropped. Let there be b and q ≥ 2 other candidates s₁, …, s_q, so m = q + 1, and 0 < h < 1. The camp of sᵢ values b at 1, sᵢ at 0 and the others at h; the camp of b values b at 0 and all others at h. If P(x, b)(1 − h) < P(x, y)h for any two x, y of the sᵢ, the only best reply of each camp is to approve everybody but its own candidate. With camps of equal size all tallies are 1 − 1/m, and each sᵢ loses (1 − h)(1 − 1/m) against b. *(Proved here; the replies, the tallies and the loss are checked in Lean.)*

*Proof.* In the camp of sᵢ, approving another sⱼ gains P(sⱼ, sᵢ)h and loses P(sⱼ, b)(1 − h); the other ties do not matter to this camp. Approving b gains against everyone, and approving sᵢ loses against everyone. In the camp of b the only difference in value is between b and the rest. A candidate is approved by all camps but its own. The loss is the average of 1 in the camp of sᵢ, −h in the camp of b and 1 − h in the q − 1 others. ∎

The size of each camp is one less its candidate's tally, so the tallies can be given any small gaps. With b last, and gaps of several times the errors, the tie of x with b is as rare against the others as wanted, and h can be small. So there are self-confirming polls with separated tallies that lose nearly 1 − 1/m: 2/3 for three candidates and 3/4 for four, more than the two camps. *(Computed for three to eight candidates with Gumbel errors, gaps of 4σ and h = 0.02: the polls confirm themselves and lose 0.65, 0.73, …, 0.86.)* Here b comes last in the poll, while all but one camp prefer it to the leader, so it is the Condorcet winner and the maximal lottery loses nothing. Most voters hardly care which of the two first wins and care much for b. They approve b, but they spend the rest of their ballot on a race that they take to be the only one open.

**In the exact play.** With marks lost at random (the model of *Strategy and the Maximal Lottery*, Section 5) the family confirms itself as well. For three candidates, h = 0.1 and 120 voters *(computed)*:

| camps of s₁, s₂, b | start | last poll (s₁, s₂, b) | loss |
|---|---|---|---|
| 36, 40, 44 | the poll of the family | 84, 80, 76 | 0.563 |
| 36, 40, 44 | the same with 2 more votes for b | 44, 44, 76 | 0 |
| 36, 40, 44 | honest | 44, 44, 76 | 0 |
| 30, 40, 50 | the poll of the family, also with 2 or 4 more votes for b | 90, 80, 70 | 0.508 |
| 30, 40, 50 | the same with 8 more votes for b, or honest | 50, 50, 70 | 0 |
| 38, 40, 42 | any of these | 42, 42, 78 | 0 |

With four candidates and camps of 26, 29, 32 and 35 the loss at the family's poll is 0.635. The maximal lottery is the sure b and loses nothing in all of these. So the conjecture that exact play never loses much more than the maximal lottery is false as a statement about every poll at which exact play can stay. From the honest poll, from which that note starts, the play elects b at once in all of these electorates; Section 4 shows that this is not always so. What decides is the first poll: the same electorate has a good and a bad poll that confirm themselves.

## 4. The first poll: can strategy be automated?

If the first poll decides, one can ask for a first poll that is always good. This would give a voting method: voters state their utilities, and the method plays the strategic approval vote on their behalf until it rests. The idea is known as declared-strategy voting (Cranor and Cytron 1996†; for approval LeGrand 2008†). Such a method is itself a voting rule, so by the theorem of Gibbard (1973) it cannot make it safe for everybody to state their utilities truthfully, where it names one winner from three or more. What it could do is to give, from honest statements, the outcome of strategic voting at its best. Three first polls are natural.

**The honest approval poll fails.**

**Proposition 8 (the honest poll as a bad poll).** Take the family of Proposition 7 and add d candidates whom every voter values at 0, with d·h > 1 − 2h. If every voter approves the candidates above the mean of her utilities, the poll is the bad poll of that family. Under the condition of Proposition 7 the ballots are still the only best replies, so the play never moves. *(Proved here, checked in Lean.)*

*Proof.* The utilities of a voter in the camp of sᵢ add up to 1 + (q − 1)h, and those in the camp of b to qh. Both are less than (q + 1 + d)h, so the mean over the q + 1 + d candidates is below h, and everything valued at h or 1 is approved. The added candidates are worth 0 to all. A tie with one of them makes no difference for a voter's own candidate and speaks for approving every other, and approving one of them can only lose. ∎

The added candidates never get a vote. All they do is to lower the mean. In the exact play with 120 voters, camps of 36, 40 and 44 and h = 0.1, the play from the honest poll elects b and loses nothing without them, and with nine of them it stays at 84, 80, 76 and loses 0.563; with h = 0.25 three of them are enough for a loss of 0.459. The maximal lottery is the sure b each time. *(Computed.)* So the conjecture of *Strategy and the Maximal Lottery*, that exact play from the honest poll never loses much more than the maximal lottery, is false. The mean is not special: a voter who approves everything above a fixed level θ gives the same poll without any added candidates as soon as h > θ, with a loss near (1 − θ)(1 − 1/m).

**The poll of total utilities: no failure found.** If the tallies of the first poll are the total utilities, added candidates whom nobody values change nothing, and the family above is played well. This is the poll of honest score ballots on a fine scale, and Section 5 takes it up.

**The poll of the maximal lottery.** Give each candidate x one half of the electorate plus half its margin against the maximal lottery. A Condorcet winner then leads the first poll, and it stays there:

**Proposition 9 (a Condorcet winner stays).** Let nearly all ties of every other candidate be with c, and nearly all ties of c with the runner-up, up to the share η. If no voter is within η of indifference between c and another candidate, and a majority prefers c to each of them, then the replies give c more than one half and everybody else less than one half. *(Proved here, checked in Lean.)*

*Proof.* As in Proposition 6, a voter who approves x can like c better by at most η, so here she prefers x to c; and whoever prefers c to the runner-up approves c. The tallies of the others are therefore at most the shares that prefer them to c, and that of c is at least the share that prefers it to the runner-up. ∎

**When they stay separated.** Let the errors be normal, with the same small width for all. Nearly all ties of a with b or with a candidate y below b are with b if every other candidate lies below the middle between a and b. For at each level the density of a tie of a with y is at most that of a tie of a with b. Near the middle it is smaller by a factor that tends to zero with the width, since y is further below that level than b, and away from the middle there is nearly nothing of either. *(Proved; Lean, `dominate` in `lean/Alignment/SeparatedPolls.lean`.)*

So the assumptions on ties in Proposition 9 hold at a poll with the leader c and the second r if r lies below the middle between c and every other candidate. If nobody is indifferent between c and another candidate, the replies are then exactly those of the leader rule: c gets the share that prefers it to r, and x the share s_x that prefers x to c. This poll has c in the lead again, and its second is the closest rival of c, the candidate with the largest s_x. Let this be one candidate r.

*If 3 s_r < 1 + s_x for every other candidate x, then c leads every poll that follows a separated one, and from the second reply on the poll is the same, for all small widths of the errors.* For then r lies below the middle between c, with at least 1 − s_r, and x, so the next poll is separated as well, and the one after it repeats itself. It is enough that r is preferred to c by less than a third. *(Proved; Lean, `stays`, for any best replies and any number of candidates.)* If 3 s_r is above 1 + s_x, the candidate x is so far behind the two others that it comes to the top only when both fall, and it then ties with either. Its tally is not that of the leader rule any more, and the proposition does not apply. What happens there is as follows.

**When the second lies above the middle.** Let three candidates have the tallies T_c > T_r > T_x, with normal errors of one small width, and let r lie above the middle between c and x. *As the width tends to zero, the share of the ties of x that are with c tends to*

  κ = (2T_c − T_r − T_x) / (T_c + T_r − 2T_x),

*which lies strictly between one half and one. The ties of c and of r are nearly all with each other. So a voter who is not indifferent between c and r approves the one she prefers, and approves x exactly when u_x > κu_c + (1 − κ)u_r.* *(Proved here; checked in Lean, `split_limit` and `share_limit` in `lean/Alignment/SplitTies.lean`, which need only that each of c and r lies above the middle between the other and x, and `pair_limit` for the ties of c and r; the share is also checked by integration for widths down to 0.002, `scripts/strategy/split_ties.py`.)*

*Proof.* Let v be the variance of the errors. A tie of x and c at the level t, with r below, has the density φ(t − T_x)φ(t − T_c)Φ(t − T_r). The two densities are a Gaussian in t with the mean (T_x + T_c)/2 and the variance v/2, times exp(−(T_c − T_x)²/(4v)) up to a constant. So the integral over t is that factor times the chance that a normal variable of variance 3v/2 falls by y_r = T_r − (T_x + T_c)/2, which is positive because r lies above the middle. By the Mills ratio that chance is its density at y_r times (3v/2)/y_r, up to a factor that tends to 1. The Gaussian parts of the tie of x with c and of the tie of x with r are the same: both exponents are the sum (T_c − ℓ)² + (T_r − ℓ)² + (T_x − ℓ)² over 2v, with ℓ = (T_c + T_r + T_x)/3. So the two ties are in the ratio 1/y_r : 1/y_c, with y_c = T_c − (T_x + T_r)/2. Since y_c = 3(T_c − ℓ)/2 and y_r = 3(T_r − ℓ)/2, this is (T_c − ℓ) : (T_r − ℓ), which is κ : 1 − κ. A tie of c and r, at their middle with x below, is likelier than either by a factor that grows without bound. ∎

*The Condorcet winner can lose the lead.* There are three camps. One of 0.55 ranks c, x, r and values x at 0.9; one of 0.3 ranks r, x, c and values x at 0.2; one of 0.15 ranks r, c, x and values c at 0.5. Then c beats r by 0.55 to 0.45 and x by 0.7 to 0.3, and the poll of the leader rule is (0.55, 0.45, 0.30). There 3s_r = 1.35 exceeds 1 + s_x = 1.3, and κ = 0.875. Both of the first camps approve x, which leads the next poll with 0.85. That poll and the one after it are separated, and the replies run (x 0.85, c 0.55, r 0.45), then (c 0.70, r 0.45, x 0.30), then the first poll again. So c leads two polls in three. The total utilities are 0.625 for c and 0.555 for x, so the poll that x leads loses 0.07 per voter, where the maximal lottery loses nothing. *(The replies at the first poll follow from κ: 0.9 > 0.875 and 0.2 > 0.125; at the two others from the leader rule. Checked in Lean for all small widths and any best replies, `cycle`, with the majorities and the totals, `condorcet` and `totals`; computed for widths from 0.02 to 0.002, with the same cycle.)* With replies to the mean of all polls, c leads all but one or two of the last 40 polls, and x the others *(computed)*. So the step from Proposition 9 to every later poll needs the condition 3s_r < 1 + s_x, or a condition on intensities. Where all voters who prefer c to x value x at most at the mean above, c keeps the lead even when r lies above the middle. Then x is approved only by voters who prefer it to c, fewer than one half, while c keeps the share that prefers it to r. Search beyond the sources of this note found no treatment of how the ties of a third candidate split in this case.

So as long as the tallies stay separated in this sense the Condorcet winner leads every poll, and by Proposition 2 of *Bounds on the Loss from Rankings* the loss is at most one half. In the limit η = 0 this is the known result on the leader rule (Laslier 2009). Without a Condorcet winner the play under the leader rule with the whole past tends to the maximal lottery from every start, in continuous time and for three candidates in rounds (*The Leader Rule with Memory as Fictitious Play*).

**On ordinary electorates the first poll hardly matters.** On 40 random electorates with a Condorcet winner and 40 without, three candidates each, the mean loss is the same from all three first polls to within 0.001; they differ by more than 0.01 in 2 and 9 of the 40, and none loses more than 0.025 above the maximal lottery. *(Computed.)*

*Interpretation.* An automated strategy that does not depend on its start exists, and it is the maximal lottery: the leader rule, which reads rankings only, forgets where it began. Once voters weigh intensities, the play can keep its start, and then the start has to be chosen. The honest approval poll is a poor choice because it depends on who else is on the list; honest scores on a fine scale are a better one (Section 5). Starting from the maximal lottery is safe where Proposition 9 applies. Then exact play is a correction of the maximal lottery by intensities, and not a process that finds an outcome of its own. For voters who count ties of three and remember all polls the computations in *The Rule of the Mean with Memory* show no gain in utility from this correction, on average.

## 5. Honest scores as the first poll

An approval ballot needs a cut, and nothing in a voter's utilities says where it belongs. The usual honest cut, at the mean, is at the same time the best reply of a voter who holds all ties for equally likely (*The Honest Axis*, Proposition 4). So the honest approval ballot is already a strategic one, for an empty poll, and Proposition 8 works through that: the added candidates enter the mean as rivals that the voter takes seriously. An honest score ballot needs no cut. It states the utilities up to rounding, and with three or more levels it is no best reply at any belief where an intermediate score is used (the same proposition). We compare the two, with scores 0 to R, divided by R, rounded to the nearest level.

**As a count.** The winner of honest score ballots loses at most 1/R per voter against the best candidate (*The Honest Axis*, Proposition 2, checked in Lean). For R ≥ 2 this cannot be lowered: let all voters value a at the lower end and b at the upper end of the utilities that are rounded to one and the same intermediate level; a and b tie, and the loss is as near to 1/R as wanted. The winner of honest approval has no such bound: in the family of Proposition 8 it loses nearly 1 − 1/m, with m the number of candidates before the addition. *(Proved here.)* On 4000 random electorates of 101 voters with five candidates, without and with ten added candidates whom everybody values below 0.1 *(computed)*:

| honest ballot | mean loss | largest | mean loss, ten added | largest |
|---|---|---|---|---|
| approval above the mean | 0.0042 | 0.072 | 0.0114 | 0.101 |
| score, R = 1 (cut at one half) | 0.0043 | 0.058 | 0.0047 | 0.056 |
| score, R = 2 | 0.0029 | 0.052 | 0.0029 | 0.063 |
| score, R = 5 | 0.0006 | 0.020 | 0.0006 | 0.022 |
| score, R = 10 | 0.0002 | 0.010 | 0.0002 | 0.010 |
| score, R = 100 | 0.0000 | 0.001 | 0.0000 | 0.001 |

So two things go wrong with approval, and they are separate. One level is coarse, which a finer scale mends at the rate 1/R. And a cut at the mean depends on who else is on the list, which a fixed scale avoids already with one level.

**As a first poll.** In the family of Proposition 8 with nine added candidates and 120 voters, the exact play from the honest approval poll loses 0.563, and from the honest score poll with R = 2, 5, 10 or 100 nothing. *(Computed.)* More generally, where b, the candidate with the largest total, is also the Condorcet winner, and Proposition 9 applies, b leads the honest score poll and then stays. The finer scale matters for the first poll only: the strategic replies under score voting are approval ballots in large electorates (*Score and Approval under a Common Rationale*, Section 1).

**It is no guarantee for voters who weigh ties of two alone.** Let there be four candidates s₁, s₂, w, b and four camps:

| share of the voters | s₁ | s₂ | w | b |
|---|---|---|---|---|
| 0.2725 | 0.01 | 0.05 | 0.3 | 0 |
| 0.2775 | 0.05 | 0.01 | 0.3 | 0 |
| 0.30 | 0.05 | 0.05 | 0 | 1 |
| 0.15 | 0.05 | 0.05 | 0 | 0 |

The totals are 0.039, 0.039, 0.165 and 0.3, so b leads the honest score poll. The Condorcet winner is w, preferred by 0.55 to each of the others, and the maximal lottery loses 0.135. Voters who weigh ties of two, with Gumbel errors of scale 0.002, answer b first: the first two camps and the fourth approve s₁ and s₂, which gives these 0.70 each and w 0.55. Then s₁ and s₂ lead, w is counted out as in Proposition 7, and the play stays with s₁, which loses 0.261. *(Computed.)*

**The exact play is not misled, because of ties of three.** In the same electorate with 200, 400 and 800 voters the exact play goes to w and loses what the maximal lottery loses. The first two camps do not approve s₁ and s₂ against b. These two are far behind, and they come into play only when b and w fall together: in more than 99.9 per cent of the near ties of s₂ with b on top, w is level as well, within one vote. A vote for s₂ is there a vote against w, whom these voters like more. *(Computed.)* The general rule is in *Ties of Three*: a candidate behind two others is compared with a mean of both. So which first poll is safe depends on how voters treat ties of three. For voters who count them there is an electorate in which the honest score poll, and every other first poll, leads the exact play to lose 0.18 per voter where the maximal lottery loses nothing (*The Rule of the Mean with Memory*, Section 3a). On 30 random electorates with three candidates and two added whom everybody values below 0.1 both first polls do equally well: mean loss 0.006, against 0.008 for the maximal lottery, and no difference above 0.01. *(Computed.)*

**What the scale means.** All this takes the utilities as given on one scale from 0 to 1. If each voter stretches her own utilities over the whole range, as is the convention of *The Honest Axis*, an added candidate changes nothing as long as it lies within her range. One whom she likes less than all others, or more, changes her scores for everybody. So a dependence on the list comes back, through the extremes and not through the mean.

## 6. Reading

*Interpretation.* For voters who answer by rankings the bound on the loss comes from memory (*Bounds on the Loss from Rankings*, Section 6). For voters who weigh intensities it comes from contact. Voters correct the choice between two candidates as far as they think it is open. A leader can lose much against a candidate whom they count out, and no more than about half against its real rival. What remains at full contact is the price of majority over intensity, the same half as for the maximal lottery. With many candidates contact is diluted: a voter's marks are spread over many possible ties, and in a tie of all candidates the bound approaches the whole scale and is nearly met (Propositions 4 and 5). Separated tallies restore it only if the voters care which of the two first wins (Propositions 6 and 7). So a self-confirming poll as such is no floor. What a floor would need is a first poll that does not count out the best candidate, and the honest approval poll can do just that (Proposition 8).

## 7. What is not shown

- **The smooth model without conditions.** Its errors differ between candidates. Whether a self-confirming poll there can have little contact between the leader and the best candidate and lose more than three quarters is open; in computation none loses more than one half. Whether three quarters is reached at any self-confirming poll is open as well: Proposition 2 (2) is sharp for given ties, which need not confirm themselves, and Proposition 7 comes near two thirds.
- **Exact play over time.** The exact replies of *Strategy and the Maximal Lottery*, Section 5, count ties of three and more, which Propositions 1 and 2 leave out, and its outcome is the lottery of winners under mistakes, not the leader. With that reservation Proposition 1 covers voters who remember different polls, if each of them believes in enough contact; nothing shows that they do. The conjecture there that exact play never loses much more than the maximal lottery fails, also for plays that start from the honest poll (Sections 3 and 4).
- **The lottery of winners.** The bounds are for the leader of a poll. The chance that another candidate wins is not bounded.
- **The exact bound for self-confirming polls with m candidates.** For given ties ordered as the tallies, 1 − 1/(m − 1)² is reached (Section 2). For polls that confirm themselves the largest loss is between 1 − 1/m, which Proposition 7 approaches, and that bound.
- **Other errors.** Propositions 4 and 5 speak of independent errors of one shape, or of ties ordered as the tallies. For errors that go together between candidates the order of the ties can fail, and no bound is shown beyond Proposition 1.
- **Ties of three.** Voters here weigh ties of two candidates only. With normal errors a candidate far behind comes into play only when those ahead of it fall together, which is nearly a tie of three. Voters who count ties of three are the subject of *Ties of Three*; there the leader loses at most 1 − κ/2 without a condition on indifferent voters, and a Condorcet winner who leads need not stay, so that Proposition 9 depends on its assumption on ties.
- **A first poll that is always good** does not exist for voters who count ties of three: in an electorate of six camps the exact play from the honest poll, the poll of total utilities and the poll of the maximal lottery ends at one and the same poll, with the Condorcet winner last, and loses 0.18 per voter where the maximal lottery loses nothing (*The Rule of the Mean with Memory*, Section 3a). Such electorates are rare. For voters who weigh ties of two alone, Proposition 9 covers a Condorcet winner, separated tallies and no voter near indifference, and only as long as the tallies stay separated, which is shown for normal errors under the condition given after it.

## For Lean

`lean/Alignment/ApprovalLoss.lean` checks Proposition 1 for any number of candidates and one common belief (`loss_general`) and both parts of Proposition 2 (`loss_second`, `loss_third`), Proposition 4 for ties ordered as it assumes (`loss_ordered`) and the family that reaches it (`ordered_sharp` for the arithmetic, `ordered_reached` in `lean/Alignment/OrderedTies.lean` for the electorates), and Proposition 5 (`camps_reply`, `camps_dominated`, `camps_loss`), Proposition 6 (`loss_separated`), Proposition 7 (`leave_reply`, `leave_tally`, `leave_loss`), Proposition 8 (`leaveD_reply`, `leaveD_honest`), and Proposition 9 (`condorcet_stays`); that the polls stay separated for small normal errors is in `lean/Alignment/SeparatedPolls.lean` (`dominate`, `one_step`, `stays`). Not checked: that the other bounds are sharp. `lean/Alignment/TiesFromErrors.lean` has the order of the ties from errors of one shape (`tie_order_all`), Corollary 3 (`loss_three`), the last clause of Proposition 4 (`loss_self_confirming`) and the product form under double exponential errors (`gumbel_product`); that the integrals exist and that every tie is possible are hypotheses there. For normal errors both are shown in `lean/Alignment/LogConcaveErrors.lean`, so that Corollary 3 and the last clause of Proposition 4 hold for them with no assumption on the ties left (`normal_loss_three`, `normal_loss`).

## Computations

`scripts/information/approval_loss_bounds.py`: Propositions 1 and 2 as linear programs; the bound and the loss at the self-confirming polls of the smooth model, and a search for large losses there. `scripts/strategy/two_camps.py`: the two camps in the exact play and under equal normal errors; the order of the ties for up to eight candidates; linear programs for four. `scripts/strategy/separated_tallies.py`: the family of Proposition 7 in the exact play and with Gumbel errors, the shares η and κ under normal errors, and Proposition 6 by linear programs. `scripts/strategy/honest_start.py`: the exact play from the honest poll, the poll of total utilities and that of the maximal lottery, on the family of Proposition 8 and random electorates. `scripts/strategy/score_start.py`: Section 5.

## References

Entries marked † are cited from the abstract and not checked against the full text.

- Cranor, L. F. and Cytron, R. K. (1996). Towards an information-neutral voting scheme that does not leave too much to chance. † (cited from the account in later work)
- Gibbard, A. (1973). Manipulation of voting schemes: a general result. *Econometrica* 41(4), 587–601.
- LeGrand, R. (2008). *Computational Aspects of Approval Voting and Declared-Strategy Voting.* Dissertation, Washington University in St. Louis. †
- Laslier, J.-F. (2009). The leader rule: a model of strategic approval voting in a large electorate. *Journal of Theoretical Politics* 21(1), 113–136.
- Myerson, R. B. (2002). Comparison of scoring rules in Poisson voting games. *Journal of Economic Theory* 103(1), 219–251. † (cited from the account in later papers)
- *Bounds on the Loss from Rankings*; *Self-Confirming Polls as Fixed Points*; *The Honest Axis*; *Strategy and the Maximal Lottery*; *Ties of Three* (working notes, this repository).
