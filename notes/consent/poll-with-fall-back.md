# A Poll with a Fall-back

*Working note for thread G of the roadmap. A toy model for the range between a majoritarian vote and the random ballot that CORE falls back on: a vote whose result stands unless enough voters call for the lottery. One number, the share of voters whose call suffices, runs from majority rule to the condition of CORE's one-shot variant. Propositions 1 to 3 are proved and checked in Lean (`lean/Consent/PollFallback.lean`, `lean/Consent/PollTwoBlocs.lean`), and Proposition 3 is also computed; Section 4 is computed (`scripts/core/poll_fallback.py`). The model is an illustration and is not proposed as a method.*

## 1. The question

If the majority principle is the law, a majority can use it against the rest. CORE answers this with a lottery in the background: without agreement, each participant decides with equal probability, and an agreement has to be better than that for everyone (`papers/CORE.md`). The price is paid where the lottery is run, since the random ballot is less efficient than a good vote. So the two might serve together: a vote as a poll that finds good proposals and binds nobody, and the lottery as what remains when the poll is used against some of the voters. The model below makes this one procedure with one parameter, to see what the range between the two ends looks like.

## 2. The model and what it guarantees

Each voter hands in a ranking and, separately, a favourite for the fall-back.

1. *Poll.* The maximal lottery of the rankings is the proposal x.
2. *Call.* Every voter accepts x or calls. If the share of callers reaches the threshold τ, the random ballot r is run in place of x: a voter is drawn and that voter's favourite is enacted.

In the random ballot it is best to name one's true favourite, whatever the others do, so r is the lottery of the true favourites and does not depend on the poll. Its value to a voter is the voter's *endowment*, as in CORE.

**Proposition 1 (the guarantee).** Let every voter call exactly when r is strictly better than x. Whatever the rankings handed in, the result is r, or it is a proposal that fewer than τ of the voters like less than r. So a group of share at least τ, all of whose members would be worse off than by the lot, gets the lot. *(Lean, `group_guarded` and `stands_few_below`.)*

**Proposition 2 (calls are sincere).** In the second stage a voter's call can only turn x into r. So calling exactly when r is better is never worse than the other choice, whatever the others do, and it is strictly better whenever the voter's call decides. A threat to call against a proposal that one prefers to r is therefore not carried out. *(Proved by the sentence before; checked in Lean, `call_sincere` and `no_call_sincere` in `lean/Consent/PollFallback.lean`.)*

Three readings follow.

- *The parameter is the size of group that is guarded.* With τ = 1/2 only majorities are, and the procedure is majority rule between x and r. With τ at one voter the proposal stands exactly when it is at least as good as the endowment for everyone, which is the condition for an agreement in CORE's one-shot variant.
- *Strategy in the poll is bounded by the same line.* Whatever a group achieves by the rankings it hands in, the result stands only if fewer than τ are left below their endowment.
- *The guarantee is one of groups.* A voter alone is guarded only at the lowest threshold.

## 3. Two blocs

Let a share q > 1/2 of the voters have a as best and b as worst option, and let the others have b as best and a as worst. A third option c is worth v to the voters of the larger bloc and w to those of the smaller, on the scale from 0 for the worst to 1 for the best. The endowments are q and 1 − q. Let each bloc hand in one ranking, and call a pair of rankings *at rest* if neither bloc does better with another.

**Proposition 3.** The result at rest is

| | | result |
|---|---|---|
| 1 − q < τ | | a |
| 1 − q ≥ τ | v > q and w ≥ 1 − q | c |
| 1 − q ≥ τ | v < q or w < 1 − q | the random ballot |

For v = q and w ≥ 1 − q the larger bloc is indifferent between c and the lot: every pair of rankings is at rest, and the result is c or the random ballot.

With sincere rankings the result is a in the first row and the random ballot in the other two. *(Proved; checked in Lean, `lean/Consent/PollTwoBlocs.lean`: `proposal`, `below`, `compromise`, `lot`, `indifferent`, `sincere`. Computed for all 36 pairs of rankings at 600 values of q, v, w and τ, with no exception.)*

*Proof.* The larger bloc decides the poll, so x is the top of its ranking. If the smaller bloc is below the threshold, a stands. Otherwise a is called off, and b is called off by the larger bloc itself if it reaches the threshold and is in any case worse for it than the lot. There remains c, which stands if nobody prefers the lot to it (Lean, `majority_offers`), and which the larger bloc prefers to the lot when v > q. If one of the two blocs prefers the lot to c, its call suffices, since both reach the threshold. ∎

So where a compromise exists that both blocs prefer to the lot, the fall-back makes the larger bloc vote for it, and the lottery is not run. It is run where there is no such option. The step lies at the size of the smaller bloc: below the threshold it gets nothing.

*A limit of the poll.* The larger bloc can offer a or c and nothing between. Its position would allow it to offer c with some probability and a otherwise, as long as the smaller bloc keeps its endowment, and ranked ballots cannot say this. CORE's deliberation can. Offers of this kind, for any number of voters, are the subject of *Calling against a Vote* (`calling-against-a-vote.md`).

## 4. Many voters

*(Computed: 300 electorates for each row, 301 voters and five options placed at random in the plane, sincere rankings. A voter's utility is 1 − dᵏ, where d is the distance of the option, scaled to 0 for the voter's nearest and 1 for the farthest. With k = 2 far options are very bad, with k = 1/2 only the nearest count. Welfare is the mean utility, with the best single option as 1.)*

| Electorate | k | prefer r to x, median | least over single options, median | the poll stands at τ = 5%, 25%, 50% | welfare of x, of r |
|---|---|---|---|---|---|
| one cloud | 1/2 | 42% | 42% | 0.00, 0.07, 0.82 | 0.99, 0.80 |
| one cloud | 1 | 28% | 27% | 0.06, 0.39, 1.00 | 0.99, 0.81 |
| one cloud | 2 | 15% | 12% | 0.32, 0.77, 1.00 | 0.98, 0.81 |
| two camps, 60 to 40 | 1/2 | 40% | 40% | 0.01, 0.10, 0.88 | 0.99, 0.85 |
| two camps, 60 to 40 | 1 | 35% | 33% | 0.11, 0.30, 0.99 | 0.98, 0.85 |
| two camps, 60 to 40 | 2 | 25% | 7% | 0.33, 0.50, 1.00 | 0.94, 0.83 |

Two things show.

- *With a fixed list of options a large share of the voters prefers the lot.* It is 15 to 42 per cent in the median, and no other option on the list does much better. At low thresholds the lottery is run nearly always, at a cost of some 15 per cent of welfare. Along τ, protection and efficiency are traded against each other.
- *The last row is different.* With two camps and voters to whom far options are very bad, some option leaves only 7 per cent below their endowment, and the sincere poll does not choose it. This is the situation of Section 3 with many voters, and a poll in which the larger camp looks for what will stand has something to find.

These runs use sincere rankings and move a good deal with k, and with five options at random there is often no option near the middle. They are a caution about the low end of the range and no measurement of it.

## 5. Sampling in place of a threshold

Another way to join the two ends is to draw N ballots and to apply the vote to them: N = 1 is the random ballot and N as large as the electorate is the vote itself. *(Computed for two options.)*

| ballots drawn | 1 | 3 | 5 | 11 | 21 | 51 |
|---|---|---|---|---|---|---|
| chance of a minority of 30% | 0.300 | 0.216 | 0.163 | 0.078 | 0.026 | 0.001 |

The range is steep and its scale is the margin and not the electorate: a minority of 49 per cent still has 0.26 at a thousand ballots. Two things speak against this form as a model of the question. The lottery is run every time, so the model shows the cost of the random ballot and never an agreement that the lottery only backs. And N has to be chosen: if it is the median of the numbers that the voters name, the larger side names the largest and gets it, so that the majority principle chooses itself. The threshold of Section 2 has the same weakness if it is set by a vote; it is part of the frame, as the rule that anyone may call is part of CORE.

## 6. What the model does not show

- *Options that are not on the list.* CORE's claim is that deliberation finds them. Section 4 shows what is lost when it cannot.
- *Single removals.* In CORE a call removes one participant drawn by lot and the rest go on. A few who hold out do not bring the whole lottery down on everyone. Here they do: at the lowest threshold the model is the random ballot almost surely, and it is not CORE.
- *Polls of many strategic voters.* Section 3 has blocs that act as one. Whether repeated polls lead many voters to the option of the last row of Section 4 is the question of the notes on strategic information, with this fall-back added, and is not examined.

**Relation to the literature.** Heitzig and Simmons (2012) let each voter name a consensus option and a fall-back option; the consensus option wins if all name the same one, and otherwise the random ballot is run. This is the lowest threshold with a second ballot in place of a poll, and they show that consensus is then an equilibrium where an option exists that everyone prefers to the lottery. Heitzig, Simmons and Constantino (2025) give methods in which every group can secure a chance in proportion to its size, one of them (MaxParC) with thresholds that each voter states for each option. They also note that with a majoritarian fall-back a majority only has to wait. A majoritarian first stage with a common threshold for the fall-back was not found there; the search was short. *(The first paper as cited in* `papers/CORE.md`*; the second from its preprint.)*

## References

- Heitzig, J. and Simmons, F. W. (2012). Some chance for consensus: voting methods for which consensus is an equilibrium. *Social Choice and Welfare* 38, 43–57.
- Heitzig, J., Simmons, F. W. and Constantino, S. M. (2025). Fair group decisions via non-deterministic proportional consensus. *Social Choice and Welfare* 64, 345–371.
- *CORE: Consensus Or Random Exclusion* (`papers/CORE.md`); *CORE and the Formal Results* (working note, this repository).
