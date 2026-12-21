# Calling against a Vote

*Working note for key question 6 of the alignment roadmap ("Floors inside floors"). A vote proposes, a group of sufficient size can call the result off, and then a fall-back is run, such as the random ballot or CORE. Which results stand, what does the side that won the vote have to give, and what becomes of the floor when such levels are stacked or repeated? It continues* A Poll with a Fall-back*, where the proposal is a single option; here it can be a lottery. The propositions are proved here and checked in Lean (`lean/Consent/CallsAgainstVote.lean`) with the exceptions named, and checked by computation (`scripts/core/calls_against_a_vote.py`).*

## 1. Setting

There are N voters with utilities from 0 (worst option) to 1 (favourite), extended to lotteries by expectation. A lottery y is proposed. If at least k voters call, the fall-back is run, which is worth b_i to voter i. A voter calls exactly when b_i > u_i(y), which is never a mistake when each case is judged by itself (*A Poll with a Fall-back*, Proposition 2). So y *stands* when fewer than k voters are worth less under y than b_i. The others are *contented*. Unless said otherwise, the fall-back is the random ballot r, and b_i = u_i(r) is the endowment.

## 2. Who is protected

**Proposition 1.** If y stands, every group of g ≥ k voters has at least g − k + 1 contented members. *(Lean, `group_content`.)*

*Proof.* Fewer than k voters are not contented. ∎

The proposer chooses who is left out. So the threshold protects two kinds of group differently. Voters who value everything alike are contented together or not at all, and are fully protected once they number k. In a group whose members want different things, k − 1 can be left with nothing. The guarantee is one of number, and it names nobody. Only k = 1 protects each voter.

## 3. What it costs the winner

Let the proposer value the options by U, for instance as the average member of the side that won the vote does, and let x be the outcome of the vote.

**Proposition 2 (prices).** Let T be the set of voters to be contented. The most the proposer can get is the least W for which there are prices a_i ≥ 0 with

U(z) + Σ_{i ∈ T} a_i (u_i(z) − b_i) ≤ W for every option z.

With threshold k it is the largest of these values over the sets T of N − k + 1 voters. *(Lean for each T, `price` and `price_bound`.)*

*Proof.* Prices bound the value of every lottery that contents T, by averaging the inequality. That prices reaching the optimum exist is Farkas' lemma. ∎

Since r itself stands, the winner never gets less than r gives. If all members of the winning side have x as their favourite, the average member loses at most the share of the voters who do not. So the cost is at most the size of the opposition, and a compromise can only lower it.

**Proposition 3 (two extreme cases).**
1. *One compromise.* Let y keep x with probability 1 − λ and put λ on a compromise c. A voter who is short by d_i > 0 at x and ahead by g_i ≥ 0 at c is contented exactly when λ ≥ d_i/(d_i + g_i). If all voters who are short at x are of this kind, and the others are contented throughout, the least λ is the k-th largest of these numbers. *(Lean for the condition, `compromise_iff`.)*
2. *Options of one's own.* Let each of g outsiders care only for an option that nobody else cares for. Then x keeps at most 1 − (g − k + 1)/N, and this is reached. *(Lean for the bound, `own_options`.)*

*Proof.* The first by solving (1 − λ)(−d_i) + λg_i ≥ 0. In the second, each contented outsider needs 1/N on their own option, and by Proposition 1 at least g − k + 1 of them are contented. ∎

So one compromise serves everyone at the price of the most demanding voter who has to be contented, while separate claims add up. For two blocs, with the smaller of share 1 − q ≥ k/N and a compromise worth v and w, the first case gives λ = (1 − q)/w and a cost of (1 − q)(1 − v)/w. By Proposition 2 this is the optimum if w ≥ 1 − q and v + w ≥ 1, at the price (1 − v)/w. *(The optimum by hand and computed.)*

That a proposer buys the cheapest votes needed and leaves the rest with nothing is the known picture of bargaining in legislatures (Baron and Ferejohn 1989). The difference is what a refusal leads to: here to a claim in proportion to one's share.

## 4. When the majority runs in a cycle

Let three blocs with shares s_1, s_2, s_3, all positive, have the rankings abc, bca and cab, and let each value its middle option below 1.

**Proposition 4.**
1. The only lottery that contents all three blocs is the random ballot.
2. No lottery is worse than the random ballot for all three.
3. Any two blocs can improve on the random ballot together, at the expense of the third, if the middle options are worth something.

*(Lean, `cycle_only`, `cycle_not_all`, `cycle_pair`.)*

*Proof.* Let A, B, C be the changes of the chances of a, b, c against r, so A + B + C = 0, and let all three blocs be contented: A + mB ≥ 0, B + nC ≥ 0, C + lA ≥ 0. If C < 0, the third gives A > 0 and A > |C|, the second gives B ≥ 0, and the sum is positive. So C ≥ 0, and likewise A and B, so all are 0. The second statement is the first with y and r exchanged. For the third, move the chance of c to b: the first bloc gains m s_3 and the second gains (1 − n) s_3. ∎

If each bloc has at least k members, the vote therefore decides nothing: whatever it proposes, the maximal lottery included, is called off unless it is the random ballot. In the 1,011 cycles computed, one bloc or two prefer the random ballot to the maximal lottery. If a bloc has fewer than k members, the other two can leave it out. If this holds for every bloc, each pair can do so, and the cycle of majorities is back as a cycle of pairs. So the floor ends the cycle, and at the price that the draw is all that is left.

## 5. If a call leads to CORE

A call that leads to CORE is worth what CORE will bring about, and not only the random ballot behind it. Sections 2 and 3 hold with that value as b_i. This moves the point against which the offer is measured.

**Proposition 5.** Let k = 1, and let what follows a call be foreseen and efficient. Then a proposal stands only if it is worth the same to everyone as what follows a call. *(Lean, `efficient_fallback`.)*

*Proof.* Nobody is worse off under y, so by efficiency nobody is better off. ∎

So with CORE behind it and a single voter able to call, the vote has no influence of its own. It keeps one through three things only: the k − 1 voters who can be left out, whatever CORE loses to disagreement, and what a call costs those who make it.

**Proposition 6 (calls that cost).** Let each caller pay c > 0, whether or not the call succeeds.
1. For k = 1, silence of all is at rest exactly when nobody is short by more than c.
2. For k ≥ 2, silence of all is always at rest, however much is taken.

*(Lean, `silence_alone`, `silence_rests`.)*

*Proof.* A single caller changes the result only if k = 1. ∎

For k ≥ 2 there can be other resting points, in which exactly k voters call who are each short by at least c. Reaching them takes agreement among the callers. With k = 1 the floor is lowered by c and needs no agreement.

## 6. Levels on levels

Let y⁰ be the lowest fall-back, and let y^{j+1} stand against y^j as its fall-back, at the threshold k_j.

**Proposition 7 (the exceptions add up).** At most Σ_j (k_j − 1) voters are worse off under the last result than under y⁰. *(Lean, `levels_add`.)* If all thresholds are 1, nobody is. *(Lean, `never_below`.)*

*Proof.* Whoever is below y⁰ at the end has lost at some level, and at each level fewer than k_j lose. ∎

The bound is reached when a new group is left out at each level. The levels need not be nested in one decision. They can also follow each other in time, when the result of one decision is the fall-back of the next.

**Proposition 8 (everything in steps).** Let each result be the fall-back of the next decision, and let k ≥ 2. From equal shares there is a course of ⌈(N − 1)/(k − 1)⌉ decisions, each of which stands, at whose end one voter has everything. *(Lean, `taken_in_steps`.)* The course can be chosen so that in every step all but k − 1 voters gain strictly, with an end as close to this as wanted. *(By hand and computed; not in Lean.)*

*Proof.* In each step the shares of k − 1 further voters go to the one. For the second statement leave each of them a small remainder and let the shares of all the others grow by a small factor in every step; the one gains as long as the factor is small enough, and at the end all remainders are small. ∎

With 21 voters and k = 3 this takes ten decisions. In each of them two voters lose and nineteen do not. What the course uses is that each decision is judged by itself: voters who see where it leads can call earlier, if k of them see it. For majority rule, with voters who do look ahead, it is known that a proposer can still end up with everything in every round after the first two (Kalandrakis 2007 and, for three players, 2004).

Two things stop the course, and either is enough.

- **The fall-back stays where it is.** If every decision can be called back to the same r, then at any time at most k − 1 voters are below their endowment, and a proposal that gives one voter everything is called off by N − 1.
- **One voter is enough to call.** Then the fall-back may move, and nobody ever falls. Improvements are kept, which a fixed fall-back does not do.

## 7. Reading

*Interpretation.* The refusal of takeover, CORE and a vote can be stacked, and the floor of the lower level survives under two conditions: the exceptions of all levels together are few, and no result becomes the ground on which the next one is judged unless everyone agreed to it. Majority decisions do not compose across levels of delegation (*When the Refusal of Takeover Is Forced*). Here the same happens over time. A takeover need not be proposed as one. It can be a course of decisions of which each takes from a few, is welcomed by the rest and moves the ground a little. So the refusal has two parts: to refuse the one large step, and not to let what fewer than all agreed to become the new floor.

On the threshold as a dial between majority and consent: it does not trade the protection of everyone against speed by degrees. Between one voter and two lies a difference in kind. At one voter the protection names everyone, holds under repetition and needs no agreement among callers. From two on it is a protection of numbers and rests on a fixed ground.

## 8. What is not shown

- *Endowments that are not known.* The offers of Section 3 need the utilities. A proposer who does not know them risks a call, and voters have a reason to overstate what they need.
- *Coalitions that settle among themselves before they call.* The k − 1 who are left out could be compensated by those who are not.
- *Voters who look ahead* in the course of Proposition 8, for thresholds other than a bare majority.
- *A caller who gains by blocking.* With k = 1 this is the other error, treated in *False Alarms*. With the random ballot as fall-back, one who only blocks gets the endowment and no more.

## References

For entries marked † the source is cited from memory; of the paper of 2007 only the abstract was read, of the one of 2004 only the reference to it.

- Baron, D. P. and Ferejohn, J. A. (1989). Bargaining in legislatures. *American Political Science Review* 83, 1181–1206. †
- Kalandrakis, A. (2004). A three-player dynamic majoritarian bargaining game. *Journal of Economic Theory* 116, 294–322.
- Kalandrakis, T. (2007). Majority rule dynamics with endogenous status quo. Wallis Working Paper 46, University of Rochester.
- *A Poll with a Fall-back* (`poll-with-fall-back.md`); *When the Refusal of Takeover Is Forced* (`../alignment/refusing-takeover.md`); *False Alarms* (`../alignment/false-alarms.md`); *Consent across Levels of Delegation* (`consent-across-levels.md`).
