# How Much Has to Be Let Go

*Working note for key question 8a of the alignment roadmap. Several participants hold claims that cannot all be true together. How much certainty has to be let go for agreement, by whom, and when is it worth it to be the one who does? Two ways of not knowing are kept apart: stating even chances, and leaving the answer open. All propositions are proved here by short arguments and checked by linear programming, enumeration and iteration (`scripts/takeover/how_much_to_let_go.py`); nothing is in Lean. Proposition 1 for equal shares is close to known results on measures of inconsistency, and Section 4 uses known models of public goods and bargaining; see the references. The rest was not found in a short search.*

## 1. Setting

There are n participants, and participant i holds claim i. A *whole* is a lottery over complete pictures, each of which makes some of the claims true and the others false. Let t_i be the chance that claim i is false in the whole: the amount that i gives up. A participant can say three kinds of things.

- *Certain:* t_i = 0.
- *Doubt:* t_i has a stated value, up to 1/2 for a claim that is answered by yes or no. The value 1/2 is *even chances*.
- *Open up to a limit u_i:* any t_i ≤ u_i is accepted. *Fully open* is u_i = 1, which is to make no claim.

*Agreement is possible* if some whole fits everything that was said.

## 2. How much is needed

**Proposition 1 (limits).** Let the n claims be impossible together and any n − 1 of them possible together. Then agreement with limits u_i ≤ 1 is possible exactly when Σ u_i ≥ 1.

*Proof.* Every picture makes at least one claim false, so Σ t_i ≥ 1 in every whole. If Σ u_i ≥ 1, choose t_i ≤ u_i with Σ t_i = 1, draw i with probability t_i, and take a picture in which all claims but i hold. ∎

Loops without a section are the main case, for any number of values and any steps that can be followed along a line: cut the loop at context i with probability t_i (*Numbers on Loops*, Proposition 1). But nothing in the proof needs a loop. The equal share is 1/n, so the longer the chain of claims behind a contradiction, the less each has to let go.

**Proposition 2 (claims that exclude each other).** Let each claim be possible by itself and no two together. Then agreement with limits u_i is possible exactly when Σ (1 − u_i) ≤ 1. All together give up at least n − 1, and the equal share is 1 − 1/n.

*Proof.* At most one claim holds in each picture, so Σ (1 − t_i) ≤ 1. Conversely draw claim i with probability at least 1 − u_i. ∎

This is a vote in which each participant claims that their own favourite is to be enacted, and the equal share is the random ballot. The two propositions are the two ends of a scale: if at most r claims can hold together, at least n − r has to be given up in total. For two participants they coincide. In between, the condition is more than a sum: three claims that exclude each other satisfy the condition of Proposition 1 for each pair at u_i = 1/2, and no agreement exists.

## 3. Even chances are not an open answer

**Proposition 3 (yes or no).** Take a loop of n ≥ 2 claims, each saying that two neighbouring answers are equal or that they are opposite, with no section. Let participant i accept every t_i between l_i and u_i, with l_i ≤ 1/2. Agreement is possible exactly when Σ u_i ≥ 1.

*Proof.* A picture makes an odd number of claims false, and every odd set of claims is the false set of some picture. So Σ t_i ≥ 1, which is necessary. Let Σ u_i ≥ 1. If Σ l_i ≤ 1, choose t between l and u with sum 1 and make exactly claim i false with probability t_i. If Σ l_i > 1, take t = l. It lies in the set of points with coordinates in [0, 1/2] and sum at least 1. The corners of this set have m ≥ 2 coordinates equal to 1/2 and the others 0, and such a corner is the uniform draw among the odd subsets of the m claims. ∎

With stated doubts, l_i = u_i = t_i ≤ 1/2, this says:

- **Nobody can bring agreement about alone by stating a doubt.** Even chances give 1/2, and the other half has to come from others.
- **Two who contradict each other flatly** agree only if both state even chances.
- **One who leaves the answer open is enough**, whatever the others say. The whole then makes the claim false for certain if all others are certain.

So even chances are still a claim. It is violated by a whole that settles the matter, and the others have to make room for it. An open answer makes room and asks for none.

For more than two values the mutual side of doubt can be put in terms of entropy. Let the answers have k values in a circle, let each claim say that the next answer is a given number of steps further, and let the total not close. A doubt is now a lottery e_i for the number of steps by which claim i is missed.

**Proposition 4 (doubt is mutual).** If a whole shows the doubts e_1, …, e_n exactly, then the entropy of each e_i is at most the sum of the entropies of the others. If one of them is uniform, the others give up at least 1 − 1/k in total.

*Proof.* Round the loop the misses add up to a fixed number s ≠ 0, so e_i is a function of the others, and the entropy of a function is at most that of its arguments, which is at most the sum. If e_i is uniform, the sum of the others is uniform as well, so it differs from 0 with probability 1 − 1/k, and then at least one of the others is not 0. ∎

So with two participants the entropies are equal. One who stays certain adds nothing, and the rest have to balance among themselves.

## 4. Is it worth it?

Let agreement be worth B to a participant, and let giving up t cost c(t), with c(0) = 0 and c increasing. Where the whole is a lottery that is carried out and judged by its expectation, c is proportional to t; where it is a state of belief that is kept, c can be curved. Without agreement everyone is at 0 and nothing is given up. If the limits leave room, let the burden be levelled: t_i = min(u_i, λ) with Σ t_i = 1, which is the uniform rule for division problems. So k participants who are fully open among others who hold bear 1/k each.

**Proposition 5 (two participants).** Let B > c(1/2).
1. *Fully open against certain.* Holding against an open participant gives B, both open B − c(1/2), being the only open one B − c(1), and both holding 0. This is the prisoner's dilemma if B < c(1), and the game of chicken if B > c(1).
2. *Even chances against certain,* or *open up to 1/2 against certain.* Both offering gives B − c(1/2) and everything else 0. So the offer is never worse than holding, and it is better if the other offers too.

*Proof.* Put in the values. ∎

**What leaving open costs.** It can be exploited, and even chances cannot. Against someone fully open, the best reply is to hold and let the other bear everything. Whoever states even chances never bears more than 1/2, but pays for this protection by blocking agreement where the others are certain. A limit combines the two: it makes room up to a point and asks for nothing.

Two conditions on the table of Proposition 5 change the kind of game. If the doubt is given up even when no agreement follows, the second case becomes a stag hunt: both holding is a resting point, and so are both offering. If the decision goes to the one who holds, the one who yields gets what the dilemma gives her, without any claim of being open. *(The first by putting in the values. The second for participants who prefer the middle to a fair coin between the two positions.)*

**Proposition 6 (with a floor there is nothing to exploit).** In the setting of Proposition 1, let any participant be able to refuse a proposed whole, and let the claim to be given up then be drawn with equal chances. If each accepts exactly the wholes in which she gives up no more than under the draw, every accepted whole gives up 1/n of each claim.

*Proof.* Accepted means t_i ≤ 1/n for all i, and Σ t_i ≥ 1. ∎

So one can be fully open and lose nothing by it, if one can still refuse. But on a single contradiction nothing is gained by agreeing either, since the whole with equal shares is the draw itself. A gain needs something beyond the n claims, such as an option in the middle that nobody claimed (*CORE and the Formal Results*), or more than one contradiction.

**Proposition 7 (openness where it matters less).** Let n participants each hold one claim in each of m contradictions as in Proposition 1, and let participant i lose Σ_l a_il t_il, with weights a_il > 0. Some whole is at least as good as the draw for everyone and better for someone exactly when the weights of the participants are not all proportional to each other.

*Proof.* If a_il = b_i a_l, then Σ_i (loss of i)/b_i = Σ_l a_l Σ_i t_il ≥ Σ_l a_l, which is its value under the draw, so nobody can gain without someone losing. If two participants i and j have different ratios of weights for two contradictions l and l′, let i give up a little more in l and a little less in l′, and j the reverse, at a rate between the two ratios. Both gain, and nobody else is affected. ∎

So being open pays where one cares less, in exchange for others being open where one cares more.

## 5. Not knowing how much is needed

In the game of offers with the need known, every exact division Σ t_i = 1 that is worth its price to each is a resting point, and so is any set of offers so low that no one can close the gap alone at a price worth paying. Uncertainty about the need removes both.

**Proposition 8.** Let participant i offer t_i in [0, T_i], and let the offers suffice with probability h(Σ t_i), where h is positive, increasing and differentiable and log h is concave. Let c_i be increasing, convex and differentiable with c_i(0) = 0, and B_i > 0. Then the game with payoffs h(Σ t_j)·(B_i − c_i(t_i)) has exactly one resting point. Its offers are those that maximise the Nash product Π (B_i − c_i(t_i)) among all offers with the same sum.

*Proof.* An offer of 0 has a positive payoff, so in a best reply v_i = B_i − c_i(t_i) is positive. There the logarithm of the payoff is concave in t_i. Let r be the slope of log h at the sum S, and m_i(t) = c_i′(t)/v_i(t), which increases. The best reply is where m_i(t_i) = r, or at the end 0 if m_i(0) ≥ r, or at T_i if m_i(T_i) ≤ r. So t_i is a function of r that is continuous and does not decrease, and r does not increase with S. Hence S minus the sum of these replies is strictly increasing in S; it is at most 0 at S = 0 and at least 0 at S = Σ T_i, and has one zero. The conditions on the t_i, with the common number r, are those for the maximum of Σ log v_i at the sum S, which is concave. ∎

Some examples, computed with c(t) = −log(1 − t), which is the loss of *Numbers on Loops*, limits T_i = 1/2 and a logistic h around 1. "Width" is the scale of the uncertainty.

| worth of agreement | width 0.1 | width 0.02 | Nash product at sum 1 |
|---|---|---|---|
| 1, 1, 1 | 0.36, 0.36, 0.36 | 0.35, 0.35, 0.35 | 0.33, 0.33, 0.33 |
| 0.6, 1, 2 | 0.19, 0.39, 0.50 | 0.18, 0.38, 0.50 | 0.15, 0.35, 0.50 |
| 0.3, 0.3, 0.3 | 0.16, 0.16, 0.16 | 0.24, 0.24, 0.24 | not reachable |

Those to whom agreement is worth more let go of more. In the last row the most that everyone together would give is 0.78, so the offers stay below the need and agreement becomes unlikely as the width shrinks.

## 6. What this suggests, and what is missing

*Reading.* That everyone who does not know can agree is right, and needs a distinction. "The chances are even" is a position, and agreement on it has to be mutual. "I leave it open" can be done by one alone. It costs nothing by the account of someone who makes no claim, and everything by the account of someone who still holds the claim and only does not say so. It is safe for either where one can refuse, and then it does not need to be guarded by a claim. The floor is what makes letting go possible without the others having to do so first.

*Missing.*

- *Holding the questions less sharply* instead of the claims is taken up in *Widening until It Fits* (`../loops/widening-until-it-fits.md`). There too the total is at least 1.
- *Hidden limits.* Participants who state a smaller limit than they have. Under the uniform rule this lowers one's own burden, since here everyone wants to bear as little as possible; its known safety against misreports is for participants with a most preferred share that is their own.
- *Families of claims between Propositions 1 and 2,* where contradictions overlap. The sums over the smallest contradictions are necessary and, by the example in Section 2, not sufficient. When they are is a question about blocking polyhedra (Fulkerson 1971 †).
- *Width and Blackwell's order.* A width under CORE (*Agreement and Width*) is a third way of holding less tightly. Whether an open limit corresponds to a coarser experiment in Blackwell's order is not worked out.
- *Learning.* Here nobody learns which claim was wrong. With evidence to come, an open answer keeps the possibility of learning and a certain one does not; this belongs to key question 8c.

## References

Entries marked † are cited from memory. For the others only an abstract or an excerpt was read.

- Bagnoli, M., and Lipman, B. L. (1989). Provision of public goods: fully implementing the core through private contributions. *Review of Economic Studies* 56, 583–601. (Contributions returned if a threshold is missed.)
- Fulkerson, D. R. (1971). Blocking and anti-blocking pairs of polyhedra. *Mathematical Programming* 1, 168–194. †
- Knight, K. M. (2002). Measuring inconsistency. *Journal of Philosophical Logic* 31, 77–98. † (The largest probability that all sentences of an inconsistent set can have at once; for n sentences as in Proposition 1 this is 1 − 1/n.)
- Nash, J. (1953). Two-person cooperative games. *Econometrica* 21, 128–140. † (The demand game and its smoothing.)
- Palfrey, T. R., and Rosenthal, H. (1984). Participation and the provision of discrete public goods: a strategic analysis. *Journal of Public Economics* 24, 171–193. (With and without refund.)
- Sprumont, Y. (1991). The division problem with single-peaked preferences: a characterization of the uniform allocation rule. *Econometrica* 59, 509–519.
- *Numbers on Loops* (`../loops/numbers-on-loops.md`); *Agreement and Width* (`../consent/agreement-and-width.md`); *CORE and the Formal Results* (`../consent/core-connection.md`).
