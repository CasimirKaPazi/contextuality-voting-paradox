# What Decides the Loss: Plurality and Instant Runoff

*Working note, part of [Strategic Information](README.md). Under approval the leader of a poll loses little against a candidate with whom the voters expect it to tie ([What a Leader Can Lose under Approval](loss-under-approval.md)). This note asks the same question for plurality and, with three candidates, for instant runoff. The answer differs by what a vote for the best candidate costs. Under approval it costs nothing in other races, so only the shares of its ties matter. Under plurality it costs the voice in the main race, so the size of its ties matters, and everybody's favourite can be left out with a loss of nearly the whole scale (Propositions 1 and 2). Under instant runoff the first place can go to the best candidate and the voice in the expected final is kept. If that candidate is expected to win its finals, the loss is at most three quarters, and at most one half for ties of the usual order (Proposition 4). Lemma 3 and Propositions 1, 2 and 4 are proved here and checked in Lean (`lean/Strategy/LossByMethod.lean`); computations are in `scripts/information/loss_by_method.py`.*

## 1. Plurality

Utilities lie between 0 and 1. All voters hold the same beliefs, and a tie of x and y for first place has the weight P(x, y). A vote for y gains Σ_z P(y, z)(u_y − u_z), and a voter votes for the candidate with the largest gain. Write A_x = Σ_z P(x, z) for the *stake* of x. Let a lead with the share t of the votes, and let b have the largest total utility.

**Proposition 1 (the size of the stakes).** Let the ties of b with every third candidate be at most as likely as those of a, as they are for errors of one shape (*What a Leader Can Lose under Approval*, Section 2). Then a loses at most

  1 − tρ, with ρ = (A_b + P(a, b)) / (A_a + P(a, b)),

per voter against b. *(Proved here, checked in Lean. In linear programs for three candidates with b last it is reached; for four candidates nothing exceeds it.)*

*Proof.* Let a voter vote for a. Then b gains her no more than a does, which reads

  (A_b + P(a, b)) u_b − (A_a + P(a, b)) u_a ≤ Σ_z (P(b, z) − P(a, z)) u_z ≤ 0,

with the sum over the third candidates. So u_a ≥ ρu_b, and she loses at most 1 − ρ. The other voters lose at most 1. ∎

If all ties are equally likely, ρ = 1, every voter names her favourite, and the bound is 1 − t. With m candidates the leader has at least 1/m, so this is at most 1 − 1/m. If the tallies are separated, nearly all that is at stake is between a and the second, ρ is near zero, and there is no bound.

**Proposition 2 (everybody's favourite).** Let one camp value a at h, r at 0 and b at 1, and the other r at h, a at 0 and b at 1. The camps vote for a and r and not for b as soon as h > ρ, with ρ taken for each camp and its own candidate. Nobody votes for b, and a camp of nearly one half leaves a with a loss of nearly 1 − h/2. *(Proved here, the replies checked in Lean.)*

So with separated tallies the loss comes near the whole scale with three candidates, against a candidate whom every voter likes best. That such equilibria exist is known. Myerson and Weber (1993†) have equilibria of plurality in which a candidate fails because it is expected to, and Brânzei et al. (2013†) note that everyone's favourite may get no vote at all. What the proposition adds is the loss and what sets it.

**The honest start does not always help.** With honest first choices everybody's favourite wins at once. But let there be k camps, each with a candidate of its own at 1, and let all voters value b at 1 − δ and the rest near 0. Then b has no first choices. The leader of the honest poll loses nearly 1 − 1/k, and the race between the first two keeps b out. *(Proved here for the honest poll.)* For general utilities Kavner and Xia (2021†) show that what iterated plurality voting loses from the honest start can grow in proportion to the number of voters, and that on average it gains.

**Against approval.** The voter of Proposition 2 would approve b under any beliefs, since an approval is judged for each candidate by itself. There only the *shares* of b's ties count. Under plurality the vote has one place, and b's ties have to outweigh the main race.

## 2. Instant runoff

There are three candidates. The poll says that b is eliminated and that L beats R in the final. A ballot matters in a tie for elimination or in a tied final (Eggers and Nowacki 2024; *Instant Runoff and Plurality*, Section 1). Write e_L and e_R for the weights of a tie for elimination between b and L and between b and R, and f_L, f_R and f for a tied final of b with L, of b with R, and of L with R. A ballot moves each tie by one half towards the candidate whom it supports.

**When b is expected to win its finals.** Suppose the voters expect b to beat both L and R, should it get into the final. So b is the Condorcet winner in their eyes, and only its few first places stand against it. A tie of L and R for elimination then changes nothing, since b would win in either case. Let e_L + e_R > 0, and let the final of L and R be tied often enough, e_R < e_L + 2f. Put

  φ = f_R / (e_R + e_L/2),  ψ = φ/(1 + φ).

**Lemma 3.** 1. A voter who puts L first does not prefer b to L. 2. A voter who puts R first prefers b to L by at most ψ. *(Proved here, checked in Lean.)*

*Proof.* (1) Suppose she prefers b to L by d > 0. If she ranks b above R, then b, L, R in place of L, b, R gains in every tie that it changes. If she ranks R above b and puts L first, then either u_R ≥ u_b, and R, L, b in place of L, R, b gains 2f(u_R − u_L) − (e_R − e_L)d > 0; or u_R < u_b, and b, L, R gains again. (2) Let d > 0. With b first in place of R, and L and R in the same order, she gains (2e_R + e_L)d in the ties for elimination, loses 2f_R(u_R − u_b) in the final of b with R, and loses nothing in the others. So (e_R + e_L/2)d ≤ f_R(u_R − u_b) ≤ f_R(1 − d). ∎

**Proposition 4 (the bound).** In a poll that confirms itself in this way L loses at most

  max(1/4 + ψ/2, 1/3 + ψ/3)

per voter against b. This is at most 3/4 for any ties, and at most 1/2 if φ ≤ 1. *(Proved here, checked in Lean. In linear programs the largest loss comes within 0.0001 of it and reaches 0.740.)*

*Proof.* Let t_L, t_R and t_b be the shares of first places. By Lemma 3 the loss is at most t_b + ψt_R. Since b is last, t_b ≤ t_L and t_b ≤ t_R. Since L wins the final, at most half of the ballots rank R above L, so t_R ≤ 1/2. If t_b ≤ 1/4, the loss is at most 1/4 + ψ/2. If t_b > 1/4, then t_R ≤ 1 − 2t_b, and t_b + ψ(1 − 2t_b) is linear in t_b between 1/4 and 1/3, with the two values of the bound at the ends. ∎

Two things follow. First, everybody's favourite cannot be left out: by Lemma 3 a voter who likes b best never puts L first, and she puts R first only for the sake of a tied final between b and R in which she would prefer R, which is not her case. So she puts b first, and b can be last only if at most a third of the voters like it best. Second, the main race does not enter the bound: the weight f of the final between L and R appears only in the condition, however large it is. This is the difference from plurality, where the main race stands in the denominator of ρ.

*When φ is small (interpretation).* For a tied final of b with R, b must first have passed L and then come level with R, two things at once. A tie for elimination is one. With separated tallies φ should therefore be small and the bound one half.

**The condition on the final of L and R.** Without e_R < e_L + 2f a voter may put L first only to keep her first place from R, whom she likes. The bound then fails, but in the linear programs by less than 0.001. *(Computed.)*

**When b is expected to lose a final.** If b itself is in the final and the finalists are ranked sincerely, the loss is at most one half, since a majority prefers L. If b is out and expected to lose to R, ties chosen freely allow a loss of nearly the whole scale, also for everybody's favourite: a first place for b would let R win, so the voters put L or R first, and these ballots make b lose its finals. *(Computed: 0.99 in linear programs; 0.50 if b is expected to lose to L only.)* Such ties did not come up in a model of beliefs. With Dirichlet beliefs around such a poll, a first place for b in place of L takes chances from L and from R nearly alike and gives them to b. So it pays for every voter who likes b best, however close L comes. *(Computed at precision 20 with b at 5 to 15 per cent of the first places, and at 85 with 15 per cent. With sharper beliefs or fewer first places the changes are too rare to be measured by sampling.)*

## 3. Play in the smooth model

*(Computed, with the play of The Smooth Model across Methods; 101 voters, precisions 20 and 85.)*

**Everybody's favourite**, from a poll that leaves it out:

| value of the second choice | plurality: loss at rest | instant runoff: loss at rest |
|---|---|---|
| 0.2 | 0.899 | 0 |
| 0.5 | 0.748 | 0 |
| 0.8 | 0.596 | 0 |

**Near the bound of Proposition 4.** An electorate in which honest instant runoff loses 0.28 to 0.42, with first places 29, 48 and 24 for L, R and b, does not stay there. In four of six runs b is ahead at the end, and in the other two R, with a loss of 0.10 and 0.19. Only one of the six comes to rest, at b.

**Random electorates**, 20 of each kind, precision 85, from the honest poll and a random one; losses at the polls that come to rest, with that of the maximal lottery on the same electorates:

| | at rest of 40 | mean loss | largest | maximal lottery, mean |
|---|---|---|---|---|
| impartial, plurality | 40 | 0.0090 | 0.045 | 0.0069 |
| impartial, approval | 33 | 0.0032 | 0.038 | 0.0064 |
| impartial, instant runoff | 39 | 0.0018 | 0.032 | 0.0070 |
| spatial, plurality | 40 | 0.0063 | 0.145 | 0 |
| spatial, approval | 36 | 0 | 0 | 0 |
| spatial, instant runoff | 36 | 0 | 0 | 0 |

In electorates drawn at random the losses are small under every method, and twenty electorates do not order approval and instant runoff. The bounds are about what can happen, and there plurality stands apart.

## 4. Reading

*Interpretation.* Contact between candidates, the share of b's ties that are with the leader, is the reason under approval and not the general one. The general question is what a voter gives up in the races that she thinks likely when she supports the best candidate.

| method | what support for b costs elsewhere | what bounds the loss |
|---|---|---|
| approval | nothing; b is judged by itself | the share of b's ties that are with the leader |
| plurality | the voice in the main race | the size of b's stakes against that race |
| instant runoff, three candidates | nothing in the expected final; only what it changes about who gets there | how likely b's own final is tied, against its ties for elimination |

This agrees with the ladder of [Strategic Information](README.md), Section 5.1, from another side: plurality's ballot carries one comparison, and the voter has to spend it on the likeliest race.

For the roadmap's question, whether strategic play has a floor, the methods differ in kind. Plurality has none, also with three candidates and against everybody's favourite. Approval and instant runoff have one under conditions on the ties, and it is the half of the maximal lottery where the conditions are good.

## 5. What is not shown

- **Four and more candidates under instant runoff.** There are then several eliminations, and a first place can matter in each. Honest instant runoff can leave out a candidate whom nearly everyone ranks second, with a loss that grows with the number of candidates.
- **The case in which b is expected to lose a final.** That no reasonable beliefs allow the large loss is computed for one model and one family of polls, and not proved.
- **The size of φ** in a model of errors.
- **Whether the bounds are reached by polls that confirm themselves.** Propositions 1 and 4 take the ties as given.
- **Borda and the other methods** of the smooth model.
- **Literature.** One search found the results on plurality cited above and nothing on the utility lost at equilibria of instant runoff.

## For Lean

`lean/Strategy/LossByMethod.lean`: `plurality_voter` and `plurality_loss` (Proposition 1), `plurality_trap` (Proposition 2, the replies of one camp), `irv_L` and `irv_R` (Lemma 3, for all six ballots), `irv_loss`, `irv_three_quarters`, `irv_half` (Proposition 4). Not checked: that the bounds are sharp, and the honest start of Section 1.

## Computations

`scripts/information/loss_by_method.py`, parts 1 to 4; part 4 uses `smooth_methods.py`.

## References

Entries marked † are cited from the abstract, from accounts in later work or from memory.

- Brânzei, S., Caragiannis, I., Morgenstern, J. and Procaccia, A. D. (2013). How bad is selfish voting? *Proceedings of the AAAI Conference on Artificial Intelligence* 27, 138–144. †
- Eggers, A. C. and Nowacki, T. (2024). As cited in *Instant Runoff and Plurality under a Common Rationale*.
- Kavner, J. and Xia, L. (2021). Strategic behavior is bliss: iterative voting improves social welfare. *Advances in Neural Information Processing Systems* 34. †
- Myerson, R. B. and Weber, R. J. (1993). A theory of voting equilibria. *American Political Science Review* 87(1), 102–114. †
- *What a Leader Can Lose under Approval*; *Instant Runoff and Plurality under a Common Rationale*; *The Smooth Model across Methods* (working notes, this repository).
