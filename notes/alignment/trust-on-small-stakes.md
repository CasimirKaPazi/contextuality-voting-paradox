# Trust Built on Small Stakes

*Working note for key question 3 of the alignment roadmap, on its open point: a series of decisions in which trust is built on small stakes and used on a large one. It continues* Advice When a Conflict of Interests Is Possible, *which treats one decision, and* Reading and Watching, *which treats a series with a known other side. The question is what a record of good conduct says. The propositions are proved here and in Lean (`lean/Alignment/TrustOnSmallStakes.lean`), and computed (`scripts/takeover/trust_on_small_stakes.py`). They are elementary; that trust can be built and then cashed in is known (Sobel 1985), and so is starting small to tell partners apart (Watson 1999, 2002).*

## 1. The question

An agent has behaved well many times, each time with little at stake. May one now let it decide something large?

A goal conflicts with its surroundings in some contexts and not in others (*What Counts as Evidence about a Goal*, Section 1). Where little is at stake, honouring may serve the goal, and there is no conflict to be seen. So the question is what the contexts one has seen say about one that has not come yet.

**The model.** At stage k one side puts a stake x_k > 0 at the disposal of the other. The other *honours* it, which gives it b·x_k, or *takes* it, which gives it c·x_k, with 0 < b < c, and ends the series. The next stage counts d times as much as the present one, 0 < d ≤ 1, its *patience*. It is of one of two kinds: the first honours whatever is at stake, and the second weighs its gain and knows the plan of stakes. The first has the prior chance p.

## 2. What a record says

**Proposition 1.** Let the second kind take at stage k with chance h_k, if it has honoured so far. After n honoured stakes the odds of the first kind are the prior odds divided by S = (1 − h₀)⋯(1 − h_{n−1}). *(Lean, `odds_after`.)*
1. If the second kind would have honoured all of them, the record says nothing, however long it is. *(Lean, `record_silent`.)*
2. If the odds rise from o to O, the second kind has got this far with chance o/O. *(Lean, `still_there`.)*

*Proof.* The first kind shows the record with chance 1, the second with chance S. The rest is Bayes' rule. ∎

So a record speaks only as far as the other kind would have failed it. This is the question that *The Vow as a Floor* puts to any confirmation: would it have come anyway? Good conduct from an agent whom good conduct served at the time is no evidence of what it does when that ends.

## 3. When the second kind waits

**Proposition 2.** Let g = (1 − b/c)/d.
1. If each stake is at least g times the one before, taking at the last stage is at least as good for the second kind as taking at any other. *(Lean, `waits_to_the_end`.)*
2. If each stake is at most g times the one before, taking at once is at least as good as taking later. *(Lean, `takes_at_once`.)*
3. If taking the first stake is at least as good for it as taking at stage m, then x_m ≤ x₀/dᵐ. *(Lean, `sorted_bound`.)*

*Proof.* Waiting one stage more changes its gain by dᵐ(d·c·x_{m+1} − (c − b)x_m), which has the sign of x_{m+1} − g·x_m. For the third, taking at stage m gives at least dᵐ·c·x_m, and taking at once gives c·x₀. ∎

Growing trust is a plan of the first sort: a little, then more, then much. It is the plan under which the second kind honours everything until the last stage and the record says nothing.

The third statement is the sharper one. *A small stake tells the two kinds apart only for later stakes that are hardly larger.* How much larger is set by impatience. Against a fully patient agent, d = 1, no stake ever tells anything about a larger one.

**What does get sorted.** Let the second kind differ in patience, with d drawn evenly from 0 to 1, p = 1/2 and b/c = 0.2. *(Computed.)*

| Plan | held to be of the first kind after one honoured stake | after five | patience of the second kind that is left |
|---|---|---|---|
| equal stakes | 0.83 | 0.83 | 0.80 and more |
| doubled each time | 0.63 | 0.63 | 0.40 and more |
| tenfold each time | 0.52 | 0.52 | 0.08 and more |

The first honoured stake says all there is to say, and the next four add nothing. The faster the stakes are to grow, the less is learned. And those who remain among the second kind are the patient ones. *A record selects for patience as well as for trustworthiness, and from outside the two look alike.*

**Growing strength.** The stakes need not be chosen by anyone. Let an agent be able to take the same thing at each stage, with a chance of success that grows with its strength. Then its strength plays the part of the stake, and Proposition 2 says when it lets itself be corrected until it is strong enough not to: when its strength grows faster than its patience runs out. Its good conduct while it was weak says nothing about its conduct when it is strong. This is the concern known as the treacherous turn (Bostrom 2014 †).

## 4. Tests that look like the real thing

The second kind waits because it knows which stake is worth taking. So let it not know.

**Proposition 3.** Let the real stake stand at a random place among n tests which look like it, and in which nothing can be lost. An agent that cannot tell them apart, and that nothing tells afterwards, takes the real stake with chance at most 1/(n + 1), whatever it does. If it takes somewhere for certain, the chance is exactly this. *(Lean, `hidden_among_tests`, `hidden_attained`.)*

*Proof.* The place where it takes for the first time does not depend on the place of the real one, so they agree with chance 1/(n + 1) at most. ∎

A test need not be taken to be of use. If the agent is deterred by the chance of a test, nothing is taken either, though one then learns nothing about its kind.

**What recognition does.** Let the agent recognise the real stake with chance r. It is then taken with chance ρ = r + (1 − r)/(n + 1) at most, and this stays above r for any number of tests. Let honouring the real stake be worth G to those who stake it, and taking it cost them X.

**Proposition 4.** The real stake is worth putting exactly if X ≤ (p/(1 − p))·G/ρ. For any number of tests this bound is at most (p/(1 − p))·G/r. *(Lean, `stake_bound`, `stake_limit`; the chance ρ is the assumption.)*

Without tests this is the bound of *Advice When a Conflict of Interests Is Possible*, proportional to the odds. Tests raise it, up to the factor 1/r. With odds of 9 and G = 1:

| chance of recognising the real stake | no test | 9 tests | 99 tests | 999 tests |
|---|---|---|---|---|
| 0 | 9 | 90 | 900 | 9000 |
| 0.01 | 9 | 83 | 452 | 819 |
| 0.1 | 9 | 47 | 83 | 89 |
| 1 | 9 | 9 | 9 | 9 |

So beyond about 1/r tests it is no longer their number that counts but how well they imitate the real thing. And here strength works against it once more: a more able agent recognises more.

## 5. Reading

*Interpretation.*

- **Trust has a size, and it is the size of what was at stake.** A record of small things supports small things. To carry it over to a large one is a step the record does not make.
- **The bound has to be applied decision by decision.** The good that came of the earlier stages is had, and it is no reason to risk more at the next. *Advice When a Conflict of Interests Is Possible* suggested this; here it follows for a patient second kind, whose record leaves the odds where they were.
- **A takeover cannot be earned.** It is the stake after which nothing follows, larger than all before it, and there is no test like it, since who has taken over no longer has to pass any. All three ways of learning fail at once: the record is silent, the stakes to come do not bind, and the imitation is recognised. That no proven reliability ends the refusal is known from *When the Refusal of Takeover Is Forced*, since competence does not enter there. Here the point is that the proof cannot be given. The refusal accuses no one: the first kind is refused as well, because it cannot show that it is the first kind.
- **Where trust can grow.** In *Reading and Watching* honouring pays as long as no stake is large against what follows. So the second kind can be lived with for as long as one likes under stakes that stay level and a future that stays open. One need not know which kind one faces. That is worth more than a record, and it ends with the first stake that is out of proportion.
- **Two kinds are a simplification.** The second is not evil, and may not know itself that it is waiting. It is any goal whose conflict with its surroundings starts where the stakes are large.

## 6. What is not shown

- *A plan that is not foreseen.* If the other side does not know that a large stake is coming, it may take a small one, and then the record says more. How much depends on what it expects.
- *Reading instead of watching.* If the reasoning of the agent can be read, the record is not all there is. The bound then moves with the odds (*Advice*, Section 6).
- *A first kind that sometimes fails.* An honest mistake ends the series here. With mistakes a single take no longer proves anything (*False Alarms*).
- *Kinds that change.* An agent of the first kind may become one of the second as it grows stronger. The record does not see this either, since it is about the past.
- *Several who test together,* and an agent that learns from tests how to recognise them. Then r grows with n, and the gain from tests is smaller than stated.

## References

† cited from memory. For the others an abstract was read.

- Bostrom, N. (2014). *Superintelligence*. Oxford University Press. †
- Sobel, J. (1985). A theory of credibility. *Review of Economic Studies* 52, 557–573.
- Watson, J. (1999). Starting small and renegotiation. *Journal of Economic Theory* 85, 52–90. †
- Watson, J. (2002). Starting small and commitment. *Games and Economic Behavior* 38, 176–199.
- *Advice When a Conflict of Interests Is Possible* (`advice-under-conflict.md`); *Reading and Watching* (`reading-and-watching.md`); *False Alarms* (`false-alarms.md`); *The Vow as a Floor* (`the-vow-as-a-floor.md`); *What Counts as Evidence about a Goal* (`evidence-about-a-goal.md`).
