# Advice When a Conflict of Interests Is Possible

*Working note. It takes up the first item that* When the Refusal of Takeover Is Forced *lists as not shown (Section 7 there): a decision that mixes a common aim with a possible conflict of interests, where those who decide cannot tell which of the two they face. The model is the smallest one with both components: one proposal, and an adviser who is either sound or follows an interest of its own. Propositions 1 to 6 are proved here and are elementary; they are checked by enumeration (`scripts/takeover/mixed_decision.py`) and in Lean (`lean/Alignment/MixedDecision.lean`). The model is a small case of advice from a sender whose incentives are uncertain, which has a literature; no claim is made that the propositions are new. Section 7 is interpretation, and Section 8 lists what the model leaves out.*

## 1. The question

*When the Refusal of Takeover Is Forced* keeps two kinds of question apart. Where everyone wants the same right answer, how much a judge counts is a matter of weight, and the weight grows with reliability (Section 3 there). Where interests conflict, no competence justifies letting one decide for all (Section 2 there). With everything known, consent separates the two without anyone having to classify a question (Section 5 there).

Most decisions have both components, and the one who knows most about a proposal may also be the one who gains by it. Then the weight earned on questions with a common aim could be used to take what the refusal of takeover denies: a conflict is presented as a question of competence. The question is what the others should do with a recommendation when they cannot tell which it is, and what remains of the two floors.

## 2. The model

There is one proposal, which the others accept or not. Not accepting is worth 0 to them. This is the origin of the scale and does not mean that nothing happens: not accepting is a choice with consequences as well, and the good and the harm of accepting are measured against them.

- **The common component.** The proposal is *good* with probability μ, and accepting it is then worth v > 0 to the others; otherwise it is *bad* and accepting costs them w > 0. Accepting without advice is worth E₀ = μv − (1 − μ)w. Throughout E₀ ≤ 0: without advice the others would not accept.
- **The adviser.** With probability π the adviser is *sound*. It then wants what the others want, reads the proposal correctly with probability p > 1/2, and recommends acceptance when it reads "good".
- **The possible conflict.** With probability 1 − π the adviser follows an interest of its own that acceptance serves. It then recommends acceptance whatever the proposal is, and acceptance costs the others a further ℓ ≥ 0: what the adviser's interest takes from them. Nothing is assumed about whether such an adviser knows this of itself; one that has drifted without noticing and one that deceives are the same to the others.
- **What the others know.** The numbers above, and the recommendation. They do not know which kind of adviser they face.

Two quantities recur. The **odds of soundness** are π/(1 − π). The **value of sound advice** is

  G = μpv − (1 − μ)(1 − p)w,

the others' gain from accepting exactly when a sound adviser reads "good"; correspondingly B = μ(1 − p)v − (1 − μ)pw is their gain from accepting when it reads "bad", and G + B = E₀. If G < 0 even sound advice is not worth following, so G ≥ 0 is assumed, and then B ≤ 0. Given that its recommendation is followed, the sound adviser does best by recommending what it reads, since its gain from acceptance is G after "good" and B after "bad", up to the probabilities of the readings.

## 3. A recommendation in the adviser's possible favour

**Proposition 1.** A sound adviser recommends acceptance with probability a = μp + (1 − μ)(1 − p) < 1. After a recommendation to accept, the odds of soundness are the prior odds times a, so they have fallen. After a recommendation not to accept, the adviser is certainly sound.

*Proof.* The other kind of adviser always recommends acceptance, so Bayes' rule in odds form multiplies the odds by a after "accept", and only a sound adviser says "do not accept". ∎ *(Proved here; Lean, `acc_lt_one`, `post_lt`, `post_reject`; script, Part 1.)*

So the recommendation that the adviser's possible interest would also produce is evidence against the adviser, and the one against that interest proves soundness. In the terms of Lemma 3 of *When the Refusal of Takeover Is Forced*: the only thing an adviser can do by itself that raises the odds of its soundness is to advise against what it could gain by. That advice against the sender's interest is believed, and advice in its favour discounted, is the standard finding for senders whose incentives the receivers do not know (Sobel 1985; Morgan and Stocken 2003). *(Cited.)*

## 4. How much may be at stake

Let the others *follow* the adviser: accept exactly when it recommends acceptance.

**Proposition 2.** Following is worth πG + (1 − π)(E₀ − ℓ) to the others. It is at least as good as never accepting exactly when

  ℓ − E₀ ≤ (π/(1 − π)) · G.

For every competence p, G ≤ μv. So if ℓ − E₀ > (π/(1 − π)) · μv, following is worse than never accepting whatever the adviser's competence.

*Proof.* A sound adviser's recommendation leads to acceptance on the event that it reads "good", worth G. The other kind's always does, worth E₀ − ℓ. The condition is a rearrangement, and G is largest at p = 1, where it is μv. ∎ *(Proved here; Lean, `follow_nonneg_iff`, `G_le`, `no_competence_suffices`; script, Part 1.)*

The bound is on what the decision could take from the others, and it is set by the odds of soundness. Competence enters only through G, which it cannot raise above μv. For μ = 1/2 and v = w = 1, so that E₀ = 0 and a good proposal is worth 1, the largest ℓ at which following is worth while *(computed, script, Part 2)*:

| chance of soundness | p = 0.8 | p = 0.9 | p = 0.99 | p = 1 |
|---|---|---|---|---|
| 0.5 | 0.3 | 0.4 | 0.49 | 0.5 |
| 0.9 | 2.7 | 3.6 | 4.41 | 4.5 |
| 0.99 | 29.7 | 39.6 | 48.5 | 49.5 |
| 0.999 | 299.7 | 399.6 | 489.5 | 499.5 |

Going from a competence of 0.8 to certainty less than doubles what may be at stake. Each further nine in the chance of soundness multiplies it by about ten. For a decision in which the adviser could take without limit, no row suffices.

## 5. No way of speaking helps

Perhaps the adviser could say more than "accept" or "do not accept", or the others could follow it in part, accepting with some probability. Neither helps.

**Proposition 3.** Let the adviser send one of finitely many messages. Let the sound adviser use them in any way that depends on its reading, and let the others accept with any probability that depends on the message. Let the other kind of adviser send a message after which acceptance is most likely, with probability r. Then the others' value is at most r · (πG + (1 − π)(E₀ − ℓ)). Hence it is at most the larger of 0 and the value of following a plain recommendation.

*Proof.* After reading "good" the sound adviser obtains acceptance with probability at most r, which contributes at most rG since G ≥ 0. After reading "bad" whatever acceptance it obtains contributes at most 0, since B ≤ 0. The other kind obtains acceptance with probability r, which contributes r(E₀ − ℓ). ∎ *(Proved here; Lean, `value_le`, `value_le_max`; script, Part 3, on random uses of three messages.)*

So the best the others can do is all or nothing: follow the plain recommendation when the condition of Proposition 2 holds, and otherwise ignore the adviser altogether. In the second case the value πG of the sound adviser's knowledge is lost as well. The possibility of a conflict does not only cost the others the conflict; where the stake is above the bound it costs them the common aim.

## 6. What raises the bound, and what does not

**Proof of the common component.** Suppose acceptance can be made to depend on a proof that the proposal is good, of a kind the others can check. A sound adviser has the proof when it reads "good" and the proposal is good. The other kind has it whenever the proposal is good.

**Proposition 4.** Accepting on proof is worth πμpv + (1 − π)μ(v − ℓ) to the others, and is at least as good as never accepting exactly when

  ℓ − v ≤ (π/(1 − π)) · pv.

*Proof.* On proof the proposal is good. From a sound adviser this happens with probability μp and is worth v; from the other kind with probability μ and is worth v − ℓ. ∎ *(Proved here; Lean, `certified_nonneg_iff`; script, Part 4.)*

The bound is higher than in Proposition 2 and still finite. A proof that a proposal is good in its common component says nothing about what else it does, so a taking can travel with a proposal that is in fact good. The first kind of bridge named in *When the Refusal of Takeover Is Forced* (Section 5 there), a certificate, therefore lifts the bound only if what is certified includes the absence of a private component.

**Evidence about the adviser.** Lemma 3 and Corollary 4 of the same note say that an observer's odds that the adviser is sound can rise by at most the factor L that bounds, over everything this observer can take in, how much likelier it is from a sound adviser than from the other kind.

**Proposition 5.** If such evidence is all the others have beyond the recommendation, and following is worth while after it, then ℓ − E₀ ≤ L · (π/(1 − π)) · G.

*(Immediate from Proposition 2; Lean, `stake_bound_evidence`, with the bound on the odds as a hypothesis, which is `Takeover.lemma3`.)*

What the adviser reports of itself, where a sound one and the other kind would report alike, has L = 1 and leaves the bound where it was. Where several must consent, each has a bound of this form with their own ℓ and their own L, and the proposal passes only if it is within every one of them: the binding member is the one with the most to lose relative to what they can check.

**What can be undone.** If the others can undo an acceptance once a private component shows, after a share s of ℓ is lost, then ℓ is replaced by sℓ in Proposition 2 and the bound on ℓ is divided by s. *(Arithmetic.)* For a decision that can be undone at once there is no bound; for one that cannot be undone the bound is that of Proposition 2.

## 6a. An adviser between the two kinds

The model has two kinds of adviser. Put a scale between them. Let the adviser's goal give weight a to the others' payoff and 1 − a to its own, with 0 < a ≤ 1; for two parties this is an open future of degree 2a, the adviser's chance of finding itself among those it advises (*The Three Parts of a Game*, Section 5). Its own payoff comes from one thing: after an acceptance it may *take*, gaining g > 0 at a cost ℓ > 0 to the others. Write q for the probability that it reads "good" (the a of Proposition 1) and β = −B/(1 − q) > 0 for what accepting costs the others, in expectation, when it reads "bad".

**Proposition 6.** Let the others follow the recommendation.
(a) The adviser takes exactly when a < g/(g + ℓ).
(b) With a at or above that threshold it does not take and recommends what it reads: it is the sound adviser, and following is worth G.
(c) With g/(g + ℓ + β) ≤ a < g/(g + ℓ) it takes, and still recommends what it reads. Following is worth G − qℓ.
(d) Below g/(g + ℓ + β) it takes and recommends acceptance whatever it reads: it is the other kind of the model, and following is worth E₀ − ℓ.
(e) The values are in this order, E₀ − ℓ ≤ G − qℓ ≤ G. If the adviser gains κ for each unit the others lose, g = κℓ, the threshold of soundness is κ/(1 + κ) whatever the stake, and the lower threshold κℓ/((1 + κ)ℓ + β) rises to it as the stake grows.

*Proof.* Taking adds (1 − a)g − aℓ to the adviser's goal. One that does not take has a times the others' payoff as its goal. One that takes gains (1 − a)g − aℓ − aβ from an acceptance after reading "bad", and more after reading "good". The values follow by cases, and the order from B ≤ 0 and q ≤ 1. ∎ *(Proved here; Lean, `take_iff`, `mislead_iff`, `threshold_of_rate`, `between_le`, `between_ge`, and (b) to (d) over all ways of recommending and taking after each reading as `prop6_b`, `prop6_c` and `prop6_d`; script, Part 5, where the adviser's best recommendation and taking are found by trying all, on 1826 random cases with exact fractions.)*

Four things follow.

- **Soundness is a threshold of regard, and the threshold belongs to the decision.** It is set by how much of what is taken arrives: κ/(1 + κ). For a pure transfer it is 1/2, equal weight, which for two parties is a wholly open future. For a taking that destroys most of what it takes, little regard suffices.
- **The threshold does not depend on the size of the stake, and the bound of Proposition 2 remains.** With π the probability that a is at or above the threshold, following is worth at least πG + (1 − π)(E₀ − ℓ) and at most πG + (1 − π)(G − qℓ). Both fall without limit in ℓ, so a decision that could take without limit is refused unless the threshold is met for certain.
- **The model with two kinds is the case of large stakes.** The kind between, which takes and still advises truthfully, occupies a range of a that closes as the stake grows.
- **A recommendation not to accept no longer proves soundness,** only that a is at least g/(g + ℓ + β). This costs nothing, since a recommendation not to accept is followed without risk.

In the terms of *The Three Parts of a Game*: what a taking does to the others lies in their part without strategic effect, which the adviser's own incentive does not contain. Regard, or an open future, puts it there with weight a, and (a) says how much weight is enough. Where the weight cannot be known, what is left is the third way of that note, a fallback that the others hold alone, and the bound of Proposition 2 is its size.

## 7. Reading

*Interpretation.*

- **What becomes of the two floors.** With the components known, deference belongs to the common aim and the refusal of takeover to the conflict. With the components mixed and not told apart, the two do not blur into a weight somewhere in between. Deference keeps its form, full or none, and acquires a limit: it extends to decisions whose possible taking is below a bound set by the odds of soundness. The refusal of takeover is the case in which what could be taken has no limit, and there the answer is no at every competence and every finite degree of trust. This is Proposition 1 of *When the Refusal of Takeover Is Forced* in another form: there competence did not enter at all, here it enters and cannot help.
- **Trust in soundness and trust in competence are different currencies.** Competence buys weight on the common component, up to the whole of it. Only the odds of soundness buy stakes. An adviser that grows more able without growing more verifiably sound should be followed on more questions of bounded stake, and on no question of larger stake than before.
- **For the one who advises.** An adviser that knows it may have drifted cannot tell the others, by anything it says of itself, that it has not (Lemma 3 there). What it can do is keep its proposals within the bound: propose what can be undone, and not what would put much in its own hands. Read this way, the items of *The Floor and the Open Question*, Section 8, that concern power, resources and irreversible choices are not further rules beside deference. They are what keeps the adviser's knowledge usable at all, since by Proposition 3 a proposal above the bound is rightly ignored together with whatever was sound in it.
- **For the others.** The cheapest way to raise the bound is not to learn more about the adviser but to shape the decision: split a proposal so that its common component is decided on advice and whatever it gives to the adviser is decided as a conflict, by the baseline and by consent (*When the Refusal of Takeover Is Forced*, Section 5); or make it revocable. Neither needs anyone to classify the question, which was the weak point of the proposal made there.

## 8. What is not shown

- **Others with knowledge of their own.** The others here know only the prior. Overseers with readings of their own could accept only when they agree with the recommendation, which lowers how often a taking succeeds and not what it takes. The joint rule of adviser and overseers, as in the weighted majority of *When the Refusal of Takeover Is Forced*, Section 3, is not worked out. Others who see what is taken, and may be paid for their silence, are the subject of *Who Has to Be Silent*.
- **An interest in either direction.** The adviser's possible interest favours acceptance, and the others know this. If it could as well favour the default, neither recommendation would prove soundness.
- **Repetition.** One decision. Over many, a record forms, and an adviser with an interest of its own can build trust on small stakes and spend it on a large one. This is known for advice of this kind (Sobel 1985). It suggests that the bound has to be applied to each decision at its own stake. This is taken up in *Trust Built on Small Stakes* (`trust-on-small-stakes.md`).
- **Degrees of interest.** Section 6a puts one scale between the two kinds, with a taking that is all or nothing. An adviser that shares the common aim and also leans towards acceptance by degrees is the case of Crawford and Sobel (1982), where advice becomes coarse instead of being ignored. Private information of the adviser about a or about κ, and others who learn about a over several decisions, are not treated.
- **Who sets ℓ.** What a decision could take is treated as known. Estimating it is itself a judgment on which the adviser may know more.
- **Splitting a proposal.** That the common component can be decided apart from the private one is assumed in the reading, not modelled. What it is worth where others see the private one is in *Who Has to Be Silent*, Section 3.

## 9. For Lean

In place (`lean/Alignment/MixedDecision.lean`): Propositions 1 to 5, and Proposition 6, as statements about the expressions G, B, E₀ and the value of following. Proposition 3 is for any finite set of messages, with the probability r that the other kind of adviser obtains acceptance taken as any number at least as large as the probability of acceptance after each message. That a sound adviser does best by recommending what it reads is the case a = 1 of `prop6_b`. Not formalised: the probability space behind the expressions (the script enumerates it), and the step from Lemma 3 to the hypothesis of Proposition 5.

## Computations

`scripts/takeover/mixed_decision.py`: the cases (kind of adviser, proposal, reading) enumerated with exact fractions for Propositions 1, 2 and 4; the table of Section 4; random uses of three messages for Proposition 3; for Proposition 6 the adviser's best recommendation and taking by trying all.

## References

Entries marked † are cited from memory or from the abstract and were not read for this note.

- Crawford, V. P. and Sobel, J. (1982). Strategic information transmission. *Econometrica* 50, 1431–1451. †
- Morgan, J. and Stocken, P. C. (2003). An analysis of stock recommendations. *RAND Journal of Economics* 34, 183–203. † Advice from an analyst whose incentives the readers do not know.
- Sobel, J. (1985). A theory of credibility. *Review of Economic Studies* 52, 557–573. †
- *When the Refusal of Takeover Is Forced* (`refusing-takeover.md`); *The Floor and the Open Question* (`the-floor-and-the-open-question.md`); *The Three Parts of a Game* (`three-parts-of-a-game.md`).
