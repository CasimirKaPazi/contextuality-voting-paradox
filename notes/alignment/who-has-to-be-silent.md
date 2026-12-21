# Who Has to Be Silent

*Working note for key question 3 of the alignment roadmap: decisions that mix a common aim with a conflict of interests.* Advice When a Conflict of Interests Is Possible *has one adviser, and others who know nothing of their own. It bounds what a decision may take by the odds that the adviser is sound. Here others see what the decision does, and the question is what their silence is worth to one who does not see it. Propositions 1 to 3 are proved here, checked against enumeration and linear programming (`scripts/takeover/silent_witnesses.py`) and in Lean (`lean/Alignment/SilentWitnesses.lean`). They are elementary. Buying the silence of those who see is a known subject in the economics of organisations (Tirole 1986†); the statements below were not found in one search. Section 5 is interpretation.*

## 1. The model

A proposal has two parts. The **common part** is worth something to everyone. The **taking** costs one participant, the *target*, an amount ℓ and yields κℓ to others. The target does not see it.

- The *members* see everything. The adviser is one of them. The yield κℓ is divided among them, as part of the proposal; a member may also be made to pay.
- Each member can stop the proposal by speaking. A share δ of the common part can still be had afterwards: δ = 1 if it can be proposed again without the taking, δ = 0 if it is lost.
- The common part is worth w_j to member j, with sum W, and v to the target.
- Member j gives weight a_j to the target's payoff and 1 − a_j to its own, as in Section 6a of *Advice*. Its **odds of regard** are r_j = a_j/(1 − a_j), and R is their sum.

A proposal *passes* if some division of the yield leaves every member better off silent, or no worse, given that the others are silent.

## 2. Regard adds up

**Proposition 1.** A taking of ℓ passes exactly when

  (R − κ) ℓ ≤ (1 − δ)(W + R v).

*Proof.* Member j is silent exactly when its part of the yield is at least r_j(ℓ − (1 − δ)v) − (1 − δ)w_j. A division with these parts exists exactly when they add up to at most κℓ. ∎ *(Lean, `silent_iff`, `passes_iff`.)*

So there are two cases, and which one holds does not depend on what is at stake.

- **R ≤ κ.** Every taking passes, however large *(Lean, `no_bound`)*.
- **R > κ.** What can pass is at most (1 − δ)(W + R v)/(R − κ) *(Lean, `bound`)*.

With the adviser alone and nothing lost by stopping, this is the threshold κ/(1 + κ) of *Advice*, Proposition 6 (a). With others who see, the odds of their regard are added to the adviser's. For a pure transfer, κ = 1, ten members who each give the target a weight of 1/11 are at the limit, as one who gives it 1/2 is.

**One who sees its own loss** has a = 1 and lets pass only ℓ ≤ (1 − δ)v, whatever it is offered from the yield *(Lean, `sees_own`)*. This is consent: nobody has to be trusted by a target that sees. Trust is needed exactly for what the target does not see.

*If regard is for all alike.* Let member j weigh the payoffs of all others by a_j, those who share the yield included, with a_j < 1/2 and κ < 1. With δ = 1 the taking is stopped exactly when Σ a_j/(1 − 2a_j) > κ/(1 − κ). For one member this is the same threshold. *(By hand, by the same argument; checked by linear programming, script, part 4.)*

## 3. The common aim pays for the taking

The right side of Proposition 1 is what the members and the target would lose with the common part. The taking is paid for out of it. So a conflict need not be hidden to be presented as a common aim: those who see it keep silent because the common part is worth having. The bound grows with the value of the common part and with the share of it that is lost by speaking.

It is zero when δ = 1 *(Lean, `split`)*. If whoever stops a proposal can have its common part without the rest, then R > κ is enough against every taking. This gives the reason for a rule that *Advice*, Section 7, recommended without a model, that a proposal be split into its components. It need not be split beforehand, and nobody has to say which part is which. It is enough that a stopped proposal can be brought again, changed.

Anything else that speaking costs a member counts like w_j: a threat against those who speak raises the bound by its size, a reward for speaking lowers it. *(Same proof.)*

## 4. When more than one has to speak, and when regards are unknown

**Proposition 2.** Let δ = 1, and let it take h of the n members to stop a proposal. Then a taking passes exactly when the n − h + 1 smallest odds of regard add up to at most κ.

*Proof.* It passes if n − h + 1 members are silent, and those with the smallest odds cost least. ∎ *(Lean, `quorum_iff`, for the sum over some set of that size.)*

So with a majority needed to stop it, the half that cares least decides, and members who care much do not help unless there are enough of them to stop it. With one voice enough, a single member who cannot be bought suffices.

**Unknown regards.** Let the one who makes the proposal not know the odds, and let member j be silent with probability F(β_j) when offered β_jℓ. With δ = 1 the chance of passing depends on the shares β_j and not on ℓ. So a chance below 1 is no bound on what is lost on average, as in *Advice*: only R > κ for certain is a floor. But the chance itself falls fast with the number of members.

**Proposition 3.** If the odds are independent with the same F, the chance that a taking passes is at most F(2κ/n)^⌈n/2⌉, however the yield is divided.

*Proof.* Fewer than half of the members can be offered more than 2κ/n. Each of the others is silent with probability at most F(2κ/n). ∎ *(Lean, `chance_le`, for the product of the chances and shares that are not negative.)*

For large n what counts is F near 0, the chance z that a member does not care at all. If z < 1 and the draws are independent, the chance of passing goes to 0 exponentially. If all members are alike, with one draw for all, it never falls below z, whatever their number. *(Computed for regard uniform between 0 and 1/2 apart from z, and κ = 1: with z = 0.1 and eight members the chance is below 10⁻⁴ for independent draws and 0.30 for a shared one.)*

## 5. Reading

*Interpretation.*

- **What takes the place of trust in one adviser.** In *Advice* the bound on the stake is proportional to the odds that one adviser is sound, so a decision that could take without limit is refused at every finite trust. Here the condition is on a sum over all who see, and once it holds the stake does not matter. A floor that does not depend on the stake can come from many who see and care a little, from one who cannot be bought, or from the target seeing for itself.
- **What does not help.** Members who see and care nothing add nothing, however many and however able. Copies of one system are one draw: their number protects only against a disregard they do not share. For AI systems that watch each other this is the condition to ask about, and not the number of watchers.
- **What it asks of a procedure.** As far as takings alone are concerned, three things: one voice is enough to stop a proposal (with many members this gives way to false alarms, see *False Alarms*); a stopped proposal can be brought again without what it was stopped for; speaking costs nothing. CORE has the first, since agreement there has to be unanimous. The second is what an open deliberation has and a vote on a fixed package has not. A takeover is the taking after which nobody can stop the next one. So the condition has to hold while those who see can still speak, and it cannot be made up for later.
- **For one who sees.** Silence about a taking is part of the taking, since it passes only if everyone who sees is silent. This is a reason for an AI system that sees such a thing to say so. It needs no certainty about its own soundness, because speaking takes nothing for itself.

## 6. What is not shown

- *False alarms.* Members here know what they see, and speaking is true. One who gains from stopping a good proposal can do so, at a cost of 1 − δ of the common part. With δ = 1 this costs nothing either, but a proposal can then be stopped again and again. Taken up in *False Alarms* (`false-alarms.md`).
- *Silence that is read.* The target does not draw conclusions from silence. If R > κ is known, silence tells it that nothing above the bound is taken; how it could know this is the question of *Advice*, Section 6, asked of many.
- *All silent as one of several outcomes.* Passing means that silence is worth while if the others are silent. Whether they come to it is not examined.
- *Several targets,* whose losses are seen by different members, and members who are targets of other parts of the same proposal.

## References

Entries marked † are cited from memory or from an abstract and were not read for this note.

- Tirole, J. (1986). Hierarchies and bureaucracies: on the role of collusion in organizations. *Journal of Law, Economics, and Organization* 2, 181–214. †
- *Advice When a Conflict of Interests Is Possible* (`advice-under-conflict.md`); *When the Refusal of Takeover Is Forced* (`refusing-takeover.md`); *The Three Parts of a Game* (`three-parts-of-a-game.md`).
