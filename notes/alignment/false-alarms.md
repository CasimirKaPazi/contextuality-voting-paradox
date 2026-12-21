# False Alarms

*Working note for key question 3 of the alignment roadmap, the counterpart of* Who Has to Be Silent. *There, members who see that a proposal takes something from one who does not see it can stop it, and one voice against the taking is best. But a voice can also stop a proposal that takes nothing. Here both errors are weighed. Propositions 1 to 3 are proved here, checked by enumeration, linear programming and iteration (`scripts/takeover/false_alarms.py`), and in Lean (`lean/Alignment/FalseAlarms.lean`). The proofs are elementary. Proposition 3 is a case of known results on bargaining in which all must agree (Britz, Herings and Predtetchinski 2010†), with a taking added. For Proposition 1, one search found no statement of it. Section 5 is interpretation.*

## 1. A false alarm is a taking

As in *Who Has to Be Silent*, n members see a proposal, and r_j = a_j/(1 − a_j) ≥ 0 are the odds of member j's regard for those outside. It takes h members to stop a proposal.

- **A taking** costs a target ℓ, which the target does not see, and yields κℓ. It passes if n + 1 − h members are silent.
- **A false alarm** stops a proposal that takes nothing. This costs those who would have had its benefit an amount c, and yields κ′c to whoever gains from things staying as they are. It succeeds if h members speak.

Either yield can be divided among the members who are needed. One who blocks for its own gain is the case in which one member keeps all of it. What members lose themselves by going along is left out; it would raise the price of either error.

A member weighs the two alike: it goes along when its part is at least r_j times what others lose. So a false alarm succeeds exactly when the h smallest odds add up to at most κ′ *(Lean, `alarm_iff`)*, as a taking passes exactly when the n + 1 − h smallest add up to at most κ *(Proposition 2 there)*.

## 2. The two errors share the same regard

Let m(x) be the least number of members whose odds are certain to add up to more than x, whichever members they are; n + 1 if there is none.

**Proposition 1.** Both errors are barred, at every stake, exactly when

  m(κ′) ≤ h ≤ n + 1 − m(κ).

So some h bars both if and only if m(κ) + m(κ′) ≤ n + 1.

*Proof.* The odds are not negative, so if k members can be won, any smaller number can. A taking is barred when n + 1 − h ≥ m(κ), a false alarm when h ≥ m(κ′). ∎ *(Lean, `barred_iff`.)*

- **One voice** (h = 1) is the best protection against takings. It bars false alarms only if every single member has odds above κ′. One member who gains and does not care is enough to block.
- **Equal odds r.** Both can be barred only if (n + 1) r > κ + κ′. The regard of the members has to outweigh both yields together, and h divides it between the two errors.
- **Those who care nothing** have to be fewer than half *(Lean, `most_care`)*. If they are, and all others have odds above κ and κ′, a simple majority bars both errors. If they are half or more, no h does.

The last point has the form of the known majority conditions for reliable agreement among parts of which some are faulty. The difference is that a fault here has a price: whether a member can be won depends on its odds and on the part of the yield it is offered.

## 3. Many members whose regard is not known

Let member j go along with chance at most F(β_j) if offered the part β_j for each unit that others lose, independently of the others. F(0) = z is the chance that a member does not care at all.

**Proposition 2.** If k members are needed, the chance that enough are won is at most exp(−2nt²), where

  t = k/n − F(ε) − κ/(εn), for any ε > 0 with t ≥ 0,

however the yield is divided.

*Proof.* At most κ/ε members can be offered more than ε. The others go along with chance at most F(ε), so the expected number won is at most nF(ε) + κ/ε. The rest is Hoeffding's inequality. ∎ *(Lean, `chance_le`, with the independence as an assumption on the members' answers.)*

If F is continuous from the right at 0, bribes do not matter in the limit: a fixed yield spread over many is too little for each. What counts is z for silence and the corresponding chance y that a member speaks against a good proposal for nothing. If the number needed to stop is a share θ of the members with

  y < θ < 1 − z,

**both errors vanish exponentially.** Such a share exists exactly when y + z < 1. With one voice only the first error vanishes: a good proposal is let pass with chance at most (1 − y)ⁿ.

*Computed,* for z = y = 0.2, other regards uniform between 0 and 1/2, κ = κ′ = 1, the yield offered in equal parts to the best number of members. Each entry gives the chance that a taking passes, then the chance that a good proposal is stopped.

| n | one voice | a third | half |
|---|---|---|---|
| 5 | 0.022 / 1.0 | 0.15 / 0.77 | 0.44 / 0.44 |
| 15 | 10⁻⁸ / 1.0 | 0.0007 / 0.48 | 0.05 / 0.05 |
| 45 | 5·10⁻²⁹ / 1.0 | 10⁻¹⁰ / 0.09 | 0.00005 / 0.00005 |
| 135 | 10⁻⁹¹ / 1.0 | 10⁻³⁰ / 0.0007 | 7·10⁻¹⁴ / 7·10⁻¹⁴ |

For few members no number is good against both. And all of this rests on independence: if the members are copies, with one draw for all, either error has at least the chance z, y of that draw, for every n and every h.

## 4. One voice, and what stands if nothing is agreed

One voice stops, and a stopped proposal can be brought again, changed. How much does the power to stop give to one who uses it for itself? This depends on what a stop leads to.

*The game.* Members divide an amount S, and a proposal may add a taking of ℓ ≤ L from one outside, with yield κℓ. In each round a member drawn with chances q_j proposes, and any member can stop the proposal. After a stop the talk ends with chance 1 − δ > 0, and then a **fallback** stands, worth f_j to member j. Otherwise a new proposer is drawn. All values are known and can be paid for in the same unit; member j counts r_jℓ against a taking; R is the sum of the r_j. Play is the same in every round. Let F be the sum of the f_j, and

  T = S + max(κ − R, 0) · L,

the most a proposal can be worth to the members together.

**Proposition 3.** If F < T, the first proposal passes, and member j's value is

  f_j + q_j (T − F).

If R > κ, no proposal takes anything.

*Proof.* Let c_j be the worth of a stop to j. A proposal stands if it gives every j at least c_j. The sum of the c_j is below T: otherwise all values together would be at most that sum, hence at most F, and so would the sum itself. So the proposer gives the others exactly c_j, keeps the rest, and chooses the ℓ that makes the total T. With c_j = (1 − δ)f_j + δV_j this gives (1 − δ)V_j = (1 − δ)f_j + q_j(1 − δ)(T − F). ∎ *(Lean, `value_iff`, `value_of_regard`, `value_of_disregard`, `no_taking`. If F > T the fallback stands: computed.)*

- **Stopping again and again gains nothing by itself.** The chance δ that talk goes on drops out. A member who only stops and never proposes gets the fallback and no more.
- **What a blocker holds is the fallback.** If nothing agreed means that things stay as they are, one who does well out of things as they are gets all of that paid for, on top of its share of the rest. If nothing agreed leads to a draw among the participants' own ideals, f_j is the worth of that draw to j, and how j stands now does not enter.
- **Regard works as before.** With R > κ nothing is taken, now even if speaking may cost the common part (δ < 1). The bound of *Who Has to Be Silent*, Section 3, was for a proposal that is given. Members who can pay each other have no reason to propose a taking that costs them, in regard, more than it yields.

*Without the assumptions.* If the f_j are private, blocking for gain is no longer paid off exactly, and agreement can fail although it would be worth while. With many members and the consent of all required, the chance of agreement can go to zero although everyone knows that agreeing is efficient (Mailath and Postlewaite 1990†). This is the same failure as that of one voice in Section 3. If members cannot pay each other, one who prefers the fallback to every proposal blocks for good; the fallback then stands, and that is all the blocker gets.

## 5. Reading

*Interpretation.*

- **One voice is not always best.** *Who Has to Be Silent* asked for one voice to be enough. That is right where false alarms are cheap: few members, known interests, and a fallback that favours nobody. With many members of unknown regard one voice stops everything, and a share between the two chances is better. It still needs members who do not fail alike, and more than half who care.
- **The fallback decides what a veto is worth.** CORE gives one voice to everyone and does not keep things as they are when no agreement is reached: it draws. By Proposition 3 this is what keeps one voice from being a privilege. The proposition is about a simpler game than CORE, with payments and an unchanged group after each stop. What a stubborn member can do in CORE itself is in *CORE and the Formal Results*, Section 3i: it can prevent the gains of agreement, but not keep things as they are.
- **The two errors are not alike when one cannot be undone.** A good proposal that was stopped can be brought again. A takeover that has passed cannot be stopped later. For such decisions h belongs at the low end of the range in Proposition 1, and the price is more false alarms.
- **Showing and stopping can be separated.** A member who can show what a proposal takes, by evidence that cannot be made up, need not have the power to stop it. The target, once it sees, refuses for itself. Takings that the target would refuse then pass under the same condition as with one voice, and one who has nothing to show stops nothing. So where there is evidence, everyone should be able to speak to those affected, and those affected should be able to refuse. A number h is needed only for claims that the target cannot check.
- **For AI systems that watch.** A watcher that raises too many alarms is not only a nuisance. It uses up the room that Proposition 1 leaves, since h has to rise to stay above false alarms and then fewer have to be silent for a taking. An alarm that shows what it is about does not have this cost.

## 6. What is not shown

- *Members who are wrong.* The chance y stands for any reason to speak against a good proposal, error included. A member who sees only signs of a taking and chooses when to speak is not modelled.
- *What an alarm tells.* Members decide by themselves; nobody learns from how many others have spoken.
- *Both errors in one proposal,* where a real taking is used as the reason for a block that serves something else.
- *Trust over time:* whether alarms that proved false should count against later ones. This belongs to the open part of key question 3 on a series of decisions.

## References

Entries marked † are cited from an abstract or summary and were not read for this note.

- Britz, V., Herings, P. J.-J., and Predtetchinski, A. (2010). Non-cooperative support for the asymmetric Nash bargaining solution. *Journal of Economic Theory* 145. †
- Mailath, G. J., and Postlewaite, A. (1990). Asymmetric information bargaining problems with many agents. *Review of Economic Studies* 57, 351–367. †
- *Who Has to Be Silent* (`who-has-to-be-silent.md`); *Advice When a Conflict of Interests Is Possible* (`advice-under-conflict.md`); *CORE and the Formal Results* (`../consent/core-connection.md`).
