# Outline of a Follow-up to the CORE Paper

*Working note for thread G of the roadmap. The CORE paper (`papers/CORE.md`) stays a standalone introduction to the method. The working note* CORE and the Formal Results *(`notes/consent/core-connection.md`) collects what has been found since, section by section, as it was found. This note proposes how that material would be arranged as a paper, records which parts are settled and which are not, and lists what is still missing before drafting. It is a plan, not a draft: no claim is made here that is not in the working note.*

## 1. What the follow-up would say

One sentence: CORE's fallback is the hidden variable of random dictatorship made physical, and everything CORE adds is negotiation over how much of that draw to reveal before acting.

The paper would develop this in three movements.
- **The draw.** The fallback is singled out from strategy and from aggregation. The draw is a martingale, from which the paper's fair-call results follow. What participants hold is the endowment plus what groups capture along the way.
- **Safety.** On a line with losses proportional to distance no one can be harmed, and the agreement is the mean of the ideals. Beyond the line, the agreements that harm no one with concave utilities are exactly the poolings of the call, and the mean is the least risky of them. Attitudes to risk decide who can agree with whom.
- **The protocol.** With a uniformly drawn proposer the call is a game solved backwards, one Raiffa step per group. Proposals can sit inside the call, worked out by nested proposer groups. Private attitudes cost nothing, private ideals bring the barrier back, and the remaining design choice is between protecting each member and protecting the group against obstruction.

## 2. Proposed structure

Section numbers in brackets refer to *CORE and the Formal Results*.

1. **Introduction.** CORE in brief, and the three movements above. The theorem that on a line only the random ballot is strategy-proof and harmless at every profile is announced together with its positive counterpart: behind a veil over the others' ideals, the median is strategy-proof and accepted by every type under a uniform prior.
2. **The fallback** [2]. Random ballot from strategy-proofness (Gibbard, Hylland) and from full independence with unanimity and anonymity (*Four Levels*, Theorems 5 and 5′). The negative result: consistency and participation for joint draws do not single it out, since every scoring rule satisfies them.
3. **The draw** [3, 3a].
   - The martingale proposition, with the paper's fair-call results, the caller in the draw and sortition as corollaries.
   - The decomposition of holdings into the endowment plus the weighted surpluses of the groups. Every shortfall comes from groups formed without a participant.
4. **What rational groups can do to others** [3b, 3c].
   - The rational floor as a linear program between the paper's floor and the endowment.
   - The theorem for one dimension with losses proportional to distance.
   - The criterion: the floor is the endowment for everyone exactly when no single group, facing its own random ballot, can harm an outsider. Squared distance (the convex hull) and distance (pairs are harmless) as examples.
   - Strictly concave loss: nothing to agree on.
   - Mixed curvature: the members at the edges decide.
5. **Safe agreements** [3d, 3e, 3f].
   - On a line with linear loss every efficient agreement has the mean of the ideals as its value.
   - Beyond the line: the mean rule, the reflection of the ideals through the mean, and safety by Jensen's inequality.
   - The safe class as the poolings of the call (Strassen), with the mean as its least risky member. The outcome as the expected ideal of the eventual dictator given partial information about the draw.
   - The five bargaining rules against this class (computed).
6. **The call as a game** [3g, 3i].
   - Random recognition and one Raiffa step per group.
   - Proposals inside the call, with nested proposer groups and the proposition on what the protocol keeps.
   - The value of an exclusion as the only entry for harm. The trade-off between a kept veto and robustness against a stubborn member, with the floor veto when floors can be checked.
7. **Information** [3h].
   - Cautious proposers and the mean when only attitudes are private.
   - With private ideals: the average voting rule and its equilibrium, and the theorem that on a line the random ballot is the only strategy-proof rule that harms no one.
   - Before the others' ideals are known: rank rules, and the median as a strategy-proof agreement that every type accepts under a uniform prior and that types in the tails refuse under a prior concentrated in the middle.
8. **Threats and lies** [3h, and *A Tight Form without a Rational Diagonal*, Section 5a]. What a false position can do: a threat against a lie that is believed, the 1/n share of the fallback against the whole of it under a common veto, the ranges of acceptable agreements on a line, and declarations that bind. One sentence of related work on threat-resistant bargaining.
9. **CORE and the impossibility theorems** [4]. The dichotomy of *Walls and Strategy*, the floor that can be computed from inside, and the limit of what the theorems say about open deliberation.
10. **Open questions** [6].

Appendix: the computations, with scripts and the settings of every table.

## 3. Scope decisions (proposed)

- **Kept out of the follow-up.** The reading of bargaining in terms of fixed points and cycles [5] and the contextuality framing of Section 2 of the working note stay in the repository's other notes. The follow-up would point to them in one paragraph. Its readers are likely to come from mechanism design and bargaining, for whom the obstruction language is a detour.
- **Interpretation kept short and marked.** The reading of the veil as the unrevealed draw, the advice to put averages on the table, and the separation of ideals from attitudes in deliberation appear as remarks, not as results.
- **Proposer groups.** *Decided:* the size of the proposer group is a design choice, not an open problem. The follow-up presents size one, the random proposer with one Raiffa step per group, and remarks that larger proposer groups change the computed gains only in the third or fourth digit and harm no one through their internal exclusions (Section 3i of the working note).
- **The sequential variant.** The follow-up would present the paper's sequential variant as it is. The one-shot, veto-kept and floor-veto variants would be treated as variants, with the trade-off stated, without choosing among them. Choosing is a design decision for the CORE method, not a result.

## 4. Status of the material

**Settled (proved, or computed with an exact method):**
- the martingale and the decomposition of holdings (both also checked in Lean);
- the rational floor as a linear program;
- the theorem for one dimension (also checked in Lean) and the proposition on concave loss (also checked in Lean; the proposition on concave and linear members is by hand);
- the criterion for the floor to equal the endowment, by linear programming duality, with the bound of a single layer of groups (also checked in Lean, for groups of two or more members), and the two propositions on squared distance and on pairs under distance (the second by Ptolemy's inequality, also checked in Lean);
- the mean of the peaks on a line (also checked in Lean, for the members; corrected for participants outside a group whose peak lies between the members' peaks next to its mean);
- the mean rule beyond the line (also checked in Lean);
- safe agreements as poolings (also checked in Lean, part 3 for finitely supported lotteries);
- the call game with complete information (each stage and its individual rationality also checked in Lean);
- cautious proposers with private attitudes (also checked in Lean);
- the median behind a veil (Section 3h): proved for a uniform prior and any odd number of members; other priors by simulation;
- what a false position can do (Section 3h): the share of the fallback, the ranges on a line and declarations that bind are proved; the comparison of a threat with a believed lie under a drawn proposer is computed, one-shot variant only;
- the line theorem with private ideals, by a direct proof (`lean/Consent/CoreLine.lean`), with the shorter proof from the characterisation of Ehlers, Peters and Storcken by fixed probabilistic ballots as a remark (Theorem 4.1 and Proposition 5.2 of their paper, checked against the original), and with exact grid computations as an independent check;
- the properties of proposals inside the call, and the veto-kept induction (the induction also checked in Lean).

**Settled with a caveat:**
- *The criterion of mixed curvature* [3c] is proved for two and three members and for the construction. Beyond that it is computed.

**Computed only, on small instances (three to eight participants, few instances at the larger sizes):**
- every comparison of rules and variants: how often outsiders are harmed, the gains, and the cost of a stubborn member;
- for six to eight participants [3i, larger groups]: no harm in the line and plane families at any size; with unstructured utilities the share harmed under sequential exclusion grows to about a third; the kept and floor vetoes match the sequential gains in the spatial families, while with unstructured utilities they fell behind at six and seven participants.

Beyond eight participants, nothing has been computed, and larger groups are not pursued further: the comparisons are illustrations, not a basis for asymptotic claims.

**Not yet placed in the structure:**
- *Agreement and Width* (`notes/consent/agreement-and-width.md`): utilities that are concave only within a width. Proved: the Nash product from zero is deterministic annealing and a safe agreement, with an exact condition for when it is the mean alone. Computed on a few instances, one-shot variant only: with the endowment as floor the group splits earlier, the mean moves, and a smaller stated width pays up to a threshold. It would belong with safe agreements (5) and with information (7), where it qualifies the statement that private attitudes cost nothing, which is for concave utilities.

**Open:**
- a closed form of the rational floor where it falls below the endowment (when it does is settled by the criterion);
- the call game with private ideals, where one member proposes an outcome (a benchmark is the agreement on the median, Section 3h);
- how deliberation can make stated positions credible;
- a rule that protects excluded members and is robust against a stubborn member when floors cannot be checked.

## 5. Before drafting

1. *Done:* the characterisation of Ehlers, Peters and Storcken used in Section 3h is checked against their paper (Theorem 4.1, formula (12), Proposition 5.2), and the proof through it is written in their terms; it is now a remark after the direct proof.
2. *Done up to eight participants:* the comparisons of Sections 3d and 3i, with a single proposer, for six to eight participants. The harm in unstructured utilities grows with the group, and the spatial families stay free of harm. Not pursued beyond that.
3. *Done:* the martingale and the fair call, the decomposition of holdings, the veto-kept induction and the mean rule's safety are checked in Lean (`lean/Consent/CoreDraw.lean`), all from one induction on the size of the stage. So are the theorem for one dimension, the interval and the mean of individually rational outcomes on a line and the value of efficient ones to the members, and the first two parts of the proposition on safe agreements. The call game as one tree, with Markov strategies, is checked in `lean/Consent/CallGame.lean`: a subgame-perfect equilibrium in undominated votes exists, every one is one Raiffa step, and the values are unique when best acceptable lotteries give every participant the same value. Checked since then: the proposition on concave loss (`CoreConcave.lean`), part 3 of safe agreements with Strassen's theorem for finitely supported lotteries (`CoreStrassen.lean`, `Strassen.lean`), the proposition on squared distance (`CoreSquared.lean`), the criterion for the floor (`CoreCriterion.lean`), cautious proposers (`CoreCautious.lean`) and the median behind a veil from the closed form of the expected distances (`CoreVeil.lean`). What is still by hand is listed in `lean/roadmap.md`.
4. *Decided:* the notation. The CORE paper's symbols stay (V, n, 𝒜, u_i, a*_i, t_i, e_i, f_i, o_i, w_i). The working note's additions stay (h for the holding, s for the surplus, D for the eventual dictator, R(S) for the outcome law from a group, E_S for the random ballot over S), with two changes to be made when drafting starts: the value of a call is written C_i as in the paper, and the rational floor g_i, so that the chain reads f_i ≤ g_i ≤ e_i. Until then the working note and the Lean comments keep c and G.
5. *Decided:* the follow-up is a standalone paper, not a second part. Working title: *The Draw Behind Consensus: Random Ballot as a Fallback, Safe Agreements and the Call as a Game*. CORE is introduced in one section; the paper is not split.
6. *Decided:* of the open questions, how stated positions can be made credible is taken first, before the call game with private ideals.
