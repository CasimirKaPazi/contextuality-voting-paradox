# Consent across Levels of Delegation

*Working note for key question K2 of the roadmap. Majority decisions do not compose across levels of delegation, and the lotteries that do are classified, with the random ballot as the only neutral one (draft* Representative Consistency with Lotteries*). This note asks the same of agreement by consent: if groups decide by unanimity among themselves and their results then count as their members' votes, is the result that of unanimity in the whole? The answer has three parts, for three ways of saying what a group passes on. For votes on alternatives, unanimity with a fixed default composes, and it is the only rule that does and treats the other alternatives alike; a lottery as default composes only when the rule is one of the consistent lottery rules, so for the random ballot. For consent proper, where a participant accepts more than one outcome, it composes when a group passes on what all its members accept, and fails, always on the side of losing an agreement, when the group passes on a decision. With utilities and the random ballot as fallback, which is CORE's one-shot variant, the endowment composes and the surpluses do not: a group that settles among its members first moves what outsiders hold, and it can push an outsider below the endowment exactly under the condition already known for the sequential variant. Propositions 1 to 6 are proved here and are elementary; they are checked on small cases by `scripts/core/consent_levels.py` and in Lean (`lean/Consent/ConsentLevels.lean`, `lean/Consent/ConsentFloors.lean`). Sections 5a to 5c add Propositions 7 to 9, on groups that settle early, the second stage as the sequential variant, and delegation by passing a seat; of these Lean has the inequalities named at each (`ConsentLevels.lean`, `lean/Alignment/PassedWeight.lean`), and Section 8 says what is by hand. Section 6 is interpretation.*

## 1. The question

The constructive half of the overall argument rests on two things: a proportional share that nobody can be pushed below, and improvement above it by consent. Assemblies of the whole are rare. Decisions pass through districts, councils and delegations, and a guarantee that held only for an assembly of the whole would be of little use. For the share the matter is settled: the random ballot gives the same lottery directly and through any hierarchy of groups, provided a group counts by its size, and it is the only neutral rule with this property (*Representative Consistency with Lotteries*, Theorem 1 and Corollary 2). For majorities it is settled the other way. What is not settled is consent.

The setting is Chambers' (2008). The voters are divided into groups. Every group decides; every member is then treated as having voted for the result of the group; and the rule is applied again. A rule is *representatively consistent* if for every division this gives what the rule gives directly. Consistency for all divisions gives consistency for every hierarchy of groups within groups.

"Deciding by unanimity" can mean three things, according to what a participant brings and what a group passes on.

- *A vote.* Each participant names one alternative, and a group that is not unanimous gets a default (Section 2).
- *An acceptance set.* Each participant accepts some alternatives beside the default, and a group can agree on whatever all its members accept (Section 3).
- *A utility.* Each participant values every outcome and lottery, the default is the random ballot over the members' ideals, and a group can agree on any lottery that each member finds at least as good. This is CORE's one-shot variant (Sections 4 and 5).

## 2. Votes for alternatives

Let X be a finite set of alternatives with at least two elements and d one of them. A profile is a finite non-empty family of votes, one alternative for each voter. **Unanimity with default d** is the rule U_d that returns x if all voters vote x, and d otherwise.

**Proposition 1.**

1. U_d is representatively consistent, with groups counted by their size and with groups counted once each.
2. Let X have at least three alternatives. A deterministic anonymous rule that is unanimous, representatively consistent (groups counted by size) and unchanged by every renaming of the alternatives other than d is U_d.
3. For two alternatives the deterministic anonymous unanimous consistent rules are the two unanimity rules, one for each default.

*Proof.* 1. If all voters vote x, every group returns x, and so does the second stage. Otherwise either some group is not unanimous and returns d, or all groups are unanimous and two of them differ. In the second case the profile of the second stage is not unanimous. In the first it contains a vote for d, so it is not unanimous or it is unanimous for d. In every case the result is d. Sizes play no role.

2. Let f be such a rule, write x + y for the profile of two voters who vote x and y, and so on, and let Y be the set of alternatives other than d.

*Two different alternatives of Y.* Let z = f(x + y). Exchanging x and y leaves the profile as it is, so z is neither x nor y. Suppose z is in Y. Exchanging y and z gives f(x + z) = y. In the profile x + y + z, the group of x and y returns z and the result is z by unanimity; the group of x and z returns y and the result is y. This contradicts consistency. So f(x + y) = d.

*One alternative of Y and d.* Let v = f(x + d) and suppose v ≠ d. If v ≠ x, put y = v; otherwise let y be any alternative of Y other than x. In the profile x + y + d the group of x and y returns d, and the result is d by unanimity. The group of x and d returns v. If v = y, the result is y by unanimity, a contradiction. If v = x, the second stage has the profile 2x + y. Now f(2x + y) = f(x + 2d), with x and y as a group; f(x + 2d) = f(2x + d), with x and one d as a group; and f(2x + d) = x, with x and d as a group and unanimity. So the result is x, again a contradiction. Hence f(x + d) = d.

*Profiles with votes for x and for d only.* With i votes for x and at least one for d, take one voter of each kind as a group and every other voter alone. The pair returns d, so the result is that of the profile with one vote for x fewer. After i steps the profile is unanimous for d.

*All profiles.* A profile that is not unanimous and has votes for only one alternative of Y is of the kind just treated. Otherwise it has two voters for different alternatives x, y of Y. Take these two as one group and all others as a second group, with result r. The pair returns d, so the second stage has two votes for d and the rest for r, and its result is d: by unanimity if r = d, and by the previous step otherwise.

3. With X = {x, d} the result of x + d is x or d, and the step for profiles with two alternatives applies with the roles as given by that result. ∎

*(Proved here. Checked by an exhaustive search over the rules on all profiles of up to five voters for two and three alternatives and up to four voters for four alternatives: exactly one rule in 2 and two in 3; `scripts/core/consent_levels.py`, part 1. Checked in Lean, `lean/Consent/ConsentLevels.lean`: item 1 as `unan_cons` and `unan_onceCons`, item 2 as `prop1`, item 3 as `prop1_two`. The proof there uses groupings into two groups throughout: for profiles with votes for x and for d only, the pair and the rest as a second group, by induction on the number of votes for x. So consistency for divisions into two groups is all that item 2 needs, and of the renamings only the exchanges of two alternatives other than d; the third alternative is needed only in the step for one alternative of Y and d.)*

*Relation to Chambers (2008).* His Theorem 1 says that the deterministic rules with unanimity, anonymity and representative consistency are the meets of a semilattice on the alternatives. U_d is the meet of the semilattice in which d lies below every other alternative and no two others are comparable. Item 2 says that this is the only semilattice whose order does not distinguish among the alternatives other than d; the proof above does not use his theorem. His own illustration is of this kind: a jury with the verdicts guilty and innocent and a third result, the hung jury, which stands whenever the jurors are not unanimous or one of them abstains. That is U_d for three alternatives, with the hung jury as d. No such rule treats all alternatives alike, which is his remark that the rules violate neutrality. Mori (2026), for the aggregation of rankings, finds the same rule for two alternatives as the only one with representative consistency, weak Pareto, anonymity and neutrality: the common preference if all agree, indifference otherwise. That U_d is also consistent with groups counted once agrees with Bervoets and Merlin (2012), who find the unanimity rules for two candidates in that setting. *(Cited.)*

So unanimity with a fixed default passes through any hierarchy unchanged, and it is the one deterministic rule that does so while singling out nothing but the default. In this it is the opposite of majority: it responds to no number of votes at all.

**A lottery as default.** Let a rule return x on a profile unanimous for x and a lottery on every other profile.

**Proposition 2.**

1. If the default lottery gives positive probability only to alternatives that received a vote, the rule is consistent exactly when it belongs to the family of *Representative Consistency with Lotteries*, Theorem 1: a chain of priorities on top of a geometric rule. With the random ballot as default the rule is the random ballot and is consistent, also for dependent draws; it is the only such rule that is neutral.
2. If the default is one fixed lottery λ over X, drawn anew in every group that is not unanimous, the rule is consistent only if λ is a point mass, that is, only if the default is a fixed alternative.

*Proof.* 1. Such a rule satisfies the support condition of that theorem, and the theorem classifies the rules with it; neutrality and dependent draws are its Corollary 2 and Theorem 3. 2. Let x and y be different alternatives and take two votes for x and one for y. Directly the lottery is λ. With one voter for x alone and the other two as a group, the group returns x with probability λ(x), and the result is then x by unanimity; otherwise the second stage is not unanimous and its lottery is λ. So x has probability λ(x) + (1 − λ(x)) λ(x), which equals λ(x) only if λ(x) is zero or one. ∎

*(Item 1 cited from the draft, where it is checked in Lean. Item 2 proved here; checked exactly on all partitions of up to four voters for four choices of λ, same script, part 2; checked in Lean as `lotDefault_point`, which uses that λ adds up to one and not that it is non-negative.)*

If the lottery λ is drawn once for the whole hierarchy, before any group decides, the rule is U_d with a default d drawn at random and is consistent draw by draw. The proposition concerns a default that is drawn where it is needed. Then the default has to be a consistent rule itself: a uniform lottery over the alternatives, or over the alternatives that received votes, does not pass through a hierarchy, and the random ballot does.

## 3. Acceptance sets

A vote for one alternative is a poor model of consent. Someone who consents accepts several outcomes, namely all that they find better than the default, and an agreement is the search for one that everybody accepts.

Let Y be a finite set of alternatives and d a default outside Y. Every participant i has an **acceptance set** A_i, a subset of Y. A group S **can agree** on the alternatives of A_S, the intersection of the A_i over its members; if A_S is empty the group gets d. What a group passes on can be one of two things.

- Its **mandate**: the set A_S. At the next level the groups are treated as participants with these sets.
- A **decision**: one alternative c(A_S) of A_S, by a fixed choice function c, or d if A_S is empty. At the next level a group accepts its decision and nothing else, and the result is the common decision if all groups decided alike, and d otherwise.

**Proposition 3.**

1. With mandates, the set on which the groups can agree at the second stage is A_V, the set on which the whole can agree, for every division into groups.
2. With decisions, a result other than d that is reached in two stages is accepted by every participant.
3. With decisions and at least two alternatives in Y, for every choice function there are a profile and a division for which the two-stage result is d although the whole can agree.

*Proof.* 1. An intersection of intersections is the intersection of all the sets. 2. The result is the decision of every group and so lies in every A_S, hence in every A_i. 3. Let x = c({x, y}). One participant accepts x and y, another only y, and each is a group alone. Their decisions are x and y, the second stage is not unanimous, and the whole could have agreed on y. ∎

*(Proved here; checked for two and three alternatives on all profiles of up to four voters, and for all choice functions, same script, part 3. Checked in Lean as `mandates`, `decisions_sound` and `decisions_lose`.)*

Item 1 is Chambers' Example 2, the rule that returns the alternatives voted for by all, read for acceptance: the subsets of Y form a semilattice under intersection, a participant's vote is a set, and the result is the meet. *(Cited.)* Items 2 and 3 are the comparison with a group that decides. Item 3 is what the vote model of Section 2 hides. A group that has settled on one outcome has thrown away what else its members would have accepted, and a delegate who is bound to that outcome cannot find the agreement that exists. The loss goes one way only: delegation by decisions never produces a result that someone has not accepted.

So consent composes across levels when what passes upward is the room for agreement and not its use.

## 4. Utilities, with the random ballot as default

Let V be a set of n participants and 𝒜 a set of outcomes. Each participant i has a utility u_i on 𝒜, extended to lotteries by expectation, and an ideal a_i, an outcome that maximises u_i. For a group S, E_S is the **random ballot** of S, the uniform lottery over the ideals of its members, and e_i(S) = u_i(E_S) is the **endowment** of i at S, as in the CORE paper. In the paper's one-shot variant a group either agrees on a lottery or falls back on E_S.

**Two levels.** Let V be divided into groups G_1, …, G_D of sizes n_1, …, n_D.

- *First stage.* Every group G adopts a lottery L_G; a group that reaches no agreement has L_G = E_G.
- *Second stage.* The fallback is F = Σ_G (n_G / n) L_G: a participant is drawn uniformly from V and the result of that participant's group is enacted. This is the random ballot over the groups' results with every group counted by its size. The whole adopts a lottery M, with M = F if there is no agreement. An agreement at this stage needs the acceptance of every group, and a group accepts what all its members accept, as with the mandates of Section 3.

For a behaviour of the groups, write s(G) = u(L_G) − u(E_G) for the **surplus** of G over its own fallback, as a vector of values to all n participants, and s(top) = u(M) − u(F).

**Proposition 4 (holdings).** For every participant i,

  u_i(M) = e_i(V) + Σ_G (n_G / n) s_i(G) + s_i(top).

*Proof.* E_V = Σ_G (n_G / n) E_G, since drawing a participant uniformly from V is drawing a group with probability proportional to its size and then a member uniformly. Hence u_i(F) = e_i(V) + Σ_G (n_G / n) s_i(G), and u_i(M) = u_i(F) + s_i(top). ∎

*(Proved here; checked on 200 random instances, same script, part 4. Checked in Lean as `holdings_two`, with the first step of the proof as `avg_groups` and the first consequence below as `fallback_unsettled`; the statements there are about the values under one utility.)*

The first step of the proof is the representative consistency of the random ballot. The identity is the two-level counterpart of the decomposition of holdings in CORE's sequential variant (*CORE and the Formal Results*, Section 3a), where the groups are all subsets and the weight of a group of size k is 1/C(n, k). Its consequences:

- **If no group settles at the first stage,** F = E_V, and since a group accepts what all its members accept, the whole can agree at the second stage on exactly the lotteries that every participant finds at least as good as E_V. The two-level procedure is then the one-shot variant on V: the same fallback, the same possible agreements, the same holdings e(V) + s(V). This is Section 3, item 1, with utilities.
- **Counting by size is needed.** With groups counted once each the fallback of the second stage is the average of the L_G, which for groups of unequal size is not E_V even when nobody settles: with groups of two and one participant and three different ideals it gives the ideals the weights 1/4, 1/4 and 1/2. This is Proposition 5 of the draft in the present setting.
- **A group that settles moves what outsiders hold.** A member who accepts only what is worth the group's fallback has s_i(G) ≥ 0 for the own group. For the other groups s_i(G) has either sign, and it enters i's holding with the weight n_G / n.

**Proposition 5 (floors).** In the two-level procedure:

1. *Against any behaviour of the others.* Every participant can secure that their own ideal is enacted with probability at least 1/n, and any m participants who share an ideal, however they are spread over the groups, that it is enacted with probability at least m/n. In value, a participant i in group G can secure

  (n_G / n) e_i(G) + (1/n) Σ_j u_i(a_j) + (n − n_G − k) w_i / n,

  where the sum is over the k other participants who form groups alone and w_i is the value to i of i's worst outcome; and no more.

2. *Against individually rational others.* Call the behaviour of a group individually rational if its agreement gives every member at least what its fallback would, given what follows. Write δ(S, j) ≥ 0 for the largest loss, relative to E_S, that a lottery which every member of S weakly prefers to E_S can cause j (the harm at one step of *CORE and the Formal Results*, Section 3b). The most that i can secure against individually rational others is

  e_i(V) − Σ_{G ∌ i} (n_G / n) δ(G, i).

3. *When the floor is the endowment.* Every participant can secure the endowment e_i(V) against individually rational others, under every division into groups, exactly when no group can harm an outsider at one step. This is the condition under which the same holds in CORE's sequential variant (*CORE and the Formal Results*, Section 3b, theorem on the criterion).

4. *A division drawn at random.* Let n be a multiple of s. Averaged over all divisions into groups of size s, the shortfall in 2 is Σ δ(S, i) / C(n, s), the sum over the groups S of size s without i. This is the bound of one layer of groups in the sequential variant (item 3 of the same theorem).

*Proof.* 1. Let i accept nothing, in the group and at the second stage. Then L_G = E_G for i's group, M = F, and F gives a_i at least the probability (n_G / n)(1/n_G). For participants who share an ideal and all refuse, the groups with m_G of them fall back, and the ideal has probability at least Σ_G (n_G / n)(m_G / n_G) = m/n. The value: a group of one enacts its member's ideal, and a larger group without i may adopt any lottery, also i's worst outcome; the others can refuse wherever i is present, so i cannot secure more.

2. As in 1, i's refusal fixes L_G = E_G for the own group and M = F, and the others can bring this about by refusing as well, which is individually rational. What follows a group's agreement is then F, in which the group's result enters with a fixed weight. So the behaviour of a group G without i is individually rational exactly when every member weakly prefers L_G to E_G, and the least value of u_i(L_G) over these lotteries is e_i(G) − δ(G, i). The groups choose separately.

3. If no group can harm an outsider, every δ vanishes. Conversely, if δ(S, j) > 0, take the division into S and groups of one; a group of one harms nobody, so j's floor is e_j(V) − (|S| / n) δ(S, j).

4. In a division drawn uniformly, every group other than i's own is a uniformly drawn set of size s without i, and there are n/s − 1 of them, each with weight s/n. So the mean shortfall is ((n − s)/n) times the mean of δ(S, i) over the C(n − 1, s) sets of size s without i, and C(n − 1, s) / C(n, s) = (n − s)/n. ∎

*(Proved here. Item 2 compared with one linear program over all groups on 150 random instances, in 34 of which the floor is below the endowment; item 4 computed over all divisions for (n, s) = (6, 2), (6, 3) and (8, 4); same script, part 4. Checked in Lean: the chances of item 1 as `coalition_floor`; item 2 as `floor_ge` and `floor_eq`, with the losses δ of the groups as given numbers; item 3 as `endowment_kept` and `harm_below`. With lotteries over finitely many outcomes, in `lean/Consent/ConsentFloors.lean`: the value in item 1 as `floor_any`, item 2 with δ as the largest loss, which is attained, as `floor_rational`, and item 3 with the division into one group and single participants as `endowment_iff`. That i can secure no more in item 1, whatever i accepts, as `no_more`; for item 2 it is checked against i's refusal. A group of one has no loss there, since it enacts its member's ideal. Item 4 as `floor_average`, from a count over the divisions into labelled groups (`avg_divisions`).)*

By item 3 the results on harm at one step carry over as they stand. With outcomes on a line and losses proportional to distance no group can harm an outsider (theorem for one dimension), so every division into groups leaves every participant the endowment against rational others. With squared distance a group can harm exactly the outsiders whose peak lies outside the convex hull of its members' peaks; with distance in any dimension a group of two harms nobody; with strictly concave loss on a line no group has anything to agree on. *(Cited from* CORE and the Formal Results*, Section 3b. Computed for six participants in three groups of two on a line: no shortfall in 360 cases with distance, a shortfall in 292 of 360 with squared distance, of at most 0.044 of the range; same script.)*

Item 1 should be compared with the one-shot variant in the whole, where a participant can secure the endowment against any behaviour (CORE paper, Theorem 4), and with the sequential variant, where the paper's floor is t_i/n + ē_i/n + (n − 2) w_i/n. Delegation lies between the two. The participant keeps the endowment of the own group for the own group's share, and for the rest depends on what the other groups do among themselves.

## 5. Further levels, and what is passed on

**More levels.** Let the groups be nested in a tree, with single participants as leaves and V as root. Every node N adopts a lottery L_N, its fallback being Σ_C (|C| / |N|) L_C over its children C, and its surplus s(N) is taken over that fallback.

**Proposition 6.** For every participant i, the value of the root's lottery is e_i(V) + Σ_N (|N| / n) s_i(N), the sum over the nodes with more than one participant.

*Proof.* By induction over the tree, u_i(L_N) = e_i(N) + Σ_{N′ ⊆ N} (|N′| / |N|) s_i(N′): the fallback of N is the mixture of its children's lotteries by size, the same mixture of the children's random ballots is E_N, and the weights multiply. ∎ *(Proved here; checked in Lean as `Tree.holdings`, for any values on the nodes of a tree and with the sum over all inner nodes. A node with a single child is its child as a set of participants; if it is given a result of its own, it has a surplus as well.)*

With three or more levels the floor against rational others is no longer the sum of Proposition 5, item 2. The fallback of a group then contains what its subgroups have agreed on, so what a group may rationally adopt depends on the levels below it, as in the sequential variant, where the floor is a linear program (*CORE and the Formal Results*, Section 3b). One direction is immediate: if no group can harm an outsider at one step, the lemma of that section applies at every node, and everyone holds at least the endowment at every level. *(The lemma is used as stated there, with the children's lotteries in place of the stages of the removal process; this is not written out.)*

**The sequential variant inside a group.** Propositions 4 and 6 use only the value of each group's result. If a group runs CORE's sequential variant among its members, its surplus over E_G is, by the decomposition of Section 3a of *CORE and the Formal Results*, the sum of the surpluses of its subgroups S, each with weight 1/C(n_G, |S|). So for two levels

  holdings = e(V) + Σ_G (n_G / n) Σ_{S ⊆ G} s(S) / C(n_G, |S|) + s(top),

against e(V) + Σ_{S ⊆ V} s(S) / C(n, |S|) for the sequential variant in the whole. The first term is the same. The surpluses are counted over different groups with different weights: under delegation only the subgroups of the given groups can settle, and they are reached more often.

**A delegate who decides for themselves.** The groups above pass on a mandate. If instead one member of each group is drawn and takes a seat with their own preferences, this is a stratified sample. A participant is then the last one left with probability (1/n_G) times the chance of the group's seat, so the benchmark of the CORE paper (Proposition 5 there) is kept exactly when a seat's chance is proportional to the size of its group, in particular for groups of equal size. Everything else is as in the paper's Section 13.1: those not drawn stand where removed participants stand. *(The first statement proved here in one line; the rest cited.)*

## 5a. Groups that settle before the wider agreement

Does a group gain by settling among its members before the whole agrees? Call what a participant *holds* the value of the fallback F of the second stage: it is what the participant has if the whole does not agree, and the least that any agreement of the whole gives.

**Proposition 7.**
1. *Settling raises what the members hold.* If a group adopts a lottery that all its members weakly prefer to its random ballot, every member holds at least as much as if the group had waited, whatever the other groups do: by Proposition 4 the difference is (n_G / n) s_i(G) ≥ 0.
2. *No agreement of the whole is lost for good.* Whatever the groups have adopted, some lottery that every participant weakly prefers to F is Pareto optimal. Settling moves the point from which the whole bargains and leaves in place what the whole can reach.
3. *All groups settling can leave everyone below the endowment.* Four participants in two groups of two; one's own ideal is worth 1 and the others' ideals 0; each group has a compromise worth 4/5 to its two members and −1/2 to the other two. A member holds 1/4 if both groups wait, 2/5 if the own group alone settles, 0 if the other alone does, and 3/20 if both do. In what they hold the groups are in a prisoner's dilemma.
4. *When this cannot happen.* If no group can harm an outsider at one step, all groups settling leaves every participant at least the endowment e_i(V). So the criterion of Proposition 5, item 3, decides here too.

*Proof.* 1 and 4 are read off Proposition 4. 2: the lotteries that all weakly prefer to F form a closed bounded set that contains F, and one that maximises the sum of the utilities over it is Pareto optimal. 3 by computing the four fallbacks. ∎ *(Proved here; Lean, `lean/Consent/SettlingEarly.lean`, with lotteries: item 1 as `settle_one` and `settle_raises`, item 2 as `pareto_above`, the example as `example_holdings`, item 4 as `no_harm`; `scripts/core/settling_early.py`, with the example in exact fractions, item 1 on 300 random instances, and outcomes on a line: with loss equal to distance nobody is below the endowment in 400 cases, with squared distance somebody is in 133 and everybody in 1, by at most 0.035 of the squared range.)*

So a group gains by settling early in the one sense that does not depend on how the whole bargains: its members hold more. What they end with depends on which agreement the whole then chooses, and this note leaves that open. In the example, once both groups have settled, the random ballot of the whole is still accepted by all and has the largest total, so the whole can undo the loss; but the most a single participant can end with has risen from 1/4 to 11/20, because everyone else now holds less. Settling early does not destroy value if the whole agrees. It lowers what everyone holds while that agreement is outstanding, and widens what the agreement has to decide.

This is the dilemma of this project's other notes one level up: the groups are the players, to settle is to defect, and the gain from waiting lies in what the others' choices do to a group, not in what its own choice does. A hierarchy in which groups pass on mandates and do not settle (Section 4, first consequence of Proposition 4) is the profile in which both cooperate. It is not at rest unless no group can harm an outsider, or the whole agrees soon enough that holdings do not matter.

## 5b. The second stage as the sequential variant

In Section 4 the whole either agrees or falls back at once. Let the second stage instead be CORE's sequential variant among the groups. Every group G has adopted a lottery L_G and holds a seat for each member. A call removes one seat, drawn uniformly among those left; a group without seats is out of the deliberation, and its members keep their stake. When only one group has seats left, its lottery is enacted. At a state k, the numbers k_G of seats left, the groups present may agree on a lottery, and a group accepts what all its members accept. The last seat is a uniformly drawn one, so if nobody agrees the result is the fallback F of Section 4.

For a behaviour of the groups, write s(k) for the surplus of the state k over its call, as in *CORE and the Formal Results*, Section 3a.

**Proposition 8.**
1. *Holdings.* For every participant i, the value at the start is

  e_i(V) + Σ_G (n_G / n) s_i(G) + Σ_k P(k) s_i(k),  P(k) = Π_G C(n_G, k_G) / C(n, |k|),

  the last sum over the states with two or more groups present. P(k) is the probability that the removals pass through k. With an agreement only at the start this is Proposition 4, and with groups of one it is the decomposition of holdings of CORE's sequential variant.
2. *Being represented.* With m seats left, a participant's group is without a seat with probability C(n − n_G, m) / C(n, m). In the sequential variant of the whole a participant has been removed by then with probability (n − m)/n, which is larger for every group of two or more.
3. *On a line, nothing depends on the hierarchy.* Let the outcomes be points on a line with loss proportional to distance and every peak an outcome. Whatever the groups adopt at the first stage and at the later states, as long as every agreement is one its members weakly prefer to their fallback, an agreement at the start that is efficient gives every participant the value of the mean of all peaks. This is what the one-shot variant and the sequential variant of the whole give (*CORE and the Formal Results*, Section 3d).

*Proof.* 1. Unfold the value at a state into its surplus and its call, and the call into the states one seat fewer, down to the states with one group present. A state k is passed with the probability that a uniformly drawn set of |k| seats has k_G seats of each group. The states with one group present contribute the lottery of the group of the last seat, which is F, and F is the first two terms by Proposition 4. 2. The probability that m uniformly drawn seats avoid a group of n_G. 3. By induction the call at every state is a lottery inside the interval of the peaks of the members of the groups present, with mean the mean of the groups' means weighted by their seats: a group's lottery has the mean of its members' peaks by the proposition cited, and removing a seat uniformly averages the weighted means to the weighted mean. The argument of that proposition then applies at every state. At the start the weighted mean is the mean of all peaks and everyone is a member. ∎

*(Proved here. Lean, `seats_decomposition`, for item 1 in the form with sets of seats: the value at the start is the groups' results mixed by their shares plus the surpluses of the sets of seats of two or more, each divided by the number of sets of its size; with the count that turns this into P(k), the statement as it stands is `holdings_states` in `lean/Consent/SeatCount.lean`, and item 2 is `absent` and `absent_lt` there. Item 3 is in `lean/Consent/LineSeats.lean`: `step` for the members at the edges, `state_mean` for every state, `start_efficient`. Computed, `scripts/core/seats_sequential.py`: item 1 on 60 random instances with random agreements, item 3 on 40.)*

So delegation with seats is CORE's sequential variant with fewer stages at which a participant has no voice: a participant is heard as long as any seat of the group is left. For a group of 3 among 9, with 4 seats left the group is absent with probability 0.12, against 0.56 for a single participant. What is given up is inside the group, where a member is bound to what the group has adopted.

For the question of Section 5a, what a group ends with after settling early: on a line with loss proportional to distance, the same as without. In general the sequential variant fixes the fallbacks and not which agreements are reached at the states, so the question remains one of selection, as it is in the CORE paper for the variant of the whole. Whether settling still raises what the members hold, now the value of a call at the start, is not shown: the surpluses of the later states depend on what the group has adopted.

## 5c. Passing a seat: what is kept and what drifts

In the CORE paper's Section 13.2 a participant may pass the seat to a person of their choice, who serves or passes it on. The paper notes that this cannot concentrate weight and may change the composition of the body. Both can be given a measure.

Let a seat start with a uniformly drawn member and end with a final holder; write π for the distribution of the final holder and u for the uniform one. Members hold views, a view being an ideal; ν is the distribution of views among the members and ν′ among the final holders. Call D = ½ Σ |ν′ − ν|, the total variation distance, the **drift**.

**Proposition 9.**
1. *What is kept.* Every seat enters the fallback with the weight 1/n, whoever holds it. A participant's endowment under the body with passed seats is the value of ν′ in place of ν.
2. *The drift is the largest change of an endowment.* For every participant the endowment changes by at most D times the range of their utilities, and for some utilities with values 0 and 1 it changes by exactly D.
3. *It is bounded by how often seats are passed.* D is at most the probability that a seat ends with a holder of another view than its first, hence at most the probability that it is passed at all. If every holder serves with probability a, D ≤ 1 − a. If all pass to one member the distance between holders and members is (1 − a)(1 − 1/n).
4. *When there is none.* If every holder serves with the same probability a < 1 and otherwise passes by a rule P (Proposition 6 of *When the Refusal of Takeover Is Forced*), the final holders are distributed as the members exactly when every member is passed, in total, as much as one member passes: the columns of P add up to one. And whatever P is, if seats are passed only to holders of the same view, ν′ = ν.

*Proof.* 1. The fallback draws a seat uniformly and enacts its holder's ideal. 2. The change is Σ (ν′ − ν)(b) u_i(b) over the views b; the bound is the standard one for total variation, attained by the utility that is 1 on the views with ν′ > ν. 3. The views of first and final holder are two draws that differ only if the seat was passed across views. For the example, π = a u + (1 − a) δ. 4. π = a u + (1 − a) π P, so π = u exactly when u P = u. Passing within a view does not change the view of the holder. ∎

*(Proved here. Lean, in `lean/Alignment/PassedWeight.lean`: the bound of item 2 as `shift_le` and that it is attained as `shift_attained`; the first bounds of item 3 as `drift_le_passed`, and the bound 1 − a as `drift_le`, for final holders distributed as a times the first holders plus 1 − a times any lottery; the first statement of item 4 as `no_drift_iff`, for 0 < a < 1. Computed, `scripts/takeover/seat_drift.py`, on 300 random rules; with thirty members and seats passed in proportion to the square of a standing from 1 to 30, the distance between holders and members is 0.04, 0.19 and 0.34 for a = 0.9, 0.5 and 0.1, and the top tenth holds 0.12, 0.18 and 0.25 of the seats.)*

So the drift is a quantity on the scale on which the paper's Proposition 4 bounds a single pass: one pass moves an endowment by at most the range divided by the number of seats, and all passes together by at most the range times D. Three things keep it small or zero: holders who mostly serve, passing among the like-minded, and trust that is spread evenly, each member receiving as much as one passes. What makes it large is the opposite of the last: many passing to few, across views. Item 3 uses nothing about the rule of passing and holds under the paper's rules for chains as well; item 4 is for the walk without memory, which those rules flatten (*When the Refusal of Takeover Is Forced*, Section 6).

The drift does not build up from one body to the next: each new sample starts from a uniform draw. Within one body over time, with seats taken back, it is not modelled here. *(The first is immediate; the remark on revocation states a gap.)*

## 6. Reading

*(Interpretation.)*

The question was whether consent above a proportional share composes across levels, or whether the constructive half of the argument holds only for assemblies of the whole. It composes, under two conditions that can be stated exactly, and with one loss that is the same as inside a single assembly.

- *What composes without condition is the share.* The fallback of a hierarchy in which nobody settles is the random ballot of the whole, whatever the hierarchy.
- *First condition: a group counts by its size.* A council in which every district has one voice changes the shares, and no lottery repairs that.
- *Second condition: what passes upward is a mandate.* A group has to carry upward what its members accept, and its fallback, not an outcome it has settled on. A delegate bound to a decision loses agreements that exist; a delegate who carries the group's consent finds exactly the agreements of the whole. A unanimity rule with a fixed default is the case in which the two coincide, because a vote for one alternative is its own mandate.
- *The loss.* When groups do settle among themselves before the wider agreement, they capture a surplus, and what it is worth to those outside enters their holdings with the group's share as weight. This is the effect of the CORE paper's Section 7, with the given groups in place of the groups left by removals, and the same criterion decides whether anyone can be pushed below the share. The floor that holds in every case is the paper's: a chance of 1/n for one's own ideal, and m/n for m who share one.

The difference to majority is in kind. A majority of majorities can be a minority of the whole, so that the division into groups decides the result. Under consent with mandates the division decides nothing. Under consent with groups that settle, it decides which groups can agree without a given participant, and that is bounded by what a single group can do to an outsider.

## 7. What is not shown

- What a group ends with after settling early. Section 5a answers the question for what its members hold. What they end with depends on the rule by which the whole chooses among the agreements open to it, and no such rule is fixed here.
- For the second stage as the sequential variant (Section 5b): the floor against rational others, which as in the variant of the whole is a linear program over the states; and whether settling early raises the value of a call at the start.
- The floor against rational others for three or more levels, beyond the one direction stated in Section 5.
- For delegation by passing a seat (Section 5c): who is compatible with whom after a removal once the composition has drifted, which the CORE paper names as the way drift shifts value in the sequential variant; revocation; the sale of seats.
- The lottery rules without the support condition in general (open problem 1 of *Representative Consistency with Lotteries*). Proposition 2, item 2, is one case of it.

## 8. For Lean

Propositions 1 to 6, the inequalities of Proposition 7 (with lotteries in `lean/Consent/SettlingEarly.lean`), and item 1 of Proposition 8 in the form with sets of seats, are checked in `lean/Consent/ConsentLevels.lean` (with the numbers of seats, and item 2, in `lean/Consent/SeatCount.lean`, and item 3 in `lean/Consent/LineSeats.lean`; the bounds of Proposition 9, that the first is attained, and when there is no drift in `lean/Alignment/PassedWeight.lean`), on the profiles and two-stage procedure of `lean/Consistency/RepConsistency.lean` and the averages of `lean/Consent/CoreDraw.lean`. Proposition 2, item 1, is Theorem 1 of the draft. In Proposition 5 the losses δ are given numbers there; Proposition 5 with lotteries and the losses as minima is in `lean/Consent/ConsentFloors.lean`. That accepting does not help a participant is checked there for item 1; for item 2 the "no more" is checked against the refusal only.

## Computations

`scripts/core/consent_levels.py`: part 1, unanimity with a default under every partition of up to six voters, and the exhaustive search behind Proposition 1; part 2, lotteries as default, exactly; part 3, mandates and decisions for all choice functions; part 4, the identity of Proposition 4, the floor of Proposition 5 against a linear program, the average over divisions, the line with distance and squared distance, and groups counted once. `scripts/core/settling_early.py`: Proposition 7. `scripts/core/seats_sequential.py`: Proposition 8. `scripts/takeover/seat_drift.py`: Proposition 9.

## References

- Bervoets, S. and Merlin, V. (2012). Gerrymander-proof representative democracies. *International Journal of Game Theory* 41, 473–488.
- Chambers, C. P. (2008). Consistent representative democracy. *Games and Economic Behavior* 62, 348–363.
- Mori, J. (2026). The impossibility of a gerrymander-proof representative democracy. arXiv:2607.05660.
- *CORE and the Formal Results* (`notes/consent/core-connection.md`); *Representative Consistency with Lotteries* (`papers/drafts/`); the CORE paper (`papers/CORE.md`).
