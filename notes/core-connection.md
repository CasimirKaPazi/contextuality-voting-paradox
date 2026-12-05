# CORE and the Formal Results

*Working note for thread G of the roadmap. It places the CORE mechanism (Consensus Or Random Exclusion; `papers/CORE.md`) against the results of* Four Levels of Obstruction in Social Choice, Walls and Strategy *and* Consistency as an Extension Problem. *Four connections are stated: a further characterisation of CORE's fallback, from aggregation, with the limit of what electorate conditions say about it; a reading of the draw as the hidden variable of random dictatorship together with an exact decomposition of what participants hold in the sequential variant and the floor against rational groups; the exact place of CORE relative to Gibbard's theorems; and a reading of its bargaining in terms of fixed points. Proved statements, computed checks and interpretation are marked. The note ends with the material it would contribute to a follow-up to the CORE paper.*

## 1. CORE in brief

The participants deliberate toward a unanimously accepted proposal, possibly a lottery. At any time any participant may call for a removal: one participant present, drawn uniformly and possibly the caller, leaves the deliberation but keeps their stake in the outcome. If removals run to the end, the last participant enacts their ideal. The fallback is therefore random dictatorship over the participants, and the value of this lottery to participant i at a set S is i's *endowment* e_i(S), the average of i's utilities for the ideals of the members of S. In the *one-shot* variant a stalled deliberation goes straight to the lottery. In the *sequential* variant, which the paper recommends for all but small groups, smaller groups may agree along the way.

## 2. The fallback from three directions

CORE's paper justifies the fallback by Gibbard's (1977) characterisation, extended by Gibbard (1978), Hylland (1980) and Dutta, Peters and Sen: a strategy-proof rule that chooses an option everyone ranks first is a random dictatorship. The results of this repository give one further characterisation, from aggregation, and examine the fallback from a third side, electorates, where the conditions turn out not to single it out.

**From aggregation.** By Theorems 5 and 5′ of *Four Levels*, for any number of alternatives and voters, every lottery over rankings that satisfies unanimity and full probabilistic independence of irrelevant alternatives (the joint lottery on any set of pairs depends only on the voters' comparisons on those pairs) is a mixture of dictatorships. If it is also anonymous, all weights are equal, so it is uniform random dictatorship (*Four Levels*, Division). Its winner, the top of the drawn voter's ranking, is CORE's fallback. So uniform random ballot is the winner distribution of the only anonymous lottery over rankings that respects unanimity and independence in this joint sense.

Strategy-proofness and independence are different conditions, and the two characterisations are parallel rather than one. On the strategy side, weakening the condition from dominant strategies leaves Gibbard's mixtures of unilateral and duple rules. On the aggregation side, weakening full to pairwise independence leaves rules with subadditive power such as the coin rule (Barberà and Sonnenschein), and the gap between the two is signalling, not contextuality. McLennan (1980) connected additivity of power with strategy-proofness, and is the closest precedent for treating the two together.

**From electorates.** Random ballot is affine in the vote shares. It therefore satisfies consistency read for joint draws of winners (*Consistency as an Extension Problem*, Section 3b) and participation read for joint draws, which is SD-participation: an added voter raises the probability of each initial segment of their own ranking. Both are checked on random profiles (`scripts/core/core_checks.py`, part 2). A fallback that elects every Condorcet winner can have neither (*Four Levels*, Theorem 4; Brandt, Geist and Peters). In the scenario of *Consistency as an Extension Problem*, Section 3c, with joins and one-voter extensions as contexts, random ballot is a global section once the Condorcet principle is dropped.

**The electorate conditions do not single out the fallback.** Every scoring rule with uniform tie-breaking satisfies them as well, and plurality and Borda also satisfy unanimity on first choices (checked on random profiles, `scripts/core/core_checks.py`, part 2). For consistency the reason is short. Let W_p be the set of candidates with the highest score at p. If a candidate wins at both p and q, the winners at p + q are exactly the candidates that win at both, since a score at p + q can reach the sum of the two maxima only for them. So L(p + q)(a) = 1/|W_p ∩ W_q|, which is at least 1/|W_p| + 1/|W_q| − 1; and if a does not win at both, the right-hand side is at most zero. Both conditions are linear in the lotteries for fixed profiles, so mixtures of these rules satisfy them too. The electorate side therefore leaves a convex family that runs from random ballot, which counts first choices in proportion, to plurality, which gives everything to the largest count, and further to rules that use the whole ranking. What separates random ballot within it is proportionality, each first choice getting at least its share, which is CORE's coalition floor and forces random ballot at once, or strategy-proofness, or independence over rankings (the first two columns of the table).

| | strategy | aggregation | electorates |
|---|---|---|---|
| condition | strategy-proofness, unanimity | full independence, unanimity | consistency and participation for joint draws |
| result | random dictatorship (Gibbard 1977; Hylland) | mixtures of dictatorships (*Four Levels*, Theorems 5, 5′) | satisfied by random ballot, and also by every scoring rule; impossible with the Condorcet principle |
| with anonymity | uniform random dictatorship | uniform random dictatorship | |

**What CORE does with the dropped condition.** The fallback ignores the pairwise structure, which is how it escapes the level-1 obstructions. CORE reintroduces that structure only through unanimous improvement on the fallback, which is not a rule applied to a profile. A Condorcet winner can be agreed on under CORE only if everyone prefers it to the lottery, and then only as one of the options the bargaining may settle on; that it is a Condorcet winner plays no role. A Condorcet winner that some participant finds worse than the lottery cannot be enacted with certainty. Maximal lotteries, the other distinguished lottery (*Consistency as an Extension Problem*, Section 4), make the opposite choice: they keep the Condorcet principle and are consistent and participatory only for lotteries compared as wholes. *(The comparison is a reading of the cited and computed facts.)*

## 3. The draw is the hidden variable

In *Four Levels*, random dictatorship is non-contextual with one hidden variable, the identity of the dictator, and becomes strongly contextual once the voters' permutations are divided out: its hidden variable is the symmetry break. CORE makes this variable physical. Let D be the participant who would be left if removals ran to the end.

**Proposition (martingale).** Under uniform removals, given the current set S of participants, D is uniformly distributed on S. Hence

  e_i(S) = E[ u_i(a*_D) | the removals so far ],

and the endowments e_i(S_0), e_i(S_1), … along any sequence of calls form a martingale.

*Proof.* By induction on |S|: the removed participant is uniform on S, and given who was removed, by the induction hypothesis D is uniform on the rest; so each member of S is D with probability 1/|S|. The second statement is the definition of e_i(S) as the average over S. A conditional expectation of a fixed random variable along an increasing flow of information is a martingale. ∎

The fair-call results of the CORE paper follow at once. Theorem 1 (a call leaves the expected endowment unchanged) is the martingale property for one step. Corollary 1.1 (any sequence of calls, decided in any way on what has happened) is optional stopping for a stopping time bounded by n − 1. Corollary 1.3 (the caller must stand in the draw) is the observation that exemption destroys the uniformity of D: the removals then carry information about who called, not only about D. In the extreme case of a participant who always calls and is exempt, D is that participant with certainty (computed for five participants, `scripts/core/core_checks.py`, part 1). Proposition 5 (sortition preserves the benchmark) is the same statement for a uniform sample S: drawing S and then D uniformly within S leaves D uniform on everyone.

The proposition gives the veil of the CORE paper (Section 11) an exact form. Before an agreement, every participant faces the same unrevealed variable D. The one-shot variant reveals it all at once. The sequential variant reveals it by elimination, one non-dictator at a time, and lets those who remain renegotiate with what they have learned. That is why, in the sequential variant, holdings and benchmark come apart (Section 7 of the paper): the benchmark is the expected value of the ideal of D, a martingale whatever anyone does, while holdings depend on the agreements that smaller groups reach once they know that D is among them. The martingale is about the draw, not about what is enacted. *(Proposition proved here, and checked in Lean: `last_uniform` and `fair_call` in `lean/CoreDraw.lean`. The reading of the veil is interpretation.)*

## 3a. Holdings: the endowment plus surpluses

The martingale gives the benchmark. What participants actually hold in the sequential variant differs from it, and the difference has an exact form that does not depend on any theory of which agreements groups reach.

Fix any behaviour of the groups: each group S of two or more participants, if the process reaches it, either agrees on some lottery or calls. Let h(S) be the vector of values, to all n participants, of the process from S on, and c(S) the value of a call at S, the average of h(S ∖ {j}) over the members j of S. Call s(S) = h(S) − c(S) the *surplus* of S over its own call; it is zero if S calls.

**Proposition (decomposition of holdings).** For every participant i,

  h_i(V) = e_i(V) + Σ_{S ⊆ V, |S| ≥ 2} s_i(S) / C(n, |S|),

where C(n, k) is the binomial coefficient.

*Proof.* Unfold h(V) = s(V) + c(V) and c(S) = average of h(S ∖ {j}) down to single participants, where h({j}) is the value of j's ideal. Each group S of size k is reached in this unfolding with the probability that uniform removals from V pass through S, which is 1/C(n, k), since the set left after n − k removals is a uniformly random set of size k. The single participants contribute the value of the ideal of D, whose expectation is e_i(V). ∎

In the language of probability this is the Doob decomposition of the holdings with respect to the martingale of Section 3: the endowment is the martingale part, and the surpluses captured along the way are the rest. It is an identity, and holds whatever the groups do (checked on random instances, `scripts/core/core_checks.py`, part 3, and checked in Lean as `holdings_decomposition` in `lean/CoreDraw.lean`, for any values on the stages that agree with the ideals at single participants).

Its consequences:

- **One-shot variant.** Smaller groups never act, so h(V) = e(V) + s(V). A participant who accepts only agreements worth at least a call keeps the endowment, which is Theorem 4 of the CORE paper.
- **Where the shifts come from.** If every participant accepts only agreements worth at least a call, then s_i(S) ≥ 0 for every group S containing i, and

  h_i(V) ≥ e_i(V) + Σ_{S ∌ i} s_i(S) / C(n, |S|).

  Every shortfall below the endowment comes from groups that formed without i, through the surplus they captured over their own call, as seen by i. The weights of the groups of size k that do not contain i add up to (n − k)/n, the probability that i has been removed by the time k participants are left. *(Both checked in Lean: `holdings_ge_outside` and `outside_weight` in `lean/CoreDraw.lean`.)*
- **The examples of Section 7 of the CORE paper.** In the first, the pair of participants 2 and 3 agrees on D, with surplus (−105, 4, 4) over the pair's call; the other pairs reach no agreement. The decomposition gives the value of a call at the full group as (6.67, 3.33, 3.33) + (−105, 4, 4)/3 = (−28.33, 4.67, 4.67), the paper's table. In the second example the same term is positive for participant 1.
- **The endowment is one possible holding.** The lottery a call would lead to is always acceptable, weakly, to every member of a group. If every group adopts exactly that, all surpluses vanish and everyone holds their endowment. The value shifts of the sequential variant are therefore the surpluses of smaller groups. They come from those groups agreeing on something better than their own fallback, which is the purpose of the sequential variant.

The open equilibrium question of the CORE paper is thereby reduced to a question about the surpluses: which surplus vectors s(S) groups capture, and how they fall on participants outside the group. The selection-free part, the endowment, is separated from the selection-dependent part, the weighted sum. *(Proposition proved here; the reduction of the open question is a reformulation, not an answer.)*

## 3b. Against rational groups

The CORE paper's floor in the sequential variant, f_i = t_i/n + ē_i/n + (n − 2)w_i/n (Proposition 2 and Theorem 4 of the paper), is what i can guarantee against arbitrary others. It allows them to agree on i's worst outcome once i is gone, even when that costs them. The question of Section 3a, how large the shortfall from groups without i can be, has a sharper form when the others are only assumed to be rational in the weakest sense.

Call a behaviour of the groups *individually rational* if every group that agrees gives each member at least what a call would give that member, given what happens afterwards. Any member can call at any time, so every equilibrium of any bargaining protocol in the groups has this property. A call at S leads to a lottery over outcomes, so calling is the case in which S agrees on exactly that lottery. Fixing a lottery L_S for every group therefore describes every individually rational behaviour, and the condition is a linear inequality for each member. Write G_i for the least value of the whole process to i over all individually rational behaviour of the groups without i, when i refuses every proposal and calls.

**Proposition (rational floor).** G_i is the most that i can guarantee against individually rational others, and

  f_i ≤ G_i ≤ e_i.

G_i is the value of a linear program in the lotteries L_S of the groups without i.

*Proof.* By Section 3a, the groups containing i contribute surpluses s_i(S) ≥ 0 when i accepts only what is worth a call, and the others can make them zero by refusing whenever i is present, which is individually rational for them. So i's refusal costs i nothing, and against it the others choose the lotteries of the groups without i. The value to i and the constraints of individual rationality are linear in these lotteries. The others can call everywhere, which gives e_i; and an individually rational behaviour is one of the behaviours allowed in the paper's floor, which gives f_i ≤ G_i. ∎

In the example of Section 7.1 of the CORE paper G_1 = f_1 = −28.33: agreeing on D is individually rational for the pair of participants 2 and 3, and it is participant 1's worst outcome. On random instances with independent utilities, G_i lies well inside the interval. Measured in units of i's utility range, it lies above f_i by 0.15 to 0.26 on average and below e_i by 0.015 to 0.08, for three to six participants. G_i < e_i occurs in 9 percent of instances with three participants and in 80 percent with six. The worst behaviour is not found by letting each group in turn do the worst it can to i: smaller groups' choices change the call values, and with them what larger groups may agree on. That is why it is a linear program and not a recursion. Requiring every group's agreement to be Pareto-efficient for its members raises the floor only a little, by 0.01 to 0.05 on average for up to five participants (`scripts/core/rational_floor.py`, parts 1 and 2). *(Computed.)*

**Theorem (one dimension).** Let the outcomes be points on a line, possibly with lotteries over them. Let each participant j have utility u_j(x) = β_j − α_j |x − p_j|, with α_j > 0, and let the peak p_j be an available outcome, so that it is j's ideal. Then under any individually rational behaviour of the groups, at every group S the process reaches, every participant, whether a member of S or not, values what follows at least as much as the random ballot over the members of S. In particular every participant holds at least their endowment at every stage, and G_i = e_i.

*Proof.* The theorem follows from a lemma that does not use the line. Let E_S be the random ballot over the members of S, and suppose that

(∗) for every group S and every participant's utility u there are a_m ≥ 0 for the members m of S and a constant c with u(x) ≥ Σ_m a_m u_m(x) + c for every outcome x, with equality at the ideals of the members.

Then for every u and every reached S, the value under u of the outcome law R(S) from S is at least u(E_S). By induction on |S|: for a single participant, R(S) = E_S. For larger S, the lottery of a call is the average of the laws R(S ∖ {k}), which is worth at least the average of the E_{S∖{k}}, that is E_S, to every u. An agreement L gives each member at least that, so u_m(L) ≥ u_m(E_S). Then u(L) ≥ Σ a_m u_m(L) + c ≥ Σ a_m u_m(E_S) + c = u(E_S), the last step by the equality on the support of E_S.

On a line (∗) holds by two elementary facts. Let q₁ ≤ … ≤ q_s be the peaks of the members of S, and p the peak of u. If q_j ≤ p ≤ q_{j+1}, then |x − p| ≤ λ|x − q_j| + (1 − λ)|x − q_{j+1}| with λ = (q_{j+1} − p)/(q_{j+1} − q_j), with equality for every x outside the open interval between q_j and q_{j+1}, and so at every member's peak. If p ≤ q₁, then |x − p| ≤ |x − q₁| + (q₁ − p), with equality for every x ≥ q₁; the case p ≥ q_s is symmetric. Rescaling by α and shifting by β keeps the weights non-negative. ∎

*(Checked in Lean, for finitely many outcomes: the lemma as `random_ballot_floor`, the two facts on the line as `line_star`, and the theorem as `line_ge_endowment` in `lean/CoreDraw.lean`. The Lean statement allows an outsider's peak that is not an outcome and any non-negative slope. It checks G_i ≥ e_i; the other inequality holds because calling everywhere is individually rational.)*

So with one issue and losses proportional to distance, rationality of the others is enough: no group can push a participant below their endowment, the harm of Section 7.1 of the CORE paper cannot occur, and joining is safe against rational others exactly when e_i ≥ o_i, as in the one-shot variant. The effect of Section 7.2, a removed participant gaining from the others' compromise, remains possible. The reason is visible in the proof. A compromise that every member accepts is pulled towards the middle of the members. To someone between two members it is at least as good as the lottery over them, because the loss is convex in position. To someone outside the members it is no worse, because the lottery already places everything on the far side.

**Where it stops.** Each hypothesis matters (`scripts/core/rational_floor.py`, part 3; largest shortfall in units of utility range, over 370 participant–instance pairs with four to six participants). With peaks that are not available outcomes, so that a participant's ideal is only the nearest outcome, G_i < e_i occurs in 146 cases, by up to 0.07. With quadratic loss it occurs in 302 cases, by up to 0.045. For distance in the plane it occurs in 108, by up to 0.011. With a concave loss such as the square root of the distance it never occurs, for a different reason.

**When the floor is the endowment.** The lemma in the proof above has a converse, and together they say that harm never needs the recursion. Say that a group S *can harm j at one step* if some lottery that every member of S weakly prefers to the random ballot E_S is worse for j than E_S. This is the situation of a group all of whose subgroups call.

**Theorem (criterion).** Let the set of outcomes be finite.

1. For a group S and a participant j outside it, S cannot harm j at one step exactly when (∗) holds for S and u_j: there are a_m ≥ 0 and a constant c with u_j(x) ≥ Σ_m a_m u_m(x) + c for every outcome x, with equality at the ideals of the members.
2. The following are equivalent: (a) no group can harm any outsider at one step; (b) under every individually rational behaviour, at every group the process reaches, every participant values what follows at least as much as the random ballot over that group; (c) G_i = e_i for every participant i.
3. In general, write δ(S, j) ≥ 0 for the largest loss, relative to E_S, that S can cause j at one step. Then for every size s, G_j ≤ e_j − Σ δ(S, j) / C(n, s), the sum over the groups S of size s without j.

*Proof.* 1. The least value to j of a lottery L with u_m(L) ≥ u_m(E_S) for every member is a linear program, feasible since L = E_S is allowed. Its dual maximises Σ_m a_m u_m(E_S) + c over a ≥ 0 and c with Σ_m a_m u_m(x) + c ≤ u_j(x) for every x. The values agree. So S cannot harm j exactly when some such a and c reach u_j(E_S), that is, when the non-negative function u_j − Σ_m a_m u_m − c has average zero under E_S, which means that it vanishes at the ideals of the members.

2. (a) implies (b) by 1 and the lemma; for a member of S, (∗) holds with that member's own utility. (b) at the whole group gives G_i ≥ e_i, and G_i ≤ e_i always. (c) implies (a) by 3.

3. Let every group of size s agree on a lottery that is worst for j among those its members weakly prefer to its random ballot, where it does not contain j, and let all other groups call. This is individually rational: the subgroups of a group of size s call, so its call is its random ballot. The process reaches a given group S of size s with probability 1/C(n, s), namely when the participants outside S are removed first, and from all other groups of that size the outcome is the random ballot as before. So j's value falls short of e_j by Σ δ(S, j)/C(n, s). ∎ *(Proved here. The script checks 2 and 3 against the linear program on 200 instances: `scripts/core/rational_floor.py`, part 6.)*

So whether anyone can be pushed below the endowment is decided group by group, each facing only its own random ballot. The coordination between groups of different sizes, which makes the floor a linear program and not a recursion, changes how far someone can be pushed and not whether. The bound in 3 is the floor of a single layer; in the instances computed the linear program goes below it, and a formula for the floor itself is not known. Two families show what the criterion looks like in more than one dimension.

**Proposition (squared distance).** Let the outcomes be the points of a Euclidean space and u_j(x) = β_j − α_j |x − p_j|², α_j > 0. A group S with at least two different peaks can harm j at one step exactly when p_j lies outside the convex hull of the members' peaks.

*Proof.* If p_j = Σ_m λ_m q_m with weights λ_m ≥ 0 adding up to 1, then |x − p_j|² − Σ_m λ_m |x − q_m|² does not depend on x: the squares cancel and so do the linear terms. That is (∗) with equality everywhere, and the lemma applies. If p_j lies outside the hull, take a direction d with d·p_j < d·q_m for every member. A member's loss from a lottery with mean μ and variance V is |μ − q_m|² + V, up to scale. Let μ be the mean q̄ of E_S moved by ε in direction d, and lower the variance of E_S by ε² + 2ε max_m d·(q̄ − q_m), which is possible for small ε since E_S has positive variance. No member loses, and j's loss grows by 2ε (min_m d·q_m − d·p_j) > 0. ∎ *(Proved here; computed on a grid in the plane, same script. Checked in Lean, `lean/CoreSquared.lean` (`squared`; the directions as `no_harm_of_mem` and `harm_of_not_mem`), in a real inner product space of any dimension, with the direction d from the nearest point of the hull and ε and the new variance given explicitly. The proposition is stated outside the finite setting of the theorem: the harmful lottery puts weight on the points q̄ + εd + t(q_m − q̄), which must be available as outcomes, and Lean takes lotteries finitely supported on the whole space. With a fixed finite set of outcomes, as in the theorem and in "Where it stops", the first direction holds unchanged, but the second can fail: with two members whose peaks are the only outcomes, every lottery other than the random ballot is worse for one of them, so no outsider can be harmed, wherever the outsider's peak lies. The proposition therefore needs the outcomes near the members' mean to be available, which the statement's "the points of a Euclidean space" provides. The first direction needs neither two different peaks nor α_j > 0.)*

With three participants at three different peaks some pair therefore can always harm the third, since of three different points at most one lies between the other two. The harm of the quadratic case in "Where it stops" is this: a group that moves its mean away from an outsider and pays its members in lower variance.

**Proposition (distance, pairs).** Let the outcomes be points of a Euclidean space, including the peaks, and u_j(x) = β_j − α_j |x − p_j|. A group of two members cannot harm anyone at one step. Hence with three participants G_i = e_i, and harm needs a group of at least three members whose peaks do not lie on a line.

*Proof.* Let q₁ ≠ q₂ be the members' peaks, d their distance, and p the peak of j. Ptolemy's inequality for the four points x, q₁, p, q₂ says

  d · |x − p| ≤ |q₂ − p| · |x − q₁| + |q₁ − p| · |x − q₂|,

and both sides are equal at x = q₁ and at x = q₂. Divided by d, this is (∗) with the weights |q₂ − p|/d and |q₁ − p|/d and no constant, up to the scales α. If the two peaks coincide, the triangle inequality |x − p| ≤ |x − q₁| + |q₁ − p| does the same. For the last sentence: a pair has only single participants as subgroups, so it always faces its random ballot, and with three participants the only group without i is a pair. ∎ *(Checked in Lean, `lean/CorePairs.lean`, for finitely many outcomes in a real inner product space of any dimension: (∗) for a pair as `pair_star`, with `pair_star_same` for equal peaks; that a pair cannot harm at one step as `pair_no_harm`; and for the outcome law of a pair in the removal process as `pair_floor`. The statement for three participants about the whole process is not in Lean. With three participants in the plane the linear program gives G_i = e_i in 100 instances, `scripts/core/rational_floor.py`, part 6.)*

On a line, with p between the two peaks, Ptolemy's inequality is the first fact in the proof of the theorem for one dimension. So for pairs that theorem and this proposition are the same statement; what the line adds is that a larger group reduces to its two members next to p.

For distance in the plane the 108 cases of "Where it stops" thus all come from groups of three or more. Lying inside the convex hull of the members does not protect an outsider there, unlike for squared distance: with four members harm at one step was found for outsiders inside the hull. A description of the safe positions for distance in the plane was not found. *(Computed.)*

**Proposition (concave loss).** Let the outcomes be points on a line, u_j(x) = β_j − α_j h(|x − p_j|) with α_j > 0 and h strictly concave and increasing, h(0) = 0, and let every peak be an available outcome. For a group S with distinct peaks q₁ < … < q_s, let A_S be the matrix with entries h(|q_k − q_m|).

1. A lottery that puts mass away from the members' peaks is strictly worse for every member than one that moves that mass onto the peaks.
2. If s ≥ 2, A_S is invertible and the weights w = A_S⁻¹ 1 are all positive. They are proportional to the lottery over the peaks that maximises the expected loss h(|X − Y|) between two independent draws X, Y from it.
3. The random ballot over S is the only lottery that every member weakly prefers to it.
4. The only individually rational behaviour is that every group calls. The sequential variant then coincides with the one-shot variant, and every participant holds exactly their endowment.

*Proof.* 1. Mass at x between consecutive peaks, x = λq_k + (1 − λ)q_{k+1}, is moved to q_k and q_{k+1} with weights λ and 1 − λ. No member's peak lies strictly between them, so for every member m, |x − q_m| is the same mixture of |q_k − q_m| and |q_{k+1} − q_m|, two different numbers. Strict concavity of h makes the loss at x larger than the mixture of the losses. Mass beyond the extreme peaks is moved to the nearest of them, which brings it closer to every member.

2. One fact does the work. Let v ≥ 0 be weights on a set T of peaks, not all zero, and F(x) = Σ_{m∈T} v_m h(|x − q_m|). If F takes the same value c at every point of T, then F > c at every peak outside T. Between consecutive points of T every term is h of a non-constant affine function of x, so F is strictly concave there and lies above its value c at the ends; beyond the extreme points of T every distance grows, so F grows.

   Existence: let p* maximise pᵀA_S p over the lotteries p on the peaks. Moving a little mass from a peak in its support to any other peak cannot increase the value, so (A_S p*)_k equals some λ > 0 on the support of p* and is at most λ elsewhere. By the fact, with v = p*, no peak lies outside the support, so p* is positive and A_S (p*/λ) = 1. Invertibility: if A_S c = 0 with c ≠ 0, move along w + tc from w = p*/λ until a first coordinate reaches zero. This gives weights v ≥ 0, zero at some peak, with A_S v = 1, so F = 1 at every peak, which the fact excludes. So w = p*/λ is the unique solution, and it is positive.

3. By 1, a lottery that every member weakly prefers to the random ballot u lies on the peaks, say p (with u its weights on the distinct peaks, if members share a peak). The members' losses are the entries of A_S p and A_S u, after rescaling each member's utility. Since A_S is symmetric and A_S w = 1, the weighted totals wᵀA_S p and wᵀA_S u both equal 1. With positive weights no entry of A_S p can be smaller than that of A_S u without another being larger, so A_S p = A_S u, and p = u by invertibility.

4. By induction on the size of the group: if every smaller group calls, a call at S leads to the random ballot over S, and by 3 that is the only individually rational lottery at S. ∎ *(Checked in Lean, `lean/CoreConcave.lean`, for outcomes at different points of the line: the fact, for every point of the line and not only at peaks (`fact`); 2 for s ≥ 2, with s = 1 the matrix is the single entry h(0) = 0 (`maximiser`, `maximiser_unique`, `weights`, `lossM_inj`); 1 (`part1`); 3 (`part3`), with one peak handled directly; 4 (`part4`, `part4_endowment`). In Lean, 3 is proved without 1: the weighted loss of the weights is at least 1 everywhere and exactly 1 at the peaks, so the weighted total of the members' losses is at least 1 for every lottery and exactly 1 for the random ballot.)*

For three members the weights are explicit. Write x = h(q₂ − q₁), y = h(q₃ − q₂) and z = h(q₃ − q₁); then w = ((x + z − y)/(2xz), (x + y − z)/(2xy), (y + z − x)/(2yz)), and the middle weight is positive exactly because z < x + y, the strict triangle inequality that strict concavity gives. With linear loss the most spread-out lottery puts everything on the two extreme peaks, the interior weights vanish, and the argument stops: that is where compromises begin to have value. The script checks the positivity numerically for 2 to 11 members and several losses, and shows a zero weight for min(d, 0.3), which is concave but not strictly (part 5). *(Proved here.)*

The three cases make a scale. With strictly concave loss no lottery improves on the random ballot of a group for all its members, so the fallback is already efficient for every group and there is nothing to agree on. With linear loss compromises gain, and by the theorem they never harm anyone outside the group. With convex loss, such as quadratic, they gain and can harm those outside. Among the one-dimensional cases computed, the harm of Section 7.1 of the CORE paper occurs only with loss beyond linear or with ideals away from the peaks. *(Theorem and proposition proved here; the limits computed.)*

## 3c. Who can agree: curvature as attitude to risk

Read the other way round, Section 3b says that the random ballot is a floor no rational group can be argued out of, and that gains from agreement appear only where losses are at least linear in distance. Participants need not share one curvature. A loss h(d) that is concave in distance prefers a gamble over near and far positions to a sure middle one: it is risk-seeking about position. A linear loss is risk-neutral, a convex loss risk-averse. The random ballot is a gamble, and agreement under CORE is the removal of part of that risk. Who can agree with whom is then a question about the mixture of attitudes in a group.

**Proposition (concave and linear members).** Let the outcomes be points on a line, let every member j of a group S have loss h_j(|x − p_j|) with h_j increasing, h_j(0) = 0 and h_j either strictly concave or linear, and let every peak be an available outcome. Call the members whose peak is the leftmost or the rightmost the *extremes*.

1. If every extreme has linear loss and some member's peak lies strictly between the outermost peaks, the random ballot over S can be improved: some member gains strictly and none loses.
2. If S has two members, the random ballot cannot be improved.
3. If S has three members with distinct peaks and an extreme has strictly concave loss, the random ballot cannot be improved.

*Proof.* 1. Let q₁ < q₂ ≤ … ≤ q_{s−1} < q_s be the peaks. Move a small mass a from q₁ to q₂ and a mass b from q_s to q_{s−1}, with a(q₂ − q₁) = b(q_s − q_{s−1}). The mean of the lottery is unchanged and all its mass stays between the extremes. On that interval a linear extreme's loss is the distance of the mean from its peak, so both extremes are indifferent. Every member that is not an extreme has its peak between q₂ and q_{s−1}, so every unit moved comes strictly closer to it: each of them gains strictly, whatever the shape of their loss. 2. Mass between the two peaks is weakly worse for both members than the same mass split onto the peaks, by concavity. On the two peaks, more weight for one is less for the other. 3. Write t = q₂ − q₁ and D = q₃ − q₁, and look for positive weights λ such that F(x) = Σ_j λ_j h_j(|x − q_j|) takes the same value at the three peaks. Solving the three linear equations, the weights of the two extremes are always positive. The middle member's weight is positive exactly when

  h₁(t)/h₁(D) + h₃(D − t)/h₃(D) > 1.

For a linear extreme the ratio is t/D or (D − t)/D, so two linear extremes give exactly 1. Strict concavity of either extreme raises its ratio above that, so the sum exceeds 1. With positive weights, F is concave between consecutive peaks, since every term is, and grows beyond them. So F is at least its common value c at every outcome. The weighted total loss of a lottery is its average of F, which is at least c and equals c at the random ballot. A lottery that no member finds worse therefore makes no member better. ∎

For more members, the converse of 1 is computed, not proved. In 4,000 random groups of 2 to 7 members with individual exponents h_j(d) = d^γ_j, γ_j < 1 or γ_j = 1, the random ballot could be improved exactly when both extremes were linear and a peak lay between them (`scripts/core/curvature.py`, part 1; the construction and the three-member weights in part 2). For a single strictly concave loss shared by all members the converse holds for any number of members (Section 3b).

So the people at the edges decide. Members inside can be anything; agreement needs both members at the edges to be at least risk-neutral about distance, and then it consists of moving the lottery inwards without moving its mean. A risk-seeking member at an edge prefers the gamble, and every compromise costs them.

**Risk-averse members.** With a convex member in the group, agreement is almost always possible. In random groups of two to four members, the random ballot could be improved in 92 to 100 percent of cases with at least one convex member, against 0 for groups of concave members only and of concave members with one linear member (part 3; groups of linear members only: 0 for two, 1.00 from three). A condition as sharp as the one above was not found.

**Who can be harmed.** The same attitudes decide who loses from agreements made without them (part 4; the linear program of Section 3b, three to five participants, curvature drawn at random). Without other convex participants a risk-seeking outsider is pushed below the endowment in 27 percent of cases, by up to 0.05 of their utility range. The groups' mean-preserving contractions are exactly what they dislike. A linear outsider is affected in 15 percent of cases, by at most 0.002; the source of these small shortfalls has not been traced. A convex outsider is affected in 1 percent, by less than 0.001. Once another participant is convex, everyone is at risk: 78 to 88 percent of cases, by up to 0.09.

*Reading.* The random ballot is the fallback that everyone shares. Agreement is the trade of risk for certainty, and it is available where people at the edges of a group would rather have the average than the gamble. The value shifts of Section 7 of the CORE paper fall on those who would rather have kept the gamble, and on everyone once some participants are risk-averse. *(Proposition proved for the cases stated; the rest computed; the reading is interpretation.)*

Losses that are convex near the ideal and concave far from it, with a width for each participant that sets where the one turns into the other, are taken up in [*Agreement and Width*](agreement-and-width.md), for the one-shot variant.

## 3d. Particular bargaining rules

Sections 3a–3c bound what groups can do. A definite rule closes the selection question. Let every group S the process reaches bargain over lotteries with its own call as the disagreement point, by one of five rules:
- **utilitarian:** the largest sum of gains;
- **Kalai–Smorodinsky:** the largest equal fraction of each member's best possible gain;
- **Nash:** the largest product of gains;
- **Raiffa, one step:** each member's best individually rational lottery, averaged. This is random dictatorship over the improvements, one level up (Section 5);
- **Raiffa:** that step repeated from the new point until it stops.

**Proposition (mean of the peaks).** Let the outcomes be points on a line, u_j(x) = β_j − α_j|x − p_j| with α_j > 0, and let every peak be an available outcome. Under any individually rational behaviour of the groups, every group S that agrees picks a lottery inside the interval of its members' peaks, whose mean is μ_S, the mean of those peaks. An agreement that is Pareto-efficient for the members gives every member the value of the point μ_S, and so it does to every participant outside the group whose peak lies outside the open interval between the two member peaks next to μ_S. At the full group everyone is a member, so every efficient rule leads to the same holdings, the value of the mean of all peaks, in the one-shot and in the sequential variant alike. *(Proved. Checked in Lean for finitely many outcomes: the interval and the mean as `line_mean` and `line_ir_le_mean`, the value for the members as `line_efficient`, in `lean/CoreDraw.lean`. The statement for participants outside the group is proved by hand.)*

*Proof.* By induction, every reached group's call is a lottery inside the interval of its peaks with mean μ_S. For a single participant this is the ideal. A call averages the laws of the groups S ∖ {k}, whose means μ_{S∖{k}} average to μ_S.
- **The mean is pinned.** For the two members at the edges of S, the sum of the expected distances E|X − q₁| + E|X − q_s| is at least q_s − q₁, with equality exactly when X stays in the interval. The call attains it. Individual rationality for both therefore keeps X in the interval and fixes E X − q₁ and q_s − E X, so E X = μ_S.
- **Jensen.** Given the mean, E|X − p| ≥ |μ_S − p| for every p. Mixing the two available outcomes next to μ_S, to give mean μ_S, attains equality for every p that is not strictly between them. That includes every peak, since the peaks are outcomes. This lottery is the best individually rational one for every member at once, so an agreement efficient for the members gives each of them exactly the value of μ_S. Equality in Jensen's inequality for |X − p| holds exactly when X stays on one side of p, so such an agreement stays between the two member peaks next to μ_S, and a participant whose peak lies outside that interval also gets the value of μ_S. ∎

*Correction.* An earlier version said that an efficient agreement gives every participant, member or not, the value of μ_S. For a participant outside the group whose peak lies strictly between the two member peaks next to μ_S this is false. With members at 0 and 2, every lottery on the segment with mean 1 gives both members the same value, so the group's own call, even odds on 0 and 2, is efficient for them; to a participant at 1 it leaves an expected distance of 1 instead of 0. Such a participant still keeps the endowment (Section 3b). The holdings are unaffected, since at the full group no one is outside. The error came to light in writing the Lean proof.

So on a line with linear loss there is no selection problem for the members. Bargaining has one efficient answer in their values, and CORE implements the mean of the ideal points, not the median. The random ballot fixes the mean. The members at the edges, whose losses depend only on the mean, have nothing to trade, and the members in between take the compromise at the mean. The mean is set by the ideals the participants would enact if they were last. A threat to enact another point is not credible, since the last participant has no reason to enact anything but their ideal. *(Interpretation.)*

**Computed comparison** (`scripts/core/bargaining_rules.py`). Shifts against the endowment are in units of each participant's utility range, over 300 participants in instances of three to five participants. The last column gives, for comparison, the largest shortfall that individual rationality alone allows (e − G, Section 3b):

| Family | below endowment | largest shortfall (rules) | largest shortfall allowed | mean gain |
|---|---|---|---|---|
| independent uniform utilities | 18–19 % for every rule | 0.24 (Raiffa, one step) to 0.32 (utilitarian, Nash) | 0.36 | +0.04 to +0.05 |
| line, linear loss | none | 0 | 0 | +0.063, the same for every rule |
| line, quadratic loss | none | 0 | 0.042 | +0.13 |
| plane, distance | 1 % (utilitarian only) | 0.004 (utilitarian), 0 for the others | 0.010 | +0.03 |

With spatial structure, the natural rules do not realise the harm that individual rationality allows. It needs a group to pick, among its improvements, one that moves the outcome away from an outsider. Only the utilitarian rule in the plane does so, and slightly. Without structure the harm is common, and the rule changes its size but hardly its frequency: Raiffa's one-step rule, which spreads the gain over the members' own best improvements, harms least. *(Computed; the reading is interpretation.)*

## 3e. Beyond the line: the mean rule

The proposition of Section 3d builds the agreement from points on a line. Building segments between the peaks, then segments between points of those, and so on, fills out the convex hull of the peaks. On that outcome space one part of the result survives in every dimension, and one part does not.

Let the outcomes form a convex set X containing every participant's ideal, and call the following the *mean rule*: every group S the process reaches agrees on the mean μ_S of its members' ideals.

**The recursion.** Under the mean rule, the call at S is the uniform lottery over the points μ_{S∖{k}}. Since μ_{S∖{k}} = μ_S − (p_k − μ_S)/(|S| − 1), these points are the members' ideals reflected through μ_S and shrunk by the factor 1/(|S| − 1), and their mean is μ_S again. Each step of the sequential variant contracts the configuration about the same point. *(Proved.)*

**Proposition (the mean is safe).** If every participant's utility is concave on X, the mean rule is individually rational at every group the process reaches. Every participant, member or not, weakly prefers μ_S to the call at S, and every participant ends with at least their endowment, in the one-shot and in the sequential variant. This holds in particular for u_j(x) = β_j − α_j h_j(‖x − p_j‖) with any norms and any convex increasing h_j, so that each participant may have their own norm and loss. *(Proved; checked in Lean for every concave utility on a real vector space: `mean_erase`, `mean_safe` and `mean_rule_ge_endowment` in `lean/CoreDraw.lean`.)*

*Proof.* The call at S is a lottery with mean μ_S, and the random ballot over V is a lottery with mean μ_V. A concave utility values the mean of a lottery at least as much as the lottery (Jensen). A norm is convex and h_j is convex and increasing, so h_j(‖x − p_j‖) is convex in x. ∎

**Efficiency, not uniqueness.** With Euclidean distance and linear loss, no point improves on μ_S for every member of S. The mean lies in the convex hull of the members' ideals, which is the set of efficient points, and every lottery is weakly worse for everyone than its own mean. *(Proved; computed for 200 groups, `scripts/core/mean_rule.py`, part 2.)* On a line with linear loss every efficient agreement gives the members the value of the mean (Section 3d). In the plane it is one among many: when the ideals are not all on one line, the triangle inequality is strict for every member, so the mean is strictly better than the call for everyone, and every point of the hull close enough to it is efficient and individually rational as well. The selection question returns. *(Proved.)*

**Where it stops.** Concavity is needed. With loss √d, which is risk-seeking in the sense of Section 3c, the mean rule fails individual rationality and leaves participants below their endowment, by up to 0.3 of their utility range in random instances (part 1).

**The rules near the mean** (part 3; the plane, Euclidean distance, three and four participants, 37 instances). The outcomes are the ideals, the means of all groups and four further points of the hull:

| Loss | rules below endowment | distance of the rules' expected outcome from μ_V | mean gain, mean rule | mean gain, rules |
|---|---|---|---|---|
| distance | none, for every rule | 0.011 (utilitarian) to 0.027 (Kalai–Smorodinsky) | +0.092 | +0.074 (Raiffa, one step) to +0.095 (utilitarian) |
| squared distance | none | 0 for utilitarian and Nash, up to 0.013 (Raiffa, one step) | +0.252 | +0.238 to +0.252 |

With the groups' means available as outcomes, none of the five rules harms anyone in the plane. With only arbitrary points available, the utilitarian rule did in 1 percent of cases (Section 3d). The rules settle close to the mean, and with squared distance the utilitarian and Nash rules choose it exactly. The utilitarian choice is the mean for equal weights, since the mean minimises the sum of squared distances. *(Computed.)*

*Reading.* The mean rule is a canonical selection: symmetric, consistent along the removal process, and harmless to everyone whenever attitudes to risk about position are neutral or averse. It needs the compromise points to be available. In the plane, harm to outsiders appeared only where they were missing. For deliberation this suggests putting the averages of the positions on the table. *(Interpretation.)*

## 3f. Agreements that are safe for everyone

Section 3e shows that the mean rule harms no one. It is the extreme case of a whole class of agreements with that property, and the class has a known characterisation.

Let the outcomes form a convex set X in a finite-dimensional space, and compare lotteries with finite support. Write L ≤ M (*L is less risky than M*) if every expected utility with a concave utility function on X weakly prefers L to M. By Strassen's theorem this holds exactly when there is a pair (A, B) of random outcomes with A distributed as L, B as M, and E[B | A] = A. In other words, L arises from M by splitting its outcomes into pieces, pooling the pieces into blocks and replacing each block by its mean (in one dimension Rothschild and Stiglitz: M is a mean-preserving spread of L). *(Known. The direction from the order to the pair is checked in Lean for finitely many outcomes in a real vector space, `lean/Strassen.lean` (`strassenFin`).)* Call an agreement *safe* if it is less risky than the call of its group.

**Proposition (safe agreements).** Suppose every group the process reaches agrees on a safe lottery, or calls.

1. Every reached group's outcome is less risky than the random ballot over its members. So every participant with a concave utility, member or not, holds at least their endowment at every stage.
2. Every agreement has mean μ_S, the mean of the members' ideals. The point μ_S is less risky than every lottery with that mean, so every participant with a concave utility weakly prefers it to every other safe agreement. The mean rule is the only rule whose agreements are safe and certain.
3. The outcome from a reached group S can be realised as E[p_D | Z]: the expected ideal of the participant D who would be left last, given some partial information Z about the draw. The random ballot is the case of full information, the mean rule the case of none.

*(Proved. Parts 1 and 2 are checked in Lean for finitely many outcomes in a real vector space: `safe_ge_endowment`, `safe_mean` and `safe_le_mean` in `lean/CoreDraw.lean`. Part 3 is checked in `lean/CoreStrassen.lean` (`part3`), together with the two extremes, full information giving the random ballot and none the mean rule (`full_information`, `no_information`); Strassen's theorem for finitely supported lotteries is checked in `lean/Strassen.lean` (`strassenFin`), and with it part 3 without hypothesis (`Strassen.part3`).)*

*Proof.* 1. By induction on the size of S. A call averages the outcomes of the groups S ∖ {k}, each less risky than the random ballot over S ∖ {k}, and averages of these ballots give the random ballot over S. Both pooling and averaging respect the order, and the order is transitive. 2. Pooling keeps the mean, and the random ballot over S has mean μ_S. Jensen's inequality gives the rest. 3. By 1 and Strassen's theorem, with B the ideal of a uniformly drawn member of S, which is how D is distributed given S (Section 3). ∎

In the language of Section 3, the mean rule enacts the forecast of the martingale in position rather than in utility. It enacts the expected ideal of the eventual dictator instead of waiting for the draw. A safe agreement decides how much of the draw to reveal before enacting the forecast. On this class there is no selection problem, since everyone who is not risk-seeking prefers to reveal nothing, and that choice harms no one. *(Interpretation.)*

One path through the class is deterministic annealing: for utilities with a width, the Nash product from zero is a safe agreement at every width, and the width decides how much of the draw it reveals ([*Agreement and Width*](agreement-and-width.md), Section 2). *(Proved there.)*

**The rules and the class** (`scripts/core/convex_order.py`). Part 1 checks the proposition with random pooling in every group and random concave utilities. Part 2 tests each agreement of the five rules of Section 3d against its call, by a linear program for the pair (A, B). The setting is the plane, Euclidean distance, the outcomes of Section 3e, three and four participants and 60 instances.

- **Pairs.** A pair's agreements are always safe. Individual rationality for both members confines a lottery to the segment between their ideals with mean at its midpoint (Section 3d), and on a segment every such lottery is less risky than the even lottery over the endpoints.
- **All groups.** Counting all groups reached, pairs included, agreements leave the safe class in about a third of them: 32 percent for the utilitarian rule, 36 to 37 percent for the others.
- **Outsiders.** When an agreement leaves the safe class, an outsider is worse off than under the call of that group only rarely. This happened to 3 of 70 outsiders under the utilitarian rule and 1 of 80 under Kalai–Smorodinsky, by less than 0.004 of their utility range. It never happened under Nash or either Raiffa rule. Over the whole process nobody ended below the endowment (Section 3e).

*(Computed.)* So the rules use the room that the members' particular utilities give them. The gain to the members comes with the loss of the guarantee for those outside, which in these instances is used little.

## 3g. The call structure as a game

Sections 3b–3f ask what groups can and do agree on. The CORE paper leaves open how the calls themselves behave under strategic play. One protocol makes this precise.

At every group S the process reaches, one member is drawn uniformly and proposes a lottery. Then every member accepts or calls. If all accept, the lottery is enacted. Otherwise one member is drawn uniformly and removed, and the game goes on at the smaller group. A single member enacts their ideal. Utilities are known to everyone.

**Proposition (sequential rationality).**

1. Fix what follows each smaller group. A member's vote matters only when every other member accepts, and then it decides between the proposal and the call. So accepting exactly the proposals worth at least the call is weakly dominant. Without this refinement, every behaviour in which all members always call is an equilibrium, and it gives the endowment.
2. In every subgame-perfect equilibrium in undominated votes, the drawn member proposes a lottery that is best for them among those every member weakly prefers to the call. Before the draw, the expected outcome at S is the average of these lotteries over the members: one step of Raiffa's discrete procedure, with the call as disagreement point. The equilibria are found by backward induction over the groups, with one linear program for each possible proposer.
3. If each proposer's best acceptable lotteries all give every participant the same values, members and those already removed, the equilibrium values are unique. They are then the holdings of the Raiffa one-step rule of Section 3d. The removed participants count because their value for the outcome of a smaller group enters their call at the larger groups.

*(Proved. For two-person bargaining, extensive games of this kind are known to support Raiffa's procedure, with repeated rounds leading to his sequential solution; see Myerson and Trockel. The single step for any number of members is the same elementary argument. Checked in Lean, one stage at a time: weak dominance of the acceptance rule as `accept_weakly_dominant`, the proposer's best reply as `proposer_best`, and the individual rationality of one Raiffa step as `raiffa_ir` in `lean/CoreDraw.lean`. The game tree is checked in `lean/CallGame.lean`, for strategies that depend on the group, the proposer and the proposal: without the refinement, all members calling is an equilibrium that gives the endowment (`all_call`); an equilibrium exists (`exists_spe`, best acceptable lotteries by compactness of the simplex), every equilibrium is one Raiffa step (`spe_raiffa`), and the values are unique under the hypothesis of part 3 (`spe_unique`).)*

*Proof.* 1. If another member calls, the removal happens whatever the vote. 2. By induction on the size of S, the outcome from every smaller group is fixed, and so is the call at S. Given 1, a proposal is enacted exactly when every member weakly prefers it to the call. Any other proposal leads to the call, which the proposer can also obtain by proposing it. The proposer's problem is a linear program over lotteries. 3. Expected utility is linear, so averaging over the drawn proposer gives Raiffa's step. ∎

**Computed** (`scripts/core/call_game.py`; the four families of Section 3d, three to five participants, 56 instances each). The game, computed node by node with acceptance checked, agrees with the Raiffa one-step rule to within 10⁻⁹ (part 1).

- **Uniqueness.** In the uniform, quadratic-line and plane families, every one of the 1,280 proposer problems per family fixed the values of every other participant, members and those already removed. On the line with linear loss, 38 percent left the other members' values open, by up to 0.34 of the utility range, and 64 percent left some participant's value open, by up to 0.83 (part 2). A proposer at an edge cares only about the mean (Section 3d), so they are indifferent between lotteries that matter to the members inside. Every such equilibrium is still individually rational, so by the theorem of Section 3b nobody falls below the endowment. *(Checked in Lean as `call_game_line`.)* Breaking ties in favour of the other members gives the mean of the peaks.
- **What recognition is worth.** At the full group, the drawn proposer gains over the group's expected value by 0.019 of their utility range on average for independent utilities, 0.015 on the line with quadratic loss, 0.008 in the plane and nothing on the line with linear loss. The largest gain was 0.27 (part 3).

*Reading.* This answers Question 3 of Section 6 for complete information.
- **No remainder in the calls.** Calls carry no strategic remainder. With visible moves, sequential rationality solves the call structure by backward induction, as visible turns do in the veto-then-pick example of *Walls and Strategy*. Simultaneous votes keep the same rule for any number of participants, if ties between commonly approved proposals are settled by a lottery and the fallback is fixed: in approval with a veto, approving exactly what is worth more than the fallback is a strict Nash strategy (*Walls and Strategy*, Proposition 7). If instead the fallback is the random ballot over ideals declared with the votes, a declaration costs nothing once the votes agree, and rational diagonals return (computed). This is a complete-information counterpart of Section 3h: ideals that enter the fallback as messages bring the barrier back.
- **The draw is used twice.** The draw that removes can also recognise who proposes. The uniform symmetry of the fallback then appears a second time, in who speaks first, and the ex ante fairness of Section 3 extends to the proposals.
- **What remains.** Two things remain. One is the choice among a proposer's indifferent options, as on the line. The other is incomplete information: a proposer needs every member's call value, which depends on that member's private utility and on what smaller groups would do. Section 3h takes this up: private attitudes cost nothing, while private ideals bring the barrier of Section 4 back.
- **Steering the selection.** Random recognition carries out Raiffa's step, which leaves the safe class of Section 3f in about a third of the groups. A protocol that admitted only poolings of the call as proposals would lead every proposer with a concave utility, weakly, to the mean. It would thus carry out the mean rule. Several rounds of interim agreements within a group would carry out further steps of Raiffa's procedure (Section 5).

*(Interpretation.)*

## 3h. Private information

Section 3g assumes that utilities are known. Two kinds of private information behave differently. One is a participant's attitude: how much each distance matters and how risk is weighed. The other is the ideal itself.

**Private attitudes, public ideals.** Suppose the members' ideals are known. Each member's utility, however, is private: it may be any concave function on the convex outcome space X with its maximum at that member's ideal. Call a proposal *acceptable for all types* if every member weakly prefers it to the call, whatever their utility in this class.

**Proposition (cautious proposers).** Suppose every group the process reaches has so far followed the mean rule. Then at a group S:

1. Every proposal acceptable for all types has mean μ_S.
2. The mean μ_S is acceptable for all types. Every proposer with a concave utility weakly prefers it to every other proposal with mean μ_S.
3. On a line, the proposals acceptable for all types are exactly the safe ones of Section 3f.

So in the call game of Section 3g, a proposer who wants acceptance whatever the others' attitudes proposes the mean. If every proposer does so, the outcome is the mean rule. *(Proved.)*

*Proof.*
- **The call lies in the hull.** Under the mean rule, the call at S is uniform over the points μ_{S∖{k}}, which lie in the convex hull of the members' ideals.
- **Part 1.** Let L have mean m ≠ μ_S, and let v be the unit vector from μ_S towards m. Take the member whose ideal p lies furthest back along v, so that ⟨v, x − p⟩ ≥ 0 on the hull. Give that member the utility u(x) = −‖x − p‖ − λ · max(0, ⟨v, x − p⟩), which is concave with its maximum at p. Under the call the second term has expectation λ⟨v, μ_S − p⟩. Under L its expectation is at least λ⟨v, m − p⟩, which is larger by λ⟨v, m − μ_S⟩ > 0. For large λ the member therefore rejects L.
- **Part 2.** The mean is safe (Section 3f), and Jensen's inequality gives the rest.
- **Part 3.** By 1 and Section 3d, a lottery acceptable for all types lies in the interval [q₁, q_s] of the members' ideals and has mean μ_S. Give the leftmost member the utility −|x − q₁| − λ · max(0, x − t) for a point t in the interval. This is concave with its maximum at q₁, and for large λ it forces E max(0, X − t) to be no larger under L than under the call. For lotteries on [q₁, q_s] with a common mean, this inequality for every t is the convex order (Rothschild and Stiglitz). ∎ *(Checked in Lean, `lean/CoreCautious.lean` (`cautious1`, `cautious2_safe`, `cautious2_best`, `cautious3`), for finitely many outcomes. The rejecting utilities can be simpler: in part 1, −max(0, ⟨v, x − p⟩) alone rejects, in any real vector space, and in part 3 −max(0, x − t); these have a flat maximum, and in a normed space subtracting ε‖x − p‖ and letting ε → 0 shows that strictly peaked types accept the same proposals (`acceptable_of_strict`). Part 3 needs only the lower end q₁ of the interval. The step of Rothschild and Stiglitz is proved by writing a concave function on finitely many points as affine minus a non-negative combination of hinges (`hinge_rep`, `convex_order`).)*

`scripts/core/private_info.py`, part 1, builds the rejecting utilities of the proof:
- for 500 off-mean lotteries in the plane;
- for 456 lotteries on the line that have the right mean but are riskier than the call.

It checks that each one is rejected. *(Computed.)*

**Private ideals.** The mean needs the ideals. If the agreement were the mean of declared ideals, members would declare positions more extreme than their own. On an interval with losses proportional to distance, the mean of declarations is the average voting rule. Renault and Trannoy show that its equilibrium outcome is unique and given by a median formula. With equal weights, best replies converge to the median of the ideals together with the points k/n, k = 1, …, n − 1 (part 2, to within 10⁻¹⁶ in 4,000 instances). That outcome leaves 32 percent of members below their true endowment, by up to 0.24 on an interval of length 1. The mean of the true ideals leaves no one below it (Section 3e). *(Computed; the median formula is Renault and Trannoy's.)*

Gibbard's theorem does not apply directly, since utilities single-peaked on a line form a restricted domain. On it the median of declared ideals is strategy-proof (Moulin), but the median can leave a member at an edge below their endowment. The condition that brings random dictatorship back is the one CORE cares about: that no one is harmed.

**Theorem (no strategy-proof improvement on the line).** Let the outcomes be the points of a line, let members report single-peaked preferences, and let F be a lottery rule that is strategy-proof in the sense of stochastic dominance. Suppose that at every profile, every member with loss proportional to distance from their ideal weakly prefers F to the random ballot. Then F is the random ballot. *(Proved; checked in Lean, `lean/CoreLine.lean`; checked exactly on grids, part 3.)*

*Proof.* Write RB for the random ballot, n for the number of members, and φ_μ(x) = E_μ max(X − x, 0) and ψ_μ(x) = E_μ max(x − X, 0) for a lottery μ with finite mean. Then φ_μ(x) − ψ_μ(x) = E_μ X − x, φ_μ is convex, and φ_μ determines μ, since the slope of φ_μ just right of x is −μ((x, ∞)). Call a member *plain* if they report a loss proportional to distance from their ideal.
- **The edges.** If the member with the highest ideal b is plain, no harm gives E|X − b| ≤ b − m, where m is the mean of the ideals, so the mean of F is at least m. Likewise with the lowest ideal and at most m. When all members are plain, F therefore has mean m and puts nothing beyond the ideals.
- **One member moves.** Let all members be plain, with ideals q, and let member i move to x. Then φ(x) falls by at least max(q_i − x, 0)/n, its fall under RB. Take first q_i ≤ x, where it suffices that φ(x) does not rise. On the way, let i report the loss max(y − x, 0) + ε max(x − y, 0). Strategy-proofness for this loss against the old report gives φ(x) + εψ(x) after the step at most φ(x) + εψ(x) before it. Strategy-proofness for the plain loss at x against this report gives φ(x) + ψ(x) at the end at most φ(x) + ψ(x) in the middle. If some other member's ideal lies at x or below and some other's above, the other members at the edges are plain and fix the mean in the middle and at the end, so φ(x) does not rise from the middle to the end. If no other ideal lies above x, φ(x) is 0 at the end. If none lies at x or below, φ(x) is m′ − x at the end, with m′ the new mean of the ideals, and at least m′ − x in the middle, by the plain member at the upper edge. Letting ε → 0 gives the claim. For q_i ≥ x the mirror argument shows that ψ(x) does not rise, and the mean falls by (q_i − x)/n.
- **The lower bound.** Moving all members to x one after the other leaves φ(x) = 0. So φ_F(x) ≥ φ_RB(x) for every x when all members are plain.
- **The upper bound.** At the ideal q_i of a plain member, no harm reads 2φ_F(q_i) − (m − q_i) ≤ 2φ_RB(q_i) − (m − q_i), so φ_F(q_i) = φ_RB(q_i). Between neighbouring ideals φ_RB is linear and φ_F is convex, so φ_F ≤ φ_RB there. Beyond the edges the two agree by the first step. So φ_F = φ_RB, and F is RB when all members are plain.
- **Other preferences.** Let member i report a single-peaked R with peak p, and suppose that F is RB whenever i is plain and the others report as they do; induction on the number of members who are not plain then finishes the proof. For an interval [a, b] that contains p, take a plain member with ideal (a + b)/2, for whom [a, b] is an upper contour set. Strategy-proofness against the report R gives F([a, b]) ≤ RB([a, b]); i counts once on both sides. By inner regularity F(U) ≤ RB(U) for every interval U that contains p. For each upper contour set B of R, strategy-proofness for R against the plain report at p gives F(B) ≥ RB(B). For x ≥ p, the half-line (−∞, x] is the upper contour set B of x under R together with the part J below B, and the complement of J is an interval that contains p. So F(J) ≥ RB(J), and F((−∞, x]) ≥ RB((−∞, x]). Equality follows from the bound on intervals. The mirror argument gives [x, ∞) for x ≤ p, and limits give the half-lines (x, ∞) for x < p. So F is RB. ∎ *(Checked in Lean, `lean/CoreLine.lean` (`random_ballot`, with `step`, `lower`, `at_ideal`, `euclid_ballot` and `one_member`), with lotteries as probability measures on the line and single-peaked preferences without continuity. The domain may be any that holds the losses with two slopes, such as all single-peaked preferences or the continuous ones. Unanimity and dependence on the ideals only are not used. The random ballot has both properties (`rb_strategyProof`, `rb_noHarm`), so the theorem is a characterisation.)*

*Remark (the proof through the literature).* A shorter proof rests on the characterisation of Ehlers, Peters and Storcken, which needs dependence on the ideals only or unanimity. By the argument of Section 3d, no harm to the two members at the edges forces F(p) to lie in the interval of the ideals and to have their mean as its mean. In particular F is unanimous.
- **The characterisation.** By Ehlers, Peters and Storcken (Theorem 4.1, with Proposition 5.2 for unanimity in place of dependence on peaks only), F is a fixed-probabilistic-ballots rule. For every coalition L there is a fixed probability distribution D_L on the extended line. Between consecutive ideals, F agrees with D_L, where L is the set of members whose ideal lies below. So the probability of an outcome at most x is D_L([−∞, x]), with L the set of members whose ideal is at most x.
- **The ballots are forced.** Take a profile with the ideals of a coalition L at a point a and all others at a point b > a. The outcome lies in [a, b], so its mean is a plus the integral of 1 − D_L([−∞, x]) over x in [a, b). It must equal the mean of the ideals, a + (b − a)(1 − |L|/n). This holds for every a < b, so D_L([−∞, x]) = |L|/n for almost every real x, and by right-continuity for every x. So D_L puts mass |L|/n at −∞ and the rest at +∞. This is their Example 4.1, random dictatorship, with equal weights.
- **Conclusion.** At every profile, the probability of an outcome at most x is the share of members whose ideal is at most x. That is the random ballot. *(Checked in Lean, `lean/CoreRandomBallot.lean` (`random_ballot`, `random_ballot_measure`), with the characterisation as a hypothesis in the form of fixed probabilistic ballots (`FixedBallots`), lotteries as probability measures on the line, and no harm with finite expected distance (`NoHarm`). No harm is used only at profiles with one or two distinct ideals and only for the members at the edges. Right-continuity of D_L is not needed: a monotone function whose integral over every interval is that of the constant |L|/n is that constant (`const_of_integral`).)*

Part 3 of the script checks the theorem without the characterisation. It takes the line as a grid of 4 or 5 points and two or three members, and allows rules that depend on the whole reported orders. Strategy-proofness in the sense of stochastic dominance and no harm are then linear constraints. The largest total gain over the random ballot is zero. Pushing in random directions inside the feasible set never leaves the random ballot by more than 2·10⁻⁹. *(Computed.)*

So on a line every gain over the fallback can be manipulated, if harmless means harmless at every profile: no rule that computes the compromise from declarations is both strategy-proof and harmless in that sense, except the fallback itself. No harm takes the place that efficiency has in Gibbard's theorem. The floor survives without any information. In the one-shot variant a member who always calls receives exactly their endowment, whatever the others declare or intend, which is the computable floor of Section 4.

**Before the others' ideals are known.** The theorem asks that no member is harmed at any profile. A member who knows only their own ideal can ask for less: that the rule is no worse than the fallback in expectation over the others' ideals. Then there is room, and how much depends on what the member expects of the others.

A *rank rule* draws a rank j with fixed probabilities w_j and enacts the j-th smallest of the ideals. Every rank rule is strategy-proof, being a mixture of rules of the kind of the median (Moulin). The random ballot is the rank rule with equal weights, since a uniformly drawn member has a uniformly drawn rank. The median puts all weight on the middle rank, and with losses proportional to distance it minimises the total loss at every profile. Rank rules are the fixed probabilistic ballots of Ehlers, Peters and Storcken that treat the members alike.

**Proposition (the median behind a veil).** Let n ≥ 3 be odd, let the ideals be drawn independently and uniformly from an interval, and let the losses be proportional to distance. Then a member of every type expects a loss under the median that is at most the expected loss under the random ballot, with equality exactly for the two types at the ends of the interval. More generally, of two rank rules with the same mean rank, every type weakly prefers the one whose rank is less spread out, in the sense that it arises from the other by pooling ranks.

*Proof.* Take the interval [0, 1] and a member with ideal p, and let d_j be the expected distance from p to the j-th smallest ideal. Given that b of the others lie below p, they are uniform on [0, p] and the rest uniform on [p, 1], and the member has rank b + 1. So the expected distance is p (b + 1 − j)/(b + 1) for j ≤ b + 1 and (1 − p)(j − b − 1)/(n − b) for j ≥ b + 1: as a function of the rank it falls linearly to zero at the member's own rank and rises linearly after it. That is convex in j, and so is d_j, an average over b. A convex function of the rank has a lower expectation under the less spread-out rule (Jensen), and the median is the mean rank of the random ballot. For p = 0 always b = 0, d_j = (j − 1)/n is linear in j and all rank rules with the same mean rank give the same. For 0 < p < 1 the case b = (n − 1)/2 has positive probability and its function has its bend at the middle rank, so the inequality is strict. ∎ *(Proved here. The closed form, the convexity and the two claims on equality are checked for n = 3, 5, 7, 9 by `scripts/core/median_veil.py`, part 1. Not found stated in the literature in a short search; the two ingredients are standard.)*

So with a uniform prior the whole barrier of the theorem is the demand to be safe at every profile. Behind a veil over the others' ideals, the members can agree to enact the median of their ideals: every type accepts, so accepting reveals nothing, and reporting one's ideal is a dominant strategy. For three members the expected loss of a member falls from 0.222 under the random ballot to 0.167, where the mean of the true ideals, the agreement under complete information, gives 0.194; for five, from 0.267 to 0.200, against 0.217 (part 3). The mean protects the members at the edges at every profile and pays for it in total loss. The median does not protect them, and a member accepts it as long as they do not know that the edge is where they stand.

The proof shows what the uniform prior is doing. A type accepts when the expected distance to the j-th smallest ideal is convex in j, which is the case when the others are expected to lie more thinly the further they are from the type's own ideal. A type that expects the others to be concentrated away from it expects to be at the edge, and prefers the random ballot. With a prior that has more mass in the middle than the uniform one, the types in the tails therefore refuse: for a triangular prior on [0, 1] with three members, those below about 0.15 or above 0.85; for the lowest type the expected loss is 0.383 under the median and 0.333 under the random ballot. With mass at the ends, or two groups, every type accepts (part 2, by simulation). *(Computed.)* When some types refuse, the refusal itself tells the others where the refuser stands, and what can then be agreed is not treated here.

This does not solve the call game with private ideals, in which one member proposes an outcome and the others vote. It gives a benchmark for it: an agreement on a rule rather than on an outcome, which needs no knowledge of the ideals and makes their statement credible, at the price of the protection of the edges. *(Interpretation.)*

**What a stated position can do.** A participant can depart from their position in two ways, and CORE treats them differently. A *threat* is a commitment: i is bound to enact some x̂ other than the ideal if the draw falls on i, and everyone knows it. A *lie that is believed* changes only what the others expect: they think i would enact x̂, while i, if drawn, enacts the ideal. Exaggerating one's position is the case where x̂ lies beyond the ideal, away from the others. In both cases every member judges a proposal by their own utility against the fallback as they see it. Statements enter nowhere else, since the fallback is an act of the drawn member and acceptance is an act of each member.

**Proposition (a share of the fallback).** In the fallback the eventual dictator is uniform (Section 3). So what i would enact counts with probability 1/n. A threat or a believed lie x̂ changes the value of the fallback, as member m sees it, by (u_m(x̂) − u_m(a*_i))/n. A threat changes i's own fallback by (u_i(x̂) − t_i)/n ≤ 0; a lie leaves it unchanged. No agreement that is put to the members leaves anyone below the fallback as they see it, so no member is moved below their true fallback by more than a 1/n share of their utility range. *(Proved; it is the martingale of Section 3 read for one participant.)*

Compare a common veto, as in the forms of *A Tight Form without a Rational Diagonal*: there each player controls the whole fallback, and an ultimatum is the safe strategy of an exaggerated order (Section 5a of that note, "Ultimatums"). Under the random ballot each participant controls a 1/n share of it.

**Proposition (the line).** Let the outcomes be points on a line with losses proportional to distance, in the one-shot variant, and let i have the rightmost ideal p_i. Let x̂ > p_i, write μ for the mean of the ideals and d = (x̂ − p_i)/n. Among lotteries between the extreme ideals, the means of those that every member accepts lie

- in {μ} if everyone tells the truth (Section 3d);
- in [μ − d, μ + d] under the threat x̂;
- in [μ, μ + d] if the lie x̂ is believed.

*Proof.* For such a lottery the loss of the member with the leftmost ideal p₁ is its mean minus p₁, and the loss of i is p_i minus its mean. The leftmost member's fallback, with x̂ in the place of p_i, has loss μ + d − p₁. The fallback of i has loss p_i − μ if i would enact the ideal and p_i − μ + d if i is bound to x̂. ∎ *(Proved. The script finds that the ranges are filled, up to the extreme ideals, so the other members do not narrow them: `scripts/core/threats.py`, part 1, 200 instances.)*

So a threat is double-edged and a lie is not. The threat lowers the threatener's own fallback by as much as it lowers the others', and the agreements that become acceptable lie on both sides of the mean. Which of them is reached depends on who proposes. With a uniformly drawn proposer who offers the best lottery every member accepts (Section 3g), a threat by the rightmost member gained in 39 percent of random instances and lost in 38 percent, with a mean gain of zero to three decimals; with squared distance it lost in 67 percent. A believed lie never lost and gained 0.02 on average, about a third of d, at the others' expense (part 2; three to six members; with squared distance the liar's gain was a tenth of that). *(Computed.)* If everyone lies and is believed, and the agreement is the mean of what is believed, the outcome is that of the average voting rule above.

Without a way to bind oneself there is no threat at all: the drawn member chooses after the draw, and chooses the ideal. That is the complete-information result of Section 3g read once more, and it is a rule of design: what the drawn member enacts must not be fixed in advance. Fixing it does not help against lies either.

**Proposition (declarations that bind).** Let the loss be the squared distance on a line. Each member declares a point x_i. With probability ε the fallback is carried out with the declared points, a uniformly drawn member's declaration being enacted; otherwise the mean of the declarations is enacted. Then there is exactly one equilibrium: x_i = μ + (p_i − μ)/ε, the ideals stretched about their mean by the factor 1/ε. The mean of the declarations is the true mean μ. Every member's expected loss is (μ − p_i)² + σ²/ε, with σ² the variance of the ideals, against (μ − p_i)² + σ² under the plain random ballot.

*Proof.* Member i minimises (1 − ε)(m − p_i)² + (ε/n) Σ_j (x_j − p_i)², with m the mean of the declarations. This is strictly convex in x_i, and the first-order condition is x_i = p_i + ((1 − ε)/ε)(p_i − m). Averaging over i gives m = μ. The declared points have mean μ and variance σ²/ε², so the fallback with them costs i (μ − p_i)² + σ²/ε², and the total is as stated. ∎ *(Proved; best replies converge to it in 200 instances, part 3.)*

So making declarations costly by carrying them out does recover the true mean: everyone exaggerates in proportion to their distance from it, and the exaggerations cancel. But the price is paid in the fallback, and for every ε < 1 it exceeds the whole gain from agreeing. This is the theorem above at work in one example, with Nash equilibrium in place of strategy-proofness.

*Reading.* What can be bounded from inside the protocol is the damage of a false position, not its falseness. The draw limits anyone's hold on the fallback to a 1/n share. The vote limits any agreement to what each member accepts against the fallback as they see it. The freedom of the drawn member removes threats. What remains is the lie that is believed, and nothing inside the protocol tests it except the draw itself, which shows the ideal of the one member it falls on. Credibility therefore has to come from what the participants know of each other, as the next reading says. *(Interpretation.)*

*Reading.* The two kinds of private information split the mechanism along the line drawn in *Walls and Strategy*.
- **Attitudes cost nothing.** Private attitudes do no harm. A proposer who does not know how the others weigh distance and risk can still propose the one point that every type accepts, and it is the point they would choose anyway. This is for concave utilities. A participant whose utility is convex far from the ideal may reject the mean, and stating such an attitude can pay ([*Agreement and Width*](agreement-and-width.md), Section 4).
- **Ideals carry the remainder.** Private ideals carry the whole strategic remainder. The compromise depends on knowing where people stand, the incentive to overstate is the classical one, and on a line only the fallback is immune to it without harming anyone.
- **What the design implies.** For the design this suggests separating the two. Ideals should be stated where overstating is checked or costly, for instance in deliberation that tests positions against reasons. Attitudes can stay private.

*(Interpretation.)*

## 3i. Proposals inside the call

The CORE paper leaves the relation between proposals and calls informal. Deliberation produces proposals, and a call is a threat of removal. Sections 3g and 3h put a proposal before the removal. This section states a refinement of the protocol in that direction, as a candidate for the follow-up. The paper itself is unchanged.

**The protocol.**
1. The group deliberates.
2. Anyone may call. A call asks: do we have an agreement?
3. A call draws a proposer group uniformly among the groups of a given size. It may contain the caller.
4. The proposer group works out a proposal, in the model a lottery, by this same protocol among its own members. An internal veto excludes one of its members, drawn uniformly, from the group's work only. Once the group has a proposal, all of its members return to the larger group with full rights.
5. If every member of the group accepts, the proposal is enacted. If anyone vetoes, one member of the group is drawn uniformly and excluded; it may be the caller, a proposer or anyone else. The excluded member keeps their stake in the outcome, and deliberation continues.

The size of the proposer group is left open.
- **Size zero** is the paper's call.
- **Size one** is the random proposer of Section 3g.
- **Size all but one** mirrors exclusion. Exclusion takes away a member's say over the decision and keeps their stake. The mirror takes away a member's say over the proposal and keeps their veto.
- **Inside a proposer group**, exclusions that do not carry over to the larger group make the sequential variant, applied to proposals instead of decisions.

**Proposition (what the protocol keeps).**
1. *The floor.* Every enacted proposal is accepted by every member present. A member who vetoes everything receives what the exclusion process gives. In the one-shot variant, where a veto at the full group goes straight to the random ballot, that is exactly the endowment.
2. *Fair draws.* The proposer group and the excluded member are drawn uniformly, with the caller included in both draws. So calling confers no special role. Exclusions are uniform whenever they occur, so the martingale of Section 3 is unchanged.
3. *The equilibrium.* With complete information and undominated votes at every level, accepting exactly what is worth at least the alternative is weakly dominant. Every proposal made at a group S lies in the set A_S of lotteries that every member weakly prefers to an exclusion. A proposer group T working for a target set B falls back on the average of the proposals of the groups T minus one member. Its members accept only lotteries in B that beat that fallback, and a drawn subgroup works for this smaller target. A single member proposes their best lottery in the target. The values follow by backward induction over the groups. With proposer groups of one member, the outcome is one step of Raiffa's procedure in every group (Section 3g).
4. *Internal exclusions harm no one.* They change only who works on the proposal. The result must still pass the whole group.

*(Proved.)*

*Proof.* 1. Each member's veto is always available. 2. By symmetry of the draws, and because the law of the participant left last depends only on exclusions being uniform (Section 3). 3. Item 1 of Section 3g applies at every level. By induction on the size of T, every proposal T can make that passes lies in its target, which lies in A_S. 4. Follows from 3. ∎

**Where harm can still enter.** The harm that remains is the one in the CORE paper's sequential variant, illustrated by the example of its Section 7.1. An excluded member loses their veto, and groups formed later without them can agree on what is bad for them (Sections 3a and 3b). The harm sits in the value of an exclusion, the threat point, and it is the same with or without proposals inside the call. The one-shot variant does not have it.

**Proposition (veto kept).** Suppose an excluded member leaves the draw for the last place and the draws for proposer groups, but keeps a veto over every later proposal. Then every participant holds at least their endowment at every stage. *(Proved; checked in Lean: `holding_ge_endowment` in `lean/CoreDraw.lean`.)*

*Proof.* Let h(S) be the value of the process when S is the set of members still in the draws. Every proposal at S must be accepted by all participants, so h_i(S) is at least the average of h_i(S ∖ {k}) over the members k of S, for every participant i. When one member is left, h_i is the value of that member's ideal. By induction h_i(S) is at least the average of i's values for the ideals of the members of S, which is e_i(S). ∎

**The price: one stubborn member.** A veto in CORE never keeps the status quo. It moves the draw one step, and after at most n − 1 steps the last candidate's ideal is enacted, so no one can stop the process. A member who vetoes every proposal can, however, stop every agreement.
- **Sequential variant.** At each veto such a member is excluded with probability 1/|S|, and from then on cannot block. The others can still agree.
- **Veto kept, and the one-shot variant.** One stubborn member reduces the process to the random ballot, revealed step by step, and all gains are lost. The mechanism is then biased towards the random ballot without agreement.

The pressure the sequential variant puts on each member is that, once out, the others may agree without them. That pressure is the harm of the previous paragraph seen from the other side.

A limited veto would keep the protection and limit the blocking. Under a *floor veto*, an excluded member's veto counts only against proposals worth less to them than the random ballot over the members still in the draw. Every participant then holds at least their endowment, by the same induction, and a stubborn excluded member can block only proposals below their floor. But this is a rule only if the floor can be checked, and checking it needs the ideals of the remaining members and the excluded member's utility. Otherwise the restriction is an assumption about how excluded members vote, and as a rule it becomes the full veto. *(Proved, given a checkable floor.)*

**Computed** (`scripts/core/proposer_groups.py`; the families of Section 3d, three to five participants, 56 instances each; gains over the endowment in units of each participant's utility range, with the share of participants below the endowment in brackets).

Part 1, everyone plays rationally:

| exclusion | proposer groups | independent uniform | line, quadratic loss | plane, distance |
|---|---|---|---|---|
| sequential | one | +0.0515 (17.5 %) | +0.1077 | +0.0231 |
| sequential | half | +0.0519 (17.0 %) | +0.1079 | +0.0233 |
| sequential | all but one | +0.0526 (16.5 %) | +0.1090 | +0.0238 |
| one-shot | one | +0.0472 (0) | +0.1015 | +0.0224 |
| one-shot | half | +0.0504 (0) | +0.1039 | +0.0232 |
| one-shot | all but one | +0.0541 (0) | +0.1083 | +0.0243 |
| veto kept | one | +0.0530 (0) | +0.1078 | +0.0231 |
| veto kept | half | +0.0534 (0) | +0.1080 | +0.0233 |
| veto kept | all but one | +0.0537 (0) | +0.1091 | +0.0238 |
| floor veto | one | +0.0530 (0) | +0.1078 | +0.0231 |
| floor veto | half | +0.0533 (0) | +0.1080 | +0.0233 |
| floor veto | all but one | +0.0536 (0) | +0.1091 | +0.0237 |

In the line and plane families nobody ends below the endowment under any variant. On the line with linear loss every variant gives +0.0674, the value of the mean of the ideals (Section 3d). In the uniform family the largest shortfall under sequential exclusion is 0.157 to 0.165. With proposer groups of one and sequential exclusion, the values are those of the Raiffa one-step rule in Section 3d.

Part 2, one participant vetoes every proposal they may veto; the others play rationally; proposer groups of one, with all but one differing only in the fourth digit:

| exclusion | others, uniform | stubborn member, uniform | others, line, linear loss | others, line, quadratic loss | others, plane |
|---|---|---|---|---|---|
| sequential | +0.0129 (6.9 %) | +0.0004 | +0.0099 | +0.0305 | +0.0021 |
| one-shot | 0 | 0 | 0 | 0 | 0 |
| veto kept | 0 | 0 | 0 | 0 | 0 |
| floor veto, checked | +0.0119 (0) | +0.0205 | +0.0104 | +0.0313 | +0.0021 |

*(Computed.)*

**Larger groups** (`scripts/core/larger_groups.py`; six to eight participants with n + 2 outcomes, 12, 10 and 6 instances, proposer groups of one, every group enumerated as before). The line with linear loss is left out, since every variant gives the mean of the ideals there.

| family | participants | sequential | one-shot | veto kept | floor veto |
|---|---|---|---|---|---|
| independent uniform | 6 | +0.059 (31 %) | +0.047 (0) | +0.047 (0) | +0.048 (0) |
| independent uniform | 7 | +0.054 (33 %) | +0.032 (0) | +0.028 (0) | +0.029 (0) |
| independent uniform | 8 | +0.050 (31 %) | +0.049 (0) | +0.052 (0) | +0.052 (0) |
| line, quadratic loss | 6 / 7 / 8 | +0.128 / +0.151 / +0.155 | +0.123 / +0.141 / +0.140 | +0.128 / +0.151 / +0.155 | +0.128 / +0.151 / +0.155 |
| plane, distance | 6 / 7 / 8 | +0.079 / +0.104 / +0.063 | +0.068 / +0.090 / +0.061 | +0.078 / +0.104 / +0.062 | +0.078 / +0.104 / +0.063 |

In the line and plane families nobody falls below the endowment, at any size or under any variant. In the uniform family the largest shortfall under sequential exclusion is 0.11 to 0.17.

With one stubborn participant, the others keep +0.015 to +0.031 under sequential exclusion in the uniform family, but 27 to 41 percent of them end below their endowment. Under the floor veto they keep +0.016 to +0.020, and nobody is below. In the line and plane families the others keep about the same under both variants (+0.07 to +0.09 on the line, +0.02 to +0.04 in the plane), with nobody below.

The samples are small. The variants are compared on the same instances, but differences between sizes are within the noise. *(Computed.)*

*Reading.*
- **Larger proposer groups gain more.** All but one gains most. With the one-shot fallback, proposer groups of all but one pass the sequential variant with single proposers in every family (in the uniform family, +0.0541 against +0.0515) without harming anyone.
- **Harm comes from the threat point, and it grows with the group.** In unstructured utilities, the paper's sequential exclusion leaves participants below their endowment whatever the proposer groups, because the harm sits in the value of an exclusion. The share rises from about a sixth with three to five participants to about a third with six to eight.
- **Protection and robustness pull apart.**
  - *Keeping the veto* protects each member against the group: nobody falls below the endowment. With rational play the gains stay in the line and plane families at every size computed, and in the uniform family up to five participants. For six and seven participants with unstructured utilities, the sequential variant gained clearly more (at seven, +0.054 against +0.028 on the same instances), while at eight the two were level.
  - *The sequential variant* protects the group against a stubborn member. There, one stubborn member costs most of the gain: in the uniform family the others keep +0.013 of about +0.05. Under a kept veto, or in the one-shot variant, they cost all of it.
  - *A checkable floor veto* has both properties. Stubbornness does not pay under it compared with rational play, but the stubborn member does get more than the others.
- **What the design implies.** Which property matters more depends on the setting, outside the model. Where positions are public enough for floors to be checked, the floor veto combines the two. Where they are not, the choice is between a guarantee for each member and robustness against obstruction.
- **Limits.** All of this assumes complete information, apart from the stubborn member. With private ideals, Section 3h applies unchanged. Which size of proposer group works best in practice is outside the model.

*(Interpretation.)*

## 4. Where CORE stands relative to Gibbard

*Walls and Strategy* gives two exact statements that the CORE paper describes in words.

**The dichotomy.** By Theorem 3, every game form with at least three outcomes is dictatorial or has a participant at some preference for whom no program always computes a best reply. By Theorem 6, with lotteries as outcomes, a non-dictatorial procedure either keeps this barrier or is straightforward and inefficient ex ante. CORE's fallback is the straightforward part: the last participant simply enacts their ideal, so there is nothing to compute. Deliberation, which recovers the ex ante gains, is case (i). The CORE paper's Section 9.5 compares this with incompleteness and leaves the comparison as an analogy. Theorem 3 makes it a theorem about any formalisation of deliberation as a finite game form: what remains is a diagonal of the halting type, in substance Canning's (1992), and with opponents required to be rational it is the absence of a strict Nash strategy (Propositions 4, 5 and 5′ for the cases settled). On some tight forms it fails (Proposition 5″); with three outcomes this needs a common veto, an outcome either participant can impose (Proposition 5‴).

**A floor computable from inside.** In the one-shot variant a participant's endowment needs only the participants' ideals, not a model of anyone's strategy, and a call secures it. This is the computable floor of *Walls and Strategy*, Section 4. In the sequential variant what can be secured without modelling others is the individual floor of the paper's Proposition 2.

**What does not transfer.** Theorems 3 and 6 concern game forms with finitely many strategies and a fixed set of outcomes. CORE's deliberation has neither: proposals may be lotteries and may introduce options that were on no list (the paper's Theorem 3 on where the gains lie). The theorems therefore bound every way of formalising deliberation as a game form, and say that no such formalisation can remove the barrier while recovering the gains. They do not describe deliberation itself, which is what the paper leaves open on purpose. Whether the open search has properties that no finite formalisation has is a question these results cannot reach.

**Turns.** The observation on simultaneity in *Walls and Strategy* (sequential rationality with visible moves removes the rational diagonal in the veto-then-pick example) bears on the sequential variant: calls are public and taken one at a time, and each removal is observed before the next move. With complete information the remainder disappears: the call structure is solved by backward induction, and with random recognition its outcome is one step of Raiffa's procedure in every group (Section 3g). With private information it splits (Section 3h): private attitudes leave the mean as the proposal every type accepts, while private ideals bring the barrier back, since on a line the random ballot is the only strategy-proof rule that harms no one. *(The split is proved; a full equilibrium analysis with private ideals is open.)*

## 5. Bargaining, cycles and fixed points

*(Interpretation throughout.)* Section 9.4 of the CORE paper argues that with a fixed set of options that cannot be mixed, revisions of ballots can only circle a Condorcet cycle; that lotteries dissolve the cycle; and that interim agreements, which lock in a gain for everyone, turn circling into convergence, as in Raiffa's procedure. In the terms of *Cycles and Twists* and *The Switch Between Fixed Point and No Fixed Point*:

- circling is the winding of Section 4 of *Cycles and Twists*: on the cycle there is no fixed point, and a revision that climbs at every step never closes;
- admitting lotteries is the switch "adding values": the cycle is filled into a disc, which has a centre, and the uniform lottery is a fixed point of the cyclic renaming;
- locking in gains makes the process monotone in time: no participant's value can fall back, so the process cannot return to an earlier state, and an increasing bounded sequence converges. This is the switch "acyclic covers glue", with acyclicity in time. Raiffa's procedure is also random dictatorship applied again, one level up, over the improvements on the current benchmark.

So CORE uses two of the three switches between no fixed point and a fixed point: it adds values (lotteries) and it removes cycles (lock-in). The third, going around twice, does not appear.

## 6. Questions

1. **The sequential equilibrium.** By Section 3a, what participants hold in the sequential variant is the endowment plus the weighted surpluses of the groups. Which surpluses groups capture is the remaining question. In the language of thread A the surpluses are data on the poset of sub-electorates, one vector per group, constrained only by the individual rationality of the members. How large the shortfall can be under individual rationality alone is settled in Section 3b: it is a linear program, and it is zero on a line with losses proportional to distance. Which families of surpluses arise from particular bargaining rules in every group is answered for five rules in Section 3d: on a line with linear loss every efficient rule gives the same result, the mean of the ideal points, and with spatial structure the rules hardly realise the harm individual rationality allows. Whether the floor equals the endowment is settled by the criterion of Section 3b: it does for everyone exactly when no group, facing its own random ballot, can harm an outsider, which for squared distance means that every outsider lies in the convex hull of every group, and which for distance always holds for pairs. Open: a closed form of the floor itself where it falls below the endowment (Section 3b gives the bound of a single layer of groups), whether the criterion of Section 3c (both edges linear) holds for any number of members with individual concave losses, what plays its role when some members are convex, and whether the absence of a canonical selection is an obstruction of a definite level. Beyond the line, the mean rule (Section 3e) is a canonical selection that is individually rational and harms no one whenever utilities are concave on a convex outcome space, but it is no longer the only efficient one. It is the least risky of the agreements that are safe for every concave utility, those less risky than the call (Section 3f). The open part of the selection question is therefore what happens outside that class, where the members' particular utilities decide.
2. **Characterisation of the winner lottery.** *Answered negatively in Section 2:* consistency and participation for joint draws, with anonymity, neutrality and unanimity on first choices, leave a convex family containing every scoring rule with uniform tie-breaking. A characterisation of random ballot by conditions on winner lotteries alone needs proportionality or a condition of the strategic kind.
3. **The call structure as a game.** *Answered for complete information in Section 3g:* with a uniformly drawn proposer at every group and undominated votes, the subgame-perfect equilibria are found by backward induction, and their outcome is one step of Raiffa's procedure in every group. With private information (Section 3h): if only attitudes are private, a proposer who wants acceptance for every type proposes the mean, so the outcome is the mean rule; if ideals are private, the mean of declarations invites exaggeration (on a line, the average rule's equilibrium leaves about a third of members below their true endowment), and on a line the random ballot is the only strategy-proof rule that harms no one. What a false position can do is bounded in Section 3h: a participant holds a 1/n share of the fallback, a threat lowers the threatener's own fallback as much as the others' and needs a commitment the protocol does not give, and a lie that is believed moves the agreement on a line by at most that share; declarations that bind recover the true mean at a cost above the gain. With private ideals drawn uniformly on a line, the members can agree on the median of their ideals before knowing each other's: it is strategy-proof and every type prefers it to the fallback in expectation; with a prior concentrated in the middle the types in the tails refuse (Section 3h). Open: the equilibrium of the call game with private ideals when one member proposes an outcome, what can be agreed when some types refuse a rule, and how deliberation can make stated positions credible, which by Section 3h is a question about what participants know of each other and not about the protocol.
4. **Fallbacks compared.** Section 2 gives one side of the comparison between random ballot and maximal lotteries as fallbacks. A second side is the Equality Criterion (working note *The Equality Criterion and Reversal*): random ballot fails it, in the direction of plurality, while maximal lotteries pass, and no strategy-proof Pareto-optimal fallback can pass it. The other side, how manipulable each is when used as the fallback of a consensus procedure, is open.
5. **Proposals inside the call.** Section 3i states a protocol in which a call draws a proposer group that works out a proposal by the same protocol, and an exclusion follows only a veto. The size of the proposer group is treated as a design choice: the computed gains differ only in the third or fourth digit between sizes (Section 3i). Open: how the protocol behaves with private ideals beyond Section 3h, and whether any rule protects excluded members and is robust against a stubborn member when floors cannot be checked.
6. **Width.** [*Agreement and Width*](agreement-and-width.md) gives every participant a width, within which their utility is concave, and compares Nash bargaining from zero with Nash bargaining from the endowment in the one-shot variant. The first is deterministic annealing and a safe agreement at every width; the second splits earlier, moves the mean and rewards a smaller stated width up to the point where the agreement breaks. Open: the sequential variant with these utilities, whether it dilutes that reward as it dilutes hold-up (CORE paper, Section 7.3), and the other rules of Section 3d.

## 7. Material for a follow-up

The CORE paper stays as it is, a standalone introduction to the method. What is new here belongs in a follow-up, once it is settled:

- the characterisation of the fallback from aggregation (Section 2), beside Gibbard's and Hylland's from strategy, and the electorate properties of random ballot;
- the martingale proposition (Section 3), from which the fair-call results, the rule that callers stand in the draw and the sortition result follow, and the reading of the veil as the unrevealed draw;
- the decomposition of holdings (Section 3a), which locates the value shifts of the sequential variant in the surpluses of the groups that form without a participant;
- the rational floor (Section 3b): against individually rational others, what a participant can guarantee is a linear program between the paper's floor and the endowment, and on a line with losses proportional to distance it is the endowment, so that joining is safe exactly when the endowment exceeds the outside option; in general the floor is the endowment for everyone exactly when no group facing its own random ballot can harm an outsider, a condition on single groups (for squared distance: every outsider inside the convex hull of the group; for distance: always true of pairs); under strictly concave loss on a line no group has anything to agree on, and the sequential variant reduces to the one-shot;
- who can agree (Section 3c): with mixed curvature, a group of concave and linear members can improve on its random ballot exactly when both members at its edges are linear (proved for the construction, for two and three members, computed beyond); convex members make agreement almost always possible, and the harm to outsiders follows the same attitudes to risk;
- the negative answer on the electorate side (Section 2): consistency and participation alone do not single out the fallback;
- CORE's exact place relative to Gibbard's theorems (Section 4), with the limit of what the theorems say about open deliberation;
- particular bargaining rules (Section 3d): on a line with linear loss every efficient rule leads to the value of the mean of the ideal points, so there is no selection problem for the holdings, although for a participant outside a group whose peak lies between the members' peaks next to its mean the group's choice among efficient agreements matters; with spatial structure the natural rules hardly harm outsiders (only the utilitarian rule in the plane, slightly), while with unstructured utilities about a fifth of participants end below their endowment under every rule;
- the mean rule (Section 3e): with concave utilities on a convex outcome space, agreeing on the mean of the members' ideals in every group is individually rational, consistent along the removal process (each call is the ideals reflected through the mean and shrunk), and leaves everyone at least at the endowment; on a line with linear loss every efficient agreement gives the members its value, in the plane it is one of many;
- safe agreements (Section 3f): an agreement is weakly better than the call for every concave utility exactly when it arises from the call by pooling outcomes and enacting the block means (Strassen). If every group agrees safely, everyone holds at least the endowment; the outcome is the expected ideal of the eventual dictator given partial information about the draw, and the mean rule, which reveals nothing, is the least risky;
- the call structure as a game (Section 3g): with complete information and a uniformly drawn proposer at every group, accepting exactly what is worth the call is weakly dominant, and the subgame-perfect outcome is one step of Raiffa's procedure in every group, so the calls carry no strategic remainder; the draw that removes can also recognise;
- private information (Section 3h): with public ideals and private attitudes, the mean is the only certain proposal every type accepts, and on a line the proposals every type accepts are exactly the safe ones; with private ideals the barrier returns: on a line the random ballot is the only strategy-proof lottery rule that harms no one, with no harm in the place of efficiency in Gibbard's theorem, and the always-call floor is what survives;
- proposals inside the call (Section 3i): a call draws a proposer group, which finds its proposal by the same protocol with internal exclusions that do not carry over; the floor, the fair draws and the martingale are kept; harm can enter only through the value of an exclusion, as in the paper's sequential variant; keeping the excluded members' veto removes the harm but lets one stubborn member force the random ballot, while a veto limited to the member's floor has both properties if the floor can be checked;
- agreement and width ([*Agreement and Width*](agreement-and-width.md)): for utilities that are concave only within a width, the Nash product from zero is deterministic annealing, a safe agreement that reveals the draw down to the scale of the width, with an exact condition for when it is the mean alone; with the endowment as floor in the one-shot variant the group splits earlier, the mean moves towards isolated participants, and a smaller stated width pays up to a threshold (computed on a few instances);
- whatever comes of the questions in Section 6, in particular the sequential equilibrium and the call game with private ideals.

## References

- Barberà, S. and Sonnenschein, H. (1978). Preference aggregation with randomized social orderings. *Journal of Economic Theory* 18, 244–254.
- Brandt, F., Geist, C. and Peters, D. (2017). Optimal bounds for the no-show paradox via SAT solving. *Mathematical Social Sciences* 90, 18–27.
- Canning, D. (1992). Rationality, computability, and Nash equilibrium. *Econometrica* 60, 877–888.
- Diskin, A., Koppel, M. and Samet, D. (2011). Generalized Raiffa solutions. *Games and Economic Behavior* 73, 452–458.
- Dutta, B., Peters, H. and Sen, A. (2007). Strategy-proof cardinal decision schemes. *Social Choice and Welfare* 28, 163–179; erratum 30 (2008), 701–702.
- Ehlers, L., Peters, H. and Storcken, T. (2002). Strategy-proof probabilistic decision schemes for one-dimensional single-peaked preferences. *Journal of Economic Theory* 105, 408–434.
- Gibbard, A. (1977). Manipulation of schemes that mix voting with chance. *Econometrica* 45, 665–681.
- Gibbard, A. (1978). Straightforwardness of game forms with lotteries as outcomes. *Econometrica* 46, 595–614.
- Heitzig, J. and Simmons, F. W. (2012). Some chance for consensus: voting methods for which consensus is an equilibrium. *Social Choice and Welfare* 38, 43–57.
- Hylland, A. (1980). Strategy proofness of voting procedures with lotteries as outcomes and infinite sets of strategies. Mimeo, University of Oslo.
- McLennan, A. (1980). Randomized preference aggregation: additivity of power and strategy proofness. *Journal of Economic Theory* 22, 1–11.
- Moulin, H. (1980). On strategy-proofness and single peakedness. *Public Choice* 35, 437–455.
- Myerson, R. B. (1991). *Game Theory: Analysis of Conflict.* Harvard University Press (pp. 393–394).
- Raiffa, H. (1953). Arbitration schemes for generalized two-person games. In *Contributions to the Theory of Games II*, Princeton University Press, 361–387.
- Renault, R. and Trannoy, A. (2005). Protecting minorities through the average voting rule. *Journal of Public Economic Theory* 7, 169–199.
- Rothschild, M. and Stiglitz, J. E. (1970). Increasing risk: I. A definition. *Journal of Economic Theory* 2, 225–243.
- Strassen, V. (1965). The existence of probability measures with given marginals. *Annals of Mathematical Statistics* 36, 423–439.
- Trockel, W. (2011). An exact non-cooperative support for the sequential Raiffa solution. *Journal of Mathematical Economics* 47, 77–83.
- *CORE: Consensus Or Random Exclusion* (`papers/CORE.md`); *Four Levels of Obstruction in Social Choice*, *Walls and Strategy*, *Cycles and Twists* (drafts); *Consistency as an Extension Problem*, *The Switch Between Fixed Point and No Fixed Point* (working notes), all in this repository.
