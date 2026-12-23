# Agreement and Width

*Working note for thread G of the roadmap, first draft. It asks how agreement under CORE depends on how tightly the participants hold their positions. Each participant gets one number besides an ideal, a width, and two lotteries are compared as the widths vary: the Nash product from zero, which turns out to be deterministic annealing, and the Nash product from the endowment, which is Nash bargaining in CORE's one-shot variant. Four statements are proved, and all are checked in Lean (Proposition 1 in `lean/Consent/RateDistortion.lean`, the others in `lean/Consent/AgreementWidth.lean`, for finitely supported lotteries and rules with finitely many outcomes; for Proposition 2 the rule of the proof is the coupling and Jensen's inequality takes the place of Strassen's theorem; Hoeffding's lemma is in Mathlib). Everything else is computed on a few instances, with one shape of utility, one bargaining rule and the one-shot variant only, and the readings are marked. The note continues [CORE and the Formal Results](core-connection.md), called the CORE note below, in particular its Sections 3c, 3f and 3h, and uses its terms. Sources marked † are cited from memory; the others were looked up, but only abstracts or short excerpts were read.*

## 1. Setting

The outcomes are the points of ℝ^d, in the computations a line or a plane. Participant j has an ideal p_j and a *width* s_j > 0, and the utility

  u_j(x) = exp(−‖x − p_j‖² / (2 s_j²)).

This utility is concave on the ball of radius s_j around the ideal and not beyond it. In the terms of Section 3c of the CORE note, a participant is risk-averse about positions nearer than their width and risk-seeking about positions farther away. A small width is a position held tightly: everything far away is nearly equally bad, as for a participant who states a constraint instead of a preference (CORE paper, Section 9.3). A large width is a position held loosely.

**Remark (width as uncertainty).** Let a participant have the utility exp(−‖x − θ‖² / (2a²)) around an ideal θ that they know only as normally distributed around p with variance b² in every direction. Their expected utility is a positive constant times exp(−‖x − p‖² / (2(a² + b²))). So uncertainty about one's own ideal acts exactly as a larger width, s² = a² + b², and the constant changes neither of the two lotteries below. *(Proved: a Gaussian integral; both lotteries are unchanged when a participant's utility is multiplied by a positive constant.)*

As in the CORE note, R is the random ballot, the uniform lottery over the ideals, and e_j = E_R u_j is the endowment of j. The mean of the ideals is μ and their covariance matrix is C. Two lotteries are considered.

- **The zero lottery.** The lottery q that maximises Σ_j log E_q u_j. This is Nash bargaining with the disagreement point at utility zero, a value below that of every outcome. Nobody can refuse.
- **The endowment lottery.** The lottery that maximises Σ_j log(E_q u_j − e_j) among the lotteries that give every participant at least their endowment. This is the Nash rule of Section 3d of the CORE note at the full group in the one-shot variant, where a participant who refuses receives the random ballot. Participants who cannot gain at all are held at their endowment and left out of the sum. If nobody can gain, it is the random ballot. In the computations a gain below 10⁻⁶ counts as none.

The sequential variant, which the CORE paper recommends for all but small groups, is not treated. There a refusal leads to a call, whose value depends on what smaller groups agree on (Section 3a of the CORE note), and the two lotteries would have to be computed for every group.

## 2. From zero: deterministic annealing

In this section all widths are equal to s, and β = 1/(2s²).

**Proposition 1 (rate and distortion).** Let J be a uniformly drawn participant and let T be an outcome drawn by a rule that may depend on J. The zero lottery is the distribution of T under the rule that minimises

  I(J; T) + β · E‖T − p_J‖²,

the information that the outcome carries about who was drawn, plus β times the expected squared distance to that participant's ideal. *(Proved here; Lean, `prop1` in `lean/Consent/RateDistortion.lean`, in both directions: a finite lottery is a zero lottery exactly when it is the distribution of T under a rule of least cost. It is the standard form of the rate-distortion problem, Rose 1998.)*

*Proof.* For a rule r(t | j) and any lottery q, the mutual information is at most the average over j of the relative entropy of r(· | j) with respect to q, with equality when q is the distribution of T. For fixed q, the average of that relative entropy plus β times the expected squared distance is smallest at r(t | j) proportional to q(t) u_j(t), where its value is −(1/n) Σ_j log E_q u_j. Minimising over q is maximising the Nash product. ∎

So the width is a temperature, and the zero lottery is what deterministic annealing computes at that temperature. The same objective appears in clustering as a mixture likelihood over candidate points (Lashkari and Golland 2007) and in voting as the Nash Max Product rule (Aziz, Bogomolnaia and Moulin 2020), which is the Nash Lottery of Heitzig, Simmons and Constantino (2025) that the CORE paper discusses in its Section 12. That the Nash Lottery with ratings of this shape is deterministic annealing was not found stated in the searches made.

**Proposition 2 (the zero lottery is a safe agreement).** Let q be a zero lottery with finite support. Then there is a signal Z about the draw with q the distribution of E[p_D | Z]. In particular q has mean μ and is less risky than the random ballot, so it is a safe agreement in the sense of Section 3f of the CORE note. *(Proved here. In clustering it is known as the centroid condition †.)*

*Proof.* The objective is concave in q, so q is optimal exactly when c(x) = (1/n) Σ_j u_j(x) / E_q u_j is at most 1 at every outcome x, and then it equals 1 on the support of q. A support point t is therefore a maximum of c, and the gradient of c vanishes there. Writing w_j = u_j(t) / E_q u_j, this says t = Σ_j w_j p_j / Σ_j w_j, and Σ_j w_j = n c(t) = n. Now draw J uniformly and T by the rule r(t | j) = q(t) u_j(t) / E_q u_j. Then T has distribution q, the conditional probability of J = j given T = t is w_j / n, and so E[p_J | T = t] = t. The pair (T, p_J) is of the kind required by Strassen's theorem, with T distributed as q and p_J as R. ∎

**Corollary (no harm when the ideals are within one width).** If no two ideals are farther apart than s, the zero lottery gives every participant at least their endowment. *(Proved here.)*

*Proof.* The support of q lies in the convex hull of the ideals, by the formula for t above. Every point of the hull is within s of every ideal, so every u_j is concave on the hull. By Jensen's inequality for the pair (T, p_J), E[u_j(p_J) | T] ≤ u_j(T), and taking expectations gives e_j ≤ E_q u_j. ∎

This places annealing inside Section 3f of the CORE note. Every safe agreement is E[p_D | Z] for some partial information Z about the draw, with the mean rule at no information and the random ballot at full information. Annealing is one path through that family, with the width deciding how much of the draw is revealed and I(D; Z) measuring it. In the terms of the CORE paper's Section 11, the width decides how far the veil is lifted before the group acts. The guarantee of Section 3f needs utilities that are concave, and the utilities here are concave only within the width. Beyond the corollary the zero lottery can leave participants below their endowment (Section 3).

**Proposition 3 (when the mean alone is the zero lottery).** The point μ is the zero lottery exactly when, for every vector y,

  (1/n) Σ_j exp(y · (p_j − μ)) ≤ exp(s² ‖y‖² / 2),

that is, when the distribution of the ideals is sub-Gaussian with variance proxy s². This requires s² to be at least the largest eigenvalue of C, and it holds whenever no two ideals are farther apart than 2s. *(Proved here; the last statement from Hoeffding's lemma †.)*

*Proof.* By the optimality condition in the proof of Proposition 2, μ is optimal exactly when (1/n) Σ_j exp(−β(‖x − p_j‖² − ‖μ − p_j‖²)) ≤ 1 for all x. Since ‖x − p_j‖² − ‖μ − p_j‖² = ‖x − μ‖² − 2 (x − μ) · (p_j − μ), substituting y = 2β(x − μ) gives the inequality. Its two sides agree to first order at y = 0, and to second order it reads y · C y ≤ s² ‖y‖². For the last statement, y · (p_j − μ) takes values in an interval of length at most 2s‖y‖, and Hoeffding's lemma bounds the left side by exp((2s‖y‖)² / 8). ∎

So there is a width s₁ above which the group agrees on the mean and below which it does not, and s₁² is the smallest variance proxy of the ideals. It is at least the largest eigenvalue of C, which is the critical temperature of the annealing literature (Rose 1998; Bonnaire, Decelle and Aghanim 2020). The two can differ. For two participants they are equal, s₁ is half their distance, and the mean splits into two points that move apart continuously. For a group with an outlier s₁² is larger, and the lottery changes by a jump: a second point appears at a distance. *(Computed for the instances of Sections 3 and 4.)*

Together, the three statements give two scales on the way from large to small widths. While all ideals are within one width of each other, the zero lottery is the mean and harms no one. Down to s₁ it is still the mean, and the participants far from it may hold less than their endowment. This is the observation of the CORE paper's Section 6, that averaging beats the lottery for concave utilities, together with its limit.

## 3. From the endowment

*(Computed, `scripts/core/width_bargaining.py`, parts 1 and 3. Outcomes are grid points, with step 0.01 on the line and 0.025 in the plane.)*

**On a line.** Six participants have the ideals 0, 0.1, 0.25, 1.0, 1.15 and 2.4, with mean 0.817 and standard deviation 0.832. Proposition 3 gives s₁ = 0.898.

| | Zero lottery | Endowment lottery |
|---|---|---|
| One point | down to width 0.90, at the mean | down to width 1.2, at 0.84 to 0.87 |
| Two points | from 0.89 | from 1.1 |
| Three points | between 0.50 and 0.45 | between 0.70 and 0.50 |
| Four, then five points | between 0.12 and 0.09, between 0.09 and 0.07 | the same |
| Mean of the lottery | 0.817 at every width | moves by up to 0.06 |
| Weight on the point nearest 2.4, widths 0.85 and 0.80 | 0.10 and 0.14 | 0.25 |
| Participants below the endowment | at most widths between 1.2 and 0.07, by up to 0.088 | none, by construction |

- **The first split is a jump.** At width 0.89 the zero lottery puts weight 0.03 on a new point at 1.83, far from the mean, and the direct computation agrees with s₁ = 0.898 and not with 0.832. The later splits come close to the widths at which the variance of a cluster equals s² (0.479, 0.103 and 0.075).
- **Who pays under the zero lottery.** The largest shortfall falls on the participant at 2.4 at width 0.90, just before the split. A cluster holds together longer than its farthest member would accept. At width 1.5, where the ideals still span more than one width, nobody is below the endowment, so the corollary is sufficient and not necessary.
- **What the endowment as floor changes.** The group splits earlier, the mean moves towards the isolated participant, and that participant's point gets more weight than their share of 1/6. The endowment lottery therefore leaves the safe class of Section 3f, through its mean. In the CORE note the five rules of Section 3d leave that class in about a third of the groups (Section 3f).
- **Small widths.** The two lotteries converge, and their weights approach the shares of the clusters. At widths from 0.35 to 0.12 both are close to the lottery over the means of the three clusters {0, 0.1, 0.25}, {1.0, 1.15} and {2.4} with weights 1/2, 1/3 and 1/6, which is E[p_D | the cluster of D]. This is a consensus lottery in the sense of the CORE paper's Section 9.3: those who share a compromise pool their shares on it, and the others keep their own. The width decides who pools with whom.

**In the plane.** Seven participants form a group of three, a pair and two single ones. Here s₁ = 0.358, against 0.354 from the largest eigenvalue. The zero lottery splits between widths 0.38 and 0.33, the endowment lottery between 0.45 and 0.38. Both pass through two, three and four points to seven. Under the zero lottery the largest shortfall is 0.017. Under the endowment lottery the single participants hold weights of 0.15 to 0.16 against a share of 0.143, and at width 0.03 no gain above the threshold is left and the result is the random ballot.

**A triangle.** For three participants at the corners of an equilateral triangle with side 0.6, s₁ = 0.255, against 0.245 from the eigenvalue. The lottery goes from the centre directly to three points, which at width 0.25 already lie 0.22 from the centre (the corners are at 0.35). It stays symmetric throughout, so the two lotteries coincide and no symmetry is broken. At width 0.15 and below no gain above the threshold is left. *(Part 3, b and c.)*

**The two ends.** At large widths every utility is concave on the hull of the ideals, the mean is safe for everyone (Section 3e of the CORE note), and both lotteries are at or near it. At small widths the loss of every participant is concave at all the distances between ideals, which is the situation of the proposition on concave loss in Section 3b of the CORE note, where nothing can be agreed. Here that holds only in the limit. These utilities are flat at the ideal, so moving one's own point inwards by a small δ costs of the order δ², while the other's point moving inwards gains of the order δ · exp(−d²/(2s²)) for ideals at distance d. For two participants some gain therefore exists at every width, and it becomes negligible fast: at widths of 0.3 for a distance of 1 it is of the order 10⁻⁵. *(The expansion is proved for two participants; the entries "random ballot" in this note mean that no gain above the threshold was found.)*

## 4. Mixed widths

*(Computed, part 2. All statements are for the endowment lottery unless said otherwise.)*

**Two participants** at 0 and 1, with widths s_A and s_B. Entries are the points of the lottery with their weights.

| s_A \ s_B | 2 | 0.6 | 0.45 | 0.3 | 0.15 |
|---|---|---|---|---|---|
| 2 | 0.50 | 0.56 | 0.60 | 0.02 (0.27), 0.78 (0.73) | 0.00 (0.47), 0.95 (0.53) |
| 0.6 | 0.44 | 0.50 | 0.54 | 0.01 (0.45), 0.89 (0.55) | 0.00 (0.49), 0.98 (0.51) |
| 0.45 | 0.40 | 0.46 | 0.15 (0.50), 0.85 (0.50) | 0.01 (0.49), 0.95 (0.51) | 0.00 (0.50), 0.99 (0.50) |
| 0.3 | 0.22 (0.73), 0.98 (0.27) | 0.11 (0.55), 0.98 (0.45) | 0.05 (0.51), 0.99 (0.49) | 0.01 (0.50), 0.99 (0.50) | random ballot |
| 0.15 | 0.04 (0.53), 1.00 (0.47) | 0.02 (0.51), 1.00 (0.49) | 0.01 (0.50), 1.00 (0.50) | random ballot | random ballot |

- They agree on one point when both widths are at least about half their distance, and the point lies towards the one with the smaller width.
- When one width is small, that participant gets a point near their own ideal with most of the weight, and the other gets their own ideal with the rest.
- When both are small, the gain is negligible (Section 3, the two ends).

**Stating a smaller width.** Let both have the true width 2, and let the first state a smaller one. The agreed point moves from 0.50 to 0.38 as the stated width falls to 0.40, and the first participant's true value rises from 0.969 to 0.982, while the second's falls from 0.969 to 0.953. At a stated width of 0.30 the agreement splits and the first participant's value drops to 0.965, below what the true width gives. *(Part 2c.)*

This bears on three statements made elsewhere.

- **Private attitudes.** Section 3h of the CORE note shows that private attitudes cost nothing when the ideals are public: the mean is acceptable for every concave utility. A width is an attitude in that sense, since it leaves the ideal where it is, but it leaves the concave class as soon as some ideal is farther away than the width. A participant with a small stated width rejects the mean, and the result of Section 3h does not cover them.
- **Overstating losses.** The CORE paper (Section 9.2) notes that claiming to be badly served by a proposal is costly and may still pay. Here it pays up to a threshold and then turns against the claimant. A stated width leaves everyone else's endowment as it was, since endowments depend on the others only through their ideals (the paper's Proposition 4). It changes what the stating participant appears willing to accept.
- **The stubborn member.** In the limit of a very small stated width the participant accepts nothing but their own ideal. This is the stubborn member of Section 3i of the CORE note, who in the one-shot variant reduces the outcome to the random ballot.

All of this is in the one-shot variant, where every participant is pivotal. The CORE paper (Section 7.3) argues that the sequential variant dilutes what a single refusal can extract to the order of 1/n. Whether it dilutes the reward for a small width in the same way was not computed.

**Six participants** on the line of Section 3, with widths 1.5 (wide) or 0.2 (narrow).

| Pattern | Endowment lottery | Largest gain |
|---|---|---|
| all wide | one point, 0.84 | 0.14 |
| all narrow | 0.12, 1.07, 2.40 | 0.05 |
| participant at 2.4 wide, the rest narrow | 0.12, 1.10, 2.40 | 0.06 |
| participant at 2.4 narrow, the rest wide | 0.49, 2.37 | 0.03 |
| edges (0 and 2.4) wide, inside narrow | 0.16, 1.12, 2.16 | 0.11 |
| edges narrow, inside wide | 0.09, 0.89, 2.36 | 0.01 |

- One wide participant among narrow ones changes little: the three points remain. Under the zero lottery that participant is absorbed and ends 0.08 below the endowment.
- Narrow edges leave almost nothing to gain even when everyone inside is wide. Wide edges allow gains with a narrow inside. This agrees with Section 3c of the CORE note, where the members at the edges decide.

## 5. How tree-like

As the width shrinks, a single agreement differentiates into several points. Whether this happens as a tree has a known criterion and two caveats.

- **Criterion.** In rate-distortion theory, descriptions at successive rates can be arranged as a tree without loss exactly when the optimal solutions at those rates form a Markov chain, which holds for a Gaussian source with squared error and fails for some sources (Equitz and Cover 1991). For the zero lottery this would mean that the signals Z of Proposition 2 at different widths are ordered by Blackwell's order. *(Cited; the application is a reading.)*
- **Computed.** In the instances of Section 3 the number of support points never fell as the width shrank. For the zero lottery, the lottery at each width was less risky than the lottery at the next smaller width, up to the resolution of the grid. For the endowment lottery this fails, because the mean moves. *(The test is in the convex order of the outcomes, which is weaker than Blackwell's order on the signals.)*
- **Jumps.** By Proposition 3 and Section 3, a split need not be a continuous branching. With an outlier, and for the triangle, new points appear at a distance.
- **Modes.** A related tree, the modes of the summed utilities as the width varies, is a tree in one dimension and need not be one in the plane: three equal Gaussians at the corners of a triangle can have four modes (Carreira-Perpiñán and Williams 2003). The lotteries here are not the modes, and no such case was seen, but none was searched for.

## 6. Reading

*(Interpretation throughout.)*

The outline of a follow-up to the CORE paper puts the mechanism in one sentence: everything CORE adds to its fallback is negotiation over how much of the draw to reveal before acting. In this note the widths answer how much. A group reveals the draw down to the scale at which its members hold their positions, and no further.

- **Agreement comes in degrees.** Between consensus and the random ballot lie partial agreements, the consensus lotteries of the CORE paper: a lottery over a few compromise points. Their number is the number of camps the group has at its present widths.
- **A camp holds when its spread is within its members' widths.** For the whole group under the zero lottery this is exact, in the form of Proposition 3. For smaller clusters and for the endowment lottery it is a rule of thumb from a few instances.
- **Letting go is mutual.** One participant's width does not merge a cluster. The members at its edges have to hold loosely. In the CORE paper's words, someone has to relax a constraint, and only the person who holds one can give it up.
- **The floor protects and pays.** The endowment as floor keeps everyone at their endowment, which the zero lottery does not. By the same means it moves the agreement towards whoever holds on more tightly, up to the point where the agreement breaks. This is the comparison of risk attitudes under the Nash solution that the CORE paper cites from Kihlstrom, Roth and Schmeidler (1981), here with a threshold, and it is the hold-up of the paper's Section 7.3 in a graded form.
- **A tension.** Agreements that keep the mean give no reward for holding tightly, and only those who hold loosely enough accept them. Agreements that everyone accepts reward it.

The widths are taken as given. How they change in deliberation, which is where agreement would actually come from, is not modelled, and the CORE paper leaves deliberation without rules on purpose.

## 7. Related work

- **Annealing.** Rose (1998) derives deterministic annealing within rate-distortion theory and describes the cluster splits as phase transitions. The first transition at the largest eigenvalue of the covariance is in Bonnaire, Decelle and Aghanim (2020). Proposition 3 states the exact condition for the first split, which was not looked for in that literature.
- **Posterior means.** For a state on a line, the distributions of posterior means that some signal can induce are exactly the mean-preserving contractions of the prior (Gentzkow and Kamenica 2016, from Blackwell's theorem). Part 3 of the proposition in Section 3f of the CORE note is this statement with the random ballot as the prior.
- **A floor for everyone in clustering.** Chen, Fain, Lyu and Munagala (2019) call a clustering with k centres proportional if no group of at least n/k points has a centre that all of them are closer to, and show by example how minimising total distance fails it. This is the nearest relative of the difference between the two lotteries. It has a fixed number of centres and no lotteries.
- **Tolerance.** In the bounded-confidence model of Hegselmann and Krause (2002) † agents average only the opinions within a fixed distance of their own, and the population settles into several camps whose number falls as that distance grows. It is a model of how opinions move, with the tolerance fixed, where this note fixes the opinions and asks what can be agreed.
- **Constraints in the mind.** Gradient symbolic computation, a continuous relative of optimality theory, seeks a state of greatest harmony while a second force of growing strength drives it to a discrete one (Smolensky, Goldrick and Mathis 2014). In a later version structures are drawn with probability proportional to exp(H/T), for a harmony H and a temperature T (Tupper, Smolensky and Cho 2018). As here, a landscape sharpens until an outcome stands out. There the discrete outcomes are given, and here the points come out of the ideals.
- **Not found.** Annealing or rate-distortion with a constraint for every point, which is what the endowment lottery is. The searches were short, and absence from them is weak evidence.

## 8. Limits and open questions

- One shape of utility, one bargaining rule, the one-shot variant, and one configuration for each case.
- Outcomes are grid points. Statements about the convex order hold up to the grid.

1. The sequential variant with these utilities: the lotteries of every group with the call as disagreement point, who ends below the endowment, and whether the reward for a small stated width shrinks with the size of the group.
2. Does the endowment lottery have a description of the kind Proposition 1 gives for the zero lottery, as a rate-distortion problem with a constraint for every participant?
3. Is there a condition for the first split of the endowment lottery in the manner of Proposition 3? In the instances it lies above s₁.
4. For which configurations of ideals do the zero lotteries at different widths form a chain in Blackwell's order? *For independent, evenly divided yes-or-no questions they do* (*Order from Splits*, `order-from-splits.md`, Propositions 2 and 3).
5. The other rules of Section 3d of the CORE note with these utilities.
6. Stated widths as strategies: is there an equilibrium, and how far from the true widths?
7. Widths that change in the course of deliberation.

## References

Looked up (abstracts or short excerpts only):

- Aziz, H., Bogomolnaia, A. and Moulin, H. (2020). Fair mixing: the case of dichotomous preferences. *ACM Transactions on Economics and Computation*. doi:10.1145/3417738. arXiv:1712.02542.
- Bonnaire, T., Decelle, A. and Aghanim, N. (2020). Cascade of phase transitions for multi-scale clustering. arXiv:2010.07955.
- Carreira-Perpiñán, M. Á. and Williams, C. K. I. (2003). An isotropic Gaussian mixture can have more modes than components. Informatics Research Report EDI-INF-RR-0185, University of Edinburgh.
- Chen, X., Fain, B., Lyu, L. and Munagala, K. (2019). Proportionally fair clustering. *Proceedings of the 36th International Conference on Machine Learning*, PMLR 97, 1032–1041.
- Equitz, W. H. R. and Cover, T. M. (1991). Successive refinement of information. *IEEE Transactions on Information Theory* 37(2), from page 269.
- Gentzkow, M. and Kamenica, E. (2016). A Rothschild-Stiglitz approach to Bayesian persuasion. *American Economic Review* 106(5), 597–601.
- Lashkari, D. and Golland, P. (2007). Convex clustering with exemplar-based models. *Advances in Neural Information Processing Systems* 20.
- Rose, K. (1998). Deterministic annealing for clustering, compression, classification, regression, and related optimization problems. *Proceedings of the IEEE* 86(11).
- Smolensky, P., Goldrick, M. and Mathis, D. (2014). Optimization and quantization in gradient symbol systems: a framework for integrating the continuous and the discrete in cognition. *Cognitive Science* 38(6), 1102–1138.
- Tupper, P., Smolensky, P. and Cho, P. W. (2018). Discrete symbolic optimization and Boltzmann sampling by continuous neural dynamics: gradient symbolic computation. arXiv:1801.03562.

As cited in the CORE paper and the CORE note:

- Heitzig, J., Simmons, F. W. and Constantino, S. M. (2025). Fair group decisions via non-deterministic proportional consensus. *Social Choice and Welfare* 64(1), 345–371.
- Kihlstrom, R. E., Roth, A. E. and Schmeidler, D. (1981). Risk aversion and solutions to Nash's bargaining problem. In O. Moeschlin and D. Pallaschke (eds.), *Game Theory and Mathematical Economics*, North-Holland, 65–71.
- Strassen, V. (1965). The existence of probability measures with given marginals. *Annals of Mathematical Statistics* 36, 423–439.

Cited from memory, not checked (†):

- Hegselmann, R. and Krause, U. (2002). Opinion dynamics and bounded confidence: models, analysis and simulation. *Journal of Artificial Societies and Social Simulation* 5(3).
- Hoeffding, W. (1963). Probability inequalities for sums of bounded random variables. *Journal of the American Statistical Association* 58, 13–30.
