# What Amplitudes Hold

*Working note for key question K5 of the roadmap, test 9 of* Agreement between Views: *which models of the loops of this repository quantum measurements can produce. This is the first step, the loop of three contexts with unsharp questions. With sharp questions amplitudes hold nothing there. With unsharp ones the answer depends on how sharp the questions are, and the note finds what amplitudes add to mere noise: two readings of one question of sharpness η can contradict each other with chance 1 − η², where noise alone gives 1 − η. Propositions are proved here unless marked; Proposition 2 is checked in Lean, `lean/Loops/UnsharpOperators.lean`, with the arithmetic of the proof by eigenvectors in `lean/Loops/UnsharpReadings.lean`; computations are in `scripts/contextuality/unsharp_readings.py`. The setting, with its inequality, is that of Liang, Spekkens and Wiseman (2011) and of Kunjwal and Ghosh (2014). Readings are marked.*

## 1. The setting

The loop is the Liar on a triangle: three questions with the answers yes and no, asked two at a time, and each pair is to give different answers. No assignment of answers does this for more than two of the three pairs. A model gives each pair a joint lottery, and we look at the mean chance R that a pair differs. For models that come from a whole, R ≤ 2/3.

In quantum theory a *sharp* question is a projection. Three sharp questions that can be asked two at a time can be asked all at once †, so they have a whole, and R ≤ 2/3 (*Agreement between Views*, Section 3). An *unsharp* question is a pair of effects E₊ + E₋ = 1 that need not be projections. We take the usual family: a question of *sharpness* η is

  E± = (1 ± ηA)/2, with A a sharp question with the values ±1, and 0 ≤ η ≤ 1.

It answers as A does with chance η and by a fair coin otherwise. Two questions are asked together by four effects that add up to each of them, and such a joint measurement, where one exists, is not unique.

## 2. Without a bound on sharpness, everything and nothing

**Proposition 1.** Every model of every system of contexts in which the views agree on shared variables is produced by unsharp questions, in every state, on a system of any size.

*Proof.* Let every effect be a number times the identity: the effect of an answer its chance in the model, the effect of a joint answer its joint chance. They are positive, add up as required because the views agree, and give the model in every state. ∎ *(Lean: `every_model` in `lean/Loops/CoinEffects.lean`, for a model whose views agree on single variables; if they agree on all shared variables, so do the joint effects, `every_model_full`.)*

Such questions have sharpness zero. They are coins, and the state has no part in them. So "what do amplitudes hold with unsharp questions" has no content until the sharpness is fixed. For the triangle the known form of this is the inequality of Liang, Spekkens and Wiseman: if each question answers from a whole with chance η and from noise otherwise, then R ≤ 1 − η/3. *(Cited, through the account in Kunjwal and Ghosh 2014.)*

## 3. One question read twice

The smallest case is not the triangle. It is one question read twice, with the demand that the two readings differ: the Liar in one sentence. For a sharp question the two readings agree.

**Proposition 2.** Let a question of sharpness η be read twice by one joint measurement. In a system of any size, with real, complex or quaternionic amplitudes:

(a) the two readings differ with chance at most 1 − η², and this is reached;

(b) if all the effects commute, they differ with chance at most 1 − η, and this is reached.

*Proof.* Both readings have the effects E±, so the effect of "yes, then no" equals that of "no, then yes"; call it D. The other two are E₊ − D and E₋ − D, so 0 ≤ D ≤ E₊ and D ≤ E₋, and the readings differ with chance 2⟨D⟩. (b) Where everything commutes, D is at most the smaller of (1 + η)/2 and (1 − η)/2 at every point. (a) Let η < 1, let c be the largest value of D and ψ a state on which it is taken. Then c times the projection on ψ lies below E₊ and below E₋, which says c ⟨ψ, E±⁻¹ ψ⟩ ≤ 1. If ψ gives the answers of A the chances p and 1 − p, the two conditions are c (2p/(1 ± η) + 2(1 − p)/(1 ∓ η)) ≤ 1. Their sum is 4c/(1 − η²) ≤ 2. Equality holds for p = 1/2, c = (1 − η²)/2 and D that multiple of the projection on ψ. For η = 1 the effects are projections onto complementary parts and D = 0. ∎ *(Lean for the arithmetic: `differ_le`, `differ_reached`, `commuting_le`. Computed for a two-level system by optimisation over all joint measurements.)*

*The bound for every effect.* The bound in (a) has a proof without eigenvectors, which holds in any dimension and for any effect E, not only for a sharp question mixed with a fair coin: two readings of E differ with chance at most 4⟨E(1 − E)⟩. Write ψ = (1 − E)ψ + Eψ. Since D is positive, ⟨D(x + y), x + y⟩ ≤ 2⟨Dx, x⟩ + 2⟨Dy, y⟩. With x = (1 − E)ψ, where D ≤ E, and y = Eψ, where D ≤ 1 − E, the right side is at most 2⟨E(1 − E)ψ, ψ⟩, and the chance is 2⟨Dψ, ψ⟩. For sharpness η, E(1 − E) is (1 − η²)/4 times the identity. *(Lean, for real inner product spaces, which complex and quaternionic ones are with the real part of their product: `differ_le_effect`, `differ_le_sharpness`; reached in every state that gives the answers of A equal chances, `differ_attained`; (b) `commuting_differ_le`, `commuting_attained`. That the bound 4⟨E(1 − E)⟩ is reached for other effects is not examined.)*

*In print.* For a two-level system (a) follows from a known condition and is not stated there. Kunjwal and Ghosh (2014, Equations 9 to 15) give every joint measurement of two questions of sharpness η along axes n₁, n₂ by a number α and a vector a, with the two conditions under which the four effects are effects, and the effect of "the readings differ" as (1 − α/2) + a·σ/2. For equal axes the conditions read √(4η² + |a|² + 4η|n·a|) ≤ α ≤ 2 − |a|, so |a| ≤ 1 − η², and the largest value of that effect is 1 − η², taken at a at right angles to the axis. The paper uses the conditions for three different axes and does not take this case. For systems of any size, and for the commuting case (b), we found nothing; Liang, Spekkens and Wiseman (2011) and Busch and Heinosaari (2008) do not treat one question read twice. *(The first paper read in its Sections I to VI; the step for equal axes is ours.)*

So an unsharp question can contradict itself, a sharp one cannot, and how often is fixed by the sharpness alone.

**What the amplitudes add.** With noise alone the readings differ when the coin decides, and the state has no say. In (a) the state has. In the joint measurement that reaches 1 − η², "the readings differ" is answered with chance 1 − η² in the state ψ, which is undecided on A, and never in the state opposite to ψ. So the difference of two readings of one question is itself a question, complementary to the first, and what is lost in sharpness on the one is available on the other. With noise the difference of two readings is about nothing. *(The first three sentences are the proof read out, the opposite state for a two-level system; the last two are a reading.)*

## 4. The loop of three

**Proposition 3.** For questions of sharpness η, amplitudes of all three kinds produce on the triangle

  R = 1 − η²/3,

and complex amplitudes on a two-level system also produce, for η ≤ √3 − 1,

  R = 1 − (1 − η²/2 − √((1 − η²/2)² − η²))/2,

which is the larger of the two below η ≈ 0.548.

*Proof.* For the first, ask one question A as the first and the second, and its negation as the third. A question and its negation are read together by reading once, and differ always. The first and second are read together as in Proposition 2. For the second, take three axes at 120 degrees in a plane of the ball of states and a state at right angles to the plane. For each pair there is a joint measurement whose "different" is a question about that state, and the conditions of positivity give the value. ∎ *(The second by hand and computed. Its value is that of Kunjwal and Ghosh 2014, who give 0.8114 at η = 2/3; the formula reproduces it.)*

Noise alone gives 1 − η/3 by the first construction with Proposition 2 (b), which is the bound of Section 2. So amplitudes go beyond it for every sharpness strictly between 0 and 1, and by the simplest means: a question asked twice. Kunjwal and Ghosh look only at triples that cannot be asked all at once, which for their axes needs η > 2/3; the first construction lies outside that, since its three questions can be asked all at once at every sharpness, though not by the three joint measurements used.

*Computed, for a two-level system and three questions of one sharpness, over all axes, states and joint measurements.*

| η | real | complex | quaternionic | 1 − η²/3 | axes at 120° | noise, 1 − η/3 |
|---|---|---|---|---|---|---|
| 0.1 | 0.9967 | 0.9975 | 0.9975 | 0.9967 | 0.9975 | 0.9667 |
| 0.3 | 0.9700 | 0.9758 | 0.9758 | 0.9700 | 0.9758 | 0.9000 |
| 0.5 | 0.9167 | 0.9215 | 0.9215 | 0.9167 | 0.9215 | 0.8333 |
| 0.6 | 0.8800 | 0.8800 | 0.8800 | 0.8800 | 0.8695 | 0.8000 |
| 0.7 | 0.8367 | 0.8367 | 0.8367 | 0.8367 | 0.7639 | 0.7667 |
| 0.9 | 0.7300 | 0.7300 | 0.7300 | 0.7300 | none | 0.7000 |

So on a two-level system the two constructions are the best there are, as far as the search shows. Real amplitudes reach only the first: their states form a disc, and the second needs a direction at right angles to a plane of questions. Quaternionic amplitudes, with a ball of dimension five, reach no more than complex ones. The difference between real and complex is one of the smallest system only, since a complex system of two levels can be written as a real one of four. *(Computed; the last sentence is standard †.)*

For the Liar of n sentences with n odd the first construction gives 1 − η²/n against 1 − η/n for noise: the questions alternate between A and its negation, and one pair is the same question twice. *(As Proposition 3.)*

## 5. Fraction and loss

For the first construction the part of the model that comes from a whole, its noncontextual fraction, is exactly η²: an assignment that satisfies the two certain pairs gives the first two questions the same answer, and the model does so with chance η². With noise alone it is η. The loss of *Numbers on Loops*, the least mean divergence from a whole, per context and in nats:

| η | 0 | 0.1 | 0.3 | 0.5 | 0.7 | 0.9 | 1 |
|---|---|---|---|---|---|---|---|
| fraction | 0 | 0.01 | 0.09 | 0.25 | 0.49 | 0.81 | 1 |
| loss | 0.405 | 0.389 | 0.319 | 0.232 | 0.140 | 0.046 | 0 |

At η = 0 it is log (3/2), the loss of the Liar itself. *(Computed.)* So for the smallest loop there is one curve between the two ends of test 9: questions that tell nothing, which hold the whole paradox, and questions that tell everything, which hold none of it.

## 6. What this says about the frame

- *Agreement between Views* has "a claim to more certainty than the distribution holds" as its reading of a paradox. Here the exchange has a number. A question that is certain of its answer to the degree η can be made to disagree with itself to the degree 1 − η², and three such questions to form a Liar to that degree. *(A reading of Propositions 2 and 3.)*
- What amplitudes add to distributions on this loop is not in the questions. It is in what joins them: the joint reading of two questions carries a question of its own. With distributions the joint reading of a question with itself carries nothing. This agrees with the remark there that a phase belongs to a passage between views and not to a view. *(A reading.)*
- The three joint measurements of the first construction are not parts of one measurement of all three questions, though one exists. The paradox is in the choice of instruments for the pairs. This is the case of views that agree on overlaps and have a whole, read by instruments that have none. *(Elementary; the last sentence is a reading.)*

## 7. What is not covered

- Systems of more than two levels in Section 4, questions of unequal sharpness, and questions that are not a sharp one mixed with a fair coin, for which there is the upper bound 4⟨E(1 − E)⟩ on two readings of one question (Section 3). Proposition 2 holds for every size.
- Whether sharpness in the sense used here is the right measure. It is the largest certainty that any state gives to an answer, less one half, doubled.
- The other loops of test 9: the majority cycles of three and of four alternatives, whose contexts are statements about rankings and not pairs of questions, and the loop of two contexts with an adversary. From four contexts on sharp questions already hold something (Araújo and others 2013), and the comparison with unsharp ones is not made.
- A proof that the two constructions are the best on a two-level system.

## References

How far each was read is said in brackets. † cited from memory, not looked up.

- Araújo, M., Quintino, M. T., Budroni, C., Terra Cunha, M. and Cabello, A. (2013). All noncontextuality inequalities for the n-cycle scenario. *Physical Review A* 88, 022118. arXiv:1206.3212. [As in *Agreement between Views*.]
- Busch, P. and Heinosaari, T. (2008). Approximate joint measurements of qubit observables. *Quantum Information and Computation* 8, 797–818. arXiv:0706.1415. [Sections 1 to 4.1; journal details †.]
- Kunjwal, R. and Ghosh, S. (2014). Minimal state-dependent proof of measurement contextuality for a qubit. *Physical Review A* 89, 042118. arXiv:1305.7009. [The inequality, the family of questions, the range of sharpness and the largest violation, in extracts.]
- Liang, Y.-C., Spekkens, R. W. and Wiseman, H. M. (2011). Specker's parable of the overprotective seer: a road to contextuality, nonlocality and complementarity. *Physics Reports* 506, 1–39; erratum 666, 110–111 (2017). arXiv:1010.1273. [Abstract and erratum; the inequality through Kunjwal and Ghosh.]
- *Agreement between Views*; *Numbers on Loops*; *More than Loops* (working notes, this repository).
