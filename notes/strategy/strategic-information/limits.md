# Limits from Statistics and Coding

*Working note, part of [Strategic Information](README.md), first draft. The README defines an order between methods by Blackwell's comparison of experiments, finds that away from the corners it does not hold exactly for any pair, and reports margins in its place: bits that one strategic ballot carries beyond another, and frequencies of unacceptable winners. It left open whether a tolerance should turn the margins into an order (a question since replaced in its Section 7; question 4 there asks for a bound of this kind). This note collects what statistics and coding theory offer for that question. There is a standard tolerance for Blackwell's order, the deficiency of Le Cam. For the experiments of these notes it is a probability of error, and it is bounded on both sides by the bits already computed. The note also records a literature of quantitative impossibility theorems, which say how large the failure must be for rules that treat voters alike. Two propositions are proved; nothing is computed beyond the numbers in two examples. Conventions as in the README.*

## 1. A tolerance for the order

Blackwell's order asks that one experiment be produced exactly from another. Le Cam (1964) measures by how much this fails. The *deficiency* of B with respect to A is the smallest total-variation distance, in the worst state, between A and a garbling of B. It is zero exactly when A is a garbling of B (for finitely many outcomes), and by his randomization criterion it equals the largest amount by which the risk attainable from A can beat the risk attainable from B, over all decision problems with losses in a unit range. *(Cited; the constant depends on the convention for the distance.)* So the deficiency is a tolerance with a guarantee for every target at once, which is what Section 3 of the README asks of the order itself.

For the experiments of these notes two things have to be said first.

- *Without a distribution the deficiency says nothing new.* In the corners the strategic count is a function of the profile. The distance between two deterministic outcomes is 0 or 1, so the worst-case deficiency is 0 where the order holds and 1 where it fails.
- *With a culture it is a probability of error.* Weight the profiles by a culture π and take the expected distance in place of the worst one.

**Proposition 1 (deficiency as error).** Let A and B be functions of a state drawn from π. Call a *target with unit range* any decision problem whose payoff, for each state and action, lies between 0 and 1. Then the following three numbers are equal:

1. the weighted deficiency of B with respect to A;
2. the probability that the best guess of A from B is wrong, δ = 1 − Σ_b max_a P(A = a, B = b);
3. the largest difference, over all targets with unit range, between the best expected payoff of a rule that reads A and of a rule that reads B.

*Proof.* A garbling K sends each value b to a lottery over values of A. Its expected distance from A is 1 − Σ_{a,b} P(a, b) K(b)(a), which is smallest when K(b) is a most likely a given b. That is 2. For 3, let g(b) be such a most likely value. Any rule r that reads A gives the rule r(g(B)) that reads B, and the two choose the same action unless g(B) ≠ A, which has probability δ and costs at most 1. So no target gives a difference above δ. The target "name the value of A", with payoff 1 for the right value and 0 otherwise, gives exactly δ. ∎ *(Proved here; checked in Lean, `lean/Information/Limits.lean` (`prop1_garbling`, `prop1_guess`, `prop1_targets`, `prop1_name`). The equality of 1 and 3 is the randomization criterion in this special case. A check on a random instance agreed: the largest difference over 20,000 random targets stayed below δ.)*

**For one voter.** Take the state to be the type of one voter, drawn from the culture, and A and B the strategic ballots β_A and β_B at matched polls. Then δ is the share of voters whose ballot under A cannot be told from their ballot under B. It is zero exactly when β_A is a function of β_B, which by the Lemma of the README, Section 2, is the order at that poll when the count of B is the histogram.

**For the count the general form is too strict.** Take the state to be the profile and A and B the strategic counts. Among the targets with unit range is "name the count of A exactly". In a large electorate that is nearly always missed from B unless the order holds, so δ is close to 1 for every pair that is not exactly ordered. The class of all targets is too large to be useful here. What the README compares is the best case for one target, the majority target or the utilitarian one.

**Definition (order up to ε).** For a target T with unit range and a culture, let V_T(M) be the best expected payoff of a rule that reads the strategic count of M, at matched polls. Method A *uses no more strategic information than B up to ε, for T*, if V_T(A) ≤ V_T(B) + ε. *(Definition. It is the deficiency restricted to one decision problem; restricted deficiencies of this kind are in Torgersen 1991 †.)*

For the majority target with payoff 1 for an acceptable winner and 0 otherwise, V_T is the largest probability of electing an acceptable winner from that count. A tolerance in the information is then in the same unit as the worst case of Section 3 of the README, the frequency of unacceptable winners at self-confirming polls, and the two can be added or compared. This answers that question as far as units go. Which ε to accept is a choice, and the notes give no reason for one value. *(Interpretation.)*

## 2. Bits bound the error on both sides

The pair notes report conditional entropies such as H(β_plur | β_appr). Proposition 1 turns the comparison into an error probability, and the two are tied.

**Proposition 2.** Let A take at most k values, and let δ be the probability that the best guess of A from B is wrong. With entropies in bits and h the binary entropy,

  H(A | B) ≤ h(δ) + δ log₂(k − 1)  and  δ ≤ 1 − 2^(−H(A | B)).

*Proof.* The first is Fano's inequality (cited †). For the second, the largest probability of a distribution is at least 2 to the minus its entropy, since the entropy is an average of −log₂ p(a) and each of these is at least −log₂ max p. Apply this to the distribution of A given B = b and average over b. The function 2^(−x) is convex, so the average of 2^(−H(A | B = b)) is at least 2^(−H(A | B)). ∎ *(Proved here from standard facts; both inequalities checked in Lean, `lean/Information/Limits.lean` (`prop2_fano`, `prop2_upper`); the proof of Fano's inequality there is the standard one, per value of B by concavity of −x log x and then over B by concavity of h.)*

So a conditional entropy of zero is exactly an error of zero, which is the Lemma of the README, and a small entropy is a small error. Two readings of figures from the pair notes, for three ballots:

| Bits that A's ballot carries beyond B's | Share of voters misassigned, at least | at most |
|---|---|---|
| 0.03 | 0.3 % | 2.1 % |
| 0.33 | 4.9 % | 20.5 % |

*(Computed from the two inequalities; the entropies are those reported in* Instant Runoff and Plurality *for the plurality ballot against the instant-runoff ballot.)*

**For a target.** The same holds with A replaced by what the target needs. Let W be the Condorcet winner, on the profiles that have one, and C the strategic count of a method at a poll. No rule reading C elects W with probability above 1 − δ, where δ is bounded below through H(W | C) by the first inequality with k = m. This would be a measure of the count that depends on a culture, as question 4 of the README asks: H(W | C) for the majority target, in bits, with a guaranteed meaning in errors. It has not been computed. *(Proposal.)*

## 3. The ladder as a set of capacity bounds

The bounds of *Bounds from Criteria* and *What a Ballot Reveals* are of the kind that coding theory calls converse bounds: they say what cannot be carried, whatever the rule that reads the count.

- A ballot polytope with V vertices carries at most log₂ V bits per voter, and certifying the leader's row takes 2^(m−1) vertices.
- A count of rank r keeps r numbers about the electorate, and the leader's row takes m − 1.
- A voter who holds k possibilities open chooses among at most m^k lotteries (*What a Ballot Reveals*, Proposition 3).

Each is a count of how many messages a channel can tell apart, set against how many the target needs. These bounds are exact and need no culture. Sections 1 and 2 are their counterpart where the order fails by a margin. *(Interpretation; the bounds are proved in the notes named.)*

## 4. Quantitative impossibility theorems

A literature in the analysis of Boolean functions treats the classical impossibility theorems as statements with a size. It concerns sincere ballots under uniformly random profiles, and so the honest axis and stage 1, but it has the form this note is after: how large the failure must be.

- **Rules as decoders.** Young (1988) takes up Condorcet's model, in which votes are noisy readings of a true ranking: the Kemeny rule is the maximum-likelihood estimate of the ranking, and with enough noise the Borda winner is the most likely best alternative. Conitzer and Sandholm (2005) ask for which common rules some noise model with independent votes makes the rule a maximum-likelihood estimator, and find that only some rules qualify. *(Cited from abstracts and from a later paper's account of Young.)*
- **Arrow with a size.** Kalai (2002) gives a Fourier formula for the probability that a rule on three alternatives returns a transitive outcome on a random profile, and a first stability result for balanced rules. Mossel (2012) removes the restrictions: for any number of alternatives, a rule that satisfies independence of irrelevant alternatives and is at a distance ε from the rules that are always transitive returns an intransitive outcome with a probability bounded below in terms of ε. *(Cited.)*
- **Gibbard and Satterthwaite with a size.** Friedgut, Kalai, Keller and Nisan (2011) for three alternatives and neutral rules, Isaksson, Kindler and Mossel † for more alternatives and neutral rules, and Mossel and Rácz (2015) in general: a rule at distance ε from the rules that cannot be manipulated is manipulable at a uniformly random profile with a probability bounded below by an inverse polynomial in the number of voters, the number of alternatives and 1/ε. *(Cited.)*
- **Majority is stablest.** Among balanced rules in which no voter has much influence, majority gives the smallest probability of a cycle (Mossel, O'Donnell and Oleszkiewicz 2010; conjectured by Kalai). *(Cited from Mossel's account.)*

*Reading.* The classical theorems say that a rule which is exact, never cyclic or never manipulable, is a dictatorship. These say that a rule which treats voters nearly alike is inexact by a definite amount. Coding theory has bounds of the same shape, in which a symmetry of a code limits how exactly it can correct errors and the bound says by how much (for quantum codes with a continuous symmetry, Faist and others 2020). Whether the two families of bounds are related beyond their shape is not known to us. The quantitative theorems were not found connected to the contextuality reading of *Four Levels of Obstruction*, of which they would be the quantitative side. *(Interpretation; the searches were short.)*

## 5. Where the comparison with coding stops

In a coding problem the noise does not depend on the code. Here the garbling between the profile and the count is the voters' strategy, which depends on the method and on the poll. Everything above is therefore a statement at a fixed poll, under one of the first two matchings of the README, Section 2. At a self-confirming poll the channel and the message determine each other, and a bound for a fixed channel does not apply as it stands. The worst case of the README is of this second kind. *(Interpretation.)*

## 6. Open questions

1. Compute V_T and H(W | C) in the smooth model. A first step exists: a linear rule fitted to the strategic count at resting polls names the Condorcet winner no more often than the method's own rule, for six methods with three candidates (*The Smooth Model across Methods*, Section 6). The entropy itself has no standard estimator for a count of many shares and was not computed.
2. Pass from one voter to the count. Proposition 1 gives a share of misassigned voters. How that share bounds the loss for a target read from the count of a large electorate is open; misassigned ballots partly cancel in a count.
3. A strategic counterpart of the quantitative theorems: a lower bound on the frequency of unacceptable winners at self-confirming polls for every method whose count has a given rank, in place of the examples and computations of the pair notes.
4. Whether the quantitative Arrow theorem can be stated as a bound on a contextual fraction, which would tie it to *Four Levels of Obstruction*.

## References

- Conitzer, V. and Sandholm, T. (2005). Common voting rules as maximum likelihood estimators. *Proceedings of UAI 2005*, 145–152. arXiv:1207.1368.
- Faist, P., Nezami, S., Albert, V. V., Salton, G., Pastawski, F., Hayden, P. and Preskill, J. (2020). Continuous symmetries and approximate quantum error correction. *Physical Review X* 10, 041018.
- Fano, R. M. (1961). *Transmission of Information*. MIT Press. †
- Friedgut, E., Kalai, G., Keller, N. and Nisan, N. (2011). A quantitative version of the Gibbard–Satterthwaite theorem for three alternatives. *SIAM Journal on Computing* 40, 934–952.
- Isaksson, M., Kindler, G. and Mossel, E. (2012). The geometry of manipulation: a quantitative proof of the Gibbard–Satterthwaite theorem. *Combinatorica* 32, 221–250. †
- Kalai, G. (2002). A Fourier-theoretic perspective on the Condorcet paradox and Arrow's theorem. *Advances in Applied Mathematics* 29(3), 412–426. (Page numbers †.)
- Le Cam, L. (1964). Sufficiency and approximate sufficiency. *Annals of Mathematical Statistics* 35(4), 1419–1455.
- Mossel, E. (2012). A quantitative Arrow theorem. *Probability Theory and Related Fields* 154, 49–88. arXiv:0903.2574. (Journal details †.)
- Mossel, E., O'Donnell, R. and Oleszkiewicz, K. (2010). Noise stability of functions with low influences: invariance and optimality. *Annals of Mathematics* 171, 295–341. †
- Mossel, E. and Rácz, M. Z. (2015). A quantitative Gibbard–Satterthwaite theorem without neutrality. *Combinatorica* 35(3), 317–387. arXiv:1110.5888.
- Torgersen, E. (1991). *Comparison of Statistical Experiments*. Cambridge University Press. †
- Young, H. P. (1988). Condorcet's theory of voting. *American Political Science Review* 82(4), 1231–1244. (Journal details †.)
