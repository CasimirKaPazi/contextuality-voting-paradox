---
title: "Representative Consistency with Lotteries"
subtitle: "Which lottery rules survive districting (draft)"
author: "Kōmyō (Hiveism) and Claude (Anthropic)"
date: 2026-12-05
abstract: |
  A voting rule is representatively consistent, in the sense of Chambers (2008), if it gives the same result whether the votes are aggregated directly or through districts, for every way of drawing the districts. For deterministic rules Chambers showed that only priority rules have this property, in which numbers of votes play no role, and remarked that lotteries might restore neutrality between the alternatives. We classify the rules that return a lottery over the alternatives voted for. They form a small family: a chain of alternatives that win whenever voted for, on top of a geometric rule, in which the voters are lined up by a fixed order of their alternatives and the voter in position $i$ is drawn with weight $r^i$. The random ballot, $r = 1$, is the only neutral rule in the family. Apart from deterministic priorities placed on top of it, it is also the only rule that stays consistent when the districts do not draw independently. If districts count once each instead of by size, no lottery rule is consistent. The proofs are elementary; the two-alternative case is the gambler's ruin.
documentclass: article
mainfont: "Libertinus Serif"
mainfontoptions:
  - FallbackFonts={DejaVu Sans}
---

*Draft, December 2026. First version, written before the formal checks, which are recorded in Section 9. Statements are marked as cited, proved, computed, or interpretation in Section 9. The scripts are in the repository github.com/CasimirKaPazi/contextuality-voting-paradox; paths are given relative to it.*

## 1. Introduction

Nine voters choose between two alternatives, and four of them vote for $a$. Divided into three districts with two, two and no votes for $a$, the majority of district majorities is for $a$; divided with one, one and two, it is against. The result depends on the districts and not only on the votes. This is the mechanism behind gerrymandering, the referendum paradox and the paradoxes of Ostrogorski and Anscombe.

Chambers (2008) asked which rules are free of it. Voters each vote for one alternative. For any partition of the voters into districts, the rule is applied in every district, every voter is then treated as having voted for the result of their district, and the rule is applied again. A rule is *representatively consistent* if this always gives what the rule gives directly. Chambers' answer for deterministic rules is that very little survives. With unanimity and anonymity, the consistent rules are the *partial priority rules*: the alternatives form a semilattice, and the result is the meet of the votes cast. If the result must be an alternative that received a vote, the alternatives are in a fixed order and the first one that received any vote wins. Numbers of votes play no role in these rules, and the alternatives are not treated alike. Chambers notes that neutrality "can also be captured when lotteries are permitted" and leaves it there.

This paper takes up that sentence. A rule now returns a lottery over the alternatives that received votes; every district draws its result; and consistency asks that the lottery of the two-stage procedure equals the lottery of the rule. One rule obviously qualifies. The *random ballot* draws a voter uniformly and enacts that voter's vote, and drawing a district with probability proportional to its size, then a voter uniformly within it, draws every voter with the same probability. The question is what else there is.

**Results.**

1. *Classification (Theorem 1).* The consistent rules are a chain of alternatives that win for certain whenever voted for, on top of a *geometric rule*: the remaining alternatives are in a fixed order, the voters are lined up by the order of their alternatives, and the voter in position $i$ is drawn with weight $r^i$, for one number $0 < r \le 1$. With two alternatives and $k$ of $n$ votes for the favoured one, it wins with probability $(1 - r^k)/(1 - r^n)$.
2. *Neutrality (Corollary 2).* The random ballot, the case $r = 1$ with no chain, is the only consistent rule that treats the alternatives alike. So lotteries capture neutrality in exactly one way.
3. *Dependent draws (Theorem 3).* If consistency is to hold for every joint law of the districts' draws, and not only for independent draws, the geometric rules with $r < 1$ drop out. Apart from deterministic priorities, only the random ballot remains, and this characterisation does not mention neutrality. For $r < 1$ the effect of a correlation between two districts has a definite sign.
4. *Districts counted once (Proposition 5).* If every district counts as one vote for its result, whatever its size, only the deterministic priority rules are consistent. A lottery survives a hierarchy only where a district carries its size upward.

The proofs use profiles of two and three voters and one conserved quantity. For a geometric rule the expectation of $r$ raised to the number of votes is preserved by every district's draw; for the random ballot the expectation of the number of votes itself is. The first needs independent draws and the second does not, which is the whole content of the third result.

**Why the deterministic method does not carry over.** Chambers' proof rests on replication invariance: a profile and its $m$-fold copy have the same result, which follows from his axioms. For lottery rules this is false. A geometric rule with $r < 1$ responds to absolute numbers of votes, and only the random ballot and the priority rules are replication invariant (Section 7).

Section 2 states the setting. Section 3 describes the rules. Sections 4 to 6 contain the three results with their proofs. Section 7 collects remarks on the family, Section 8 relates the results to other work, and Section 9 gives the status of every statement and the open problems.

## 2. Setting

Let $X$ be a finite set of *alternatives* with at least two elements. A *profile* is a finite non-empty family of votes, one alternative for each voter. Rules will be anonymous, so a profile is given by its vector of counts $k = (k_x)_{x \in X}$, with $n = \sum_x k_x \ge 1$ voters. Write $e_x$ for the profile of one voter who votes $x$.

A **rule** $f$ assigns to every profile $k$ a lottery $f(k)$ over $X$. Throughout, except where said otherwise, rules satisfy the

- **support condition:** $f(k)$ gives positive probability only to alternatives $x$ with $k_x > 0$.

This is Chambers' *positive vote-share*, read for lotteries. It implies unanimity: if all voters vote $x$, the result is $x$.

A **grouping** of a profile $k$ is a partition of its voters into groups, with count vectors $k^1, \dots, k^D$ that add up to $k$ and sizes $n_d = |k^d|$. The **two-stage procedure** draws a result $Y_d$ in every group $d$ with law $f(k^d)$, independently between the groups, forms the profile

$$K = \sum_{d=1}^{D} n_d \, e_{Y_d},$$

in which every member of a group votes for the result of the group, and applies $f$ to it. Its lottery is the expectation of $f(K)$.

- **Representative consistency:** for every profile $k$ and every grouping, $\mathbb{E}\, f(K) = f(k)$.

For deterministic rules this is Chambers' axiom. Consistency for all partitions gives consistency for every hierarchy of groups within groups, by induction on the depth.

Two variants are treated in Sections 5 and 6. Under *dependent draws* the results $Y_d$ may have any joint law in which each $Y_d$ has the law $f(k^d)$. With *groups counted once* the second stage uses $K = \sum_d e_{Y_d}$ in place of the sum weighted by sizes.

A rule is **neutral** if renaming the alternatives in the profile renames them in the lottery in the same way.

## 3. The rules

**Priority rules.** Fix a strict order $\succ$ on $X$. The priority rule gives probability one to the highest alternative, in this order, that received a vote. For two alternatives it elects the favoured one unless the vote for the other is unanimous.

**Geometric rules.** Fix a strict order $x_1 \succ x_2 \succ \dots \succ x_m$ on a set of alternatives and a number $0 < r \le 1$. Line up the $n$ voters so that the voters for $x_1$ come first, then those for $x_2$, and so on, and number the positions $0, 1, \dots, n - 1$. Draw the voter in position $i$ with probability proportional to $r^i$; that voter's alternative is the result. With $s_j = k_{x_1} + \dots + k_{x_j}$ and $s_0 = 0$,

$$f(k)_{x_j} = \frac{r^{s_{j-1}} - r^{s_j}}{1 - r^n} \quad (r < 1), \qquad f(k)_{x_j} = \frac{k_{x_j}}{n} \quad (r = 1).$$

For $r = 1$ the order plays no role, and the rule is the **random ballot**. For two alternatives and $k$ votes of $n$ for the favoured one, it wins with probability

$$\varphi_n(k) = \frac{1 - r^k}{1 - r^n}.$$

As $r$ tends to zero the geometric rule tends to the priority rule of the same order.

*A second description.* Go through the line of voters from the front. Each voter in turn is chosen with probability $1 - r$, and the first voter chosen decides; if nobody is chosen, start again. So the favoured alternative fails only if every one of its $k$ supporters is passed over, which in a large electorate has probability close to $r^k$ whatever the number of its opponents.

**The family.** Let $\mathcal{F}$ be the set of rules of the following form. There are a strict order $x_1 \succ \dots \succ x_m$ of all alternatives, a number $t$ with $0 \le t \le m$, and a number $0 < r \le 1$. If one of $x_1, \dots, x_t$ received a vote, the highest of them wins for certain. Otherwise the geometric rule with ratio $r$ and the given order is applied to the profile, which then contains only votes for $x_{t+1}, \dots, x_m$.

The priority rules are in $\mathcal{F}$, with $t \ge m - 1$. The geometric rules are the case $t = 0$.

## 4. The classification

**Theorem 1.** A rule that satisfies the support condition is representatively consistent if and only if it belongs to $\mathcal{F}$.

**Corollary 2.**

1. The random ballot is the only neutral rule that satisfies the support condition and representative consistency.
2. The deterministic rules with these two properties are the priority rules (Chambers 2008, Corollary 1).
3. A rule with these two properties that gives the same lottery to a profile and to its $m$-fold copies is a chain on top of the random ballot: a member of $\mathcal{F}$ with $r = 1$.

*Proof of Corollary 2 from Theorem 1.* A neutral rule gives probability one half to each vote of a mixed pair, so no alternative wins for certain against another, $t = 0$, and exchanging the two alternatives of a pair forces $r = 1$. A deterministic member of $\mathcal{F}$ has no pair that is decided by chance, so at most one alternative lies below the chain. For the third item, $\varphi_{2n}(2k) = \varphi_n(k)$ for $0 < k < n$ only if $r = 1$. $\blacksquare$

*(Checked in Lean: items 1 and 3 in `lean/Consistency/RepConsistency.lean` (`cor2_neutral`, `cor2_copies`), item 2 from Theorem 1 in `lean/Consistency/RepDeterministic.lean` (`cor2_deterministic`, `prio_fam`, `prio_isRule`), with neutrality as invariance under every renaming of the alternatives; for item 1 the proof there compares the pairs and applies Lemma 2 directly, and item 3 needs only the double of a profile, $\varphi_4(2) = \varphi_2(1)$ forcing $r = 1$, as $r = 0$ would decide a pair below the chain for certain.)*

### 4.1 The rules of the family are consistent

Let $f \in \mathcal{F}$ and take a profile and a grouping.

Suppose first that one of $x_1, \dots, x_t$ received a vote, and let $u$ be the highest. Every group with a vote for $u$ returns $u$, and no group returns a higher alternative, since none received a vote. So $K$ contains a vote for $u$ and none for a higher alternative, and $f(K)$ is $u$.

Otherwise all votes are for alternatives below the chain, and by the support condition so are all results. Fix $j$ and call the $j$ highest alternatives below the chain the *upper* ones. Let $s$ be the number of votes for upper alternatives in the profile, $c_d$ the number in group $d$, and $S$ the number in $K$. The geometric rule gives the upper alternatives together the probability $\varphi_n(s)$. Group $d$ returns an upper alternative with probability $\varphi_{n_d}(c_d)$, and then contributes $n_d$ to $S$, and otherwise nothing. Hence, for $r < 1$,

$$\mathbb{E}\, r^{\,n_d \mathbf{1}[Y_d \text{ upper}]} = 1 - \varphi_{n_d}(c_d)\,(1 - r^{n_d}) = r^{c_d}.$$

The groups draw independently, so $\mathbb{E}\, r^S = \prod_d r^{c_d} = r^s$, and

$$\mathbb{E}\, \varphi_n(S) = \frac{1 - \mathbb{E}\, r^S}{1 - r^n} = \varphi_n(s).$$

This holds for every $j$, and the probabilities of the sets of upper alternatives determine the lottery. For $r = 1$ the same follows from $\mathbb{E}\, S = \sum_d n_d \cdot c_d / n_d = s$, by linearity and without independence. $\blacksquare$

*(Checked in Lean, `lean/Consistency/RepConsistency.lean` (`geo_repCons`, `fam_repCons`); the proof there admits $r = 0$ as well, where the geometric rule is the priority rule.)*

### 4.2 There are no others

Let $f$ satisfy the support condition and representative consistency. For two alternatives $x \ne y$ let $q_{xy}$ be the probability that $f$ elects $x$ on the profile $e_x + e_y$. So $q_{yx} = 1 - q_{xy}$. Call the pair *mixed* if $0 < q_{xy} < 1$, and say that $x$ *beats $y$ for certain* if $q_{xy} = 1$.

**Lemma 1 (pairs).** On a profile with $i \ge 1$ votes for $x$, $j \ge 1$ votes for $y$ and no others, $f$ elects $x$ with the following probability: one if $q_{xy} = 1$, zero if $q_{xy} = 0$, and otherwise $\varphi_{i+j}(i)$ for the ratio $r = (1 - q_{xy})/q_{xy}$, which for $q_{xy} = 1/2$ is $i/(i+j)$.

*Proof.* Fix $n = i + j$ and let $g(i)$ be the probability that $x$ is elected with $i$ votes for $x$ and $n - i$ for $y$; $g(0) = 0$ and $g(n) = 1$ by the support condition. For $0 < i < n$ take the grouping with one group of two voters, one for $x$ and one for $y$, and every other voter alone. A voter alone returns their own vote. The pair returns $x$ with probability $q_{xy}$, after which there are $i + 1$ votes for $x$, and otherwise $y$, leaving $i - 1$. So

$$g(i) = q_{xy}\, g(i + 1) + (1 - q_{xy})\, g(i - 1), \qquad 0 < i < n.$$

This is the equation of the gambler's ruin. For $0 < q_{xy} < 1$ its solution with the given values at the ends is unique and is the one stated. For $q_{xy} = 1$ it gives $g(i) = g(i+1)$, so $g = 1$ for $i \ge 1$; for $q_{xy} = 0$, $g = 0$ for $i < n$. $\blacksquare$

*(Checked in Lean, `lean/Consistency/RepConsistency.lean` (`lemma1`), with uniqueness proved from the differences, which form a geometric sequence; the grouping is `cons_singles`. Lean states the lemma for $0 \le i \le n$, the ends included, with the cases $q_{xy} = 1$ and $q_{xy} = 0$ read as "one if $i > 0$" and "zero if $i < n$".)*

**Lemma 2 (the pairs determine the rule).** Two rules with the support condition and representative consistency that agree on all profiles of two voters are equal.

*Proof.* By induction on the number of alternatives that received votes. If there is one, the result is that alternative. Otherwise choose two of them, $x$ and $y$, and consider the profiles that arise from the given one by redistributing its votes for $x$ and $y$ between these two, the others being fixed. As in Lemma 1, a mixed pair as a group gives $f(k) = q_{xy} f(k + e_x - e_y) + (1 - q_{xy}) f(k - e_x + e_y)$ for the profiles with votes for both, an equation between lotteries. At the two ends of this line one of $x$, $y$ has no vote, and the lottery is known by induction. The equation determines the lotteries in between, coordinate by coordinate, as in Lemma 1. $\blacksquare$

*(Checked in Lean, `lean/Consistency/RepConsistency.lean` (`lemma2`).)*

**Lemma 3 (triples).** Let $x, y, z$ be three alternatives.

(a) If all three pairs are mixed, there is a number $q \ge 1/2$ such that each $q_{uv}$ is $q$ or $1 - q$. If $q > 1/2$, the relation "$q_{uv} = q$" is a strict order on the three.

(b) If some pair is not mixed, one of the three beats both others for certain.

*Proof.* Consider the profile $e_x + e_y + e_z$. By Lemma 1, on two votes for $x$ and one for $z$ the rule elects $x$ with probability $\pi(q_{xz})$, where $\pi(q) = q/(1 - q(1 - q))$; this covers $q \in \{0, 1\}$ as well. Group $x$ with $y$: the pair returns $x$ with probability $q_{xy}$, and only then can $x$ be elected, so $x$ is elected with probability $q_{xy}\, \pi(q_{xz})$. Group $x$ with $z$: with probability $q_{xz}\, \pi(q_{xy})$. Both equal $f(e_x + e_y + e_z)_x$, so

$$\frac{q_{xy}\, q_{xz}}{1 - q_{xz}(1 - q_{xz})} = \frac{q_{xz}\, q_{xy}}{1 - q_{xy}(1 - q_{xy})}. \tag{$\ast$}$$

Hence either $q_{xy}\, q_{xz} = 0$, or $q_{xy}(1 - q_{xy}) = q_{xz}(1 - q_{xz})$. The same holds with the roles of the three exchanged.

(a) If all pairs are mixed, the products are not zero, and $q_{uv}(1 - q_{uv})$ has one value $\tau$ for all pairs. This gives the first statement. Let $q > 1/2$ and suppose the relation is a cycle, $x$ over $y$, $y$ over $z$, $z$ over $x$. Then $x$ is elected with probability $q_{xy}\,\pi(q_{xz}) = q(1 - q)/(1 - \tau) = \tau/(1 - \tau)$, and by symmetry so are $y$ and $z$. The three probabilities add up to one, so $\tau = 1/4$ and $q = 1/2$, a contradiction. A relation on three elements that is complete, antisymmetric and not a cycle is a strict order.

(b) Let $x$ beat $y$ for certain. In $(\ast)$ the right-hand side is $q_{xz}$, so $q_{xz} = 0$ or $q_{xz}(1 - q_{xz}) = 0$: the pair $x, z$ is not mixed. If $x$ beats $z$ for certain, $x$ beats both. Otherwise $z$ beats $x$ for certain, and $(\ast)$ for $z$ in place of $x$ shows that the pair $z, y$ is not mixed. If $z$ beats $y$ for certain, $z$ beats both. Otherwise $y$ beats $z$, $z$ beats $x$ and $x$ beats $y$, all for certain. Then grouping $x$ with $y$ elects $z$, and grouping $y$ with $z$ elects $x$, which contradicts consistency. $\blacksquare$

*(Checked in Lean, `lean/Consistency/RepConsistency.lean`: Lemma 1 for three voters (`two_one`), the equation $(\ast)$ (`star`), part (a) (`tau_eq`, `no_cycle`) and part (b) (`lemma3b`). In part (b) Lean excludes the cycle of certain wins by the sum of the three probabilities on $e_x + e_y + e_z$, which by $(\ast)$ are all zero.)*

*Proof of Theorem 1, concluded.* Write $x \to y$ if $x$ beats $y$ for certain. By Lemma 3(b), $\to$ is transitive, and if $x \to y$ for some $y$, then for every other $z$ either $x \to z$ or $z \to x$. Let $U$ be the set of alternatives that beat some alternative for certain. Any two members of $U$ are therefore related by $\to$, so $U$ is strictly ordered by it, and every member of $U$ beats every alternative outside $U$ for certain, since an alternative outside $U$ beats nothing for certain. Let $x_1 \to \dots \to x_t$ be the members of $U$.

Among the alternatives outside $U$ every pair is mixed. By Lemma 3(a), applied to all triples, the value $q_{uv}(1 - q_{uv})$ is the same for all these pairs: for two pairs with a common alternative directly, and for disjoint pairs through a third pair. If the common $q$ exceeds $1/2$, the relation "$q_{uv} = q$" is complete and antisymmetric and a strict order on every triple, hence a strict order. If there are only two alternatives outside $U$, order them so that $q_{uv} \ge 1/2$.

The member of $\mathcal{F}$ with this order, this $t$ and $r = (1 - q)/q$ has the same values on all pairs as $f$, and it is consistent by Section 4.1. By Lemma 2 it equals $f$. $\blacksquare$

*(Checked in Lean, `lean/Consistency/RepConsistency.lean` (`thm1`, and `fam_isRule` for the direction of Section 4.1). The order there is "$q_{uv} > 1/2$, ties at one half broken by a fixed enumeration", which covers the cases $q = 1/2$ and of two alternatives outside the chain at once; that it is transitive is Lemma 3 in one statement (`half_trans`). With fewer than two alternatives outside the chain $r$ plays no role, and Lean takes $r = 0$.)*

## 5. Dependent draws

In practice the draws in different districts are seldom independent: they may use a shared device or procedure, or be moved by one common event. Call a rule **consistent under dependent draws** if $\mathbb{E}\, f(K) = f(k)$ for every profile, every grouping and every joint law of $(Y_1, \dots, Y_D)$ in which each $Y_d$ has the law $f(k^d)$.

**Theorem 3.** A rule with the support condition is consistent under dependent draws if and only if it is a chain on top of the random ballot, that is, a member of $\mathcal{F}$ with $r = 1$. In particular the random ballot is the only such rule in which no pair of alternatives is decided for certain.

**Proposition 4 (the sign of the effect).** Let $f$ be the geometric rule on two alternatives with $r < 1$. Take a profile of $n$ voters and a grouping in which two groups, of sizes $g_1$ and $g_2$, have votes for both alternatives and every other voter is alone, $s$ of these voting for the favoured alternative. Let the two groups draw with covariance $c$ between the events that each returns the favoured alternative. Then the two-stage procedure elects the favoured alternative with probability

$$\varphi_n(k) + c\,\Delta, \qquad \Delta = \varphi_n(s + g_1 + g_2) - \varphi_n(s + g_1) - \varphi_n(s + g_2) + \varphi_n(s) < 0.$$

Groups that tend to draw alike work against the favoured alternative; groups that tend to draw differently work for it.

*Proof of both.* Independent draws are one of the admitted joint laws, so by Theorem 1 only members of $\mathcal{F}$ are candidates. For a member with $r = 1$, the two cases of Section 4.1 did not use independence: in the first the result is certain, and in the second the probability of a set of alternatives is the expectation of a sum over the groups, divided by $n$.

For Proposition 4, let $A_1, A_2$ be the indicators that the two groups return the favoured alternative. The probability after the draws is $\varphi_n(s + g_1 A_1 + g_2 A_2)$. A function of two indicators has the form $\alpha + \beta A_1 + \beta' A_2 + \Delta A_1 A_2$ with $\Delta$ as stated, and $\mathbb{E}[A_1 A_2]$ is the product of the two marginal probabilities plus $c$. With $c = 0$ the expectation is $\varphi_n(k)$ by Theorem 1. For $r < 1$ the function $\varphi_n$ is strictly concave in its argument, so its second difference $\Delta$ is negative.

Finally, a member of $\mathcal{F}$ with $r < 1$ and at least two alternatives below the chain fails: on a profile with two votes for each of two such alternatives, grouped into two mixed pairs, the law in which both pairs draw the same result gives $c > 0$. $\blacksquare$

*Example.* Let $r = 1/2$, with four voters, two for each alternative, in two mixed pairs. Directly, and with independent draws, the favoured alternative wins with probability $4/5$. If one coin is thrown for both pairs, it wins with $2/3$; if the pairs draw as differently as their laws allow, with $13/15$.

*(Checked in Lean, `lean/Consistency/RepConsistency.lean`: the random ballot under dependent draws (`ballot_depCons`), the sign of $\Delta$ with its closed form $-r^s(1 - r^{g_1})(1 - r^{g_2})/(1 - r^n)$ (`Δ_neg`), the formula with the covariance (`expect_two`), and the three numbers of the example; the chain on top of the random ballot under dependent draws (`fam_depCons`), and the converse (`thm3`), with joint laws as non-negative weights with the given marginals. The last step of the proof leaves implicit that $c > 0$ changes the result. Lean computes it directly (`qOut_half`): if both pairs draw the same result, the favoured alternative is elected with $q$, while the rule elects it with $\varphi_4(2)$, and $\varphi_4(2) = \varphi_2(1)$ only for $r = 0$ or $r = 1$ (`phi_42`); $r = 0$ cannot occur below the chain, where the pairs are mixed. The step could say so in one sentence.)*

So for the geometric rules with $r < 1$ the way in which the districts' draws hang together is a lever, in a known direction, in addition to the districting itself. For the random ballot there is no such lever.

## 6. Districts that count once

In many representative bodies a district has one seat whatever its size. Let the second stage use $K = \sum_d e_{Y_d}$.

**Proposition 5.** With groups counted once, a rule with the support condition is consistent if and only if it is a priority rule. This holds for independent and for dependent draws.

*Proof.* A priority rule is consistent: the highest alternative that received a vote is the result of some group, and no group returns a higher one.

Conversely, take a profile with votes for $x$ and $y$ only, at least two of them for $x$. Two voters for $x$ as a group return $x$ and count once, so the lottery is that of the profile with one vote for $x$ fewer. The same holds for $y$. So $x$ is elected with the same probability $q = q_{xy}$ on every profile with votes for both. Take two votes for $x$ and one for $y$, and group one voter for $x$ with the voter for $y$. If the pair returns $x$, the result is $x$; if it returns $y$, the remaining profile is $e_x + e_y$. So $q = q + (1 - q)\,q$, and $q$ is zero or one.

Every pair is thus decided for certain. Three alternatives cannot beat each other in a cycle, as in Lemma 3(b). So "beats for certain" is a strict order. On any profile with votes for more than one alternative, a group of two voters for different alternatives returns the higher one and counts once, which gives a profile with one voter fewer and the same highest alternative. By induction the result is the highest alternative that received a vote. $\blacksquare$

*(Checked in Lean, `lean/Consistency/RepConsistency.lean`: for independent draws (`prio_onceCons`, `prop5`), and for dependent draws in both directions (`prio_onceDepCons`, `prop5_dep`), where a priority rule returns every group's highest alternative for certain, so a joint law has only the one draw. The induction there uses two groups only: a voter for the highest alternative with a voter for another, and the rest of the profile as one group, which by induction elects its highest alternative for certain.)*

The deterministic part of this proposition is in line with Bervoets and Merlin (2012), who study federal rules that see only the winners of the districts. The addition is that lotteries do not help.

With districts of equal size the two ways of counting agree for the random ballot, since it depends on shares only. With unequal districts counted once, a voter in a small district weighs more, and Proposition 5 says that no lottery rule absorbs this. Counting a district by its size, or drawing a district with probability proportional to its size, is the condition under which a lottery passes through a hierarchy unchanged.

The three results side by side:

| a district counts | the districts draw | consistent rules |
|---|---|---|
| by its size | independently | a chain on top of a geometric rule |
| by its size | in any dependence | a chain on top of the random ballot |
| once | either | priority rules |

## 7. Remarks on the family

**What is conserved.** A district's draw replaces the votes of its members by a random result. Consistency holds exactly where some quantity keeps its expectation under every such replacement: the number of votes for a set of alternatives for the random ballot, and $r$ raised to that number for a geometric rule. Among the quasi-arithmetic means, to which Chambers points for his example with infinitely many alternatives, these correspond to the arithmetic and the exponential means. The split between Theorem 1 and Theorem 3 is the split between an expectation of a product over the districts, which needs independence, and an expectation of a sum, which needs nothing. *(The comparison with means is interpretation.)*

**Scale.** The random ballot depends on the shares of the votes. A geometric rule with $r < 1$ depends on their absolute numbers: by the second description in Section 3, a lead of ten votes for the favoured alternative is worth about as much in a village as in a country. In this family, responding to shares and treating the alternatives alike are the same condition, $r = 1$.

**The ratio as an odds ratio.** On a mixed pair the favoured alternative wins with probability $q = 1/(1 + r)$. Read as a process, the geometric rule lets voters meet in pairs, one adopting the other's vote with these fixed odds, until one alternative is left; the order of the meetings does not matter. This is the Moran process of population genetics with selection, and $\varphi_n(k)$ is its fixation probability. *(Cited fact; the reading as a voting rule is ours.)*

**Majorities.** No rule in the family follows a majority. For comparison, with independent and equally likely votes for two alternatives, the majority of district majorities differs from the overall majority in 10.5 percent of all profiles for three districts of three voters, in 12.8 percent for three districts of five, and in 15.3 percent for five districts of five. *(Computed.)*

**Design.** A body that is to be drawn through districts, tiers or delegations, so that neither the districting nor the coupling of the draws matters, has one neutral rule available: a proportional draw at every level, with districts weighted by size or equal in size. *(Interpretation of Corollary 2, Theorem 3 and Proposition 5.)*

## 8. Relation to other work

**Chambers (2008).** The axiom is his, and so is the deterministic baseline. His Theorem 1 characterises the rules with unanimity, anonymity and representative consistency as the meets of a semilattice on the alternatives, and his Corollary 1 adds positive vote-share and obtains the priority rules, which is item 2 of our Corollary 2. He shows that restricting to districts of equal size gives no further deterministic rules, and that two different rules for the districts and for the top must coincide under unanimity. On lotteries he has the one sentence quoted in the introduction. Our Theorem 1 keeps his positive vote-share condition; the lottery counterpart of his Theorem 1, without that condition, is open (Section 9).

**Mori (2026)** takes representative consistency to the aggregation of preferences. A social welfare function maps the rankings of any finite set of individuals, ties allowed, to a ranking, and a block's ranking enters the second stage as the ranking of each of its members. With weak Pareto, anonymity and neutrality no such function exists for four or more alternatives, and for up to three the only ones are two *rank priority rules*; for expected-utility preferences there is none from three alternatives on. The rules are deterministic, and lotteries appear only as objects of preference. The proof uses Chambers' Theorem 1 with the rankings as the alternatives. This is the deterministic side of open problem 4 below.

**Bervoets and Merlin (2012)** study gerrymander-proof federal constitutions in which the federal rule sees only the district winners, for deterministic rules that may differ between districts. They find the constant rules and rules in which each voter can overrule the unanimous vote of the others, and for two candidates the unanimity rules and, under a weaker condition, parity rules. Proposition 5 is the corresponding statement for lottery rules with the support condition.

**Hierarchies of councils.** Murakami (1968) and Fishburn (1971) study which rules arise from majority voting in a fixed hierarchy of councils, without asking for consistency between direct and indirect voting.

**Lottery voting.** Amar (1984) proposes electing a representative by drawing a ballot at random in each district and notes that this removes the incentive to gerrymander. Corollary 2 and Theorem 3 make this exact and add that nothing else does.

**Consistency for probabilistic rules.** The consistency axioms studied for probabilistic social choice (Smith 1973, Young 1975, and for lotteries Brandl, Brandt and Seedig 2016) compare the results of two electorates with the result of their union where the two agree. They do not put the results through the rule again. The random ballot satisfies both kinds of consistency.

**Characterisations of the random ballot.** The random ballot, or random dictatorship, is best known as the only strategy-proof and ex post efficient probabilistic rule (Gibbard 1977). The characterisations here use neither preferences nor strategy.

## 9. Status and open problems

| Statement | Status |
|---|---|
| Theorem 1, both directions | proved here and checked in Lean; for three alternatives confirmed by an exact search over the values on pairs with every partition of up to five voters; the closed form checked for four alternatives and up to six voters |
| Corollary 2, item 2 | cited (Chambers 2008, Corollary 1); also follows from Theorem 1 |
| Corollary 2, items 1 and 3 | proved here and checked in Lean |
| Theorem 3, Proposition 4 | proved here and checked in Lean; the sign of $\Delta$ checked for up to ten voters; the example computed exactly |
| Proposition 5 | proved here and checked in Lean; computed for three alternatives and up to six voters that the priority rule passes and the random ballot and a geometric rule fail |
| Percentages in Section 7 | computed |
| Moran process, fixation probability | cited |

The computations are in `scripts/consistency/grouping_independence.py`. Theorem 1 with Section 4.1 and Lemmas 1 to 3, Corollary 2 (1) and (3), Theorem 3, Proposition 4 and Proposition 5 are checked in Lean (`lean/Consistency/RepConsistency.lean`). The working note behind this draft is *Consistency as an Extension Problem*, Section 3g.

A search of the literature in several rounds found no classification of lottery rules under representative consistency. Chambers' paper was read in its working-paper version of 2003. The page numbers of Amar (1984) and what is said of that article in Section 8 are taken from secondary sources and have to be verified.

**Open problems.**

1. *Without the support condition.* Classify the lottery rules that satisfy unanimity and representative consistency when the result may be an alternative nobody voted for. The deterministic ones are Chambers' semilattice rules. One case is settled: the rule that returns a unanimous vote and otherwise a fixed lottery, drawn anew in every group, is consistent only if the lottery is a point mass (working note *Consent across Levels of Delegation*, Proposition 2).
2. *Districts of equal size.* If consistency is asked only for partitions into groups of equal size, are there further lottery rules? For deterministic rules Chambers shows there are none. The reduction used in every proof here, one mixed pair as a group with all other voters alone, is not available.
3. *A fixed electorate.* The proofs use profiles of every size. Chambers conjectures his theorem for a fixed set of at least three voters; the same question arises here.
4. *Rankings.* If voters submit rankings and the rule returns a ranking or a winner, the rule that enacts the ballot of a random voter is consistent. Is it the only neutral one? For deterministic rules that return a ranking, Mori (2026) shows that neutrality, anonymity and weak Pareto cannot be had together from four alternatives on.
5. *Different rules at the two stages.* With the support condition the rule of the districts and the rule of the top should coincide, as in Chambers' deterministic argument; this is not written out.

## References

- Aczél, J. (1948). On mean values. *Bulletin of the American Mathematical Society* 54, 392–400.
- Amar, A. R. (1984). Choosing representatives by lottery voting. *Yale Law Journal* 93, 1283–1308.
- Anscombe, G. E. M. (1976). On frustration of the majority by fulfilment of the majority's will. *Analysis* 36, 161–168.
- Bervoets, S. and Merlin, V. (2012). Gerrymander-proof representative democracies. *International Journal of Game Theory* 41, 473–488.
- Brandl, F., Brandt, F. and Seedig, H. G. (2016). Consistent probabilistic social choice. *Econometrica* 84, 1839–1880.
- Chambers, C. P. (2008). Consistent representative democracy. *Games and Economic Behavior* 62, 348–363.
- Fishburn, P. C. (1971). The theory of representative majority decision. *Econometrica* 39, 273–284.
- Gibbard, A. (1977). Manipulation of schemes that mix voting with chance. *Econometrica* 45, 665–681.
- Mori, J. (2026). The impossibility of a gerrymander-proof representative democracy. arXiv:2607.05660.
- Moran, P. A. P. (1958). Random processes in genetics. *Mathematical Proceedings of the Cambridge Philosophical Society* 54, 60–71.
- Murakami, Y. (1968). *Logic and Social Choice*. Routledge and Kegan Paul.
- Ostrogorski, M. (1902). *La démocratie et l'organisation des partis politiques*. Calmann-Lévy.
- Smith, J. H. (1973). Aggregation of preferences with variable electorate. *Econometrica* 41, 1027–1041.
- Young, H. P. (1975). Social choice scoring functions. *SIAM Journal on Applied Mathematics* 28, 824–838.
