---
title: "Four Levels of Obstruction in Social Choice"
subtitle: "Inconsistency, contextuality and symmetry breaking (draft)"
author: "Kōmyō (Hiveism) and Claude (Anthropic)"
date: 2026-12-04
abstract: |
  Impossibility theorems of social choice are usually stated as the incompatibility of a list of axioms. We sort them instead by how they fail, in the language of sheaf-theoretic contextuality extended by a symmetry group. A scenario can admit no locally consistent model at all; admit locally consistent models but no global solution; admit global solutions none of which is symmetric; or admit a symmetric global solution. For a finite symmetry group these four are the only possibilities. Three of them appear for a single cycle placed in three value spaces: a bounded line, an unbounded line and a circle. The unbounded line is contextual only possibilistically; the probabilistic form appears on the circle, for a candidate that beats every member of a cycle. Young and Levenglick's incompatibility of consistency with the Condorcet principle, read for jointly drawn winners, is at the first level: no rule that elects every Condorcet winner, deterministic or lottery-valued, is consistent in this sense, and the no-show theorem behaves the same way. For finite electorates and three alternatives the same scenario passes through all four levels as the electorate grows, and each step down is caused by the Condorcet profile. Arrow's theorem is at the third level. Its scenario, with independence of irrelevant alternatives as non-contextuality, has the dictatorships as global solutions, and for any number of alternatives and voters its empirical models are exactly their mixtures (Theorems 5 and 5′), a probabilistic Arrow theorem in which independence is required of the joint lottery on any set of pairs. Dividing by the voters' permutations moves it to the second level, and random dictatorship becomes strongly contextual: its hidden variable is the symmetry break. For loops of contexts this division has a converse: every empirical model is the division of a non-contextual model on a finite cover. At the third level the obstruction is an integer, a voter's degree, and random dictatorship is its real solution; at the first level it is pointwise and no such invariant carries it. Exits from each level change what counts as a value: maximal lotteries are consistent ex ante, not ex post. Nearly all statements are checked in the Lean proof assistant, and Section 8 lists what is not.
documentclass: article
mainfont: "Libertinus Serif"
mainfontoptions:
  - FallbackFonts={DejaVu Sans}
---

\newpage

\tableofcontents

*Draft, November 2026, revised December 2026. Statements are marked as cited, proved, computed, or interpretation in Section 8, which also says what is checked in Lean. The Lean files and scripts are in the repository github.com/CasimirKaPazi/contextuality-voting-paradox; paths are given relative to it.*

## 1. Introduction

A Condorcet cycle is a set of voters' rankings in which a majority prefers $a$ to $b$, another majority $b$ to $c$, and a third $c$ to $a$. The companion paper *Cycles and Twists* asks where such a cycle can be placed: it looks for positions of the alternatives in some space of values such that every alternative lies above the ones it beats, and it tries three spaces. On a bounded line no compatible model exists. On an unbounded line a compatible possibilistic model exists without a global placement, but no probabilistic one. On a circle the cycle is placed evenly and nothing is wrong. Those three outcomes are levels of a hierarchy familiar from the study of contextuality in quantum mechanics (Abramsky and Brandenburger): failure of local consistency, contextuality, and consistency. The terms are defined in Section 2.

Social choice needs one more level, between contextuality and consistency. Arrow's problem has global solutions, the dictatorships, and what fails is that none of them treats the voters alike. This is a failure of symmetry, not of gluing. Distributed computing draws the same line between agreement tasks, impossible even when processes may use their identities, and symmetry-breaking tasks, trivial unless anonymity is required (Castañeda, Herlihy and Rajsbaum; Rajsbaum and Raventós-Pujol place Arrow's theorem on the symmetry-breaking side).

This paper states the four levels precisely and shows that there are no others of their kind (Section 2), places the value spaces and the main theorems of social choice in them (Sections 3–5), and describes the exits (Section 6). The results are elementary. The contribution is the sorting, a few small theorems that make it exact, and computations that check it.

## 2. Scenarios, models and symmetry

A **scenario** consists of a set of variables, a set of values for each, a family of finite sets of variables called **contexts**, and for each context $C$ a set $A_C$ of admissible joint values of the variables in $C$. Boundary conditions, such as unanimity, are part of $A_C$.

- A **global section** is an assignment of values to all variables whose restriction to every context is admissible.
- An **empirical model** is a family of probability distributions $e_C$ on $A_C$, one per context, that is *compatible*: two contexts induce the same distribution on the variables they share (Abramsky and Brandenburger). A family is **weakly compatible** if this holds for each shared variable separately.
- An empirical model is **non-contextual** if it is the image of one distribution over global sections, and **strongly contextual** if no global section is consistent with its support. A non-contextual model can be read as ignorance of a *hidden variable*, the global section that was drawn.

A global section is the special case of an empirical model in which every distribution is concentrated on one point. An empirical model asks less: its distributions agree wherever two contexts overlap, but there may be no joint distribution over all variables from which they come.

A **symmetry** of the scenario is a group $G$ acting on variables and values so that contexts go to contexts and admissible values to admissible values. A global section or a model is *symmetric* if $G$ fixes it.

**Definition (levels).** Relative to $G$, a scenario is at

1. **local inconsistency** if it has no empirical model;
2. **contextuality** if it has empirical models but no global section;
3. **symmetry breaking** if it has global sections but none is symmetric;
4. **consistency** if it has a symmetric global section.

**Proposition 1 (division).** Let $G$ be finite and the scenario at level 3. Average a global section $s$ over $G$: the uniform mixture of the sections $g \cdot s$, $g \in G$, is a symmetric empirical model. It is non-contextual, with the group element as hidden variable. Among symmetric objects it has no global explanation: restricted to symmetric models and symmetric sections, the scenario is at level 2.

*Proof.* Each $g \cdot s$ is a global section, and any mixture of global sections is a compatible family supported on admissible values. The uniform mixture is fixed by $G$. There is no symmetric global section by assumption. $\square$ (The definitions of this section and Proposition 1 are checked in Lean for finite sets of variables and values, `lean/Scenarios.lean` (`division`, `division_of_level3`).)

The proposition makes two readings exact. The fixed point of a symmetry acting on rules is the average of the rules that break it. And a symmetry-breaking obstruction is a contextuality obstruction whose only hidden variables are the breaks.

The first reading has a general part and a part that depends on the scenario. Whenever a finite group acts on a convex set by maps that preserve mixtures, the average over an orbit is a fixed point. This is the averaging used throughout the theory of group representations and has nothing to do with voting. The proposition says which points are averaged: global sections, which are the extreme points of the non-contextual models. What does not hold in general is the converse, that every symmetric empirical model is an average of global sections. Where it fails, the model is contextual. It holds in Arrow's scenario (Theorems 5 and 5′ in Section 5) and fails on loops, where a weaker converse takes its place (below).

**Corollary (no further levels).** Let $G$ be finite. Of a scenario one can ask whether it has an empirical model, a non-contextual empirical model, or a global section, and each of these with or without the requirement that it be symmetric. Of these six questions only three are different:

- a non-contextual model exists exactly when a global section exists;
- a symmetric empirical model exists exactly when an empirical model exists;
- a symmetric non-contextual model exists exactly when a global section exists.

The three that remain, whether there is an empirical model, a global section, and a symmetric global section, are ordered: a symmetric global section is a global section, and a global section is an empirical model. So exactly four patterns of answers are possible, and they are the four levels.

*Proof.* A global section is a non-contextual model, and the distribution behind a non-contextual model has a global section in its support. For an empirical model $e$, each $g \cdot e$ is an empirical model, since $G$ takes contexts to contexts and admissible values to admissible values, and a mixture of compatible families is compatible; the uniform mixture over $G$ is symmetric. The third statement is Proposition 1 together with the first. $\square$

The levels therefore record everything about the existence of solutions with and without symmetry. Four distinctions are of a different kind, and are noted where they occur:

- whether a weakly compatible family exists when no empirical model does (Section 4, where even these are excluded);
- whether models exist that record only which joint values are possible, not their probabilities (*possibilistic* models, Section 3);
- whether, at levels 3 and 4, every empirical model is non-contextual (it is in Arrow's scenario; it is not for the Gibbard–Satterthwaite scenario without unanimity, Section 5);
- how much of the symmetry can be kept at level 3, that is, for which subgroups of $G$ a symmetric global section exists (Section 5, on degrees).

**A converse on loops.** Proposition 1 turns level 3 into level 2. For the simplest contextual scenarios the step can be reversed. A *loop* has variables $x_0, \dots, x_{n-1}$ with finite sets of values, $n \geq 3$, and as contexts the pairs $\{x_i, x_{i+1}\}$, indices mod $n$, each with a relation of admissible pairs. Its *$k$-fold cover* is the loop run $k$ times, of length $kn$, and the group $\mathbb{Z}/k$ acts on the cover by moving every index by $n$. The global sections of the loop are the global sections of the cover that this group fixes, and an empirical model of the cover that the group fixes descends to an empirical model of the loop. In this sense gluing is itself an invariance: an assignment glues around the loop exactly when, on the cover, it is unchanged by going around once. With these definitions (working note *Covers and Division*):

- a loop has an empirical model exactly when some finite cover of it has a global section;
- if the loop is at level 2, then a finite cover of it is at level 3 relative to its group $\mathbb{Z}/K$, and the empirical models of the loop are exactly the divisions of that cover in the sense of Proposition 1, and their mixtures;
- if the loop is at level 1, no finite cover has a global section.

The hidden variable of a contextual model of a loop is therefore the round of the cover: the model becomes consistent once the $k$ passes around the loop are told apart. The combinatorial core of this is known. The contextual vertices of the polytope of models of a cycle scenario are the cycle distributions of order at least 2 (Kharoof, Okay and Ipek), which are these sections. The note adds an elementary proof by flow decomposition and the reading as covers. (Checked in Lean, `lean/Covers.lean` and `lean/CoversDecomp.lean`, with the levels stated for loops directly.) Contextuality that some cover removes is in this sense symmetry breaking with the copies identified. The converse stops where the contexts do not form a loop or the group does not act freely. Arrow's scenario (Section 5) is of this kind, since permuting the voters leaves the unanimous profiles unchanged, and there the converse holds by a different argument.

## 3. The template: one cycle in three value spaces

A *tournament* $T$ says for every pair of alternatives which of the two beats the other, as majorities do when there are no ties. Take the alternatives as variables, values in a set $O$ with a relation "placed above", and as contexts the pairs, each requiring the winner of the pair in $T$ to be placed above the loser (*Cycles and Twists*, Section 2). Let $G$ be the cyclic renaming of a cycle $a_1 \succ \dots \succ a_n \succ a_1$, acting on the circle by rotation.

| Value space | Result in *Cycles and Twists* | Level |
|---|---|---|
| bounded line | no compatible model (Proposition 1) | 1 |
| unbounded line | compatible possibilistic model, no global section (Proposition 3); no probabilistic model (remark d) | 2 possibilistically, 1 probabilistically |
| circle | the evenly spaced placement, fixed by rotation (Proposition 2) | 4 |
| circle, a fourth alternative beating every member of the cycle | an empirical model (uniform placements), no global section (after Proposition 2) | 2 |

On the unbounded line every pair can be placed, and the placements of overlapping pairs agree on which values are possible for the shared alternative, but no placement of all alternatives exists. That is a possibilistic model without a global section. The definitions of Section 2 are probabilistic, and for them the unbounded line is no better than the bounded one: a probability distribution sees the placements only through a bounded increasing function, through which the line becomes a bounded interval, and the first row applies again. This agrees with the converse on loops: the cycle on the unbounded line has no section on any finite cover. The circle is the consistent space for a single cycle but not for every tournament: it fits exactly the locally transitive ones, in which the alternatives beating any given alternative are ordered transitively among themselves, and so are the alternatives it beats (*Cycles and Twists*, after Proposition 2), and the last row is the smallest case outside them.

In its general form, checked in Lean (`lean/ValueSpaces.lean`), the bounded-line result needs only that every alternative in a set is beaten by some alternative in the set. The cycle need not close up. The hypothesis is a map of the alternatives into themselves without a fixed point, and the proof is "whatever is on top is beaten from above". This shape returns at level 1 in social choice.

## 4. Level 1: everything is beaten

This section treats rules that elect a winner. Two conditions are involved. A rule is *consistent* if, whenever two disjoint electorates elect the same candidate, their union elects that candidate. We call the union of two disjoint electorates their *join*. A *Condorcet extension* elects the Condorcet winner whenever there is one. Young and Levenglick showed that the two cannot be had together. We first sharpen this for deterministic rules, then define what consistency should mean for lotteries, and then show that the incompatibility persists there.

**Deterministic consistency.**

**Theorem 2.** A consistent Condorcet extension never elects a candidate whom another candidate beats by majority. Hence there is none at a profile where every candidate is beaten, in particular at every profile with a majority cycle on three candidates.

This is Young and Levenglick's incompatibility in a sharper form. It is proved in Lean for finite electorates, ballots with ties and any number of candidates (`lean/Consistency.lean`). If $x$ is elected at a profile of $n$ voters and $w$ beats $x$, the proof adds an electorate of $2n + 1$ voters ranking $x$ first and $w$ second and $2n$ voters ranking $w$ first and $x$ second. By the Condorcet principle this electorate elects $x$, so by consistency the union of two copies of the profile with it elects $x$; but $w$ is its Condorcet winner. *A Map of Voting Paradoxes* gives the same construction for vote shares.

**Joint draws.** For a lottery-valued rule there are two ways to read consistency. *Ex ante* it is a condition on the lotteries: if two electorates have the same lottery, their join has it too. *Ex post* it is a condition on the winners that are drawn. We take the second reading here and return to the first in Section 6. Ex post, the winners of two electorates and of their join are drawn together, each with the probabilities of its own lottery but not independently, so that whenever the two parts elect the same candidate the join elects that candidate too. We call a rule for which such a joint draw exists at every join *consistent for joint draws*.

As a scenario in the sense of Section 2: the variables are the winners at the profiles, a context consists of two profiles together with a mixture of them, the admissible values are the triples of winners that satisfy consistency, and the Condorcet principle is the boundary condition. A lottery-valued rule that is consistent for joint draws is exactly a weakly compatible family on this scenario: each profile has one lottery, whatever the context, and each context has a joint distribution with these lotteries as marginals.

**Lemma 3 (joint draw).** For lotteries $\mu$, $\nu$ and $\lambda$ over the candidates, winners $X \sim \mu$, $Y \sim \nu$ and $Z \sim \lambda$ can be drawn jointly so that $X = Y$ implies $Z = X$ exactly when $\lambda(a) \geq \mu(a) + \nu(a) - 1$ for every candidate $a$. (Proof in *Consistency as an Extension Problem*, Section 3b; checked in Lean in both directions, `lean/Couplings.lean` (`lemma3`), the necessary direction also in `lean/JoinLotteries.lean` (`lemma3_nec`).)

**Theorem 4.** Let a rule, deterministic or lottery-valued, be defined for vote shares and any number of candidates, elect a Condorcet winner with certainty when there is one, and be consistent for joint draws.

(a) The rule gives probability zero to every candidate whom another candidate beats by majority.

(b) Hence no such rule exists: at a profile where every candidate is beaten, as at a majority cycle, all probabilities would be zero, and they have to sum to one. The scenario is at level 1, even for weakly compatible families.

*Proof.* (a) Let $w$ beat $a$ at a profile $p$. Theorem 2's construction, for vote shares, gives an electorate $q$ with Condorcet winner $a$ such that the mixture of $p$ with $q$ has $w$ as its Condorcet winner. Apply Lemma 3 with $\mu$ the lottery at $p$, $\nu$ the lottery at $q$ and $\lambda$ the lottery at the mixture. The rule elects Condorcet winners with certainty, so $\nu(a) = 1$ and $\lambda(a) = 0$. The lemma requires $\lambda(a) \geq \mu(a) + \nu(a) - 1$, that is $0 \geq \mu(a)$. (b) follows, since a lottery sums to one. $\square$ (Checked in Lean for electorates as lists of ballots with non-negative real weights, ballots with ties, and without assuming that the rule is anonymous or depends only on the vote shares: `lean/JoinLotteries.lean`, part (a) as `joint_unbeaten` and part (b) as `no_joint_consistent`.)

**Electing nobody.** Part (a) does not use that the probabilities sum to one, and (b) uses nothing else. A rule that is allowed to elect nobody therefore escapes. The rule that elects the Condorcet winner when there is one and nobody otherwise is consistent in the sense above: if both parts elect the same candidate, that candidate is the Condorcet winner of both and hence of their join. It is anonymous and neutral, so with "nobody" admitted as a result the scenario is at level 4. The price is that the rule decides nothing exactly where a decision is hard. The escape also depends on leaving "nobody" out of the consistency condition. If two parts that elect nobody must be followed by a join that elects nobody, the rule fails again: the five ballots $abc$, $abc$, $bca$, $bca$, $cab$ form a majority cycle, so do the five ballots $acb$, $bac$, $bac$, $cba$, $cba$, and in their join $b$ beats both $a$ and $c$. Theorem 2 has the same two parts for deterministic rules. Everything below assumes, as is usual, that a rule elects someone.

**Participation.** A second condition behaves in the same way. *Participation* says that no voter does better by staying away than by voting, and Moulin's *no-show theorem* says that from four candidates on no Condorcet extension satisfies it. For a lottery-valued rule, read for joint draws, participation asks that the winners without and with an added voter can be drawn jointly so that the voter never gets a worse winner. Such a draw exists exactly when the lottery with the voter stochastically dominates the lottery without: for every $k$, it gives at least as much probability to the voter's $k$ best candidates. This condition is called SD-participation, with SD for stochastic dominance (checked in Lean, `mono_iff_dom` in `lean/Couplings.lean`). Brandt, Geist and Peters proved that no lottery-valued Condorcet extension satisfies SD-participation. This places the no-show theorem at level 1 as well (from four alternatives; with three, the maximin rule satisfies participation).

In each case the proof has the shape of the bounded line: whatever candidate receives probability is beaten by one whose region blocks it.

**Finite electorates.** Theorem 4 concerns vote shares, so electorates of every size. With electorates of at most $n$ voters the scenario is finite, and for three alternatives and anonymous rules its level can be computed for each $n$ (*Consistency as an Extension Problem*, Sections 3c and 3d). Take as symmetry the renamings of the alternatives, so that a symmetric global section is a neutral rule. The *Condorcet profile* is the profile of three voters with the ballots $abc$, $bca$ and $cab$. Write $L(p)(x)$ for the probability that a rule $L$ gives candidate $x$ at the profile $p$. By Lemma 3, a weakly compatible family is a solution of a system of linear inequalities in these probabilities, and whether one exists is a linear program. When none exists, the dual program has a solution: a combination of the inequalities, with non-negative weights, that contradicts the requirement that every lottery sums to one. Such a combination is called a *certificate* below.

| Voters | Level | What exists | Obstruction |
|---|---|---|---|
| up to 2 | 4 | a neutral consistent Condorcet extension | |
| 3 to 7 | 3 | consistent Condorcet extensions, none neutral | the Condorcet profile is unchanged when its three candidates are renamed in a circle, so a neutral rule would have to elect a candidate that this renaming leaves in place, and there is none |
| 8 | 2 | empirical models, no global section | a case distinction on the winner at the Condorcet profile |
| 9 and more | 1 | no weakly compatible family | Lemma 3 at one profile |

The obstruction in the second row is an instance of the isotropy lemma of Section 5. At eight voters the empirical models agree on every pair of profiles shared by two joins; since there is no global section, each of them is strongly contextual.

The table was found by computation. All of it except the first row is now checked in Lean, for anonymous rules:

- the two impossibilities, no deterministic rule at eight voters and no lottery rule with the joint-draw inequality at nine (`lean/ConsistencyCertificates.lean`, `det8` and `lot9`);
- a deterministic consistent Condorcet extension up to seven voters and a lottery rule up to eight (`lean/ConsistencyExistence.lean`, `lean/ConsistencyLotteries.lean`), so that the thresholds are exactly eight and nine;
- an empirical model at eight voters, and that every such model is strongly contextual (`lean/ConsistencyModels.lean`, `model8` and `strongly_contextual`);
- that no rule is neutral at the Condorcet profile of three voters (`lean/ProfileFacts.lean`).

The neutral rule for at most two voters is computed only, and the four rows are checked as facts about rules and models, not yet as levels of one scenario in the frame of `lean/Scenarios.lean`.

The thresholds of eight and nine voters are known for set-valued rules, which assign to every electorate a set of winners. Brandt, Dong and Peters show that every Condorcet extension violates subset-reinforcement (a candidate chosen in both parts is chosen in the union) from nine voters, and that every anonymous one violates reinforcement (if the sets chosen in the two parts have candidates in common, the union chooses exactly those) from eight. Their proofs are the two obstructions of the table.

- **Nine voters.** Let $q$ be the Condorcet profile doubled. For each candidate $x$ there is a three-voter electorate $p_x$ with Condorcet winner $x$ such that $p_x + q$ has as Condorcet winner the candidate that beats $x$ in $q$. Lemma 3 with $L(p_x)(x) = 1$ gives $L(q)(x) \leq L(p_x + q)(x) = 0$, for each $x$, against $\sum_x L(q)(x) = 1$. This is Brandt, Dong and Peters' proof for subset-reinforcement, summed over the three renamings, and the linear program finds it as the certificate of least total weight. It applies to lotteries because, on a join with a Condorcet part, Lemma 3 says exactly that the supports satisfy subset-reinforcement.
- **Eight voters.** No profile is blocked on its own. A minimal unsatisfiable set of profiles has ten members: the Condorcet profile $Q_0$, six four-voter profiles with two unbeaten candidates and three eight-voter joins of them. If $Q_0$ elects $x$, two of the four-voter profiles are pushed by their joins with $Q_0$ onto the candidate that beats $x$. Their join is also $Q_0$ joined with a five-voter electorate whose Condorcet winner is $x$, and so it must elect $x$. A deterministic rule can resolve a tie once and use the resolution as a witness. A lottery can split it, so it needs a direct witness and fails one voter later.

Each step down the table is caused by the same profile, and each obstruction is closer to a single point than the one before.

**The obstruction is pointwise.** In the study of contextuality an obstruction is often carried by an invariant that is computed around a loop of contexts, such as a cohomology class. At level 1 there is no model to which such an invariant could be attached, and the certificates take its place. Neither of the two above uses a join of more than two parts or parts that overlap. For three candidates one might expect a loop all the same: among the vote shares, the regions of the three Condorcet winners wind once around the region of cycles. But the winding is not the obstruction. Borda's rule, which lets every ballot give points to the candidates by their positions, is consistent and realises the same winding, and every profile in the region of cycles is blocked on its own, as in the proof of Theorem 4 (working notes *Consistency as an Extension Problem*, Section 3d, and *The Global Form*, Section 10). Section 5 shows the opposite situation at level 3, where every single profile has admissible outcomes and the obstruction appears only around loops.

## 5. Levels 2 and 3: Arrow's scenario

This section treats rules whose result is a ranking of the alternatives, as in Arrow's theorem: with at least three alternatives, a rule that satisfies unanimity and independence of irrelevant alternatives is a dictatorship.

**The scenario.** Take three alternatives $a$, $b$, $c$ and read the three pairs around the triangle: $ab$, $bc$, $ca$. A ranking gives one bit for each pair: 1 on $ab$ if $a$ is above $b$, 1 on $bc$ if $b$ is above $c$, 1 on $ca$ if $c$ is above $a$. The triples 111 and 000 are the two cycles, so the rankings are exactly the six triples whose bits are not all equal (*Cycles and Twists*, Section 5).

For $N$ voters, a profile gives each pair a *column*: the voters' bits on that pair. The scenario is this.

- **Variables.** For every pair and every column on it, the social bit on that pair.
- **Contexts.** The profiles. A profile has three columns and so contains three variables.
- **Admissible values.** The social triple is a ranking, that is, not all equal. Unanimity is added as a boundary condition: where a column is all 1 or all 0, the social bit is the same.
- **Symmetry.** The group $G$ of permutations of the voters.

Two profiles share a variable when they have the same column on a pair. That the social bit on a pair is one variable, whatever the rest of the profile, is independence of irrelevant alternatives. It plays the part that non-contextuality of a measurement's value plays for Kochen and Specker. A global section assigns a social bit to every column of every pair so that the result at every profile is a ranking: it is a rule satisfying unanimity and independence. This is the formulation of aggregation rules as *polymorphisms*, maps that are applied to each pair separately and preserve the constraint "not all equal" (Dokow and Holzman; Szegedy and Xu), and as a complex it is the input complex of Rajsbaum and Raventós-Pujol.

**Global sections.** The global sections are the dictatorships (Arrow; here also a consequence of Theorem 5′, below). They form one orbit of $G$, and none is symmetric: the scenario is at level 3.

**Empirical models.** An empirical model gives every profile a lottery over rankings. It is the probabilistic counterpart of a rule: instead of one social ranking at each profile there is a distribution, and independence becomes compatibility. Write the three pairs as issues 1, 2, 3 ($ab$, $bc$, $ca$), and identify a column with the set of voters having bit 1. Let $p_j(S)$ be the probability of social bit 1 on issue $j$ when its column is $S$, and $q_{ij}$ the probability that issues $i$ and $j$ both have social bit 1. That $p_j$ is a function of the column of issue $j$ alone is weak compatibility, which is independence for one pair at a time. Full compatibility says in addition that $q_{ij}$ depends only on the two columns of issues $i$ and $j$. Write $S^c$ for the complement of a set $S$ of voters.

**Theorem 5.** For three alternatives and any number of voters, every empirical model on Arrow's scenario is a mixture of dictatorships. There are weights $\lambda_k \geq 0$ summing to 1 such that at every profile the lottery over rankings is that of drawing voter $k$ with probability $\lambda_k$ and adopting $k$'s ranking.

*Proof.* The proof has four steps: two relations that hold at every profile, an evaluation of $q_{12}$ at two profiles with the same first two columns, the conclusion that one additive function governs all issues, and the comparison with a mixture of dictatorships.

*Step 1: two relations.* At every profile the social triple is not all equal, so the triples 000 and 111 have probability zero. Since 000 has probability zero, at least one issue has bit 1 with certainty, and inclusion and exclusion gives $1 = (p_1 + p_2 + p_3) - (q_{12} + q_{23} + q_{31}) + P(111)$. With $P(111) = 0$,

$$q_{12} + q_{23} + q_{31} = p_1 + p_2 + p_3 - 1. \qquad (\ast)$$

Also, when issues 1 and 2 both have bit 1, issue 3 must have bit 0, so $q_{12} \leq 1 - p_3$, and likewise for the other two pairs of issues.

*Step 2: one joint probability at two profiles.* Fix columns $A$, $B$ on issues 1 and 2. The voters' rankings force column 3 on $A \cap B$ (bit 0) and outside $A \cup B$ (bit 1) and leave it free elsewhere. Two choices are admissible:

- $W^* = (A \cap B)^c$, the largest;
- $W_0 = (A \cup B)^c$, the smallest.

By full compatibility $q_{12}(A, B)$ is the same at both profiles. At $W^*$, the bound gives $q_{12}(A, B) \leq 1 - p_3(W^*)$. At $W_0$, the cyclic bound for issues 2 and 3 gives $q_{23}(B, W_0) \leq 1 - p_1((B \cap W_0)^c) = 0$, since $B \cap W_0$ is empty and $p_1$ of the set of all voters is 1 by unanimity, and likewise $q_{31}(W_0, A) = 0$. So $(\ast)$ gives

$$q_{12}(A, B) = p_1(A) + p_2(B) + p_3(W_0) - 1.$$

*Step 3: one additive function.* With $B$ empty, unanimity gives $q_{12} = 0$ and hence $p_1(A) = 1 - p_3(A^c)$. With $A$ empty, $p_2(B) = 1 - p_3(B^c)$. The cyclic argument gives the other identities, so all issues have the same function $\beta$ with $\beta(S) = 1 - \beta(S^c)$. Now $q_{12}(A, B) = \beta(A) + \beta(B) - \beta(A \cup B)$, which is at least 0 and at most $1 - \beta((A \cap B)^c) = \beta(A \cap B)$. For disjoint $A$ and $B$ this gives $\beta(A \cup B) = \beta(A) + \beta(B)$, so $\beta(S)$ is the sum of $\lambda_k = \beta(\{k\})$ over $k$ in $S$, and $q_{12}(A, B) = \beta(A \cap B)$.

*Step 4: comparison.* The mixture of dictatorships with weights $\lambda$ has the same single and pairwise probabilities. A distribution on the six admissible triples is determined by these, since with 000 and 111 excluded the remaining degree of freedom of a distribution on $\{0, 1\}^3$ is fixed. So the two coincide at every profile. $\square$

The proof is checked in Lean, step by step, for any finite set of voters (`lean/ProbabilisticArrow.lean`). There full compatibility is encoded by letting each single and pairwise probability be a function of the relevant columns only.

The proof uses full compatibility at exactly one point: $q_{12}(A, B)$ is the same at the profiles with $W^*$ and $W_0$. A rule that is only weakly compatible may let this joint probability depend on the third column. An example, the coin rule, is given below under "Weak compatibility".

For more alternatives the scenario has a variable for each pair of alternatives and each column on it, and full compatibility says that for every set of pairs the joint lottery of the social comparisons on these pairs depends only on their columns.

**Theorem 5′.** For any number of alternatives and any number of voters, every empirical model on Arrow's scenario is a mixture of dictatorships.

*Proof.* By induction on the number $m$ of alternatives, from Theorem 5 at $m = 3$. The idea is this. By induction, the model restricted to any $m - 1$ alternatives is a mixture of dictatorships (i). The probability of a full ranking depends only on the columns of the $m - 1$ neighbouring pairs in it (ii), so the voters' other comparisons may be changed freely. They are changed so (iii) that the full ranking can be read off from the model on $m - 1$ alternatives (iv). Let $m \geq 4$.

(i) *Sub-models.* Restricted to the pairs of any $m - 1$ alternatives, the model is an empirical model of the scenario on them, hence a mixture of dictatorships. If only voter $k$ ranks $x$ above $y$, the probability of $x$ above $y$ is the weight of $k$ in every such mixture containing $x$ and $y$, and by full compatibility it is the same for all of them. So the weights agree for sets sharing a pair, hence for all such sets, and the lottery on any set of pairs touching at most $m - 1$ alternatives is that of one mixture, with weights $\lambda$.

(ii) *A ranking is an event on a path.* Fix a profile and a ranking $t$, and name the alternatives so that $t$ is $a_1 > a_2 > \dots > a_m$. The social ranking is $t$ exactly when $a_i$ is above $a_{i+1}$ for every $i < m$, so by full compatibility the probability of $t$ depends only on the columns of these $m - 1$ pairs. The voters ranking $t$ are exactly the voters in all of these columns. It therefore suffices to find one profile with these columns at which the probability of $t$ is the total weight of the voters ranking $t$.

(iii) *Completion.* Give every voter a ranking with the same comparisons on the path, chosen so that a voter who ranks $a_2$ above both $a_1$ and $a_3$, or below both, ranks $a_3$ above $a_1$. This is possible, since the comparisons on the path force $a_1$ above $a_3$ only through $a_1$ above $a_2$ above $a_3$. At the completed profile a voter ranks $a_1$ above $a_3$ only if it ranks $a_1$ above $a_2$ above $a_3$.

(iv) *Pinning.* Let $T$ be the alternatives other than $a_2$, and $o$ the restriction of $t$ to $T$, that is $a_1 > a_3 > a_4 > \dots > a_m$. A voter whose restriction to $T$ is $o$ ranks $a_1$ above $a_3$, hence by (iii) $a_1$ above $a_2$ above $a_3$, hence ranks $t$. By (i) the probability of $o$ on $T$ is therefore the total weight of the voters ranking $t$. Every other ranking $\sigma$ with restriction $o$ on $T$ places $a_2$ above both or below both of $a_1$ and $a_3$, with $a_1$ above $a_3$. Let $U$ be the alternatives other than $a_m$; since $m \geq 4$ it contains $a_1$, $a_2$ and $a_3$. By (iii) no voter has the restriction of $\sigma$ to $U$, so by (i) that restriction has probability zero, and so has $\sigma$. The probability of $t$ equals that of $o$ on $T$, which is the total weight of the voters ranking $t$. $\square$

At the completed profile the step is a one-term identity,

$$P(a_1 > a_2 > \dots > a_m) = P(a_1 > a_3 > \dots > a_m),$$

the right side on the alternatives other than $a_2$; for four alternatives, $P(a > b > c > d) = P(a > b > d)$. The proof uses unanimity only through Theorem 5, and full compatibility only to pass to sub-models and to the completed profile. The completion breaks a symmetry: it fixes the orientation "$a_3$ above $a_1$" wherever the path leaves it open, so it is not invariant under reversing all preferences. On the cases computed, completions that keep this symmetry leave a parity class unresolved and do not pin the probability (working note *Theorem 5 for any number of alternatives*). Theorem 5 is the case $m = 3$ of the same idea: there the joint probability of two issues is evaluated at the smallest admissible third column, where unanimity makes the other terms vanish; in the step the completion makes them vanish through the support.

The proof is checked in Lean as a whole, for any finite sets of alternatives (at least three) and voters: the pinning step (iv) in `lean/PathPinning.lean`, the sub-models, the use of full compatibility, the completion (moving $a_1$ to directly below $a_3$) and the induction in `lean/ArrowGeneral.lean`, and the passage to Theorem 5 in `lean/ArrowBase.lean` (theorem `theorem5'`). The step was found by computation, and the computations now serve as independent checks: exact checks along paths for $m \leq 10$ (`scripts/symmetry/pin_path_certificate.py`, `pin_path_greedy.py`); a linear-programming check of the argument for $m \leq 6$ (`path_proof_check.py`); an earlier, longer form of the induction for $m \leq 6$, with completion rules for every shape of $m - 1$ pairs, closed and identified supports, and determination of the distribution by its marginals on sets of $m - 1$ pairs (`pin_certificate_m.py`, `pin_rules.json`, and independently `pin_independent_check.py`); and four alternatives with up to four voters (`probabilistic_arrow.py`, part 4).

The completion is where positivity of probabilities enters, through the support. Linear relations alone do not suffice: neither unanimity on other pairs nor the triple lotteries determine the joint lottery of two disjoint pairs, since on rankings of four alternatives the triple marginals and the three joints of disjoint pairs together span only 18 of 24 dimensions. The joint lottery of $ab$ and $cd$ is a path with its middle comparison summed out. In the simplest instance every voter places $c$ and $d$ next to each other between $a$ and $b$; the triple lotteries then put $a$ and $b$ at the extremes with probability 1, and "$a$ above $b$ and $c$ above $d$" becomes "$a$ above $c$ above $d$", whose probability is the weight of the voters in both columns.

The scenario therefore has no contextual model; each has a hidden-variable explanation, and the hidden variable is a dictator. (Arrow's scenario as an instance of the frame of Section 2 is checked in Lean, `lean/ArrowScenario.lean`: by `model_eOf` and `model_μOf`, its empirical models are the models of `lean/ArrowGeneral.lean`; every one is non-contextual (`noncontextual`), the dictatorships are global sections (`dict_global`), and Arrow's theorem follows from Theorem 5′: every global section agrees with a dictatorship on every context (`global_dict`).)

**Division.** The global sections are the dictatorships, one for each voter, and permuting the voters permutes them. By Proposition 1, their average, random dictatorship, is a symmetric empirical model with no symmetric global explanation. By Theorems 5 and 5′, for any number of alternatives and voters it is the only symmetric empirical model, since a symmetric mixture gives every voter the same weight. Divided by the voters' permutations, Arrow's scenario is at level 2, with random dictatorship strongly contextual. (Level 3 for at least two voters and the division giving random dictatorship are checked in Lean, `level3` and `division_voters` in `lean/ArrowScenario.lean`.)

**Degrees.** At level 3 the obstruction is an integer. For three alternatives the six rankings form a hexagon, in which neighbours differ in one comparison. Let one voter go once around the hexagon while the others keep their rankings. Under independence of irrelevant alternatives the social ranking moves along the same hexagon, and the number of times it goes around is the voter's *degree* (working note *The Global Form*, Sections 2 and 4).

- The degree of a voter does not depend on the rankings of the others. For a rule into rankings it is 0 or 1, and with unanimity the degrees sum to 1. So exactly one voter has degree 1, and that voter is the dictator: this is Arrow's theorem for three alternatives.
- Anonymity requires all degrees to be equal, $n \cdot d = 1$, which has no integer solution for $n \geq 2$. Neutrality and reversal symmetry put no condition on the degrees.
- For an empirical model the expected winding is a real degree. By Theorems 5 and 5′ the real degrees are the weights $\lambda_i$ of the mixture, and the anonymous solution $d = 1/n$ is random dictatorship.

Symmetry breaking is here the absence of an integer point, fixed by the voters' permutations, on the line $\sum_i \deg_i = 1$, and the division of Proposition 1 is the real point $(1/n, \dots, 1/n)$. For a group of permutations smaller than all of them, the obstruction is a class in $\mathbb{Z}/g$, where $g$ is the greatest common divisor of the sizes of its orbits on the voters, and it vanishes with real coefficients (working note *Equivariant Obstructions*, stage 2). (The statements on degrees are checked in Lean for three alternatives and any finite set of voters: `lean/GlobalForm.lean`, `lean/GlobalFormReal.lean`, `lean/RealDegreeBridge.lean`, `lean/LocalPareto.lean`.)

**Weak compatibility.** Barberà and Sonnenschein study random rules into rankings that satisfy independence of irrelevant alternatives one pair at a time, which is weak compatibility. For such a rule, the *power* of a group of voters is the probability that the result agrees with the group on a pair when the group is unanimous on it and all others disagree. For a mixture of dictatorships, power is additive: the power of a group is the sum of the weights of its members. Barberà and Sonnenschein show that in general it is only subadditive. From three voters on there are such rules that are not mixtures of dictatorships. The simplest is the *coin rule*: on every pair on which the voters are unanimous the result follows them, and every other pair is decided with probability $1/2$ for either side. This fixes the probabilities for each pair separately, and a rule is obtained where lotteries over rankings with these pair probabilities exist. They exist for three to five alternatives and fail to exist for some profiles with six. For three and four voters no choice of them is fully compatible: the lottery on two pairs depends on the voters' comparisons on the third. For any number of alternatives and voters, the gap between subadditive and additive power is therefore a gap of signalling, not of contextuality (Theorems 5 and 5′). The coin rule has no degree either: with three voters, the expected winding along one voter's loop depends on the rankings of the other two, whatever compatible lotteries are chosen along the loop (computed; *The Global Form*, Section 4). Full compatibility is what makes the degree an invariant. With six or more alternatives the gap is empty: McLennan proved that power is additive when there are at least six alternatives, and the failure of the coin rule at six is the computational trace of that threshold. Pattanaik and Peleg obtain additivity from four alternatives for stochastic choice from feasible sets under a regularity condition, and Nandeibam with nonimposition and monotonicity in place of the Pareto condition, which is unanimity.

**At a single profile.** The pointwise form of level 3 is the isotropy lemma. The *stabiliser* of a profile consists of the renamings of the alternatives that leave the profile unchanged, up to the order of the voters. A neutral rule sends a profile to an output that its stabiliser leaves unchanged. Conversely, on a finite set of profiles closed under renaming, such a rule exists if at every profile some admissible output is left unchanged by the stabiliser. The condition reproduces Moulin's existence condition for anonymous and neutral rules with a single winner ($m$ alternatives and $n$ voters, where $m$ is not a sum of divisors of $n$ exceeding 1), the condition $\gcd(n, m!) = 1$ for rankings and for winners that are Pareto-optimal (no other candidate is ranked above the winner by every voter), and existence for weak orders and lotteries (computed for small $m$ and $n$; *Where the Symmetry Goes*, Section 7). The lemma itself is checked in Lean for any group action, `lean/Isotropy.lean` (`isotropy`). The three-voter case at the Condorcet profile is checked with only the two symmetries involved (`lean/ProfileFacts.lean`).

**Gibbard–Satterthwaite.** The Gibbard–Satterthwaite theorem concerns rules that elect a winner: with at least three alternatives, a rule that can elect each of them and that no voter can ever manipulate, by casting a ballot other than the sincere one, is a dictatorship. Such a rule is called *strategy-proof*. The scenario has the outcomes at the profiles as variables, the pairs of profiles that differ in one voter's ballot as contexts, and as admissible values the pairs of outcomes with which that voter gains by switching in neither direction (working note *Gibbard–Satterthwaite as a Scenario*). Contexts share at most one variable, so weak and full compatibility coincide. An empirical model is a lottery-valued rule together with a joint draw of the two winners for every such pair of profiles. The joint draws on contexts are, for whole rules, equivalent to SD-strategy-proofness, which says that the lottery after a sincere ballot stochastically dominates, for that voter, the lottery after any other ballot: the draw is built along a path of adjacent swaps of the ballot, although for an isolated pair of lotteries it is a strictly stronger requirement from four alternatives on. With unanimity and at least three alternatives, Gibbard's (1977) random dictatorship theorem then makes the empirical models exactly the mixtures of dictatorships, as for Arrow's scenario: the scenario is at level 3, random dictatorship is its only anonymous model, and divided by the voters it is at level 2. (Checked in Lean: the scenario in the frame of Section 2 and the equivalence for whole rules, `lean/GSScenario.lean` (`gs_prop1`); the random dictatorship theorem, and with it the mixtures of dictatorships without any hypothesis, `lean/RandomDictatorship.lean` (`random_dictatorship`, `cor2_models`); that an anonymous one is random dictatorship, `lean/GSCorollary.lean` (`anonymous_uniform`).)

Without unanimity the constant rules are global sections, and they are anonymous, so relative to the voters' permutations the scenario is at level 4. It has contextual models all the same, already for one voter: the *random top two* gives the voter's first and second choice with probability $1/2$ each (`lean/GSTopTwo.lean`). A level says which sections exist, not that every model comes from them. For three alternatives the models without unanimity are known completely (*The Global Form*, Propositions 4 and 5). The lottery rules that are strategy-proof in the stochastic-dominance sense are exactly the mixtures of the deterministic strategy-proof rules and the $n$ random top twos, one for each voter. Each voter again has a real degree, which is the weight of that voter's dictatorship minus half the weight of that voter's random top two. A rule is non-contextual exactly when no degree is negative, and its contextual fraction, the least weight of a contextual part in a decomposition into a non-contextual model and another model (Abramsky, Barbosa and Mansfield), is

$$\mathrm{CF} = 2 \sum_i \max(0, -\deg_i).$$

(Proved from Gibbard's 1977 theorem. Checked in Lean for three alternatives and any finite set of voters, `lean/ContextualFraction.lean`, `lean/ContextualBridge.lean`, with Gibbard's theorem for three alternatives proved in `lean/Gibbard1977.lean`.)

## 6. Exits

An exit changes what counts as a value, and with the new values the problem is at a higher level or is solved. Two terms are needed for the table. A *maximal lottery* is a lottery over the candidates that no other lottery beats: if one candidate is drawn from it and one from any other lottery, the voters who prefer the first are on average at least as many as those who prefer the second. *Population-consistency* is consistency read ex ante, as in Section 4: if two electorates have the same lottery, so does their join.

| Problem | Level | Exit | What it costs |
|---|---|---|---|
| a cycle on a bounded line | 1 | close the line into a circle | a cyclic order instead of a ranking |
| consistency with the Condorcet principle | 1 | maximal lotteries, consistent ex ante: the lottery as a value in the simplex (Brandl, Brandt and Seedig) | the drawn winner is not consistent |
| the same | 1 | allow the rule to elect nobody (Section 4) | no decision where there is no Condorcet winner |
| participation with the Condorcet principle | 1 | maximal lotteries with lotteries compared by independent draws (Brandl, Brandt and Hofbauer) | SD-participation fails |
| Arrow, divided by the voters | 2 | random dictatorship | a hidden variable that breaks the symmetry |
| a contextual loop | 2 | tell the rounds of a finite cover apart | a section that closes only after $k$ rounds |

The ex ante reading is not a weakening of the ex post one but a different statement. It is about lotteries as wholes, not about the winners drawn from them. That is why maximal lotteries satisfy population-consistency and elect every Condorcet winner, while Theorem 4 excludes both together for joint draws.

When can the symmetry be kept without fractions? For constraint satisfaction problems the answer is known. Such a problem asks for values of variables that satisfy constraints taken from a fixed set of relations, its *constraint language*; "not all equal" on three bits is one such relation. Its basic linear-programming relaxation asks only for distributions that are locally consistent, which are the empirical models of Section 2. The relaxation decides every instance exactly when the language has symmetric polymorphisms of all arities (Kun, O'Donnell, Tamaki, Yoshida and Zhou). Read through Section 5, where polymorphisms are aggregation rules and their arity is the number of voters, symmetric polymorphisms are anonymous rules that treat every pair in the same way. So the symmetry can be kept integrally for every size of electorate exactly when local consistency implies a global solution. For "not all equal" it cannot: the assignment $1/2$ everywhere, the fixed point of reversing every preference, satisfies every relaxation and cannot be rounded.

## 7. Relation to other work

The hierarchy below the new level is that of Abramsky and Brandenburger, and the link between constraint satisfaction and local hidden variables is due to Abramsky, Gottlob and Kolaitis. Aggregation as polymorphisms is due to Dokow and Holzman and to Szegedy and Xu. Rajsbaum and Raventós-Pujol give a combinatorial-topology proof of Arrow's theorem by the index lemma and place it among symmetry-breaking tasks, and Felber, Hummes Flores and Rincon Galeana characterise task solvability by global sections of a task sheaf. Baryshnikov and Root prove the Gibbard–Satterthwaite theorem topologically, with one oriented cycle of the profile space for each voter; the degrees of Section 5 are the elementary form of such invariants for three alternatives. For cycle scenarios the polytope of empirical models and its contextual vertices are described by Araújo, Quintino, Budroni, Terra Cunha and Cabello for binary outcomes and by Kharoof, Okay and Ipek in general, and the cohomological obstructions to global sections are due to Abramsky, Mansfield and Barbosa. Systems that signal, such as the coin rule, are the subject of Dzhafarov and Kujala's contextuality-by-default, which separates contextuality from direct influences of context and would give the coin rule a measure of contextuality beyond its signalling. For promise problems, where the symmetric fractional solution need only be rounded into a weaker target, symmetric polymorphisms and relaxations are studied by Brakensiek and Guruswami. On the probabilistic side, the results used are those of Barberà and Sonnenschein, McLennan, Brandl, Brandt and Seedig, Brandl, Brandt and Hofbauer, and Brandt, Geist and Peters. Group-theoretic existence conditions for anonymous and neutral rules are due to Moulin, Bubboloni and Gori, and Doğan and Giritligil. The companion papers *Cycles and Twists* and *Walls and Strategy* treat the topology of the cycle and the computability of strategy.

## 8. Status and open problems

| Statement | Status | Check |
|---|---|---|
| Proposition 1 (division) | proved here, elementary | `lean/Scenarios.lean` |
| Converse on loops: every empirical model of a loop is the division of a non-contextual model on a finite cover | proved (*Covers and Division*); the vertex form is Kharoof, Okay and Ipek's | `lean/Covers.lean`, `lean/CoversDecomp.lean` (levels stated for loops directly); `scripts/contextuality/loop_covers.py` |
| Corollary (no further levels) | proved here, elementary | not in Lean |
| Value spaces at levels 1, 2, 4 | proved (*Cycles and Twists*) | `lean/ValueSpaces.lean` |
| Theorem 2 (consistent Condorcet extensions elect no beaten candidate) | proved; sharpens Young and Levenglick | `lean/Consistency.lean` |
| Lemma 3 (joint draw), Theorem 4 | proved here | `lean/Couplings.lean` (Lemma 3, both directions), `lean/JoinLotteries.lean` (Theorem 4, weighted electorates); `scripts/consistency/ex_post_consistency.py` |
| Electing nobody: the rule that elects the Condorcet winner or nobody is consistent; it fails when "nobody" is subject to consistency | proved here, elementary; the example checked by enumeration | not in Lean |
| Participation at level 1 | cited (Brandt, Geist and Peters), equivalence with joint draws proved here | `lean/Couplings.lean` (`mono_iff_dom`, the equivalence); same script |
| Finite electorates through all four levels (three alternatives) | proved by exhibited rules, models and certificates, found by computation; the certificates at 8 and 9 voters are Brandt, Dong and Peters' proofs; the neutral rule for at most two voters computed only | `lean/ConsistencyCertificates.lean`, `lean/ConsistencyExistence.lean`, `lean/ConsistencyLotteries.lean`, `lean/ConsistencyModels.lean`, `lean/ProfileFacts.lean` (anonymous rules; not as levels of one scenario); `scripts/consistency/yl_certificates.py`, `electorate_scenario.py` |
| The obstruction at level 1 is pointwise, a dual certificate | proved for the two certificates; the comparison with the winding is interpretation | same Lean files; `scripts/consistency/yl_certificates.py` |
| Global sections of Arrow's scenario | cited (Arrow); here also derived from Theorem 5′ | `lean/ArrowScenario.lean` (`global_dict`, any finite sets of voters and of at least three alternatives); `scripts/symmetry/arrow_as_csp.py`, two and three voters |
| Theorem 5: empirical models of Arrow's scenario are mixtures of dictatorships | proved here, three alternatives, any number of voters | `lean/ProbabilisticArrow.lean` (any finite set of voters, following the proof step by step); `scripts/symmetry/probabilistic_arrow.py` (two and three voters) |
| Theorem 5′: the same for any number of alternatives | proved here, any number of voters, by induction | `lean/ArrowBase.lean` (`theorem5'`, with `ArrowGeneral.lean`, `PathPinning.lean`); `scripts/symmetry/pin_path_certificate.py` ($m \leq 10$), `path_proof_check.py` ($m \leq 6$); earlier form, $m \leq 6$: `pin_certificate_m.py`, independently `pin_independent_check.py`; `probabilistic_arrow.py`, part 4 (four alternatives, up to four voters) |
| Degrees: integer for rules, real for empirical models, anonymity as $n \cdot d = 1$ | proved (*The Global Form*), three alternatives | `lean/GlobalForm.lean`, `lean/GlobalFormReal.lean`, `lean/RealDegreeBridge.lean`, `lean/LocalPareto.lean` |
| Coin rule: weakly but not fully compatible; its expected winding depends on the context | computed | `scripts/symmetry/probabilistic_arrow.py` (compatibility), `scripts/topology/voter_degrees.py` (winding); not in Lean |
| Gibbard–Satterthwaite scenario: joint draws equivalent to SD-strategy-proofness for whole rules; with unanimity the models are the mixtures of dictatorships | proved (the second is Gibbard's random dictatorship theorem) | `lean/JointDraws.lean`, `lean/GSScenario.lean` (first part); `lean/RandomDictatorship.lean`, `lean/GSCorollary.lean` (second part, without hypothesis); `scripts/strategy/gs_joint_draws.py`, `gs_scenario.py` (three alternatives with two and three voters, four with two) |
| Gibbard–Satterthwaite without unanimity: contextual models for one voter; for three alternatives the decomposition and the contextual fraction | proved (the second from Gibbard 1977, *The Global Form*) | `lean/GSTopTwo.lean`, `lean/ContextualFraction.lean`, `lean/ContextualBridge.lean`, `lean/Gibbard1977.lean`; `scripts/strategy/gs_random_top_two.py` |
| Isotropy lemma and recovered existence conditions | proved; conditions computed | `lean/Isotropy.lean` (the lemma, any group action); `scripts/symmetry/isotropy_check.py`; `lean/ProfileFacts.lean` for one case |
| Distributed-computing analogy, readings of exits | interpretation | |

**Not checked in Lean.** The repository's Lean roadmap (`lean/roadmap.md`) lists these as targets.

1. The levels as statements about scenarios. Only Arrow's scenario is stated in Lean as a level in the frame of Section 2. For the value spaces of Section 3, the electorates of Section 4, the loops of Section 2 and the Gibbard–Satterthwaite scenario, Lean checks the facts that make up the level (no model, a model and no section, sections of which none is symmetric), each in its own encoding.
2. The first row of the table of Section 4: a neutral consistent Condorcet extension for at most two voters.
3. The coin rule: that it is weakly compatible, admits no fully compatible lotteries for three voters, and has no degree.
4. The corollary of Section 2 that there are no further levels, and the remark of Section 4 on electing nobody.

Not planned: the no-show theorem at level 1, which is cited and rests on a computer search; the existence conditions recovered from the isotropy lemma, which are computed for small cases; that ten profiles are the least for the certificate at eight voters; degrees for more than three alternatives.

**Open problems.**

1. Under weak compatibility, rules beyond the mixtures exist for three to five alternatives and not from six on (McLennan): how far from the mixtures can they be, measured by their signalling?
2. A single scenario with electorates and their extensions as contexts, in which consistency and participation are both constraints, is given in *Consistency as an Extension Problem*, Section 3c. Both level-1 theorems are statements about its sub-scenarios. For three alternatives the combination fails from the same electorate sizes as consistency alone: 8 voters for deterministic rules, 9 for lotteries drawn jointly. At eight voters its weakly compatible families can be made empirical models, so the joins pass through all four levels (Section 4). Open: whether from four alternatives on the combination fails for smaller electorates than either constraint alone, and the levels for four alternatives.
3. *Invariants.* Level 3 has an integer invariant for three alternatives, the degree, and level 1 has none along loops (Sections 4 and 5). Open: the degrees below the top dimension for more than three alternatives, where every loop of rankings contracts; an invariant at level 2 for scenarios that are not loops; and whether the certificate at nine voters, in which each candidate's contribution at one profile is forced to zero while the contributions add up to one, is a fixed-point index.
4. *The converse of division beyond loops.* Is there one statement that covers divisions by groups that act freely, as on covers, and by groups that do not, as the voters' permutations on Arrow's scenario? Are the empirical models of the electorate scenario at eight voters divisions of a cover, and of which? And is there, in social choice, contextuality that no cover removes?

## References

- Abramsky, S. (2014). Contextual semantics: from quantum mechanics to logic, databases, constraints, and complexity. arXiv:1406.7386.
- Abramsky, S., Barbosa, R. S. and Mansfield, S. (2017). Contextual fraction as a measure of contextuality. *Physical Review Letters* 119, 050504.
- Abramsky, S. and Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics* 13, 113036.
- Abramsky, S., Gottlob, G. and Kolaitis, P. G. (2013). Robust constraint satisfaction and local hidden variables in quantum mechanics. *IJCAI 2013*, 440–446.
- Abramsky, S., Mansfield, S. and Barbosa, R. S. (2012). The cohomology of non-locality and contextuality. *Proceedings of the 8th International Workshop on Quantum Physics and Logic (QPL 2011)*, Electronic Proceedings in Theoretical Computer Science 95, 1–14. arXiv:1111.3620.
- Araújo, M., Quintino, M. T., Budroni, C., Terra Cunha, M. and Cabello, A. (2013). All noncontextuality inequalities for the n-cycle scenario. *Physical Review A* 88, 022118. arXiv:1206.3212.
- Arrow, K. J. (1963). *Social Choice and Individual Values*, 2nd ed. Yale University Press.
- Barberà, S. and Sonnenschein, H. (1978). Preference aggregation with randomized social orderings. *Journal of Economic Theory* 18, 244–254.
- Baryshnikov, Y. and Root, J. (2024). A topological proof of the Gibbard–Satterthwaite theorem. *Economics Letters* 234, 111447. arXiv:2309.03123.
- Brakensiek, J. and Guruswami, V. (2020). Symmetric polymorphisms and efficient decidability of promise CSPs. *SODA 2020*. arXiv:1907.04383.
- Brandl, F., Brandt, F. and Hofbauer, J. (2019). Welfare maximization entices participation. *Games and Economic Behavior* 114, 308–314.
- Brandl, F., Brandt, F. and Seedig, H. G. (2016). Consistent probabilistic social choice. *Econometrica* 84, 1839–1880.
- Brandt, F., Dong, C. and Peters, D. (2024). Condorcet-consistent choice among three candidates. arXiv:2411.19857.
- Brandt, F., Geist, C. and Peters, D. (2017). Optimal bounds for the no-show paradox via SAT solving. *Mathematical Social Sciences* 90, 18–27.
- Bubboloni, D. and Gori, M. (2016). Resolute refinements of social choice correspondences. arXiv:1506.06069.
- Castañeda, A., Herlihy, M. and Rajsbaum, S. (2012). An equivariance theorem with applications to renaming. *LATIN 2012*, LNCS 7256. arXiv:1102.4946.
- Doğan, O. and Giritligil, A. E. (2022). Anonymous and neutral social choice: a unified framework for existence results, maximal domains and tie-breaking. *Review of Economic Design*. doi:10.1007/s10058-021-00269-0.
- Dokow, E. and Holzman, R. (2010). Aggregation of binary evaluations. *Journal of Economic Theory* 145, 495–511.
- Dzhafarov, E. N., Kujala, J. V. and Larsson, J.-Å. (2015). Contextuality in three types of quantum-mechanical systems. *Foundations of Physics* 45, 762–782.
- Felber, S., Hummes Flores, B. and Rincon Galeana, H. (2025). A sheaf-theoretic characterization of tasks in distributed systems. arXiv:2503.02556.
- Gibbard, A. (1977). Manipulation of schemes that mix voting with chance. *Econometrica* 45, 665–681.
- Kharoof, A., Okay, C. and Ipek, S. (2024). Extremal simplicial distributions on cycle scenarios with arbitrary outcomes. arXiv:2406.19961.
- Kochen, S. and Specker, E. P. (1967). The problem of hidden variables in quantum mechanics. *Journal of Mathematics and Mechanics* 17, 59–87.
- Kun, G., O'Donnell, R., Tamaki, S., Yoshida, Y. and Zhou, Y. (2012). Linear programming, width-1 CSPs, and robust satisfaction. *ITCS 2012*.
- McLennan, A. (1980). Randomized preference aggregation: additivity of power and strategy proofness. *Journal of Economic Theory* 22, 1–11.
- Moulin, H. (1988). Condorcet's principle implies the no show paradox. *Journal of Economic Theory* 45, 53–64.
- Moulin, H. (1991). *Axioms of Cooperative Decision Making*. Cambridge University Press.
- Nandeibam, S. (2003). A reexamination of additivity of power in randomized social preference. *Review of Economic Design* 8, 293–299.
- Pattanaik, P. K. and Peleg, B. (1986). Distribution of power under stochastic social choice rules. *Econometrica* 54, 909–922.
- Rajsbaum, S. and Raventós-Pujol, A. (2025). A combinatorial topology approach to Arrow's impossibility theorem. *Social Choice and Welfare*. doi:10.1007/s00355-025-01609-7.
- Szegedy, M. and Xu, Y. (2015). Impossibility theorems and the universal algebraic toolkit. arXiv:1506.01315.
- Young, H. P. and Levenglick, A. (1978). A consistent extension of Condorcet's election principle. *SIAM Journal on Applied Mathematics* 35, 285–300.
- *Cycles and Twists*; *Walls and Strategy* (companion drafts, this repository).
- *A Map of Voting Paradoxes*, *Consistency as an Extension Problem*, *Where the Symmetry Goes*, *Contextuality and Symmetry*, *Theorem 5 for any number of alternatives*, *Gibbard–Satterthwaite as a Scenario*, *Covers and Division*, *The Global Form*, *Equivariant Obstructions* (working notes, this repository).
