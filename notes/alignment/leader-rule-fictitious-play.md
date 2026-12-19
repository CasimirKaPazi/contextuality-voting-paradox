# The Leader Rule with Memory as Fictitious Play

*Working note. It takes up the first key question of the roadmap, whether strategic play has a state that it reaches and does not leave, at the two places where the notes had left it open: the convergence to the maximal lottery that* Strategy and the Maximal Lottery *computes and does not prove, and the existence of a self-confirming poll in a smooth model of beliefs. For the first, the play of that note is shown to be fictitious play of the game of majority margins: exactly so when time is continuous, where the convergence follows in a few lines with a rate, and up to a handicap for each candidate when the play goes in rounds, where the convergence is reduced to the handicaps growing more slowly than the number of rounds. For three candidates that last step is proved, with the rate 1/√t that the computations show (Proposition 6), and so for any number of candidates whose majority relation has strong components of at most three (Proposition 7); for larger components it is computed and not proved. For the second, existence holds by the usual fixed-point argument once indifferent voters may divide, and is known. Propositions 1 to 4, 6 and 7 are proved here and checked by `scripts/strategy/leader_fictitious.py`; Proposition 5 is proved here, is in substance Myerson and Weber's, and is not checked by computation; Sections 6 and 7 are interpretation. Propositions 3 and 4 are checked in Lean (`lean/Alignment/LeaderFictitious.lean`), and so are Propositions 6 (`lean/Alignment/LeaderThree.lean`) and 7 (`lean/Alignment/LeaderLayers.lean`).*

## 1. The play

The setting is that of *Strategy and the Maximal Lottery*, Section 2. There are n voters with strict rankings of the candidates, and m_xy is the number who prefer x to y minus the number who prefer y to x. A poll (L, R) names a leader and a challenger. A voter who answers it by the leader rule approves every candidate she prefers to L, and L itself if she prefers L to R. In each round every voter recalls one earlier poll, drawn uniformly, and answers it; the two highest scores give the next poll.

The score of x in a round is n/2 plus half the average, over the polls so far, of what a poll adds for x: m_xL for a poll led by another candidate L, and m_xR for a poll (x, R) (Proposition 1 of that note). So the play can be written with sums in place of averages. Let Z_x be the sum of these amounts over the polls so far, the *cumulative score*. A round takes the candidate L with the highest and the candidate R with the second highest cumulative score, and adds

- m_LR to Z_L, and
- m_xL to Z_x for every other candidate x, the challenger included.

Two things are used throughout. What a candidate other than the leader receives does not depend on who the challenger is. And the leader and the challenger receive opposite amounts, m_LR and m_RL.

Write q for the frequencies with which the candidates have led, and

- U_x for the sum of m_xL over the past leaders L, so that U_x is the number of rounds times the margin g_x of x against the lottery q;
- H_x for the sum of m_xR over the polls (x, R) that x has led, so that Z_x = Z_x(0) + U_x + H_x;
- r for the sum of the two highest cumulative scores.

A lottery q is maximal exactly when g_x ≤ 0 for every x. Fictitious play of the game of margins, the symmetric zero-sum game in which each of two players names a candidate and the payoff is the margin, would have each new choice maximise U (Brown 1951; Robinson 1951). The play here maximises Z, and the difference is H, the leader's own treatment under the leader rule.

## 2. Continuous time

Let the scores move continuously: at every time Z_L grows at the rate m_LR and every other Z_x at the rate m_xL, where L and R are the two highest. This is the play in rounds with rounds made short against the distances between the scores. It is assumed that scores are tied only at single instants and never three at once.

**Proposition 1 (the play is fictitious play).** In continuous time,

1. r is constant, say r = c;
2. the leader's U does not move while it leads, and U_x + Z_x(0) is c/2 for the leader and at most c/2 for every other candidate, if the lead that the first leader starts with, Z_L(0) − c/2, is not counted in its Z_L(0).

So at every time the leader is a candidate with the highest U: the sequence of leaders is a path of fictitious play of the game of margins. *(Proved here; checked in exact arithmetic on 18 profiles without a Condorcet winner, 400 changes of poll each.)*

*Proof.* (1) While the same two candidates are highest, their sum moves at the rate m_LR + m_RL = 0, whichever of them leads. When a third candidate passes the challenger the two are tied, so r has no jump. (2) While x leads, U_x moves at the rate m_xx = 0 and Z_x moves as H_x does. A candidate takes the lead at a tie with the leader, and the two tied at the top have c/2 each; it loses the lead at such a tie as well. So over each lead of x the change of H_x is zero, and at any time H_x is zero for a candidate that does not lead and Z_x − c/2 for the leader. Hence U_x + Z_x(0) = Z_x − H_x is c/2 for the leader, and for another candidate it is Z_x, which is at most the challenger's score and so at most c/2. ∎

**Proposition 2 (convergence, with a rate).** In continuous time the margin of every candidate against the lottery of past leaders satisfies g_x(t) ≤ (c/2 − Z_x(0))/t. So every limit of the frequencies of the leaders is a maximal lottery, and with an odd number of voters, where the maximal lottery is unique, the frequencies converge to it. The correction h = H/t is zero for every candidate but the leader, for whom it is half the distance to the challenger divided by t; without a Condorcet winner and with an odd number of voters it tends to zero. *(Proved here, from Proposition 1.)*

*Proof.* U_x = t g_x, and Proposition 1 bounds it. For h: the distance to the challenger grows at most at the rate 2μ during a lead, μ being the largest margin, so it is enough that the current lead is short against t. If leads of length at least εt recurred, with L leading from t₀ to t, then q(t) would be a mixture of q(t₀) and the sure L with weight at least ε on the second; as t grows, either t₀ grows too and both q(t₀) and q(t) approach the maximal lottery, or it does not and q(t) approaches the sure L. Either way the maximal lottery would be a sure candidate. ∎

That fictitious play in continuous time has the highest U constant in a symmetric zero-sum game, and so converges at the rate 1/t, is known (Harris 1998†). What is added here is that the leader rule with remembered polls is such a play. The leader's bonus H is the lead it has built over its challengers, and the rule that the challenger is the candidate who actually came second makes the challenger lose exactly what the leader gains. So the bonus is used up at the moment the leader is caught, and it never moves the time at which the lead changes away from the time at which fictitious play would change it.

## 3. Rounds

In rounds the scores jump, a candidate takes the lead a little above the tie and loses it a little below, and r rises a little when a third candidate passes the challenger. These amounts can be booked exactly.

For a candidate x that does not lead at round t let d_x(t) = r(t)/2 − Z_x(t) ≥ 0 be its *deficit*, and let the leader's deficit be zero. For a lead of x that begins at round s₁ and has ended by round s₂, let the *entry loss* be Z_x(s₁) − r(s₁)/2 ≥ 0 and the *exit loss* r(s₂)/2 − Z_x(s₂) ≥ 0. Let λ_x(t) be the sum of these losses over the leads of x up to t, and ρ_x(t) the total rise of r during the rounds that x led. The *handicap* of x is

  a_x(t) = (r(t) − ρ_x(t))/2 + λ_x(t).

**Proposition 3 (fictitious play with handicaps).** In rounds, with any rule for ties,

1. r never falls, and rises by at most 2μ in a round;
2. U_x(t) = a_x(t) − d_x(t) − Z_x(0) for every candidate x and every round t;
3. the handicap a_x never falls, and it rises only in a round after which the poll is another one, by at most 3μ (the formalisation gives 2μ, Section 8, and the proofs of Propositions 6 and 7 use that).

So the leader of each round is the candidate with the highest U_x − a_x + Z_x(0), which for the leader is zero and for every other candidate is −d_x; and g_x(t) ≤ (a_x(t) − Z_x(0))/t for every candidate. *(Proved here; the identity and the monotonicity checked at every round, in integers, on 120 random profiles with three to six candidates, 3000 rounds each.)*

*Proof.* (1) The leader and the challenger of a round receive opposite amounts, so their sum after the round is r, and the two highest have at least that. No score moves by more than μ. (2) In a round led by x, U_x does not move and Z_x moves as H_x does. So over a lead from s₁ to s₂ the change of H_x is Z_x(s₂) − Z_x(s₁), which is (r(s₂) − r(s₁))/2 less the two losses. Summing over the leads, H_x = ρ_x/2 − λ_x for a candidate that does not lead, and U_x = Z_x − Z_x(0) − H_x with Z_x = r/2 − d_x gives the claim. For the leader the current lead contributes Z_x(t) − r(s₁)/2 less the entry loss, and r(t) − ρ_x(t) is then r(s₁) less the rises of r during the earlier leads of x. (3) r − ρ_x is r(0) plus the rises of r while others led. If the poll is unchanged, the top two are unchanged, r does not rise and no lead begins or ends. An entry loss is half the distance of the new leader to the second after one round, at most μ; an exit loss is at most 2μ, and a rise of r adds at most μ. ∎

**Consequence.** If the handicaps grow more slowly than the number of rounds, the frequencies of the leaders approach the maximal lottery; for this it is enough that the number of changes of poll does. *(From Proposition 3.)*

**Proposition 4 (a play that repeats).** Suppose that from some round on the play repeats with a period P: the polls recur, and over a period all cumulative scores of the candidates that occur in the polls rise by the same amount κ. If more than one candidate leads, then κ = 0, every change of lead in the period happens at an exact tie, and the frequencies of the leaders over a period are a maximal lottery. *(Proved here. No such play was found: of 34,992 starts on cycles of three candidates with margins up to 6, none repeats within 4000 rounds.)*

*Proof.* Over a period the change of H_x is at most half the rise of r during the leads of x, by the proof of Proposition 3, the losses being non-negative. The rises of r over the period sum to 2κ. So the change of U_x over a period is at least κ less half the rise of r during the leads of x, which is at least zero. Weighted with the frequencies of the leaders the changes of U sum to zero, the game being zero-sum. So each is zero for every leader, the rise of r during the leads of each leader is all of 2κ, and with two leaders κ = 0. Then all losses are zero, the margin against the leaders' lottery is zero for the candidates in the polls, and a candidate outside them, who never rises to second place, cannot have a positive one. ∎

So a play that stays bounded is not a way for the convergence to fail. What is left open is a play in which the handicaps grow in proportion to the rounds. For three candidates there is none:

**Proposition 6 (convergence in rounds for three candidates).** Let the margins of three candidates form a cycle: a beats b by α, b beats c by β and c beats a by γ, all positive. Let P = (β, γ, α), which is the maximal lottery times S = α + β + γ, and let μ be the largest margin. In rounds, with any starting scores and any rule for ties:

1. the *weighted deficit* w(t) = Σ_x P_x d_x(t) never falls, and does not move in a round after which the poll is the same;
2. the lead passes from a candidate only to the one that beats it; while the leader stays, the challenger passes only from the candidate the leader beats to the one that beats it, and not back;
3. from any round s, in the next ⌊w(s)/(2Sμ)⌋ rounds the poll changes at most three times, and w rises by at most 6Sμ;
4. w(t) ≤ √(A + Bt) + 6Sμ for every round t, with A = max(w(0)², 100S²μ²) and B = 84S²μ².

So t g_x(t) ≤ a_x(0) − Z_x(0) + w(t)/P_x for every candidate x: the margin of every candidate against the lottery of past leaders is at most a constant times 1/√t, and the frequencies of the leaders approach the maximal lottery, the rate 1/√t being that of the margins (see the remark at Proposition 7). Statement 1 holds for any number of candidates whenever the maximal lottery has full support, P being that lottery. *(Proved here; checked in integers at every round, and in windows from every seventh round, on 500 plays of 20,000 rounds with margins up to 8 and ties broken by a fixed order or at random; and over a million rounds on two cycles, where w/√t stays below 15 and √t times the largest margin below 2.)*

*Proof.* (1) The maximal lottery P has margin zero against every candidate: Σ_x P_x m_xy = 0 for every y. Summed over the past leaders, Σ_x P_x U_x(t) = 0. By Proposition 3 (2), w(t) is then Σ_x P_x a_x(t) less the constant Σ_x P_x Z_x(0), and by Proposition 3 (3) no handicap falls, and none moves in a round after which the poll is the same.

(2) If the leader L of a round beats y, then y receives m_yL < 0 and ends the round below its score before it, which was at most r/2; r does not fall, and the leader of the next round has at least half of it. So y does not lead in the next round, and with three candidates in a cycle the only other candidate is the one that beats L. While L leads, the candidate that beats L rises and the one it beats falls, so once the first is the challenger it stays above the second.

(3) The quantity r/2 − Z_y of a candidate y falls by at most μ in a round, since r does not fall and Z_y rises by at most μ, and it is at most zero for the leader. So a candidate with deficit d at round s does not lead in the rounds s + k with μk < d. Take for y a candidate with the largest deficit at s, so that w(s) ≤ S d_y(s), and let n = ⌊w(s)/(2Sμ)⌋. If n ≥ 1, then w(s) > 0, y is not the leader, and μn ≤ w(s)/2S < d_y(s): y does not lead in the window of n rounds. By (2) the lead moves round the cycle, from L to the candidate that beats L and from there to y. So it changes at most once in the window, and each of the at most two leads changes its challenger at most once. A change of poll raises each handicap by at most 2μ (Section 8), and so w by at most 2Sμ.

(4) Let windows begin at s_0 = 0 and s_{j+1} = s_j + max(1, n_j), with n_j the length of (3) at s_j, and write w_j = w(s_j) and c = 6Sμ. By (3), or by the bound for one round if n_j = 0, w rises by at most c within each window. If w_j < 4Sμ, then w_{j+1}² < (4Sμ + c)² = 100S²μ². Otherwise n_j ≥ w_j/2Sμ − 1 ≥ w_j/4Sμ ≥ 1, and w_{j+1}² ≤ w_j² + 2cw_j + c² ≤ w_j² + (2c + c²/4Sμ)·4Sμ·n_j = w_j² + B n_j. By induction w_j² ≤ A + B s_j, and every round t lies in some window, so w(t) ≤ √(A + Bt) + c. Finally P_x(a_x(t) − a_x(0)) ≤ Σ_y P_y(a_y(t) − a_y(0)) = w(t) − w(0), each term being non-negative, and t g_x(t) = U_x(t) ≤ a_x(t) − Z_x(0) by Proposition 3 (2). ∎

What the proof uses is that the weighting by the maximal lottery turns the zero sum of the game into a quantity that only grows, so that the handicaps cannot grow without the deficits, and that a large deficit keeps its candidate from the lead long enough for the other two to settle. It does not bound the number of changes of poll: a play whose changes are at exact ties keeps w bounded and may change the poll often, and its frequencies still converge. For fictitious play itself, without the leader's bonus, the same rate on weighted versions of rock, paper, scissors is known, for symmetric starts and any rule for ties (Lazarsfeld, Piliouras, Sim and Wibisono 2025, cited from the abstract); the argument here was not compared with theirs.

The proof of Proposition 6 does not need the three candidates to be the only ones. What it needs is that, while the lead stays within a set of candidates, a weighting with margin zero against each of them keeps the deficits from falling, and that a set too small to have one cannot change the lead often. Both hold for every strong component of the majority relation with at most three members. A *strong component* is a largest set of candidates in which each can be reached from each by a chain of majority defeats. The components are ordered: every member of a higher one beats every member of a lower one.

**Proposition 7 (convergence in rounds when the components are small).** Let no margin between two candidates be zero (as with an odd number of voters), and let every strong component of the majority relation have at most three members. In rounds, with any number of candidates, any starting scores and any rule for ties:

1. the lead never passes to a lower component;
2. while the lead stays with one candidate, r rises by at most 2μ in all;
3. if a candidate leads at some round of a stretch of k rounds, its deficit at the end of the stretch is at most 2μk;
4. the handicaps together rise by at most C(√t + 1) in t rounds, for a constant C that depends on the margins and not on the starting scores.

So t g_x(t) ≤ a_x(0) − Z_x(0) + C(√t + 1) for every candidate x: the margin of every candidate against the lottery of past leaders is at most a constant times 1/√t, and the frequencies of the leaders approach the maximal lottery, whose support is the top component. The rate 1/√t is that of the margins; for the distance of the frequencies from the set of maximal lotteries it follows by the bound of Hoffman for systems of linear inequalities, which is not written out here and not in Lean. *(Proved here; checked at every round on 42 plays of 20,000 rounds with four to nine candidates in components of one and three, with ties broken at random, and over a million rounds on one of them; checked in Lean.)*

*Proof.* (1) A candidate the leader beats does not lead in the next round (proof of Proposition 6 (2)). So the lead passes only to a candidate that beats the leader, which with no zero margins is never in a lower component.

(2) Let ℓ lead in rounds t and t + 1. Every other candidate x receives m_xℓ in round t, whoever the challenger is, and ℓ receives m_ℓR with R the challenger of round t. So r(t + 1) − r(t) = Z_R′(t) − Z_R(t) + m_R′ℓ − m_Rℓ, with R′ the challenger of round t + 1. The challenger has the highest score after the leader, so the first difference is at most zero, and the rises of r in the rounds of one lead add up to at most m_R′ℓ − m_Rℓ for the last and the first challenger, which is at most 2μ.

(3) If x leads at round u, its score at u is at least r(u)/2. Over the e − u rounds to the end e its score falls by at most μ(e − u) and r rises by at most 2μ(e − u), so its deficit at e is at most 2μ(e − u).

(4) By (1) the rounds fall into at most as many segments as there are components, the lead staying within one component in each, and a round in which the component of the leader changes raises each handicap by at most 2μ (Section 8). A candidate that does not lead in a round has its handicap raised by half the rise of r in that round.

Within a segment of a component of one candidate the lead does not change. By (2) every handicap rises by at most μ.

Within a segment of length τ of a component D of three, a cycle, let π be its maximal lottery, which gives every member of D positive weight and has margin zero against each of them. Write Ψ = Σ_{x∈D} π_x d_x. In a round led by a member of D, Σ_{x∈D} π_x U_x does not move, so by Proposition 3 (2) Ψ rises exactly by Σ_{x∈D} π_x times the rise of a_x, and does not fall.

Cut the segment into pieces of k rounds and a remainder.
- **A piece in which some member of D does not lead.** The lead stays within two members, one of which beats the other, so it changes at most once in the piece, and Ψ rises by at most 4μ.
- **A piece in which all three lead.** At its end every deficit in D is at most 2μk by (3), so Ψ is at most 2μk.
- **Over the segment.** Ψ rises by at most 2μk + 4μτ/k, plus 2μk for the remainder.

Each round raises each handicap in D by at most the rise of Ψ divided by the smallest weight π_min. In a round led within D the two members that do not lead each have their handicap raised by half the rise of r, so the rise of r is at most the sum of the rises of the handicaps in D. Every candidate outside D gets half of that. So all the handicaps together rise by at most c(4μk + 4μτ/k) in the segment, with c = 3n/π_min for n candidates.

Take k = ⌈√t⌉ for all segments up to round t. The lengths of the segments add up to at most t, so the handicaps rise by at most a constant times √t + 1 in all. The bound on the margins follows from Proposition 3 (2), as in Proposition 6. ∎

The condition is exactly as far as the argument reaches. Every strong component of four or more candidates contains four that lie on a cycle and form a strong component among themselves (every strong tournament has cycles of all lengths; Moon 1966†). The maximal lottery of four such candidates never gives all four positive weight. Such a lottery would have margin zero against each of them, so the 4 × 4 matrix of their margins would be singular. Its determinant is the square of the Pfaffian m_ab m_cd − m_ac m_bd + m_ad m_bc, and with all margins odd that is a sum of three odd numbers, which is odd and not zero. So within such a set Ψ falls while a candidate outside the support leads, by that candidate's defeat against π. Nothing in the argument limits how long such candidates lead while the handicaps grow. Proposition 7 contains Proposition 6, and the case of a Condorcet winner, with a constant that does not depend on the starting scores.

## 4. What is computed

On cycles of three candidates and on random profiles of 31 voters with four and five candidates without a Condorcet winner, a million rounds from equal scores:

| | changes of poll after 10³, 10⁴, 10⁵, 10⁶ rounds | largest handicap | largest margin against the leaders' lottery |
|---|---|---|---|
| cycle with margins 3, 5, 1 | 49, 152, 483, 1527 | 55, 171, 525, 1656 | 0.043, 0.014, 0.0048, 0.0015 |
| cycle with margins 6, 8, 4 | 57, 185, 593, 1885 | 130, 402, 1276, 3985 | 0.124, 0.040, 0.013, 0.0036 |
| cycle with margins 1, 1, 1 | 63, 199, 632, 1999 | 22, 67, 211, 667 | 0.022, 0.0066, 0.0021, 0.00067 |
| four candidates (two profiles) | 61 to 1664; 42 to 1312 | 48 to 1447; 39 to 1205 | 0.041 to 0.0013; 0.039 to 0.0009 |
| five candidates (two profiles) | 40 to 1319; 54 to 1691 | 62 to 1781; 51 to 1357 | 0.056 to 0.0015; 0.051 to 0.0013 |

In every case the changes of poll and the handicaps grow as the square root of the number of rounds, by a factor close to √10 from column to column, and the largest margin falls as its inverse. This is the rate 1/√t against the 1/t of continuous time; for three candidates it is proved as an upper bound (Proposition 6). The picture that fits it: each change of poll adds a bounded amount to r and to the handicaps, the leads last in proportion to the distances between the scores, and these distances grow with the handicaps, since the average deficit, weighted with the frequencies of the leaders, equals the average handicap up to a constant (Proposition 3 and the zero sum). A play that has made k changes then needs about k further rounds for the next one. *(Computed; the picture is not a proof. For three candidates Proposition 6 proves the part of it that the convergence needs, with the average weighted by the maximal lottery in place of the frequencies of the leaders.)*

## 5. A self-confirming poll in a smooth model

The other open point is of a different kind. In the corner (T) of the leader rule no poll confirms itself without a Condorcet winner, which is why the play above needs memory. In a smooth model of beliefs the notes expected a self-confirming poll for every profile and had not shown it (*Strategic Information*, Section 7, question 1; *The Common Rationale*, Section 5).

Let a method have a finite set B of ballots, and let a poll be a vector p of shares of the ballots. There are finitely many types of voters with weights w_i, and v_i(b, p) is the expected utility that type i assigns to ballot b when the poll is p. A poll is *self-confirming with division* if p = Σ w_i σ_i, where each σ_i is a distribution over ballots that are best for type i at p. Division means that voters of one type who are indifferent between two ballots need not all cast the same one.

**Proposition 5 (existence).** If every v_i(b, p) is continuous in p, a poll that is self-confirming with division exists, for every profile and every method. If the types are spread so that at every poll the voters indifferent between two ballots have measure zero, a self-confirming poll exists without division. The condition of continuity holds in the model of *The Smooth Model across Methods*, where beliefs are a Dirichlet distribution with parameters s times the poll plus one half. *(Proved here. The first statement is in substance the existence of voting equilibria in Myerson and Weber 1993†.)*

*Proof.* The set of polls p of the form Σ w_i σ_i with σ_i on the best ballots of type i at p′ is non-empty and convex for every p′, and by continuity its graph is closed. Kakutani's theorem gives a fixed point. Under the second assumption the best ballot is unique for almost every voter, the shares of the best replies are a continuous function of the poll by dominated convergence, and Brouwer's theorem applies. In the Dirichlet model the density of the belief depends continuously on p at every point, the parameters being at least one half, and densities that converge pointwise converge in mean (Scheffé's lemma); the expected utility of a ballot is the integral of a bounded function against the density. ∎

The proposition says less than it may seem to. The model of *The Smooth Model across Methods* has 101 voters and gives ties to the most sincere ballot, which is not division, so a poll that reproduces itself exactly need not exist there; and the runs that do not come to rest (for Borda 15 to 38 per cent) are not explained by it either way, since a fixed point need not attract the walk of polls. Existence is thus not where the question lies. What the smooth model leaves open is which self-confirming polls the walk reaches, and where they are when there is no Condorcet winner.

## 6. What decides whether the play rests

*Interpretation, from the proofs. What the play does when each condition is removed, and how far the outcome then falls, is in* The Leader Rule without Its Assumptions *(`leader-rule-without-its-assumptions.md`): the maximal lottery is lost with each of them, and with it every bound except that no candidate leads whom all rank below another.* The roadmap asks which of memory, the order of ties, the size of coalitions and the method decide whether play rests, cycles or locks on one candidate. For the leader rule the proofs name three conditions, each of which the computations of *Strategy and the Maximal Lottery*, Section 4, had found to matter.

- **Memory.** Answering a poll drawn from all earlier ones makes the scores sums over the history, and fictitious play is the choice of a best reply to the history. Answering only the latest poll is the choice of a best reply to the last choice, which in a cycle of margins goes round.
- **The challenger is the candidate who came second.** Propositions 1 and 3 rest on the leader and the challenger receiving opposite amounts, so that their sum is kept and the leader's bonus is used up when it is caught. With a challenger drawn independently of the scores the leader gains against a weak challenger without the second-placed candidate losing, the bonus is not returned, and the play can stay on a candidate who is not a Condorcet winner, as computed there.
- **The order of ties (T).** Under the leader rule a candidate other than the leader receives m_xL, a number that depends on rankings alone and on the leader alone. That is what makes U the payoff of the game of margins. When a voter weighs a candidate against a mixture of leader and challenger, what the candidate receives depends on the challenger and on intensities, and the play is no longer fictitious play of a zero-sum game between candidates.

The size of coalitions does not enter: every voter answers alone. The state the play reaches is not a poll. No poll is at rest, and the maximal lottery is approached by the frequencies of the leaders.

Taken with the earlier notes, the first key question now stands as follows. In a smooth model a resting poll always exists, with division (Proposition 5). In the corner of the leader rule none exists without a Condorcet winner, and with memory the frequencies of the leaders have the maximal lottery as their only possible limit in continuous time (Proposition 2) and, in rounds, whenever the handicaps stay small against the number of rounds (Proposition 3), which is what the computations show; for three candidates they converge to it in rounds, at the rate 1/√t (Proposition 6), and so for any number whose strong components have at most three members (Proposition 7). Away from that corner the identity of the resting states is open.

## 7. What is not shown

- **Convergence in rounds for four or more candidates in one strong component.** Proved for three (Proposition 6), and for any number when every strong component of the majority relation has at most three members (Proposition 7). The remaining case is a strong component of four or more, where the maximal lottery of some four members never has full support (after Proposition 7). For more, the first statement of Proposition 6 still holds when the maximal lottery has full support, so the handicaps are bounded by the deficits weighted by it. What fails is the third: a candidate far behind no longer leaves only two to change the poll, and the others can change it many times while it climbs. A proof would need these to be controlled in turn, in the way Robinson's proof for fictitious play goes down to smaller games. When the maximal lottery does not have full support the weighting loses the candidates outside it, and the first statement gives an inequality in the wrong direction.
  *A second weighted deficit.* The weighting need not be the maximal lottery of all candidates. For any lottery w, with n_u(t) the number of rounds led by u and (Mw)_u the margin of u against w,

    Σ_y w_y d_y(t) = Σ_y w_y (a_y(t) − Z_y(0)) + Σ_u n_u(t) (Mw)_u,

  from Proposition 3 (2) and U_y = Σ_u n_u m_yu. With w the maximal lottery π of all candidates the last sum is the loss −γ_u n_u of the candidates outside its support, as above. With w the maximal lottery of the candidates other than one, z, when it gives all of them weight, the last sum is θ_z n_z, where θ_z is the margin of z against w, and θ_z > 0 if z is in the support of π (else w would be maximal among all). Then the deficits of the others, weighted by w, rise by at least θ_z in every round that z leads, beyond the rise of their handicaps: all candidates can be within a distance δ of the top only while z has led at most (δ + Σ_y w_y d_y(0))/θ_z rounds. For four candidates on a strong component there are two cycles of three. One, E, carries π and leaves out a candidate o; the other, T, contains o and leaves out a member z of E. So there are two quantities that never fall, the handicaps of E weighted by π, which is Σ_E π_y d_y + γ n_o up to a constant, and those of T weighted by w, which is Σ_T w_y d_y − θ n_z. *(Proved, from Proposition 3; both checked at every round of eight plays of 10⁵ rounds, `scripts/strategy/leader_four.py`. In those plays o falls behind at the rate γ per round, the changes of poll grow as √t, and the frequencies reach π within 0.004.)*

  This does not give the convergence. What it excludes is that all four stay close together while z keeps leading. What is still missing is a bound on the rounds led by o, or on the handicaps of E, that does not presuppose the other: if o leads often, Σ_E π_y d_y stays small, the windows of the argument for three are short, and nothing then limits the changes of poll among T except the second quantity, which is bounded by the deficits and so by the leads of z; a play in which z is close behind and does not lead is not excluded by the two together. The form of Robinson's induction that would fit: over windows of a fixed length, either some candidate is never in the poll, and the play in the window is the play of the others, or all are, and all deficits are then bounded by the length; in the first case the handicaps rise as in the smaller electorate, and in the second a quantity is needed that is bounded outright by the deficits and bounds every handicap. A weighted deficit is such a quantity when the maximal lottery has full support, which a strong component of four never has, so the induction would have to carry candidates outside the support, and that step is not found.
- **Continuous time is a model of its own.** It is not derived as a limit of the rounds. The differential inclusion that such a limit gives also admits motions that stay at a tie of three candidates with frequencies that are not maximal, the scores being equal as in the example of *Strategy and the Maximal Lottery*, Section 3; Proposition 4 excludes them for a play in rounds only when it repeats exactly.
- **Ties of three scores, and ties that last,** in continuous time.
- **An even number of voters.** The maximal lottery need not be unique, and the frequencies are then only shown to approach the set of maximal lotteries.
- **Where the self-confirming polls of the smooth model are,** whether the walk of polls reaches them, and whether they are maximal lotteries of some altered comparison between candidates. Proposition 5 gives existence only.
- **Exact best replies.** Nothing here applies to the play of *Strategy and the Maximal Lottery*, Section 5.
- **Other dynamics with the same limit.** Brandl and Brandt (2024) give a process on an urn of candidates whose empirical distribution approximates a maximal lottery; how it relates to the play here was not examined. The search for the leader rule with remembered polls as fictitious play was short and found nothing.

## 8. For Lean

Propositions 3 and 4 are checked in `lean/Alignment/LeaderFictitious.lean`, for any skew-symmetric margins and any rule for ties, with the handicap booked round by round as in the definition of Section 3. A round raises a handicap by at most 2μ there, which is sharper than the 3μ of Proposition 3 (3): an entry and an exit of the same candidate do not fall in one round, and with an entry the rise of r and the entry loss together are at most μ. The consequence is checked as the bound on the margins, U_x(t) at most a_x(0) − Z_x(0) plus 2μ for every change of poll; the step to the maximal lottery is not. In Proposition 4 the last step is checked for every candidate that does not lead in the period: its score grows by its margin each period and stays at most r/2, which is constant. Proposition 6 is checked in `lean/Alignment/LeaderThree.lean`, for three candidates named so that each x is beaten by x + 2, with any starting scores and any rule for ties: statement 1 for any number of candidates and any non-negative weighting with margin zero against every candidate (`wdef_mono`, `wdef_same`); statement 2 (`not_beaten` for any number of candidates, `next_leader`, `challenger_stays`); statement 3 (`no_lead`, `window`, `window'`); statement 4 (`wdef_sqrt`); and the bound on the margins, that U_x(t) is at most a constant times √t + 1 (`three`). The proof uses the sharper bound 2μ of the rise of a handicap. Proposition 7 is checked in `lean/Alignment/LeaderLayers.lean`, from the condition on the components itself: with no margin zero and strong components of at most three members, the levels and the weightings exist (`layers_of_comp`), which gives the bound (`small_components`) and the bound on the margins against the lottery of past leaders, a constant over √t (`small_components_rate`; `three_rate` for Proposition 6). The proof of the bound takes the components as levels: a candidate of a higher component beats every candidate of a lower one, and every level is a single candidate or has at most three members and a weighting with sum one, at least π_min on each member and margin zero against each (`Layers`). The statements are (1) `lead_up`, (2) `run_r`, (3) `elig`, the bound within a segment `seg_total`, the assembly `total`, and the bound on the margins `layers`. Not checked: that strong components of at most three give such levels, where the weighting of a cycle of three is the maximal lottery of `LeaderThree.lean`; and Moon's theorem and the Pfaffian remark after the proof. Proposition 1 would need the continuous play to be set up; Proposition 5 needs Kakutani's theorem.

## Computations

`scripts/strategy/leader_fictitious.py`: Proposition 1 in exact rational arithmetic, event by event; Proposition 3 at every round; the table of Section 4; the search for plays that repeat; the steps of Proposition 6 on cycles of three candidates; the steps of Proposition 7 on candidates in components of one and three.

## References

Entries marked † are cited from memory and not checked against the source.

- Brandl, F. and Brandt, F. (2024). A natural adaptive process for collective decision-making. *Theoretical Economics* 19(2), 667–703. Cited from the abstract.
- Brown, G. W. (1951). Iterative solution of games by fictitious play. In *Activity Analysis of Production and Allocation*, Wiley. †
- Harris, C. (1998). On the rate of convergence of continuous-time fictitious play. *Games and Economic Behavior* 22, 238–259. †
- Lazarsfeld, J., Piliouras, G., Sim, R. and Wibisono, A. (2025). Fast and furious symmetric learning in zero-sum games: gradient descent as fictitious play. *Proceedings of the Conference on Learning Theory* (COLT 2025), PMLR 291; arXiv:2506.13086. Cited from the abstract.
- Laslier, J.-F. (2009). The leader rule: a model of strategic approval voting in a large electorate. *Journal of Theoretical Politics* 21(1), 113–136.
- Moon, J. W. (1966). On subtournaments of a tournament. *Canadian Mathematical Bulletin* 9(3), 297–301. † (Theorem 1: every vertex of a strong tournament lies on cycles of every length.)
- Myerson, R. B. and Weber, R. J. (1993). A theory of voting equilibria. *American Political Science Review* 87, 102–114. †
- Robinson, J. (1951). An iterative method of solving a game. *Annals of Mathematics* 54, 296–301. †
