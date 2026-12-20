# A tight form without a rational diagonal

*Working note on open problem 1 of* Walls and Strategy *(rational diagonal on tight forms). It gives a tight, non-dictatorial two-player game form with three outcomes in which, under every pair of strict preferences, both players have a strict Nash strategy. So the answer to the two-player question with strict preferences is no. The note gives the example, a proof that can be checked by hand, and how it was found. For three outcomes it then gives the complete picture (Section 5): a form without a rational diagonal needs an outcome that both players can force, and with such an outcome there is an exact criterion. For every larger number of outcomes there are examples too, by one construction with a common veto (Section 5a). For four outcomes a common veto is again necessary, with a proof by hand, and for five by computation (Section 5b); from six on this is open. Section 6 turns to lotteries: in approval with a veto and a lottery on ties, approving what one prefers to the fallback is always a strict Nash strategy, for any number of players, as long as the fallback does not read declared ideals. Scripts: `scripts/strategy/rational_diagonal/tight_counterexample.py`, `three_outcomes_veto.py`, `veto_construction.py`, `no_veto_witnesses.py`, `sat_search.py`.*

## 1. The example

Rows are player 1's strategies r0, …, r5, columns player 2's strategies s0, …, s5, outcomes a, b, c:

```
      s0 s1 s2 s3 s4 s5
r0    c  c  c  c  c  c
r1    c  b  a  b  a  a
r2    c  b  c  b  b  b
r3    c  b  a  c  c  a
r4    c  c  a  a  a  a
r5    c  b  a  b  c  b
```

**Theorem.** This form is tight and not dictatorial, and all three outcomes occur. Under every pair of strict preferences (P for player 1, Q for player 2), each player has a strict Nash strategy. So neither player admits a rational diagonal.

Recall the condition (*Walls and Strategy*, Section 3). At fixed P and Q, a strategy of player i is a *strict Nash strategy* if it is a best reply to every best reply of the opponent. A rational diagonal for i exists exactly when i has no strict Nash strategy. In the words of *The rational diagonal on totally tight game forms*: a strategy is a strict Nash strategy exactly when it is not refuted. Take y, the opponent's favourite outcome in the strategy's line. The strategy is refuted when some cell of the line holding y lies in a crossing line that contains an outcome i prefers to y. *(The equivalence of a rational diagonal with the absence of a strict Nash strategy, and the transpose that turns player 2's side into player 1's, are checked in Lean, `lean/Strategy/TwoPlayer.lean` (`not_rd1_iff`, `not_rd2_iff`, `rd2_iff`); refutation through the pair (y, M) is `refuted_iff` in `lean/Strategy/SummaryAutomaton.lean`.)*

## 2. Proof

**Tightness.** A form with a constant row c and a constant column c is tight. Take a set S of outcomes. If S contains c, the row player forces S with the constant row. If not, the complement contains c, and the column player forces it with the constant column.

**Not dictatorial.** The constant lines are r0 and s0, both with outcome c. Neither player forces a or b.

**Strict Nash strategies of player 1.** Write P as a word, best first; "Q top x" means that x is player 2's favourite. Two facts are used throughout:
- A row whose favourite y is P's top is never refuted: nothing is better than y.
- Column s0 is constant c. So a c-cell in s0 never refutes.

| P | Q | strategy | reason |
|---|---|---|---|
| c on top | any | r0 | constant c, which is P's top |
| acb | any | r4 | r4 holds only a and c, and its c-cells lie in s0 and s1, which hold no a |
| bca | any | r2 | r2 holds only b and c, and its c-cells lie in s0 and s2, which hold no b |
| abc or bac | top c | r1 | r1's only c is in s0 |
| abc or bac | top equal to P's top | r1 | r1 holds a and b, so the favourite is P's top |
| abc | bac | r4 | r4 holds a and no b, so the favourite is a, P's top |
| abc | bca | r3 | the favourite is b; r3's only b is in s1, which holds no a |
| bac | abc | r2 | r2 holds b and no a, so the favourite is b, P's top |
| bac | acb | r5 | the favourite is a; r5's only a is in s2, which holds no b |

Each row of the table follows by reading one row and at most two columns. In the rows for acb and bca, the favourite is P's top or c, and a c-cell is refuted only by a better outcome in its column, which here would have to be P's top. The rows cover all 36 pairs: every P has c on top, in the middle or at the bottom. With c at the bottom, Q has c on top, or P's top on top, or else Q's top is P's second outcome and Q is one of the two orders listed.

**Strict Nash strategies of player 2.** The form is isomorphic to its transpose. Reorder the rows as r0, r2, r4, r5, r3, r1 and the columns as s0, s5, s1, s4, s2, s3: the result is the transpose. So player 2's situation is player 1's. Explicitly, the table for player 2 (columns now play the role of rows) reads: c on top, s0; acb, s2; bca, s1; c at the bottom and Q top c or top equal to P's top, s5; abc against bac, s2; abc against bca, s4; bac against abc, s1; bac against acb, s3. ∎

The script checks the table for both players against the matrix, checks tightness directly (every one of the 36 pairs of strict preferences has a pure equilibrium) and checks the isomorphism. The repository's brute-force test, `diag2.works_brute`, independently finds no rational diagonal. The theorem is also checked in Lean (`lean/Strategy/TightCounterexample.lean`): tightness through the common veto, non-dictatorship, and for both players a strict Nash strategy under every pair of strict preferences, reduced to the 36 pairs of rankings.

## 3. How small it is

- Deleting any row or column destroys the property (computed).
- Earlier searches found no counterexample among all tight forms up to 4 × 4 and 3 × 5 with three outcomes (`scan.py`), and none in about 430,000 random tight forms up to 5 × 5 (the script for the random forms is not kept).
- Forms with a c-border, as here, are tight whatever the inside. An exhaustive scan of the inner forms found no example with an inner part of size 4 × 4, 4 × 5, 3 × 5, 3 × 6, 2 × 7 or 2 × 8 (computed; `border_scan.cpp`; 4 × 5 alone has about 3.5 billion inner forms). The property is symmetric under transposing, so 5 × 4 and the other transposed sizes are covered too. In particular, no square form with a c-border smaller than 6 × 6 is an example.

By Theorem A of Section 5 an example with three outcomes has a common veto, so after reordering it has a c-border. And none has fewer than six strategies for either player, whatever the number of the other's:

**Lemma (subforms).** Let a form have no rational diagonal, and keep all of player 1's strategies. Keep, for player 2, one strict Nash strategy for each pair of orders, and for each row and each outcome it holds one column where it holds it. On the subform neither player has a rational diagonal.

*Proof.* Whether a line is refuted depends on the outcomes it holds, on its cells with the opponent's favourite, and on the outcomes the crossing lines through those cells hold. The rows hold the same outcomes as before, and the kept columns are unchanged. So the kept columns of player 2 are not refuted. A row that was not refuted has the same favourite, fewer cells with it, and unchanged columns through them. ∎

With five rows and three outcomes this leaves at most 36 + 15 columns, and no form of 5 × 51 with a c-border on which all three outcomes occur is an example (computed with a SAT solver, `sat_search.py`; a form with fewer lines is padded by repeating lines). So with three outcomes every example has at least six strategies for each player, and 6 × 6 is the smallest size. *(The lemma is proved, and checked in Lean by best replies, `lean/Strategy/Subforms.lean`; the rest is computed.)*

## 4. How it was found

For three outcomes, the working conditions of both kinds of opponent order depend on 24 yes-or-no properties of each player: forcing, leaving and reaching (Section 7 of *The rational diagonal on totally tight game forms*). On totally tight forms a short list of implications between these properties proves the theorem. The same search was run on tight forms: about 300,000 non-dictatorial tight forms (all forms up to 3 × 4 and 4 × 3, and 2 × 5 and 5 × 2, and random ones from 3 × 3 to 7 × 7) gave 12,256 joint values of the 48 properties. After 66 implications the search reached an assignment that no implication of up to four properties, valid on all collected forms, excludes. In it both players force c, and neither forces anything else. A local search over forms with a constant row and column c then realised the assignment as a 7 × 7 form, and deleting lines gave the 6 × 6 form above. The assignment only says that no configuration of the two kinds works; the direct check showed that no pair of strict preferences works at all.

## 5. Three outcomes: the complete picture

A constant row and a constant column meet in a cell. So if both players force single outcomes, they force the same one, and only that one. Call it a *common veto* c. A form with a common veto has a constant row c and a constant column c, so it is tight (Section 2), and every line contains c.

The words of Section 7 of *The rational diagonal on totally tight game forms* are used: a row *reaches* t from m if some m-cell of the row lies in a column holding t; it *leaves* w if some w-cell lies in a column holding another outcome; it is *inside* a set if all its cells lie in the set. The same words apply to columns. Fact (F1) of that note holds for every form: if the opponent does not force w, every row holding w leaves w.

**Theorem A (no common veto).** Let a two-player form with three outcomes be non-dictatorial, with no outcome forced by both players. Then some player works with Q the reverse of P or its rotation.

*Proof.* Some player o forces no single outcome, since otherwise there would be a common veto. Let i be the other player, and let t be an outcome i does not force; i is not a dictator. Let u and v be the other two outcomes.

By (F1), every row holding any outcome leaves it, since o forces nothing. So the configuration (i, (t, m, w), reverse) works exactly when every row inside {t, m} holding m reaches t from m. Suppose this fails both for m = u and for m = v: there are rows r_u inside {t, u} and r_v inside {t, v}, holding u and v, whose u-cells and v-cells lie in columns without t.

*Step 1.* Every column holding t reaches u from t. Otherwise take such a column c, all of whose t-cells lie in rows without u. The cell (r_u, c) lies in {t, u}. If it is u, it is a u-cell of r_u in a column holding t. If it is t, it is a t-cell of c in a row holding u. Both are excluded.

*Step 2.* Every column inside {u, v} holding v leaves v. Otherwise take such a column c′, each of whose v-cells lies in a row holding only v. The cell (r_v, c′) lies in {t, v} ∩ {u, v}, so it is v. So r_v holds only v, and its v-cells lie in every column. Then no column holds t, and t does not occur.

Now consider (o, (u, t, v), rotation), with i's order (t, v, u). By the working conditions of that note, read for columns, it works exactly when o does not force u, every column holding t reaches u from t, and every column inside {u, v} holding v leaves v. These are the hypothesis, Step 1 and Step 2. ∎

The proof uses neither tightness nor recombination. On a form without a common veto, the three configurations (i, (t, u, v), reverse), (i, (t, v, u), reverse) and (o, (u, t, v), rotation) always contain a working one. *(Checked in Lean, `lean/Strategy/ThreeOutcomes.lean`, `thmA`, with all three outcomes occurring. `thmA_kind` has the kind of the opponent's order in the conclusion; which of the three configurations works is in the proof.)*

**Theorem B (common veto).** Let a non-dictatorial form with three outcomes have a common veto c, and let a, b be the other outcomes. Read player i's strategies as rows. Call a row a *wall row* if all its c-cells lie in columns that are constant c. Then i has no rational diagonal exactly when all of the following hold, for (x, y) = (a, b) and (b, a):
- (W) there is a wall row;
- (A_x) some row inside {x, c} has its c-cells in columns without x;
- (E_xy) some row holding y has its y-cells in columns without x, or some wall row does not hold y.

*Proof.* Every row and every column holds c. A row whose favourite, for the opponent, is i's top is never refuted. Go through i's orders P.
- *c on top.* The constant row c is never refuted.
- *P = (x, c, y).* A row as in (A_x) has favourite x or c, and its c-cells lie in columns without x, the only better outcome. So it is never refuted. If (A_x) fails, i works under Q = (y, c, x). Rows holding y have favourite y, which is i's worst, and every column holds c. The other rows lie inside {x, c} and have favourite c, and each has a c-cell in a column holding x.
- *P = (x, y, c), Q with c on top.* Every row has favourite c. A wall row is not refuted. Without a wall row, every row has a c-cell in a column holding x or y, and i works.
- *P = (x, y, c), Q with x on top.* A row holding x has favourite x and is not refuted. Such a row exists, since x occurs.
- *P = (x, y, c), Q = (y, x, c).* A row as in (A_x) holds x and not y, so its favourite is x: not refuted.
- *P = (x, y, c), Q = (y, c, x).* Rows holding y have favourite y and are refuted exactly when some y-cell lies in a column holding x. Rows without y have favourite c and are refuted exactly when they are not wall rows. So i has a strict Nash strategy exactly when (E_xy) holds. ∎ *(Checked in Lean, `lean/Strategy/ThreeOutcomes.lean`, `thmB`, for player 1 and with a and b occurring; player 2 by the transpose.)*

So a form with three outcomes has no rational diagonal exactly when it has a common veto and both players satisfy (W), (A_a), (A_b), (E_ab) and (E_ba). *(Checked in Lean: `veto_of_no_diagonal` and `prop5`, for non-dictatorial forms on which all three outcomes occur.)* In the example, player 1's rows r0, r1, r4, r2, r3, r5 are the constant row, a wall row, the rows for (A_a) and (A_b), and the rows for (E_ab) and (E_ba).

*Checks.* The criterion agrees with the brute-force test on all forms with a c-border and an inner part of 3 × 3, 2 × 4 or 3 × 4 (1,095,920 player checks), and on 28,859 random forms with a common veto. Theorem A held on 20,314 random forms without one.

*Why small forms do not suffice.* One row can serve several conditions for player 1: a row holding a except for c in the constant-c columns is a wall row and satisfies (A_a) and (E_ab). But then every column that is not constant c holds a, so no column is inside {b, c}, and player 2 fails (A_b). The conditions of the two players pull against each other. *(Reading; the exact minimum is not known.)*

**How Theorem A was found.** The implication search of Section 4 was rerun with the extra hypothesis that no outcome is forced by both players. It ended after 97 implications; up to renaming outcomes and swapping players, six of them suffice, and each has a short proof. For each pattern of forcing, a search for the fewest configurations of which one must work returned the three configurations of the proof.

## 5a. Any number of outcomes: demands and one concession

Examples exist for every number of outcomes, and one construction gives them all.

**The form.** Let X be a set of at least two outcomes, in some fixed order, and c one further outcome. A strategy is a pair (Z, y): a set Z ⊆ X of *demands*, and one *concession* y in X outside Z, or y = c for no concession. The outcomes *acceptable* to the player are those of Z, and y if y is in X. Both players have the same strategies. For (Z, y) against (Z′, y′):
- if the players share a demand, the outcome is the first shared demand;
- otherwise, if exactly one outcome is acceptable to both, it is the outcome;
- otherwise the outcome is c.

In the second case the outcome is a concession of at least one player. Two outcomes can be acceptable to both without a shared demand only if each player concedes what the other demands, and then the outcome is c. The form is symmetric: exchanging the players transposes it.

**Theorem C.** This form has a common veto c, so it is tight; nobody forces any other outcome, and all outcomes occur. Under every pair of strict preferences P (the player's own) and Q (the opponent's), the following strategy is a strict Nash strategy: let y be the outcome the opponent likes best among c and the outcomes the player prefers to c; demand everything the player prefers to y, and concede y. So neither player admits a rational diagonal, for any number of outcomes from three on.

*Proof.* Read the player's strategies as rows, and write A′ for the set acceptable to the column.

*The veto.* The strategy with no demand and no concession accepts nothing, so its line is constant c. Every line therefore holds c, and no line is constant with another outcome.

*(a) A row (Z, y) holds only outcomes of Z, and y, and c.* A shared demand lies in Z. An outcome acceptable to both is acceptable to the row.

*(b) If a cell of the row (Z, y) holds y, the column accepts no demand of the row: A′ ∩ Z is empty.* Let y be in X. Since y is not a demand of the row, the cell comes from the second case: no demand is shared, and y is the only outcome acceptable to both. An outcome of A′ ∩ Z would be a second one. Let y = c. Then the row accepts only its demands, the cell comes from the third case, and no demand is shared. So at most one outcome is acceptable to both, namely the column's concession if the row demands it; since the cell is c, there is none.

*(c) The row (Z, y) holds y.* For y = c this is the veto. For y in X take the column that demands y alone: no demand is shared, and y is the only outcome acceptable to both.

*The strategy.* Let U be the set of outcomes the player prefers to c, let y be the opponent's favourite in U ∪ {c}, and Z the set of outcomes the player prefers to y. If y = c, then Z = U. If y is in U, then Z lies in U. In both cases the opponent likes y better than every outcome of Z and at least as well as c. By (a) and (c), y is the opponent's favourite in the row. By (b), a column through a y-cell of the row accepts nothing the player prefers to y, and what a column holds besides c it accepts, by (a) read for columns. The player likes y at least as well as c. So no y-cell lies in a column holding an outcome the player prefers to y: the row is not refuted. ∎

*(Proved. Checked by computation: for three and four outcomes the brute-force test finds no rational diagonal, and for three, four and five outcomes the strategy of the theorem is a strict Nash strategy under every pair of orders; `veto_construction.py`. Checked in Lean for any finite ordered X, with the veto, steps (a) to (c) and the strategy for both players, `lean/Strategy/DemandsConcession.lean`; only the opponent's order needs to be strict.)*

**Size.** The strategy that only concedes y has the same line as the one that only demands y. Without these duplicates there are (m + 2)·2^(m−1) − m strategies for m = |X|: 6, 17 and 44 for three, four and five outcomes. For three and four outcomes no line of the reduced form can be deleted (computed). For three outcomes it is a second 6 × 6 example, symmetric and not isomorphic to the one of Section 1:

```
           -   a   b   a/b b/a ab
no demand  c   c   c   c   c   c
a          c   a   c   a   a   a
b          c   c   b   b   b   b
a, then b  c   a   b   a   c   a
b, then a  c   a   b   c   b   b
a and b    c   a   b   a   b   a
```

(Rows and columns in the same order; "a, then b" demands a and concedes b.) For four outcomes the reduced form is 17 × 17, and no form with a common veto and at most twelve strategies for each player is an example (computed with a SAT solver, `sat_search.py`). Earlier local searches, which found nothing, had looked at 7 × 7 forms (`local_search.cpp`).

*Reading.* The veto form of Section 1 was found by search and its six rows answer the opponent's orders one by one. Here the same thing is a procedure: say what you insist on and what you would settle for. A shared demand is met; failing that, a settlement both accept is adopted if it is the only one; failing that, the fallback. The strategy of the theorem is not sincere in general. Its concession is the opponent's favourite among what the player prefers to the fallback, so it uses the opponent's order, and it is a best reply to every best reply only because that order is known. Compare approval with a veto (Section 6): with a lottery on ties the sincere set does the same work and needs no knowledge of the opponent. *(Interpretation.)*

**Ultimatums.** The strategy of Theorem C is not the only strict Nash strategy. Let t be a player's favourite outcome, and suppose the opponent prefers t to c. Then "t or nothing", conceding t and demanding nothing, is a strict Nash strategy too: its line shows only t and c, the opponent's favourite there is t, and where it shows t the player has nothing better. It is the strategy that Theorem C names for the order in which c comes second, straight after t. So in this form a threat is the safe strategy of an exaggerated order, and it is safe as long as the opponent finds c worse than giving in. If both players use it, the outcome is c. If the opponent prefers c to t, and the player prefers some outcome other than t to c as well, the ultimatum is refuted and the conceding strategy of Theorem C remains: an opponent who demands only such an outcome x gets c from the ultimatum, where the player could have had x. If t is the only outcome the player prefers to c, nothing is lost by the ultimatum and it stays a strict Nash strategy. *(Proved; checked in Lean, `lean/Strategy/DemandsConcession.lean`: `ultimatum_strict`, `thmStrat_top`, `ultimatum_clash`, `ultimatum_refuted_iff`. For three outcomes the strict Nash strategies were listed by computation.)* The fallback of a consensus procedure with a random ballot differs in this respect: there each participant controls a 1/n share of it (*CORE and the Formal Results*, Section 3h).

## 5b. Four and five outcomes: a common veto is necessary

Theorem A extends to four outcomes, with a proof of the same kind, and to five by computation. A configuration is written as in Section 5: a player, its order, and how the opponent's order is obtained from it, by *reverse* or by *rotation* (the top moved to the bottom).

**Theorem A′ (four outcomes, no common veto).** Let a two-player form have four outcomes t, u, v, w, all occurring. Let o be a player who forces no outcome, i the other player, and t an outcome i does not force. Then one of these seven configurations works:
- i with (t, v, u, w) or with (t, w, u, v), against the reverse;
- o with (u, w, v, t), against the reverse;
- o with (u, v, t, w), (u, w, t, v), (v, t, w, u) or (w, t, v, u), against the rotation.

So a non-dictatorial form with four outcomes and no common veto admits a rational diagonal: without a common veto some player forces nothing, and the other, not a dictator, leaves some outcome unforced.

*Proof.* Read i's strategies as rows. A line is not refuted exactly when, with y the opponent's favourite outcome in it, every y-cell lies in a crossing line that holds nothing the player prefers to y. Two facts are used throughout: no column is constant, and no row is constant t. Suppose none of the seven works, and take a line that is not refuted for each: rows r1, r2 for i's two configurations, a column s5 for o's reverse, and columns s3, s4, s6, s7 for o's four rotations, in the order listed.

*The rows.* Against the reverse, the opponent's favourite in a row is the outcome of the row that i likes least. For r1, with i's order (t, v, u, w), it is not w, since the columns through its w-cells would be constant w, and it is not t. So either
- (1a) r1 lies inside {t, v, u}, holds u, and its u-cells lie in columns inside {u, w}; or
- (1b) r1 lies inside {t, v}, holds v, and its v-cells lie in columns without t.

For r2 the same holds with v and w exchanged: (2a) r2 lies inside {t, w, u}, holds u, and its u-cells lie in columns inside {u, v}; or (2b) r2 lies inside {t, w}, holds w, and its w-cells lie in columns without t. In (1b) the row also holds t: otherwise it is constant v, every column is without t, and t does not occur. Likewise in (2b). In (1a) and (2a) the row is not constant u, for the same reason.

*The columns.* For s5, with o's order (u, w, v, t) against the reverse, the favourite is the outcome of the column that o likes least. It is not t, since the rows through its t-cells would be constant t; so s5 is without t. Either (5v) s5 holds v, and its v-cells lie in rows inside {v, t}; or (5w) s5 lies inside {u, w}, holds both, and its w-cells lie in rows without u.

Against the rotation, the favourite is the outcome of the column that o likes best apart from o's top, and the rows through its cells must hold nothing o likes better. For s3, with o's order (u, v, t, w): (3v) s3 holds v, and its v-cells lie in rows without u; or (3t) s3 lies inside {t, w, u}, holds t, and its t-cells lie in rows inside {t, w}; or (3w) s3 lies inside {w, u}, and its w-cells lie in rows that are constant w. For s4 the same with v and w exchanged: (4w), (4t), (4v). For s6, with o's order (v, t, w, u): (6t) s6 holds t, and its t-cells lie in rows without v; or (6w) s6 lies inside {w, u, v}, holds w, and its w-cells lie in rows inside {w, u}; or (6u) s6 lies inside {u, v}, and its u-cells lie in rows that are constant u. For s7 the same with v and w exchanged: (7t), (7v), (7u).

Each step below looks at the cell where a row and a column meet. Its outcome lies in both lines; if it is the favourite of one of them, the other line is restricted as listed.

*Step 1: (1b) and (2b) exclude each other.* Let (1b) hold, and look at r1 and s7. In (7u) the two lines have no outcome in common. In (7v) the cell is v, a v-cell of s7, so r1 lies inside {v, u}; but r1 holds t. So (7t) holds. Let (2b) hold, and look at r2 and s7 in (7t). If the cell is t, r2 is without w; if it is w, s7 is without t. Both are false, so (7t) fails.

*Step 2: (1b) excludes (2a).* Let (1b) hold. Look at r1 and s6: in (6t), a cell t would make r1 without v, and a cell v would make s6 without t. So s6 is in (6w) or (6u). Look at r1 and s4: in (4v) the cell is v, and r1 would be constant v. So s4 is in (4w) or (4t). Now let (2a) hold. In (6u) the cell of r2 and s6 is u, and r2 would be constant u. So (6w) holds; the cell of r2 and s6 is w or u; if u, s6 lies inside {u, v}, but it holds w. So the cell is w, and r2 lies inside {w, u} and holds both. Look at r2 and s4. In (4w): a cell w would make r2 without u, and a cell u would put s4 inside {u, v}, though it holds w. In (4t) the cell is u, which puts s4 inside {u, v}, though it holds t. So (1b) fails altogether, by Steps 1 and 2.

*Step 3: (1a) fails.* Let (1a) hold. Look at r1 and s5, which is without t. A cell v would be a v-cell of s5 in (5v), and r1 would lie inside {v, t}; but r1 holds u. So the cell is u, s5 lies inside {u, w}, and (5w) holds. Then (2a) fails: the cell of r2 and s5 would be w, making r2 without u, or u, making s5 constant u. So (2b) holds. By Step 1, s7 is not in (7t). In (7u) the cell of r1 and s7 is u, and r1 would be constant u. So (7v) holds; a cell u would put s7 inside {u, w}, though it holds v; so the cell is v, and r1 lies inside {v, u} and holds both. Look at r2 and s3: in (3w) the cell is w and r2 would be constant w. Look at r1 and s3. In (3v): a cell v would make r1 without u, and a cell u would put s3 inside {u, w}, though it holds v. In (3t): the cell is u, which puts s3 inside {u, w}, though it holds t. So no case remains. ∎

*(Proved by hand. The seven configurations were found by a computer search, which also confirms the statement independently and shows that none of the seven can be left out; see below. Checked in Lean along the proof above, for strategy sets of any size and with only t required to occur, `lean/Strategy/FourOutcomes.lean` (`core`, `thmA'`, and the corollary below as `veto_of_no_diagonal`).)*

**A check that does not depend on the size.** Suppose that on some form, with o forcing nothing and i not forcing t, no configuration of a given list works. Choose for each a line that is not refuted, a *witness*. Keep the witness rows; for each witness column a row where it shows the opponent's favourite and a row where it shows another outcome; and a row for each outcome. Keep the columns in the same way, with, for each witness row, a column where it does not show t. On this subform every witness is still not refuted, by the argument of the lemma in Section 3: the opponent's favourite in it is unchanged, it has fewer cells with it, and the crossing lines hold fewer outcomes. No witness column is constant, and no witness row is constant t. The subform has a number of lines bounded by the length of the list. So if no form of that size has such witnesses, which is a finite question, some configuration of the list works on every form. *(Proved; checked in Lean, `lean/Strategy/WitnessForms.lean`: for lists with p configurations of i, the row player, and q of o, and m outcomes, at most p + 2q + m rows and q + 2p + m columns are kept, `restrict`, `check`. The finite question is left to the solver.)*

For the seven configurations of Theorem A′ a SAT solver finds no such form, and it finds one as soon as any of the seven is left out. For five outcomes it finds none for the list "i with t on top against the reverse, and o with any order against the reverse or against the rotation", 264 configurations. *(Computed, `no_veto_witnesses.py`; seconds.)*

**Corollary.** With four outcomes (proved) and with five (computed), a non-dictatorial form that admits no rational diagonal has a common veto. Together with Theorem C: for three, four and five outcomes, a common veto is necessary for the absence of a rational diagonal, and for every number of outcomes it can suffice.

## 6. Lotteries on ties: approval with a veto

A common veto is the shape of a consensus procedure with a fallback: either participant can refuse everything and so impose the fallback. The simplest such procedure shows what a lottery adds.

**The procedure.** There is a finite set of proposals and a fallback F, which may itself be a lottery. Each of n ≥ 2 players approves a set of proposals; the empty set is a veto. If all the sets meet in I, the outcome is a lottery λ_I over I that gives every member of I positive probability. If they have no common member, the outcome is F. The fallback is a common veto; with two players the form is therefore tight.

With more than two players, a rational diagonal for i asks, for every strategy b of i, for a profile of the others that is an equilibrium among them given b and leaves b not a best reply (*Walls and Strategy*, Section 3). Player i has none exactly when some strategy b is a best reply to every such profile; call b a strict Nash strategy in that case too.

**Proposition (sincere approval is safe).** Let all players have expected utilities, generic in the sense that each player's utilities of F and of the proposals are all different. Then approving exactly the proposals one prefers to F is a strict Nash strategy. So no player has a rational diagonal.

*Proof.* Let A be player i's sincere set. Take a profile of the others' sets that is an equilibrium among them given A, and let K be the intersection of their sets.
- *K meets A in at most one proposal.* Otherwise let k be another player and z k's favourite in K ∩ A. By approving only z, player k gets z instead of a lottery with full support on at least two proposals, which k values strictly less. So the profile was not an equilibrium.
- *If K ∩ A = {y}*, i gets y. Every other proposal in K lies outside A, so i likes it less than F, and F less than y. Whatever i approves, it gets F or a lottery over K, worth at most y.
- *If K ∩ A is empty*, i gets F. Every proposal in K lies outside A, so every lottery over K is worse for i than F. ∎ *(Checked in Lean, `lean/Strategy/ApprovalVeto.lean`, `sincere_strictNash`: it needs only the other players' utilities injective on the proposals.)*

The lottery on ties is what the proof uses. Two comparisons show that it is needed:
- *Ties broken deterministically.* With two proposals a, b and ties going to a, each player still works under one pair of strict orders; with ties going to F, under four. With random utilities and two to four proposals and ties broken by a fixed order, between 3 and 8 percent of the players have a rational diagonal.
- *The coin as a fourth outcome with arbitrary orders.* With two proposals, ties settled by a fair coin, and all strict orders on a, b, F and the coin, each player works under 36 pairs of orders. All of them rank the coin outside the interval between a and b, which no expected utility does. Among the orders an expected utility allows, none works.

*(Proved; the comparisons computed, `approval_veto.py`. With random generic utilities, for two players with two to four proposals and for three and four players with two or three proposals, no player had a rational diagonal and sincere approval was a strict Nash strategy in every case. With deterministic ties, rational diagonals occurred for three and four players too.)*

*A fallback that reads declared ideals.* The proof needs F to be fixed. In the CORE proposal the fallback is the random ballot over the participants' ideals. If each of two players also declares an ideal, used only when the approved sets do not meet, the rational diagonal returns: with three proposals and random utilities, 68 of 2,000 players have one; with two proposals, none. The mechanism is again a tie. When the sets meet, the opponent's declared ideal costs the opponent nothing, so every declaration is a best reply, and the opponent can choose one that makes i's veto worth more than the agreement i accepted. In the example found, player i values y, x and z at 0.92, 0.71 and 0.40, and the opponent prefers z to x to y; when i accepts x, the opponent accepts x and declares x, and then i's veto would give the even lottery over x and y, which i prefers to x. With the fallback fixed in advance by the true ideals, it is a fixed lottery and the proposition applies. *(Computed; the reading of the mechanism is checked on the example.)*

*Stages with a random exclusion.* In the call structure of CORE, a group that does not agree loses a member drawn at random, and the process goes on at the smaller group. If each group voted by approval with a veto, the fallback at a group would be the lottery over what the smaller groups do. For two members this is fixed: the remaining member enacts their ideal, so the fallback is the even lottery over the two ideals, and the proposition applies. For three or more members the fallback is a lottery over what the smaller groups do, and that is itself strategic. Approval with a veto has many equilibria, even in undominated strategies: two members who both prefer x and y to the fallback can coordinate on approving only x, or only y. So the preferences alone do not fix the fallback, and a member who wants to approve what is worth more than it must first predict how the smaller groups will play. This is the anticipation of Lemma 2 again, one stage down. Whether it yields a rational diagonal at the larger group is open. *(The case of two members is proved; the multiplicity of equilibria is elementary.)*

Sincere approval is not dominant: if the opponent approves two proposals that i likes, i does better by approving only the better one. So with arbitrary opponents Lemma 2 of *Walls and Strategy* still applies, and the barrier of Theorem 3 remains. What the lottery removes is the rational diagonal: against an opponent who plays some best reply, the sincere set is always right, and it needs only i's own utilities and the fallback.

*Reading.* In the 6 × 6 form the strict Nash strategies are combinatorial and depend on the order P; in approval with a veto there is one strategy, the same rule for every utility. The sequential call game of *CORE and the Formal Results* (Section 3g) arrives at the same rule: there accepting exactly the proposals worth at least the call is weakly dominant, by sequential rationality. In the simultaneous procedure the lottery on ties does the work of the visible turns. *(Interpretation.)*

## 7. Where it sits

- *Totally tight forms* and *games of perfect information* always admit a rational diagonal, by the reduction and the exact searches of *The rational diagonal on totally tight game forms*. The example is neither. Its 2 × 2 subform on rows r2, r3 and columns s2, s3 is (c, b | a, c), which has no constant line, so it is not totally tight. It also fails the recombination property (R) of that note, which every game tree has. The form of Section 5a is neither as well: it fails (R) for three, four and five outcomes (computed), already at the cells where a player who concedes a meets one who demands b and concedes a, and the reverse.
- What fails is the step (F3) of the three-outcome proof, for the pair a, b: some row holding b reaches no a from b, and some column holding a reaches no b from a. On totally tight forms and on game trees this cannot happen.
- The structure is a common veto: each player can impose c, and nobody can impose a or b. With three outcomes this is necessary (Section 5); with more outcomes it is sufficient in the same way (Section 5a), and necessary at least for four and five (Section 5b). Every strategy then contains c, so the opponent can always fall back on c, and the constant c lines make that fallback safe against any refutation. With c at the top of P, i keeps the constant c line; with c in the middle, i has a line that holds only its top and c, whose c-cells lie in columns without its top; with c at the bottom, the remaining lines answer the four possible opponent orders one by one. *(Interpretation.)*
- For the dichotomy of *Walls and Strategy* (Theorem 3) nothing changes: it uses arbitrary opponent programs. What changes is the strengthening to rational opponents. On this form, whatever the strict preferences, each player has a strategy that is right against every rational opponent: a best reply to every best reply.

## 8. Open

- Whether tight forms with property (R) always admit a rational diagonal. The chain of four configurations fails on some of them with four outcomes, but no form with (R) without a rational diagonal is known.
- With three outcomes, Section 5 settles the question, and 6 × 6 is the smallest size (Section 3). With four or more outcomes there are examples with a common veto (Section 5a), and with four and five outcomes a form without a rational diagonal needs one (Section 5b). Open: whether it needs one from six outcomes on, that is, whether Theorem A extends to every number of outcomes.
- The smallest example with four outcomes: between 13 and 17 strategies for the player with more.
- More players: the question for three or more players is untouched, except for approval with a veto, where Section 6 covers any number of players.
- Which consensus procedures with a random fallback admit a rational diagonal. Approval with a veto has none when the fallback is fixed; with a random ballot over declared ideals it has some. In between lie fallbacks from ideals declared before the votes, or call games with simultaneous votes.

## Scripts

In `scripts/strategy/rational_diagonal/`:
- `tight_counterexample.py`: the checks of Section 2 and the deletion check of Section 3; plain Python, no arguments;
- `border_scan.cpp`: all inner forms of a given size inside a c-border, tested for a rational diagonal; `./border_scan n m [from to]` (4 × 5 takes about an hour on one core);
- `three_outcomes_veto.py`: Theorems A and B of Section 5 against the brute-force test, on random forms and on all small forms with a c-border;
- `approval_veto.py`: approval with a veto, Section 6; the ordinal comparisons, random expected utilities for two to four players, and the fallback from declared ideals;
- `veto_construction.py`: the form of Section 5a for three, four and (with the argument `4`) five outcomes; the strategy of Theorem C under every pair of orders, the brute-force test, and that no line can be deleted;
- `no_veto_witnesses.py`: the check of Section 5b that does not depend on the size, for Theorem A′ and for five outcomes; needs the Python package `python-sat`;
- `sat_search.py`: forms without a rational diagonal as a satisfiability problem, with a common veto or without one; needs `python-sat`; the sizes of Sections 3 and 5a;
- `local_search.cpp`: local search for tight forms without a rational diagonal, with any number of outcomes and optional constraints; `./local_search n m seed restarts flags k`.
