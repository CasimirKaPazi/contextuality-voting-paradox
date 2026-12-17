# Rational diagonal: searches and tests

Scripts behind the open problem on tight game forms in *Walls and Strategy*
(Proposition 5 and open problem 1). Plain Python 3, no dependencies. Run from
this folder, since the scripts import `diag2.py` and `recipes_core.py`.

Convention: a two-player game form is a tuple of outcomes in row-major order,
rows for player 1, columns for player 2. Preferences are strict rankings.

## Core

- `diag2.py` — the fast test. For a player i and a ranking P, call a cell
  *refuted* if another strategy of i does better against that column. An
  opponent ranking Q exists iff an order can be built greedily so that in every
  row the opponent's favourite outcome sits in a refuted cell. Also
  `works_brute` (all P and Q) and `dictator`.
- `recipes_core.py` — `works_PQ(R, P, Q)`: does a fixed pair (P, Q) give a
  rational diagonal for the player whose strategies are the rows of `R`.
- `check33.py` — validates the fast test against brute force on 3 × 3 forms.
- `diagn.py` — brute force for any number of players (the opponents' replies
  must form an equilibrium among themselves). `python3 diagn.py 2x2x3 3`.

## Exhaustive scans

- `scan.py m1 m2 k` — all m1 × m2 forms with exactly k outcomes (first cell
  fixed to `a` to remove relabelling). Results so far: no failure for 3 × 3, 3 × 4,
  3 × 5, 4 × 4 with three outcomes, 3 × 3 and 3 × 4 with four.

## Recipes and tightness

- `revscan.py`, `recipe2.py` — whether Q = reverse(P), or P with its top moved
  to the bottom, suffices.
- `tight2.py` — restricts to tight forms and tests the shape
  "i ranks first an outcome x it cannot force, the opponent ranks x last".

## Totally tight forms

- `semirule.py`, `semirule2.py` — totally reducible forms as stopping games:
  lines with times and outcomes, cell = outcome of the earlier line. Attempts
  at a rule for the player.

## Structured and random families

Random tight forms up to 5 × 5 (about 430,000), two-player veto voting forms
and normal forms of random perfect-information game trees (8,568) were also
tried, without a failure; the scripts for these are not kept.

## A tight form without a rational diagonal

Note *A tight form without a rational diagonal*.

- `tight_counterexample.py` — the 6 × 6 form with three outcomes: tightness,
  non-dictatorship, the table of strict Nash strategies for every pair of strict
  preferences and both players, minimality under deleting lines, and the
  isomorphism with its transpose.
- `border_scan.cpp n m [from to]` — all n × m inner forms inside a c-row and a
  c-column (such forms are always tight), tested for a rational diagonal.
- `three_outcomes_veto.py [seed]` — three outcomes: without a common veto some
  player works (Theorem A); with one, the exact criterion (Theorem B); both
  against the brute-force test.
- `approval_veto.py` — approval with a veto: sincere approval is a strict Nash
  strategy when ties are settled by a lottery; comparisons with deterministic
  ties and with orders no expected utility allows.
- `veto_construction.py [4] [print]` — demands and one concession: a form with
  a common veto and no rational diagonal for any number of outcomes (Theorem C
  of the note). Checks the strategy of the theorem under every pair of orders,
  the brute-force test, and that no line can be deleted.
- `no_veto_witnesses.py [5]` — without a common veto some player has a
  rational diagonal, for four outcomes (the seven configurations of Theorem A′)
  and five: a satisfiability problem on a subform of bounded size, so the
  result holds for forms of any size.
- `sat_search.py n m k veto|noveto` — forms without a rational diagonal
  as a satisfiability problem; needs the package `python-sat`. With three
  outcomes 5 × 51 is unsatisfiable, so 6 × 6 is the smallest size; with four
  and a common veto 12 × 12 is unsatisfiable.
- `local_search.cpp n m seed restarts flags k` — local search for tight forms
  without a rational diagonal, with k outcomes.

## Survival of a working configuration (`absorption/`)

Towards a hand proof for totally tight forms (note *The rational diagonal on
totally tight game forms*, Sections 7 and 8). Run from `absorption/`; `sg.py` imports
`recipes_core.py` from the parent folder. `python3 collect.py k N` first, then
the analyses with the same `k N`. `tr_absorb.cpp` checks on all reachable
summaries that a line with a present outcome keeps a working configuration
exactly when the new form is valid. `base_rule.py` checks the two base cases
proved in the note. `positions.py` (stopping games) and `tr_positions.cpp` (all
reachable summaries) check the position lemma: some working configuration that
survives can be recognised by where the line's outcome sits in its orders.
The `k3_*.py` scripts belong to the hand proof for three outcomes: the
properties behind the working conditions, the search for the implications
used in the proof, and a check of the chain lemma (`k3_chain.py`). The chain
conjecture for more outcomes is checked by `chain_k.py` (random forms) and
`tr_chain.cpp` (all reachable summaries); `k4_chainsearch.py` found it.

The other scripts of `absorption/`:

- `absorb.py`, `absmode.py`, `abs_tops.py`, `births.py`, `repair.py`, `canon_family.py`
  — which working configurations survive when a line with a present outcome is
  added, through which player, whether new ones arise, and whether top sets,
  small moves or one order per top are enough to describe it.
- `chain_atoms.py`, `chain_pairs.py`, `chain_triples.py`, `chain_mergecheck.py`
  — the pieces of a proof of the chain conjecture: which of its four tests can
  fail together, and the merging of adjacent outcomes.
- `core_chain_starts.py`, `core_chain_cover.py` — starting summaries of the
  cores for the chain, with any number of outcomes that nobody forces, and the
  check that they cover every enumerated core.
- `k3_feat.py`, `k3_cegar.py`, `k3_schemas.py`, `k3_minimise.py` — three
  outcomes: the properties, the search for implications between them, their
  grouping under renaming, and a smallest set.

## Summaries of totally tight forms

- `tr_automaton.py` — the search over finite summaries for totally reducible
  forms with k outcomes; `tr_validate.py` checks it against the matrices, and
  `tr_random.py` tries random forms with many outcomes.
- `core_enum.py` — irreducible totally tight forms of a given size;
  `core_profiles.py` and `core_summ.py` give their row profiles and summaries.
- `core_struct.py`, `core_struct4.py` — summaries of the cores from their block
  structure, for three outcomes and with a fourth that nobody can force;
  `core_struct_check.py` and `core_struct_check4.py` check that they cover the
  enumerated cores.

## Games of perfect information (`perfect_information/`)

- `pi_trees.py`, `pi_more.py`, `tree_summary.py` — normal forms of random game
  trees: total tightness, the chain, a rational diagonal; summaries composed
  node by node.
- `recomb.py`, `recomb3.py` — the recombination property of game trees, and
  the chain on forms with it and without it.
- `tightforms.py`, `tight_pieces.py` — the chain and the proved pieces on random
  tight forms that are not totally tight.
