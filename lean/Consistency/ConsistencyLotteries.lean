/-
  The existence side of the thresholds of *Consistency as an Extension
  Problem* (`notes/consistency/consistency-as-extension.md`, Section 3c), for lotteries:
  up to eight voters there is a lottery rule that gives the Condorcet winner
  probability 1 and satisfies the conditions (J) and (E), for three
  alternatives and anonymous rules. With `ConsistencyCertificates.lot9` the
  threshold for lotteries with (J) is exactly nine voters.

  Encoding as in `ConsistencyCertificates.lean` and `ConsistencyExistence.lean`:
  a profile counts the voters holding each of the six rankings, and its class
  (`ConsistencyExistence.key`) is the numbers of voters ranking a above b, b
  above c and c above a, together with the size.

  * `L8`: the rule. Its probabilities are halves and depend only on the class:
    the Condorcet winner gets 1 where there is one, and otherwise the lottery
    is looked up in a table (`tab`) of 254 entries, indexed by the three
    margins and the size, one for each class of one to eight voters without
    a Condorcet winner. The table was found by search; here it is
    only data. For the lookups it is packed into one number (`tbl`), and
    `tbl_eq` checks that the two agree.
  * `lot8`, `cond8`: a lottery on every electorate of up to eight voters,
    with probability 1 for the Condorcet winner.
  * `cons8`: the join inequality (J), L(p + q)(a) ≥ L(p)(a) + L(q)(a) − 1,
    for non-empty p and q with up to eight voters together.
  * `part8`: condition (E), participation as stochastic dominance
    (`PartLot`): when a voter with ranking v joins a non-empty electorate of
    at most seven, the probability of each set of v's first j candidates
    does not decrease.
  * `threshold_lot`: such a rule exists up to eight voters, and none with
    (J) up to nine.

  The checks. The rule depends only on the class, so the kernel checks run
  over classes, not profiles (1365 classes up to eight voters). For (J) only
  pairs whose first part has no Condorcet winner are checked; the other
  cases are argued in `join_nat`: if both parts have the Condorcet winner a,
  so does the join, and if a part has a Condorcet winner other than a, it
  gives a nothing and the inequality is trivial. Each check is split by the
  sizes of the electorates (`checkJn`, `checkEn`), one kernel check each, so
  that none needs much memory.

  Not here: that the families at eight voters extend to empirical models, so
  that the draws of two joins agree on the profiles they share (Section 3d).
  That is in `ConsistencyModels.lean`, for the joins and with another rule.
-/

module

public import Mathlib
public import Consistency.ConsistencyExistence

@[expose] public section

namespace ConsistencyLotteries

open ConsistencyCertificates
open ConsistencyExistence (key key_add pref_add key_dec classes key_mem one oneK key_one
  pref01 pref10 pref12 pref21 pref20 pref02)

/-! ### The rule -/

set_option maxHeartbeats 2000000 in
/-- The lotteries at the classes without a Condorcet winner: margins m_ab,
    m_bc, m_ca, size, and twice the probabilities of a, b, c. -/
def tab : List (ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ) := [
  ((-2), 0, 0, 2, 0, 2, 0),
  ((-2), 0, 2, 2, 0, 1, 1),
  (0, (-2), 0, 2, 0, 0, 2),
  (0, 0, (-2), 2, 2, 0, 0),
  (0, 0, 0, 2, 0, 1, 1),
  (0, 0, 2, 2, 0, 0, 2),
  (0, 2, (-2), 2, 2, 0, 0),
  (0, 2, 0, 2, 0, 2, 0),
  (2, (-2), 0, 2, 2, 0, 0),
  (2, 0, 0, 2, 2, 0, 0),
  ((-1), (-1), (-1), 3, 0, 1, 1),
  (1, 1, 1, 3, 0, 1, 1),
  ((-4), 0, 0, 4, 0, 2, 0),
  ((-4), 0, 2, 4, 0, 1, 1),
  ((-4), 0, 4, 4, 0, 1, 1),
  ((-2), (-2), 0, 4, 0, 0, 2),
  ((-2), 0, (-2), 4, 0, 2, 0),
  ((-2), 0, 0, 4, 0, 2, 0),
  ((-2), 0, 2, 4, 0, 1, 1),
  ((-2), 0, 4, 4, 0, 1, 1),
  (0, (-4), 0, 4, 0, 0, 2),
  (0, (-2), (-2), 4, 2, 0, 0),
  (0, (-2), 0, 4, 0, 0, 2),
  (0, 0, (-4), 4, 2, 0, 0),
  (0, 0, (-2), 4, 2, 0, 0),
  (0, 0, 0, 4, 0, 0, 2),
  (0, 0, 2, 4, 0, 0, 2),
  (0, 0, 4, 4, 0, 0, 2),
  (0, 2, (-4), 4, 2, 0, 0),
  (0, 2, (-2), 4, 1, 1, 0),
  (0, 2, 0, 4, 0, 2, 0),
  (0, 2, 2, 4, 0, 2, 0),
  (0, 4, (-4), 4, 2, 0, 0),
  (0, 4, (-2), 4, 1, 1, 0),
  (0, 4, 0, 4, 0, 2, 0),
  (2, (-4), 0, 4, 1, 0, 1),
  (2, (-2), 0, 4, 1, 0, 1),
  (2, 0, 0, 4, 2, 0, 0),
  (2, 0, 2, 4, 0, 0, 2),
  (2, 2, 0, 4, 2, 0, 0),
  (4, (-4), 0, 4, 2, 0, 0),
  (4, (-2), 0, 4, 2, 0, 0),
  (4, 0, 0, 4, 2, 0, 0),
  ((-3), (-1), (-1), 5, 0, 1, 1),
  ((-1), (-3), (-1), 5, 0, 0, 2),
  ((-1), (-1), (-3), 5, 0, 2, 0),
  ((-1), (-1), (-1), 5, 0, 0, 2),
  (1, 1, 1, 5, 0, 1, 1),
  (1, 1, 3, 5, 0, 1, 1),
  (1, 3, 1, 5, 0, 2, 0),
  (3, 1, 1, 5, 0, 0, 2),
  ((-6), 0, 0, 6, 0, 2, 0),
  ((-6), 0, 2, 6, 0, 2, 0),
  ((-6), 0, 4, 6, 0, 2, 0),
  ((-6), 0, 6, 6, 0, 0, 2),
  ((-4), (-2), 0, 6, 0, 0, 2),
  ((-4), 0, (-2), 6, 0, 2, 0),
  ((-4), 0, 0, 6, 0, 2, 0),
  ((-4), 0, 2, 6, 0, 2, 0),
  ((-4), 0, 4, 6, 0, 1, 1),
  ((-4), 0, 6, 6, 0, 0, 2),
  ((-2), (-4), 0, 6, 0, 0, 2),
  ((-2), (-2), (-2), 6, 0, 0, 2),
  ((-2), (-2), 0, 6, 0, 0, 2),
  ((-2), 0, (-4), 6, 0, 2, 0),
  ((-2), 0, (-2), 6, 0, 2, 0),
  ((-2), 0, 0, 6, 0, 2, 0),
  ((-2), 0, 2, 6, 0, 1, 1),
  ((-2), 0, 4, 6, 0, 0, 2),
  ((-2), 0, 6, 6, 0, 0, 2),
  (0, (-6), 0, 6, 0, 0, 2),
  (0, (-4), (-2), 6, 2, 0, 0),
  (0, (-4), 0, 6, 0, 0, 2),
  (0, (-2), (-4), 6, 2, 0, 0),
  (0, (-2), (-2), 6, 2, 0, 0),
  (0, (-2), 0, 6, 0, 0, 2),
  (0, 0, (-6), 6, 2, 0, 0),
  (0, 0, (-4), 6, 2, 0, 0),
  (0, 0, (-2), 6, 0, 2, 0),
  (0, 0, 0, 6, 0, 0, 2),
  (0, 0, 2, 6, 0, 0, 2),
  (0, 0, 4, 6, 0, 0, 2),
  (0, 0, 6, 6, 0, 0, 2),
  (0, 2, (-6), 6, 2, 0, 0),
  (0, 2, (-4), 6, 2, 0, 0),
  (0, 2, (-2), 6, 0, 2, 0),
  (0, 2, 0, 6, 0, 2, 0),
  (0, 2, 2, 6, 0, 2, 0),
  (0, 2, 4, 6, 0, 2, 0),
  (0, 4, (-6), 6, 2, 0, 0),
  (0, 4, (-4), 6, 2, 0, 0),
  (0, 4, (-2), 6, 0, 2, 0),
  (0, 4, 0, 6, 0, 2, 0),
  (0, 4, 2, 6, 0, 2, 0),
  (0, 6, (-6), 6, 2, 0, 0),
  (0, 6, (-4), 6, 2, 0, 0),
  (0, 6, (-2), 6, 0, 2, 0),
  (0, 6, 0, 6, 0, 2, 0),
  (2, (-6), 0, 6, 0, 0, 2),
  (2, (-4), 0, 6, 0, 0, 2),
  (2, (-2), 0, 6, 0, 0, 2),
  (2, 0, 0, 6, 0, 0, 2),
  (2, 0, 2, 6, 0, 0, 2),
  (2, 0, 4, 6, 0, 0, 2),
  (2, 2, 0, 6, 2, 0, 0),
  (2, 2, 2, 6, 0, 2, 0),
  (2, 4, 0, 6, 2, 0, 0),
  (4, (-6), 0, 6, 2, 0, 0),
  (4, (-4), 0, 6, 2, 0, 0),
  (4, (-2), 0, 6, 2, 0, 0),
  (4, 0, 0, 6, 2, 0, 0),
  (4, 0, 2, 6, 0, 0, 2),
  (4, 2, 0, 6, 2, 0, 0),
  (6, (-6), 0, 6, 2, 0, 0),
  (6, (-4), 0, 6, 2, 0, 0),
  (6, (-2), 0, 6, 2, 0, 0),
  (6, 0, 0, 6, 2, 0, 0),
  ((-5), (-1), (-1), 7, 0, 2, 0),
  ((-3), (-3), (-1), 7, 0, 0, 2),
  ((-3), (-1), (-3), 7, 0, 2, 0),
  ((-3), (-1), (-1), 7, 0, 2, 0),
  ((-1), (-5), (-1), 7, 0, 0, 2),
  ((-1), (-3), (-3), 7, 2, 0, 0),
  ((-1), (-3), (-1), 7, 0, 0, 2),
  ((-1), (-1), (-5), 7, 0, 2, 0),
  ((-1), (-1), (-3), 7, 0, 2, 0),
  ((-1), (-1), (-1), 7, 0, 0, 2),
  (1, 1, 1, 7, 0, 0, 2),
  (1, 1, 3, 7, 0, 0, 2),
  (1, 1, 5, 7, 0, 0, 2),
  (1, 3, 1, 7, 0, 2, 0),
  (1, 3, 3, 7, 0, 2, 0),
  (1, 5, 1, 7, 0, 2, 0),
  (3, 1, 1, 7, 0, 0, 2),
  (3, 1, 3, 7, 0, 0, 2),
  (3, 3, 1, 7, 2, 0, 0),
  (5, 1, 1, 7, 2, 0, 0),
  ((-8), 0, 0, 8, 0, 2, 0),
  ((-8), 0, 2, 8, 0, 2, 0),
  ((-8), 0, 4, 8, 0, 2, 0),
  ((-8), 0, 6, 8, 0, 2, 0),
  ((-8), 0, 8, 8, 0, 0, 2),
  ((-6), (-2), 0, 8, 0, 0, 2),
  ((-6), 0, (-2), 8, 0, 2, 0),
  ((-6), 0, 0, 8, 0, 2, 0),
  ((-6), 0, 2, 8, 0, 2, 0),
  ((-6), 0, 4, 8, 0, 2, 0),
  ((-6), 0, 6, 8, 0, 0, 2),
  ((-6), 0, 8, 8, 0, 0, 2),
  ((-4), (-4), 0, 8, 0, 0, 2),
  ((-4), (-2), (-2), 8, 0, 2, 0),
  ((-4), (-2), 0, 8, 0, 0, 2),
  ((-4), 0, (-4), 8, 0, 2, 0),
  ((-4), 0, (-2), 8, 0, 2, 0),
  ((-4), 0, 0, 8, 0, 2, 0),
  ((-4), 0, 2, 8, 0, 1, 1),
  ((-4), 0, 4, 8, 0, 1, 1),
  ((-4), 0, 6, 8, 0, 0, 2),
  ((-4), 0, 8, 8, 0, 0, 2),
  ((-2), (-6), 0, 8, 0, 0, 2),
  ((-2), (-4), (-2), 8, 0, 0, 2),
  ((-2), (-4), 0, 8, 0, 0, 2),
  ((-2), (-2), (-4), 8, 0, 2, 0),
  ((-2), (-2), (-2), 8, 0, 0, 2),
  ((-2), (-2), 0, 8, 0, 0, 2),
  ((-2), 0, (-6), 8, 0, 2, 0),
  ((-2), 0, (-4), 8, 0, 2, 0),
  ((-2), 0, (-2), 8, 0, 2, 0),
  ((-2), 0, 0, 8, 0, 2, 0),
  ((-2), 0, 2, 8, 0, 1, 1),
  ((-2), 0, 4, 8, 0, 1, 1),
  ((-2), 0, 6, 8, 0, 0, 2),
  ((-2), 0, 8, 8, 0, 0, 2),
  (0, (-8), 0, 8, 0, 0, 2),
  (0, (-6), (-2), 8, 2, 0, 0),
  (0, (-6), 0, 8, 0, 0, 2),
  (0, (-4), (-4), 8, 2, 0, 0),
  (0, (-4), (-2), 8, 2, 0, 0),
  (0, (-4), 0, 8, 0, 0, 2),
  (0, (-2), (-6), 8, 2, 0, 0),
  (0, (-2), (-4), 8, 2, 0, 0),
  (0, (-2), (-2), 8, 2, 0, 0),
  (0, (-2), 0, 8, 0, 0, 2),
  (0, 0, (-8), 8, 2, 0, 0),
  (0, 0, (-6), 8, 2, 0, 0),
  (0, 0, (-4), 8, 2, 0, 0),
  (0, 0, (-2), 8, 0, 2, 0),
  (0, 0, 0, 8, 0, 0, 2),
  (0, 0, 2, 8, 0, 0, 2),
  (0, 0, 4, 8, 0, 0, 2),
  (0, 0, 6, 8, 0, 0, 2),
  (0, 0, 8, 8, 0, 0, 2),
  (0, 2, (-8), 8, 2, 0, 0),
  (0, 2, (-6), 8, 2, 0, 0),
  (0, 2, (-4), 8, 1, 1, 0),
  (0, 2, (-2), 8, 0, 2, 0),
  (0, 2, 0, 8, 0, 2, 0),
  (0, 2, 2, 8, 0, 2, 0),
  (0, 2, 4, 8, 0, 2, 0),
  (0, 2, 6, 8, 0, 2, 0),
  (0, 4, (-8), 8, 2, 0, 0),
  (0, 4, (-6), 8, 2, 0, 0),
  (0, 4, (-4), 8, 1, 1, 0),
  (0, 4, (-2), 8, 0, 2, 0),
  (0, 4, 0, 8, 0, 2, 0),
  (0, 4, 2, 8, 0, 2, 0),
  (0, 4, 4, 8, 0, 2, 0),
  (0, 6, (-8), 8, 2, 0, 0),
  (0, 6, (-6), 8, 2, 0, 0),
  (0, 6, (-4), 8, 0, 2, 0),
  (0, 6, (-2), 8, 0, 2, 0),
  (0, 6, 0, 8, 0, 2, 0),
  (0, 6, 2, 8, 0, 2, 0),
  (0, 8, (-8), 8, 2, 0, 0),
  (0, 8, (-6), 8, 2, 0, 0),
  (0, 8, (-4), 8, 0, 2, 0),
  (0, 8, (-2), 8, 0, 2, 0),
  (0, 8, 0, 8, 0, 2, 0),
  (2, (-8), 0, 8, 0, 0, 2),
  (2, (-6), 0, 8, 0, 0, 2),
  (2, (-4), 0, 8, 0, 0, 2),
  (2, (-2), 0, 8, 0, 0, 2),
  (2, 0, 0, 8, 0, 0, 2),
  (2, 0, 2, 8, 0, 0, 2),
  (2, 0, 4, 8, 0, 0, 2),
  (2, 0, 6, 8, 0, 0, 2),
  (2, 2, 0, 8, 0, 0, 2),
  (2, 2, 2, 8, 0, 2, 0),
  (2, 2, 4, 8, 0, 2, 0),
  (2, 4, 0, 8, 2, 0, 0),
  (2, 4, 2, 8, 0, 2, 0),
  (2, 6, 0, 8, 2, 0, 0),
  (4, (-8), 0, 8, 2, 0, 0),
  (4, (-6), 0, 8, 0, 0, 2),
  (4, (-4), 0, 8, 1, 0, 1),
  (4, (-2), 0, 8, 1, 0, 1),
  (4, 0, 0, 8, 2, 0, 0),
  (4, 0, 2, 8, 0, 0, 2),
  (4, 0, 4, 8, 0, 0, 2),
  (4, 2, 0, 8, 2, 0, 0),
  (4, 2, 2, 8, 0, 0, 2),
  (4, 4, 0, 8, 2, 0, 0),
  (6, (-8), 0, 8, 2, 0, 0),
  (6, (-6), 0, 8, 2, 0, 0),
  (6, (-4), 0, 8, 2, 0, 0),
  (6, (-2), 0, 8, 2, 0, 0),
  (6, 0, 0, 8, 2, 0, 0),
  (6, 0, 2, 8, 0, 0, 2),
  (6, 2, 0, 8, 2, 0, 0),
  (8, (-8), 0, 8, 2, 0, 0),
  (8, (-6), 0, 8, 2, 0, 0),
  (8, (-4), 0, 8, 2, 0, 0),
  (8, (-2), 0, 8, 2, 0, 0),
  (8, 0, 0, 8, 2, 0, 0)]

/-- The code of the class of an entry of the table. -/
def entKey (e : ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  729 * ((e.1 + e.2.2.2.1) / 2).toNat + 81 * ((e.2.1 + e.2.2.2.1) / 2).toNat +
    9 * ((e.2.2.1 + e.2.2.2.1) / 2).toNat + e.2.2.2.1

/-- The table as one number, four bits per class: twice the probabilities of a
    and b as wa + 3 wb. Written out as a numeral, as the kernel would otherwise
    compute the fold again for every lookup. -/
def tbl : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000100000000002000000000000000000000000000000000000000000000000000000000000000000000100000000002000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000200000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000600000000200000000000000000000000000000000000000000000000000000000000000600000000600000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000600000000600000000600000000200000000200000000000000000000000000000000000600000000600000000600000000600000000200000000200000000000000000000000000600000000600000000660000000600000000400000000200000000200000000000000000600000000600000000660000000660000000602000000400000000200000000200000000000000000000000000000000000000000000006000000602000000200000000200000000200000000000000000000000000000000000000000000000000000200000000200000000200000000000000000000000000000000000000000000000000000000000000200000000200020000000000000000000000000000000000000000000000000000000000000000000200000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000006000000002000000002000000000000000000000000000000000000000000006000000006000000006000000002000000002000000000000000000000000300000000306000000606000000606600000606000000602000000002000000000000000000000000000000000000000000000300000000300000666020000062000000002000000000000000000000000000000000000000000000000000000000000022020000002000000000000000000000000000000000000000000000000000000000000000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000300000000600000000600000000600060000000040000000020000000000000000000000000000000000000000003000000666060000066060000006040000000020000000000000000000000000000000000000000000000000000000000000003000000620000000020000000000000000000000000000000000000000000000000000000000000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000600000000600000000600000000000000000000000000000000000000000000000000000000000000003000000006000000066000000006000000000000000000000000000000000000000000000000000000000000000030000000030000000360000000060600000000200000000000000000000000000000000000000000000000000000000000000000000003300000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000600000000600000000600000000000000000000000000000000000000000000000000000000000000000000000006000000006000000006000000000000000000000000000000000000000000000000000000000000000000000000030000000030000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma tbl_eq : tbl = tab.foldl
    (fun T e => T ||| ((e.2.2.2.2.1 + 3 * e.2.2.2.2.2.1) <<< (4 * entKey e))) 0 := by
  decide +kernel

def look (k : ℕ) : ℕ := (tbl >>> (4 * k)) % 16

/-- The Condorcet winner, read off the class code. -/
def cwk (k : ℕ) : Fin 3 → Bool :=
  ![decide (k % 9 < 2 * (k / 729)) && decide (2 * (k / 9 % 9) < k % 9),
    decide (2 * (k / 729) < k % 9) && decide (k % 9 < 2 * (k / 81 % 9)),
    decide (k % 9 < 2 * (k / 9 % 9)) && decide (2 * (k / 81 % 9) < k % 9)]

/-- The class has a Condorcet winner. -/
def hasCW (k : ℕ) : Bool := cwk k 0 || cwk k 1 || cwk k 2

/-- Twice the probability of each candidate at the class k: 2 for the
    Condorcet winner, otherwise as in the table. -/
def Lk (k : ℕ) (a : Fin 3) : ℕ :=
  if cwk k a then 2
  else if hasCW k then 0
  else ![look k % 3, look k / 3, 2 - look k % 3 - look k / 3] a

def checkLot (N : ℕ) : Bool :=
  (List.range (N + 1)).all fun n => (classes n).all fun k => Lk k 0 + Lk k 1 + Lk k 2 == 2

/-- Twice the probability of the first j candidates of the ranking v. -/
def topN (v : Fin 6) (j : ℕ) (w : Fin 3 → ℕ) : ℕ :=
  (if rk v 0 < j then w 0 else 0) + (if rk v 1 < j then w 1 else 0) +
    (if rk v 2 < j then w 2 else 0)

/-- Participation as stochastic dominance, at the classes of n voters. -/
def checkEn (n : ℕ) : Bool :=
  (classes n).all fun k => (List.finRange 6).all fun v =>
    (List.range 4).all fun j => decide (topN v j (Lk k) ≤ topN v j (Lk (k + oneK v)))

/-- The join inequality for a first part of n1 voters without a Condorcet
    winner and a second part of n2 voters. -/
def checkJn (n1 n2 : ℕ) : Bool :=
  ((classes n1).filter fun k => !hasCW k).all fun k1 => (classes n2).all fun k2 =>
    (List.finRange 3).all fun a => decide (Lk k1 a + Lk k2 a ≤ Lk (k1 + k2) a + 2)

/-! ### The checks -/

set_option maxRecDepth 100000 in
lemma cLot : checkLot 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ11 : checkJn 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ12 : checkJn 1 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ13 : checkJn 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ14 : checkJn 1 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ15 : checkJn 1 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ16 : checkJn 1 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ17 : checkJn 1 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ21 : checkJn 2 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ22 : checkJn 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ23 : checkJn 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ24 : checkJn 2 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ25 : checkJn 2 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ26 : checkJn 2 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ31 : checkJn 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ32 : checkJn 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ33 : checkJn 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ34 : checkJn 3 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ35 : checkJn 3 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ41 : checkJn 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ42 : checkJn 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ43 : checkJn 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ44 : checkJn 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ51 : checkJn 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ52 : checkJn 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ53 : checkJn 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ61 : checkJn 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ62 : checkJn 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ71 : checkJn 7 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cE1 : checkEn 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cE2 : checkEn 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cE3 : checkEn 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cE4 : checkEn 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cE5 : checkEn 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cE6 : checkEn 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cE7 : checkEn 7 = true := by decide +kernel

lemma cJ (n1 n2 : ℕ) (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h : n1 + n2 ≤ 8) : checkJn n1 n2 = true := by
  have : n1 ≤ 7 := by omega
  have : n2 ≤ 7 := by omega
  interval_cases n1 <;> interval_cases n2 <;> first | omega | simp only [cJ11, cJ12, cJ13, cJ14, cJ15, cJ16, cJ17, cJ21, cJ22, cJ23, cJ24, cJ25, cJ26, cJ31, cJ32, cJ33, cJ34, cJ35, cJ41, cJ42, cJ43, cJ44, cJ51, cJ52, cJ53, cJ61, cJ62, cJ71]

lemma cE (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 7) : checkEn n = true := by
  interval_cases n <;> simp only [cE1, cE2, cE3, cE4, cE5, cE6, cE7]

/-! ### The rule on profiles -/

lemma cw_iff (p : Prof) (x : Fin 3) :
    CW p x ↔ ∀ y, y ≠ x → pref p y x < pref p x y := Iff.rfl

/-- The Condorcet winner read off the class is the Condorcet winner. -/
lemma cw_key_iff (p : Prof) (h : size p ≤ 8) (x : Fin 3) : cwk (key p) x = true ↔ CW p x := by
  obtain ⟨d1, d2, d3, d4⟩ := key_dec p h
  have e01 := pref01 p; have e10 := pref10 p; have e12 := pref12 p
  have e21 := pref21 p; have e20 := pref20 p; have e02 := pref02 p
  have hs : size p = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 := rfl
  rw [cw_iff]
  fin_cases x <;>
  simp only [cwk, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.and_eq_true, decide_eq_true_eq, d1, d2, d3, d4] <;>
  constructor
  all_goals first
    | (rintro ⟨h1, h2⟩ y hy; fin_cases y <;> simp_all <;> omega)
    | (intro hc; have c1 := hc 1 (by decide); have c2 := hc 2 (by decide); omega)
    | (intro hc; have c1 := hc 0 (by decide); have c2 := hc 2 (by decide); omega)
    | (intro hc; have c1 := hc 0 (by decide); have c2 := hc 1 (by decide); omega)

lemma Lk_cw {k : ℕ} {a : Fin 3} (h : cwk k a = true) : Lk k a = 2 := by simp [Lk, h]

lemma Lk_other {k : ℕ} {a : Fin 3} (h : hasCW k = true) (ha : cwk k a = false) : Lk k a = 0 := by
  simp [Lk, h, ha]

lemma Lk_sum (p : Prof) (h : size p ≤ 8) :
    Lk (key p) 0 + Lk (key p) 1 + Lk (key p) 2 = 2 := by
  have h1 := List.all_eq_true.1 cLot (size p) (List.mem_range.2 (by omega))
  have h2 := List.all_eq_true.1 h1 (key p) (key_mem p)
  simpa using h2

lemma Lk_le (p : Prof) (h : size p ≤ 8) (a : Fin 3) : Lk (key p) a ≤ 2 := by
  have := Lk_sum p h
  fin_cases a <;> simp <;> omega

/-- **The lottery rule**: probabilities in halves, a function of the class. -/
noncomputable def L8 (p : Prof) (a : Fin 3) : ℝ := (Lk (key p) a : ℝ) / 2

/-- It gives a lottery on every electorate of up to eight voters. -/
theorem lot8 : Lot 8 L8 := by
  intro p hp
  refine ⟨fun x => by unfold L8; positivity, ?_⟩
  have h := Lk_sum p hp
  have h' : (Lk (key p) 0 : ℝ) + Lk (key p) 1 + Lk (key p) 2 = 2 := by exact_mod_cast h
  unfold L8
  linarith

/-- It gives the Condorcet winner probability 1, on every electorate of up to
    eight voters. -/
theorem cond8 : CondLot 8 L8 := by
  intro p x hp hx
  unfold L8
  rw [Lk_cw ((cw_key_iff p hp x).2 hx)]
  norm_num

/-- The join inequality in halves. -/
lemma join_nat (p q : Prof) (hp : 0 < size p) (hq : 0 < size q) (hs : size (p + q) ≤ 8)
    (a : Fin 3) : Lk (key p) a + Lk (key q) a ≤ Lk (key p + key q) a + 2 := by
  have hsz : size (p + q) = size p + size q := by simp [size]; ring
  -- a part without a Condorcet winner: the kernel check
  have tabcase : ∀ p q : Prof, 0 < size p → 0 < size q → size p + size q ≤ 8 →
      hasCW (key p) = false → Lk (key p) a + Lk (key q) a ≤ Lk (key p + key q) a + 2 := by
    intro p q hp hq hs hc
    have h := cJ (size p) (size q) hp hq hs
    unfold checkJn at h
    have h1 := List.all_eq_true.1 h (key p) (List.mem_filter.2 ⟨key_mem p, by simp [hc]⟩)
    have h2 := List.all_eq_true.1 h1 (key q) (key_mem q)
    have h3 := List.all_eq_true.1 h2 a (List.mem_finRange a)
    simpa using h3
  cases hcp : hasCW (key p)
  · exact tabcase p q hp hq (by omega) hcp
  cases hcq : hasCW (key q)
  · have := tabcase q p hq hp (by omega) hcq
    rw [add_comm (key q)] at this
    omega
  -- both parts have a Condorcet winner
  have hpl := Lk_le p (by omega) a
  have hql := Lk_le q (by omega) a
  by_cases ha : cwk (key p) a = true ∧ cwk (key q) a = true
  · have hpa := (cw_key_iff p (by omega) a).1 ha.1
    have hqa := (cw_key_iff q (by omega) a).1 ha.2
    have hu : CW (p + q) a := fun y hy => by
      rw [pref_add, pref_add]
      have := hpa y hy
      have := hqa y hy
      omega
    have := Lk_cw ((cw_key_iff (p + q) hs a).2 hu)
    rw [key_add] at this
    omega
  · rcases not_and_or.1 ha with h | h
    · have := Lk_other hcp (by simpa using h); omega
    · have := Lk_other hcq (by simpa using h); omega

/-- **It satisfies the join inequality (J)**, for joins of non-empty
    electorates with union of up to eight voters. -/
theorem cons8 : ConsLot 8 L8 := by
  intro p q hp hq hs a
  have h := join_nat p q hp hq hs a
  have h' : (Lk (key p) a : ℝ) + Lk (key q) a ≤ Lk (key p + key q) a + 2 := by exact_mod_cast h
  unfold L8
  rw [key_add]
  linarith

/-- Condition (E), participation as stochastic dominance, up to N voters: when
    a voter with ranking v joins a non-empty electorate, the probability of
    each set of v's first j candidates does not decrease. -/
def PartLot (N : ℕ) (L : Prof → Fin 3 → ℝ) : Prop :=
  ∀ p (v : Fin 6), 0 < size p → size p + 1 ≤ N → ∀ j : ℕ,
    (∑ a, if rk v a < j then L p a else 0) ≤ ∑ a, if rk v a < j then L (p + one v) a else 0

lemma rk_lt (v : Fin 6) (a : Fin 3) : rk v a < 3 := by
  fin_cases v <;> fin_cases a <;> decide

lemma topN_min (v : Fin 6) (j : ℕ) (w : Fin 3 → ℕ) : topN v j w = topN v (min j 3) w := by
  have h0 := rk_lt v 0
  have h1 := rk_lt v 1
  have h2 := rk_lt v 2
  unfold topN
  rcases le_total j 3 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    simp only [show rk v 0 < j by omega, show rk v 1 < j by omega, show rk v 2 < j by omega,
      h0, h1, h2, ↓reduceIte]

lemma sum_topN (v : Fin 6) (j : ℕ) (w : Fin 3 → ℕ) :
    (∑ a, if rk v a < j then (w a : ℝ) / 2 else 0) = (topN v j w : ℝ) / 2 := by
  simp only [Fin.sum_univ_three, topN]
  split_ifs <;> push_cast <;> ring

/-- **It satisfies (E)**, participation as stochastic dominance, up to eight
    voters. -/
theorem part8 : PartLot 8 L8 := by
  intro p v hp hs j
  have hE := cE (size p) hp (by omega)
  unfold checkEn at hE
  have h1 := List.all_eq_true.1 hE (key p) (key_mem p)
  have h2 := List.all_eq_true.1 h1 v (List.mem_finRange v)
  have h3 := List.all_eq_true.1 h2 (min j 3) (List.mem_range.2 (by omega))
  simp only [decide_eq_true_eq] at h3
  rw [← topN_min, ← topN_min, ← key_one, ← key_add] at h3
  have h4 : (topN v j (Lk (key p)) : ℝ) / 2 ≤ (topN v j (Lk (key (p + one v))) : ℝ) / 2 := by
    gcongr
  unfold L8
  rw [sum_topN, sum_topN]
  exact h4

/-- **The threshold for lotteries.** Up to eight voters an anonymous lottery
    rule gives the Condorcet winner probability 1 and satisfies (J) and (E);
    up to nine none satisfies the first two with (J)
    (`ConsistencyCertificates.lot9`). -/
theorem threshold_lot :
    (∃ L : Prof → Fin 3 → ℝ, Lot 8 L ∧ CondLot 8 L ∧ ConsLot 8 L ∧ PartLot 8 L) ∧
      ¬ ∃ L : Prof → Fin 3 → ℝ, Lot 9 L ∧ CondLot 9 L ∧ ConsLot 9 L :=
  ⟨⟨L8, lot8, cond8, cons8, part8⟩, lot9⟩

end ConsistencyLotteries
