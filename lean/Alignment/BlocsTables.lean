/-
  The tables on blocs of *When the Refusal of Takeover Is Forced*
  (`notes/alignment/refusing-takeover.md`, Sections 2 and 5), checked in whole numbers.

  Setting. Two blocs of sizes a and b with a + b odd; on an issue each bloc has a side, each
  equally likely, and every voter takes the side of the bloc with probability (1 + r)/2. Here
  r = k/100, so that a voter votes with the bloc with probability (100 + k)/200.

  * `majNum a b k own` is the numerator, over `den a b = 4 · 200^(a + b)`, of the chance that a
    member of the first bloc (`own = true`) or of the second is on the winning side under
    majority rule. It is computed as in `scripts/takeover/blocs.py`: for each of the four cases
    of the blocs' sides, the numbers of the other voters on the first side are distributed as
    the sum of two binomial numbers (`row`, `conv`), and the member wins when enough of the
    others vote as she does.
  * `brute a b k own` is the same numerator by enumeration of all votes. `brute_eq`: the two
    agree for blocs of 2 and 1, 3 and 2, and 5 and 4, at r = 0.3 and 0.7.
  * `table_51_50_larger`, `table_51_50_smaller`: the ten entries for majority rule in the table for blocs of 51 and 50, to
    three decimals, with the two exact values at r = 1. `ballot_51_50`: the ten entries for
    the random ballot, from the value proved in `Blocs.ballot_eq`.
  * `ruler_window_*` (for the larger sizes in parts of five grid points, one theorem each,
    by `rulerOn` and `ballotOn`): on the grid r = 0, 0.01, …, 0.99, a member of the larger bloc does better
    under a ruler of her own bloc, whose value is 1/2 + r²/2 (`Blocs.agree_same`), than under
    majority exactly from r = 0.59 for 51 and 50, from 0.69 for 11 and 10, from 0.85 for 5 and
    4, and never for 60 and 41 or 9 and 4.
  * `ballot_from_*`: on the grid r = 0, …, 1, a member of the smaller bloc does better under
    the random ballot than under majority exactly from r = 0.76, 0.83, 0.89, 0.47, 0.55 and
    0.33 for blocs of 5 and 4, 11 and 10, 51 and 50, 60 and 41, 9 and 4, and 30 and 3.
  * `threshold_*`: the table of the largest chance q of being in the larger bloc at which
    refusing takeovers is still preferred, to two decimals, and the entries "always".

  Not here: that `majNum` is the chance `Blocs.majority` of `lean/Alignment/Blocs.lean`. The file checks
  the tables against the formula of the script in exact arithmetic, and the formula against
  enumeration for three small pairs of sizes; the general identity between the formula and
  the definition over all votes is not proved. Between grid points nothing is claimed.
-/

module

public import Mathlib

@[expose] public section

namespace BlocsTables

/-- Sum of two lists of numbers, the shorter one continued by zeros. -/
def addL : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

/-- Numerators of the distribution of the number of votes for the first side among `m` voters
who each vote for it with probability `x/200`; the denominator is `200 ^ m`. -/
def row (x : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => addL ((row x m).map (· * (200 - x))) (0 :: (row x m).map (· * x))

/-- The distribution of a sum of two independent numbers. -/
def conv : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => addL (ys.map (x * ·)) (0 :: conv xs ys)

/-- One of the four cases of the blocs' sides; `pa/200` and `pb/200` are the probabilities of
a vote for the first side in the two blocs. Numerator over `200 ^ (a + b)`. -/
def case (a b : ℕ) (own : Bool) (pa pb : ℕ) : ℕ :=
  let mine := if own then pa else pb
  let others := conv (row pa (if own then a - 1 else a)) (row pb (if own then b else b - 1))
  let need := (a + b - 1) / 2
  mine * (others.drop need).sum + (200 - mine) * (others.take (a + b - need)).sum

/-- Numerator of the chance of being on the winning side under majority rule. -/
def majNum (a b k : ℕ) (own : Bool) : ℕ :=
  case a b own (100 + k) (100 + k) + case a b own (100 + k) (100 - k)
    + case a b own (100 - k) (100 + k) + case a b own (100 - k) (100 - k)

/-- Its denominator. -/
def den (a b : ℕ) : ℕ := 4 * 200 ^ (a + b)

/-! ### The formula against enumeration -/

/-- All lists of `n` votes. -/
def votes : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (votes n).flatMap fun l => [true :: l, false :: l]

/-- Weight of the votes of one bloc. -/
def wt (p : ℕ) (l : List Bool) : ℕ := (l.map fun v => if v then p else 200 - p).prod

/-- One case of the sides, by enumeration: the member is the first voter of her bloc. -/
def bruteCase (a b : ℕ) (own : Bool) (pa pb : ℕ) : ℕ :=
  ((votes a).flatMap fun la => (votes b).map fun lb =>
    let out := decide (a + b < 2 * ((la ++ lb).count true))
    let me := if own then la.headD true else lb.headD true
    if me = out then wt pa la * wt pb lb else 0).sum

def brute (a b k : ℕ) (own : Bool) : ℕ :=
  bruteCase a b own (100 + k) (100 + k) + bruteCase a b own (100 + k) (100 - k)
    + bruteCase a b own (100 - k) (100 + k) + bruteCase a b own (100 - k) (100 - k)

theorem brute_eq :
    ([(2, 1), (3, 2), (5, 4)].all fun s => [30, 70].all fun k => [true, false].all fun o =>
      brute s.1 s.2 k o == majNum s.1 s.2 k o) = true := by decide +kernel

/-! ### The table for blocs of 51 and 50 -/

/-- `lo/10000 ≤ value < hi/10000`. -/
def between (a b k : ℕ) (own : Bool) (lo hi : ℕ) : Bool :=
  decide (lo * den a b ≤ 10000 * majNum a b k own) && decide (10000 * majNum a b k own < hi * den a b)

/-- The value rounds to `x/1000`. -/
def rounds (a b k : ℕ) (own : Bool) (x : ℕ) : Bool := between a b k own (10 * x - 5) (10 * x + 5)

theorem table_51_50_larger :
    (rounds 51 50 0 true 540 && rounds 51 50 50 true 648 && rounds 51 50 70 true 703
      && rounds 51 50 90 true 772 && decide (majNum 51 50 100 true = den 51 50)) = true := by
  decide +kernel

theorem table_51_50_smaller :
    (rounds 51 50 0 false 540 && rounds 51 50 50 false 636 && rounds 51 50 70 false 675
      && rounds 51 50 90 false 695 && decide (2 * majNum 51 50 100 false = den 51 50)) = true := by
  decide +kernel

/-- The random ballot for a member of a bloc of size `a` with `b` others in the other bloc,
`Blocs.ballot_eq`: numerator over `20000 (a + b)`. -/
def ballotNum (a b k : ℕ) : ℕ := 20000 + (a - 1) * (10000 + k ^ 2) + 10000 * b

def ballotRounds (a b k x : ℕ) : Bool :=
  decide ((10 * x - 5) * (20000 * (a + b)) ≤ 10000 * ballotNum a b k)
    && decide (10000 * ballotNum a b k < (10 * x + 5) * (20000 * (a + b)))

theorem ballot_51_50 :
    (ballotRounds 51 50 0 505 && ballotRounds 51 50 50 567 && ballotRounds 51 50 70 626
      && ballotRounds 51 50 90 705 && ballotRounds 51 50 100 752
      && ballotRounds 50 51 0 505 && ballotRounds 50 51 50 566 && ballotRounds 50 51 70 624
      && ballotRounds 50 51 90 701 && ballotRounds 50 51 100 748) = true := by
  decide +kernel

/-! ### Where the larger bloc prefers a ruler of its own -/

/-- A member of the larger bloc does better under a ruler of her bloc than under majority. -/
def prefersRuler (a b k : ℕ) : Bool := decide (20000 * majNum a b k true < (10000 + k ^ 2) * den a b)

/-- On the grid below 1, the preference holds exactly from `t/100` on. -/
def rulerFrom (a b t : ℕ) : Bool := (List.range 100).all fun k => prefersRuler a b k == decide (t ≤ k)

/-- The same on the part `lo, …, lo + len − 1` of the grid; the larger cases are checked in
parts of five, one theorem each (`ruler_window_51_50_0` and so on). -/
def rulerOn (a b t lo len : ℕ) : Bool :=
  (List.range' lo len).all fun k => prefersRuler a b k == decide (t ≤ k)

theorem ruler_window_51_50_0 : rulerOn 51 50 59 0 5 = true := by decide +kernel
theorem ruler_window_51_50_5 : rulerOn 51 50 59 5 5 = true := by decide +kernel
theorem ruler_window_51_50_10 : rulerOn 51 50 59 10 5 = true := by decide +kernel
theorem ruler_window_51_50_15 : rulerOn 51 50 59 15 5 = true := by decide +kernel
theorem ruler_window_51_50_20 : rulerOn 51 50 59 20 5 = true := by decide +kernel
theorem ruler_window_51_50_25 : rulerOn 51 50 59 25 5 = true := by decide +kernel
theorem ruler_window_51_50_30 : rulerOn 51 50 59 30 5 = true := by decide +kernel
theorem ruler_window_51_50_35 : rulerOn 51 50 59 35 5 = true := by decide +kernel
theorem ruler_window_51_50_40 : rulerOn 51 50 59 40 5 = true := by decide +kernel
theorem ruler_window_51_50_45 : rulerOn 51 50 59 45 5 = true := by decide +kernel
theorem ruler_window_51_50_50 : rulerOn 51 50 59 50 5 = true := by decide +kernel
theorem ruler_window_51_50_55 : rulerOn 51 50 59 55 5 = true := by decide +kernel
theorem ruler_window_51_50_60 : rulerOn 51 50 59 60 5 = true := by decide +kernel
theorem ruler_window_51_50_65 : rulerOn 51 50 59 65 5 = true := by decide +kernel
theorem ruler_window_51_50_70 : rulerOn 51 50 59 70 5 = true := by decide +kernel
theorem ruler_window_51_50_75 : rulerOn 51 50 59 75 5 = true := by decide +kernel
theorem ruler_window_51_50_80 : rulerOn 51 50 59 80 5 = true := by decide +kernel
theorem ruler_window_51_50_85 : rulerOn 51 50 59 85 5 = true := by decide +kernel
theorem ruler_window_51_50_90 : rulerOn 51 50 59 90 5 = true := by decide +kernel
theorem ruler_window_51_50_95 : rulerOn 51 50 59 95 5 = true := by decide +kernel
theorem ruler_window_11_10 : rulerFrom 11 10 69 = true := by decide +kernel
theorem ruler_window_5_4 : rulerFrom 5 4 85 = true := by decide +kernel
theorem ruler_window_60_41_0 : rulerOn 60 41 100 0 5 = true := by decide +kernel
theorem ruler_window_60_41_5 : rulerOn 60 41 100 5 5 = true := by decide +kernel
theorem ruler_window_60_41_10 : rulerOn 60 41 100 10 5 = true := by decide +kernel
theorem ruler_window_60_41_15 : rulerOn 60 41 100 15 5 = true := by decide +kernel
theorem ruler_window_60_41_20 : rulerOn 60 41 100 20 5 = true := by decide +kernel
theorem ruler_window_60_41_25 : rulerOn 60 41 100 25 5 = true := by decide +kernel
theorem ruler_window_60_41_30 : rulerOn 60 41 100 30 5 = true := by decide +kernel
theorem ruler_window_60_41_35 : rulerOn 60 41 100 35 5 = true := by decide +kernel
theorem ruler_window_60_41_40 : rulerOn 60 41 100 40 5 = true := by decide +kernel
theorem ruler_window_60_41_45 : rulerOn 60 41 100 45 5 = true := by decide +kernel
theorem ruler_window_60_41_50 : rulerOn 60 41 100 50 5 = true := by decide +kernel
theorem ruler_window_60_41_55 : rulerOn 60 41 100 55 5 = true := by decide +kernel
theorem ruler_window_60_41_60 : rulerOn 60 41 100 60 5 = true := by decide +kernel
theorem ruler_window_60_41_65 : rulerOn 60 41 100 65 5 = true := by decide +kernel
theorem ruler_window_60_41_70 : rulerOn 60 41 100 70 5 = true := by decide +kernel
theorem ruler_window_60_41_75 : rulerOn 60 41 100 75 5 = true := by decide +kernel
theorem ruler_window_60_41_80 : rulerOn 60 41 100 80 5 = true := by decide +kernel
theorem ruler_window_60_41_85 : rulerOn 60 41 100 85 5 = true := by decide +kernel
theorem ruler_window_60_41_90 : rulerOn 60 41 100 90 5 = true := by decide +kernel
theorem ruler_window_60_41_95 : rulerOn 60 41 100 95 5 = true := by decide +kernel
theorem ruler_window_9_4 : rulerFrom 9 4 100 = true := by decide +kernel

/-- At r = 1 the two are equal for the larger bloc. -/
theorem ruler_at_one : (prefersRuler 51 50 100 || prefersRuler 11 10 100 || prefersRuler 5 4 100) = false := by
  decide +kernel

/-! ### Where the smaller bloc prefers the random ballot -/

/-- A member of the smaller bloc, of size `b`, does better under the random ballot than under
majority. -/
def prefersBallot (a b k : ℕ) : Bool :=
  decide (20000 * (a + b) * majNum a b k false < ballotNum b a k * den a b)

def ballotFrom (a b t : ℕ) : Bool := (List.range 101).all fun k => prefersBallot a b k == decide (t ≤ k)

def ballotOn (a b t lo len : ℕ) : Bool :=
  (List.range' lo len).all fun k => prefersBallot a b k == decide (t ≤ k)

theorem ballot_from_5_4 : ballotFrom 5 4 76 = true := by decide +kernel
theorem ballot_from_11_10 : ballotFrom 11 10 83 = true := by decide +kernel
theorem ballot_from_51_50_0 : ballotOn 51 50 89 0 5 = true := by decide +kernel
theorem ballot_from_51_50_5 : ballotOn 51 50 89 5 5 = true := by decide +kernel
theorem ballot_from_51_50_10 : ballotOn 51 50 89 10 5 = true := by decide +kernel
theorem ballot_from_51_50_15 : ballotOn 51 50 89 15 5 = true := by decide +kernel
theorem ballot_from_51_50_20 : ballotOn 51 50 89 20 5 = true := by decide +kernel
theorem ballot_from_51_50_25 : ballotOn 51 50 89 25 5 = true := by decide +kernel
theorem ballot_from_51_50_30 : ballotOn 51 50 89 30 5 = true := by decide +kernel
theorem ballot_from_51_50_35 : ballotOn 51 50 89 35 5 = true := by decide +kernel
theorem ballot_from_51_50_40 : ballotOn 51 50 89 40 5 = true := by decide +kernel
theorem ballot_from_51_50_45 : ballotOn 51 50 89 45 5 = true := by decide +kernel
theorem ballot_from_51_50_50 : ballotOn 51 50 89 50 5 = true := by decide +kernel
theorem ballot_from_51_50_55 : ballotOn 51 50 89 55 5 = true := by decide +kernel
theorem ballot_from_51_50_60 : ballotOn 51 50 89 60 5 = true := by decide +kernel
theorem ballot_from_51_50_65 : ballotOn 51 50 89 65 5 = true := by decide +kernel
theorem ballot_from_51_50_70 : ballotOn 51 50 89 70 5 = true := by decide +kernel
theorem ballot_from_51_50_75 : ballotOn 51 50 89 75 5 = true := by decide +kernel
theorem ballot_from_51_50_80 : ballotOn 51 50 89 80 5 = true := by decide +kernel
theorem ballot_from_51_50_85 : ballotOn 51 50 89 85 5 = true := by decide +kernel
theorem ballot_from_51_50_90 : ballotOn 51 50 89 90 5 = true := by decide +kernel
theorem ballot_from_51_50_95 : ballotOn 51 50 89 95 5 = true := by decide +kernel
theorem ballot_from_51_50_100 : ballotOn 51 50 89 100 1 = true := by decide +kernel
theorem ballot_from_60_41_0 : ballotOn 60 41 47 0 5 = true := by decide +kernel
theorem ballot_from_60_41_5 : ballotOn 60 41 47 5 5 = true := by decide +kernel
theorem ballot_from_60_41_10 : ballotOn 60 41 47 10 5 = true := by decide +kernel
theorem ballot_from_60_41_15 : ballotOn 60 41 47 15 5 = true := by decide +kernel
theorem ballot_from_60_41_20 : ballotOn 60 41 47 20 5 = true := by decide +kernel
theorem ballot_from_60_41_25 : ballotOn 60 41 47 25 5 = true := by decide +kernel
theorem ballot_from_60_41_30 : ballotOn 60 41 47 30 5 = true := by decide +kernel
theorem ballot_from_60_41_35 : ballotOn 60 41 47 35 5 = true := by decide +kernel
theorem ballot_from_60_41_40 : ballotOn 60 41 47 40 5 = true := by decide +kernel
theorem ballot_from_60_41_45 : ballotOn 60 41 47 45 5 = true := by decide +kernel
theorem ballot_from_60_41_50 : ballotOn 60 41 47 50 5 = true := by decide +kernel
theorem ballot_from_60_41_55 : ballotOn 60 41 47 55 5 = true := by decide +kernel
theorem ballot_from_60_41_60 : ballotOn 60 41 47 60 5 = true := by decide +kernel
theorem ballot_from_60_41_65 : ballotOn 60 41 47 65 5 = true := by decide +kernel
theorem ballot_from_60_41_70 : ballotOn 60 41 47 70 5 = true := by decide +kernel
theorem ballot_from_60_41_75 : ballotOn 60 41 47 75 5 = true := by decide +kernel
theorem ballot_from_60_41_80 : ballotOn 60 41 47 80 5 = true := by decide +kernel
theorem ballot_from_60_41_85 : ballotOn 60 41 47 85 5 = true := by decide +kernel
theorem ballot_from_60_41_90 : ballotOn 60 41 47 90 5 = true := by decide +kernel
theorem ballot_from_60_41_95 : ballotOn 60 41 47 95 5 = true := by decide +kernel
theorem ballot_from_60_41_100 : ballotOn 60 41 47 100 1 = true := by decide +kernel
theorem ballot_from_9_4 : ballotFrom 9 4 55 = true := by decide +kernel
theorem ballot_from_30_3 : ballotFrom 30 3 33 = true := by decide +kernel

/-! ### Not knowing which bloc will be the larger -/

/-- Refusing gives `q v_large + (1 − q) v_small`, allowing `q (1/2 + r²/2) + (1 − q)/2`. The
threshold is `qNum / slope` when `slope > 0`. -/
def slope (a b k : ℕ) : ℤ :=
  (k : ℤ) ^ 2 * den a b - 20000 * ((majNum a b k true : ℤ) - majNum a b k false)

def qNum (a b k : ℕ) : ℤ := 10000 * (2 * (majNum a b k false : ℤ) - den a b)

/-- Refusing is preferred for every chance q below 1. -/
def always (a b k : ℕ) : Bool := decide (slope a b k ≤ 0) || decide (slope a b k ≤ qNum a b k)

/-- The threshold rounds to `c/100`. -/
def thr (a b k : ℕ) (c : ℤ) : Bool :=
  decide (0 < slope a b k) && decide ((2 * c - 1) * slope a b k ≤ 200 * qNum a b k)
    && decide (200 * qNum a b k < (2 * c + 1) * slope a b k)

theorem threshold_5_4 :
    (always 5 4 50 && always 5 4 70 && thr 5 4 90 93 && thr 5 4 95 88 && thr 5 4 99 84) = true := by
  decide +kernel

theorem threshold_11_10 :
    (always 11 10 50 && thr 11 10 70 96 && thr 11 10 90 69 && thr 11 10 95 65 && thr 11 10 99 62)
      = true := by
  decide +kernel

theorem threshold_51_50 :
    (always 51 50 50 && thr 51 50 70 81 && thr 51 50 90 59 && thr 51 50 95 55 && thr 51 50 99 53)
      = true := by
  decide +kernel

theorem threshold_60_41 :
    (always 60 41 50 && always 60 41 70 && always 60 41 90 && always 60 41 95 && always 60 41 99)
      = true := by
  decide +kernel

end BlocsTables
