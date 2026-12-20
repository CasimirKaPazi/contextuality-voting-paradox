/-
  Eight voters on a double covering (*Four Levels of Obstruction in Social Choice*, Section 4;
  *Covers and Division*, Section 4), and with it the empirical model at eight voters that
  completes level 2 of the electorate scenario of `ElectorateScenario.lean`, for three
  alternatives, anonymous rules and the reading of p + p with one variable.

  The data (`tab8`, `cross`) is the rule by class of `scripts/consistency/complex_covers.py`,
  stored in `double_cover8_classes.csv` and `double_cover8_crosswise.csv`: every class without a
  Condorcet winner (size and the numbers of voters ranking a above b, b above c and c above a,
  coded as `ConsistencyExistence.key`) has two copies with a winner each (`look8`), and the 13
  pairs of classes in `cross` are joined crosswise, all others straight (`bitK`). A class with a
  Condorcet winner elects it on both copies (`Wk8`, `win_cond`). Here the data is only data; every
  property is checked. The table is a search tree, so that a look-up takes the kernel few steps.

  * `checkPair`, `checkN`, `check8`: a check in the kernel over all joins of classes of at most
    eight voters together, split by the sizes of the two parts. For every join and every class
    of it without a Condorcet winner taken as the anchor, both copies are consistent, each class
    taking copy i or 1 − i by the bit of its pair with the anchor (`okC`); and the bits of three
    classes of a join without a Condorcet winner add up to an even number. `check_join` states
    this for profiles. This is the consistent Condorcet extension on a double covering of the
    profiles; in the join of p with itself both parts are the same copy.
  * `model8`: in every join context, probability ½ on each of its two copies (`G`), taken
    relative to a profile of the context without a Condorcet winner (`copyOf`).
  * `model8_model`: it is an empirical model of the electorate scenario for every n ≤ 8. Each
    copy is admissible (`adm_G`); two contexts give the same pair of copies on their intersection
    up to exchanging them (`shift`), by the parity of the bits (`tri`), so the marginals agree.
  * `level2`: at eight voters the electorate scenario is at level 2, with
    `ElectorateScenario.no_global`.

  * `checkPart`, `G_part`: **participation on both copies**: a voter who joins an electorate never makes the winner worse
    for that voter, in either copy. The electorate p, the voter and p with the voter form a join, so this is a further
    condition on the same contexts. `model8_part`: so every assignment that the model at eight voters gives a
    positive probability satisfies participation.

  That two copies are needed, since there is no deterministic rule, is `ElectorateScenario.no_global`. The check is the
  definition of the covering by classes; that it is a covering of the complex of contexts is the parity condition: in a
  join of three profiles without a Condorcet winner the crosswise pairs are none or two.

  Not here: that no rule by class has fewer than 13 crosswise pairs, which is computed
  (`scripts/consistency/double_cover8_fewest.py`).
-/

module

public import Consistency.ElectorateScenario

@[expose] public section

open Finset Scenarios ConsistencyCertificates ConsistencyExistence ElectorateScenario

namespace DoubleCover8

/-! ### The data -/

/-- A search tree: a class code with the winners of copy 0 and copy 1, the smaller codes and the larger ones. -/
inductive Tab
  | o
  | n (k : ℕ) (w0 w1 : Fin 3) (l r : Tab)

open Tab in
set_option maxRecDepth 10000 in
/-- For each class without a Condorcet winner (as its code `key`), the winners of copy 0 and copy 1. -/
def tab8 : Tab :=
  n 2564 1 2 (n 1723 1 1 (n 1014 1 1 (n 812 0 0 (n 294 2 1 (n 193 2 1 (n 101 2 1 (n 92 1 1 o o) (n 184 1 1 o o))
  (n 276 1 1 (n 202 2 1 o o) (n 285 1 1 o o))) (n 386 2 1 (n 368 1 1 (n 303 2 1 o o) (n 377 1 1 o o)) (n 404 2 1
  (n 395 2 1 o o) (n 740 2 2 o o)))) (n 913 1 1 (n 832 2 2 (n 822 1 0 (n 821 1 2 o o) (n 830 2 2 o o)) (n 902 1
  1 (n 893 1 1 o o) (n 904 1 1 o o))) (n 931 2 1 (n 922 1 2 (n 914 1 2 o o) (n 924 2 2 o o)) (n 1005 1 1 (n 996
  1 1 o o) (n 1006 1 1 o o))))) (n 1572 2 2 (n 1124 2 1 (n 1088 1 1 (n 1023 2 1 (n 1016 2 2 o o) (n 1032 2 1 o
  o)) (n 1106 1 1 (n 1097 1 1 o o) (n 1115 1 1 o o))) (n 1550 0 0 (n 1469 2 2 (n 1133 2 1 o o) (n 1480 2 2 o o))
  (n 1561 2 2 (n 1552 0 0 o o) (n 1562 0 0 o o)))) (n 1651 2 2 (n 1641 0 2 (n 1633 0 0 (n 1624 0 0 o o) (n 1634
  1 0 o o)) (n 1643 1 0 (n 1642 1 2 o o) (n 1644 1 0 o o))) (n 1664 2 2 (n 1654 2 2 (n 1653 2 2 o o) (n 1660 2 2
  o o)) (n 1714 1 0 (n 1705 1 0 o o) (n 1716 1 1 o o)))))) (n 2380 2 2 (n 1826 1 1 (n 1745 2 2 (n 1734 1 2 (n
  1726 1 1 (n 1725 1 1 o o) (n 1732 1 1 o o)) (n 1736 1 2 (n 1735 1 2 o o) (n 1743 1 2 o o))) (n 1795 1 1 (n
  1761 2 2 (n 1752 2 2 o o) (n 1786 1 1 o o)) (n 1808 1 1 (n 1804 1 1 o o) (n 1817 1 1 o o)))) (n 2292 0 0 (n
  1862 2 1 (n 1844 2 1 (n 1835 1 2 o o) (n 1853 2 2 o o)) (n 2220 2 2 (n 2209 2 2 o o) (n 2290 0 2 o o))) (n
  2364 0 0 (n 2302 2 0 (n 2301 2 2 o o) (n 2312 2 2 o o)) (n 2373 0 0 (n 2371 0 0 o o) (n 2374 0 0 o o))))) (n
  2471 1 2 (n 2452 0 0 (n 2393 2 2 (n 2383 0 2 (n 2382 0 2 o o) (n 2384 0 0 o o)) (n 2445 0 0 (n 2436 0 0 o o)
  (n 2446 0 0 o o))) (n 2462 0 2 (n 2455 1 0 (n 2454 0 0 o o) (n 2456 1 0 o o)) (n 2464 1 2 (n 2463 1 2 o o) (n
  2465 1 0 o o)))) (n 2535 1 0 (n 2490 2 2 (n 2474 2 2 (n 2472 1 2 o o) (n 2481 2 2 o o)) (n 2526 1 0 (n 2517 0
  0 o o) (n 2528 1 1 o o))) (n 2546 1 1 (n 2543 0 0 (n 2537 1 1 o o) (n 2544 1 0 o o)) (n 2555 1 2 (n 2553 1 1 o
  o) (n 2562 1 1 o o))))))) (n 3455 1 1 (n 3210 2 2 (n 3019 0 2 (n 2634 1 1 (n 2598 1 1 (n 2582 2 2 (n 2573 1 2
  o o) (n 2591 2 2 o o)) (n 2616 1 1 (n 2607 1 1 o o) (n 2625 1 1 o o))) (n 2706 1 1 (n 2688 1 1 (n 2679 1 1 o
  o) (n 2697 1 1 o o)) (n 2949 2 2 (n 2938 2 2 o o) (n 2960 2 2 o o)))) (n 3122 2 2 (n 3100 0 0 (n 3032 0 0 (n
  3030 2 2 o o) (n 3041 2 2 o o)) (n 3111 0 2 (n 3104 0 0 o o) (n 3113 0 0 o o))) (n 3192 0 0 (n 3185 0 0 (n
  3176 0 0 o o) (n 3191 0 2 o o)) (n 3201 2 2 (n 3194 0 0 o o) (n 3203 0 2 o o))))) (n 3338 0 0 (n 3284 1 2 (n
  3273 0 0 (n 3257 0 0 (n 3248 0 0 o o) (n 3266 0 0 o o)) (n 3282 0 2 (n 3275 0 0 o o) (n 3283 0 2 o o))) (n
  3302 2 2 (n 3293 1 2 (n 3292 1 2 o o) (n 3301 2 2 o o)) (n 3320 2 2 (n 3311 2 2 o o) (n 3329 0 0 o o)))) (n
  3383 1 1 (n 3364 1 0 (n 3354 0 0 (n 3347 1 0 o o) (n 3356 1 0 o o)) (n 3373 1 1 (n 3365 1 0 o o) (n 3374 1 1 o
  o))) (n 3428 1 0 (n 3410 1 0 (n 3392 1 1 o o) (n 3419 1 0 o o)) (n 3445 1 0 (n 3437 1 0 o o) (n 3446 1 1 o
  o)))))) (n 4112 1 2 (n 3770 2 2 (n 3572 1 1 (n 3509 1 1 (n 3491 1 1 (n 3464 1 1 o o) (n 3500 1 1 o o)) (n 3527
  1 1 (n 3518 1 1 o o) (n 3536 1 1 o o))) (n 3608 1 1 (n 3590 1 1 (n 3581 1 1 o o) (n 3599 1 1 o o)) (n 3689 2 2
  (n 3678 2 2 o o) (n 3759 0 2 o o)))) (n 4013 0 0 (n 3930 2 2 (n 3851 0 2 (n 3840 0 2 o o) (n 3921 0 0 o o)) (n
  4002 0 0 (n 3932 0 2 o o) (n 4012 0 2 o o))) (n 4040 2 2 (n 4022 2 2 (n 4021 2 2 o o) (n 4031 2 2 o o)) (n
  4094 0 0 (n 4093 0 0 o o) (n 4103 0 2 o o))))) (n 4823 0 0 (n 4569 0 0 (n 4407 2 2 (n 4184 0 0 (n 4175 0 0 o
  o) (n 4256 0 0 o o)) (n 4488 0 2 (n 4418 2 2 o o) (n 4499 2 2 o o))) (n 4741 0 0 (n 4650 0 0 (n 4580 0 2 o o)
  (n 4661 0 2 o o)) (n 4751 2 2 (n 4742 0 0 o o) (n 4760 2 2 o o)))) (n 5480 2 2 (n 5228 0 2 (n 4904 0 0 (n 4832
  0 2 o o) (n 5147 2 2 o o)) (n 5390 0 0 (n 5309 0 2 o o) (n 5471 0 0 o o))) (n 6038 0 2 (n 5876 2 2 (n 5552 0 0
  o o) (n 5957 0 2 o o)) (n 6200 0 0 (n 6119 0 0 o o) o))))))

/-- The winner of a copy of a class in a search tree. -/
def Tab.find (k : ℕ) (i : Bool) : Tab → Fin 3
  | .o => 0
  | .n k' w0 w1 l r => if k = k' then (if i then w1 else w0) else if k < k' then l.find k i else r.find k i

/-- The classes joined crosswise to a class, each of the 13 pairs listed once; all other pairs are joined straight. -/
def cross (k : ℕ) : List ℕ :=
  if k = 822 then [922, 1705, 1714, 1844]
  else if k = 1641 then [922, 2290, 3019, 1844]
  else if k = 193 then [2573]
  else if k = 904 then [1835]
  else if k = 922 then [1844]
  else if k = 931 then [1835]
  else if k = 2380 then [2573]
  else []

/-! ### The rule on the copies -/

/-- The winner of a copy of a class without a Condorcet winner, from the table. -/
def look8 (k : ℕ) (i : Bool) : Fin 3 := tab8.find k i

/-- The margins of a class code. -/
def mA (k : ℕ) : ℤ := 2 * (k / 729 : ℕ) - (k % 9 : ℕ)
def mB (k : ℕ) : ℤ := 2 * (k / 81 % 9 : ℕ) - (k % 9 : ℕ)
def mC (k : ℕ) : ℤ := 2 * (k / 9 % 9 : ℕ) - (k % 9 : ℕ)

/-- The class has no Condorcet winner. -/
def freeK (k : ℕ) : Bool :=
  !(decide (0 < mA k ∧ mC k < 0) || decide (0 < mB k ∧ mA k < 0) || decide (0 < mC k ∧ mB k < 0))

/-- The winner of copy `i` of a class: the Condorcet winner if there is one (both copies),
otherwise the table. -/
def Wk8 (k : ℕ) (i : Bool) : Fin 3 := if freeK k then look8 k i else Wk k

/-- The bit of a pair of classes: crosswise or straight. -/
def bitK (k1 k2 : ℕ) : Bool := (cross k1).elem k2 || (cross k2).elem k1

/-- The anchor of a join: the first of its classes without a Condorcet winner. -/
def anchorK (k1 k2 k3 : ℕ) : ℕ := if freeK k1 then k1 else if freeK k2 then k2 else k3

/-- Consistency of a join with copies `c1`, `c2`, `c3` of its three classes. -/
def okC (k1 k2 : ℕ) (c1 c2 c3 : Bool) : Bool :=
  Wk8 k1 c1 != Wk8 k2 c2 || Wk8 (k1 + k2) c3 == Wk8 k1 c1

/-- The check of one join of classes k1, k2, k1 + k2:
* if every class has a Condorcet winner, the copies with equal index are consistent;
* relative to every class without a Condorcet winner (the anchor), both copies are consistent,
  each class taking copy i or 1 − i by the bit of its pair with the anchor;
* the bits of any three classes of the join without a Condorcet winner add up to an even
  number. -/
def checkPair (k1 k2 : ℕ) : Bool :=
  let ks := [k1, k2, k1 + k2]
  (ks.any freeK || [false, true].all fun i => okC k1 k2 i i i) &&
  ks.all (fun ka => !freeK ka || [false, true].all fun i =>
    okC k1 k2 (xor i (bitK ka k1)) (xor i (bitK ka k2)) (xor i (bitK ka (k1 + k2)))) &&
  ks.all (fun x => ks.all fun y => ks.all fun z =>
    !(freeK x && freeK y && freeK z) || bitK x z == xor (bitK x y) (bitK y z))

/-- The check over all pairs of classes of n1 and n2 voters. -/
def checkN (n1 n2 : ℕ) : Bool :=
  (classes n1).all fun k1 => (classes n2).all fun k2 => checkPair k1 k2

set_option maxRecDepth 100000 in
lemma c11 : checkN 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c12 : checkN 1 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c13 : checkN 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c14 : checkN 1 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c15 : checkN 1 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c16 : checkN 1 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c17 : checkN 1 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c21 : checkN 2 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c22 : checkN 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c23 : checkN 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c24 : checkN 2 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c25 : checkN 2 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c26 : checkN 2 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c31 : checkN 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c32 : checkN 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c33 : checkN 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c34 : checkN 3 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c35 : checkN 3 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c41 : checkN 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c42 : checkN 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c43 : checkN 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c44 : checkN 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c51 : checkN 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c52 : checkN 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c53 : checkN 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c61 : checkN 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c62 : checkN 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c71 : checkN 7 1 = true := by decide +kernel

lemma check8 (n1 n2 : ℕ) (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h : n1 + n2 ≤ 8) :
    checkN n1 n2 = true := by
  have : n1 ≤ 7 := by omega
  have : n2 ≤ 7 := by omega
  interval_cases n1 <;> interval_cases n2 <;> first | omega | simp only [c11, c12, c13, c14, c15, c16, c17, c21, c22, c23, c24, c25, c26, c31, c32, c33, c34, c35, c41, c42, c43, c44, c51, c52, c53, c61, c62, c71]

/-- The check of every join of non-empty electorates of at most eight voters together. -/
lemma checkPair_of (p q : Prof) (hp : 0 < size p) (hq : 0 < size q) (hs : size (p + q) ≤ 8) :
    checkPair (key p) (key q) = true := by
  have hsz : size (p + q) = size p + size q := by simp [size]; ring
  have h := check8 (size p) (size q) hp hq (by omega)
  unfold checkN at h
  exact List.all_eq_true.1 (List.all_eq_true.1 h (key p) (key_mem p)) (key q) (key_mem q)

/-- The check of participation over all classes of n voters, all rankings of the voter who joins and both copies. -/
def checkPart (n : ℕ) : Bool :=
  (classes n).all fun k => (List.finRange 6).all fun v => [false, true].all fun i =>
    decide (rk v (Wk8 (k + oneK v) (xor i (bitK k (k + oneK v)))) ≤ rk v (Wk8 k i))

set_option maxRecDepth 100000 in
lemma part1 : checkPart 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma part2 : checkPart 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma part3 : checkPart 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma part4 : checkPart 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma part5 : checkPart 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma part6 : checkPart 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma part7 : checkPart 7 = true := by decide +kernel

/-- Participation on the copies of an electorate with and without the voter. -/
lemma part_of (p : Prof) (v : Fin 6) (hp : 0 < size p) (hs : size p ≤ 7) (i : Bool) :
    rk v (Wk8 (key p + oneK v) (xor i (bitK (key p) (key p + oneK v)))) ≤ rk v (Wk8 (key p) i) := by
  have h : checkPart (size p) = true := by
    generalize size p = n at hp hs
    interval_cases n <;> simp only [part1, part2, part3, part4, part5, part6, part7]
  unfold checkPart at h
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h (key p) (key_mem p)) v
    (List.mem_finRange v)) i (by cases i <;> simp)
  exact of_decide_eq_true h2

/-! ### Facts about the rule on the copies -/

/-- A class with a Condorcet winner. -/
lemma free_false_of_cw (p : Prof) (h : size p ≤ 8) {x : Fin 3} (hx : CW p x) :
    freeK (key p) = false := by
  obtain ⟨d1, d2, d3, d4⟩ := key_dec p h
  have e1 := pref01 p; have e2 := pref10 p; have e3 := pref12 p
  have e4 := pref21 p; have e5 := pref20 p; have e6 := pref02 p
  have hs : size p = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 := rfl
  have key3 : (0 < mA (key p) ∧ mC (key p) < 0) ∨ (0 < mB (key p) ∧ mA (key p) < 0) ∨
      (0 < mC (key p) ∧ mB (key p) < 0) := by
    unfold mA mB mC
    rw [d1, d2, d3, d4]
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) x with rfl | rfl | rfl
    · have := hx 1 (by decide); have := hx 2 (by decide); left; omega
    · have := hx 0 (by decide); have := hx 2 (by decide); right; left; omega
    · have := hx 0 (by decide); have := hx 1 (by decide); right; right; omega
  unfold freeK
  rcases key3 with h | h | h <;> simp [h]

/-- Both copies of a profile with a Condorcet winner elect it. -/
lemma win_cond (p : Prof) (h : size p ≤ 8) {x : Fin 3} (hx : CW p x) (i : Bool) :
    Wk8 (key p) i = x := by
  simp only [Wk8, free_false_of_cw p h hx, Bool.false_eq_true, ite_false]
  rw [← W7_key p h]
  exact W7_cond 8 p x h hx

lemma Wk8_const {k : ℕ} (h : freeK k = false) (i j : Bool) : Wk8 k i = Wk8 k j := by
  simp [Wk8, h]

/-- What the check says about one join. -/
lemma check_join (p q : Prof) (hp : 0 < size p) (hq : 0 < size q) (hs : size (p + q) ≤ 8) :
    let ks := [key p, key q, key p + key q]
    ((∀ k ∈ ks, freeK k = false) → ∀ i, okC (key p) (key q) i i i = true) ∧
    (∀ ka ∈ ks, freeK ka = true → ∀ i, okC (key p) (key q) (xor i (bitK ka (key p)))
      (xor i (bitK ka (key q))) (xor i (bitK ka (key p + key q))) = true) ∧
    (∀ x ∈ ks, ∀ y ∈ ks, ∀ z ∈ ks, freeK x = true → freeK y = true → freeK z = true →
      bitK x z = xor (bitK x y) (bitK y z)) := by
  have h := checkPair_of p q hp hq hs
  simp only [checkPair, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun hnone i => ?_, fun ka hka hf i => ?_, fun x hx y hy z hz fx fy fz => ?_⟩
  · rcases h1 with ⟨k, hk, hfk⟩ | h1
    · exact absurd hfk (by rw [hnone k hk]; simp)
    · cases i
      · exact h1 false (by simp)
      · exact h1 true (by simp)
  · rcases h2 ka hka with h | h
    · exact absurd hf (by rw [h]; simp)
    · cases i
      · exact h false (by simp)
      · exact h true (by simp)
  · rcases h3 x hx y hy z hz with h | h
    · exfalso
      rcases h with (h | h) | h <;> simp_all
    · exact h

/-! ### The model at eight voters -/

section Model

variable {n : ℕ}

/-- The bit of two variables, by their classes. -/
def bitP (a v : V n) : Bool := bitK (key a.1) (key v.1)

/-- A variable without a Condorcet winner. -/
def freeP (v : V n) : Prop := freeK (key v.1) = true

open Classical in
/-- The copy of `v` that goes with copy `i` of a context: relative to a profile of the context
without a Condorcet winner, if there is one. -/
noncomputable def copyOf (c : Finset (V n)) (i : Bool) (v : V n) : Bool :=
  if h : ∃ a ∈ c, freeP a then xor i (bitP h.choose v) else i

/-- The winners of copy `i` of a context. -/
noncomputable def G (c : Finset (V n)) (i : Bool) (v : V n) : Fin 3 := Wk8 (key v.1) (copyOf c i v)

/-- **The model at eight voters**: in every context, probability ½ on each of its two copies. -/
noncomputable def model8 (c : Finset (V n)) (ρ : Loc (V n) (Fin 3)) : ℝ :=
  (if ρ = ofGlobal c (G c false) then 1 / 2 else 0) + (if ρ = ofGlobal c (G c true) then 1 / 2 else 0)

lemma key_mem_ks {p q r v : V n} (hr : r.1 = p.1 + q.1) (hv : v ∈ ({p, q, r} : Finset (V n))) :
    key v.1 ∈ [key p.1, key q.1, key p.1 + key q.1] := by
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [hr, key_add]

/-- The parity relation inside a context. -/
lemma tri (hn : n ≤ 8) {c : Finset (V n)} (hc : c ∈ (scen n).ctx) {x y z : V n} (hx : x ∈ c) (hy : y ∈ c)
    (hz : z ∈ c) (fx : freeP x) (fy : freeP y) (fz : freeP z) :
    bitP x z = xor (bitP x y) (bitP y z) := by
  obtain ⟨p, q, r, hr, rfl⟩ := mem_ctx.mp hc
  exact (check_join p.1 q.1 p.2.1 q.2.1 (by rw [← hr]; exact r.2.2.trans hn)).2.2 _ (key_mem_ks hr hx) _
    (key_mem_ks hr hy) _ (key_mem_ks hr hz) fx fy fz

lemma xor_shift (i x y z w : Bool) : xor i (xor x z) = xor (xor i (xor x w)) (xor w z) := by
  cases i <;> cases x <;> cases y <;> cases z <;> cases w <;> rfl

/-- Two contexts give the same pair of copies on their intersection, up to exchanging them. -/
lemma shift (hn : n ≤ 8) {c c' : Finset (V n)} (hc : c ∈ (scen n).ctx) (hc' : c' ∈ (scen n).ctx) :
    ∃ s : Bool, ∀ v ∈ c ∩ c', ∀ i, G c i v = G c' (xor i s) v := by
  by_cases hu : ∃ u ∈ c ∩ c', freeP u
  · obtain ⟨u, hu, fu⟩ := hu
    rw [mem_inter] at hu
    have ha : ∃ a ∈ c, freeP a := ⟨u, hu.1, fu⟩
    have ha' : ∃ a ∈ c', freeP a := ⟨u, hu.2, fu⟩
    refine ⟨xor (bitP ha.choose u) (bitP ha'.choose u), fun v hv i => ?_⟩
    rw [mem_inter] at hv
    unfold G copyOf
    rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha')]
    by_cases fv : freeP v
    · rw [tri hn hc ha.choose_spec.1 hu.1 hv.1 ha.choose_spec.2 fu fv,
        tri hn hc' ha'.choose_spec.1 hu.2 hv.2 ha'.choose_spec.2 fu fv]
      congr 1
      cases i <;> cases bitP ha.choose u <;> cases bitP ha'.choose u <;> cases bitP u v <;> rfl
    · exact Wk8_const (by simpa [freeP] using fv) _ _
  · push Not at hu
    refine ⟨false, fun v hv i => Wk8_const (by simpa [freeP] using hu v hv) _ _⟩

lemma marg_model8 (c T : Finset (V n)) (hT : T ⊆ c) (τ : Loc (V n) (Fin 3)) :
    marg (model8 c) T τ = (if ofGlobal T (G c false) = τ then 1 / 2 else 0) +
      (if ofGlobal T (G c true) = τ then 1 / 2 else 0) := by
  have hr : ∀ i, restr T (ofGlobal c (G c i)) = ofGlobal T (G c i) := by
    intro i; rw [restr_ofGlobal, inter_eq_left.mpr hT]
  unfold marg model8
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and, hr]

/-- Each copy of a context is admissible. -/
lemma adm_G (hn : n ≤ 8) {c : Finset (V n)} (i : Bool) :
    (scen n).adm c (ofGlobal c (G c i)) := by
  refine ⟨fun r hr x y hcw hy => ?_, fun p q r hr hcq x hp hq => ?_⟩
  · rw [ofG_mem _ hr, Option.some.injEq] at hy
    rw [← hy]
    exact win_cond r.1 (r.2.2.trans hn) hcw _
  · have hpm : p ∈ c := by rw [hcq]; simp
    have hqm : q ∈ c := by rw [hcq]; simp
    have hrm : r ∈ c := by rw [hcq]; simp
    rw [ofG_mem _ hpm, Option.some.injEq] at hp
    rw [ofG_mem _ hqm, Option.some.injEq] at hq
    rw [ofG_mem _ hrm, Option.some.injEq]
    have hk : key r.1 = key p.1 + key q.1 := by rw [hr, key_add]
    have J := check_join p.1 q.1 p.2.1 q.2.1 (by rw [← hr]; exact r.2.2.trans hn)
    have hok : okC (key p.1) (key q.1) (copyOf c i p) (copyOf c i q) (copyOf c i r) = true := by
      unfold copyOf
      by_cases ha : ∃ a ∈ c, freeP a
      · simp only [ha, dite_true, bitP, hk]
        exact J.2.1 _ (key_mem_ks hr (hcq ▸ ha.choose_spec.1)) ha.choose_spec.2 i
      · simp only [ha, dite_false]
        refine J.1 (fun k hk' => ?_) i
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
        push Not at ha
        rcases hk' with rfl | rfl | rfl
        · simpa [freeP] using ha p hpm
        · simpa [freeP] using ha q hqm
        · rw [← hk]; simpa [freeP] using ha r hrm
    unfold okC at hok
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok
    unfold G at hp hq ⊢
    rw [hk]
    rw [← hp]
    exact hok.resolve_left (not_not.mpr (hp.trans hq.symm))

/-- **The model at eight voters** is an empirical model of the electorate scenario. -/
theorem model8_model (hn : n ≤ 8) : Model (scen n) model8 where
  nonneg c ρ := by unfold model8; split_ifs <;> norm_num
  total c _ := by
    unfold model8
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, ite_true]
    norm_num
  supp c hc ρ h := by
    unfold model8 at h
    by_cases h0 : ρ = ofGlobal c (G c false)
    · exact ⟨by rw [h0]; exact adm_G hn false, _, h0⟩
    · by_cases h1 : ρ = ofGlobal c (G c true)
      · exact ⟨by rw [h1]; exact adm_G hn true, _, h1⟩
      · simp [h0, h1] at h
  compat c hc c' hc' τ := by
    obtain ⟨s, hs⟩ := shift hn hc hc'
    rw [marg_model8 c _ inter_subset_left, marg_model8 c' _ inter_subset_right]
    have e : ∀ i, ofGlobal (c ∩ c') (G c i) = ofGlobal (c ∩ c') (G c' (xor i s)) := by
      intro i
      funext v
      simp only [ofGlobal]
      split_ifs with hv
      · rw [hs v hv i]
      · rfl
    rw [e, e]
    cases s
    · rfl
    · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
      ring

/-- **Participation on both copies.** In every context that holds an electorate and the same electorate with one more
voter, neither copy makes the winner worse for that voter. -/
theorem G_part (hn : n ≤ 8) {c : Finset (V n)} (hc : c ∈ (scen n).ctx) {p r : V n} (hp : p ∈ c) (hr : r ∈ c)
    {v : Fin 6} (h : r.1 = p.1 + one v) (i : Bool) : rk v (G c i r) ≤ rk v (G c i p) := by
  have hk : key r.1 = key p.1 + oneK v := by rw [h, key_add, key_one]
  have hs : size p.1 ≤ 7 := by
    have h1 : size r.1 = size p.1 + 1 := by
      rw [h]; fin_cases v <;> simp [size, one] <;> ring
    have := r.2.2
    omega
  have e := part_of p.1 v p.2.1 hs (copyOf c i p)
  rw [← hk] at e
  unfold G
  by_cases fp : freeP p
  · by_cases fr : freeP r
    · have ha : ∃ a ∈ c, freeP a := ⟨p, hp, fp⟩
      have s : copyOf c i r = xor (copyOf c i p) (bitK (key p.1) (key r.1)) := by
        unfold copyOf
        rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha),
          tri hn hc ha.choose_spec.1 hp hr ha.choose_spec.2 fp fr, ← Bool.xor_assoc]
        rfl
      rw [s]; exact e
    · rwa [Wk8_const (by simpa [freeP] using fr) (copyOf c i r)]
  · have e := part_of p.1 v p.2.1 hs (xor (copyOf c i r) (bitK (key p.1) (key r.1)))
    rw [← hk, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e
    rwa [Wk8_const (by simpa [freeP] using fp) (copyOf c i p)]

/-- **The model at eight voters satisfies participation**: so does every assignment with a positive probability. -/
theorem model8_part (hn : n ≤ 8) {c : Finset (V n)} (hc : c ∈ (scen n).ctx) {ρ : Loc (V n) (Fin 3)}
    (hρ : model8 c ρ ≠ 0) {p r : V n} (hp : p ∈ c) (hr : r ∈ c) {v : Fin 6} (h : r.1 = p.1 + one v) {x y : Fin 3}
    (hx : ρ p = some x) (hy : ρ r = some y) : rk v y ≤ rk v x := by
  have : ∃ i, ρ = ofGlobal c (G c i) := by
    by_contra hne
    push Not at hne
    exact hρ (by unfold model8; rw [ite_eq_right (hne false), ite_eq_right (hne true), add_zero])
  obtain ⟨i, rfl⟩ := this
  rw [ofG_mem _ hp, Option.some.injEq] at hx
  rw [ofG_mem _ hr, Option.some.injEq] at hy
  rw [← hx, ← hy]
  exact G_part hn hc hp hr h i

end Model

/-- **Eight voters: level 2.** The electorate scenario has an empirical model and no global
section. -/
theorem level2 : Level2 (scen 8) := ⟨⟨_, model8_model le_rfl⟩, no_global le_rfl⟩

end DoubleCover8
