/-
  *Consistency as an Extension Problem*, Section 3f, four alternatives: the existence side of the two thresholds for
  joins, by rules that are given by a formula.

  Encoding as in `FourAlternatives.lean`. The support of an alternative x is the least number of voters who rank x above
  another alternative; x is the Condorcet winner exactly if its support is more than half of the voters.

  * The lottery rule (`lottery`): a Condorcet winner has probability 1. Otherwise the alternatives with the largest
    support (the maximin winners) share evenly, with one exception: at four voters a single maximin winner that is tied
    with other alternatives in pairs has 3/4, and the rest goes to those with the largest support among the tied ones.
    The rule is neutral by its form: `va` is one function of the six pairwise counts as an alternative x sees them,
    with x first (`view`), and so one check of the join inequality serves all four alternatives.
  * `threshold_lot`: up to six voters this rule is a lottery, elects the Condorcet winner and satisfies the join
    inequality (J), and by `lot7` no rule does up to seven.
  * The deterministic rule (`black`): the Condorcet winner, and otherwise the Borda winner, ties broken in the order
    a, b, c, d (Black's rule).
  * `det4`: up to four voters it is consistent on joins: if two electorates elect x, so does their union.

  The kernel checks run over all six-tuples of counts that satisfy the triangle inequalities (`tuples`), which contain
  the counts of every profile (`view_mem`). For (J) only pairs matter in which one part gives x more than 1/2 and the
  other has x not as Condorcet winner (`join_nat`); these are about 133,000 (`checkJ`).

  Not here: rules that satisfy participation as well. Neither of these two does from three voters on; that such rules
  exist up to the same sizes is computed (`scripts/consistency/four_alternatives.py`). That no deterministic rule exists
  from five voters is computed only.
-/
module

public import Mathlib
public import Consistency.FourAlternatives

@[expose] public section

namespace FourAlternatives

/-! ### The rules on six counts -/

/-- Six counts ab, ac, ad, bc, bd, cd. -/
abbrev Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def min3 (x y z : ℕ) : ℕ := min x (min y z)

/-- The supports of the four alternatives. -/
def sa : Six → ℕ | (ab, ac, ad, _, _, _) => min3 ab ac ad
def sb (s : ℕ) : Six → ℕ | (ab, _, _, bc, bd, _) => min3 (s - ab) bc bd
def sc (s : ℕ) : Six → ℕ | (_, ac, _, bc, _, cd) => min3 (s - ac) (s - bc) cd
def sd (s : ℕ) : Six → ℕ | (_, _, ad, _, bd, cd) => min3 (s - ad) (s - bd) (s - cd)

/-- The part of 6 for the first of three alternatives, of which those marked `true` share, with supports a, b, c: those
with the largest support share evenly. -/
def part (t1 : Bool) (a : ℕ) (t2 : Bool) (b : ℕ) (t3 : Bool) (c : ℕ) : ℕ :=
  if t1 && (!t2 || b ≤ a) && (!t3 || c ≤ a) then
    6 / (1 + (if t2 && a == b then 1 else 0) + (if t3 && a == c then 1 else 0)) else 0

/-- The probability of the first alternative, in 24ths. -/
def va (s : ℕ) : Six → ℕ
  | (ab, ac, ad, bc, bd, cd) =>
    let A := min3 ab ac ad
    let B := min3 (s - ab) bc bd
    let C := min3 (s - ac) (s - bc) cd
    let D := min3 (s - ad) (s - bd) (s - cd)
    let M := max (max A B) (max C D)
    if s < 2 * M then (if A = M then 24 else 0)
    else
      let k := (if A = M then 1 else 0) + (if B = M then 1 else 0) + (if C = M then 1 else 0) + (if D = M then 1 else 0)
      if s = 4 ∧ k = 1 then
        if A = M then (if ab = 2 ∨ ac = 2 ∨ ad = 2 then 18 else 24)
        else if B = M then part (ab == 2) A (bc == 2) C (bd == 2) D
        else if C = M then part (ac == 2) A (bc == 2) B (cd == 2) D
        else part (ad == 2) A (bd == 2) B (cd == 2) C
      else if A = M then 24 / k else 0

/-- The counts as the second alternative sees them. -/
def turn (s : ℕ) : Six → Six | (ab, ac, ad, bc, bd, cd) => (bc, bd, s - ab, cd, s - ac, s - ad)

def add6 : Six → Six → Six
  | (a, b, c, d, e, f), (a', b', c', d', e', f') => (a + a', b + b', c + c', d + d', e + e', f + f')

/-- The triangle inequalities for three alternatives, with the counts of xy, yz and xz. -/
def tri (s xy yz xz : ℕ) : Bool := xz ≤ xy + yz && xy + yz ≤ xz + s

/-- All six-tuples up to s with the triangle inequalities and the first count ab. -/
def tuplesAt (s ab : ℕ) : List Six :=
  (List.range (s + 1)).flatMap fun ac => (List.range (s + 1)).flatMap fun ad =>
    ((List.range (s + 1)).filter fun bc => tri s ab bc ac).flatMap fun bc =>
      ((List.range (s + 1)).filter fun bd => tri s ab bd ad).flatMap fun bd =>
        ((List.range (s + 1)).filter fun cd => tri s ac cd ad && tri s bc cd bd).map fun cd => (ab, ac, ad, bc, bd, cd)

def tuples (s : ℕ) : List Six := (List.range (s + 1)).flatMap (tuplesAt s)

lemma mem_tuples {s ab ac ad bc bd cd : ℕ} (h1 : ab ≤ s) (h2 : ac ≤ s) (h3 : ad ≤ s) (h4 : bc ≤ s) (h5 : bd ≤ s)
    (h6 : cd ≤ s) (t1 : tri s ab bc ac) (t2 : tri s ab bd ad) (t3 : tri s ac cd ad) (t4 : tri s bc cd bd) :
    (ab, ac, ad, bc, bd, cd) ∈ tuples s := by
  simp only [tuples, tuplesAt, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true]
  exact ⟨ab, by omega, ac, by omega, ad, by omega, bc, ⟨by omega, t1⟩, bd, ⟨by omega, t2⟩, cd, ⟨by omega, t3, t4⟩, rfl⟩

lemma of_mem_tuples {s ab ac ad bc bd cd : ℕ} (h : (ab, ac, ad, bc, bd, cd) ∈ tuples s) : ab ≤ s ∧ ac ≤ s ∧ ad ≤ s ∧
    bc ≤ s ∧ bd ≤ s ∧ cd ≤ s ∧ tri s ab bc ac ∧ tri s ab bd ad ∧ tri s ac cd ad ∧ tri s bc cd bd := by
  simp only [tuples, tuplesAt, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true,
    Prod.mk.injEq] at h
  obtain ⟨_, h1, _, h2, _, h3, _, ⟨h4, t1⟩, _, ⟨h5, t2⟩, _, ⟨h6, t3, t4⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, t1, t2, t3, t4⟩

/-! ### The checks -/

/-- The four probabilities have the sum 1. -/
def checkSum (s : ℕ) : Bool :=
  (tuples s).all fun c => va s c + va s (turn s c) + va s (turn s (turn s c)) + va s (turn s (turn s (turn s c))) == 24

/-- The join inequality, for parts of s and t voters of which the first gives more than 1/2 and has the first count
i. -/
def checkJ (s t i : ℕ) : Bool :=
  ((tuples t).filter fun d => 2 * sa d ≤ t && 0 < va t d).all fun d =>
    ((tuplesAt s i).filter fun c => 12 < va s c).all fun c => va s c + va t d ≤ 24 + va (s + t) (add6 c d)

/-- The winner of Black's rule, as a number. -/
def bl (s : ℕ) : Six → ℕ
  | (ab, ac, ad, bc, bd, cd) =>
    if s < 2 * min3 ab ac ad then 0
    else if s < 2 * min3 (s - ab) bc bd then 1
    else if s < 2 * min3 (s - ac) (s - bc) cd then 2
    else if s < 2 * min3 (s - ad) (s - bd) (s - cd) then 3
    else
      let A := ab + ac + ad
      let B := (s - ab) + bc + bd
      let C := (s - ac) + (s - bc) + cd
      let D := (s - ad) + (s - bd) + (s - cd)
      if B ≤ A ∧ C ≤ A ∧ D ≤ A then 0 else if C ≤ B ∧ D ≤ B then 1 else if D ≤ C then 2 else 3

/-- Consistency of Black's rule, for parts of s and t voters that elect w. -/
def checkB (w s t : ℕ) : Bool :=
  ((tuples s).filter fun c => bl s c == w).all fun c =>
    ((tuples t).filter fun d => bl t d == w).all fun d => bl (s + t) (add6 c d) == w

lemma sum_four : checkSum 4 = true := by decide +kernel

lemma j1 : ∀ s < 6, ∀ i < s + 1, checkJ s 1 i = true := by decide +kernel
lemma j12 : ∀ i < 2, checkJ 1 2 i = true := by decide +kernel
lemma j13 : ∀ i < 2, checkJ 1 3 i = true := by decide +kernel
lemma j14 : ∀ i < 2, checkJ 1 4 i = true := by decide +kernel
lemma j15 : ∀ i < 2, checkJ 1 5 i = true := by decide +kernel
lemma j22 : ∀ i < 3, checkJ 2 2 i = true := by decide +kernel
lemma j23 : ∀ i < 3, checkJ 2 3 i = true := by decide +kernel
lemma j24 : ∀ i < 3, checkJ 2 4 i = true := by decide +kernel
lemma j32 : ∀ i < 4, checkJ 3 2 i = true := by decide +kernel
lemma j33a : ∀ i < 3, checkJ 3 3 i = true := by decide +kernel
lemma j33b : checkJ 3 3 3 = true := by decide +kernel
lemma j42a : ∀ i < 3, checkJ 4 2 i = true := by decide +kernel
lemma j42b : checkJ 4 2 3 = true := by decide +kernel
lemma j42c : checkJ 4 2 4 = true := by decide +kernel

lemma joins_all {s t i : ℕ} (hs : 0 < s) (ht : 0 < t) (hst : s + t ≤ 6) (hi : i < s + 1) : checkJ s t i = true := by
  obtain rfl | ht1 : t = 1 ∨ 1 < t := by omega
  · exact j1 s (by omega) i hi
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 1 ∧ t = 2) ∨ (s = 1 ∧ t = 3) ∨ (s = 1 ∧ t = 4) ∨ (s = 1 ∧ t = 5) ∨
      (s = 2 ∧ t = 2) ∨ (s = 2 ∧ t = 3) ∨ (s = 2 ∧ t = 4) ∨ (s = 3 ∧ t = 2) ∨ (s = 3 ∧ t = 3) ∨ (s = 4 ∧ t = 2) := by
    omega
  · exact j12 i hi
  · exact j13 i hi
  · exact j14 i hi
  · exact j15 i hi
  · exact j22 i hi
  · exact j23 i hi
  · exact j24 i hi
  · exact j32 i hi
  · obtain h | rfl : i < 3 ∨ i = 3 := by omega
    exacts [j33a i h, j33b]
  · obtain h | rfl | rfl : i < 3 ∨ i = 3 ∨ i = 4 := by omega
    exacts [j42a i h, j42b, j42c]

lemma black_all : ∀ w < 4, ∀ s < 4, 0 < s → ∀ t < 5 - s, 0 < t → checkB w s t = true := by decide +kernel

/-! ### Counts of a profile -/

lemma size_eq (p : Prof) : size p = ∑ i, p i := (Fin.sum_univ_def _).symm

lemma pref_eq (p : Prof) (x y : Fin 4) : pref p x y = ∑ i, if rk i x < rk i y then p i else 0 :=
  (Fin.sum_univ_def _).symm

lemma size_add (p q : Prof) : size (p + q) = size p + size q := by
  simp only [size_eq, Pi.add_apply, Finset.sum_add_distrib]

lemma pref_add (p q : Prof) (x y : Fin 4) : pref (p + q) x y = pref p x y + pref q x y := by
  simp only [pref_eq, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

lemma rk_ne : ∀ i x y, x ≠ y → rk i x ≠ rk i y := by decide

lemma pref_swap (p : Prof) {x y : Fin 4} (h : x ≠ y) : pref p x y + pref p y x = size p := by
  simp only [pref_eq, size_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := rk_ne i x y h
  split_ifs <;> omega

lemma pref_tri (p : Prof) {x y z : Fin 4} (hxy : x ≠ y) (hyz : y ≠ z) :
    tri (size p) (pref p x y) (pref p y z) (pref p x z) = true := by
  simp only [tri, Bool.and_eq_true, decide_eq_true_eq, pref_eq, size_eq, ← Finset.sum_add_distrib]
  constructor <;>
  · refine Finset.sum_le_sum fun i _ => ?_
    have := rk_ne i x y hxy
    have := rk_ne i y z hyz
    split_ifs <;> omega

/-- The six counts as x sees them: x first, then the others in the order of the cycle. -/
def view (p : Prof) (x : Fin 4) : Six :=
  (pref p x (x + 1), pref p x (x + 2), pref p x (x + 3), pref p (x + 1) (x + 2), pref p (x + 1) (x + 3),
    pref p (x + 2) (x + 3))

lemma ne_shift : ∀ x : Fin 4, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x ≠ x + 3 ∧ x + 1 ≠ x + 2 ∧ x + 1 ≠ x + 3 ∧ x + 2 ≠ x + 3 := by
  decide

lemma view_mem (p : Prof) (x : Fin 4) : view p x ∈ tuples (size p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ne_shift x
  have b : ∀ {y z : Fin 4}, y ≠ z → pref p y z ≤ size p := fun h => by have := pref_swap p h; omega
  exact mem_tuples (b h1) (b h2) (b h3) (b h4) (b h5) (b h6) (pref_tri p h1 h4) (pref_tri p h1 h5) (pref_tri p h2 h6)
    (pref_tri p h4 h6)

lemma view_add (p q : Prof) (x : Fin 4) : view (p + q) x = add6 (view p x) (view q x) := by
  simp only [view, add6, pref_add]

lemma view_turn (p : Prof) (x : Fin 4) : view p (x + 1) = turn (size p) (view p x) := by
  obtain ⟨h1, h2, h3, -⟩ := ne_shift x
  have e : x + 1 + 1 = x + 2 ∧ x + 1 + 2 = x + 3 ∧ x + 1 + 3 = x := by revert x; decide
  have s1 := pref_swap p h1
  have s2 := pref_swap p h2
  have s3 := pref_swap p h3
  simp only [view, turn, e.1, e.2.1, e.2.2, Prod.mk.injEq, true_and]
  omega

/-- x is the Condorcet winner exactly if its support is more than half. -/
lemma cw_iff (p : Prof) (x : Fin 4) : CW p x ↔ size p < 2 * sa (view p x) := by
  obtain ⟨h1, h2, h3, -⟩ := ne_shift x
  have s1 := pref_swap p h1
  have s2 := pref_swap p h2
  have s3 := pref_swap p h3
  have all : ∀ y, y ≠ x → y = x + 1 ∨ y = x + 2 ∨ y = x + 3 := by clear s1 s2 s3 h1 h2 h3; revert x; decide
  simp only [view, sa, min3]
  constructor
  · intro h
    have := h _ h1.symm
    have := h _ h2.symm
    have := h _ h3.symm
    omega
  · intro h y hy
    rcases all y hy with rfl | rfl | rfl <;> omega

/-! ### The lottery rule -/

lemma va_win {s : ℕ} {c : Six} (h : s < 2 * sa c) : va s c = 24 := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := c
  simp only [sa] at h
  have hB : min3 (s - ab) bc bd < min3 ab ac ad := by unfold min3 at *; omega
  have hC : min3 (s - ac) (s - bc) cd < min3 ab ac ad := by unfold min3 at *; omega
  have hD : min3 (s - ad) (s - bd) (s - cd) < min3 ab ac ad := by unfold min3 at *; omega
  have hM : max (max (min3 ab ac ad) (min3 (s - ab) bc bd))
      (max (min3 (s - ac) (s - bc) cd) (min3 (s - ad) (s - bd) (s - cd))) = min3 ab ac ad := by omega
  simp only [va, hM, h, ite_true]

/-- The even share of the first of four numbers among the largest, for s voters. -/
def share (s A B C D : ℕ) : ℕ :=
  if s < 2 * max (max A B) (max C D) then (if A = max (max A B) (max C D) then 24 else 0)
  else if A = max (max A B) (max C D) then
    24 / ((if A = max (max A B) (max C D) then 1 else 0) + (if B = max (max A B) (max C D) then 1 else 0) +
      (if C = max (max A B) (max C D) then 1 else 0) + (if D = max (max A B) (max C D) then 1 else 0)) else 0

lemma share_sum {s A B C D : ℕ} (h1 : A + B ≤ s) (h2 : A + C ≤ s) (h3 : A + D ≤ s) (h4 : B + C ≤ s) (h5 : B + D ≤ s)
    (h6 : C + D ≤ s) : share s A B C D + share s B C D A + share s C D A B + share s D A B C = 24 := by
  have e1 : max (max B C) (max D A) = max (max A B) (max C D) := by omega
  have e2 : max (max C D) (max A B) = max (max A B) (max C D) := by omega
  have e3 : max (max D A) (max B C) = max (max A B) (max C D) := by omega
  have hM : A = max (max A B) (max C D) ∨ B = max (max A B) (max C D) ∨ C = max (max A B) (max C D) ∨
      D = max (max A B) (max C D) := by omega
  have hA : A ≤ max (max A B) (max C D) := by omega
  simp only [share, e1, e2, e3]
  generalize max (max A B) (max C D) = M at *
  by_cases a : A = M <;> by_cases b : B = M <;> by_cases c : C = M <;> by_cases d : D = M <;>
    simp only [a, b, c, d, ite_true, ite_false] at hM ⊢ <;> split_ifs <;> omega

lemma va_share {s : ℕ} (hs : s ≠ 4) (c : Six) : va s c = share s (sa c) (sb s c) (sc s c) (sd s c) := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := c
  simp only [va, share, sa, sb, sc, sd, hs, false_and, ite_false]
  rfl

lemma sup_turn {s : ℕ} {c : Six} (h : c ∈ tuples s) : sa (turn s c) = sb s c ∧ sb s (turn s c) = sc s c ∧
    sc s (turn s c) = sd s c ∧ sd s (turn s c) = sa c ∧ sa c + sb s c ≤ s ∧ sa c + sc s c ≤ s ∧ sa c + sd s c ≤ s ∧
    sb s c + sc s c ≤ s ∧ sb s c + sd s c ≤ s ∧ sc s c + sd s c ≤ s := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_mem_tuples h
  simp only [sa, sb, sc, sd, turn, min3]
  omega

lemma turn_bound {s : ℕ} {c : Six} (h : c ∈ tuples s) : turn s c ∈ tuples s := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, t1, t2, t3, t4⟩ := of_mem_tuples h
  simp only [tri, Bool.and_eq_true, decide_eq_true_eq] at t1 t2 t3 t4
  refine mem_tuples h4 h5 (by omega) h6 (by omega) (by omega) ?_ ?_ ?_ ?_ <;>
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq] <;> omega

lemma va_sum {s : ℕ} {c : Six} (h : c ∈ tuples s) :
    va s c + va s (turn s c) + va s (turn s (turn s c)) + va s (turn s (turn s (turn s c))) = 24 := by
  by_cases hs : s = 4
  · subst hs
    simpa using List.all_eq_true.1 sum_four c h
  obtain ⟨a1, b1, c1, d1, k1, k2, k3, k4, k5, k6⟩ := sup_turn h
  obtain ⟨a2, b2, c2, d2, -⟩ := sup_turn (turn_bound h)
  obtain ⟨a3, b3, c3, d3, -⟩ := sup_turn (turn_bound (turn_bound h))
  simp only [va_share hs, a3, b3, c3, d3, a2, b2, c2, d2, a1, b1, c1, d1]
  exact share_sum k1 k2 k3 k4 k5 k6

lemma sa_add (c d : Six) : sa c + sa d ≤ sa (add6 c d) := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := c
  obtain ⟨ab', ac', ad', bc', bd', cd'⟩ := d
  simp only [sa, add6, min3]
  omega

lemma add6_comm (c d : Six) : add6 c d = add6 d c := by
  simp only [add6, add_comm]

/-- The join inequality in 24ths. -/
lemma join_nat {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hst : s + t ≤ 6) {c d : Six} (hc : c ∈ tuples s)
    (hd : d ∈ tuples t) : va s c + va t d ≤ 24 + va (s + t) (add6 c d) := by
  have key : ∀ {s t : ℕ}, 0 < s → 0 < t → s + t ≤ 6 → ∀ {c d : Six}, c ∈ tuples s → d ∈ tuples t → 12 < va s c →
      2 * sa d ≤ t → va s c + va t d ≤ 24 + va (s + t) (add6 c d) := by
    intro s t hs ht hst c d hc hd h1 h2
    have b1 := va_sum hc
    rcases Nat.eq_zero_or_pos (va t d) with h0 | h0
    · omega
    obtain ⟨i, hi, hci⟩ := List.mem_flatMap.1 hc
    have h := List.all_eq_true.1 (joins_all hs ht hst (List.mem_range.1 hi)) d
      (List.mem_filter.2 ⟨hd, by simpa using ⟨h2, h0⟩⟩)
    simpa using List.all_eq_true.1 h c (List.mem_filter.2 ⟨hci, by simpa using h1⟩)
  have b1 := va_sum hc
  have b2 := va_sum hd
  by_cases wc : s < 2 * sa c <;> by_cases wd : t < 2 * sa d
  · have := sa_add c d
    rw [va_win (c := add6 c d) (by omega)]
    omega
  · exact key hs ht hst hc hd (by rw [va_win wc]; omega) (by omega)
  · have := key ht hs (by omega) hd hc (by rw [va_win wd]; omega) (by omega)
    rw [add6_comm, add_comm t s] at this
    omega
  · by_cases h1 : 12 < va s c
    · exact key hs ht hst hc hd h1 (by omega)
    by_cases h2 : 12 < va t d
    · have := key ht hs (by omega) hd hc h2 (by omega)
      rw [add6_comm, add_comm t s] at this
      omega
    omega

/-- The lottery rule. -/
noncomputable def lottery (p : Prof) (x : Fin 4) : ℝ := (va (size p) (view p x) : ℝ) / 24

theorem lottery_lot : Lot 6 lottery := fun p hp => by
  refine ⟨fun x => by unfold lottery; positivity, ?_⟩
  have h := va_sum (view_mem p 0)
  rw [← view_turn, ← view_turn, ← view_turn] at h
  have h' : (va (size p) (view p 0) : ℝ) + va (size p) (view p 1) + va (size p) (view p 2) + va (size p) (view p 3)
      = 24 := by exact_mod_cast h
  simp only [lottery, Fin.sum_univ_four]
  linarith

theorem lottery_cond (N : ℕ) : CondLot N lottery := fun p x _ h => by
  rw [lottery, va_win ((cw_iff p x).1 h)]
  norm_num

theorem lottery_cons : ConsLot 6 lottery := fun p q hp hq hN x => by
  rw [size_add] at hN
  have h := join_nat hp hq hN (view_mem p x) (view_mem q x)
  rw [← view_add, ← size_add] at h
  have h' : (va (size p) (view p x) : ℝ) + va (size q) (view q x) ≤ 24 + va (size (p + q)) (view (p + q) x) := by
    exact_mod_cast h
  unfold lottery
  linarith

/-- **Lotteries, four alternatives**: a rule that elects the Condorcet winner with probability 1 and satisfies the join
inequality exists up to six voters and not up to seven. -/
theorem threshold_lot :
    (∃ L : Prof → Fin 4 → ℝ, Lot 6 L ∧ CondLot 6 L ∧ ConsLot 6 L) ∧
      ¬ ∃ L : Prof → Fin 4 → ℝ, Lot 7 L ∧ CondLot 7 L ∧ ConsLot 7 L :=
  ⟨⟨lottery, lottery_lot, lottery_cond 6, lottery_cons⟩, lot7⟩

/-! ### The deterministic rule -/

lemma bl_lt (s : ℕ) (c : Six) : bl s c < 4 := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := c
  simp only [bl]
  split_ifs <;> omega

/-- Black's rule: the Condorcet winner, and otherwise the Borda winner, ties broken in the order a, b, c, d. -/
def black (p : Prof) : Fin 4 := ⟨bl (size p) (view p 0), bl_lt _ _⟩

lemma black_val (p : Prof) : (black p).val = bl (size p) (view p 0) := by rw [black]

lemma bl_win {s : ℕ} {c : Six} (h : c ∈ tuples s) : (s < 2 * sa c → bl s c = 0) ∧ (s < 2 * sb s c → bl s c = 1) ∧
    (s < 2 * sc s c → bl s c = 2) ∧ (s < 2 * sd s c → bl s c = 3) := by
  obtain ⟨-, -, -, -, k1, k2, k3, k4, k5, k6⟩ := sup_turn h
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := c
  simp only [sa, sb, sc, sd] at *
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [bl, ite_eq_left h]
  · rw [bl, ite_eq_right (by omega), ite_eq_left h]
  · rw [bl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  · rw [bl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

/-- The Condorcet winner is elected, at every size. -/
theorem black_cond (p : Prof) (x : Fin 4) (h : CW p x) : black p = x := by
  have m0 := view_mem p 0
  obtain ⟨a1, b1, c1, -⟩ := sup_turn m0
  obtain ⟨a2, b2, -⟩ := sup_turn (turn_bound m0)
  obtain ⟨a3, -⟩ := sup_turn (turn_bound (turn_bound m0))
  have e1 : view p 1 = turn (size p) (view p 0) := view_turn p 0
  have e2 : view p 2 = turn (size p) (view p 1) := view_turn p 1
  have e3 : view p 3 = turn (size p) (view p 2) := view_turn p 2
  obtain ⟨w0, w1, w2, w3⟩ := bl_win m0
  rw [cw_iff] at h
  apply Fin.ext
  rw [black_val]
  obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by clear h; revert x; decide
  · exact w0 h
  · exact w1 (by rwa [e1, a1] at h)
  · exact w2 (by rwa [e2, e1, a2, b1] at h)
  · exact w3 (by rwa [e3, e2, e1, a3, b2, c1] at h)

lemma bl_join {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hst : s + t ≤ 4) {c d : Six} (hc : c ∈ tuples s) (hd : d ∈ tuples t)
    (h : bl t d = bl s c) : bl (s + t) (add6 c d) = bl s c := by
  have h1 := black_all (bl s c) (bl_lt s c) s (by omega) hs t (by omega) ht
  rw [checkB, List.all_eq_true] at h1
  have h2 := h1 c (List.mem_filter.2 ⟨hc, beq_self_eq_true _⟩)
  rw [List.all_eq_true] at h2
  exact beq_iff_eq.1 (h2 d (List.mem_filter.2 ⟨hd, beq_iff_eq.2 h⟩))

/-- **Deterministic rules, four alternatives**: up to four voters Black's rule is consistent on joins. -/
theorem det4 {p q : Prof} (hp : 0 < size p) (hq : 0 < size q) (hN : size (p + q) ≤ 4) (h : black p = black q) :
    black (p + q) = black p := by
  rw [size_add] at hN
  have e := congrArg Fin.val h
  rw [black_val, black_val] at e
  apply Fin.ext
  rw [black_val, black_val, size_add, view_add]
  exact bl_join hp hq hN (view_mem p 0) (view_mem q 0) e.symm

end FourAlternatives
