/-
  The existence side of the thresholds of *Consistency as an Extension
  Problem* (`notes/consistency/consistency-as-extension.md`, Sections 3c and 3d), for
  deterministic rules: below eight voters a consistent Condorcet extension
  exists, for three alternatives and anonymous rules, and it can be chosen to
  satisfy participation as well. With `ConsistencyCertificates.det8` the
  threshold for joins is exactly eight voters.

  Encoding as in `ConsistencyCertificates.lean`: a profile counts the voters
  holding each of the six rankings abc, acb, bac, bca, cab, cba.

  * `W7`: the rule. It elects the Condorcet winner where there is one, and
    otherwise looks up its winner in a table (`tab`) of 137 entries, indexed
    by the three margins m_ab, m_bc, m_ca and the size of the electorate. The
    table was found by integer programming; here it is only data, and every
    property is checked.
  * `W7_cond`: it elects the Condorcet winner, on every electorate.
  * `W7_cons`: it is consistent on joins of non-empty electorates with union
    of up to seven voters (`checkJoin7`, a check over all pairs of classes in
    the kernel).
  * `W7_part`: it satisfies participation up to seven voters: a voter who
    joins never makes the winner worse for that voter (`checkPart`).
  * `threshold_det`: such a rule exists up to seven voters and none up to
    eight (`ConsistencyCertificates.det8`).

  The rule depends on a profile only through its class (`key`): the numbers
  of voters ranking a above b, b above c and c above a, and the size
  (`W7_key`). The kernel checks therefore run over the classes, not over the
  profiles: the classes of n voters are the triples x, y, z at most n with
  n ≤ x + y + z ≤ 2n (`classes`, which contains every class that occurs,
  `key_mem`), and classes add under joins (`key_add`). The checks are split
  by the sizes of the electorates (`checkJoinN`, `checkPartN`), one kernel
  check each, so that none needs much memory.
-/

module

public import Mathlib
public import Consistency.ConsistencyCertificates

@[expose] public section

namespace ConsistencyExistence

open ConsistencyCertificates

/-! ### Margins of a list of six counts -/

/-- The margin of a over b. -/
def mab (l : List ℕ) : ℤ :=
  ((l.getD 0 0 + l.getD 1 0 + l.getD 4 0 : ℕ) : ℤ) - ((l.getD 2 0 + l.getD 3 0 + l.getD 5 0 : ℕ) : ℤ)

/-- The margin of b over c. -/
def mbc (l : List ℕ) : ℤ :=
  ((l.getD 0 0 + l.getD 2 0 + l.getD 3 0 : ℕ) : ℤ) - ((l.getD 1 0 + l.getD 4 0 + l.getD 5 0 : ℕ) : ℤ)

/-- The margin of c over a. -/
def mca (l : List ℕ) : ℤ :=
  ((l.getD 3 0 + l.getD 4 0 + l.getD 5 0 : ℕ) : ℤ) - ((l.getD 0 0 + l.getD 1 0 + l.getD 2 0 : ℕ) : ℤ)

/-- The winners at profiles without a Condorcet winner: margins m_ab, m_bc,
    m_ca, size, winner (0 = a, 1 = b, 2 = c). -/
def tab : List (ℤ × ℤ × ℤ × ℕ × Fin 3) := [
  ((-2), 0, 0, 2, 1),
  ((-2), 0, 2, 2, 2),
  (0, (-2), 0, 2, 2),
  (0, 0, (-2), 2, 0),
  (0, 0, 0, 2, 0),
  (0, 0, 2, 2, 2),
  (0, 2, (-2), 2, 0),
  (0, 2, 0, 2, 1),
  (2, (-2), 0, 2, 2),
  (2, 0, 0, 2, 0),
  ((-1), (-1), (-1), 3, 1),
  (1, 1, 1, 3, 0),
  ((-4), 0, 0, 4, 1),
  ((-4), 0, 2, 4, 2),
  ((-4), 0, 4, 4, 2),
  ((-2), (-2), 0, 4, 2),
  ((-2), 0, (-2), 4, 1),
  ((-2), 0, 0, 4, 1),
  ((-2), 0, 2, 4, 2),
  ((-2), 0, 4, 4, 2),
  (0, (-4), 0, 4, 2),
  (0, (-2), (-2), 4, 0),
  (0, (-2), 0, 4, 2),
  (0, 0, (-4), 4, 0),
  (0, 0, (-2), 4, 0),
  (0, 0, 0, 4, 0),
  (0, 0, 2, 4, 2),
  (0, 0, 4, 4, 2),
  (0, 2, (-4), 4, 0),
  (0, 2, (-2), 4, 0),
  (0, 2, 0, 4, 1),
  (0, 2, 2, 4, 1),
  (0, 4, (-4), 4, 0),
  (0, 4, (-2), 4, 0),
  (0, 4, 0, 4, 1),
  (2, (-4), 0, 4, 2),
  (2, (-2), 0, 4, 2),
  (2, 0, 0, 4, 0),
  (2, 0, 2, 4, 2),
  (2, 2, 0, 4, 0),
  (4, (-4), 0, 4, 2),
  (4, (-2), 0, 4, 2),
  (4, 0, 0, 4, 0),
  ((-3), (-1), (-1), 5, 1),
  ((-1), (-3), (-1), 5, 0),
  ((-1), (-1), (-3), 5, 1),
  ((-1), (-1), (-1), 5, 1),
  (1, 1, 1, 5, 0),
  (1, 1, 3, 5, 1),
  (1, 3, 1, 5, 0),
  (3, 1, 1, 5, 0),
  ((-6), 0, 0, 6, 1),
  ((-6), 0, 2, 6, 1),
  ((-6), 0, 4, 6, 2),
  ((-6), 0, 6, 6, 2),
  ((-4), (-2), 0, 6, 2),
  ((-4), 0, (-2), 6, 1),
  ((-4), 0, 0, 6, 1),
  ((-4), 0, 2, 6, 1),
  ((-4), 0, 4, 6, 2),
  ((-4), 0, 6, 6, 2),
  ((-2), (-4), 0, 6, 2),
  ((-2), (-2), (-2), 6, 1),
  ((-2), (-2), 0, 6, 2),
  ((-2), 0, (-4), 6, 1),
  ((-2), 0, (-2), 6, 1),
  ((-2), 0, 0, 6, 1),
  ((-2), 0, 2, 6, 1),
  ((-2), 0, 4, 6, 2),
  ((-2), 0, 6, 6, 2),
  (0, (-6), 0, 6, 2),
  (0, (-4), (-2), 6, 0),
  (0, (-4), 0, 6, 2),
  (0, (-2), (-4), 6, 0),
  (0, (-2), (-2), 6, 0),
  (0, (-2), 0, 6, 2),
  (0, 0, (-6), 6, 0),
  (0, 0, (-4), 6, 0),
  (0, 0, (-2), 6, 0),
  (0, 0, 0, 6, 0),
  (0, 0, 2, 6, 2),
  (0, 0, 4, 6, 2),
  (0, 0, 6, 6, 2),
  (0, 2, (-6), 6, 0),
  (0, 2, (-4), 6, 0),
  (0, 2, (-2), 6, 0),
  (0, 2, 0, 6, 1),
  (0, 2, 2, 6, 1),
  (0, 2, 4, 6, 1),
  (0, 4, (-6), 6, 0),
  (0, 4, (-4), 6, 0),
  (0, 4, (-2), 6, 0),
  (0, 4, 0, 6, 1),
  (0, 4, 2, 6, 1),
  (0, 6, (-6), 6, 0),
  (0, 6, (-4), 6, 0),
  (0, 6, (-2), 6, 0),
  (0, 6, 0, 6, 1),
  (2, (-6), 0, 6, 2),
  (2, (-4), 0, 6, 2),
  (2, (-2), 0, 6, 0),
  (2, 0, 0, 6, 0),
  (2, 0, 2, 6, 2),
  (2, 0, 4, 6, 2),
  (2, 2, 0, 6, 0),
  (2, 2, 2, 6, 0),
  (2, 4, 0, 6, 0),
  (4, (-6), 0, 6, 2),
  (4, (-4), 0, 6, 2),
  (4, (-2), 0, 6, 0),
  (4, 0, 0, 6, 0),
  (4, 0, 2, 6, 2),
  (4, 2, 0, 6, 0),
  (6, (-6), 0, 6, 2),
  (6, (-4), 0, 6, 2),
  (6, (-2), 0, 6, 0),
  (6, 0, 0, 6, 0),
  ((-5), (-1), (-1), 7, 1),
  ((-3), (-3), (-1), 7, 2),
  ((-3), (-1), (-3), 7, 1),
  ((-3), (-1), (-1), 7, 1),
  ((-1), (-5), (-1), 7, 2),
  ((-1), (-3), (-3), 7, 0),
  ((-1), (-3), (-1), 7, 0),
  ((-1), (-1), (-5), 7, 0),
  ((-1), (-1), (-3), 7, 0),
  ((-1), (-1), (-1), 7, 0),
  (1, 1, 1, 7, 0),
  (1, 1, 3, 7, 1),
  (1, 1, 5, 7, 1),
  (1, 3, 1, 7, 0),
  (1, 3, 3, 7, 1),
  (1, 5, 1, 7, 0),
  (3, 1, 1, 7, 0),
  (3, 1, 3, 7, 2),
  (3, 3, 1, 7, 0),
  (5, 1, 1, 7, 0)]

def look (a b c : ℤ) (s : ℕ) : Fin 3 :=
  match tab.find? (fun e => e.1 == a && e.2.1 == b && e.2.2.1 == c && e.2.2.2.1 == s) with
  | some e => e.2.2.2.2
  | none => 0

/-- The rule on margins and size. -/
def Wm (a b c : ℤ) (s : ℕ) : Fin 3 :=
  if 0 < a ∧ c < 0 then 0 else if 0 < b ∧ a < 0 then 1 else if 0 < c ∧ b < 0 then 2 else look a b c s

def Wl (l : List ℕ) : Fin 3 := Wm (mab l) (mbc l) (mca l) l.sum

/-! ### The rule on profiles -/

/-- A profile as the list of its six counts. -/
def toL (p : Prof) : List ℕ := [p 0, p 1, p 2, p 3, p 4, p 5]

/-- **The rule.** -/
def W7 (p : Prof) : Fin 3 := Wl (toL p)

lemma sum_toL (p : Prof) : (toL p).sum = size p := by
  simp [toL, size]; ring

lemma toL_add (p q : Prof) : toL (p + q) = List.zipWith (· + ·) (toL p) (toL q) := by
  simp [toL]

lemma pref01 (p : Prof) : pref p 0 1 = p 0 + p 1 + p 4 := by simp [pref, rk]
lemma pref10 (p : Prof) : pref p 1 0 = p 2 + p 3 + p 5 := by simp [pref, rk]
lemma pref12 (p : Prof) : pref p 1 2 = p 0 + p 2 + p 3 := by simp [pref, rk]
lemma pref21 (p : Prof) : pref p 2 1 = p 1 + p 4 + p 5 := by simp [pref, rk]
lemma pref20 (p : Prof) : pref p 2 0 = p 3 + p 4 + p 5 := by simp [pref, rk]
lemma pref02 (p : Prof) : pref p 0 2 = p 0 + p 1 + p 2 := by simp [pref, rk]

lemma mab_toL (p : Prof) : mab (toL p) = (pref p 0 1 : ℤ) - pref p 1 0 := by
  simp [mab, toL, pref01, pref10]
lemma mbc_toL (p : Prof) : mbc (toL p) = (pref p 1 2 : ℤ) - pref p 2 1 := by
  simp [mbc, toL, pref12, pref21]
lemma mca_toL (p : Prof) : mca (toL p) = (pref p 2 0 : ℤ) - pref p 0 2 := by
  simp [mca, toL, pref20, pref02]

/-- **The rule elects the Condorcet winner**, on every electorate. -/
theorem W7_cond : ∀ N, CondDet N W7 := by
  intro N p x _ hx
  unfold W7 Wl Wm
  rw [mab_toL, mbc_toL, mca_toL]
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) x with rfl | rfl | rfl
  · have e1 : pref p 1 0 < pref p 0 1 := hx 1 (by decide)
    have e2 : pref p 2 0 < pref p 0 2 := hx 2 (by decide)
    simp only [show (0 : ℤ) < (pref p 0 1 : ℤ) - pref p 1 0 by omega,
      show (pref p 2 0 : ℤ) - pref p 0 2 < 0 by omega, and_self, ite_true]
  · have e1 : pref p 0 1 < pref p 1 0 := hx 0 (by decide)
    have e2 : pref p 2 1 < pref p 1 2 := hx 2 (by decide)
    simp only [show ¬ (0 : ℤ) < (pref p 0 1 : ℤ) - pref p 1 0 by omega, false_and, ite_false,
      show (0 : ℤ) < (pref p 1 2 : ℤ) - pref p 2 1 by omega,
      show (pref p 0 1 : ℤ) - pref p 1 0 < 0 by omega, and_self, ite_true]
  · have e1 : pref p 0 2 < pref p 2 0 := hx 0 (by decide)
    have e2 : pref p 1 2 < pref p 2 1 := hx 1 (by decide)
    simp only [show ¬ (pref p 2 0 : ℤ) - pref p 0 2 < 0 by omega, and_false, ite_false,
      show ¬ (0 : ℤ) < (pref p 1 2 : ℤ) - pref p 2 1 by omega, false_and,
      show (0 : ℤ) < (pref p 2 0 : ℤ) - pref p 0 2 by omega,
      show (pref p 1 2 : ℤ) - pref p 2 1 < 0 by omega, and_self, ite_true]

/-! ### Classes of profiles -/

/-- The class of a profile, as one number: with x, y, z the numbers of
    voters ranking a above b, b above c and c above a, and n the size, the
    code 729x + 81y + 9z + n. The margins are 2x − n, 2y − n and 2z − n. -/
def key (p : Prof) : ℕ := 729 * pref p 0 1 + 81 * pref p 1 2 + 9 * pref p 2 0 + size p

lemma key_add (p q : Prof) : key (p + q) = key p + key q := by
  simp only [key, pref01, pref12, pref20, size, Pi.add_apply]
  ring

lemma pref_add (p q : Prof) (x y : Fin 3) : pref (p + q) x y = pref p x y + pref q x y := by
  unfold pref
  simp only [Pi.add_apply]
  split_ifs <;> ring

/-- The class read back from the code, up to eight voters. -/
lemma key_dec (p : Prof) (h : size p ≤ 8) :
    key p / 729 = pref p 0 1 ∧ key p / 81 % 9 = pref p 1 2 ∧ key p / 9 % 9 = pref p 2 0 ∧
      key p % 9 = size p := by
  have hx : pref p 0 1 ≤ 8 := by rw [pref01]; unfold size at h; omega
  have hy : pref p 1 2 ≤ 8 := by rw [pref12]; unfold size at h; omega
  have hz : pref p 2 0 ≤ 8 := by rw [pref20]; unfold size at h; omega
  unfold key
  generalize pref p 0 1 = x at *
  generalize pref p 1 2 = y at *
  generalize pref p 2 0 = z at *
  generalize size p = n at *
  have a1 : (729 * x + 81 * y + 9 * z + n) / 81 = 9 * x + y := by omega
  have a2 : (729 * x + 81 * y + 9 * z + n) / 9 = 81 * x + 9 * y + z := by omega
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [a1]; omega
  · rw [a2]; omega

/-- The codes of the classes of n voters: x, y, z at most n, with
    n ≤ x + y + z ≤ 2n. These are exactly the classes that occur. -/
def classes (n : ℕ) : List ℕ :=
  (List.range (n + 1)).flatMap fun x => (List.range (n + 1)).flatMap fun y =>
    ((List.range (n + 1)).filter fun z => decide (n ≤ x + y + z) && decide (x + y + z ≤ 2 * n)).map
      fun z => 729 * x + 81 * y + 9 * z + n

/-- Every class of n voters is among the codes `classes n`. -/
lemma key_mem (p : Prof) : key p ∈ classes (size p) := by
  simp only [classes, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨pref p 0 1, ?_, pref p 1 2, ?_, pref p 2 0, ⟨?_, ?_, ?_⟩, rfl⟩ <;>
    simp only [pref01, pref12, pref20, size] <;> omega

/-- One more voter with ranking v. -/
def one (v : Fin 6) : Prof := Pi.single v 1

/-- The codes of the classes of one voter of each ranking. -/
def oneK : Fin 6 → ℕ := ![729 + 81 + 1, 729 + 1, 81 + 1, 81 + 9 + 1, 729 + 9 + 1, 9 + 1]

lemma key_one (v : Fin 6) : key (one v) = oneK v := by
  fin_cases v <;> decide

/-! ### The rule on classes -/

/-- The rule read off the class code. -/
def Wk (k : ℕ) : Fin 3 :=
  Wm (2 * (k / 729 : ℕ) - (k % 9 : ℕ)) (2 * (k / 81 % 9 : ℕ) - (k % 9 : ℕ))
    (2 * (k / 9 % 9 : ℕ) - (k % 9 : ℕ)) (k % 9)

lemma W7_key (p : Prof) (h : size p ≤ 8) : W7 p = Wk (key p) := by
  obtain ⟨d1, d2, d3, d4⟩ := key_dec p h
  unfold W7 Wl Wk
  rw [mab_toL, mbc_toL, mca_toL, sum_toL, d1, d2, d3, d4]
  have e1 := pref01 p; have e2 := pref10 p; have e3 := pref12 p
  have e4 := pref21 p; have e5 := pref20 p; have e6 := pref02 p
  have hs : size p = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 := rfl
  congr 1 <;> omega

/-! ### Consistency on joins -/

/-- The check over all pairs of classes of n1 and n2 voters. -/
def checkJoinN (n1 n2 : ℕ) : Bool :=
  (classes n1).all fun k1 => (classes n2).all fun k2 =>
    Wk k1 != Wk k2 || Wk (k1 + k2) == Wk k1

set_option maxRecDepth 100000 in
lemma cJ11 : checkJoinN 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ12 : checkJoinN 1 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ13 : checkJoinN 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ14 : checkJoinN 1 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ15 : checkJoinN 1 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ16 : checkJoinN 1 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ21 : checkJoinN 2 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ22 : checkJoinN 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ23 : checkJoinN 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ24 : checkJoinN 2 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ25 : checkJoinN 2 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ31 : checkJoinN 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ32 : checkJoinN 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ33 : checkJoinN 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ34 : checkJoinN 3 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ41 : checkJoinN 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ42 : checkJoinN 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ43 : checkJoinN 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ51 : checkJoinN 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ52 : checkJoinN 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cJ61 : checkJoinN 6 1 = true := by decide +kernel

lemma checkJoin7 (n1 n2 : ℕ) (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h : n1 + n2 ≤ 7) :
    checkJoinN n1 n2 = true := by
  have : n1 ≤ 6 := by omega
  have : n2 ≤ 6 := by omega
  interval_cases n1 <;> interval_cases n2 <;> first | omega | simp only [cJ11, cJ12, cJ13, cJ14, cJ15, cJ16, cJ21, cJ22, cJ23, cJ24, cJ25, cJ31, cJ32, cJ33, cJ34, cJ41, cJ42, cJ43, cJ51, cJ52, cJ61]

/-- **Consistency on joins up to seven voters.** -/
theorem W7_cons : ConsDet 7 W7 := by
  intro p q hp hq hs hpq
  have hsz : size (p + q) = size p + size q := by simp [size]; ring
  have h := checkJoin7 (size p) (size q) hp hq (by omega)
  unfold checkJoinN at h
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h (key p) (key_mem p)) (key q) (key_mem q)
  rw [W7_key p (by omega), W7_key q (by omega)] at hpq
  rw [W7_key _ (by omega), W7_key p (by omega), key_add]
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h2
  exact h2.resolve_left (not_not.2 hpq)

/-! ### Participation -/

/-- **Participation**, up to N voters: a voter who joins a non-empty electorate
    never makes the winner worse for that voter. -/
def PartDet (N : ℕ) (W : Prof → Fin 3) : Prop :=
  ∀ p (v : Fin 6), 0 < size p → size p + 1 ≤ N → rk v (W (p + one v)) ≤ rk v (W p)

/-- The check over all classes of n voters and all rankings of the voter who
    joins. -/
def checkPartN (n : ℕ) : Bool :=
  (classes n).all fun k => (List.finRange 6).all fun v =>
    decide (rk v (Wk (k + oneK v)) ≤ rk v (Wk k))

set_option maxRecDepth 100000 in
lemma cP1 : checkPartN 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cP2 : checkPartN 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cP3 : checkPartN 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cP4 : checkPartN 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cP5 : checkPartN 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cP6 : checkPartN 6 = true := by decide +kernel

lemma checkPart7 (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 6) : checkPartN n = true := by
  interval_cases n <;> simp only [cP1, cP2, cP3, cP4, cP5, cP6]

/-- **Participation up to seven voters.** -/
theorem W7_part : PartDet 7 W7 := by
  intro p v hp hs
  have h := checkPart7 (size p) hp (by omega)
  unfold checkPartN at h
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h (key p) (key_mem p)) v (List.mem_finRange v)
  have hsz : size (p + one v) = size p + 1 := by
    fin_cases v <;> simp [size, one] <;> ring
  simp only [decide_eq_true_eq] at h2
  rw [W7_key _ (by omega), W7_key p (by omega), key_add, key_one]
  exact h2

/-- **The threshold for deterministic rules.** An anonymous Condorcet
    extension that is consistent on joins exists on electorates of up to seven
    voters, and can be chosen to satisfy participation; none exists up to
    eight. -/
theorem threshold_det :
    (∃ W : Prof → Fin 3, CondDet 7 W ∧ ConsDet 7 W ∧ PartDet 7 W) ∧
      ¬ ∃ W : Prof → Fin 3, CondDet 8 W ∧ ConsDet 8 W :=
  ⟨⟨W7, W7_cond 7, W7_cons, W7_part⟩, det8⟩

end ConsistencyExistence
