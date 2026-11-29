/-
  The existence side of the thresholds of *Consistency as an Extension
  Problem* (`notes/consistency-as-extension.md`, Sections 3c and 3d), for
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
    of up to seven voters (`checkJoin`, a check over all pairs of profiles in
    the kernel).
  * `W7_part`: it satisfies participation up to seven voters: a voter who
    joins never makes the winner worse for that voter (`checkPart`).
  * `threshold_det`: such a rule exists up to seven voters and none up to
    eight (`ConsistencyCertificates.det8`).

  The kernel checks run over the lists of all profiles (`gen`), which contain
  every profile of the size in question (`mem_gen`).
-/

module

public import Mathlib
public import ConsistencyCertificates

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

/-! ### All profiles -/

/-- All lists of k counts with sum at most n. -/
def gen : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, n => (List.range (n + 1)).flatMap fun a => (gen k (n - a)).map (a :: ·)

lemma mem_gen : ∀ (k n : ℕ) (l : List ℕ), l.length = k → l.sum ≤ n → l ∈ gen k n
  | 0, _, l, hl, _ => by simp [gen, List.length_eq_zero_iff.mp hl]
  | k + 1, n, l, hl, hs => by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [List.sum_cons] at hs
    simp only [gen, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, by omega, t, mem_gen k (n - a) t (by simpa using hl) (by omega), rfl⟩

lemma toL_mem (p : Prof) {n : ℕ} (h : size p ≤ n) : toL p ∈ gen 6 n :=
  mem_gen 6 n _ (by simp [toL]) (by rw [sum_toL]; exact h)

/-! ### Consistency on joins -/

/-- The check over all pairs of non-empty profiles with union of at most N
    voters. -/
def checkJoin (N : ℕ) : Bool :=
  (gen 6 N).all fun p => p.sum == 0 || (gen 6 (N - p.sum)).all fun q =>
    q.sum == 0 || Wl p != Wl q || Wl (List.zipWith (· + ·) p q) == Wl p

set_option maxRecDepth 100000 in
lemma checkJoin7 : checkJoin 7 = true := by decide +kernel

/-- **Consistency on joins up to seven voters.** -/
theorem W7_cons : ConsDet 7 W7 := by
  intro p q hp hq hs hpq
  have hsz : size (p + q) = size p + size q := by simp [size]; ring
  have h := List.all_eq_true.mp checkJoin7 (toL p) (toL_mem p (by omega))
  rw [sum_toL] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  have h2 := List.all_eq_true.mp h (toL q) (toL_mem q (by omega))
  rw [sum_toL] at h2
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
  unfold W7
  rw [toL_add]
  rcases h2 with (h2 | h2) | h2
  · omega
  · exact absurd hpq h2
  · exact h2

/-! ### Participation -/

/-- One more voter with ranking v. -/
def one (v : Fin 6) : Prof := Pi.single v 1

/-- **Participation**, up to N voters: a voter who joins a non-empty electorate
    never makes the winner worse for that voter. -/
def PartDet (N : ℕ) (W : Prof → Fin 3) : Prop :=
  ∀ p (v : Fin 6), 0 < size p → size p + 1 ≤ N → rk v (W (p + one v)) ≤ rk v (W p)

/-- The check over all non-empty profiles of fewer than N voters and all
    rankings of the voter who joins. -/
def checkPart (N : ℕ) : Bool :=
  (gen 6 (N - 1)).all fun p => p.sum == 0 || (List.finRange 6).all fun v =>
    decide (rk v (Wl (List.zipWith (· + ·) p (toL (one v)))) ≤ rk v (Wl p))

set_option maxRecDepth 100000 in
lemma checkPart7 : checkPart 7 = true := by decide +kernel

/-- **Participation up to seven voters.** -/
theorem W7_part : PartDet 7 W7 := by
  intro p v hp hs
  have h := List.all_eq_true.mp checkPart7 (toL p) (toL_mem p (by omega))
  rw [sum_toL] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  have h2 := List.all_eq_true.mp h v (List.mem_finRange v)
  simp only [decide_eq_true_eq] at h2
  unfold W7
  rw [toL_add]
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
