/-
  *Consistency as an Extension Problem*, Section 3f, four alternatives: the existence side of the thresholds, for joins
  and for participation, by rules that are given by a formula.

  Encoding as in `FourAlternatives.lean`. The support of an alternative x is the least number of voters who rank x above
  another alternative; x is the Condorcet winner exactly if its support is more than half of the voters.

  * The lottery rule (`lottery`): the alternatives with the largest support share evenly, where ties are broken first, at
    four and five voters by the second smallest of the three counts, and at three and six voters by the pairs won less the
    pairs lost (`key`). What is still tied shares. A Condorcet winner is alone at the top, so it has probability 1.
  * `threshold_lot`: up to six voters this rule is a lottery, elects the Condorcet winner, satisfies the join inequality
    (J) and participation (E), and by `lot7` no rule satisfies even the first three up to seven.
  * The deterministic rule (`black`): the Condorcet winner, and otherwise the Borda winner, ties broken by the larger
    support and then in the order a, b, c, d.
  * `exists_det`: up to four voters it is consistent on joins, and no voter gains by staying away.

  The kernel checks are in `FourAlternativesTables.lean`, `FourAlternativesJoins.lean` and
  `FourAlternativesExtensions.lean`. They run over all six-tuples of counts that satisfy the triangle inequalities
  (`tuples`), which contain the counts of every profile in every order of the alternatives (`view_mem`). The lottery rule
  treats the alternatives alike (`lottery_eq`), so (J) is checked for the first alternative of the order only, with the
  counts of the one part sorted, and (E) for one ranking of the added voter only.

  Not here: that no deterministic rule exists from five voters (computed only).
-/
module

public import Mathlib
public import Consistency.FourAlternativesExtensions

@[expose] public section

namespace FourAlternatives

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

/-- Four alternatives in some order. -/
def Order (a b c d : Fin 4) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : Fin 4) : Decidable (Order a b c d) := by unfold Order; infer_instance

/-- The six counts in the order a, b, c, d. -/
def view (p : Prof) (a b c d : Fin 4) : Six := (pref p a b, pref p a c, pref p a d, pref p b c, pref p b d, pref p c d)

lemma view_mem (p : Prof) {a b c d : Fin 4} (h : Order a b c d) : view p a b c d ∈ tuples (size p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have b : ∀ {y z : Fin 4}, y ≠ z → pref p y z ≤ size p := fun h => by have := pref_swap p h; omega
  exact mem_tuples (b h1) (b h2) (b h3) (b h4) (b h5) (b h6) (pref_tri p h1 h4) (pref_tri p h1 h5) (pref_tri p h2 h6)
    (pref_tri p h4 h6)

lemma view_add (p q : Prof) (a b c d : Fin 4) : view (p + q) a b c d = add6 (view p a b c d) (view q a b c d) := by
  simp only [view, add6, pref_add]

/-! ### The keys do not depend on the order of the others -/

lemma key_swap1 (s a b c : ℕ) : key s a b c = key s b a c := by
  unfold key
  generalize won s a = x, won s b = y, won s c = z
  split_ifs <;> omega

lemma key_swap2 (s a b c : ℕ) : key s a b c = key s a c b := by
  unfold key
  generalize won s a = x, won s b = y, won s c = z
  split_ifs <;> omega

lemma sh_swap1 (A B C D : ℕ) : sh A B C D = sh A C B D := by
  unfold sh
  rw [if_congr (by tauto : (B ≤ A ∧ C ≤ A ∧ D ≤ A) ↔ (C ≤ A ∧ B ≤ A ∧ D ≤ A)) rfl rfl, add_right_comm 1]

lemma sh_swap2 (A B C D : ℕ) : sh A B C D = sh A B D C := by
  unfold sh
  rw [if_congr (by tauto : (B ≤ A ∧ C ≤ A ∧ D ≤ A) ↔ (B ≤ A ∧ D ≤ A ∧ C ≤ A)) rfl rfl, add_right_comm (1 + _)]

lemma others : ∀ a b c d : Fin 4, Order a b c d →
    (b = a + 1 ∧ c = a + 2 ∧ d = a + 3) ∨ (b = a + 2 ∧ c = a + 1 ∧ d = a + 3) ∨ (b = a + 1 ∧ c = a + 3 ∧ d = a + 2) ∨
      (b = a + 2 ∧ c = a + 3 ∧ d = a + 1) ∨ (b = a + 3 ∧ c = a + 1 ∧ d = a + 2) ∨ (b = a + 3 ∧ c = a + 2 ∧ d = a + 1) := by
  decide

/-- A function that does not change when neighbours among its three places are exchanged is the same in every order. -/
lemma any_order {f : ℕ → ℕ → ℕ → ℕ} (h1 : ∀ x y z, f x y z = f y x z) (h2 : ∀ x y z, f x y z = f x z y)
    (g : Fin 4 → ℕ) {a b c d : Fin 4} (h : Order a b c d) : f (g (a + 1)) (g (a + 2)) (g (a + 3)) = f (g b) (g c) (g d) := by
  rcases others a b c d h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · rfl
  · exact h1 _ _ _
  · exact h2 _ _ _
  · exact (h1 _ _ _).trans (h2 _ _ _)
  · exact (h2 _ _ _).trans (h1 _ _ _)
  · exact ((h1 _ _ _).trans (h2 _ _ _)).trans (h1 _ _ _)

/-- The key of x at the profile p. -/
def K (p : Prof) (x : Fin 4) : ℕ := key (size p) (pref p x (x + 1)) (pref p x (x + 2)) (pref p x (x + 3))

/-- The lottery rule in 24ths. -/
def lot (p : Prof) (x : Fin 4) : ℕ := sh (K p x) (K p (x + 1)) (K p (x + 2)) (K p (x + 3))

lemma K_eq (p : Prof) {a b c d : Fin 4} (h : Order a b c d) :
    K p a = key (size p) (pref p a b) (pref p a c) (pref p a d) :=
  any_order (key_swap1 _) (key_swap2 _) (pref p a) h

lemma lot_eq (p : Prof) {a b c d : Fin 4} (h : Order a b c d) : lot p a = sh (K p a) (K p b) (K p c) (K p d) :=
  any_order (sh_swap1 _) (sh_swap2 _) (K p) h

/-- The rule read off the six counts in any order of the alternatives. -/
lemma lottery_eq (p : Prof) {a b c d : Fin 4} (h : Order a b c d) :
    lot p a = va (size p) (view p a b c d) ∧ lot p b = vb (size p) (view p a b c d) ∧
      lot p c = vc (size p) (view p a b c d) ∧ lot p d = vd (size p) (view p a b c d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have s := fun {x y : Fin 4} (h : x ≠ y) => (by have := pref_swap p h; omega : pref p y x = size p - pref p x y)
  have oa : Order a b c d := ⟨h1, h2, h3, h4, h5, h6⟩
  have ob : Order b a c d := ⟨h1.symm, h4, h5, h2, h3, h6⟩
  have oc : Order c a b d := ⟨h2.symm, h4.symm, h6, h1, h3, h5⟩
  have od : Order d a b c := ⟨h3.symm, h5.symm, h6.symm, h1, h2, h4⟩
  have ea : K p a = ka (size p) (view p a b c d) := K_eq p oa
  have eb : K p b = kb (size p) (view p a b c d) := by rw [K_eq p ob, s h1]; rfl
  have ec : K p c = kc (size p) (view p a b c d) := by rw [K_eq p oc, s h2, s h4]; rfl
  have ed : K p d = kd (size p) (view p a b c d) := by rw [K_eq p od, s h3, s h5, s h6]; rfl
  rw [lot_eq p oa, lot_eq p ob, lot_eq p oc, lot_eq p od, ea, eb, ec, ed]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### The lottery rule -/

lemma sh_max (A B C D : ℕ) : sh A B C D = if A = max (max A B) (max C D) then
    24 / (1 + (if B = max (max A B) (max C D) then 1 else 0) + (if C = max (max A B) (max C D) then 1 else 0) +
      (if D = max (max A B) (max C D) then 1 else 0)) else 0 := by
  unfold sh
  by_cases h : B ≤ A ∧ C ≤ A ∧ D ≤ A
  · have e : max (max A B) (max C D) = A := by omega
    rw [ite_eq_left h, e, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma sh_sum (A B C D : ℕ) : sh A B C D + sh B A C D + sh C A B D + sh D A B C = 24 := by
  have e1 : max (max B A) (max C D) = max (max A B) (max C D) := by omega
  have e2 : max (max C A) (max B D) = max (max A B) (max C D) := by omega
  have e3 : max (max D A) (max B C) = max (max A B) (max C D) := by omega
  have hM : A = max (max A B) (max C D) ∨ B = max (max A B) (max C D) ∨ C = max (max A B) (max C D) ∨
      D = max (max A B) (max C D) := by omega
  rw [sh_max A, sh_max B, sh_max C, sh_max D, e1, e2, e3]
  generalize max (max A B) (max C D) = M at *
  by_cases a : A = M <;> by_cases b : B = M <;> by_cases c : C = M <;> by_cases d : D = M <;> simp [a, b, c, d] at hM ⊢

lemma lot_sum (p : Prof) : lot p 0 + lot p 1 + lot p 2 + lot p 3 = 24 := by
  obtain ⟨a, b, c, d⟩ := lottery_eq p (by decide : Order 0 1 2 3)
  rw [a, b, c, d]
  exact sh_sum _ _ _ _

lemma lot_le (p : Prof) (x : Fin 4) : lot p x ≤ 24 := by
  have := lot_sum p
  have c : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
  rcases c with rfl | rfl | rfl | rfl <;> omega

lemma order_from : ∀ x : Fin 4, Order x (x + 1) (x + 2) (x + 3) := by decide

lemma cw_iff (p : Prof) {a b c d : Fin 4} (h : Order a b c d) : CW p a ↔ size p < 2 * sa (view p a b c d) := by
  have all : ∀ a b c d : Fin 4, Order a b c d → ∀ y, y ≠ a → y = b ∨ y = c ∨ y = d := by decide
  have s1 := pref_swap p h.1
  have s2 := pref_swap p h.2.1
  have s3 := pref_swap p h.2.2.1
  simp only [view, sa]
  constructor
  · intro hw
    have := hw _ h.1.symm
    have := hw _ h.2.1.symm
    have := hw _ h.2.2.1.symm
    omega
  · intro hw y hy
    rcases all a b c d h y hy with rfl | rfl | rfl <;> omega

lemma key_bound {s a b c : ℕ} (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) :
    16 * min a (min b c) ≤ key s a b c ∧ key s a b c ≤ 16 * min a (min b c) + 6 := by
  unfold key won
  constructor
  · omega
  · split_ifs <;> omega

lemma lot_cw (p : Prof) (x : Fin 4) (h : CW p x) : lot p x = 24 := by
  have o := order_from x
  have le : ∀ {y z : Fin 4}, y ≠ z → pref p y z ≤ size p := fun h => by have := pref_swap p h; omega
  have small : ∀ y, y ≠ x → K p y < K p x := fun y hy => by
    have o' := order_from y
    have b := key_bound (le o.1) (le o.2.1) (le o.2.2.1)
    have b' := key_bound (le o'.1) (le o'.2.1) (le o'.2.2.1)
    have hx := (cw_iff p o).1 h
    have s := pref_swap p hy
    have hlt := h y hy
    have all : ∀ x y : Fin 4, y ≠ x → x = y + 1 ∨ x = y + 2 ∨ x = y + 3 := by decide
    simp only [view, sa] at hx
    unfold K
    have : min (pref p y (y + 1)) (min (pref p y (y + 2)) (pref p y (y + 3))) ≤ pref p y x := by
      rcases all x y hy with e | e | e <;> rw [e] <;> omega
    omega
  have a := small _ o.1.symm
  have b := small _ o.2.1.symm
  have c := small _ o.2.2.1.symm
  rw [lot, sh, ite_eq_left ⟨a.le, b.le, c.le⟩, ite_eq_right a.ne, ite_eq_right b.ne, ite_eq_right c.ne]

/-- The others can be taken in an order in which the counts grow. -/
lemma exists_sorted (g : Fin 4 → ℕ) (x : Fin 4) : ∃ b c d, Order x b c d ∧ g b ≤ g c ∧ g c ≤ g d := by
  have o : ∀ x : Fin 4, Order x (x + 1) (x + 2) (x + 3) ∧ Order x (x + 1) (x + 3) (x + 2) ∧
      Order x (x + 2) (x + 1) (x + 3) ∧ Order x (x + 2) (x + 3) (x + 1) ∧ Order x (x + 3) (x + 1) (x + 2) ∧
      Order x (x + 3) (x + 2) (x + 1) := by decide
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := o x
  rcases le_total (g (x + 1)) (g (x + 2)) with a | a <;> rcases le_total (g (x + 2)) (g (x + 3)) with b | b <;>
    rcases le_total (g (x + 1)) (g (x + 3)) with c | c
  · exact ⟨_, _, _, o1, a, b⟩
  · exact ⟨_, _, _, o1, a, b⟩
  · exact ⟨_, _, _, o2, c, b⟩
  · exact ⟨_, _, _, o5, c, a⟩
  · exact ⟨_, _, _, o3, a, c⟩
  · exact ⟨_, _, _, o4, b, c⟩
  · exact ⟨_, _, _, o6, b, a⟩
  · exact ⟨_, _, _, o6, b, a⟩

/-- The join inequality in 24ths. -/
lemma join_nat {p q : Prof} (hp : 0 < size p) (hq : 0 < size q) (hN : size p + size q ≤ 6) (x : Fin 4) :
    lot p x + lot q x ≤ 24 + lot (p + q) x := by
  have key : ∀ {p q : Prof}, 0 < size p → 0 < size q → size p + size q ≤ 6 → 12 < lot p x → ¬ CW q x →
      lot p x + lot q x ≤ 24 + lot (p + q) x := by
    intro p q hp hq hN h1 h2
    rcases Nat.eq_zero_or_pos (lot q x) with h0 | h0
    · have := lot_le p x; omega
    obtain ⟨b, c, d, o, g1, g2⟩ := exists_sorted (pref p x) x
    have mp := view_mem p o
    have mq := view_mem q o
    rw [cw_iff q o] at h2
    rw [(lottery_eq p o).1] at h1 ⊢
    rw [(lottery_eq q o).1] at h0 ⊢
    rw [(lottery_eq (p + q) o).1, size_add, view_add]
    obtain ⟨i, hi, hci⟩ := List.mem_flatMap.1 mp
    have h := List.all_eq_true.1 (joins_all hp hq hN (List.mem_range.1 hi)) _
      (List.mem_filter.2 ⟨mq, by simpa using ⟨not_lt.1 h2, h0⟩⟩)
    have so : sorted (view p x b c d) = true := by
      simp only [sorted, view, Bool.and_eq_true]
      exact ⟨decide_eq_true g1, decide_eq_true g2⟩
    simpa using List.all_eq_true.1 h _ (List.mem_filter.2 ⟨hci, by simpa [so] using h1⟩)
  have b1 := lot_le p x
  have b2 := lot_le q x
  by_cases wp : CW p x <;> by_cases wq : CW q x
  · have : CW (p + q) x := fun y hy => by rw [pref_add, pref_add]; exact add_lt_add (wp y hy) (wq y hy)
    rw [lot_cw _ _ this]; omega
  · exact key hp hq hN (by rw [lot_cw _ _ wp]; omega) wq
  · have := key hq hp (by omega) (by rw [lot_cw _ _ wq]; omega) wp
    rw [add_comm q p] at this; omega
  · by_cases h1 : 12 < lot p x
    · exact key hp hq hN h1 wq
    by_cases h2 : 12 < lot q x
    · have := key hq hp (by omega) h2 wp
      rw [add_comm q p] at this; omega
    omega

/-- The profile of one voter. -/
def voter (i : Fin 24) : Prof := fun j => if j = i then 1 else 0

lemma size_voter : ∀ i, size (voter i) = 1 := by decide +kernel

lemma pref_voter : ∀ i x y, pref (voter i) x y = if rk i x < rk i y then 1 else 0 := by decide +kernel

/-- The alternatives in the order of a ranking. -/
lemma in_order : ∀ i, ∃ a b c d, Order a b c d ∧ rk i a = 0 ∧ rk i b = 1 ∧ rk i c = 2 ∧ rk i d = 3 := by decide +kernel

/-- Participation in 24ths, for a voter who ranks a, b, c, d in this order. -/
lemma ext_nat {p : Prof} (hN : size p < 6) {i : Fin 24} {a b c d : Fin 4} (o : Order a b c d) (ha : rk i a = 0)
    (hb : rk i b = 1) (hc : rk i c = 2) (hd : rk i d = 3) : lot p a ≤ lot (p + voter i) a ∧
      lot p a + lot p b ≤ lot (p + voter i) a + lot (p + voter i) b ∧
      lot p a + lot p b + lot p c ≤ lot (p + voter i) a + lot (p + voter i) b + lot (p + voter i) c := by
  obtain ⟨e1, e2, e3, -⟩ := lottery_eq p o
  obtain ⟨f1, f2, f3, -⟩ := lottery_eq (p + voter i) o
  have v : view (voter i) a b c d = one := by simp [view, one, pref_voter, ha, hb, hc, hd]
  rw [size_add, size_voter, view_add, v] at f1 f2 f3
  rw [e1, e2, e3, f1, f2, f3]
  obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.1 (view_mem p o)
  simpa using List.all_eq_true.1 (ext_all hN (List.mem_range.1 hj)) _ hcj

/-- The lottery rule. -/
noncomputable def lottery (p : Prof) (x : Fin 4) : ℝ := (lot p x : ℝ) / 24

/-- Participation (E) for joint draws, up to N voters with the added one: for every z the added voter finds something at
least as good as z with at least the probability that it had before. -/
def PartLot (N : ℕ) (L : Prof → Fin 4 → ℝ) : Prop := ∀ p i z, size p + 1 ≤ N →
  ∑ x with rk i x ≤ rk i z, L p x ≤ ∑ x with rk i x ≤ rk i z, L (p + voter i) x

theorem lottery_lot (N : ℕ) : Lot N lottery := fun p _ => by
  refine ⟨fun x => by unfold lottery; positivity, ?_⟩
  have h' : (lot p 0 : ℝ) + lot p 1 + lot p 2 + lot p 3 = 24 := by exact_mod_cast lot_sum p
  simp only [lottery, Fin.sum_univ_four]
  linarith

theorem lottery_cond (N : ℕ) : CondLot N lottery := fun p x _ h => by
  rw [lottery, lot_cw p x h]
  norm_num

theorem lottery_cons : ConsLot 6 lottery := fun p q hp hq hN x => by
  rw [size_add] at hN
  have h' : (lot p x : ℝ) + lot q x ≤ 24 + lot (p + q) x := by exact_mod_cast join_nat hp hq hN x
  unfold lottery
  linarith

theorem lottery_part : PartLot 6 lottery := fun p i z hN => by
  obtain ⟨a, b, c, d, o, ha, hb, hc, hd⟩ := in_order i
  obtain ⟨h1, h2, h3⟩ := ext_nat (p := p) (by omega) o ha hb hc hd
  have all : ∀ a b c d : Fin 4, Order a b c d → ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d := by decide
  have four : ∀ f : Fin 4 → ℝ, ∑ x, f x = f a + f b + f c + f d := fun f => by
    have u : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext z; simpa using all a b c d o z
    rw [u, Finset.sum_insert (by simp [o.1, o.2.1, o.2.2.1]), Finset.sum_insert (by simp [o.2.2.2.1, o.2.2.2.2.1]),
      Finset.sum_pair o.2.2.2.2.2]
    ring
  have h1' : (lot p a : ℝ) ≤ lot (p + voter i) a := by exact_mod_cast h1
  have h2' : (lot p a : ℝ) + lot p b ≤ lot (p + voter i) a + lot (p + voter i) b := by exact_mod_cast h2
  have h3' : (lot p a : ℝ) + lot p b + lot p c ≤ lot (p + voter i) a + lot (p + voter i) b + lot (p + voter i) c := by
    exact_mod_cast h3
  have s1 := (lottery_lot 6 p (by omega)).2
  have s2 := (lottery_lot 6 (p + voter i) (by rw [size_add, size_voter]; omega)).2
  rw [four] at s1 s2
  simp only [Finset.sum_filter, four, ha, hb, hc, hd]
  simp only [lottery] at s1 s2 ⊢
  have e := all a b c d o z
  generalize (lot p a : ℝ) = A, (lot p b : ℝ) = B, (lot p c : ℝ) = C, (lot p d : ℝ) = D,
    (lot (p + voter i) a : ℝ) = A', (lot (p + voter i) b : ℝ) = B', (lot (p + voter i) c : ℝ) = C',
    (lot (p + voter i) d : ℝ) = D' at h1' h2' h3' s1 s2 ⊢
  rcases e with e | e | e | e <;> simp only [e, ha, hb, hc, hd] <;> norm_num <;> linarith

/-- **Lotteries, four alternatives**: a rule that elects the Condorcet winner with probability 1 and satisfies the join
inequality exists up to six voters, with participation as well, and not up to seven, even without it. -/
theorem threshold_lot :
    (∃ L : Prof → Fin 4 → ℝ, Lot 6 L ∧ CondLot 6 L ∧ ConsLot 6 L ∧ PartLot 6 L) ∧
      ¬ ∃ L : Prof → Fin 4 → ℝ, Lot 7 L ∧ CondLot 7 L ∧ ConsLot 7 L :=
  ⟨⟨lottery, lottery_lot 6, lottery_cond 6, lottery_cons, lottery_part⟩, lot7⟩

/-! ### The deterministic rule -/

/-- The Condorcet winner, and otherwise the Borda winner, ties broken by the larger support and then in the order
a, b, c, d. -/
def black (p : Prof) : Fin 4 := bl (size p) (view p 0 1 2 3)

lemma base : Order 0 1 2 3 := by decide

lemma bl_eq (s ab ac ad bc bd cd : ℕ) : bl s (ab, ac, ad, bc, bd, cd) =
    if bk s (s - ab) bc bd ≤ bk s ab ac ad ∧ bk s (s - ac) (s - bc) cd ≤ bk s ab ac ad ∧
      bk s (s - ad) (s - bd) (s - cd) ≤ bk s ab ac ad then 0
    else if bk s (s - ac) (s - bc) cd ≤ bk s (s - ab) bc bd ∧ bk s (s - ad) (s - bd) (s - cd) ≤ bk s (s - ab) bc bd then 1
    else if bk s (s - ad) (s - bd) (s - cd) ≤ bk s (s - ac) (s - bc) cd then 2 else 3 := rfl

/-- The Condorcet winner is elected, as long as the keys of the others are below 1000. -/
theorem black_cond (p : Prof) (x : Fin 4) (hN : size p ≤ 4) (h : CW p x) : black p = x := by
  have s1 := pref_swap p (show (0 : Fin 4) ≠ 1 by decide)
  have s2 := pref_swap p (show (0 : Fin 4) ≠ 2 by decide)
  have s3 := pref_swap p (show (0 : Fin 4) ≠ 3 by decide)
  have s4 := pref_swap p (show (1 : Fin 4) ≠ 2 by decide)
  have s5 := pref_swap p (show (1 : Fin 4) ≠ 3 by decide)
  have s6 := pref_swap p (show (2 : Fin 4) ≠ 3 by decide)
  have top : ∀ {s a b c : ℕ}, s < 2 * min a (min b c) → bk s a b c = 1000 := fun h => by rw [bk, ite_eq_left h]
  have low : ∀ {s a b c : ℕ}, s ≤ 4 → a ≤ s → b ≤ s → c ≤ s → ¬ s < 2 * min a (min b c) → bk s a b c < 1000 :=
    fun h1 h2 h3 h4 h => by rw [bk, ite_eq_right h]; omega
  have c : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by clear h; revert x; decide
  rcases c with rfl | rfl | rfl | rfl
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have A := top (s := size p) (a := pref p 0 1) (b := pref p 0 2) (c := pref p 0 3) (by omega)
    have B := low (s := size p) (a := size p - pref p 0 1) (b := pref p 1 2) (c := pref p 1 3) hN (by omega) (by omega) (by omega) (by omega)
    have C := low (s := size p) (a := size p - pref p 0 2) (b := size p - pref p 1 2) (c := pref p 2 3) hN (by omega) (by omega) (by omega) (by omega)
    have D := low (s := size p) (a := size p - pref p 0 3) (b := size p - pref p 1 3) (c := size p - pref p 2 3) hN (by omega) (by omega) (by omega) (by omega)
    rw [black, view, bl_eq]
    rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
  · have h1 := h 0 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have A := low (s := size p) (a := pref p 0 1) (b := pref p 0 2) (c := pref p 0 3) hN (by omega) (by omega) (by omega) (by omega)
    have B := top (s := size p) (a := size p - pref p 0 1) (b := pref p 1 2) (c := pref p 1 3) (by omega)
    have C := low (s := size p) (a := size p - pref p 0 2) (b := size p - pref p 1 2) (c := pref p 2 3) hN (by omega) (by omega) (by omega) (by omega)
    have D := low (s := size p) (a := size p - pref p 0 3) (b := size p - pref p 1 3) (c := size p - pref p 2 3) hN (by omega) (by omega) (by omega) (by omega)
    rw [black, view, bl_eq]
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  · have h1 := h 0 (by decide)
    have h2 := h 1 (by decide)
    have h3 := h 3 (by decide)
    have A := low (s := size p) (a := pref p 0 1) (b := pref p 0 2) (c := pref p 0 3) hN (by omega) (by omega) (by omega) (by omega)
    have B := low (s := size p) (a := size p - pref p 0 1) (b := pref p 1 2) (c := pref p 1 3) hN (by omega) (by omega) (by omega) (by omega)
    have C := top (s := size p) (a := size p - pref p 0 2) (b := size p - pref p 1 2) (c := pref p 2 3) (by omega)
    have D := low (s := size p) (a := size p - pref p 0 3) (b := size p - pref p 1 3) (c := size p - pref p 2 3) hN (by omega) (by omega) (by omega) (by omega)
    rw [black, view, bl_eq]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have h1 := h 0 (by decide)
    have h2 := h 1 (by decide)
    have h3 := h 2 (by decide)
    have A := low (s := size p) (a := pref p 0 1) (b := pref p 0 2) (c := pref p 0 3) hN (by omega) (by omega) (by omega) (by omega)
    have B := low (s := size p) (a := size p - pref p 0 1) (b := pref p 1 2) (c := pref p 1 3) hN (by omega) (by omega) (by omega) (by omega)
    have C := low (s := size p) (a := size p - pref p 0 2) (b := size p - pref p 1 2) (c := pref p 2 3) hN (by omega) (by omega) (by omega) (by omega)
    have D := top (s := size p) (a := size p - pref p 0 3) (b := size p - pref p 1 3) (c := size p - pref p 2 3) (by omega)
    rw [black, view, bl_eq]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Up to four voters: if two electorates elect the same alternative, so does their union. -/
theorem black_cons {p q : Prof} (hp : 0 < size p) (hq : 0 < size q) (hN : size (p + q) ≤ 4) (h : black p = black q) :
    black (p + q) = black p := by
  have main : ∀ {p q : Prof}, 0 < size p → size p ≤ size q → size (p + q) ≤ 4 → black p = black q →
      black (p + q) = black p := by
    intro p q hp hpq hN h
    rw [size_add] at hN
    have h1 := black_all (black p) (size p) (by omega) hp (size q) (by omega) hpq
    rw [checkB, List.all_eq_true] at h1
    have h2 := h1 _ (List.mem_filter.2 ⟨view_mem p base, beq_self_eq_true _⟩)
    rw [List.all_eq_true] at h2
    have h3 := beq_iff_eq.1 (h2 _ (List.mem_filter.2 ⟨view_mem q base, beq_iff_eq.2 h.symm⟩))
    rw [black, size_add, view_add]
    exact h3
  rcases le_total (size p) (size q) with l | l
  · exact main hp l hN h
  · have := main hq l (by rw [size_add] at hN ⊢; omega) h.symm
    rw [add_comm p q, this, h]

/-- Up to four voters with the added one: nobody is worse off by voting. -/
theorem black_part {p : Prof} (i : Fin 24) (hN : size p + 1 ≤ 4) : rk i (black (p + voter i)) ≤ rk i (black p) := by
  have v : view (voter i) 0 1 2 3 = vec i := by simp only [view, vec, pref_voter]
  obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.1 (view_mem p base)
  have m : ∀ w : Fin 4, w ∈ [0, 1, 2, 3] := by decide
  have h := black_ext (by omega : size p < 4) (List.mem_range.1 hj)
  rw [checkP, List.all_eq_true] at h
  have h1 := h _ (votes_mem i)
  rw [List.all_eq_true] at h1
  have h3 := h1 _ (m (black p))
  rw [List.all_eq_true] at h3
  have h2 := of_decide_eq_true (h3 _ (List.mem_filter.2 ⟨hcj, beq_self_eq_true _⟩))
  rw [place_rk, place_rk] at h2
  rw [black, size_add, size_voter, view_add, v]
  exact h2

/-- **Deterministic rules, four alternatives**: up to four voters there is a rule that elects the Condorcet winner, is
consistent on joins and satisfies participation. -/
theorem exists_det : ∃ W : Prof → Fin 4, (∀ p x, size p ≤ 4 → CW p x → W p = x) ∧
    (∀ p q, 0 < size p → 0 < size q → size (p + q) ≤ 4 → W p = W q → W (p + q) = W p) ∧
    ∀ p i, size p + 1 ≤ 4 → rk i (W (p + voter i)) ≤ rk i (W p) :=
  ⟨black, black_cond, fun _ _ hp hq hN h => black_cons hp hq hN h, fun _ i hN => black_part i hN⟩

end FourAlternatives
