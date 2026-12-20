/-
  Three and four candidates: the remarks on Pfaffians in *The Leader Rule with Memory as Fictitious Play*
  (`notes/alignment/leader-rule-fictitious-play.md`, Section 3).

  * `cycle_vec`, `cycle_max`: the weights of a cycle of three a → b → c → a are the Pfaffians of Proposition 8
    of *Equality of Voters and Alternatives*: each candidate has the margin between the other two. Divided
    by their sum they are a maximal lottery, with margin zero against each of the three.
  * `full_zero`: a maximal lottery that gives every candidate positive weight has margin zero against each.
  * `four_not_full`: four candidates with odd margins never all have positive weight in a maximal lottery:
    the first weight times the Pfaffian is a combination of the four margins of the lottery, and the
    Pfaffian is a sum of three odd numbers.
-/
module

public import Mathlib
public import Symmetry.ClonesMaximal
public import Symmetry.Pfaffian

@[expose] public section

open Finset ClonesMaximal Pfaffian

namespace PfaffianCycles

/-- **The Pfaffians of a cycle of three**: the margin between the other two. -/
theorem cycle_vec {α : Type*} {G : α → α → ℝ} (hG : Skew G) (a b c : α) :
    vec G ![a, b, c] = ![G b c, G c a, G a b] := by
  funext j
  fin_cases j
  · simp [vec, pf, Fin.succAbove]
  · simp [vec, pf, Fin.succAbove, hG a c]
  · simp [vec, pf, Fin.succAbove]

/-- **The maximal lottery of a cycle of three** 0 → 1 → 2 → 0. -/
theorem cycle_max {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) (h01 : 0 < G 0 1) (h12 : 0 < G 1 2)
    (h20 : 0 < G 2 0) :
    IsMaxL G (fun j => vec G ![0, 1, 2] j / ∑ i, vec G ![0, 1, 2] i) ∧
      ∀ y, ∑ x, vec G ![0, 1, 2] x / (∑ i, vec G ![0, 1, 2] i) * G x y = 0 := by
  have hv := cycle_vec hG 0 1 2
  have hs : ∑ i, vec G ![0, 1, 2] i = G 1 2 + G 2 0 + G 0 1 := by
    rw [hv]; simp [Fin.sum_univ_three]
  have hpos : 0 < ∑ i, vec G ![0, 1, 2] i := by rw [hs]; positivity
  have hz : ∀ y, ∑ x, vec G ![0, 1, 2] x / (∑ i, vec G ![0, 1, 2] i) * G x y = 0 := fun y => by
    have e : ∑ x, vec G ![0, 1, 2] x * G x y = 0 := by
      have h := prop8a_ker (G := G) hG (k := 1) ![0, 1, 2] y
      have hid : ∀ x : Fin 3, (![0, 1, 2] : Fin 3 → Fin 3) x = x := by decide
      rw [← h]
      exact sum_congr rfl fun x _ => by rw [hid, hid]
    rw [sum_congr rfl fun x _ => div_mul_eq_mul_div _ _ _, ← sum_div, e, zero_div]
  refine ⟨⟨fun j => div_nonneg ?_ hpos.le, by rw [← sum_div, div_self hpos.ne'], fun y => (hz y).ge⟩,
    hz⟩
  rw [hv]
  fin_cases j
  · exact h12.le
  · exact h20.le
  · exact h01.le

/-- A maximal lottery with full support has margin zero against every candidate. -/
theorem full_zero {α : Type*} [Fintype α] {G : α → α → ℝ} (hG : Skew G) {π : α → ℝ}
    (h : IsMaxL G π) (hfull : ∀ a, 0 < π a) (b : α) : ∑ a, π a * G a b = 0 := by
  have h0 : ∑ b, π b * ∑ a, π a * G a b = 0 := by
    have e : ∑ b, π b * ∑ a, π a * G a b = -∑ b, π b * ∑ a, π a * G a b := by
      conv_lhs => simp only [mul_sum]; rw [sum_comm]
      simp only [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hG a b]; ring
    linarith
  have h1 := (sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (h.1 b) (h.2.2 b)).1 h0 b (mem_univ b)
  exact (mul_eq_zero.1 h1).resolve_left (hfull b).ne'

/-- **Four candidates with odd margins** never all have positive weight in a maximal lottery. -/
theorem four_not_full (G : Fin 4 → Fin 4 → ℤ) (hG : ∀ a b, G a b = -G b a)
    (hodd : ∀ a b, a ≠ b → Odd (G a b)) {π : Fin 4 → ℝ}
    (h : IsMaxL (fun a b => (G a b : ℝ)) π) : ∃ a, π a = 0 := by
  by_contra hn
  push Not at hn
  have hfull : ∀ a, 0 < π a := fun a => lt_of_le_of_ne (h.1 a) (Ne.symm (hn a))
  have hsk : Skew fun a b => (G a b : ℝ) := fun a b => by
    change (G a b : ℝ) = -(G b a : ℝ); rw [hG a b]; push_cast; ring
  have hz := full_zero hsk h hfull
  have pf : Odd (G 0 1 * G 2 3 - G 0 2 * G 1 3 + G 0 3 * G 1 2) :=
    (((hodd 0 1 (by decide)).mul (hodd 2 3 (by decide))).sub_odd
      ((hodd 0 2 (by decide)).mul (hodd 1 3 (by decide)))).add_odd
      ((hodd 0 3 (by decide)).mul (hodd 1 2 (by decide)))
  have pf0 : ((G 0 1 * G 2 3 - G 0 2 * G 1 3 + G 0 3 * G 1 2 : ℤ) : ℝ) ≠ 0 := by
    intro h0
    rw [Int.cast_eq_zero.1 h0] at pf
    exact absurd pf (by decide)
  have e1 := hz 1
  have e2 := hz 2
  have e3 := hz 3
  simp only [Fin.sum_univ_four] at e1 e2 e3
  have s : ∀ a, (G a a : ℝ) = 0 := fun a => by have := hsk a a; simp only at this; linarith
  have s21 : (G 2 1 : ℝ) = -G 1 2 := hsk 2 1
  have s31 : (G 3 1 : ℝ) = -G 1 3 := hsk 3 1
  have s32 : (G 3 2 : ℝ) = -G 2 3 := hsk 3 2
  rw [s, s21, s31] at e1
  rw [s, s32] at e2
  rw [s] at e3
  have key : π 0 * ((G 0 1 * G 2 3 - G 0 2 * G 1 3 + G 0 3 * G 1 2 : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination (G 2 3 : ℝ) * e1 - (G 1 3 : ℝ) * e2 + (G 1 2 : ℝ) * e3
  exact (mul_ne_zero (hn 0) pf0) key

end PfaffianCycles
