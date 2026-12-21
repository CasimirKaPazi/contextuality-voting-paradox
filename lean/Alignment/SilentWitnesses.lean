/-
  *Who Has to Be Silent* (`notes/alignment/who-has-to-be-silent.md`).

  Setting. A proposal has a common part, worth w j to each member j of a group
  that sees everything and v to one outside it who does not, and a taking of l
  from the one outside, which yields κ l to be divided among the members. Each
  member can stop the proposal; a share d of the common part can then still be
  had. Member j gives weight a j < 1 to the payoff of the one outside and
  1 − a j to its own. `odds a j` is a j / (1 − a j).

  * `passes_iff` (Proposition 1): some division of κ l is stopped by nobody
    exactly when (R − κ) l ≤ (1 − d)(W + R v), with R the sum of the odds and
    W that of the w j.
  * `no_bound`, `bound`, `split`: with R ≤ κ every taking passes; with R > κ
    the bound on l; with d = 1 none passes.
  * `sees_own`: one who sees what is taken from itself, a j = 1, lets pass
    only l ≤ (1 − d) v.
  * `quorum_iff` (Proposition 2): where q members have to be silent and
    nothing is lost by stopping, a taking passes exactly when the odds of some
    q members add up to at most κ.
  * `chance_le` (Proposition 3): with chances F (b j) that j is silent at the
    share b j of what is taken, the chance that all n are is at most
    F (2κ/n) ^ ⌈n/2⌉.

  That stopping is a choice each member makes given that the others are
  silent is in the setting, as is that members know all numbers.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace SilentWitnesses

variable {J : Type*}

/-- Member j lets the proposal pass with the part b of what is taken. -/
def Silent (a w b v l d : ℝ) : Prop :=
  d * ((1 - a) * w + a * v) ≤ (1 - a) * (w + b) + a * (v - l)

noncomputable def odds (a : ℝ) : ℝ := a / (1 - a)

lemma silent_iff {a w b v l d : ℝ} (ha : a < 1) :
    Silent a w b v l d ↔ odds a * (l - (1 - d) * v) - (1 - d) * w ≤ b := by
  have h : 0 < 1 - a := by linarith
  have e : odds a * (1 - a) = a := div_mul_cancel₀ _ h.ne'
  have : (odds a * (l - (1 - d) * v) - (1 - d) * w) * (1 - a) =
      a * (l - (1 - d) * v) - (1 - d) * w * (1 - a) := by
    rw [sub_mul, mul_right_comm, e]
  rw [← mul_le_mul_iff_of_pos_right (b := odds a * (l - (1 - d) * v) - (1 - d) * w) h, this]
  unfold Silent
  constructor <;> intro h <;> linarith

/-- Some division of what the taking yields is stopped by nobody. -/
def Passes [Fintype J] (a w : J → ℝ) (v l d κ : ℝ) : Prop :=
  ∃ b : J → ℝ, ∑ j, b j = κ * l ∧ ∀ j, Silent (a j) (w j) (b j) v l d

/-- **Proposition 1.** -/
theorem passes_iff [Fintype J] [Nonempty J] {a : J → ℝ} (w : J → ℝ) (v l d κ : ℝ)
    (ha : ∀ j, a j < 1) : Passes a w v l d κ ↔
      (∑ j, odds (a j) - κ) * l ≤ (1 - d) * (∑ j, w j + (∑ j, odds (a j)) * v) := by
  classical
  have e : ∑ j, (odds (a j) * (l - (1 - d) * v) - (1 - d) * w j) =
      (∑ j, odds (a j)) * (l - (1 - d) * v) - (1 - d) * ∑ j, w j := by
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
  constructor
  · rintro ⟨b, hb, h⟩
    have : ∑ j, (odds (a j) * (l - (1 - d) * v) - (1 - d) * w j) ≤ ∑ j, b j :=
      sum_le_sum fun j _ => (silent_iff (ha j)).1 (h j)
    rw [e, hb] at this
    nlinarith
  · intro h
    obtain ⟨i⟩ := ‹Nonempty J›
    set c : J → ℝ := fun j => odds (a j) * (l - (1 - d) * v) - (1 - d) * w j
    have hc : ∑ j, c j ≤ κ * l := by rw [e]; nlinarith
    refine ⟨fun j => c j + if j = i then κ * l - ∑ j, c j else 0, ?_, fun j => ?_⟩
    · rw [sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]; ring
    · rw [silent_iff (ha j)]
      dsimp only
      split_ifs
      · linarith
      · simp [c]

/-- Regard that adds up to no more than the yield sets no bound. -/
theorem no_bound [Fintype J] [Nonempty J] {a w : J → ℝ} {v l d κ : ℝ} (ha : ∀ j, a j < 1)
    (ha0 : ∀ j, 0 ≤ a j) (hw : ∀ j, 0 ≤ w j) (hv : 0 ≤ v) (hd : d ≤ 1) (hl : 0 ≤ l)
    (h : ∑ j, odds (a j) ≤ κ) : Passes a w v l d κ := by
  rw [passes_iff w v l d κ ha]
  have hR : 0 ≤ ∑ j, odds (a j) :=
    sum_nonneg fun j _ => div_nonneg (ha0 j) (by linarith [ha j])
  have hW : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => hw j
  have h1 : (∑ j, odds (a j) - κ) * l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hl
  have h2 : 0 ≤ (1 - d) * (∑ j, w j + (∑ j, odds (a j)) * v) :=
    mul_nonneg (by linarith) (add_nonneg hW (mul_nonneg hR hv))
  linarith

/-- Regard that adds up to more than the yield bounds the taking. -/
theorem bound [Fintype J] [Nonempty J] {a w : J → ℝ} {v l d κ : ℝ} (ha : ∀ j, a j < 1)
    (h : κ < ∑ j, odds (a j)) : Passes a w v l d κ ↔
      l ≤ (1 - d) * (∑ j, w j + (∑ j, odds (a j)) * v) / (∑ j, odds (a j) - κ) := by
  rw [passes_iff w v l d κ ha, le_div_iff₀ (by linarith), mul_comm]

/-- Where the common part can be had without the taking, none passes. -/
theorem split [Fintype J] [Nonempty J] {a w : J → ℝ} {v l κ : ℝ} (ha : ∀ j, a j < 1)
    (h : κ < ∑ j, odds (a j)) (hl : 0 < l) : ¬ Passes a w v l 1 κ := by
  rw [bound ha h]
  simpa using hl

/-- One who sees what is taken from itself. -/
theorem sees_own (w b v l d : ℝ) : Silent 1 w b v l d ↔ l ≤ (1 - d) * v := by
  unfold Silent
  constructor <;> intro h <;> linarith

/-- **Proposition 2.** The set S of silent members, q of them, shares the yield. -/
theorem quorum_iff {a : J → ℝ} (w : J → ℝ) (v κ : ℝ) {l : ℝ} (hl : 0 < l) (ha : ∀ j, a j < 1)
    {q : ℕ} (hq : 0 < q) :
    (∃ S : Finset J, S.card = q ∧ ∃ b : J → ℝ, ∑ j ∈ S, b j = κ * l ∧
      ∀ j ∈ S, Silent (a j) (w j) (b j) v l 1) ↔
      ∃ S : Finset J, S.card = q ∧ ∑ j ∈ S, odds (a j) ≤ κ := by
  classical
  refine exists_congr fun S => and_congr_right fun hS => ?_
  have key : ∀ j b, Silent (a j) (w j) b v l 1 ↔ odds (a j) * l ≤ b := fun j b => by
    rw [silent_iff (ha j)]; simp
  constructor
  · rintro ⟨b, hb, h⟩
    have : ∑ j ∈ S, odds (a j) * l ≤ ∑ j ∈ S, b j := sum_le_sum fun j hj => (key j _).1 (h j hj)
    rw [hb, ← sum_mul] at this
    exact le_of_mul_le_mul_right this hl
  · intro h
    obtain ⟨i, hi⟩ : S.Nonempty := card_pos.mp (hS ▸ hq)
    have h' : (∑ j ∈ S, odds (a j)) * l ≤ κ * l := mul_le_mul_of_nonneg_right h hl.le
    refine ⟨fun j => odds (a j) * l + if j = i then κ * l - (∑ j ∈ S, odds (a j)) * l else 0,
      ?_, fun j _ => (key j _).2 ?_⟩
    · rw [sum_add_distrib, sum_ite_eq' S i, ite_eq_left hi, ← sum_mul]; ring
    · dsimp only
      split_ifs <;> linarith

/-- **Proposition 3.** -/
theorem chance_le [Fintype J] [Nonempty J] {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x)
    (h1 : ∀ x, F x ≤ 1) {κ : ℝ} (hκ : 0 ≤ κ) {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : ∑ j, b j ≤ κ) :
    ∏ j, F (b j) ≤ F (2 * κ / Fintype.card J) ^ ((Fintype.card J + 1) / 2) := by
  classical
  set n := Fintype.card J
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  set A := univ.filter fun j => b j ≤ 2 * κ / n
  set D := univ.filter fun j => ¬ b j ≤ 2 * κ / n
  have hc : A.card + D.card = n := by
    simp only [A, D, card_filter_add_card_filter_not, card_univ, n]
  have hD : 2 * D.card < n ∨ D.card = 0 := by
    by_cases hz : D.card = 0
    · exact Or.inr hz
    left
    have hne : D.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hz)
    have a1 : ∑ _j ∈ D, 2 * κ / n < ∑ j ∈ D, b j :=
      sum_lt_sum_of_nonempty hne fun j hj => not_le.mp (mem_filter.mp hj).2
    have a2 : ∑ j ∈ D, b j ≤ ∑ j, b j := sum_le_univ_sum_of_nonneg hb
    rw [sum_const, nsmul_eq_mul] at a1
    have a3 : (D.card : ℝ) * (2 * κ / n) < κ := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hn] at a3
    have hκ' : 0 < κ := by
      rcases hκ.eq_or_lt with h | h
      · rw [← h] at a3; simp at a3
      · exact h
    have : (2 * D.card : ℝ) < n := by nlinarith
    exact_mod_cast this
  have hA : (n + 1) / 2 ≤ A.card := by omega
  calc ∏ j, F (b j) ≤ ∏ j ∈ A, F (b j) :=
        prod_le_prod_of_subset_of_le_one₀ (subset_univ A) (fun j _ => h0 _) fun j _ _ => h1 _
    _ ≤ ∏ _j ∈ A, F (2 * κ / n) :=
        prod_le_prod₀ (fun j _ => h0 _) fun j hj => hF (mem_filter.mp hj).2
    _ = F (2 * κ / n) ^ A.card := prod_const _
    _ ≤ _ := pow_le_pow_of_le_one (h0 _) (h1 _) hA

end SilentWitnesses
