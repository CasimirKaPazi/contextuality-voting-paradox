module

public import Mathlib

@[expose] public section

/-!
# How cycles of three compose

The statements of *How Cycles Compose* (`notes/loops/how-cycles-compose.md`). A tournament is a
relation `R` with exactly one of `R x y`, `R y x` for `x ≠ y` and not `R x x`. A cycle of three is
`R x y`, `R y z`, `R z x`. An assignment `s` gives every pair that is beaten an element of a group:
"the same" or "not" for the group of order two.

* `closes_on_triples`: if `s` closes on all triples, transitive ones included, it comes from one
  value for each alternative, so it closes around every loop.
* `five_cycles`, `five_loop`: with five alternatives in a circle, each beating the next two, "not"
  on the steps of two is consistent on every cycle of three and gives five nots around 0, 2, 4, 1, 3.
* `seven_common`, `seven_two`, `seven_cycles`, `seven_loop`: the tournament of order seven with the
  steps 1, 2, 4: every pair has a common superior, every pair lies in exactly two cycles of three,
  and "not" on the steps 1 and 2 is consistent on every cycle of three and not around 0, 1, …, 6.
* `seven_only`: if every pair lies in exactly two cycles of three, there are seven alternatives.
-/

namespace CyclesCompose

open Finset

/-- An assignment in a commutative group that closes on all triples comes from values. -/
theorem closes_on_triples {A G : Type*} [AddCommGroup G] [Nonempty A] (s : A → A → G)
    (hs : ∀ x y, s x y + s y x = 0) (h : ∀ x y z, s x y + s y z + s z x = 0) : ∃ v : A → G, ∀ x y, s x y = v y - v x := by
  obtain ⟨o⟩ := ‹Nonempty A›
  refine ⟨fun x => s o x, fun x y => ?_⟩
  have h1 := h o x y
  have h2 := hs y o
  rw [eq_sub_iff_add_eq, eq_comm, ← sub_eq_zero]
  calc s o y - (s x y + s o x) = (s y o + s o y) - (s o x + s x y + s y o) := by abel
    _ = 0 := by rw [h1, h2, sub_zero]

/-- Five alternatives in a circle; each beats the next two. -/
def five (i j : ZMod 5) : Prop := j - i = 1 ∨ j - i = 2

instance : DecidableRel five := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- "Not" on the steps of two. -/
def fiveNot (i j : ZMod 5) : ZMod 2 := if j - i = 2 then 1 else 0

theorem five_cycles : ∀ x y z, five x y → five y z → five z x →
    fiveNot x y + fiveNot y z + fiveNot z x = 0 := by decide

theorem five_loop : five 0 2 ∧ five 2 4 ∧ five 4 1 ∧ five 1 3 ∧ five 3 0 ∧
    fiveNot 0 2 + fiveNot 2 4 + fiveNot 4 1 + fiveNot 1 3 + fiveNot 3 0 = 1 := by decide

/-- Seven alternatives in a circle; each beats those 1, 2 and 4 steps on. -/
def seven (i j : ZMod 7) : Prop := j - i = 1 ∨ j - i = 2 ∨ j - i = 4

instance : DecidableRel seven := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- "Not" on the steps 1 and 2. -/
def sevenNot (i j : ZMod 7) : ZMod 2 := if j - i = 1 ∨ j - i = 2 then 1 else 0

theorem seven_common : ∀ x y, x ≠ y → ∃ z, seven z x ∧ seven z y := by decide

theorem seven_two : ∀ x y, seven x y → #{z | seven y z ∧ seven z x} = 2 := by decide

theorem seven_cycles : ∀ x y z, seven x y → seven y z → seven z x →
    sevenNot x y + sevenNot y z + sevenNot z x = 0 := by decide

theorem seven_loop : (∀ i, seven i (i + 1)) ∧ ∑ i, sevenNot i (i + 1) = 1 := by decide

/-- If every pair lies in exactly two cycles of three, there are seven alternatives. `M x y` is 1
when `x` beats `y` and 0 otherwise. -/
theorem seven_only {A : Type*} [Fintype A] [DecidableEq A] (M : A → A → ℤ)
    (h01 : ∀ x y, M x y = 0 ∨ M x y = 1) (hd : ∀ x, M x x = 0)
    (ht : ∀ x y, x ≠ y → M x y + M y x = 1) (h2 : 2 ≤ Fintype.card A)
    (hc : ∀ x y, M x y = 1 → ∑ z, M y z * M z x = 2) : Fintype.card A = 7 := by
  have hsplit : ∀ x y, M x y + M y x = 1 - if x = y then 1 else 0 := fun x y => by
    by_cases h : x = y
    · subst h; simp [hd]
    · simp [h, ht x y h]
  let o : A → ℤ := fun x => ∑ y, M x y
  let i : A → ℤ := fun x => ∑ y, M y x
  have hoi : ∀ x, o x + i x = Fintype.card A - 1 := fun x => by
    simp only [o, i, ← sum_add_distrib, hsplit]
    simp
  have hc' : ∀ x y, M x y * ∑ z, M y z * M z x = 2 * M x y := fun x y => by
    rcases h01 x y with h | h
    · simp [h]
    · rw [hc x y h, h]; norm_num
  -- cycles through x counted by the arc out of x and by the arc into x
  have e1 : ∀ x, ∑ y, ∑ z, M x y * (M y z * M z x) = 2 * o x := fun x => by
    simp only [← mul_sum, hc', o]
  have e2 : ∀ x, ∑ y, ∑ z, M x y * (M y z * M z x) = 2 * i x := fun x => by
    rw [sum_comm]
    simp only [i, mul_sum, ← hc']
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
  have hreg : ∀ x, 2 * o x = Fintype.card A - 1 := fun x => by
    have := e1 x; have := e2 x; have := hoi x
    linarith
  obtain ⟨x⟩ : Nonempty A := Fintype.card_pos_iff.1 (by omega)
  -- arcs out of those that x beats
  have hy : ∀ y z, M x y * M y z = M x y * M y z * M x z + M x y * (M y z * M z x) := by
    intro y z
    by_cases h : z = x
    · subst h
      have : M z y * M y z = 0 := by
        by_cases h' : z = y
        · subst h'; simp [hd]
        · have := ht z y h'
          rcases h01 z y with h0 | h0
          · simp [h0]
          · have : M y z = 0 := by linarith
            simp [this]
      rw [this]; simp [hd]
    · have := ht x z (Ne.symm h)
      calc M x y * M y z = M x y * M y z * (M x z + M z x) := by rw [this, mul_one]
        _ = _ := by ring
  have f1 : ∑ y, ∑ z, M x y * M y z = o x * o x := by
    simp only [← mul_sum]
    have : ∀ y, ∑ z, M y z = o x := fun y => by
      have := hreg y; have := hreg x
      change o y = o x
      linarith
    simp only [this, ← sum_mul]
  have hsq : ∀ y, M x y * M x y = M x y := fun y => by rcases h01 x y with h | h <;> simp [h]
  have f2 : 2 * ∑ y, ∑ z, M x y * M y z * M x z = o x * o x - o x := by
    have s1 : ∑ y, ∑ z, M x y * M y z * M x z = ∑ y, ∑ z, M x y * M z y * M x z := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    calc 2 * ∑ y, ∑ z, M x y * M y z * M x z
        = ∑ y, ∑ z, M x y * M x z * (M y z + M z y) := by
          rw [two_mul]
          nth_rewrite 2 [s1]
          simp only [← sum_add_distrib]
          exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      _ = ∑ y, (∑ z, M x y * M x z - M x y * M x y) := by
          refine sum_congr rfl fun y _ => ?_
          simp only [hsplit, mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq,
            mem_univ, ite_true]
      _ = o x * o x - o x := by
          simp only [hsq, sum_sub_distrib, ← mul_sum, ← sum_mul]
          rfl
  have f3 : o x * o x = ∑ y, ∑ z, M x y * M y z * M x z + 2 * o x := by
    rw [← f1, ← e1 x, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => hy y z
  have h3 : o x * (o x - 3) = 0 := by linarith
  have hx := hreg x
  have hn : (2 : ℤ) ≤ Fintype.card A := by exact_mod_cast h2
  rcases mul_eq_zero.1 h3 with h | h
  · rw [h] at hx; linarith
  · have : (Fintype.card A : ℤ) = 7 := by linarith
    exact_mod_cast this

end CyclesCompose
