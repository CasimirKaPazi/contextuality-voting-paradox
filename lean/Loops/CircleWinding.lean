/-
  The winding number of placements on the circle: *Cycles and Twists*
  (`papers/drafts/cycles-and-twists.md`), Proposition 4, on the circle ℝ/ℤ itself.

  A placement gives every alternative a real number, read modulo 1. `short t` is the step of size at
  most one half that t is modulo 1. For `x : ZMod n → ℝ` the walk goes from `x i` to `x (i + 1)`, and
  its i-th step is `short (x i − x (i + 1))`: positive when `x i` is above `x (i + 1)`, that is, less
  than half a turn ahead (`above_iff`, with `CircleTournaments.Above`).

  * `winding_exists`: the steps of a closed walk add up to a whole number, the winding number.
  * `lift_iff`: the placement lifts to the line, with the same steps, exactly when the steps add up
    to zero.
  * `winding_up`: if all n steps go up, the winding number w satisfies 1 ≤ w and 2 w < n;
    `winding_down` the same downwards. `winding_needs`: w ≥ 1 needs more than 2 w steps up.
  * `three_cycle`, `three_reverse`, `three_transitive`: **Proposition 4** for three alternatives. The
    winding number is 1 for the cycle, −1 for the reverse cycle and 0 for every other tournament,
    so the placement lifts exactly when there is no cycle (`three_lifts`).

  `Loops.ValueSpaces` has the same with whole steps on a circle of whole circumference, given with
  the closing of the walk as a hypothesis, and that every winding number allowed occurs.
-/
module

public import Mathlib
public import Loops.CircleTournaments

@[expose] public section

open Finset CircleTournaments

namespace CircleWinding

/-- The step of size at most one half that t is modulo 1. -/
noncomputable def short (t : ℝ) : ℝ := if Int.fract t < 1 / 2 then Int.fract t else Int.fract t - 1

lemma short_mod (t : ℝ) : ∃ k : ℤ, short t = t + k := by
  unfold short
  split_ifs
  · exact ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩
  · exact ⟨-⌊t⌋ - 1, by rw [Int.fract]; push_cast; ring⟩

lemma short_lt (t : ℝ) : short t < 1 / 2 := by
  have := Int.fract_lt_one t
  unfold short; split_ifs <;> linarith

lemma short_ge (t : ℝ) : -(1 / 2) ≤ short t := by
  have := Int.fract_nonneg t
  unfold short; split_ifs <;> linarith

/-- A positive step is "above" on the circle. -/
theorem above_iff (u v : ℝ) : Above u v ↔ 0 < short (u - v) := by
  have h1 := Int.fract_lt_one (u - v)
  unfold Above short
  split_ifs with h
  · exact and_iff_left h
  · exact ⟨fun h' => absurd h'.2 h, fun h' => by linarith⟩

/-- The step back is the opposite, except between opposite points. -/
lemma short_neg {u v : ℝ} (h : short (u - v) ≠ -(1 / 2)) : short (v - u) = -short (u - v) := by
  obtain ⟨j, hj⟩ := short_mod (u - v)
  obtain ⟨k, hk⟩ := short_mod (v - u)
  have h1 := short_lt (u - v)
  have h2 := lt_of_le_of_ne (short_ge (u - v)) (Ne.symm h)
  have h3 := short_lt (v - u)
  have h4 := short_ge (v - u)
  have e : short (u - v) + short (v - u) = ((j + k : ℤ) : ℝ) := by rw [hj, hk]; push_cast; ring
  have l1 : ((j + k : ℤ) : ℝ) < 1 := by rw [← e]; linarith
  have l2 : (-1 : ℝ) < ((j + k : ℤ) : ℝ) := by rw [← e]; linarith
  have m1 : j + k < 1 := by exact_mod_cast l1
  have m2 : -1 < j + k := by exact_mod_cast l2
  have : j + k = 0 := by omega
  rw [this] at e
  push_cast at e
  linarith

section Walk

variable {n : ℕ} [NeZero n]

/-- The i-th step of the walk round the placement. -/
noncomputable def stepAt (x : ZMod n → ℝ) (i : ZMod n) : ℝ := short (x i - x (i + 1))

lemma closes (h : ZMod n → ℝ) : ∑ i, (h i - h (i + 1)) = 0 := by
  have h1 : ∑ i, h (i + 1) = ∑ i, h i := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) h
  rw [sum_sub_distrib, h1, sub_self]

/-- The steps of a closed walk add up to a whole number. -/
theorem winding_exists (x : ZMod n → ℝ) : ∃ w : ℤ, ∑ i, stepAt x i = w := by
  choose k hk using fun i => short_mod (x i - x (i + 1))
  refine ⟨∑ i, k i, ?_⟩
  unfold stepAt
  simp only [hk]
  rw [sum_add_distrib, closes, zero_add]
  push_cast; rfl

/-- **Proposition 4, the lift.** -/
theorem lift_iff (x : ZMod n → ℝ) :
    (∃ h : ZMod n → ℝ, (∀ i, ∃ k : ℤ, h i = x i + k) ∧ ∀ i, h i - h (i + 1) = stepAt x i) ↔
      ∑ i, stepAt x i = 0 := by
  constructor
  · rintro ⟨h, -, hs⟩
    rw [← closes h]
    exact sum_congr rfl fun i _ => (hs i).symm
  · intro h0
    let H : ℕ → ℝ := fun m => x 0 - ∑ j ∈ range m, stepAt x (j : ZMod n)
    have hH : ∀ m : ℕ, ∃ k : ℤ, H m = x (m : ZMod n) + k := fun m => by
      induction m with
      | zero => exact ⟨0, by simp [H]⟩
      | succ m ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨k', hk'⟩ := short_mod (x (m : ZMod n) - x ((m : ZMod n) + 1))
        refine ⟨k - k', ?_⟩
        have : H (m + 1) = H m - stepAt x (m : ZMod n) := by
          simp only [H, sum_range_succ]; ring
        rw [this, hk, stepAt, hk']
        push_cast; ring
    have hall : ∑ j ∈ range n, stepAt x (j : ZMod n) = 0 := by
      rw [← h0]
      refine sum_bij (fun j _ => (j : ZMod n)) (fun _ _ => mem_univ _) (fun i hi j hj h => ?_)
        (fun i _ => ⟨i.val, by simpa using ZMod.val_lt i, by simp⟩) fun _ _ => rfl
      rw [mem_range] at hi hj
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    refine ⟨fun i => H i.val, fun i => ?_, fun i => ?_⟩
    · obtain ⟨k, hk⟩ := hH i.val
      rw [ZMod.natCast_zmod_val] at hk
      exact ⟨k, hk⟩
    · have hs : H i.val - H (i.val + 1) = stepAt x i := by
        simp only [H, sum_range_succ, ZMod.natCast_zmod_val]; ring
      have hi := ZMod.val_lt i
      have hc : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hs]
      change H i.val - H (i + 1).val = _
      by_cases h : i.val + 1 < n
      · rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h]
      · have hn : i.val + 1 = n := by omega
        rw [hc, hn, ZMod.natCast_self, ZMod.val_zero]
        simp only [H, hall, range_zero, sum_empty]

/-- **Proposition 4 for a cycle of n steps that all go up.** -/
theorem winding_up {x : ZMod n → ℝ} (h : ∀ i, Above (x i) (x (i + 1))) {w : ℤ}
    (hw : ∑ i, stepAt x i = w) : 1 ≤ w ∧ 2 * w < n := by
  have h0 : 0 < ∑ i, stepAt x i :=
    sum_pos (fun i _ => (above_iff _ _).1 (h i)) univ_nonempty
  have h1 : ∑ i, stepAt x i < ∑ _i : ZMod n, (1 / 2 : ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => short_lt _
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, hw] at h1
  rw [hw] at h0
  have a : (0 : ℤ) < w := by exact_mod_cast h0
  have b : (2 * w : ℝ) < n := by linarith
  exact ⟨by omega, by exact_mod_cast b⟩

/-- The same when all steps go down. -/
theorem winding_down {x : ZMod n → ℝ} (h : ∀ i, Above (x (i + 1)) (x i)) {w : ℤ}
    (hw : ∑ i, stepAt x i = w) : w ≤ -1 ∧ -(n : ℤ) < 2 * w := by
  have hs : ∀ i, stepAt x i = -short (x (i + 1) - x i) := fun i =>
    short_neg (by have := (above_iff _ _).1 (h i); linarith)
  have h0 : 0 < ∑ i, short (x (i + 1) - x i) :=
    sum_pos (fun i _ => (above_iff _ _).1 (h i)) univ_nonempty
  have h1 : ∑ i, short (x (i + 1) - x i) < ∑ _i : ZMod n, (1 / 2 : ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => short_lt _
  simp only [hs, sum_neg_distrib] at hw
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
  have a : (w : ℝ) < 0 := by linarith
  have a' : w < 0 := by exact_mod_cast a
  have b : (-(n : ℤ) : ℝ) < 2 * w := by push_cast; linarith
  exact ⟨by omega, by exact_mod_cast b⟩

open Classical in
/-- A winding of w ≥ 1 needs more than 2 w steps up. -/
theorem winding_needs {x : ZMod n → ℝ} {w : ℤ} (hw : ∑ i, stepAt x i = w) (h1 : 1 ≤ w) :
    2 * w < (univ.filter fun i => Above (x i) (x (i + 1))).card := by
  set s := univ.filter fun i => Above (x i) (x (i + 1)) with hs
  have hle : ∑ i, stepAt x i ≤ ∑ i ∈ s, stepAt x i := by
    rw [← sum_filter_add_sum_filter_not univ fun i => Above (x i) (x (i + 1))]
    refine add_le_of_nonpos_right (sum_nonpos fun i hi => ?_)
    have := (mem_filter.1 hi).2
    rw [above_iff, not_lt] at this
    exact this
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast h1
  have hne : s.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, sum_empty, hw] at hle
    linarith
  have hlt : ∑ i ∈ s, stepAt x i < ∑ _i ∈ s, (1 / 2 : ℝ) :=
    sum_lt_sum_of_nonempty hne fun i _ => short_lt _
  rw [sum_const, nsmul_eq_mul] at hlt
  have : (2 * w : ℝ) < s.card := by linarith
  exact_mod_cast this

end Walk

/-! ### Three alternatives -/

section Three

/-- The sum of the steps a → b → c → a. -/
noncomputable def turn3 (a b c : ℝ) : ℝ := short (a - b) + short (b - c) + short (c - a)

lemma turn3_int (a b c : ℝ) : ∃ w : ℤ, turn3 a b c = w := by
  obtain ⟨i, hi⟩ := short_mod (a - b)
  obtain ⟨j, hj⟩ := short_mod (b - c)
  obtain ⟨k, hk⟩ := short_mod (c - a)
  exact ⟨i + j + k, by unfold turn3; rw [hi, hj, hk]; push_cast; ring⟩

theorem three_cycle {a b c : ℝ} (h1 : Above a b) (h2 : Above b c) (h3 : Above c a) :
    turn3 a b c = 1 := by
  obtain ⟨w, hw⟩ := turn3_int a b c
  rw [above_iff] at h1 h2 h3
  have u1 := short_lt (a - b)
  have u2 := short_lt (b - c)
  have u3 := short_lt (c - a)
  have l : (0 : ℝ) < w := by rw [← hw]; unfold turn3; linarith
  have u : (w : ℝ) < 2 := by rw [← hw]; unfold turn3; linarith
  have l' : 0 < w := by exact_mod_cast l
  have u' : w < 2 := by exact_mod_cast u
  have : w = 1 := by omega
  rw [hw, this]; norm_num

theorem three_reverse {a b c : ℝ} (h1 : Above b a) (h2 : Above c b) (h3 : Above a c) :
    turn3 a b c = -1 := by
  have h := three_cycle h3 h2 h1
  rw [above_iff] at h1 h2 h3
  unfold turn3 at h ⊢
  rw [short_neg (u := b) (v := a) (by linarith), short_neg (u := c) (v := b) (by linarith),
    short_neg (u := a) (v := c) (by linarith)]
  linarith

/-- If each pair is compared one way or the other and there is no cycle, the winding number is 0. -/
theorem three_transitive {a b c : ℝ} (h1 : Above a b ∨ Above b a) (h2 : Above b c ∨ Above c b)
    (h3 : Above c a ∨ Above a c) (n1 : ¬(Above a b ∧ Above b c ∧ Above c a))
    (n2 : ¬(Above b a ∧ Above c b ∧ Above a c)) : turn3 a b c = 0 := by
  obtain ⟨w, hw⟩ := turn3_int a b c
  have dir : ∀ u v, Above u v ∨ Above v u →
      (Above u v ∧ 0 < short (u - v)) ∨ (Above v u ∧ short (u - v) < 0) := by
    rintro u v (h | h)
    · exact Or.inl ⟨h, (above_iff _ _).1 h⟩
    · have := (above_iff _ _).1 h
      exact Or.inr ⟨h, by rw [short_neg (u := v) (v := u) (by linarith)]; linarith⟩
  have u1 := short_lt (a - b)
  have u2 := short_lt (b - c)
  have u3 := short_lt (c - a)
  have l1 := short_ge (a - b)
  have l2 := short_ge (b - c)
  have l3 := short_ge (c - a)
  have key : (-1 : ℝ) < w ∧ (w : ℝ) < 1 := by
    rw [← hw]; unfold turn3
    rcases dir a b h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases dir b c h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
      rcases dir c a h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
    · exact absurd ⟨p1, p2, p3⟩ n1
    all_goals first
      | (constructor <;> linarith)
      | exact absurd ⟨p1, p2, p3⟩ n2
  have a' : -1 < w := by exact_mod_cast key.1
  have b' : w < 1 := by exact_mod_cast key.2
  have : w = 0 := by omega
  rw [hw, this]; norm_num

/-- **Proposition 4**: three alternatives on the circle, compared pair by pair, lift to the line with
the same comparisons and steps exactly when they form no cycle. -/
theorem three_lifts {a b c : ℝ} (h1 : Above a b ∨ Above b a) (h2 : Above b c ∨ Above c b)
    (h3 : Above c a ∨ Above a c) :
    (∃ a' b' c' : ℝ, (∃ k : ℤ, a' = a + k) ∧ (∃ k : ℤ, b' = b + k) ∧ (∃ k : ℤ, c' = c + k) ∧
      a' - b' = short (a - b) ∧ b' - c' = short (b - c) ∧ c' - a' = short (c - a)) ↔
      ¬(Above a b ∧ Above b c ∧ Above c a) ∧ ¬(Above b a ∧ Above c b ∧ Above a c) := by
  constructor
  · rintro ⟨a', b', c', -, -, -, e1, e2, e3⟩
    have h0 : turn3 a b c = 0 := by unfold turn3; linarith
    refine ⟨fun ⟨p, q, r⟩ => ?_, fun ⟨p, q, r⟩ => ?_⟩
    · rw [three_cycle p q r] at h0; norm_num at h0
    · rw [three_reverse p q r] at h0; norm_num at h0
  · rintro ⟨n1, n2⟩
    have h0 := three_transitive h1 h2 h3 n1 n2
    unfold turn3 at h0
    obtain ⟨i, hi⟩ := short_mod (a - b)
    obtain ⟨j, hj⟩ := short_mod (b - c)
    refine ⟨a, a - short (a - b), a - short (a - b) - short (b - c), ⟨0, by simp⟩, ⟨-i, ?_⟩,
      ⟨-i - j, ?_⟩, by ring, by ring, by linarith⟩
    · rw [hi]; push_cast; ring
    · rw [hi, hj]; push_cast; ring

end Three

end CircleWinding
