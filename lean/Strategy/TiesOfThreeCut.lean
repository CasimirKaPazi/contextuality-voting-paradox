module

public import Mathlib
public import Strategy.TiesOfThree

@[expose] public section

/-!
# The cut behind two others, and a sharp electorate

Two steps of *Ties of Three* (`notes/strategy/strategic-information/ties-of-three.md`) that
`Strategy/TiesOfThree.lean` takes as given.

**Proposition 1, the weights.** The candidate `3` has the level `0` without the voter's mark and `1`
with it. The two others have the levels `j` and `g`, any whole numbers, with weights `r ^ (-j)` and
`s ^ (-g)`: one vote less is less likely by the factor `r` or `s`. The winner is drawn among the
candidates with the highest level (`win`), and `gain` is what the mark for `3` changes.

* `gain_eq`: the gain at each pair of levels; it is zero unless `3` is tied on top with the mark or
  without it.
* `cut_sum`: the sum over all pairs of levels is `weight r s * (u₃ - u₁) + weight s r * (u₃ - u₂)`,
  up to the factor `1 / (r * s)`, with the weights of Proposition 1 (`TiesOfThree.weight`).
* `cut_sum_vote`: the same if the voter's marks lift `1` by `a` and `2` by `b`; this multiplies the
  sum by `r ^ a * s ^ b`.
* `cut_iff`: the sum is positive exactly when `u₃` is above the weighted mean of `u₁` and `u₂`,
  whichever of the two she approves.

**Proposition 3, sharpness.** `Reply` is the rule of the mean for any number of candidates, in the
order of the poll `0, 1, …`: the better of the two first, and every later one that is better than the
mean of all ahead.

* `mean_sharp`: for `n + 2 ≥ 3` candidates and any `δ > 0` there is an electorate whose replies keep
  the order of the poll, with all tallies different, and in which the leader loses more than
  `1 - 1 / (2 * (n + 1)) - δ` per voter against the last candidate.

Not here: that the tallies with lost marks follow the geometric law near the level in the limit of
large electorates, which the note does not write out either.
-/

namespace TiesOfThree

open Finset

/-! ### The weights of the cut -/

/-- The expected utility if the winner is drawn among the candidates with the highest level. -/
noncomputable def win (u : Fin 3 → ℝ) (l : Fin 3 → ℤ) : ℝ :=
  (∑ x, if ∀ y, l y ≤ l x then u x else 0) / ∑ x, if ∀ y, l y ≤ l x then (1 : ℝ) else 0

/-- What a mark for the third changes, if the two others have the levels `j` and `g`. -/
noncomputable def gain (u : Fin 3 → ℝ) (j g : ℤ) : ℝ := win u ![j, g, 1] - win u ![j, g, 0]

lemma win_three (u : Fin 3 → ℝ) (j g k : ℤ) : win u ![j, g, k] =
    ((if g ≤ j ∧ k ≤ j then u 0 else 0) + (if j ≤ g ∧ k ≤ g then u 1 else 0)
      + (if j ≤ k ∧ g ≤ k then u 2 else 0)) /
    ((if g ≤ j ∧ k ≤ j then 1 else 0) + (if j ≤ g ∧ k ≤ g then 1 else 0)
      + (if j ≤ k ∧ g ≤ k then 1 else 0)) := by
  simp [win, Fin.sum_univ_three, Fin.forall_fin_succ, -Finset.sum_boole]

/-- The gain at each pair of levels. -/
lemma gain_eq (u : Fin 3 → ℝ) (j g : ℤ) : gain u j g =
    (if j = 1 ∧ g = 1 then (2 * u 2 - u 0 - u 1) / 6 else 0)
    + (if j = 0 ∧ g = 0 then (2 * u 2 - u 0 - u 1) / 3 else 0)
    + ((if j = 1 ∧ g < 1 then (u 2 - u 0) / 2 else 0)
      + (if j = 0 ∧ g < 0 then (u 2 - u 0) / 2 else 0))
    + ((if g = 1 ∧ j < 1 then (u 2 - u 1) / 2 else 0)
      + (if g = 0 ∧ j < 0 then (u 2 - u 1) / 2 else 0)) := by
  rw [gain, win_three, win_three]
  have hj : j < 0 ∨ j = 0 ∨ j = 1 ∨ 1 < j := by omega
  have hg : g < 0 ∨ g = 0 ∨ g = 1 ∨ 1 < g := by omega
  rcases hj with hj | hj | hj | hj <;> rcases hg with hg | hg | hg | hg
  case inr.inr.inr.inr.inr.inr =>
    rcases lt_trichotomy j g with h | h | h <;>
      simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> ring
  all_goals (simp (disch := omega) only [ite_eq_left, ite_eq_right]; ring)

/-- A geometric series along a line of levels. -/
lemma line_sum {r s : ℝ} (hs : 0 < s) (hs1 : s < 1) (c : ℤ) (d : ℝ) :
    HasSum (fun p : ℤ × ℤ => r ^ (-p.1) * s ^ (-p.2) * if p.1 = c ∧ p.2 < c then d else 0)
      (r ^ (-c) * (s ^ (1 - c) / (1 - s)) * d) := by
  have hi : Function.Injective fun n : ℕ => ((c, c - 1 - n) : ℤ × ℤ) := fun a b h => by
    simp only [Prod.mk.injEq, true_and] at h; omega
  rw [← hi.hasSum_iff]
  · have h := ((hasSum_geometric_of_lt_one hs.le hs1).mul_left (r ^ (-c) * s ^ (1 - c))).mul_right d
    convert h using 1
    · funext n
      have e : -(c - 1 - (n : ℤ)) = (1 - c) + n := by ring
      have h2 : c - 1 - (n : ℤ) < c := by omega
      simp only [Function.comp, e, zpow_add₀ hs.ne', zpow_natCast, h2, and_self, ite_true]
      ring
    · rw [div_eq_mul_inv]; ring
  · rintro ⟨j, g⟩ hp
    rw [ite_eq_right, mul_zero]
    rintro ⟨h1, h2⟩
    exact hp ⟨(c - 1 - g).toNat, by
      simp only [Prod.mk.injEq] at h1 h2 ⊢
      exact ⟨h1.symm, by omega⟩⟩

/-- A single pair of levels. -/
lemma point_sum (r s : ℝ) (c : ℤ) (d : ℝ) :
    HasSum (fun p : ℤ × ℤ => r ^ (-p.1) * s ^ (-p.2) * if p.1 = c ∧ p.2 = c then d else 0)
      (r ^ (-c) * s ^ (-c) * d) := by
  have h := hasSum_single (f := fun p : ℤ × ℤ =>
    r ^ (-p.1) * s ^ (-p.2) * if p.1 = c ∧ p.2 = c then d else 0) (c, c) (by
      rintro ⟨j, g⟩ hp
      rw [ite_eq_right, mul_zero]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1 h2))
  simpa using h

/-- **Proposition 1, the weights.** The gain summed over all levels of the two others. -/
theorem cut_sum {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1) (u : Fin 3 → ℝ) :
    HasSum (fun p : ℤ × ℤ => r ^ (-p.1) * s ^ (-p.2) * gain u p.1 p.2)
      ((weight r s * (u 2 - u 0) + weight s r * (u 2 - u 1)) / (r * s)) := by
  have swap : ∀ c d, HasSum
      (fun p : ℤ × ℤ => r ^ (-p.1) * s ^ (-p.2) * if p.2 = c ∧ p.1 < c then d else 0)
      (s ^ (-c) * (r ^ (1 - c) / (1 - r)) * d) := fun c d => by
    have h := (Equiv.prodComm ℤ ℤ).hasSum_iff.2 (line_sum (r := s) hr hr1 c d)
    convert h using 1
    funext p
    simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (s ^ (-p.2))]
    congr
  have h := (((point_sum r s 1 ((2 * u 2 - u 0 - u 1) / 6)).add
    (point_sum r s 0 ((2 * u 2 - u 0 - u 1) / 3))).add
    ((line_sum (r := r) hs hs1 1 ((u 2 - u 0) / 2)).add
      (line_sum (r := r) hs hs1 0 ((u 2 - u 0) / 2)))).add
    ((swap 1 ((u 2 - u 1) / 2)).add (swap 0 ((u 2 - u 1) / 2)))
  convert h using 1
  · funext p
    rw [gain_eq]; ring
  · have h1 : 1 - s ≠ 0 := by linarith
    have h2 : 1 - r ≠ 0 := by linarith
    simp only [weight, zpow_neg, zpow_one, zpow_zero, sub_self, sub_zero, neg_zero]
    field_simp
    ring

/-- The voter's marks for the two others lift their levels by `a` and `b`; all weights are then
multiplied by the same factor. -/
theorem cut_sum_vote {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1)
    (u : Fin 3 → ℝ) (a b : ℤ) :
    HasSum (fun p : ℤ × ℤ => r ^ (-p.1) * s ^ (-p.2) * gain u (p.1 + a) (p.2 + b))
      (r ^ a * s ^ b *
        ((weight r s * (u 2 - u 0) + weight s r * (u 2 - u 1)) / (r * s))) := by
  have h := ((Equiv.addRight a).prodCongr (Equiv.addRight b)).hasSum_iff.2
    ((cut_sum hr hr1 hs hs1 u).mul_left (r ^ a * s ^ b))
  convert h using 1
  funext p
  simp only [Function.comp, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, neg_add,
    zpow_add₀ hr.ne', zpow_add₀ hs.ne', zpow_neg]
  have h1 := (zpow_pos hr a).ne'
  have h2 := (zpow_pos hs b).ne'
  field_simp

/-- **Proposition 1.** The mark for the third is worth giving exactly when its utility is above the
mean of the two others with the weights `weight r s` and `weight s r`. -/
theorem cut_iff {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1)
    (u : Fin 3 → ℝ) (a b : ℤ) :
    0 < ∑' p : ℤ × ℤ, r ^ (-p.1) * s ^ (-p.2) * gain u (p.1 + a) (p.2 + b) ↔
      (weight r s * u 0 + weight s r * u 1) / (weight r s + weight s r) < u 2 := by
  rw [(cut_sum_vote hr hr1 hs hs1 u a b).tsum_eq,
    mul_pos_iff_of_pos_left (mul_pos (zpow_pos hr a) (zpow_pos hs b)),
    div_pos_iff_of_pos_right (mul_pos hr hs),
    div_lt_iff₀ (add_pos (weight_pos hr hs hs1) (weight_pos hs hr hr1))]
  constructor <;> intro h <;> linarith

/-! ### An electorate that reaches the bound -/

/-- The rule of the mean for candidates in the order `0, 1, …` of the poll: the better of the two
first, and each later one that is better than the mean of all ahead of it. -/
def Reply {n : ℕ} (u : Fin (n + 2) → ℝ) (x : Fin (n + 2)) : Prop :=
  if x = 0 then u 1 < u 0 else if x = 1 then u 0 < u 1 else ∑ y ∈ Iio x, u y < (x : ℝ) * u x

/-- The voters: two large camps, and small groups that put the tallies into order. -/
noncomputable def su (n : ℕ) (e : ℝ) : Bool ⊕ Fin (n + 1) → Fin (n + 2) → ℝ
  | .inl true, x => if x = 0 then e else if x = Fin.last _ then 1 else 0
  | .inl false, x => if x = 0 then 0 else if x = Fin.last _ then n / (n + 1) - e else 1
  | .inr k, x => if (k : ℕ) = 0 then (if x = 0 then 1 else 0)
      else if 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ k then 1 else 0

/-- Their weights. -/
noncomputable def sw (n : ℕ) (e : ℝ) : Bool ⊕ Fin (n + 1) → ℝ
  | .inl _ => (1 - e) / 2
  | .inr k => e / (2 * n + 1) * if (k : ℕ) = 0 then (n : ℝ) + 1 else 1

lemma sum_Iio_one {n : ℕ} (x : Fin (n + 2)) : ∑ _y ∈ Iio x, (1 : ℝ) = x := by simp

/-- If the leader is worth nothing and the others at most one, a later candidate worth one is above
the mean of those ahead. -/
lemma sum_lt_of_zero {n : ℕ} {u : Fin (n + 2) → ℝ} (h0 : u 0 = 0) (h1 : ∀ y, u y ≤ 1)
    {x : Fin (n + 2)} (hx : x ≠ 0) : ∑ y ∈ Iio x, u y < x := by
  rw [← sum_Iio_one x]
  exact sum_lt_sum (fun y _ => h1 y) ⟨0, by simp [Fin.pos_iff_ne_zero, hx], by rw [h0]; norm_num⟩

lemma reply_true {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : 0 < e) (he1 : e < 1) (x : Fin (n + 2)) :
    Reply (su n e (.inl true)) x ↔ x = 0 ∨ x = Fin.last _ := by
  have hl1 : (1 : Fin (n + 2)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  have hsum : ∀ x : Fin (n + 2), x ≠ 0 → ∑ y ∈ Iio x, su n e (.inl true) y = e := fun x hx => by
    rw [sum_eq_single (0 : Fin (n + 2))]
    · simp [su]
    · intro y hy h0
      have : y ≠ Fin.last _ := ((mem_Iio.1 hy).trans_le (Fin.le_last x)).ne
      simp [su, h0, this]
    · intro h; exact absurd (mem_Iio.2 (Fin.pos_iff_ne_zero.2 hx)) h
  unfold Reply
  by_cases h0 : x = 0
  · subst h0; simp [su, hl1, he]
  by_cases h1 : x = 1
  · subst h1; simp [su, hl1, he.le]
  rw [ite_eq_right h0, ite_eq_right h1, hsum x h0]
  by_cases hl : x = Fin.last _
  · subst hl
    simp only [su, ite_eq_right h0, ite_true, or_true, iff_true, mul_one, Fin.val_last]
    push_cast
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  · simp [su, h0, hl, he.le]

lemma reply_false {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : 0 < e) (x : Fin (n + 2)) :
    Reply (su n e (.inl false)) x ↔ x ≠ 0 ∧ x ≠ Fin.last _ := by
  have hl1 : (1 : Fin (n + 2)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hle : ∀ y, su n e (.inl false) y ≤ 1 := fun y => by
    have : (n : ℝ) / (n + 1) ≤ 1 := (div_le_one hn0).2 (by linarith)
    simp only [su]; split_ifs <;> linarith
  unfold Reply
  by_cases h0 : x = 0
  · subst h0; simp [su, hl1]
  by_cases h1 : x = 1
  · subst h1; simp [su, hl1]
  rw [ite_eq_right h0, ite_eq_right h1]
  by_cases hl : x = Fin.last _
  · subst hl
    have hs : ∑ y ∈ Iio (Fin.last (n + 1)), su n e (.inl false) y = n := by
      have : ∀ y ∈ Iio (Fin.last (n + 1)), su n e (.inl false) y = 1 - if y = 0 then 1 else 0 :=
        fun y hy => by
          have := (mem_Iio.1 hy).ne
          by_cases hy0 : y = 0 <;> simp [su, hy0, this]
      rw [sum_congr rfl this, sum_sub_distrib, sum_Iio_one]
      simp
    rw [hs]
    simp only [su, ite_eq_right h0, ite_true, Fin.val_last, ne_eq, not_true_eq_false, and_false, iff_false,
      not_lt]
    push_cast
    have : ((n : ℝ) + 1) * (n / (n + 1) - e) = n - (n + 1) * e := by field_simp
    rw [this]
    have := mul_pos hn0 he
    linarith
  · have := sum_lt_of_zero (u := su n e (.inl false)) (by simp [su]) hle h0
    have e1 : su n e (.inl false) x = 1 := by simp [su, h0, hl]
    rw [e1, mul_one]
    simp [this, h0, hl]

lemma reply_group {n : ℕ} (e : ℝ) (k : Fin (n + 1)) (x : Fin (n + 2)) :
    Reply (su n e (.inr k)) x ↔
      if (k : ℕ) = 0 then x = 0 else 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ k := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  have hnn : ∀ y, 0 ≤ su n e (.inr k) y := fun y => by
    simp only [su]; split_ifs <;> norm_num
  have hle : ∀ y, su n e (.inr k) y ≤ 1 := fun y => by
    simp only [su]; split_ifs <;> norm_num
  have hs0 : ∀ x, 0 ≤ ∑ y ∈ Iio x, su n e (.inr k) y := fun x => sum_nonneg fun y _ => hnn y
  by_cases hk : (k : ℕ) = 0
  · rw [ite_eq_left hk]
    unfold Reply
    by_cases h0 : x = 0
    · subst h0; simp [su, hk]
    by_cases h1 : x = 1
    · subst h1; simp [su, hk]
    rw [ite_eq_right h0, ite_eq_right h1]
    have e1 : su n e (.inr k) x = 0 := by simp [su, hk, h0]
    rw [e1, mul_zero]
    exact ⟨fun h => absurd h (not_lt.2 (hs0 x)), fun h => absurd h h0⟩
  · rw [ite_eq_right hk]
    unfold Reply
    by_cases h0 : x = 0
    · subst h0; simp [su, hk, show 1 ≤ (k : ℕ) by omega]
    by_cases h1 : x = 1
    · subst h1; simp [su, hk, show 1 ≤ (k : ℕ) by omega]
    rw [ite_eq_right h0, ite_eq_right h1]
    by_cases hx : 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ k
    · have e1 : su n e (.inr k) x = 1 := by simp only [su, ite_eq_right hk, ite_eq_left hx]
      rw [e1, mul_one]
      exact ⟨fun _ => hx, fun _ => sum_lt_of_zero (by simp [su, hk]) hle h0⟩
    · have e1 : su n e (.inr k) x = 0 := by simp only [su, ite_eq_right hk, ite_eq_right hx]
      rw [e1, mul_zero]
      exact ⟨fun h => absurd h (not_lt.2 (hs0 x)), fun h => absurd h hx⟩

open Classical in
/-- The tallies of the replies fall by the same step from each place to the next. -/
lemma sharp_tally {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : 0 < e) (he1 : e < 1) (x : Fin (n + 2)) :
    ∑ v, (if Reply (su n e v) x then sw n e v else 0)
      = (1 - e) / 2 + e / (2 * n + 1) * (n + 1 - (x : ℝ)) := by
  have hbool : (if Reply (su n e (.inl true)) x then (1 - e) / 2 else 0)
      + (if Reply (su n e (.inl false)) x then (1 - e) / 2 else 0) = (1 - e) / 2 := by
    simp only [reply_true hn he he1, reply_false hn he]
    by_cases h0 : x = 0 <;> by_cases hl : x = Fin.last _ <;> simp [h0, hl]
  have hgroup : ∑ k : Fin (n + 1), (if Reply (su n e (.inr k)) x then sw n e (.inr k) else 0)
      = e / (2 * n + 1) * (n + 1 - (x : ℝ)) := by
    have hxn := x.is_lt
    simp only [reply_group, sw]
    rw [Fin.sum_univ_eq_sum_range (fun k => if (if k = 0 then x = 0 else 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ k)
      then e / (2 * (n : ℝ) + 1) * (if k = 0 then (n : ℝ) + 1 else 1) else 0) (n + 1)]
    by_cases h0 : x = 0
    · subst h0
      rw [sum_eq_single 0] <;> simp +contextual
    · have hx1 : 1 ≤ (x : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => h0 (Fin.ext h)
      have : ∀ k ∈ range (n + 1), (if (if k = 0 then x = 0 else 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ k)
          then e / (2 * (n : ℝ) + 1) * (if k = 0 then (n : ℝ) + 1 else 1) else 0)
          = if (x : ℕ) ≤ k then e / (2 * (n : ℝ) + 1) else 0 := fun k _ => by
        by_cases hk : k = 0
        · subst hk; simp [h0]
        · simp [hk, hx1]
      rw [sum_congr rfl this, ← sum_filter, sum_const,
        show (range (n + 1)).filter (fun k => (x : ℕ) ≤ k) = Ico (x : ℕ) (n + 1) by
          ext k; simp [and_comm], Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]
      push_cast; ring
  rw [Fintype.sum_sum_type, hgroup, Fintype.sum_bool]
  simp only [sw] at hbool ⊢
  rw [hbool]

open Classical in
/-- **Proposition 3 is sharp under the rule of the mean.** For `n + 2 ≥ 3` candidates the bound of
Proposition 3 with `κ = 1 / (n + 1)` is approached by electorates whose replies keep the order of the
poll, with no two tallies equal. -/
theorem mean_sharp {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : Bool ⊕ Fin (n + 1) → ℝ) (u : Bool ⊕ Fin (n + 1) → Fin (n + 2) → ℝ),
      (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ (∀ v x, 0 ≤ u v x ∧ u v x ≤ 1) ∧
      (∀ x y, x < y → ∑ v, (if Reply (u v) y then w v else 0)
        < ∑ v, if Reply (u v) x then w v else 0) ∧
      1 - 1 / (2 * ((n : ℝ) + 1)) - δ < ∑ v, w v * (u v (Fin.last _) - u v 0) := by
  set e := min (δ / 4) (1 / 4) with hedef
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  have heδ : e ≤ δ / 4 := min_le_left _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 2 * n + 1 := by linarith
  have hc : 0 < e / (2 * n + 1) := div_pos he hd
  have hq1 : (1 : ℝ) / 2 ≤ n / (n + 1) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hq2 : (n : ℝ) / (n + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  have hgw : ∑ k : Fin (n + 1), sw n e (.inr k) = e := by
    simp only [sw, ← mul_sum]
    rw [Fin.sum_univ_succ]
    simp
    field_simp; ring
  refine ⟨sw n e, su n e, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (b | k)
    · simp only [sw]; linarith
    · simp only [sw]; split_ifs <;> positivity
  · rw [Fintype.sum_sum_type, hgw, Fintype.sum_bool]
    simp only [sw]; ring
  · rintro ((_ | _) | k) x <;> simp only [su] <;> split_ifs <;> constructor <;> linarith
  · intro x y hxy
    rw [sharp_tally hn he (by linarith), sharp_tally hn he (by linarith)]
    have : (x : ℝ) < y := by exact_mod_cast hxy
    have := mul_lt_mul_of_pos_left this hc
    linarith
  · have hg : ∑ k : Fin (n + 1), sw n e (.inr k) * (su n e (.inr k) (Fin.last _) - su n e (.inr k) 0)
        ≥ -e := by
      have h : -∑ k : Fin (n + 1), sw n e (.inr k) ≤
          ∑ k : Fin (n + 1), sw n e (.inr k) * (su n e (.inr k) (Fin.last _) - su n e (.inr k) 0) := by
        rw [← sum_neg_distrib]
        refine sum_le_sum fun k _ => ?_
        have hw : 0 ≤ sw n e (.inr k) := by simp only [sw]; split_ifs <;> positivity
        have : -1 ≤ su n e (.inr k) (Fin.last _) - su n e (.inr k) 0 := by
          have h1 : 0 ≤ su n e (.inr k) (Fin.last _) := by simp only [su]; split_ifs <;> norm_num
          have h2 : su n e (.inr k) 0 ≤ 1 := by simp only [su]; split_ifs <;> norm_num
          linarith
        nlinarith
      rwa [hgw] at h
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have e1 : su n e (.inl true) (Fin.last _) - su n e (.inl true) 0 = 1 - e := by simp [su, hl0]
    have e2 : su n e (.inl false) (Fin.last _) - su n e (.inl false) 0 = n / (n + 1) - e := by
      simp [su, hl0]
    rw [e1, e2]
    have e3 : 1 - 1 / (2 * ((n : ℝ) + 1)) = 1 / 2 + n / (n + 1) / 2 := by field_simp; ring
    have e4 : ∀ b, sw n e (.inl b) = (1 - e) / 2 := fun _ => rfl
    rw [e3, e4, e4]
    have h1 := mul_le_mul_of_nonneg_left hq2 he.le
    have h2 := sq_nonneg e
    linarith

end TiesOfThree
