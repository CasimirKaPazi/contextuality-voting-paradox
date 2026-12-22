module

public import Mathlib
public import Symmetry.Schulze

@[expose] public section

/-!
# Widening the majority cycle

The statements of *Widening the Majority Cycle* (`notes/loops/widening-the-majority-cycle.md`).

* `Whole`: the claims "x₁ over x₂, …, xₙ over x₁" on heights, with all places sharp but the first, which is
  read through a channel. `n = m + 2`; `u` is the place of `x₂` and `v` that of `xₙ`, and the sharp places
  between them exist exactly when `v + m ≤ u` (`between`). `sharp_reading` and `rising_mean`
  (Proposition 1).
* `merge_cycle`, `merge_blocs` (Proposition 2): alternatives read alike.
* `cycle_shares`, `some_weak` (Proposition 3), `three_shares`, `room`, `lean_round` (Proposition 4): shares.
* `kept_acyclic`, `threshold_kept`, `between_blocs_kept` (Proposition 5): letting go of the weakest claims.
* `together_stays`, `kept_first`, and `Schulze.beats_trans` (Proposition 6): sharpening.
-/

namespace MajorityWidening

open Finset Relation

/-! ## One place read coarsely -/

section place

variable {H m : ℕ} {Y : Type*} [Fintype Y]

/-- Places strictly between, one below the other: `m` further steps down from `u` to `v`. -/
theorem between (u v : ℕ) :
    (∃ f : ℕ → ℕ, f 0 = u ∧ f m = v ∧ ∀ i < m, f (i + 1) < f i) ↔
      (v + m ≤ u ∧ (m = 0 → u = v)) := by
  constructor
  · rintro ⟨f, h0, hm, h⟩
    have : ∀ i ≤ m, f i + i ≤ f 0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => intro hi; have := ih (by omega); have := h i (by omega); omega
    refine ⟨by have := this m le_rfl; omega, ?_⟩
    rintro rfl; omega
  · rintro ⟨h, h'⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun _ => u, rfl, h' rfl, by simp⟩
    · refine ⟨fun i => if i = 0 then u else v + (m - i), by simp, by simp [hm.ne'], ?_⟩
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp; omega
      · simp [h0.ne']; omega

/-- `P u v r`: the second place is `u`, the last is `v`, the first is reported as `r`. The first view is
`μ x u`, read through `K`; the last is `ν y v`, read through `K`. -/
def Whole (m : ℕ) (K : Fin H → Y → ℝ) (P : Fin H → Fin H → Y → ℝ) (μ ν : Fin H → Fin H → ℝ) : Prop :=
  (∀ u v r, 0 ≤ P u v r) ∧ (∑ u, ∑ v, ∑ r, P u v r = 1) ∧
  (∀ u v r, P u v r ≠ 0 → (v : ℕ) + m ≤ u ∧ (m = 0 → u = v)) ∧
  (∀ x u, 0 ≤ μ x u) ∧ (∀ x u, μ x u ≠ 0 → u < x) ∧ (∀ y v, 0 ≤ ν y v) ∧ (∀ y v, ν y v ≠ 0 → y < v) ∧
  (∀ u r, ∑ v, P u v r = ∑ x, μ x u * K x r) ∧ (∀ v r, ∑ u, P u v r = ∑ y, ν y v * K y r)

/-- **Proposition 1 (a).** A reading `g` without noise leaves a whole exactly when it reads alike two
heights that lie at least `n = m + 2` apart. -/
theorem sharp_reading [DecidableEq Y] (g : Fin H → Y) :
    (∃ P μ ν, Whole m (fun x r => if g x = r then 1 else 0) P μ ν) ↔
      ∃ x y : Fin H, (y : ℕ) + (m + 2) ≤ x ∧ g x = g y := by
  constructor
  · rintro ⟨P, μ, ν, h0, h1, h2, -, h3, -, h4, h5, h6⟩
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero hv
    have pos : 0 < P u v r := lt_of_le_of_ne (h0 u v r) (Ne.symm hr)
    have a : ∑ v, P u v r ≠ 0 :=
      (lt_of_lt_of_le pos (single_le_sum (fun v _ => h0 u v r) (mem_univ v))).ne'
    have b : ∑ u, P u v r ≠ 0 :=
      (lt_of_lt_of_le pos (single_le_sum (fun u _ => h0 u v r) (mem_univ u))).ne'
    rw [h5] at a; rw [h6] at b
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero a
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero b
    have e1 : g x = r := by by_contra h; simp [h] at hx
    have e2 : g y = r := by by_contra h; simp [h] at hy
    have l1 : (u : ℕ) < x := h3 x u (left_ne_zero_of_mul hx)
    have l2 : (y : ℕ) < v := h4 y v (left_ne_zero_of_mul hy)
    have := (h2 u v r hr).1
    exact ⟨x, y, by omega, e1.trans e2.symm⟩
  · rintro ⟨x, y, h, e⟩
    let u : Fin H := ⟨y + m + 1, by omega⟩
    let v : Fin H := ⟨y + 1, by omega⟩
    refine ⟨fun a b r => if a = u then if b = v then if g x = r then 1 else 0 else 0 else 0,
      fun a b => if b = u then if a = x then 1 else 0 else 0,
      fun a b => if b = v then if a = y then 1 else 0 else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b r; dsimp only; split_ifs <;> norm_num
    · simp
    · intro a b r hr
      have ha : a = u := by by_contra h; simp [h] at hr
      have hb : b = v := by by_contra h; simp [h] at hr
      subst ha hb
      refine ⟨by simp only [u, v]; omega, ?_⟩
      rintro rfl; rfl
    · intro a b; dsimp only; split_ifs <;> norm_num
    · intro a b hr
      have hb : b = u := by by_contra h; simp [h] at hr
      have ha : a = x := by by_contra h; simp [h] at hr
      subst ha hb
      exact Fin.lt_def.2 (by simp only [u]; omega)
    · intro a b; dsimp only; split_ifs <;> norm_num
    · intro a b hr
      have hb : b = v := by by_contra h; simp [h] at hr
      have ha : a = y := by by_contra h; simp [h] at hr
      subst ha hb
      exact Fin.lt_def.2 (by simp only [v]; omega)
    · intro a r
      by_cases ha : a = u
      · simp only [ha, ite_true, sum_ite_eq', mem_univ]
        exact ((sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)).trans (by simp)).symm
      · simp [ha]
    · intro b r
      by_cases hb : b = v
      · simp only [hb, ite_true, sum_ite_eq', mem_univ, e]
        exact ((sum_eq_single y (fun z _ hz => by simp [hz]) (by simp)).trans (by simp)).symm
      · simp [hb]

/-- **Proposition 1 (b).** If some score of the reports has a mean that rises with the height, there is no
whole, however noisy the reading. -/
theorem rising_mean (K : Fin H → Y → ℝ) (hK : ∀ x, ∑ r, K x r = 1) (s : Y → ℝ)
    (hs : StrictMono fun x => ∑ r, K x r * s r) : ¬ ∃ P μ ν, Whole m K P μ ν := by
  rintro ⟨P, μ, ν, h0, h1, h2, m0, h3, n0, h4, h5, h6⟩
  set t : Fin H → ℝ := fun x => ∑ r, K x r * s r with ht
  -- the mean score, seen from the first view
  have A : ∑ u, ∑ v, ∑ r, P u v r * s r = ∑ u, ∑ x, μ x u * t x := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    simp_rw [← sum_mul, h5, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [ht, mul_sum, mul_assoc]
  have B : ∑ u, ∑ v, ∑ r, P u v r * s r = ∑ v, ∑ y, ν y v * t y := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    simp_rw [← sum_mul, h6, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [ht, mul_sum, mul_assoc]
  have mA : ∀ u, ∑ x, μ x u = ∑ v, ∑ r, P u v r := by
    intro u
    rw [sum_comm]
    simp_rw [h5]
    rw [sum_comm]
    simp_rw [← mul_sum, hK, mul_one]
  have mB : ∀ v, ∑ y, ν y v = ∑ u, ∑ r, P u v r := by
    intro v
    rw [sum_comm]
    simp_rw [h6]
    rw [sum_comm]
    simp_rw [← mul_sum, hK, mul_one]
  have tot : ∑ u, ∑ x, μ x u = 1 := by simp_rw [mA]; exact h1
  have C : ∑ u, ∑ x, μ x u * t u < ∑ u, ∑ x, μ x u * t x := by
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (tot.trans_ne one_ne_zero)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hu
    have le : ∀ u x, μ x u * t u ≤ μ x u * t x := fun u x => by
      by_cases h : μ x u = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hs (h3 x u h)).le (m0 x u)
    refine sum_lt_sum (fun u _ => sum_le_sum fun x _ => le u x) ⟨u, mem_univ u, ?_⟩
    exact sum_lt_sum (fun x _ => le u x)
      ⟨x, mem_univ x, mul_lt_mul_of_pos_left (hs (h3 x u hx)) (lt_of_le_of_ne (m0 x u) (Ne.symm hx))⟩
  have D : ∑ v, ∑ y, ν y v * t y ≤ ∑ v, ∑ y, ν y v * t v := by
    refine sum_le_sum fun v _ => sum_le_sum fun y _ => ?_
    by_cases h : ν y v = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hs (h4 y v h)).le (n0 y v)
  have E : ∑ v, ∑ y, ν y v * t v ≤ ∑ u, ∑ x, μ x u * t u := by
    simp_rw [← sum_mul, mA, mB, sum_mul]
    rw [sum_comm]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun r _ => ?_
    by_cases h : P u v r = 0
    · simp [h]
    · refine mul_le_mul_of_nonneg_left (hs.monotone (Fin.le_def.2 ?_)) (h0 u v r)
      have := (h2 u v r h).1
      omega
  linarith

end place

/-! ## Alternatives read alike -/

section merge

universe u

variable {α : Type u} (R : α → α → Prop)

/-- **Proposition 2.** If no claim is reversed by a reading into an order, alternatives on a common cycle
are read alike. -/
theorem merge_cycle {β : Type*} [PartialOrder β] (K : α → β) (hK : ∀ a b, R a b → K b ≤ K a) {a b : α}
    (h : ReflTransGen R a b) (h' : ReflTransGen R b a) : K a = K b := by
  have up : ∀ {a b}, ReflTransGen R a b → K b ≤ K a := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact (hK _ _ h).trans ih
  exact le_antisymm (up h') (up h)

/-- The reading by blocs reverses no claim and reads alike only what lies on a common cycle. -/
theorem merge_blocs : ∃ (β : Type u) (_ : PartialOrder β) (K : α → β),
    (∀ a b, R a b → K b ≤ K a) ∧ ∀ a b, K a = K b ↔ ReflTransGen R a b ∧ ReflTransGen R b a := by
  let _ : Preorder α :=
    { le := fun a b => ReflTransGen R b a
      le_refl := fun _ => ReflTransGen.refl
      le_trans := fun _ _ _ h h' => h'.trans h }
  refine ⟨Antisymmetrization α (· ≤ ·), inferInstance, toAntisymmetrization (· ≤ ·), ?_, ?_⟩
  · intro a b h
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (ReflTransGen.single h)
  · intro a b
    exact Quotient.eq.trans ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end merge

/-! ## Shares -/

section shares

variable {α ι : Type*} [Fintype ι]

/-- The share of the voters who place `a` over `b`. Voter `i` has weight `w i` and places by `f i`. -/
noncomputable def share (w : ι → ℝ) (f : ι → α → ℕ) (a b : α) : ℝ :=
  ∑ i, w i * if f i b < f i a then 1 else 0

/-- **Proposition 3.** Round a cycle of `n` alternatives the shares add up to at most `n − 1`. -/
theorem cycle_shares (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (f : ι → α → ℕ) (n : ℕ)
    (c : ℕ → α) (hc : c n = c 0) (hn : 0 < n) :
    ∑ j ∈ range n, share w f (c j) (c (j + 1)) ≤ n - 1 := by
  have one : ∀ i, ∑ j ∈ range n, (if f i (c (j + 1)) < f i (c j) then (1 : ℝ) else 0) ≤ n - 1 := by
    intro i
    have ex : ∃ j ∈ range n, ¬ f i (c (j + 1)) < f i (c j) := by
      by_contra h
      push Not at h
      have : ∀ j ≤ n, f i (c j) + j ≤ f i (c 0) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro hj
          have := ih (by omega)
          have := h j (mem_range.2 (by omega))
          omega
      have := this n le_rfl
      rw [hc] at this
      omega
    obtain ⟨j, hj, hf⟩ := ex
    rw [← add_sum_erase _ _ hj, ite_eq_right hf, zero_add]
    calc _ ≤ ∑ _j ∈ (range n).erase j, (1 : ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = n - 1 := by
        rw [sum_const, card_erase_of_mem hj, card_range, nsmul_one, Nat.cast_sub hn, Nat.cast_one]
  unfold share
  rw [sum_comm]
  calc _ = ∑ i, w i * ∑ j ∈ range n, (if f i (c (j + 1)) < f i (c j) then (1 : ℝ) else 0) :=
        sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    _ ≤ ∑ i, w i * ((n : ℝ) - 1) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one i) (hw i)
    _ = n - 1 := by rw [← sum_mul, h1, one_mul]

/-- So some claim of the cycle has at most the share `1 − 1/n` behind it. -/
theorem some_weak (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (f : ι → α → ℕ) (n : ℕ)
    (c : ℕ → α) (hc : c n = c 0) (hn : 0 < n) :
    ∃ j < n, share w f (c j) (c (j + 1)) ≤ 1 - 1 / n := by
  by_contra h
  push Not at h
  have a := cycle_shares w hw h1 f n c hc hn
  have b : ∑ _j ∈ range n, (1 - 1 / (n : ℝ)) < ∑ j ∈ range n, share w f (c j) (c (j + 1)) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hn.ne') fun j hj => h j (mem_range.1 hj)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_const, card_range, nsmul_eq_mul, mul_sub, mul_one_div_cancel this.ne'] at b
  linarith

/-- Three alternatives: `p q r` are the shares of "a over b", "b over c", "c over a". The weights are those
of the orders abc, bca, cab, and of cba, acb, bac. -/
def Shares (p q r : ℝ) : Prop :=
  ∃ x y z x' y' z' : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ x' ∧ 0 ≤ y' ∧ 0 ≤ z' ∧
    x + y + z + x' + y' + z' = 1 ∧ p = x + z + y' ∧ q = x + y + z' ∧ r = y + z + x'

theorem three_shares (p q r : ℝ) :
    Shares p q r ↔ (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) ∧ (0 ≤ r ∧ r ≤ 1) ∧
      1 ≤ p + q + r ∧ p + q + r ≤ 2 := by
  constructor
  · rintro ⟨x, y, z, x', y', z', h1, h2, h3, h4, h5, h6, h, rfl, rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨p0, p1⟩, ⟨q0, q1⟩, ⟨r0, r1⟩, h1, h2⟩
    -- x lies in p and q, y in q and r, z in r and p; together p + q + r - 1
    have key : ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = p + q + r - 1 ∧ x + z ≤ p ∧ x + y ≤ q ∧
        y + z ≤ r := by
      rcases le_total (p + q) 1 with a | a
      · rcases le_total (q + r) 1 with b | b
        · exact ⟨0, 0, p + q + r - 1, by linarith, by linarith, by linarith, by ring, by linarith,
            by linarith, by linarith⟩
        · exact ⟨0, q + r - 1, p, by linarith, by linarith, by linarith, by ring, by linarith,
            by linarith, by linarith⟩
      · rcases le_total (q + r) 1 with b | b
        · exact ⟨p + q - 1, 0, r, by linarith, by linarith, by linarith, by ring, by linarith,
            by linarith, by linarith⟩
        · exact ⟨p + q - 1, q + r - 1, 1 - q, by linarith, by linarith, by linarith, by ring,
            by linarith, by linarith, by linarith⟩
    obtain ⟨x, y, z, hx, hy, hz, h, a, b, c⟩ := key
    exact ⟨x, y, z, r - y - z, p - x - z, q - x - y, hx, hy, hz, by linarith, by linarith, by linarith,
      by linarith, by ring, by ring, by ring⟩

/-- **Proposition 4.** Margins `a b c` round three alternatives, all sharpened by the factor `l`: some
electorate has them exactly when none exceeds 1 and their sum does not. -/
theorem room (a b c l : ℝ) :
    Shares ((1 + l * a) / 2) ((1 + l * b) / 2) ((1 + l * c) / 2) ↔
      |l * a| ≤ 1 ∧ |l * b| ≤ 1 ∧ |l * c| ≤ 1 ∧ |l * (a + b + c)| ≤ 1 := by
  rw [three_shares]
  simp only [abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The sum of the margins is the share of the voters who go one way round, less that of the others. -/
theorem lean_round (x y z x' y' z' : ℝ) (h : x + y + z + x' + y' + z' = 1) :
    (2 * (x + z + y') - 1) + (2 * (x + y + z') - 1) + (2 * (y + z + x') - 1) =
      (x + y + z) - (x' + y' + z') := by
  linarith

end shares

/-! ## Letting go of the weakest claims -/

section weakest

open Schulze

variable {α S : Type*} [LinearOrder S] [Zero S] (d : α → α → S)

/-- A claim is kept if it is not a weakest one on any cycle: no way back is as strong throughout. -/
def Kept (u v : α) : Prop := u ≠ v ∧ 0 < d u v ∧ ¬ Reach d (d u v) v u

variable {d}

/-- What is kept is seen, at its own level, one way only. -/
theorem kept_first {u v : α} (h : Kept d u v) : Beats d u v :=
  ⟨d u v, TransGen.single ⟨h.1, le_rfl⟩, h.2.2⟩

/-- **Proposition 5.** The claims kept have no cycle. -/
theorem kept_acyclic (u : α) : ¬ TransGen (Kept d) u u := by
  intro h
  have : ∀ {u v}, TransGen (Kept d) u v → Beats d u v := by
    intro u v h
    induction h with
    | single h => exact kept_first h
    | tail _ h ih => exact beats_trans ih (kept_first h)
  exact beats_irrefl d u (this h)

/-- If the claims of strength at least `s` have no cycle, all of them are kept. -/
theorem threshold_kept {s : S} (hs : 0 < s) (ha : ∀ u, ¬ Reach d s u u) {u v : α} (h : Step d s u v) :
    Kept d u v :=
  ⟨h.1, hs.trans_le h.2, fun hb => ha u ((TransGen.single h).trans (reach_mono h.2 hb))⟩

/-- A claim between different blocs is kept. -/
theorem between_blocs_kept {u v : α} (hne : u ≠ v) (h : 0 < d u v)
    (hb : ¬ TransGen (fun a b => 0 < d a b) v u) : Kept d u v :=
  ⟨hne, h, fun hr => hb (TransGen.mono (fun _ _ h' => h.trans_le h'.2) _ _ hr)⟩

omit [Zero S] in
/-- **Proposition 6.** What has come together at one level stays together at every sharper one. -/
theorem together_stays {s t : S} (hts : t ≤ s) {u v : α} (h : Reach d s u v ∧ Reach d s v u) :
    Reach d t u v ∧ Reach d t v u :=
  ⟨reach_mono hts h.1, reach_mono hts h.2⟩

end weakest

end MajorityWidening
