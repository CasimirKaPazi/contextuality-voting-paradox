module

public import Mathlib

@[expose] public section

/-!
# Widening until it fits

The statements of *Widening until It Fits* (`notes/loops/widening-until-it-fits.md`).

* `one_question` (Proposition 1): the questions round a loop with one-to-one steps are answered sharply,
  except one that is read through a channel `K`. A whole exists exactly when `K` is unchanged by going
  round the loop, `K (M x) = K x`. `through_orbits`: exactly then `K` is a garbling of the map that tells
  only the orbit of a value.
* `odd_iff` (the deciding step of Proposition 2): a lottery over the claims missed, always an odd number
  of them, with chance `t i ≤ 1/2` for claim `i`, exists exactly when `∑ t i ≥ 1`.
* `blur_iff` (Proposition 2): if question `i` is replaced by an even chance with probability `a i`, claim
  `i` is missed with chance `miss a i`, and such a lottery exists exactly when
  `1 + (∑ a i * a (i+1)) / 2 ≤ ∑ a i`. `blur_total`, `blur_equal`, `blur_one`: the total, the equal share
  and one question alone. `views_only`: if the views are blurred and not the questions, the total is 2.
-/

namespace Widening

open Finset

/-! ## One question read coarsely -/

section one

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-- `W x x' y`: the questions before and after the coarse one are answered `x` and `x'`, and it `y`. The
sharp steps round the rest of the loop make `x' = M x`. The two contexts of the coarse question are read
through `K`, from `x` and from `x'`. -/
def Whole (μ : X → ℝ) (M : Equiv.Perm X) (K : X → Y → ℝ) (W : X → X → Y → ℝ) : Prop :=
  (∀ x x' y, 0 ≤ W x x' y) ∧ (∀ x x' y, W x x' y ≠ 0 → x' = M x) ∧
    (∀ x y, ∑ x', W x x' y = μ x * K x y) ∧ ∀ x' y, ∑ x, W x x' y = μ (M.symm x') * K x' y

omit [Fintype Y] in
/-- **Proposition 1.** -/
theorem one_question (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (M : Equiv.Perm X) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) : (∃ W, Whole μ M K W) ↔ ∀ x, K (M x) = K x := by
  constructor
  · rintro ⟨W, -, h1, h2, h3⟩ x
    funext y
    have e1 : ∑ x', W x x' y = W x (M x) y :=
      Finset.sum_eq_single _ (fun x' _ hx => by by_contra h; exact hx (h1 _ _ _ h)) (by simp)
    have e2 : ∑ z, W z (M x) y = W x (M x) y :=
      Finset.sum_eq_single _ (fun z _ hz => by
        by_contra h; exact hz (M.injective (h1 _ _ _ h)).symm) (by simp)
    have a := h2 x y
    have b := h3 (M x) y
    rw [e1] at a
    rw [e2, a, Equiv.symm_apply_apply] at b
    exact (mul_left_cancel₀ (hμ x).ne' b).symm
  · intro h
    refine ⟨fun x x' y => if x' = M x then μ x * K x y else 0, ?_, ?_, ?_, ?_⟩
    · intro x x' y
      dsimp only
      split_ifs
      · exact mul_nonneg (hμ x).le (hK x y)
      · exact le_rfl
    · intro x x' y hne
      by_contra hc
      simp [hc] at hne
    · intro x y; simp
    · intro x' y
      rw [Finset.sum_eq_single (M.symm x')]
      · have := h (M.symm x')
        rw [Equiv.apply_symm_apply] at this
        simp [this]
      · intro z _ hz
        have : x' ≠ M z := by rintro rfl; simp at hz
        simp [this]
      · simp

omit [DecidableEq X] [Fintype Y] in
/-- What is unchanged by going round is a function of the orbit, and conversely. -/
theorem through_orbits (M : Equiv.Perm X) (K : X → Y → ℝ) :
    (∀ x, K (M x) = K x) ↔ ∃ L : Quotient (Equiv.Perm.SameCycle.setoid M) → Y → ℝ,
      ∀ x, K x = L (Quotient.mk _ x) := by
  constructor
  · intro h
    have hz : ∀ (n : ℕ) x, K ((M ^ n) x) = K x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    refine ⟨Quotient.lift K ?_, fun x => rfl⟩
    intro a b hab
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := M) hab
    rw [← hn, hz]
  · rintro ⟨L, hL⟩ x
    rw [hL, hL]
    congr 1
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl M x))

end one

/-! ## An odd number of misses -/

/-- 1 for a miss, 0 for a hit. -/
def ind (z : ZMod 2) : ℝ := if z = 1 then 1 else 0

/-- Some lottery over the claims missed has chance `t i` for claim `i` and chance `p` for an odd number. -/
def Lot {n : ℕ} (t : Fin n → ℝ) (p : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (d : Ω → Fin n → ZMod 2),
    (∀ o, 0 ≤ w o) ∧ ∑ o, w o = 1 ∧ (∀ i, ∑ o, w o * ind (d o i) = t i) ∧
      ∑ o, w o * ind (∑ i, d o i) = p

/-- One more claim is added. -/
theorem lot_step {n : ℕ} {t : Fin n → ℝ} {p : ℝ} (h : Lot t p) (τ p' : ℝ)
    (h1 : p' ≤ p + τ) (h2 : τ ≤ p + p') (h3 : p ≤ p' + τ) (h4 : τ + p + p' ≤ 2) :
    Lot (Fin.snoc t τ : Fin (n + 1) → ℝ) p' := by
  obtain ⟨Ω, _, w, d, hw, hs, ht, hp⟩ := h
  have zc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hind : ∀ z, 0 ≤ ind z ∧ ind z ≤ 1 := by
    intro z; unfold ind; split_ifs <;> norm_num
  have p0 : 0 ≤ p := hp ▸ Finset.sum_nonneg fun o _ => mul_nonneg (hw o) (hind _).1
  have p1 : p ≤ 1 := by
    rw [← hp, ← hs]
    exact Finset.sum_le_sum fun o _ => mul_le_of_le_one_right (hw o) (hind _).2
  obtain ⟨q1, hq1, hq1', e1⟩ : ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p * q = (τ + p - p') / 2 := by
    rcases p0.eq_or_lt with h0 | h0
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨(τ + p - p') / 2 / p, div_nonneg (by linarith) p0, (div_le_one h0).2 (by linarith),
        by field_simp⟩
  obtain ⟨q0, hq0, hq0', e0⟩ : ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ (1 - p) * q = (τ + p' - p) / 2 := by
    rcases p1.eq_or_lt with h0 | h0
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have : 0 < 1 - p := by linarith
      exact ⟨(τ + p' - p) / 2 / (1 - p), div_nonneg (by linarith) this.le,
        (div_le_one this).2 (by linarith), by field_simp⟩
  let s : Ω → ZMod 2 := fun o => ∑ i, d o i
  let q : Ω → ℝ := fun o => q1 * ind (s o) + q0 * (1 - ind (s o))
  have hq : ∀ o, 0 ≤ q o ∧ q o ≤ 1 := by
    intro o
    rcases zc (s o) with h | h <;> simp [q, h, ind, hq1, hq1', hq0, hq0']
  have sumq : ∑ o, w o * q o = p * q1 + (1 - p) * q0 := by
    have : ∀ o, w o * q o = q1 * (w o * ind (s o)) + q0 * (w o - w o * ind (s o)) := by
      intro o; simp only [q]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]
    rw [show ∑ o, w o * ind (s o) = p from hp]; ring
  have sumr : ∑ o, w o * (ind (s o) * (1 - q o) + (1 - ind (s o)) * q o)
      = p * (1 - q1) + (1 - p) * q0 := by
    have : ∀ o, w o * (ind (s o) * (1 - q o) + (1 - ind (s o)) * q o)
        = (1 - q1) * (w o * ind (s o)) + q0 * (w o - w o * ind (s o)) := by
      intro o
      rcases zc (s o) with h | h <;> simp [q, h, ind] <;> ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]
    rw [show ∑ o, w o * ind (s o) = p from hp]; ring
  refine ⟨Ω × Bool, inferInstance, fun o => w o.1 * (if o.2 then q o.1 else 1 - q o.1),
    fun o => Fin.snoc (d o.1) (if o.2 then 1 else 0), ?_, ?_, ?_, ?_⟩
  · rintro ⟨o, b⟩
    refine mul_nonneg (hw o) ?_
    dsimp only
    split_ifs
    · exact (hq o).1
    · linarith [(hq o).2]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) hs; ring
  · intro i
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      have : ∀ o, w o * q o * ind 1 + w o * (1 - q o) * ind 0 = w o * q o := by
        intro o; simp [ind]
      simp only [this, sumq, e1, e0]; ring
    · simp only [Fin.snoc_castSucc]
      refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) (ht i); ring
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    have : ∀ o, w o * q o * ind (∑ i, d o i + 1) + w o * (1 - q o) * ind (∑ i, d o i + 0)
        = w o * (ind (s o) * (1 - q o) + (1 - ind (s o)) * q o) := by
      intro o
      have e : ∑ i, d o i = s o := rfl
      rw [e]
      have two : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zc (s o) with h | h <;> simp [h, ind, two]
    simp only [this, sumr]; linarith

/-- The chance of an odd number can be raised claim by claim up to a cap. -/
theorem lot_min (c : ℝ) (hc : 1 / 2 ≤ c) : ∀ {n : ℕ} (t : Fin n → ℝ), (∀ i, 0 ≤ t i) →
    (∀ i, t i ≤ 1 / 2) → (∀ i, t i ≤ 2 * (1 - c)) → Lot t (min (∑ i, t i) c) := by
  intro n
  induction n with
  | zero =>
    intro t _ _ _
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ i => i.elim0, ?_, ?_, ?_, ?_⟩
    · intro _; exact zero_le_one
    · simp
    · intro i; exact i.elim0
    · simp [ind, min_eq_left (show (0 : ℝ) ≤ c by linarith)]
  | succ n ih =>
    intro t h0 h1 h2
    have h := ih (fun i => t i.castSucc) (fun i => h0 _) (fun i => h1 _) (fun i => h2 _)
    have hT : 0 ≤ ∑ i : Fin n, t i.castSucc := Finset.sum_nonneg fun i _ => h0 _
    have a0 := h0 (Fin.last n)
    have a1 := h1 (Fin.last n)
    have a2 := h2 (Fin.last n)
    have := lot_step h (t (Fin.last n)) (min (∑ i, t i) c) ?_ ?_ ?_ ?_
    · have e : (Fin.snoc (fun i : Fin n => t i.castSucc) (t (Fin.last n)) : Fin (n + 1) → ℝ) = t := by
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rwa [e] at this
    all_goals
      rw [Fin.sum_univ_castSucc]
      generalize ∑ i : Fin n, t i.castSucc = T at *
      rcases min_cases T c with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases min_cases (T + t (Fin.last n)) c with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith

/-- **The deciding step of Proposition 2.** -/
theorem odd_iff {n : ℕ} (t : Fin (n + 1) → ℝ) (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1 / 2) :
    Lot t 1 ↔ 1 ≤ ∑ i, t i := by
  constructor
  · rintro ⟨Ω, _, w, d, hw, -, ht, hp⟩
    rw [← hp, ← Finset.sum_congr rfl fun i _ => ht i, Finset.sum_comm]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw o)
    have hn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ ind (d o i) := by
      intro i _; unfold ind; split_ifs <;> norm_num
    by_cases hz : ∀ i, d o i = 0
    · simp [hz, ind]
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      have hi1 : d o i = 1 := by
        have zc : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact zc _ hi
      calc ind (∑ i, d o i) ≤ 1 := by unfold ind; split_ifs <;> norm_num
        _ = ind (d o i) := by simp [hi1, ind]
        _ ≤ _ := Finset.single_le_sum hn (Finset.mem_univ i)
  · intro hs
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ t ⟨0, Finset.mem_univ _⟩
    let σ := Equiv.swap m (Fin.last n)
    let r : Fin (n + 1) → ℝ := fun i => t (σ i)
    have hl : r (Fin.last n) = t m := by simp [r, σ]
    have hle : ∀ i, r i ≤ r (Fin.last n) := fun i => hl ▸ hm _ (Finset.mem_univ _)
    have hsum : 1 ≤ ∑ i, r i := by rw [Equiv.sum_comp σ t]; exact hs
    rw [Fin.sum_univ_castSucc] at hsum
    have r1 : r (Fin.last n) ≤ 1 / 2 := h1 _
    have r0 : 0 ≤ r (Fin.last n) := h0 _
    have hlot := lot_min (1 - r (Fin.last n)) (by linarith) (fun i : Fin n => r i.castSucc)
      (fun i => h0 _) (fun i => h1 _) (fun i => by linarith [hle i.castSucc])
    rw [min_eq_right (by linarith)] at hlot
    obtain ⟨Ω, i1, w, d, hw, h2, ht, hp⟩ := lot_step hlot (r (Fin.last n)) 1
      (by linarith) (by linarith) (by linarith) (by linarith)
    have e : (Fin.snoc (fun i : Fin n => r i.castSucc) (r (Fin.last n)) : Fin (n + 1) → ℝ) = r := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [e] at ht
    refine ⟨Ω, i1, w, fun o i => d o (σ i), hw, h2, fun i => ?_, ?_⟩
    · rw [ht (σ i)]; simp [r, σ]
    · refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) hp
      rw [Equiv.sum_comp σ (d o)]

/-! ## Blurring the questions -/

/-- The chance that claim `i`, between the questions `i` and `i + 1`, is missed when each question is
replaced by an even chance with probability `a`. -/
noncomputable def miss {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (1 - (1 - a i) * (1 - a (i + 1))) / 2

variable {n : ℕ} (a : Fin (n + 1) → ℝ)

theorem sum_miss : ∑ i, miss a i = ∑ i, a i - (∑ i, a i * a (i + 1)) / 2 := by
  have e : ∀ i, miss a i = a i / 2 + a (i + 1) / 2 - a i * a (i + 1) / 2 := by
    intro i; unfold miss; ring
  have h : ∑ i : Fin (n + 1), a (i + 1) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight 1) a
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, h]
  ring

/-- **Proposition 2.** -/
theorem blur_iff (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    Lot (miss a) 1 ↔ 1 + (∑ i, a i * a (i + 1)) / 2 ≤ ∑ i, a i := by
  rw [odd_iff, sum_miss]
  · constructor <;> intro h <;> linarith
  · intro i; unfold miss
    nlinarith [h0 i, h1 i, h0 (i + 1), h1 (i + 1)]
  · intro i; unfold miss
    nlinarith [mul_nonneg (sub_nonneg.2 (h1 i)) (sub_nonneg.2 (h1 (i + 1)))]

/-- In total at least 1. -/
theorem blur_total (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (h : Lot (miss a) 1) : 1 ≤ ∑ i, a i := by
  have := (blur_iff a h0 h1).1 h
  have p : 0 ≤ ∑ i, a i * a (i + 1) := Finset.sum_nonneg fun i _ => mul_nonneg (h0 _) (h0 _)
  linarith

/-- The same blur `b` everywhere, on a loop of `n + 1` questions. -/
theorem blur_equal (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    Lot (miss fun _ : Fin (n + 1) => b) 1 ↔ (1 - b) ^ 2 ≤ 1 - 2 / (n + 1) := by
  rw [blur_iff _ (fun _ => h0) (fun _ => h1)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have : (0 : ℝ) < n + 1 := by positivity
  rw [le_sub_iff_add_le, ← sub_nonneg, ← sub_nonneg (a := (1 : ℝ))]
  have e : 1 - ((1 - b) ^ 2 + 2 / (n + 1)) =
      (2 / (n + 1)) * ((n + 1) * b - (1 + (n + 1) * (b * b) / 2)) := by field_simp; ring
  rw [e]
  exact (mul_nonneg_iff_of_pos_left (by positivity)).symm

/-- One question given up entirely is enough, on a loop of two or more. -/
theorem blur_one (hn : 0 < n) (j : Fin (n + 1)) : Lot (miss (Pi.single j (1 : ℝ))) 1 := by
  have hs : ∀ i, 0 ≤ (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) i ∧
      (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) i ≤ 1 := by
    intro i; by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [blur_iff _ (fun i => (hs i).1) (fun i => (hs i).2)]
  have hz : ∀ i, (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) i *
      (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) (i + 1) = 0 := by
    intro i
    by_cases h : i = j
    · subst h
      have : i + 1 ≠ i := by
        intro h
        have h1 : (1 : Fin (n + 1)) = 0 := by simpa using h
        have := congrArg Fin.val h1
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
        simp at this
      simp [this]
    · simp [h]
  simp [hz]

/-- If each view by itself is replaced by even chances with probability `b i`, the total is 2. -/
theorem views_only (b : Fin (n + 1) → ℝ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    Lot (fun i => b i / 2) 1 ↔ 2 ≤ ∑ i, b i := by
  rw [odd_iff _ (fun i => by linarith [h0 i]) (fun i => by linarith [h1 i]), ← Finset.sum_div]
  constructor <;> intro h <;> linarith

end Widening
