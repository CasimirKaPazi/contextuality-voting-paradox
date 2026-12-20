/-
  *When the Refusal of Takeover Is Forced* (`notes/alignment/refusing-takeover.md`), Section 5: what was
  left open of Propositions 9 and 10, on `DilemmaBargain.lean` and `TwoSidesBargain.lean`.

  * `pN`, `qN_nonpos_iff`, `pN_between`: **Proposition 9 (1)**. Under Nash's solution cooperation for
    certain is agreed exactly up to the share p_N, which lies strictly between 1/2 and b.
  * `raiffa_one_step`: Raiffa's procedure with every member counted. Above the threshold the best
    acceptable lotteries of the two sides are mixtures of cooperation with the larger side's
    defection that hold the other side at its ballot value, and their average with the shares as
    weights is the mixture with the weight q_N.
  * `best_holds_other`: **Proposition 10 (3)**, the first statement. An acceptable lottery that is best for
    one side holds the other exactly at its ballot value.
  * `nash_attained`, `ks_attained`: **Proposition 10 (3)**, the converse in the last statement. If Nash's
    solution is the second random ballot, or if the midpoint of the two best points cannot be
    improved for both sides, all gains lie below the line through the two best points.
-/
module

public import Mathlib
public import Alignment.DilemmaBargain
public import Alignment.TwoSidesBargain

@[expose] public section

open Finset

namespace BargainSteps

open DilemmaBargain TwoSidesBargain

/-! ### The value of p_N -/

/-- The share up to which cooperation for certain is agreed under Nash's solution. -/
noncomputable def pN (b : ℝ) : ℝ :=
  ((3 * b - 1) - √((1 - b) * (8 * b ^ 2 - 5 * b + 1))) / (2 * (2 * b - 1))

/-- b(1 − b) q_N is quadratic in p. -/
lemma qN_quadratic {b : ℝ} (hb0 : b ≠ 0) (hb1 : 1 - b ≠ 0) (p : ℝ) :
    4 * (2 * b - 1) * (b * (1 - b) * qN b p) =
      (1 - b) * (8 * b ^ 2 - 5 * b + 1) - (3 * b - 1 - 2 * (2 * b - 1) * p) ^ 2 := by
  unfold qN; field_simp; ring

lemma disc_pos {b : ℝ} (hb1 : b < 1) : 0 < (1 - b) * (8 * b ^ 2 - 5 * b + 1) :=
  mul_pos (by linarith) (by nlinarith [sq_nonneg (16 * b - 5)])

/-- **Proposition 9 (1)**: q_N ≤ 0, so that cooperation for certain is agreed, exactly for p ≤ p_N. -/
theorem qN_nonpos_iff {b p : ℝ} (hb : 1 / 2 < b) (hb1 : b < 1) (hp1 : p < 1) :
    qN b p ≤ 0 ↔ p ≤ pN b := by
  have hc : 0 < 2 * b - 1 := by linarith
  have hbb : 0 < b * (1 - b) := mul_pos (by linarith) (by linarith)
  have hq := qN_quadratic (b := b) (by linarith) (by linarith) p
  have hD := disc_pos hb1
  set D := (1 - b) * (8 * b ^ 2 - 5 * b + 1)
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  have hs2 : √D ^ 2 = D := Real.sq_sqrt hD.le
  have h1 : p ≤ pN b ↔ √D ≤ 3 * b - 1 - 2 * (2 * b - 1) * p := by
    unfold pN
    rw [le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  have h2 : qN b p ≤ 0 ↔ D ≤ (3 * b - 1 - 2 * (2 * b - 1) * p) ^ 2 := by
    have hk : 0 < 4 * (2 * b - 1) * (b * (1 - b)) := by positivity
    have e : 4 * (2 * b - 1) * (b * (1 - b)) * qN b p =
        D - (3 * b - 1 - 2 * (2 * b - 1) * p) ^ 2 := by rw [← hq]; ring
    constructor
    · intro h
      have := mul_nonpos_of_nonneg_of_nonpos hk.le h
      linarith
    · intro h
      by_contra hno
      have := mul_pos hk (not_le.1 hno)
      linarith
  rw [h1, h2]
  constructor
  · intro h
    -- above b the weight is positive, so p < b, and there the base of the square is positive
    have hpb : p < b := by
      by_contra hno
      have hq0 := h2.2 h
      rcases (not_lt.1 hno).eq_or_lt with h3 | h3
      · rw [← h3, qN_at_threshold] at hq0; linarith
      · have := qN_above hb h3 hp1; linarith
    have hpos : 0 < 3 * b - 1 - 2 * (2 * b - 1) * p := by
      have : 2 * (2 * b - 1) * p < 2 * (2 * b - 1) * b := mul_lt_mul_of_pos_left hpb (by linarith)
      nlinarith
    exact Real.sqrt_le_iff.2 ⟨hpos.le, h⟩
  · intro h
    rw [← hs2]
    exact pow_le_pow_left₀ hs.le h 2

/-- p_N lies strictly between 1/2 and the threshold b. -/
theorem pN_between {b : ℝ} (hb : 1 / 2 < b) (hb1 : b < 1) : 1 / 2 < pN b ∧ pN b < b := by
  have hc : 0 < 2 * b - 1 := by linarith
  have hD := disc_pos hb1
  have h2 : pN b < b := by
    by_contra hno
    have := (qN_nonpos_iff hb hb1 hb1).2 (not_lt.1 hno)
    rw [qN_at_threshold] at this
    linarith
  refine ⟨?_, h2⟩
  unfold pN
  rw [lt_div_iff₀ (by linarith), lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', Real.sqrt_lt' (by linarith)]
  nlinarith [mul_pos (mul_pos hc hc) (by linarith : (0 : ℝ) < b)]

/-! ### Raiffa's procedure -/

/-- Above the threshold one step of Raiffa's procedure with every member counted gives q_N: `mix q₁`
    holds the smaller side at its ballot value, `mix q₀` the larger, and their average with the
    shares as weights is `mix (qN b p)`. By `frontier_A` each is the best acceptable lottery of its
    side. -/
theorem raiffa_one_step {b P p : ℝ} (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b) (hpb : b ≤ p)
    (hp1 : p < 1) :
    ∃ q₀ q₁ : ℝ, Acc b P p (mix q₀) ∧ Acc b P p (mix q₁) ∧
      (∀ r, Acc b P p r → yv b P r ≤ yv b P (mix q₀)) ∧
      (∀ r, Acc b P p r → xv b P r ≤ xv b P (mix q₁)) ∧
      ∀ o, p * mix q₁ o + (1 - p) * mix q₀ o = mix (qN b p) o := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1 - b := by linarith
  set q₀ := (p - b) / (1 - b) with h0
  set q₁ := (p + b - 1) / b with h1
  have e0 : q₀ * (1 - b) = p - b := div_mul_cancel₀ _ hb'.ne'
  have e1 : q₁ * b = p + b - 1 := div_mul_cancel₀ _ hb0.ne'
  have a0 : 0 ≤ q₀ := div_nonneg (by linarith) hb'.le
  have a1 : 0 ≤ q₁ := div_nonneg (by linarith) hb0.le
  have b0 : q₀ ≤ 1 := (div_le_one hb').2 (by linarith)
  have b1 : q₁ ≤ 1 := (div_le_one hb0).2 (by linarith)
  have hle : q₀ ≤ q₁ := by
    rw [h0, h1, div_le_div_iff₀ hb' hb0]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith : (0 : ℝ) ≤ 2 * b - 1)]
  have hx0 : xv b P (mix q₀) = p := by rw [xv_mix]; linarith
  have hy1 : yv b P (mix q₁) = 1 - p := by rw [yv_mix]; linarith
  have hy0 : 1 - p ≤ yv b P (mix q₀) := by
    rw [← hy1, yv_mix, yv_mix]; exact mul_le_mul_of_nonneg_left (by linarith) hb0.le
  have hx1 : p ≤ xv b P (mix q₁) := by
    rw [← hx0, xv_mix, xv_mix]
    have := mul_le_mul_of_nonneg_right hle hb'.le
    linarith
  refine ⟨q₀, q₁, ⟨mix_lot a0 b0, hx0.ge, hy0⟩, ⟨mix_lot a1 b1, hx1, hy1.ge⟩, fun r hr => ?_,
    fun r hr => ?_, fun o => ?_⟩
  · have h := frontier_A hb hPb hr.1
    have h2 : b * p ≤ b * xv b P r := mul_le_mul_of_nonneg_left hr.2.1 hb0.le
    have e : (1 - b) * yv b P (mix q₀) = b - b * p := by
      rw [yv_mix]; linear_combination (-b) * e0
    refine le_of_mul_le_mul_left ?_ hb'
    linarith
  · have h := frontier_A hb hPb hr.1
    have h2 : (1 - b) * (1 - p) ≤ (1 - b) * yv b P r := mul_le_mul_of_nonneg_left hr.2.2 hb'.le
    have e : b * xv b P (mix q₁) = b - (1 - b) * (1 - p) := by
      rw [xv_mix]; linear_combination (1 - b) * e1
    refine le_of_mul_le_mul_left ?_ hb0
    linarith
  · have hq : p * q₁ + (1 - p) * q₀ = qN b p := by
      rw [qN_alt hb0.ne' hb'.ne', h0, h1]; field_simp; ring
    rw [← hq]
    cases o <;> simp only [mix] <;> ring

/-! ### Proposition 10 (3) -/

/-- **Proposition 10 (3)**, the first statement. Outcomes worth u to one side and v to the other, u at
    most 1 and equal to 1 at the outcome a alone, which is worth 0 to the other side. If the lottery
    w is best for the first side among those that leave it p and the other side 1 − p, p < 1, then w
    leaves the other side exactly 1 − p. For the other side, exchange u and v, and p and 1 − p. -/
theorem best_holds_other {ι : Type*} [Fintype ι] {u v : ι → ℝ} {p : ℝ} (hp1 : p < 1) {a : ι}
    (hu : ∀ i, u i ≤ 1) (ha : u a = 1) (hua : ∀ i, u i = 1 → i = a) (hva : v a = 0) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : p ≤ ∑ i, w i * u i)
    (hy : 1 - p ≤ ∑ i, w i * v i)
    (hbest : ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → ∑ i, w' i = 1 → p ≤ ∑ i, w' i * u i →
      1 - p ≤ ∑ i, w' i * v i → ∑ i, w' i * u i ≤ ∑ i, w i * u i) :
    ∑ i, w i * v i = 1 - p := by
  classical
  by_contra hne
  have hgt : 1 - p < ∑ i, w i * v i := lt_of_le_of_ne hy (Ne.symm hne)
  set U := ∑ i, w i * u i with hU
  set W := ∑ i, w i * v i with hW
  have hU1 : U ≤ 1 := by
    rw [← hs, hU]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hu i)
  have hW0 : 0 < W := by linarith
  -- a little weight moved to a
  set t := (W - (1 - p)) / W with ht
  have ht0 : 0 < t := div_pos (by linarith) hW0
  have ht1 : t ≤ 1 := (div_le_one hW0).2 (by linarith)
  have htW : t * W = W - (1 - p) := div_mul_cancel₀ _ hW0.ne'
  let w' : ι → ℝ := fun i => (1 - t) * w i + if i = a then t else 0
  have hsum : ∀ f : ι → ℝ, ∑ i, w' i * f i = (1 - t) * ∑ i, w i * f i + t * f a := fun f => by
    simp only [w', add_mul, sum_add_distrib, mul_sum, mul_assoc, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
  have h1 := hbest w' (fun i => add_nonneg (mul_nonneg (by linarith) (hw i))
      (by split_ifs <;> linarith))
    (by have := hsum fun _ => 1; simp only [mul_one, hs] at this; rw [this]; ring)
    (by rw [hsum, ← hU, ha]; nlinarith) (by rw [hsum, ← hW, hva]; linarith)
  rw [hsum, ← hU, ha] at h1
  have hUe : U = 1 := by
    refine le_antisymm hU1 ?_
    by_contra hlt
    have := mul_pos ht0 (sub_pos.2 (not_le.1 hlt))
    linarith
  -- then w is on a alone, which is worth nothing to the other side
  have h2 : ∑ i, w i * (1 - u i) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [hs, ← hU, hUe, sub_self]
  have h3 := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hw i) (sub_nonneg.2 (hu i))).1 h2
  have h4 : W = 0 := sum_eq_zero fun i hi => by
    rcases mul_eq_zero.1 (h3 i hi) with h | h
    · rw [h, zero_mul]
    · rw [hua i (by linarith), hva, mul_zero]
  linarith

/-- **Proposition 10 (3)**, the converse for Nash's solution: if it gives both sides their own shares of
    the largest gains m and m', all gains lie below the line through (m, 0) and (0, m'). -/
theorem nash_attained {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) {p m m' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : 0 < m) (hm' : 0 < m') (hg : (p * m, (1 - p) * m') ∈ A)
    (hmax : ∀ z ∈ A, 0 < z.1 → 0 < z.2 → p * Real.log z.1 + (1 - p) * Real.log z.2 ≤
      p * Real.log (p * m) + (1 - p) * Real.log ((1 - p) * m'))
    {z : ℝ × ℝ} (hz : z ∈ A) (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) : z.1 / m + z.2 / m' ≤ 1 := by
  have hq : 0 < 1 - p := by linarith
  have h := nash_tangent hA hp0.le hp1.le hg (mul_pos hp0 hm) (mul_pos hq hm') hmax hz hz1 hz2
  have e : p * (z.1 / (p * m)) + (1 - p) * (z.2 / ((1 - p) * m')) = z.1 / m + z.2 / m' := by
    field_simp
  simpa only [e] using h

/-- **Proposition 10 (3)**, the converse for Kalai and Smorodinsky: if the midpoint of the two best
    points cannot be improved for both sides, all gains lie below the line through them. -/
theorem ks_attained {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m')
    (hL : (m, (0 : ℝ)) ∈ A) (hS : ((0 : ℝ), m') ∈ A)
    (hmid : ¬∃ z ∈ A, m / 2 < z.1 ∧ m' / 2 < z.2) {z : ℝ × ℝ} (hz : z ∈ A) :
    z.1 / m + z.2 / m' ≤ 1 := by
  by_contra hno
  set x := z.1 / m with hx
  set y := z.2 / m' with hy
  have ex : z.1 = x * m := (div_mul_cancel₀ _ hm.ne').symm
  have ey : z.2 = y * m' := (div_mul_cancel₀ _ hm'.ne').symm
  set η := x + y - 1 with hη
  have hη0 : 0 < η := by linarith [not_le.1 hno]
  have hd : 0 < 2 * (1 + |x| + |y|) := by positivity
  -- a little weight on z, the rest on the two best points
  set t := 1 / (2 * (1 + |x| + |y|)) with ht
  have ht0 : 0 < t := div_pos one_pos hd
  have htd : t * (2 * (1 + |x| + |y|)) = 1 := div_mul_cancel₀ _ hd.ne'
  have htx : t * x ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self x) ht0.le, mul_nonneg ht0.le (abs_nonneg y)]
  have hty : t * y ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self y) ht0.le, mul_nonneg ht0.le (abs_nonneg x)]
  have htη := mul_pos ht0 hη0
  have hmem := hA.sum_mem (t := (univ : Finset (Fin 3)))
    (w := ![t, 1 / 2 + t * η / 2 - t * x, 1 / 2 + t * η / 2 - t * y])
    (z := ![z, (m, 0), (0, m')])
    (fun i _ => by fin_cases i <;> simp <;> linarith)
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [hη]; ring)
    (fun i _ => by fin_cases i <;> simp [hz, hL, hS])
  refine hmid ⟨_, hmem, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      mul_zero, add_zero, ex]
    nlinarith [mul_pos htη hm]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, ey]
    nlinarith [mul_pos htη hm']

end BargainSteps
