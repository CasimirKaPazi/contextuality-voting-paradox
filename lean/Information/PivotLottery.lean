module

public import Mathlib

@[expose] public noncomputable section

/-!
# The pivot lottery of a self-confirming poll

*Self-Confirming Polls as Fixed Points* (`notes/strategy/strategic-information/self-confirming-polls.md`),
Section 6: Proposition 1 and Corollary 2 (1) and (2).

The setting: three candidates `a`, `b`, `c`, weights `wabc, …, wcba ≥ 0` with sum one on the six
rankings (`wabc` for the ranking a, b, c), and a pivot lottery `q` with full support. A voter of the
ranking x, y, z approves y with the probability `q_z / (q_x + q_z)`: with uniform values this is one
less her threshold `q_x / (q_x + q_z)`. The tallies `Ta`, `Tb`, `Tc` and the margins `ga`, `gb`,
`gc` of the candidates against `q`, as shares, are written out.

* `pivot_exists`: three positive numbers are `c q_a q_b`, `c q_b q_c` and `c q_c q_a` for a lottery
  `q` with full support and `c > 0`; `threshold`: the threshold of the ranking x, y, z is then
  `q_x / (q_x + q_z)`.
* `tally_a`, `tally_b`, `tally_c`: **Proposition 1**, `T_x = 1/2 + g_x(q) / (2(1 − q_x))`.
* `weighted_zero`: **Corollary 2 (1)**, `Σ q_x (1 − q_x)(T_x − 1/2) = 0`.
* `margin_bound`: **Corollary 2 (2)**, if the tallies lie within `Δ` of each other, every margin
  against `q` is at most `2Δ` in absolute value.
* `tie_order`, `pivot_order`: **Proposition 3**, with noise of the same shape and a reverse hazard
  that does not increase, the candidate with the higher tally ties the third candidate at least as
  often, and so has at least the pivot weight.
* `variance_split`, `separate`: the beliefs of the model, for ties, as independent noise with the
  variances `β_x − (T_x − T_y)(T_x − T_z)`, `β_x` the share of ballots that separate `x`.

Not here: Corollary 2 (3) and (4) and Corollary 4, which are limits, and the model of beliefs that gives the
probabilities of ties. That log-concave densities have a reverse hazard that does not increase, and the
strict half of Proposition 3, are in `Alignment/LogConcaveErrors.lean`.
-/

namespace PivotLottery

/-- Three positive tie probabilities are products for a lottery with full support. -/
theorem pivot_exists {gab gbc gca : ℝ} (h1 : 0 < gab) (h2 : 0 < gbc) (h3 : 0 < gca) :
    ∃ qa qb qc k : ℝ, 0 < qa ∧ 0 < qb ∧ 0 < qc ∧ qa + qb + qc = 1 ∧ 0 < k ∧
      gab = k * qa * qb ∧ gbc = k * qb * qc ∧ gca = k * qc * qa := by
  set ra := Real.sqrt (gab * gca / gbc)
  set rb := Real.sqrt (gab * gbc / gca)
  set rc := Real.sqrt (gbc * gca / gab)
  have pa : 0 < ra := Real.sqrt_pos.2 (by positivity)
  have pb : 0 < rb := Real.sqrt_pos.2 (by positivity)
  have pc : 0 < rc := Real.sqrt_pos.2 (by positivity)
  have hab : ra * rb = gab := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show gab * gca / gbc * (gab * gbc / gca) = gab * gab by field_simp]
    exact Real.sqrt_mul_self h1.le
  have hbc : rb * rc = gbc := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show gab * gbc / gca * (gbc * gca / gab) = gbc * gbc by field_simp]
    exact Real.sqrt_mul_self h2.le
  have hca : rc * ra = gca := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show gbc * gca / gab * (gab * gca / gbc) = gca * gca by field_simp]
    exact Real.sqrt_mul_self h3.le
  set S := ra + rb + rc
  have hS : 0 < S := by positivity
  refine ⟨ra / S, rb / S, rc / S, S ^ 2, by positivity, by positivity, by positivity,
    by rw [← add_div, ← add_div, div_self hS.ne'], by positivity, ?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith

/-- The threshold of a voter ranking x, y, z, when the ties are `k q_x q_y` and `k q_y q_z`. -/
theorem threshold {k qx qy qz : ℝ} (hk : 0 < k) (hx : 0 < qx) (hy : 0 < qy) (hz : 0 < qz) :
    k * qx * qy / (k * qx * qy + k * qy * qz) = qx / (qx + qz) := by
  field_simp

set_option linter.unusedVariables false in
/-- The tallies when the ranking x, y, z approves y with the probability `q_z / (q_x + q_z)`. -/
def Ta (wabc wacb wbac wbca wcab wcba qa qb qc : ℝ) : ℝ := wabc + wacb + wbac * (qc / (qb + qc)) + wcab * (qb / (qb + qc))
set_option linter.unusedVariables false in
def Tb (wabc wacb wbac wbca wcab wcba qa qb qc : ℝ) : ℝ := wbac + wbca + wabc * (qc / (qa + qc)) + wcba * (qa / (qa + qc))
set_option linter.unusedVariables false in
def Tc (wabc wacb wbac wbca wcab wcba qa qb qc : ℝ) : ℝ := wcab + wcba + wacb * (qb / (qa + qb)) + wbca * (qa / (qa + qb))

set_option linter.unusedVariables false in
/-- The margins against `q`, as shares. -/
def ga (wabc wacb wbac wbca wcab wcba qa qb qc : ℝ) : ℝ := qb * ((wabc + wacb + wcab) - (wbac + wbca + wcba)) +
  qc * ((wabc + wacb + wbac) - (wcab + wcba + wbca))
set_option linter.unusedVariables false in
def gb (wabc wacb wbac wbca wcab wcba qa qb qc : ℝ) : ℝ := qa * ((wbac + wbca + wcba) - (wabc + wacb + wcab)) +
  qc * ((wbac + wbca + wabc) - (wcab + wcba + wacb))
set_option linter.unusedVariables false in
def gc (wabc wacb wbac wbca wcab wcba qa qb qc : ℝ) : ℝ := qa * ((wcab + wcba + wbca) - (wabc + wacb + wbac)) +
  qb * ((wcab + wcba + wacb) - (wbac + wbca + wabc))

variable {wabc wacb wbac wbca wcab wcba qa qb qc : ℝ}

/-- **Proposition 1**, for `a`. -/
theorem tally_a (hw : wabc + wacb + wbac + wbca + wcab + wcba = 1) (hb : 0 < qb) (hc : 0 < qc)
    (hq : qa + qb + qc = 1) :
    Ta wabc wacb wbac wbca wcab wcba qa qb qc =
      1 / 2 + ga wabc wacb wbac wbca wcab wcba qa qb qc / (2 * (1 - qa)) := by
  have h1 : 1 - qa = qb + qc := by linarith
  unfold Ta ga; rw [h1]
  field_simp
  linear_combination (qb + qc) * hw

/-- **Proposition 1**, for `b`. -/
theorem tally_b (hw : wabc + wacb + wbac + wbca + wcab + wcba = 1) (ha : 0 < qa) (hc : 0 < qc)
    (hq : qa + qb + qc = 1) :
    Tb wabc wacb wbac wbca wcab wcba qa qb qc =
      1 / 2 + gb wabc wacb wbac wbca wcab wcba qa qb qc / (2 * (1 - qb)) := by
  have h1 : 1 - qb = qa + qc := by linarith
  unfold Tb gb; rw [h1]
  field_simp
  linear_combination (qa + qc) * hw

/-- **Proposition 1**, for `c`. -/
theorem tally_c (hw : wabc + wacb + wbac + wbca + wcab + wcba = 1) (ha : 0 < qa) (hb : 0 < qb)
    (hq : qa + qb + qc = 1) :
    Tc wabc wacb wbac wbca wcab wcba qa qb qc =
      1 / 2 + gc wabc wacb wbac wbca wcab wcba qa qb qc / (2 * (1 - qc)) := by
  have h1 : 1 - qc = qa + qb := by linarith
  unfold Tc gc; rw [h1]
  field_simp
  linear_combination (qa + qb) * hw

/-- **Corollary 2 (1)**: the tallies weighted by `q_x (1 − q_x)` average one half. -/
theorem weighted_zero (hw : wabc + wacb + wbac + wbca + wcab + wcba = 1) (ha : 0 < qa)
    (hb : 0 < qb) (hc : 0 < qc) (hq : qa + qb + qc = 1) :
    qa * (1 - qa) * (Ta wabc wacb wbac wbca wcab wcba qa qb qc - 1 / 2) +
    qb * (1 - qb) * (Tb wabc wacb wbac wbca wcab wcba qa qb qc - 1 / 2) +
    qc * (1 - qc) * (Tc wabc wacb wbac wbca wcab wcba qa qb qc - 1 / 2) = 0 := by
  rw [tally_a hw hb hc hq, tally_b hw ha hc hq, tally_c hw ha hb hq]
  have h1 : 1 - qa ≠ 0 := by linarith
  have h2 : 1 - qb ≠ 0 := by linarith
  have h3 : 1 - qc ≠ 0 := by linarith
  field_simp
  unfold ga gb gc
  ring

/-- A number whose weighted average with two others is zero lies within `Δ` of zero if it lies
within `Δ` of both. -/
lemma avg_close {x y z wx wy wz Δ : ℝ} (hx : 0 < wx) (hy : 0 ≤ wy) (hz : 0 ≤ wz)
    (h : wx * x + wy * y + wz * z = 0) (hxy : |x - y| ≤ Δ) (hxz : |x - z| ≤ Δ) : |x| ≤ Δ := by
  have hΔ : 0 ≤ Δ := le_trans (abs_nonneg _) hxy
  have e : (wx + wy + wz) * x = wy * (x - y) + wz * (x - z) := by linear_combination h
  have hW : 0 < wx + wy + wz := by linarith
  have h1 : |wy * (x - y) + wz * (x - z)| ≤ (wy + wz) * Δ := by
    calc |wy * (x - y) + wz * (x - z)| ≤ |wy * (x - y)| + |wz * (x - z)| := abs_add_le _ _
      _ = wy * |x - y| + wz * |x - z| := by rw [abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg hz]
      _ ≤ wy * Δ + wz * Δ := add_le_add (mul_le_mul_of_nonneg_left hxy hy)
          (mul_le_mul_of_nonneg_left hxz hz)
      _ = (wy + wz) * Δ := by ring
  rw [← e, abs_mul, abs_of_pos hW] at h1
  have : (wy + wz) * Δ ≤ (wx + wy + wz) * Δ := by nlinarith
  exact le_of_mul_le_mul_left (h1.trans this) hW

/-- **Corollary 2 (2)**: if the tallies lie within `Δ` of each other, every margin against `q`
is at most `2Δ` in absolute value. -/
theorem margin_bound (hw : wabc + wacb + wbac + wbca + wcab + wcba = 1) (ha : 0 < qa)
    (hb : 0 < qb) (hc : 0 < qc) (hq : qa + qb + qc = 1) {Δ : ℝ}
    (hab : |Ta wabc wacb wbac wbca wcab wcba qa qb qc - Tb wabc wacb wbac wbca wcab wcba qa qb qc| ≤ Δ)
    (hbc : |Tb wabc wacb wbac wbca wcab wcba qa qb qc - Tc wabc wacb wbac wbca wcab wcba qa qb qc| ≤ Δ)
    (hca : |Tc wabc wacb wbac wbca wcab wcba qa qb qc - Ta wabc wacb wbac wbca wcab wcba qa qb qc| ≤ Δ) :
    |ga wabc wacb wbac wbca wcab wcba qa qb qc| ≤ 2 * Δ ∧
    |gb wabc wacb wbac wbca wcab wcba qa qb qc| ≤ 2 * Δ ∧
    |gc wabc wacb wbac wbca wcab wcba qa qb qc| ≤ 2 * Δ := by
  have hz := weighted_zero hw ha hb hc hq
  set A := Ta wabc wacb wbac wbca wcab wcba qa qb qc
  set B := Tb wabc wacb wbac wbca wcab wcba qa qb qc
  set C := Tc wabc wacb wbac wbca wcab wcba qa qb qc
  have ea : A = _ := tally_a hw hb hc hq
  have eb : B = _ := tally_b hw ha hc hq
  have ec : C = _ := tally_c hw ha hb hq
  have pa : 0 < 1 - qa := by linarith
  have pb : 0 < 1 - qb := by linarith
  have pc : 0 < 1 - qc := by linarith
  have ga_eq : ga wabc wacb wbac wbca wcab wcba qa qb qc = 2 * (1 - qa) * (A - 1 / 2) := by
    rw [ea]; field_simp; ring
  have gb_eq : gb wabc wacb wbac wbca wcab wcba qa qb qc = 2 * (1 - qb) * (B - 1 / 2) := by
    rw [eb]; field_simp; ring
  have gc_eq : gc wabc wacb wbac wbca wcab wcba qa qb qc = 2 * (1 - qc) * (C - 1 / 2) := by
    rw [ec]; field_simp; ring
  -- one half is a weighted average of the tallies, so it lies within Δ of each
  have wa : 0 < qa * (1 - qa) := by positivity
  have wb : 0 < qb * (1 - qb) := by positivity
  have wc : 0 < qc * (1 - qc) := by positivity
  have d1 : ∀ u v : ℝ, |u - v| ≤ Δ → |(u - 1 / 2) - (v - 1 / 2)| ≤ Δ := fun u v h => by
    rwa [show (u - 1 / 2) - (v - 1 / 2) = u - v by ring]
  have d2 : ∀ u v : ℝ, |v - u| ≤ Δ → |(u - 1 / 2) - (v - 1 / 2)| ≤ Δ := fun u v h => by
    rwa [show (u - 1 / 2) - (v - 1 / 2) = -(v - u) by ring, abs_neg]
  have hA : |A - 1 / 2| ≤ Δ := avg_close wa wb.le wc.le hz (d1 _ _ hab) (d2 _ _ hca)
  have hB : |B - 1 / 2| ≤ Δ := avg_close wb wa.le wc.le (by linarith) (d2 _ _ hab) (d1 _ _ hbc)
  have hC : |C - 1 / 2| ≤ Δ := avg_close wc wa.le wb.le (by linarith) (d1 _ _ hca) (d2 _ _ hbc)
  rw [ga_eq, gb_eq, gc_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos pa, abs_of_pos pb, abs_of_pos pc, abs_two]
  have q1 : 1 - qa ≤ 1 := by linarith
  have q2 : 1 - qb ≤ 1 := by linarith
  have q3 : 1 - qc ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [abs_nonneg (A - 1 / 2), abs_nonneg (B - 1 / 2),
    abs_nonneg (C - 1 / 2)]

/-! ### The order of the pivot lottery (Proposition 3) -/

/-- The pivot weights are ordered as the probabilities of the ties with the third candidate:
if `P(b ties c) ≤ P(a ties c)` then `q_b ≤ q_a`. -/
theorem pivot_order {k qa qb qc : ℝ} (hk : 0 < k) (hc : 0 < qc)
    (h : k * qb * qc ≤ k * qc * qa) : qb ≤ qa := by
  have : 0 < k * qc := mul_pos hk hc
  nlinarith

/-- **Proposition 3**: let the tallies of `a` and `b` carry noise of the same shape, with density
`f` and distribution function `F > 0` whose reverse hazard `f / F` does not increase, and let `g ≥ 0`
be the density of the third candidate `c`. If `T_b ≤ T_a`, then `a` ties `c` on top at least as
often as `b` does: `∫ g f_b F_a ≤ ∫ g f_a F_b`, with `f_x (t) = f (t − T_x)`. -/
theorem tie_order {f F g : ℝ → ℝ} (hF : ∀ t, 0 < F t) (hr : Antitone fun t => f t / F t)
    (hg : ∀ t, 0 ≤ g t) {Ta Tb : ℝ} (hab : Tb ≤ Ta)
    (i1 : MeasureTheory.Integrable fun t => g t * f (t - Tb) * F (t - Ta))
    (i2 : MeasureTheory.Integrable fun t => g t * f (t - Ta) * F (t - Tb)) :
    ∫ t, g t * f (t - Tb) * F (t - Ta) ≤ ∫ t, g t * f (t - Ta) * F (t - Tb) := by
  refine MeasureTheory.integral_mono i1 i2 fun t => ?_
  have h1 := hF (t - Ta)
  have h2 := hF (t - Tb)
  have hle : f (t - Tb) / F (t - Tb) ≤ f (t - Ta) / F (t - Ta) := hr (by linarith)
  rw [div_le_div_iff₀ h2 h1] at hle
  have := mul_le_mul_of_nonneg_left hle (hg t)
  simp only at this ⊢
  nlinarith [this]

/-- The beliefs of the model as independent noise: if the variance of each difference of tallies
is the share of ballots that separate the two, `β_x + β_y`, less the square of the difference, then
it is `σ_x + σ_y` with `σ_x = β_x − (T_x − T_y)(T_x − T_z)`. -/
theorem variance_split (bx by' bz Tx Ty Tz : ℝ) :
    (bx + by' - (Tx - Ty) ^ 2 = (bx - (Tx - Ty) * (Tx - Tz)) + (by' - (Ty - Tx) * (Ty - Tz))) ∧
    (by' + bz - (Ty - Tz) ^ 2 = (by' - (Ty - Tx) * (Ty - Tz)) + (bz - (Tz - Tx) * (Tz - Ty))) ∧
    (bz + bx - (Tz - Tx) ^ 2 = (bz - (Tz - Tx) * (Tz - Ty)) + (bx - (Tx - Ty) * (Tx - Tz))) := by
  refine ⟨by ring, by ring, by ring⟩

/-- The ballots that approve exactly one of `x` and `y` are those that separate `x` from the other
two, or `y` from the other two (shares of the ballots `{x}`, `{y}`, `{y,z}`, `{x,z}`). -/
theorem separate (sx sy syz sxz : ℝ) :
    sx + sy + sxz + syz = (sx + syz) + (sy + sxz) := by ring

end PivotLottery
