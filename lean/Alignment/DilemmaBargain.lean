module

public import Mathlib

@[expose] public section

/-!
# Bargaining over the dilemma put to a vote

*When the Refusal of Takeover Is Forced* (`notes/alignment/refusing-takeover.md`, Section 5),
Proposition 9. The setting is that of Proposition 8 (`DilemmaVote.lean`): two sides, the larger
with share `p` of the voters, cooperate or defect, and the four outcomes are put to a vote. The
members bargain over lotteries with the random ballot as the point of disagreement.

The payoffs are normalised to S = 0, T = 1, R = b, with 1/2 < b < 1 and P < b (the proofs do
not use P > S); every
dilemma is brought to this form by u ↦ (u − S)/(T − S), applied to both sides alike, under which
both solutions below are unchanged; b = (R − S)/(T − S) is the threshold of Proposition 8 (3).
The larger side values a lottery `r` at `xv b P r`, the smaller at `yv b P r`; the random
ballot gives them p and 1 − p. `mix q` is mutual cooperation with weight 1 − q and the larger
side's defection with weight q.

* `frontier_A`, `frontier_B`: every lottery lies below the two lines through mutual cooperation
  and one side's defection.
* `nash_defect`, `nash_coop`: **(1)** the Nash solution with each member counted, the largest
  p·log(gain of the larger side) + (1 − p)·log(gain of the smaller side), is `mix (qN b p)` when
  `qN b p > 0`, and mutual cooperation for certain when `qN b p ≤ 0` (and p < b).
* `ideal_L`, `ideal_S_le`, `ideal_S_ge`: the largest gain over the random ballot that an
  acceptable lottery gives each side, with lotteries that attain it.
* `ks_above`, `ks_below`: **(2)** the Kalai–Smorodinsky solution: `mix (qKS b p)` gives both
  sides the same fraction of their largest gain, and no acceptable lottery gives both a larger
  one.
* `qN_at_threshold`, `qN_above`, `qKS_lt`, `qN_le`: **(3)** at p = b the Nash solution is the
  mixture with weight 2p − 1 on defection; above b it gives more; the Kalai–Smorodinsky solution
  gives less for every p > 1/2; and over all dilemmas the Nash weight on defection is at most
  p − 2(1 − p)√(p(1 − p)).
-/

namespace DilemmaBargain

/-- The four outcomes: mutual cooperation, the larger side's defection, the smaller side's,
mutual defection. -/
inductive Out | cc | dc | cd | dd
  deriving DecidableEq

open Out

/-- A lottery over the four outcomes. -/
def Lot (r : Out → ℝ) : Prop :=
  0 ≤ r cc ∧ 0 ≤ r dc ∧ 0 ≤ r cd ∧ 0 ≤ r dd ∧ r cc + r dc + r cd + r dd = 1

/-- The larger side's value, with S = 0, T = 1, R = b. -/
def xv (b P : ℝ) (r : Out → ℝ) : ℝ := r cc * b + r dc + r dd * P
/-- The smaller side's value. -/
def yv (b P : ℝ) (r : Out → ℝ) : ℝ := r cc * b + r cd + r dd * P

/-- Mutual cooperation with weight 1 − q, the larger side's defection with weight q. -/
def mix (q : ℝ) : Out → ℝ
  | cc => 1 - q | dc => q | cd => 0 | dd => 0

/-- Mutual cooperation with weight 1 − s, the smaller side's defection with weight s. -/
def mixS (s : ℝ) : Out → ℝ
  | cc => 1 - s | dc => 0 | cd => s | dd => 0

/-- Acceptable: a lottery at least as good for both sides as the random ballot. -/
def Acc (b P p : ℝ) (r : Out → ℝ) : Prop := Lot r ∧ p ≤ xv b P r ∧ 1 - p ≤ yv b P r

lemma mix_lot {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : Lot (mix q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [mix] <;> linarith

lemma mixS_lot {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Lot (mixS s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [mixS] <;> linarith

@[simp] lemma xv_mix (b P q : ℝ) : xv b P (mix q) = b + q * (1 - b) := by
  simp [xv, mix]; ring
@[simp] lemma yv_mix (b P q : ℝ) : yv b P (mix q) = b * (1 - q) := by
  simp [yv, mix]; ring
@[simp] lemma xv_mixS (b P s : ℝ) : xv b P (mixS s) = b * (1 - s) := by
  simp [xv, mixS]; ring
@[simp] lemma yv_mixS (b P s : ℝ) : yv b P (mixS s) = b + s * (1 - b) := by
  simp [yv, mixS]; ring

variable {b P p : ℝ}

/-- Every lottery lies below the line through mutual cooperation (b, b) and the larger side's
defection (1, 0). -/
theorem frontier_A (hb : 1 / 2 < b) (hPb : P < b)
    {r : Out → ℝ} (hr : Lot r) : b * xv b P r + (1 - b) * yv b P r ≤ b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  simp only [xv, yv]
  nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ 2 * b - 1), mul_nonneg h4 (by linarith : (0:ℝ) ≤ b - P)]

/-- And below the line through (b, b) and the smaller side's defection (0, 1). -/
theorem frontier_B (hb : 1 / 2 < b) (hPb : P < b)
    {r : Out → ℝ} (hr : Lot r) : (1 - b) * xv b P r + b * yv b P r ≤ b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  simp only [xv, yv]
  nlinarith [mul_nonneg h2 (by linarith : (0:ℝ) ≤ 2 * b - 1), mul_nonneg h4 (by linarith : (0:ℝ) ≤ b - P)]

/-! ## The Nash solution with every member counted -/

/-- The Nash objective: the logarithm of the product of the members' gains over the random
ballot, the larger side's members making up the share p. -/
noncomputable def nash (b P p : ℝ) (r : Out → ℝ) : ℝ :=
  p * Real.log (xv b P r - p) + (1 - p) * Real.log (yv b P r - (1 - p))

/-- The weight on the larger side's defection at the Nash solution, before it is cut off at
zero: 2p − 1 − (1 − p)(2b − 1)(b − p)/(b(1 − b)). -/
noncomputable def qN (b p : ℝ) : ℝ := 2 * p - 1 - (1 - p) * (2 * b - 1) * (b - p) / (b * (1 - b))

/-- The tangent bound for the weighted logarithm. -/
lemma log_tangent {x y x0 y0 : ℝ} (hx : 0 < x) (hy : 0 < y) (hx0 : 0 < x0) (hy0 : 0 < y0)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * Real.log x + (1 - p) * Real.log y ≤
      p * Real.log x0 + (1 - p) * Real.log y0 + (p * (x / x0 - 1) + (1 - p) * (y / y0 - 1)) := by
  have e1 := Real.log_le_sub_one_of_pos (div_pos hx hx0)
  have e2 := Real.log_le_sub_one_of_pos (div_pos hy hy0)
  rw [Real.log_div hx.ne' hx0.ne'] at e1
  rw [Real.log_div hy.ne' hy0.ne'] at e2
  nlinarith [mul_le_mul_of_nonneg_left e1 hp0, mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ 1 - p)]

/-- **Proposition 9 (1)**, the larger side defects with some probability: when `qN b p > 0`,
the mixture with weight `qN b p` on the larger side's defection gives both sides a positive gain
and maximises the Nash objective among all lotteries that do. -/
theorem nash_defect (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b)
    (hp : 1 / 2 ≤ p) (hp1 : p < 1) (hq : 0 < qN b p) :
    Lot (mix (qN b p)) ∧ p < xv b P (mix (qN b p)) ∧ 1 - p < yv b P (mix (qN b p)) ∧
      ∀ r, Lot r → p < xv b P r → 1 - p < yv b P r → nash b P p r ≤ nash b P p (mix (qN b p)) := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1 - b := by linarith
  have hbb : 0 < b * (1 - b) := mul_pos hb0 hb'
  set q := qN b p with hqdef
  -- the gains at the mixture, written through t₀ = (p − b)/(1 − b) and t₁ = (p + b − 1)/b
  have hgap : 0 < (1 - p) * (2 * b - 1) := mul_pos (by linarith) (by linarith)
  have gL : b + q * (1 - b) - p = p * (1 - p) * (2 * b - 1) / b := by
    rw [hqdef, qN]; field_simp; ring
  have gS : b * (1 - q) - (1 - p) = (1 - p) * (1 - p) * (2 * b - 1) / (1 - b) := by
    rw [hqdef, qN]; field_simp; ring
  have gLpos : 0 < b + q * (1 - b) - p := by
    rw [gL]; apply div_pos _ hb0; nlinarith
  have gSpos : 0 < b * (1 - q) - (1 - p) := by
    rw [gS]; apply div_pos _ hb'; nlinarith
  have hq1 : q ≤ 1 := by nlinarith
  refine ⟨mix_lot hq.le hq1, by simp; linarith, by simp; linarith, ?_⟩
  intro r hr hxr hyr
  have hfa := frontier_A hb hPb hr
  unfold nash
  simp only [xv_mix, yv_mix]
  refine (log_tangent (by linarith) (by linarith) gLpos gSpos (by linarith) hp1.le).trans ?_
  suffices h : p * ((xv b P r - p) / (b + q * (1 - b) - p) - 1) +
      (1 - p) * ((yv b P r - (1 - p)) / (b * (1 - q) - (1 - p)) - 1) ≤ 0 by linarith
  rw [gL, gS]
  have hpp : 0 < p * (1 - p) * (2 * b - 1) := by nlinarith
  have hpp' : 0 < (1 - p) * (1 - p) * (2 * b - 1) := by nlinarith
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  have h2b' : 2 * b - 1 ≠ 0 := by linarith
  have h1p' : 1 - p ≠ 0 := by linarith
  have hp0' : p ≠ 0 := by linarith
  have key : p * ((xv b P r - p) * b / (p * (1 - p) * (2 * b - 1)) - 1) +
      (1 - p) * ((yv b P r - (1 - p)) * (1 - b) / ((1 - p) * (1 - p) * (2 * b - 1)) - 1) =
      (b * xv b P r + (1 - b) * yv b P r - b) / ((1 - p) * (2 * b - 1)) := by
    generalize xv b P r = X
    generalize yv b P r = Y
    generalize hc : 2 * b - 1 = c at h2b' ⊢
    obtain rfl : b = (c + 1) / 2 := by linarith
    field_simp; ring
  rw [key]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hgap.le

/-- **Proposition 9 (1)**, cooperation for certain: when `qN b p ≤ 0` and p < b, mutual
cooperation gives both sides a positive gain and maximises the Nash objective. -/
theorem nash_coop (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b)
    (hp : 1 / 2 ≤ p) (hpb : p < b) (hq : qN b p ≤ 0) :
    p < xv b P (mix 0) ∧ 1 - p < yv b P (mix 0) ∧
      ∀ r, Lot r → p < xv b P r → 1 - p < yv b P r → nash b P p r ≤ nash b P p (mix 0) := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1 - b := by linarith
  have hbb : 0 < b * (1 - b) := mul_pos hb0 hb'
  have cL : 0 < b - p := by linarith
  have cS : 0 < b + p - 1 := by linarith
  -- the condition qN ≤ 0 is b(1 − p)(b − p) ≥ (1 − b)p(b + p − 1)
  have hf : (1 - b) * p * (b + p - 1) ≤ b * (1 - p) * (b - p) := by
    have : qN b p * (b * (1 - b)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq hbb.le
    rw [qN, sub_mul, div_mul_cancel₀ _ hbb.ne'] at this
    nlinarith
  refine ⟨by simp; linarith, by simp; linarith, ?_⟩
  intro r hr hxr hyr
  have hfa := frontier_A hb hPb hr
  have hfb := frontier_B hb hPb hr
  unfold nash
  simp only [xv_mix, yv_mix, zero_mul, add_zero, sub_zero, mul_one]
  have cS' : 0 < b - (1 - p) := by linarith
  refine (log_tangent (by linarith) (by linarith) cL cS' (by linarith) (by linarith)).trans ?_
  suffices h : p * ((xv b P r - p) / (b - p) - 1) +
      (1 - p) * ((yv b P r - (1 - p)) / (b - (1 - p)) - 1) ≤ 0 by linarith
  have cS' : 0 < b - (1 - p) := by linarith
  have key : p * ((xv b P r - p) / (b - p) - 1) +
      (1 - p) * ((yv b P r - (1 - p)) / (b - (1 - p)) - 1) =
      (p * (b + p - 1) * (xv b P r - b) + (1 - p) * (b - p) * (yv b P r - b)) /
        ((b - p) * (b - (1 - p))) := by
    field_simp; ring
  rw [key]
  apply div_nonpos_of_nonpos_of_nonneg _ (mul_pos cL cS').le
  -- the gradient lies in the cone of the two normals
  set A := p * (b + p - 1)
  set B := (1 - p) * (b - p)
  have hA : (1 - b) * B ≤ b * A := by
    have : (1 - p) * (b - p) ≤ p * (b + p - 1) := by nlinarith
    nlinarith
  have hB : (1 - b) * A ≤ b * B := by nlinarith
  have h2b : 0 < 2 * b - 1 := by linarith
  have e : (2 * b - 1) * (A * (xv b P r - b) + B * (yv b P r - b)) =
      (b * A - (1 - b) * B) * (b * xv b P r + (1 - b) * yv b P r - b) +
      (b * B - (1 - b) * A) * ((1 - b) * xv b P r + b * yv b P r - b) := by ring
  have : (2 * b - 1) * (A * (xv b P r - b) + B * (yv b P r - b)) ≤ 0 := by
    rw [e]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b * A - (1 - b) * B)
        (by linarith : (0:ℝ) ≤ b - (b * xv b P r + (1 - b) * yv b P r)),
      mul_nonneg (by linarith : (0:ℝ) ≤ b * B - (1 - b) * A)
        (by linarith : (0:ℝ) ≤ b - ((1 - b) * xv b P r + b * yv b P r))]
  nlinarith

/-! ## The largest gains, and the Kalai–Smorodinsky solution -/

/-- The larger side's largest gain over the random ballot among acceptable lotteries is
1 − (1 − b)(1 − p)/b − p, attained by `mix ((p + b − 1)/b)`. -/
theorem ideal_L (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b) (hp : 1 / 2 ≤ p)
    (hp1 : p < 1) :
    (∀ r, Acc b P p r → xv b P r - p ≤ 1 - (1 - b) * (1 - p) / b - p) ∧
      Acc b P p (mix ((p + b - 1) / b)) ∧
      xv b P (mix ((p + b - 1) / b)) - p = 1 - (1 - b) * (1 - p) / b - p := by
  have hb0 : 0 < b := by linarith
  refine ⟨fun r ⟨hr, _, hy⟩ => ?_, ⟨mix_lot ?_ ?_, ?_, ?_⟩, ?_⟩
  · have := frontier_A hb hPb hr
    have : b * xv b P r ≤ b * (1 - (1 - b) * (1 - p) / b) := by
      rw [mul_sub, mul_div_cancel₀ _ hb0.ne']; nlinarith
    have := le_of_mul_le_mul_left this hb0
    linarith
  · exact div_nonneg (by linarith) hb0.le
  · rw [div_le_one hb0]; linarith
  · rw [xv_mix]
    have e : b + (p + b - 1) / b * (1 - b) - p = (1 - p) * (2 * b - 1) / b := by
      field_simp; ring
    have : 0 ≤ (1 - p) * (2 * b - 1) / b := div_nonneg (by nlinarith) hb0.le
    linarith
  · rw [yv_mix]
    have e : b * (1 - (p + b - 1) / b) = 1 - p := by field_simp; ring
    linarith
  · rw [xv_mix]; field_simp; ring

/-- Below the threshold (p ≤ b) the smaller side's largest gain is
(b − (1 − b)p)/b − (1 − p), attained by mixing cooperation with its own defection. -/
theorem ideal_S_le (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b) (hp : 1 / 2 ≤ p)
    (hpb : p ≤ b) :
    (∀ r, Acc b P p r → yv b P r - (1 - p) ≤ (b - (1 - b) * p) / b - (1 - p)) ∧
      Acc b P p (mixS (1 - p / b)) ∧
      yv b P (mixS (1 - p / b)) - (1 - p) = (b - (1 - b) * p) / b - (1 - p) := by
  have hb0 : 0 < b := by linarith
  refine ⟨fun r ⟨hr, hx, _⟩ => ?_, ⟨mixS_lot ?_ ?_, ?_, ?_⟩, ?_⟩
  · have := frontier_B hb hPb hr
    rw [le_sub_iff_add_le, le_div_iff₀ hb0]; nlinarith
  · rw [sub_nonneg, div_le_one hb0]; exact hpb
  · have : 0 ≤ p / b := div_nonneg (by linarith) hb0.le
    linarith
  · rw [xv_mixS]
    have e : b * (1 - (1 - p / b)) = p := by field_simp; ring
    linarith
  · rw [yv_mixS]
    have e : b + (1 - p / b) * (1 - b) - (1 - p) = p * (2 * b - 1) / b := by
      field_simp; ring
    have : 0 ≤ p * (2 * b - 1) / b := div_nonneg (by nlinarith) hb0.le
    linarith
  · rw [yv_mixS]; field_simp; ring

/-- Above the threshold (p ≥ b) the smaller side's largest gain is b(1 − p)/(1 − b) − (1 − p),
attained by `mix ((p − b)/(1 − b))`. -/
theorem ideal_S_ge (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b) (hpb : b ≤ p)
    (hp1 : p < 1) :
    (∀ r, Acc b P p r → yv b P r - (1 - p) ≤ b * (1 - p) / (1 - b) - (1 - p)) ∧
      Acc b P p (mix ((p - b) / (1 - b))) ∧
      yv b P (mix ((p - b) / (1 - b))) - (1 - p) = b * (1 - p) / (1 - b) - (1 - p) := by
  have hb' : 0 < 1 - b := by linarith
  refine ⟨fun r ⟨hr, hx, _⟩ => ?_, ⟨mix_lot ?_ ?_, ?_, ?_⟩, ?_⟩
  · have := frontier_A hb hPb hr
    rw [sub_le_sub_iff_right, le_div_iff₀ hb']; nlinarith
  · exact div_nonneg (by linarith) hb'.le
  · rw [div_le_one hb']; linarith
  · rw [xv_mix]
    have e : b + (p - b) / (1 - b) * (1 - b) = p := by field_simp; ring
    linarith
  · rw [yv_mix]
    have e : b * (1 - (p - b) / (1 - b)) - (1 - p) = (1 - p) * (2 * b - 1) / (1 - b) := by
      field_simp; ring
    have : 0 ≤ (1 - p) * (2 * b - 1) / (1 - b) := div_nonneg (by nlinarith) hb'.le
    linarith
  · rw [yv_mix]; field_simp; ring

/-- The weight on the larger side's defection at the Kalai–Smorodinsky solution. -/
noncomputable def qKS (b p : ℝ) : ℝ :=
  if p ≤ b then (1 - b) * (2 * p - 1) / (2 * b * (1 - b) + (2 * b - 1) * (b - p))
  else ((p - b) / (1 - b) + (p + b - 1) / b) / 2

/-- **Proposition 9 (2)**, above the threshold: `mix (qKS b p)` is acceptable, gives each side
half its largest gain, and no acceptable lottery gives both sides more than half. -/
theorem ks_above (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b) (hpb : b < p)
    (hp1 : p < 1) :
    Acc b P p (mix (qKS b p)) ∧
      xv b P (mix (qKS b p)) - p = (1 - (1 - b) * (1 - p) / b - p) / 2 ∧
      yv b P (mix (qKS b p)) - (1 - p) = (b * (1 - p) / (1 - b) - (1 - p)) / 2 ∧
      ∀ r, Acc b P p r → ¬ ((1 - (1 - b) * (1 - p) / b - p) / 2 < xv b P r - p ∧
        (b * (1 - p) / (1 - b) - (1 - p)) / 2 < yv b P r - (1 - p)) := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1 - b := by linarith
  have hq : qKS b p = ((p - b) / (1 - b) + (p + b - 1) / b) / 2 := by
    simp [qKS, not_le.mpr hpb]
  have ex : xv b P (mix (qKS b p)) - p = (1 - (1 - b) * (1 - p) / b - p) / 2 := by
    rw [xv_mix, hq]; field_simp; ring
  have ey : yv b P (mix (qKS b p)) - (1 - p) = (b * (1 - p) / (1 - b) - (1 - p)) / 2 := by
    rw [yv_mix, hq]; field_simp; ring
  have gx : 0 ≤ (1 - (1 - b) * (1 - p) / b - p) := by
    rw [div_eq_mul_inv]
    have : (1 - b) * (1 - p) * b⁻¹ ≤ 1 - p := by
      rw [mul_assoc, mul_comm, mul_assoc]
      calc (1 - p) * (b⁻¹ * (1 - b)) ≤ (1 - p) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            rw [inv_mul_le_iff₀ hb0]; linarith
        _ = 1 - p := by ring
    nlinarith
  have gy : 0 ≤ (b * (1 - p) / (1 - b) - (1 - p)) := by
    rw [sub_nonneg, le_div_iff₀ hb']; nlinarith
  refine ⟨⟨?_, by linarith, by linarith⟩, ex, ey, ?_⟩
  · apply mix_lot
    · rw [hq]; apply div_nonneg _ (by norm_num)
      exact add_nonneg (div_nonneg (by linarith) hb'.le) (div_nonneg (by linarith) hb0.le)
    · have h1 : (p - b) / (1 - b) ≤ 1 := by rw [div_le_one hb']; linarith
      have h2 : (p + b - 1) / b ≤ 1 := by rw [div_le_one hb0]; linarith
      rw [hq]; linarith
  · rintro r ⟨hr, -, -⟩ ⟨h1, h2⟩
    have hfa := frontier_A hb hPb hr
    have hline : b * xv b P (mix (qKS b p)) + (1 - b) * yv b P (mix (qKS b p)) = b := by
      simp; ring
    nlinarith

/-- **Proposition 9 (2)**, below the threshold: `mix (qKS b p)` is acceptable and gives both
sides the same fraction ρ of their largest gains, and no acceptable lottery gives both more. -/
theorem ks_below (hb : 1 / 2 < b) (hb1 : b < 1) (hPb : P < b) (hp : 1 / 2 ≤ p)
    (hpb : p ≤ b) :
    ∃ ρ : ℝ, Acc b P p (mix (qKS b p)) ∧
      xv b P (mix (qKS b p)) - p = ρ * (1 - (1 - b) * (1 - p) / b - p) ∧
      yv b P (mix (qKS b p)) - (1 - p) = ρ * ((b - (1 - b) * p) / b - (1 - p)) ∧
      ∀ r, Acc b P p r → ¬ (ρ * (1 - (1 - b) * (1 - p) / b - p) < xv b P r - p ∧
        ρ * ((b - (1 - b) * p) / b - (1 - p)) < yv b P r - (1 - p)) := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1 - b := by linarith
  have h2b : 0 < 2 * b - 1 := by linarith
  set D := 2 * b * (1 - b) + (2 * b - 1) * (b - p) with hD
  have hDpos : 0 < D := by nlinarith
  have hq : qKS b p = (1 - b) * (2 * p - 1) / D := by simp [qKS, hpb, hD]
  -- the common fraction
  refine ⟨b * (1 - p) / D, ?_, ?_, ?_, ?_⟩
  · have hq0 : 0 ≤ qKS b p := by rw [hq]; apply div_nonneg _ hDpos.le; nlinarith
    have hq1 : qKS b p ≤ 1 := by rw [hq, div_le_one hDpos]; nlinarith
    refine ⟨mix_lot hq0 hq1, ?_, ?_⟩
    · simp; nlinarith
    · rw [yv_mix, hq]
      have h : b * ((1 - b) * (2 * p - 1)) ≤ (b + p - 1) * D := by
        rw [hD]
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ b - p)
            (by linarith : (0:ℝ) ≤ 2 * p - 1)) h2b.le,
          mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ b - p) hb'.le) h2b.le,
          mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * p - 1) hb'.le) h2b.le,
          mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ b - p) (by linarith : (0:ℝ) ≤ b - p))
            h2b.le]
      have h' : b * ((1 - b) * (2 * p - 1) / D) ≤ b + p - 1 := by
        rw [mul_div_assoc', div_le_iff₀ hDpos]; exact h
      nlinarith
  · rw [xv_mix, hq]; field_simp; rw [hD]; ring
  · rw [yv_mix, hq]; field_simp; rw [hD]; ring
  · rintro r ⟨hr, -, -⟩ ⟨h1, h2⟩
    have hfa := frontier_A hb hPb hr
    have e1 : b * (1 - p) / D * (1 - (1 - b) * (1 - p) / b - p) =
        xv b P (mix (qKS b p)) - p := by
      rw [xv_mix, hq]; field_simp; rw [hD]; ring
    have e2 : b * (1 - p) / D * ((b - (1 - b) * p) / b - (1 - p)) =
        yv b P (mix (qKS b p)) - (1 - p) := by
      rw [yv_mix, hq]; field_simp; rw [hD]; ring
    rw [e1] at h1; rw [e2] at h2
    have hline : b * xv b P (mix (qKS b p)) + (1 - b) * yv b P (mix (qKS b p)) = b := by
      simp; ring
    nlinarith

/-! ## Comparisons -/

/-- **Proposition 9 (3)**: at the threshold p = b the Nash weight on defection is 2p − 1, the
mixture of Proposition 8 (4). -/
theorem qN_at_threshold : qN b b = 2 * b - 1 := by
  simp [qN]

/-- Above the threshold the Nash solution gives the larger side's defection more weight than
2p − 1. -/
theorem qN_above (hb : 1 / 2 < b) (hpb : b < p) (hp1 : p < 1) :
    2 * p - 1 < qN b p := by
  have hbb : 0 < b * (1 - b) := mul_pos (by linarith) (by linarith)
  have : (1 - p) * (2 * b - 1) * (b - p) / (b * (1 - b)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith))
      (by linarith)) hbb
  unfold qN; linarith

/-- The Kalai–Smorodinsky weight on defection is positive and below 2p − 1 for every share
strictly between 1/2 and 1. -/
theorem qKS_lt (hb : 1 / 2 < b) (hb1 : b < 1) (hp : 1 / 2 < p) (hp1 : p < 1) :
    0 < qKS b p ∧ qKS b p < 2 * p - 1 := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1 - b := by linarith
  have h2b : 0 < 2 * b - 1 := by linarith
  unfold qKS
  split_ifs with h
  · have hDpos : 0 < 2 * b * (1 - b) + (2 * b - 1) * (b - p) := by nlinarith
    refine ⟨div_pos (by nlinarith) hDpos, ?_⟩
    rw [div_lt_iff₀ hDpos]
    nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * p - 1) h2b, mul_nonneg (mul_nonneg
      (by linarith : (0:ℝ) ≤ 2 * p - 1) h2b.le) (by linarith : (0:ℝ) ≤ b - p)]
  · push Not at h
    refine ⟨div_pos (add_pos_of_nonneg_of_pos (div_nonneg (by linarith) hb'.le)
      (div_pos (by linarith) hb0)) (by norm_num), ?_⟩
    have e : ((p - b) / (1 - b) + (p + b - 1) / b) / 2 =
        2 * p - 1 - (1 - p) * (2 * b - 1) ^ 2 / (2 * b * (1 - b)) := by
      field_simp; ring
    rw [e]
    have : 0 < (1 - p) * (2 * b - 1) ^ 2 / (2 * b * (1 - b)) :=
      div_pos (mul_pos (by linarith) (by positivity)) (by positivity)
    linarith

/-- The Nash weight before the cut-off, written as 1 − (1 − p)((1 − p)/(1 − b) + p/b). -/
lemma qN_alt (hb0 : b ≠ 0) (hb1 : 1 - b ≠ 0) :
    qN b p = 1 - (1 - p) * ((1 - p) / (1 - b) + p / b) := by
  unfold qN; field_simp; ring

/-- **Proposition 9 (3)**, the bound over all dilemmas: for every b the Nash weight on defection
is at most p − 2(1 − p)√(p(1 − p)), with equality at b = √p/(√p + √(1 − p)) (`qN_eq`). -/
theorem qN_le (hb : 1 / 2 < b) (hb1 : b < 1) (hp : 0 < p) (hp1 : p < 1) :
    qN b p ≤ p - 2 * (1 - p) * Real.sqrt (p * (1 - p)) := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1 - b := by linarith
  rw [qN_alt hb0.ne' hb'.ne', Real.sqrt_mul hp.le]
  set u := Real.sqrt p
  set v := Real.sqrt (1 - p)
  have hu : p = u ^ 2 := (Real.sq_sqrt hp.le).symm
  have hv : 1 - p = v ^ 2 := (Real.sq_sqrt (by linarith)).symm
  -- Cauchy–Schwarz in Engel form: v²/(1 − b) + u²/b ≥ (u + v)²
  have cs : (u + v) ^ 2 ≤ (1 - p) / (1 - b) + p / b := by
    have key : (1 - p) / (1 - b) + p / b - (u + v) ^ 2 =
        (v * b - u * (1 - b)) ^ 2 / (b * (1 - b)) := by
      rw [hv, hu]; field_simp; ring
    have : 0 ≤ (v * b - u * (1 - b)) ^ 2 / (b * (1 - b)) := by positivity
    linarith
  have huv : (u + v) ^ 2 = 1 + 2 * (u * v) := by nlinarith [hu, hv]
  have h1p : 0 ≤ 1 - p := by linarith
  have := mul_le_mul_of_nonneg_left cs h1p
  nlinarith

theorem qN_eq (hp : 0 < p) (hp1 : p < 1) :
    qN (Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))) p =
      p - 2 * (1 - p) * Real.sqrt (p * (1 - p)) := by
  have hu0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hv0 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hu : p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp.le).symm
  have hv : 1 - p = Real.sqrt (1 - p) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  rw [Real.sqrt_mul hp.le]
  set u := Real.sqrt p
  set v := Real.sqrt (1 - p)
  have hs : 0 < u + v := by linarith
  have hb' : 1 - u / (u + v) = v / (u + v) := by field_simp; ring
  rw [qN_alt (div_pos hu0 hs).ne' (by rw [hb']; exact (div_pos hv0 hs).ne'), hb']
  have e1 : (1 - p) / (v / (u + v)) = v * (u + v) := by rw [hv]; field_simp
  have e2 : p / (u / (u + v)) = u * (u + v) := by rw [hu]; field_simp
  rw [e1, e2]
  have huv : u ^ 2 + v ^ 2 = 1 := by linarith
  rw [hv]
  linear_combination (-(1 : ℝ) - v ^ 2) * huv - (1 : ℝ) * hu

end DilemmaBargain
