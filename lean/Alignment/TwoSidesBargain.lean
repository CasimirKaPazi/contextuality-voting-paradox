module

public import Mathlib

@[expose] public section

/-!
# Two sides with any payoffs, bargaining from the random ballot

*When the Refusal of Takeover Is Forced* (`notes/alignment/refusing-takeover.md`, Section 5),
Proposition 10. Two sides, the larger with share `p` of the voters, each acting as one, and any
finite set of outcomes. Utilities are scaled so that each side has 1 at its own favourite and 0
at the other's, so the random ballot is worth p to the larger side and 1 − p to the smaller.

* `sum_le_one`, `no_gain`: **(1)** if no outcome has values adding up to more than 1, no lottery
  is better than the random ballot for both sides; `gain`: if one has, then for every share
  strictly between 0 and 1 a lottery on it and the two favourites is better for both.
* `favourite_le`: **(2)** a lottery that leaves the smaller side at least 1 − p gives the larger
  side's favourite at most the weight p. `no_bound`: with the three outcomes (1, 0), (0, 1) and
  (e, v), every lottery acceptable to the larger side gives its favourite at least
  (p − e)/(1 − e).
* `nash_tangent`: at a point of a convex set of pairs of gains that maximises
  p·log(first gain) + (1 − p)·log(second gain), every point of the set with gains that are not
  negative lies below the tangent line. `nash_share_L`, `nash_share_S`: **(3)** so the first
  gain there is at least p times any first gain in the set, and the second at least 1 − p times
  any second gain. `ks_half`: the midpoint of the two sides' best points gives each at least
  half its largest gain.
* `segment_nash`: when the set lies below the line through (m, 0) and (0, m'), the largest value
  of the weighted logarithm is at (p·m, (1 − p)·m').

Existence and uniqueness of the maximiser are not formalised; `nash_tangent` takes a maximiser
as given.
-/

namespace TwoSidesBargain

open Finset

variable {ι : Type*} [Fintype ι]

/-- If no outcome has values adding up to more than 1, no lottery has. -/
theorem sum_le_one {u v w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ i, u i + v i ≤ 1) : ∑ i, w i * u i + ∑ i, w i * v i ≤ 1 := by
  rw [← sum_add_distrib, ← hs]
  refine sum_le_sum fun i _ => ?_
  nlinarith [hw i, h i]

/-- **(1)** Then no lottery is better than the random ballot for both sides. -/
theorem no_gain {u v w : ι → ℝ} {p : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ i, u i + v i ≤ 1) : ¬ (p < ∑ i, w i * u i ∧ 1 - p < ∑ i, w i * v i) := by
  rintro ⟨h1, h2⟩
  linarith [sum_le_one hw hs h]

/-- **(1)** An outcome with values (cx, cy), neither above 1, adding up to more than 1: for
every share strictly between 0 and 1, a lottery with weight α on the larger side's favourite, β
on the smaller side's and t on that outcome is better than the random ballot for both. -/
theorem gain {p cx cy : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : cx ≤ 1) (hy : cy ≤ 1)
    (hc : 1 < cx + cy) :
    ∃ α β t : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ t ∧ α + β + t = 1 ∧
      p < α + t * cx ∧ 1 - p < β + t * cy := by
  rcases le_total p (1 - p) with h | h
  · refine ⟨p - p * ((cx - cy + 1) / 2), 1 - p - p * ((cy - cx + 1) / 2), p, ?_, ?_, hp0.le,
      by ring, ?_, ?_⟩ <;> nlinarith
  · refine ⟨p - (1 - p) * ((cx - cy + 1) / 2), 1 - p - (1 - p) * ((cy - cx + 1) / 2), 1 - p,
      ?_, ?_, by linarith, by ring, ?_, ?_⟩ <;> nlinarith

/-- **(2)** A lottery that leaves the smaller side at least its ballot value 1 − p gives the
larger side's favourite `a` at most the weight p. -/
theorem favourite_le {v w : ι → ℝ} {p : ℝ} {a : ι} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ha : v a = 0) (hv : ∀ i, v i ≤ 1) (hacc : 1 - p ≤ ∑ i, w i * v i) : w a ≤ p := by
  classical
  have h1 : ∑ i, w i * v i ≤ ∑ i, (w i - if i = a then w a else 0) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp only [hi, ite_false, sub_zero]; nlinarith [hw i, hv i]
  rw [sum_sub_distrib, hs] at h1
  simp at h1
  linarith

/-- **(2)** No bound below p holds for all games: with outcomes worth (1, 0), (0, 1) and (e, v)
to the two sides, a lottery with weights q, s, r that leaves the larger side at least p gives
its favourite at least (p − e)/(1 − e). -/
theorem no_bound {p e q r s : ℝ} (he : e < 1) (hs : 0 ≤ s)
    (hsum : q + s + r = 1) (hacc : p ≤ q + r * e) (he0 : 0 ≤ e) : (p - e) / (1 - e) ≤ q := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- At a maximiser of the weighted logarithm of the gains over a convex set, every point of the
set with gains that are not negative lies below the tangent line. -/
theorem nash_tangent {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : ℝ × ℝ} (hg : g ∈ A) (hg1 : 0 < g.1) (hg2 : 0 < g.2)
    (hmax : ∀ z ∈ A, 0 < z.1 → 0 < z.2 →
      p * Real.log z.1 + (1 - p) * Real.log z.2 ≤ p * Real.log g.1 + (1 - p) * Real.log g.2)
    {z : ℝ × ℝ} (hz : z ∈ A) (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    p * (z.1 / g.1) + (1 - p) * (z.2 / g.2) ≤ 1 := by
  set α := z.1 / g.1 - 1 with hα
  set β := z.2 / g.2 - 1 with hβ
  have hα1 : -1 ≤ α := by rw [hα]; linarith [div_nonneg hz1 hg1.le]
  have hβ1 : -1 ≤ β := by rw [hβ]; linarith [div_nonneg hz2 hg2.le]
  by_contra hcon
  have hc : 0 < p * α + (1 - p) * β := by rw [hα, hβ]; push Not at hcon; linarith
  set c := p * α + (1 - p) * β with hcdef
  set K := p * α ^ 2 + (1 - p) * β ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; nlinarith [sq_nonneg α, sq_nonneg β]
  have hden : 0 < 4 * K + 4 * c + 2 := by linarith
  set t := c / (4 * K + 4 * c + 2) with ht
  have ht0 : 0 < t := div_pos hc hden
  have ht4 : t ≤ 1 / 4 := by rw [ht, div_le_iff₀ hden]; linarith
  have key : ∀ s : ℝ, -1 ≤ s → t * s - 2 * t ^ 2 * s ^ 2 ≤ Real.log (1 + t * s) := by
    intro s hs
    have hpos : 0 < 1 + t * s := by nlinarith
    have h := Real.one_sub_inv_le_log_of_pos hpos
    refine le_trans ?_ h
    rw [← sub_nonneg]
    have : 1 - (1 + t * s)⁻¹ - (t * s - 2 * t ^ 2 * s ^ 2)
        = (t * s) ^ 2 * (1 + 2 * (t * s)) / (1 + t * s) := by
      field_simp; ring
    rw [this]
    apply div_nonneg _ hpos.le
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  -- the point of the segment from g to z at t
  have hw : (1 - t) • g + t • z ∈ A :=
    hA hg hz (by linarith) ht0.le (by ring)
  have e1 : ((1 - t) • g + t • z).1 = g.1 * (1 + t * α) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hα]; field_simp; ring
  have e2 : ((1 - t) • g + t • z).2 = g.2 * (1 + t * β) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hβ]; field_simp; ring
  have p1 : 0 < 1 + t * α := by nlinarith
  have p2 : 0 < 1 + t * β := by nlinarith
  have h := hmax _ hw (by rw [e1]; positivity) (by rw [e2]; positivity)
  rw [e1, e2, Real.log_mul hg1.ne' p1.ne', Real.log_mul hg2.ne' p2.ne'] at h
  have h' : p * Real.log (1 + t * α) + (1 - p) * Real.log (1 + t * β) ≤ 0 := by linarith
  have k1 := mul_le_mul_of_nonneg_left (key α hα1) hp0
  have k2 := mul_le_mul_of_nonneg_left (key β hβ1) (by linarith : (0:ℝ) ≤ 1 - p)
  have h3 : t * c - 2 * t ^ 2 * K ≤ 0 := by rw [hcdef, hK]; linarith
  have h4 : c ≤ 2 * t * K := by
    have : t * (c - 2 * t * K) ≤ 0 := by linarith [h3]
    by_contra h5
    push Not at h5
    nlinarith
  have h5 : 2 * t * K < c := by
    rw [ht, show 2 * (c / (4 * K + 4 * c + 2)) * K = 2 * c * K / (4 * K + 4 * c + 2) by ring,
      div_lt_iff₀ hden]
    nlinarith
  linarith

/-- **(3)** The first gain at the Nash solution with weights p and 1 − p is at least p times
any first gain in the set. -/
theorem nash_share_L {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : ℝ × ℝ} (hg : g ∈ A) (hg1 : 0 < g.1) (hg2 : 0 < g.2)
    (hmax : ∀ z ∈ A, 0 < z.1 → 0 < z.2 →
      p * Real.log z.1 + (1 - p) * Real.log z.2 ≤ p * Real.log g.1 + (1 - p) * Real.log g.2)
    {z : ℝ × ℝ} (hz : z ∈ A) (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) : p * z.1 ≤ g.1 := by
  have h := nash_tangent hA hp0 hp1 hg hg1 hg2 hmax hz hz1 hz2
  have h2 : 0 ≤ (1 - p) * (z.2 / g.2) := mul_nonneg (by linarith) (div_nonneg hz2 hg2.le)
  have h3 : p * (z.1 / g.1) ≤ 1 := by linarith
  rwa [← mul_div_assoc, div_le_one hg1] at h3

/-- **(3)** The second gain is at least 1 − p times any second gain in the set. -/
theorem nash_share_S {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : ℝ × ℝ} (hg : g ∈ A) (hg1 : 0 < g.1) (hg2 : 0 < g.2)
    (hmax : ∀ z ∈ A, 0 < z.1 → 0 < z.2 →
      p * Real.log z.1 + (1 - p) * Real.log z.2 ≤ p * Real.log g.1 + (1 - p) * Real.log g.2)
    {z : ℝ × ℝ} (hz : z ∈ A) (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) : (1 - p) * z.2 ≤ g.2 := by
  have h := nash_tangent hA hp0 hp1 hg hg1 hg2 hmax hz hz1 hz2
  have h2 : 0 ≤ p * (z.1 / g.1) := mul_nonneg hp0 (div_nonneg hz1 hg1.le)
  have h3 : (1 - p) * (z.2 / g.2) ≤ 1 := by linarith
  rwa [← mul_div_assoc, div_le_one hg2] at h3

/-- **(3)** Kalai and Smorodinsky: the midpoint of the two sides' best points is in the set and
gives each side at least half its largest gain. -/
theorem ks_half {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) {zL zS : ℝ × ℝ} (hL : zL ∈ A)
    (hS : zS ∈ A) (hL2 : 0 ≤ zL.2) (hS1 : 0 ≤ zS.1) :
    ∃ z ∈ A, zL.1 / 2 ≤ z.1 ∧ zS.2 / 2 ≤ z.2 := by
  refine ⟨(1 / 2 : ℝ) • zL + (1 / 2 : ℝ) • zS, hA hL hS (by norm_num) (by norm_num)
    (by norm_num), ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith

/-- When the gains lie below the line through (m, 0) and (0, m'), the weighted logarithm is
largest at (p·m, (1 − p)·m'): each side receives its own share of its largest gain. -/
theorem segment_nash {p m m' x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m) (hm' : 0 < m')
    (hx : 0 < x) (hy : 0 < y) (hline : x / m + y / m' ≤ 1) :
    p * Real.log x + (1 - p) * Real.log y ≤
      p * Real.log (p * m) + (1 - p) * Real.log ((1 - p) * m') := by
  have x0 : 0 < p * m := mul_pos hp0 hm
  have y0 : 0 < (1 - p) * m' := mul_pos (by linarith) hm'
  have e1 := Real.log_le_sub_one_of_pos (div_pos hx x0)
  have e2 := Real.log_le_sub_one_of_pos (div_pos hy y0)
  rw [Real.log_div hx.ne' x0.ne'] at e1
  rw [Real.log_div hy.ne' y0.ne'] at e2
  have k1 := mul_le_mul_of_nonneg_left e1 hp0.le
  have k2 := mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ 1 - p)
  have e3 : p * (x / (p * m) - 1) + (1 - p) * (y / ((1 - p) * m') - 1) = x / m + y / m' - 1 := by
    have : (1 - p) ≠ 0 := by linarith
    field_simp; ring
  linarith

end TwoSidesBargain
