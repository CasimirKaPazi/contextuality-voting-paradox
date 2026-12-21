module

public import Mathlib

@[expose] public section

/-!
# A map inside the map

The statements of *A Map inside the Map* (`notes/loops/a-map-inside-the-map.md`). `F x` is what
comes about if the model is `x`, and a resting point is a model that is right about its own effect.

* `at_most_one`, `two_confirm` (Proposition 1): if no change of the model is confirmed in full, there
  is at most one resting point; between two resting points a change is confirmed in full.
* `cautious_contracts`, `cautious_reaches` (Proposition 2): if changes are confirmed to a degree
  `c < 1` and `F` is Lipschitz, there is exactly one resting point, and small steps towards `F x`
  reach it from every start. No bound below 1 on the Lipschitz constant is needed.
* `grounded_one`, `ground_moves` (Proposition 3): with a share `ε` from a ground there is at most one
  resting point if `(1 - ε) c < 1`, and it moves with the ground by at most the factor
  `ε / (1 - (1 - ε) c)`. `clip_three`: below that share there can be three.
* `not_rests`, `evidence_rests` (Proposition 4): on the line of log-odds with one point at infinity,
  "not" leaves 0 and infinity in place, and evidence only infinity.
* `conflict_any` (Proposition 5): when the evidence on both sides grows without bound, the
  difference can stay at any value.
* `not_rests_three`, `odds_kept`, `outside_weight`, `outside_grows`, `outside_none` (Proposition 6): with
  a third answer "neither of the two", equal evidence against both sides leaves their odds as they
  are and moves the weight to the third, unless that had none.

Not here: that a continuous map of a compact convex set has a resting point (Brouwer), and the
count of resting points on a line (*Where the Fixed Point Goes*, Proposition 12, in `Loops/Cuts.lean`).
-/

namespace MapInsideMap

open Filter Topology
open scoped RealInnerProductSpace NNReal

section count

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 1.** If no change of the model is confirmed in full, at most one model is right about
its own effect. -/
theorem at_most_one (F : E → E) (h : ∀ x y, x ≠ y → ⟪F x - F y, x - y⟫ < ‖x - y‖ ^ 2) {x y : E}
    (hx : F x = x) (hy : F y = y) : x = y := by
  by_contra hne
  have := h x y hne
  rw [hx, hy, real_inner_self_eq_norm_sq] at this
  exact lt_irrefl _ this

/-- Between two resting points the change is confirmed in full. -/
theorem two_confirm (F : E → E) {x y : E} (hx : F x = x) (hy : F y = y) :
    ⟪F x - F y, x - y⟫ = ‖x - y‖ ^ 2 := by
  rw [hx, hy, real_inner_self_eq_norm_sq]

/-- A step of size `d` from the model towards what it brings about. -/
def cautious (F : E → E) (d : ℝ) (x : E) : E := (1 - d) • x + d • F x

theorem cautious_rests (F : E → E) {d : ℝ} (hd : d ≠ 0) (x : E) : cautious F d x = x ↔ F x = x := by
  unfold cautious
  constructor
  · intro h
    have h1 : d • (F x - x) = 0 := by
      have : (1 - d) • x + d • F x - x = 0 := sub_eq_zero.2 h
      rw [← this]; module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hd)
  · intro h; rw [h]; module

/-- **Proposition 2**, the estimate. -/
theorem cautious_contracts (F : E → E) (c L d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h : ∀ x y, ⟪F x - F y, x - y⟫ ≤ c * ‖x - y‖ ^ 2) (hL : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (x y : E) : ‖cautious F d x - cautious F d y‖ ^ 2 ≤
      ((1 - d) ^ 2 + 2 * d * (1 - d) * c + d ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
  have e : cautious F d x - cautious F d y = (1 - d) • (x - y) + d • (F x - F y) := by
    unfold cautious; module
  rw [e, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h1 := mul_le_mul_of_nonneg_left (h x y) (mul_nonneg hd (sub_nonneg.2 hd1))
  have h2 : ‖F x - F y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hL x y) 2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
  nlinarith

/-- **Proposition 2.** Exactly one resting point, reached by small steps from every start. -/
theorem cautious_reaches [CompleteSpace E] (F : E → E) (c L d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : d * (1 - 2 * c + L ^ 2) < 2 * (1 - c))
    (h : ∀ x y, ⟪F x - F y, x - y⟫ ≤ c * ‖x - y‖ ^ 2) (hL : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∃ z, F z = z ∧ (∀ y, F y = y → y = z) ∧
      ∀ x, Tendsto (fun n => (cautious F d)^[n] x) atTop (𝓝 z) := by
  set q := (1 - d) ^ 2 + 2 * d * (1 - d) * c + d ^ 2 * L ^ 2 with hq
  have hq1 : q < 1 := by nlinarith
  have hK : Real.sqrt q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hq1
  have hlip : ContractingWith ⟨Real.sqrt q, Real.sqrt_nonneg q⟩ (cautious F d) := by
    refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ Real.sqrt q * ‖x - y‖
    have h1 := cautious_contracts F c L d hd.le hd1 h hL x y
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h2
  have : Nonempty E := ⟨0⟩
  refine ⟨hlip.fixedPoint, ?_, ?_, fun x => hlip.tendsto_iterate_fixedPoint x⟩
  · exact (cautious_rests F hd.ne' _).1 hlip.fixedPoint_isFixedPt
  · intro y hy
    exact hlip.fixedPoint_unique ((cautious_rests F hd.ne' y).2 hy)

/-- What comes about if a share `e` comes from the ground `g`. -/
def grounded (F : E → E) (e : ℝ) (g x : E) : E := e • g + (1 - e) • F x

/-- **Proposition 3**, how far the ground carries. -/
theorem ground_moves (F : E → E) (c e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hc : (1 - e) * c < 1)
    (h : ∀ x y, ⟪F x - F y, x - y⟫ ≤ c * ‖x - y‖ ^ 2) {g g' x y : E}
    (hx : grounded F e g x = x) (hy : grounded F e g' y = y) :
    ‖x - y‖ ≤ e / (1 - (1 - e) * c) * ‖g - g'‖ := by
  have hp : 0 < 1 - (1 - e) * c := by linarith
  have e1 : x - y = e • (g - g') + (1 - e) • (F x - F y) := by
    conv_lhs => rw [← hx, ← hy]
    unfold grounded; module
  have e2 : ‖x - y‖ ^ 2 = e * ⟪g - g', x - y⟫ + (1 - e) * ⟪F x - F y, x - y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [e1, ← e1, inner_sub_left, ← inner_sub_left]
    nth_rewrite 1 [e1]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (h x y) (sub_nonneg.2 he1)
  have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (g - g') (x - y)) he
  have h3 : (1 - (1 - e) * c) * ‖x - y‖ * ‖x - y‖ ≤ e * ‖g - g'‖ * ‖x - y‖ := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using mul_nonneg he (norm_nonneg _)
  · have := le_of_mul_le_mul_right h3 h0
    linarith

/-- **Proposition 3.** A share `e` with `(1 - e) c < 1` from a ground leaves at most one resting point. -/
theorem grounded_one (F : E → E) (c e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hc : (1 - e) * c < 1)
    (h : ∀ x y, ⟪F x - F y, x - y⟫ ≤ c * ‖x - y‖ ^ 2) {g x y : E}
    (hx : grounded F e g x = x) (hy : grounded F e g y = y) : x = y := by
  have := ground_moves F c e he he1 hc h hx hy
  rw [sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end count

/-- A reaction on the interval from -1 to 1 that confirms changes `c`-fold until it meets an end. -/
noncomputable def clip (c x : ℝ) : ℝ := max (-1) (min 1 (c * x))

/-- **Proposition 3, sharpness.** With a share below `1 - 1/c` there can be three resting points. -/
theorem clip_three (c e : ℝ) (hc : 1 ≤ (1 - e) * c) :
    ∀ x ∈ ({-(1 - e), 0, 1 - e} : Set ℝ), grounded (clip c) e 0 x = x := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · have h1 : c * -(1 - e) ≤ -1 := by linarith
    simp only [grounded, clip, smul_eq_mul]
    rw [min_eq_right (by linarith), max_eq_left h1]; ring
  · simp [grounded, clip]
  · simp only [grounded, clip, smul_eq_mul]
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]; ring

section certainty

/-- **Proposition 4.** "Not" on the line with one point at infinity. -/
theorem not_rests (x : OnePoint ℝ) :
    OnePoint.map (fun t : ℝ => -t) x = x ↔ x = ((0 : ℝ) : OnePoint ℝ) ∨ x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe t =>
    simp only [OnePoint.map_some, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
    constructor <;> intro h <;> linarith

/-- Evidence of strength `s ≠ 0` leaves only infinity in place. -/
theorem evidence_rests (s : ℝ) (hs : s ≠ 0) (x : OnePoint ℝ) :
    OnePoint.map (fun t : ℝ => t + s) x = x ↔ x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe t => simp [hs]

/-- **Proposition 5.** Evidence for and against can both grow without bound with any difference. -/
theorem conflict_any (t : ℝ) : ∃ a b : ℕ → ℝ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
    ∀ n, a n - b n = t :=
  ⟨fun n => n + t, fun n => n, tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop,
    tendsto_natCast_atTop_atTop, fun n => by ring⟩

/-- Weights of "yes", "no" and "neither of the two". "Not" exchanges the first two, and leaves
exactly the weights in place that are even between them. -/
theorem not_rests_three (x : Fin 3 → ℝ) : (x ∘ Equiv.swap 0 1) = x ↔ x 0 = x 1 := by
  constructor
  · intro h; simpa using (congrFun h 1)
  · intro h; funext i; fin_cases i
    · simpa using h.symm
    · simpa using h
    · simp [Equiv.swap_apply_of_ne_of_ne]

/-- The weight of the third answer, with prior weight `n`, after evidence `b` against "yes" and `a`
against "no", the other two having `u` and `v` before. -/
noncomputable def outside (n u v a b : ℝ) : ℝ :=
  n / (n + u * Real.exp (-b) + v * Real.exp (-a))

/-- The odds between the two answers depend only on the difference. -/
theorem odds_kept (u v a b : ℝ) :
    u * Real.exp (-b) / (v * Real.exp (-a)) = u / v * Real.exp (a - b) := by
  rw [show a - b = -b - -a by ring, Real.exp_sub]; ring

/-- **Proposition 6.** Under equal evidence `a` against both the odds of the third answer grow by the
factor `exp a`. -/
theorem outside_weight (n u v a : ℝ) (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
    outside n u v a a / (1 - outside n u v a a) = n / (u + v) * Real.exp a := by
  have hE := Real.exp_pos (-a)
  have hE' : Real.exp a = (Real.exp (-a))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have hD : 0 < n + u * Real.exp (-a) + v * Real.exp (-a) := by positivity
  have h1 : 1 - outside n u v a a = (u + v) * Real.exp (-a) /
      (n + u * Real.exp (-a) + v * Real.exp (-a)) := by
    unfold outside; field_simp; ring
  rw [h1, hE']
  unfold outside
  field_simp

/-- The third answer gets all weight in the limit, however little it had. -/
theorem outside_grows (n u v : ℝ) (hn : 0 < n) :
    Tendsto (fun a => outside n u v a a) atTop (𝓝 1) := by
  have h : Tendsto (fun a : ℝ => Real.exp (-a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h2 := ((h.const_mul u).const_add n).add (h.const_mul v)
  have h3 := (tendsto_const_nhds (x := n)).div h2 (by simpa using hn.ne')
  rw [mul_zero, mul_zero, add_zero, add_zero, div_self hn.ne'] at h3
  exact h3

/-- Without prior weight it never gets any. -/
theorem outside_none (u v a b : ℝ) : outside 0 u v a b = 0 := by simp [outside]

end certainty

end MapInsideMap
