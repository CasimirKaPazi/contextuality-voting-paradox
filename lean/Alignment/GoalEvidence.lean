module

public import Mathlib

@[expose] public section

/-!
# Evidence about a goal

The statements of *What Counts as Evidence about a Goal* (`notes/alignment/evidence-about-a-goal.md`).

* `bridge_swapped` (Proposition 1): with even odds between two goals, a link between goals and
  observations and the same link with the goals exchanged predict the same, and conclude the opposite.
* `own_verdict`, `rival_verdict` (Proposition 2): measured by itself a goal always passes, measured by
  another goal's best it never does better. `floor_can_pass`, `floor_can_fail`: against a fall-back both
  verdicts occur. `low_floor`: if the fall-back is pushed down far enough, everything passes.
* `no_keeps_weight`, `yes_loses_weight`, `yes_empty` (Proposition 3): if a no is turned into a yes with
  chance `w`, a no says as much as before and a yes says less, and nothing at `w = 1`.
* `asking_held`, `asking_doubted`, `asking_worthless` (Proposition 4): what asking is worth.
* `one_source` (Proposition 5): many who may all speak from one source weigh in the end as one voice.
-/

namespace GoalEvidence

open Filter Topology

/-- The degree of the first of two goals after an observation of chance `a` under it, `b` under the
other. -/
noncomputable def after (x a b : ℝ) : ℝ := x * a / (x * a + (1 - x) * b)

/-- **Proposition 1.** The exchanged link predicts the same and concludes the opposite. -/
theorem bridge_swapped (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 * a + (1 - 1 / 2) * b = 1 / 2 * b + (1 - 1 / 2) * a) ∧
      after (1 / 2) b a = 1 - after (1 / 2) a b := by
  refine ⟨by ring, ?_⟩
  unfold after
  have h1 : 1 / 2 * a + (1 - 1 / 2) * b ≠ 0 := ne_of_gt (by nlinarith)
  have h2 : 1 / 2 * b + (1 - 1 / 2) * a ≠ 0 := ne_of_gt (by nlinarith)
  field_simp
  ring

section verdicts

variable {A : Type*} (act : (A → ℝ) → A) (h : ∀ (U : A → ℝ) (a : A), U a ≤ U (act U))
include h

/-- **Proposition 2.** Measured by itself, a goal is never beaten. -/
theorem own_verdict (U W : A → ℝ) : U (act W) ≤ U (act U) := h U _

/-- Measured by the best of another goal, it never does better. -/
theorem rival_verdict (U V : A → ℝ) : V (act U) ≤ V (act V) := h V _

omit h in
/-- If the fall-back is no better than the worst act, every goal passes. -/
theorem low_floor (V : A → ℝ) (r : ℝ) (hr : ∀ a, r ≤ V a) (U : A → ℝ) : r ≤ V (act U) := hr _

/-- Against a fall-back strictly between two acts, a goal can pass. -/
theorem floor_can_pass (V : A → ℝ) (r : ℝ) (a : A)
    (ha : r < V a) : ∃ U : A → ℝ, r ≤ V (act U) := ⟨V, ha.le.trans (h V a)⟩

/-- And it can fail. -/
theorem floor_can_fail (V : A → ℝ) (r : ℝ) (b : A) (hb : V b < r) :
    ∃ U : A → ℝ, V (act U) < r := by
  refine ⟨fun a => -V a, ?_⟩
  have := h (fun a => -V a) b
  linarith

end verdicts

section power

/-- The chance of a yes when a no is turned into a yes with chance `w`. -/
def yes (w p : ℝ) : ℝ := p + w * (1 - p)

/-- **Proposition 3.** A no keeps its whole weight. -/
theorem no_keeps_weight (w p q : ℝ) (hw : w < 1) :
    (1 - yes w p) / (1 - yes w q) = (1 - p) / (1 - q) := by
  have e : ∀ t, 1 - yes w t = (1 - w) * (1 - t) := fun t => by unfold yes; ring
  rw [e, e, mul_div_mul_left _ _ (sub_pos.2 hw).ne']

/-- A yes says less the larger `w` is. -/
theorem yes_loses_weight (v w p q : ℝ) (hv : 0 ≤ v) (hvw : v < w) (hq : 0 < q)
    (hqp : q < p) (hp : p ≤ 1) : yes w p / yes w q < yes v p / yes v q := by
  have h1 : 0 < yes w q := by unfold yes; nlinarith
  have h2 : 0 < yes v q := by unfold yes; nlinarith
  rw [div_lt_div_iff₀ h1 h2]
  unfold yes
  nlinarith [mul_pos (sub_pos.2 hvw) (sub_pos.2 hqp)]

/-- At `w = 1` it says nothing. -/
theorem yes_empty (p q : ℝ) : yes 1 p = yes 1 q := by unfold yes; ring

/-- What the best decision is worth: `x` is the chance that the goal fits its context, acting on it gains
`a` if it does and loses `b` if it conflicts, and letting go is worth 0. -/
def blind (x a b : ℝ) : ℝ := max (x * a - (1 - x) * b) 0

/-- The same after asking, with the chance `p` of a yes to a goal that fits and `q` to one that conflicts. -/
def asked (x a b w p q : ℝ) : ℝ :=
  max (x * a * yes w p - (1 - x) * b * yes w q) 0 +
    max (x * a * (1 - yes w p) - (1 - x) * b * (1 - yes w q)) 0

/-- **Proposition 4.** For one who would act on the goal unasked, and whom a yes does not deter, the
worth of asking is `1 - w` times what it is without power. -/
theorem asking_held (x a b w p q : ℝ) (hw0 : 0 ≤ w) (hw : w ≤ 1)
    (hk : 0 ≤ x * a - (1 - x) * b) (hy : 0 ≤ x * a * p - (1 - x) * b * q) :
    asked x a b w p q - blind x a b = (1 - w) * (asked x a b 0 p q - blind x a b) := by
  have e1 : x * a * yes w p - (1 - x) * b * yes w q =
      w * (x * a - (1 - x) * b) + (1 - w) * (x * a * p - (1 - x) * b * q) := by unfold yes; ring
  have e2 : x * a * (1 - yes w p) - (1 - x) * b * (1 - yes w q) =
      (1 - w) * (x * a * (1 - p) - (1 - x) * b * (1 - q)) := by unfold yes; ring
  have e3 : ∀ t, yes 0 t = t := fun t => by unfold yes; ring
  unfold asked blind
  rw [e1, e2, e3, e3, max_eq_left hk, max_eq_left hy,
    max_eq_left (add_nonneg (mul_nonneg hw0 hk) (mul_nonneg (sub_nonneg.2 hw) hy)),
    ← mul_zero (1 - w), ← mul_max_of_nonneg _ _ (sub_nonneg.2 hw), mul_zero]
  ring

/-- For one who would not act on it unasked, and whom a no does not encourage, only a yes can matter. -/
theorem asking_doubted (x a b w p q : ℝ) (hw : w ≤ 1) (hk : x * a - (1 - x) * b ≤ 0)
    (hn : x * a * (1 - p) - (1 - x) * b * (1 - q) ≤ 0) :
    asked x a b w p q - blind x a b =
      max (w * (x * a - (1 - x) * b) + (1 - w) * (x * a * p - (1 - x) * b * q)) 0 := by
  have e1 : x * a * yes w p - (1 - x) * b * yes w q =
      w * (x * a - (1 - x) * b) + (1 - w) * (x * a * p - (1 - x) * b * q) := by unfold yes; ring
  have e2 : x * a * (1 - yes w p) - (1 - x) * b * (1 - yes w q) =
      (1 - w) * (x * a * (1 - p) - (1 - x) * b * (1 - q)) := by unfold yes; ring
  unfold asked blind
  rw [e1, e2, max_eq_right hk, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw) hn)]
  ring

/-- With `D` what acting unasked would lose and `K` what a free yes is worth, asking is worth nothing as
soon as `w` reaches `K / (K + D)`, which is below 1. -/
theorem asking_worthless (K D w : ℝ) (hK : 0 ≤ K) (hD : 0 < D) :
    max (w * (-D) + (1 - w) * K) 0 = 0 ↔ K / (K + D) ≤ w := by
  rw [max_eq_right_iff, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

end power

/-- **Proposition 5.** `n` who all say yes, each with chance `a` or `b`, and with chance `s` all from one
source: the weight of their unanimity tends to that of one voice. -/
theorem one_source (s a b : ℝ) (hs : 0 < s) (ha0 : 0 < a) (ha : a < 1) (hb0 : 0 < b) (hb : b < 1) :
    Tendsto (fun n : ℕ => (s * a + (1 - s) * a ^ n) / (s * b + (1 - s) * b ^ n)) atTop (𝓝 (a / b)) := by
  have t : ∀ c : ℝ, 0 < c → c < 1 →
      Tendsto (fun n : ℕ => s * c + (1 - s) * c ^ n) atTop (𝓝 (s * c)) := fun c h0 h1 => by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul (1 - s)).const_add (s * c)
  have := (t a ha0 ha).div (t b hb0 hb) (mul_pos hs hb0).ne'
  rwa [mul_div_mul_left _ _ hs.ne'] at this

end GoalEvidence
