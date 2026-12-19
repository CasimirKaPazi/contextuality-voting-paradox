/-
  *Runs, Models and Grounds of a Loop* (`notes/loops/runs-models-grounds.md`), Section 6,
  Theorem 10.

  Setting. A finite value set `V`, a channel `K : V → V → ℝ` (non-negative, rows summing to
  one), the monodromy of a loop with probabilities; a lottery `g`, the ground; and a number ε.
  A program answers outright by `g` with probability ε and otherwise goes once around the
  loop, asking again. `step K g ε x = ε g + (1 − ε) x K` is one such round, and
  `approx K g ε k` is the law of the answers given within k rounds, starting from nothing.

  * `mass_step`, `mass_approx`: the answers given within k rounds have total probability
    1 − (1 − ε)^k. `approx_nonneg`, `approx_mono`: they are non-negative and grow with k.
  * `mass_of_fixed`: a solution of x = ε g + (1 − ε) x K has total weight one, if ε ≠ 0.
  * `l1_le`: a channel does not increase the distance between two weightings.
    `fixed_unique`: for 0 < ε ≤ 1 the equation has at most one solution.
  * `moved_le`: a non-negative solution is moved by the channel by at most 2 ε in total.
  * `fixed_of_stationary`: a ground that the channel leaves in place is the solution.
  * `approx_le_fixed`: the answers within k rounds lie below any non-negative solution, and
    `fixed_sub_approx_mass`: by (1 − ε)^k in total. So the solution is the limit of the
    rounds.

  * `approx_le_one`, `fixed_exists`: **existence** (Theorem 10 (b)): for 0 < ε ≤ 1 the
    answers within k rounds, growing and bounded, converge at every value, and the limit is a
    lottery that solves the equation; with `fixed_unique` it is the only solution.

  Not here: that the solution is the sum of the series Σ_t ε(1 − ε)^t g K^t (it is found as
  the limit of the rounds instead, which is the same sum taken in order), and the limit of
  the solution as ε goes to zero.
-/

module

public import Mathlib

@[expose] public section

namespace GroundedLoop

open Finset

variable {V : Type*} [Fintype V]

/-- A weighting pushed through a channel. -/
def push (K : V → V → ℝ) (x : V → ℝ) : V → ℝ := fun y => ∑ v, x v * K v y

/-- One round: answer by the ground with probability ε, otherwise go once around. -/
def step (K : V → V → ℝ) (g : V → ℝ) (ε : ℝ) (x : V → ℝ) : V → ℝ :=
  fun y => ε * g y + (1 - ε) * push K x y

/-- The law of the answers given within k rounds. -/
def approx (K : V → V → ℝ) (g : V → ℝ) (ε : ℝ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | k + 1 => step K g ε (approx K g ε k)

theorem mass_push (K : V → V → ℝ) (hK : ∀ v, ∑ y, K v y = 1) (x : V → ℝ) :
    ∑ y, push K x y = ∑ v, x v := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, hK, mul_one]

theorem mass_step (K : V → V → ℝ) (hK : ∀ v, ∑ y, K v y = 1) (g : V → ℝ) (hg : ∑ y, g y = 1)
    (ε : ℝ) (x : V → ℝ) : ∑ y, step K g ε x y = ε + (1 - ε) * ∑ v, x v := by
  unfold step
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg, mass_push K hK, mul_one]

theorem mass_approx (K : V → V → ℝ) (hK : ∀ v, ∑ y, K v y = 1) (g : V → ℝ)
    (hg : ∑ y, g y = 1) (ε : ℝ) (k : ℕ) : ∑ y, approx K g ε k y = 1 - (1 - ε) ^ k := by
  induction k with
  | zero => simp [approx]
  | succ k ih =>
    show ∑ y, step K g ε (approx K g ε k) y = _
    rw [mass_step K hK g hg, ih]; ring

theorem push_nonneg (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (y : V) : 0 ≤ push K x y :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hx v) (hK0 v y)

theorem push_mono (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (x x' : V → ℝ)
    (h : ∀ v, x v ≤ x' v) (y : V) : push K x y ≤ push K x' y :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h v) (hK0 v y)

theorem step_mono (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (g : V → ℝ) (ε : ℝ) (hε1 : ε ≤ 1)
    (x x' : V → ℝ) (h : ∀ v, x v ≤ x' v) (y : V) : step K g ε x y ≤ step K g ε x' y := by
  unfold step
  have := push_mono K hK0 x x' h y
  nlinarith

theorem approx_nonneg (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (g : V → ℝ)
    (hg0 : ∀ y, 0 ≤ g y) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (y : V) :
    0 ≤ approx K g ε k y := by
  induction k generalizing y with
  | zero => exact le_refl 0
  | succ k ih =>
    show 0 ≤ ε * g y + (1 - ε) * push K (approx K g ε k) y
    have h1 := push_nonneg K hK0 _ ih y
    have h2 := hg0 y
    nlinarith [mul_nonneg hε0 h2, mul_nonneg (sub_nonneg.2 hε1) h1]

theorem approx_mono (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (g : V → ℝ)
    (hg0 : ∀ y, 0 ≤ g y) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (y : V) :
    approx K g ε k y ≤ approx K g ε (k + 1) y := by
  induction k generalizing y with
  | zero => exact approx_nonneg K hK0 g hg0 ε hε0 hε1 1 y
  | succ k ih => exact step_mono K hK0 g ε hε1 _ _ ih y

/-- A solution of the equation has total weight one. -/
theorem mass_of_fixed (K : V → V → ℝ) (hK : ∀ v, ∑ y, K v y = 1) (g : V → ℝ)
    (hg : ∑ y, g y = 1) (ε : ℝ) (hε : ε ≠ 0) (x : V → ℝ) (hx : step K g ε x = x) :
    ∑ y, x y = 1 := by
  have h := mass_step K hK g hg ε x
  rw [hx] at h
  have : ε * (∑ y, x y - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hε
  · linarith

/-- A channel does not increase the distance between weightings. -/
theorem l1_le (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (hK : ∀ v, ∑ y, K v y = 1)
    (d : V → ℝ) : ∑ y, |push K d y| ≤ ∑ v, |d v| := by
  calc ∑ y, |push K d y| ≤ ∑ y, ∑ v, |d v| * K v y := by
        refine Finset.sum_le_sum fun y _ => ?_
        unfold push
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (hK0 v y)]
    _ = ∑ v, |d v| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.mul_sum, hK, mul_one]

theorem push_sub (K : V → V → ℝ) (x x' : V → ℝ) (y : V) :
    push K (fun v => x v - x' v) y = push K x y - push K x' y := by
  unfold push
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- For 0 < ε ≤ 1 the equation has at most one solution. -/
theorem fixed_unique (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (hK : ∀ v, ∑ y, K v y = 1)
    (g : V → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x x' : V → ℝ)
    (hx : step K g ε x = x) (hx' : step K g ε x' = x') : x = x' := by
  set d : V → ℝ := fun v => x v - x' v with hd
  have hdK : ∀ y, d y = (1 - ε) * push K d y := by
    intro y
    have h1 := congrFun hx y
    have h2 := congrFun hx' y
    unfold step at h1 h2
    rw [hd, push_sub]
    show x y - x' y = _
    linarith
  have hsum : ∑ y, |d y| ≤ (1 - ε) * ∑ v, |d v| := by
    calc ∑ y, |d y| = ∑ y, (1 - ε) * |push K d y| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          conv_lhs => rw [hdK y]
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hε1)]
      _ = (1 - ε) * ∑ y, |push K d y| := by rw [Finset.mul_sum]
      _ ≤ (1 - ε) * ∑ v, |d v| :=
          mul_le_mul_of_nonneg_left (l1_le K hK0 hK d) (sub_nonneg.2 hε1)
  have hnn : 0 ≤ ∑ v, |d v| := Finset.sum_nonneg fun v _ => abs_nonneg _
  have hzero : ∑ v, |d v| = 0 := by nlinarith
  funext v
  have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => abs_nonneg (d v)).1 hzero v
    (Finset.mem_univ v)
  have hv : d v = 0 := abs_eq_zero.1 this
  show x v = x' v
  have : x v - x' v = 0 := hv
  linarith

/-- A non-negative solution is moved by the channel by at most 2 ε in total. -/
theorem moved_le (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (hK : ∀ v, ∑ y, K v y = 1)
    (g : V → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg : ∑ y, g y = 1) (ε : ℝ) (hε0 : 0 < ε)
    (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx : step K g ε x = x) :
    ∑ y, |x y - push K x y| ≤ 2 * ε := by
  have hm := mass_of_fixed K hK g hg ε hε0.ne' x hx
  have hpm : ∑ y, push K x y = 1 := by rw [mass_push K hK, hm]
  have hp0 := push_nonneg K hK0 x hx0
  calc ∑ y, |x y - push K x y| = ∑ y, ε * |g y - push K x y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 := congrFun hx y
        unfold step at h1
        have : x y - push K x y = ε * (g y - push K x y) := by linarith
        rw [this, abs_mul, abs_of_nonneg hε0.le]
    _ = ε * ∑ y, |g y - push K x y| := by rw [Finset.mul_sum]
    _ ≤ ε * ∑ y, (g y + push K x y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hε0.le
        rw [abs_le]; constructor <;> linarith [hg0 y, hp0 y]
    _ = 2 * ε := by rw [Finset.sum_add_distrib, hg, hpm]; ring

/-- A ground that the channel leaves in place is the solution. -/
theorem fixed_of_stationary (K : V → V → ℝ) (g : V → ℝ) (ε : ℝ) (h : push K g = g) :
    step K g ε g = g := by
  funext y
  unfold step
  rw [h]; ring

/-- The answers within k rounds lie below any non-negative solution. -/
theorem approx_le_fixed (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (g : V → ℝ) (ε : ℝ)
    (hε1 : ε ≤ 1) (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx : step K g ε x = x) (k : ℕ) (y : V) :
    approx K g ε k y ≤ x y := by
  induction k generalizing y with
  | zero => exact hx0 y
  | succ k ih =>
    rw [← hx]
    exact step_mono K hK0 g ε hε1 _ _ ih y

/-- What is missing after k rounds has total weight (1 − ε)^k. -/
theorem fixed_sub_approx_mass (K : V → V → ℝ) (hK : ∀ v, ∑ y, K v y = 1) (g : V → ℝ)
    (hg : ∑ y, g y = 1) (ε : ℝ) (hε : ε ≠ 0) (x : V → ℝ) (hx : step K g ε x = x) (k : ℕ) :
    ∑ y, (x y - approx K g ε k y) = (1 - ε) ^ k := by
  rw [Finset.sum_sub_distrib, mass_of_fixed K hK g hg ε hε x hx, mass_approx K hK g hg]
  ring

/-- The answers within `k` rounds are at most one at each value. -/
theorem approx_le_one (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (hK : ∀ v, ∑ y, K v y = 1)
    (g : V → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg : ∑ y, g y = 1) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (k : ℕ) (y : V) : approx K g ε k y ≤ 1 := by
  have h1 := single_le_sum (f := fun v => approx K g ε k v)
    (fun v _ => approx_nonneg K hK0 g hg0 ε hε0 hε1 k v) (mem_univ y)
  rw [mass_approx K hK g hg] at h1
  have : 0 ≤ (1 - ε) ^ k := pow_nonneg (sub_nonneg.2 hε1) k
  linarith

/-- **Theorem 10 (b), existence.** For 0 < ε ≤ 1 the answers within `k` rounds, growing and
bounded, converge at each value, and the limit solves `x = ε g + (1 − ε) x K`; it is a
lottery. With `fixed_unique` it is the only solution. -/
theorem fixed_exists (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (hK : ∀ v, ∑ y, K v y = 1)
    (g : V → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg : ∑ y, g y = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x : V → ℝ, step K g ε x = x ∧ (∀ y, 0 ≤ x y) ∧ ∑ y, x y = 1 ∧
      ∀ y, Filter.Tendsto (fun k => approx K g ε k y) Filter.atTop (nhds (x y)) := by
  have hmono : ∀ y, Monotone fun k => approx K g ε k y := fun y =>
    monotone_nat_of_le_succ fun k => approx_mono K hK0 g hg0 ε hε0.le hε1 k y
  have hbdd : ∀ y, BddAbove (Set.range fun k => approx K g ε k y) := fun y =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact approx_le_one K hK0 hK g hg0 hg ε hε0.le hε1 k y⟩
  set x : V → ℝ := fun y => ⨆ k, approx K g ε k y
  have hlim : ∀ y, Filter.Tendsto (fun k => approx K g ε k y) Filter.atTop (nhds (x y)) :=
    fun y => tendsto_atTop_ciSup (hmono y) (hbdd y)
  have hstep : ∀ y, Filter.Tendsto (fun k => step K g ε (approx K g ε k) y) Filter.atTop
      (nhds (step K g ε x y)) := by
    intro y
    unfold step push
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun v _ => (hlim v).mul tendsto_const_nhds))
  have hfix : step K g ε x = x := by
    funext y
    have h1 : Filter.Tendsto (fun k => approx K g ε (k + 1) y) Filter.atTop (nhds (x y)) :=
      (hlim y).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (hstep y) h1
  refine ⟨x, hfix, fun y => ?_, mass_of_fixed K hK g hg ε hε0.ne' x hfix, hlim⟩
  exact ge_of_tendsto' (hlim y) fun k => approx_nonneg K hK0 g hg0 ε hε0.le hε1 k y

end GroundedLoop
