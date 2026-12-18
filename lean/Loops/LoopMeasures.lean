/-
  Numbers on loops: *Where the Fixed Point Goes*
  (`notes/loops/where-the-fixed-point-goes.md`, Section 6) and *Numbers on
  Loops* (`notes/loops/numbers-on-loops.md`, Section 1).

  * `step_contracts`, `step_contracts_iterate`: the equation of the grounded
    program (*Runs, Models and Grounds of a Loop*, Theorem 10) brings two
    lotteries closer by the factor 1 − ε, in the sum of absolute differences.
    `step_perm`: for a channel that permutes the values the factor is exact.
  * `circle_states`: amplitudes on a circle of m places that the turn only
    multiplies by a number λ are λ^x times a constant, with λ^m = 1 unless they
    vanish. `circle_state_exists`: each such λ occurs. `line_states`: on the
    line no non-zero amplitudes with a finite total of squares are only
    multiplied by a phase. `pull_back`: resting states on the circle pulled
    back to the line are still only multiplied.
  * `div_ge`: a distribution carried by a set S has divergence at least
    1 − c q + log c from one that gives S the probability q, for every c > 0;
    `loss_ge`: if every whole misses one of n contexts, the divergences add up
    to at least n log (n / (n − 1)).
    `div_le`: if q ≥ e / c everywhere, the divergence is at most log c.
  * `entropy_ge`: a lottery whose weights are at most 1/k has entropy at least
    log k, so a lottery left in place by a motion whose orbits have k points has.
    `div_uniform`: the divergence of a lottery on k points from the uniform one
    is log k minus its entropy.

  Not here: the law of paths cut at a random context, which gives the upper
  bound for the loss of every model, and the count of faces (by hand, and
  computed in `scripts/contextuality/loop_measures.py`).
-/
module

public import Mathlib
public import Loops.GroundedLoop

@[expose] public section

open Finset

namespace LoopMeasures

/-! ### The ground as a contraction -/

section Ground

open GroundedLoop

variable {V : Type*} [Fintype V]

theorem step_contracts (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (hK : ∀ v, ∑ y, K v y = 1)
    (g : V → ℝ) {ε : ℝ} (hε : ε ≤ 1) (x x' : V → ℝ) :
    ∑ y, |step K g ε x y - step K g ε x' y| ≤ (1 - ε) * ∑ y, |x y - x' y| := by
  have h : ∀ y, step K g ε x y - step K g ε x' y = (1 - ε) * push K (fun v => x v - x' v) y := by
    intro y
    simp only [step, push, sub_mul, sum_sub_distrib]
    ring
  simp only [h, abs_mul, abs_of_nonneg (sub_nonneg.2 hε), ← mul_sum]
  exact mul_le_mul_of_nonneg_left (l1_le K hK0 hK _) (sub_nonneg.2 hε)

theorem step_contracts_iterate (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y)
    (hK : ∀ v, ∑ y, K v y = 1) (g : V → ℝ) {ε : ℝ} (hε : ε ≤ 1) (x x' : V → ℝ) (n : ℕ) :
    ∑ y, |(step K g ε)^[n] x y - (step K g ε)^[n] x' y| ≤ (1 - ε) ^ n * ∑ y, |x y - x' y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    refine (step_contracts K hK0 hK g hε _ _).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hε)

theorem step_perm [DecidableEq V] (σ : Equiv.Perm V) (g : V → ℝ) {ε : ℝ} (hε : ε ≤ 1)
    (x x' : V → ℝ) :
    ∑ y, |step (fun v y => if σ v = y then 1 else 0) g ε x y -
      step (fun v y => if σ v = y then 1 else 0) g ε x' y| = (1 - ε) * ∑ y, |x y - x' y| := by
  have hp : ∀ (z : V → ℝ) y, push (fun v y => if σ v = y then 1 else 0) z y = z (σ.symm y) := by
    intro z y
    simp only [push, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single (σ.symm y)]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro h
      exact absurd (by rw [← h, Equiv.symm_apply_apply]) hb
    · intro h; exact absurd (mem_univ _) h
  have h : ∀ y, step (fun v y => if σ v = y then 1 else 0) g ε x y -
      step (fun v y => if σ v = y then 1 else 0) g ε x' y =
        (1 - ε) * (x (σ.symm y) - x' (σ.symm y)) := by
    intro y
    simp only [step, hp]
    ring
  simp only [h, abs_mul, abs_of_nonneg (sub_nonneg.2 hε), ← mul_sum]
  rw [Equiv.sum_comp σ.symm fun y => |x y - x' y|]

end Ground

/-! ### Resting states -/

theorem circle_states (m : ℕ) [NeZero m] (l : ℂ) (f : ZMod m → ℂ)
    (h : ∀ x, f (x + 1) = l * f x) :
    (∀ n : ℕ, f (n : ZMod m) = l ^ n * f 0) ∧ (f ≠ 0 → l ^ m = 1) := by
  have hn : ∀ n : ℕ, f (n : ZMod m) = l ^ n * f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih, pow_succ']; ring
  refine ⟨hn, fun hf => ?_⟩
  have h0 : f 0 ≠ 0 := fun h0 => hf <| by
    funext x
    rw [← ZMod.natCast_zmod_val x, hn, h0, mul_zero]
    rfl
  have := hn m
  rw [ZMod.natCast_self] at this
  exact mul_right_cancel₀ h0 (by rw [← this, one_mul])

theorem circle_state_exists (m : ℕ) [NeZero m] {l : ℂ} (hl : l ^ m = 1) :
    ∃ f : ZMod m → ℂ, f 0 = 1 ∧ ∀ x, f (x + 1) = l * f x := by
  have key : ∀ a b : ℕ, (a : ZMod m) = b → l ^ a = l ^ b := by
    intro a b hab
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, pow_add, pow_add, pow_mul, pow_mul, hl, hab]
    simp
  refine ⟨fun x => l ^ x.val, by simp, fun x => ?_⟩
  rw [← pow_succ']
  exact key _ _ (by push_cast; simp)

theorem line_states {l : ℂ} (hl : ‖l‖ = 1) (f : ℤ → ℂ) (h : ∀ x, f (x + 1) = l * f x)
    (hs : Summable fun x => ‖f x‖ ^ 2) : f = 0 := by
  have hc : ∀ x, ‖f x‖ = ‖f 0‖ := by
    have h1 : ∀ x, ‖f (x + 1)‖ = ‖f x‖ := fun x => by rw [h, norm_mul, hl, one_mul]
    intro x
    induction x using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [h1, ih]
    | pred n ih =>
      have := h1 (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  simp only [hc] at hs
  have h0 : ‖f 0‖ ^ 2 = 0 := summable_const_iff _ |>.1 hs
  funext x
  have : ‖f x‖ = 0 := by rw [hc]; exact pow_eq_zero_iff (two_ne_zero) |>.1 h0
  exact norm_eq_zero.1 this

theorem pull_back (m : ℕ) (l : ℂ) (f : ZMod m → ℂ) (h : ∀ x, f (x + 1) = l * f x) (x : ℤ) :
    f ((x + 1 : ℤ) : ZMod m) = l * f (x : ZMod m) := by
  push_cast
  exact h _

/-! ### The loss in bits (here in natural logarithms) -/

section Loss

variable {A : Type*} [Fintype A]

/-- The divergence of e from q. -/
noncomputable def div (e q : A → ℝ) : ℝ := ∑ a, e a * Real.log (e a / q a)

theorem div_ge [DecidableEq A] {e q : A → ℝ} (he : ∀ a, 0 ≤ e a) (h1 : ∑ a, e a = 1)
    (hq : ∀ a, 0 ≤ q a) (hpos : ∀ a, 0 < e a → 0 < q a) (S : Finset A)
    (hS : ∀ a, a ∉ S → e a = 0) {c : ℝ} (hc : 0 < c) :
    Real.log c + 1 - c * ∑ a ∈ S, q a ≤ div e q := by
  have hterm : ∀ a ∈ S, e a * (Real.log c + 1) - c * q a ≤ e a * Real.log (e a / q a) := by
    intro a _
    rcases (he a).eq_or_lt with h0 | h0
    · rw [← h0]; simp only [zero_mul, zero_sub, neg_nonpos]; exact mul_nonneg hc.le (hq a)
    · have hqa := hpos a h0
      have hl := Real.log_le_sub_one_of_pos (show 0 < c * q a / e a by positivity)
      rw [Real.log_div (by positivity) h0.ne', Real.log_mul hc.ne' hqa.ne'] at hl
      rw [Real.log_div h0.ne' hqa.ne']
      have := mul_le_mul_of_nonneg_left hl h0.le
      have e2 : e a * (c * q a / e a - 1) = c * q a - e a := by field_simp
      rw [e2] at this
      nlinarith
  have hsum : div e q = ∑ a ∈ S, e a * Real.log (e a / q a) :=
    (sum_subset (subset_univ S) fun a _ ha => by rw [hS a ha, zero_mul]).symm
  have h1S : ∑ a ∈ S, e a = 1 := by
    rw [← h1]; exact sum_subset (subset_univ S) fun a _ ha => hS a ha
  rw [hsum]
  refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
  rw [sum_sub_distrib, ← sum_mul, h1S, ← mul_sum]
  ring

/-- Contexts i < n, each with a set S i of allowed pairs that carries e i. If the
    probabilities that one whole gives to the sets add up to at most n − 1, the
    divergences add up to at least n log (n / (n − 1)). -/
theorem loss_ge [DecidableEq A] {n : ℕ} (hn : 2 ≤ n) {e q : Fin n → A → ℝ}
    (he : ∀ i a, 0 ≤ e i a) (h1 : ∀ i, ∑ a, e i a = 1) (hq : ∀ i a, 0 ≤ q i a)
    (hpos : ∀ i a, 0 < e i a → 0 < q i a) (S : Fin n → Finset A)
    (hS : ∀ i a, a ∉ S i → e i a = 0) (hmiss : ∑ i, ∑ a ∈ S i, q i a ≤ n - 1) :
    n * Real.log (n / (n - 1)) ≤ ∑ i, div (e i) (q i) := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hc : (0 : ℝ) < n / (n - 1) := div_pos hn0 hn1
  refine le_trans ?_ (sum_le_sum fun i _ =>
    div_ge (he i) (h1 i) (hq i) (hpos i) (S i) (hS i) hc)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have : (n : ℝ) / (n - 1) * ∑ i, ∑ a ∈ S i, q i a ≤ n := by
    calc (n : ℝ) / (n - 1) * ∑ i, ∑ a ∈ S i, q i a ≤ n / (n - 1) * (n - 1) :=
          mul_le_mul_of_nonneg_left hmiss hc.le
      _ = n := by field_simp
  linarith

/-- The same with `d` contexts missed: if the probabilities that one whole gives to the sets add up
    to at most n − d, the divergences add up to at least n log (n / (n − d)).
    (*More than Loops*, Proposition 9.) -/
theorem loss_ge_missed [DecidableEq A] {n d : ℕ} (hd : d < n) {e q : Fin n → A → ℝ}
    (he : ∀ i a, 0 ≤ e i a) (h1 : ∀ i, ∑ a, e i a = 1) (hq : ∀ i a, 0 ≤ q i a)
    (hpos : ∀ i a, 0 < e i a → 0 < q i a) (S : Fin n → Finset A)
    (hS : ∀ i a, a ∉ S i → e i a = 0) (hmiss : ∑ i, ∑ a ∈ S i, q i a ≤ n - d) :
    n * Real.log (n / (n - d)) ≤ ∑ i, div (e i) (q i) := by
  have hn1 : (0 : ℝ) < n - d := by
    have : (d : ℝ) < n := by exact_mod_cast hd
    linarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hc : (0 : ℝ) < n / (n - d) := div_pos hn0 hn1
  refine le_trans ?_ (sum_le_sum fun i _ =>
    div_ge (he i) (h1 i) (hq i) (hpos i) (S i) (hS i) hc)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have : (n : ℝ) / (n - d) * ∑ i, ∑ a ∈ S i, q i a ≤ n := by
    calc (n : ℝ) / (n - d) * ∑ i, ∑ a ∈ S i, q i a ≤ n / (n - d) * (n - d) :=
          mul_le_mul_of_nonneg_left hmiss hc.le
      _ = n := by field_simp
  linarith

theorem div_le {e q : A → ℝ} (he : ∀ a, 0 ≤ e a) (h1 : ∑ a, e a = 1) {c : ℝ} (hc : 0 < c)
    (h : ∀ a, e a ≤ c * q a) : div e q ≤ Real.log c := by
  have : ∀ a ∈ univ, e a * Real.log (e a / q a) ≤ e a * Real.log c := by
    intro a _
    rcases (he a).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have hq : 0 < q a := by
        by_contra hne
        have := h a
        nlinarith [not_lt.1 hne]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos h0 hq) ((div_le_iff₀ hq).2 (h a))) h0.le
  calc div e q ≤ ∑ a, e a * Real.log c := sum_le_sum this
    _ = Real.log c := by rw [← sum_mul, h1, one_mul]

/-! ### The price -/

theorem entropy_ge {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) {k : ℝ} (hk : 0 < k)
    (h : ∀ a, p a ≤ 1 / k) : Real.log k ≤ -∑ a, p a * Real.log (p a) := by
  rw [← sum_neg_distrib]
  calc Real.log k = ∑ a, p a * Real.log k := by rw [← sum_mul, h1, one_mul]
    _ ≤ _ := sum_le_sum fun a _ => by
      rcases (hp a).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have := Real.log_le_log h0 (h a)
        rw [Real.log_div one_ne_zero hk.ne', Real.log_one, zero_sub] at this
        nlinarith

theorem div_uniform [Nonempty A] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) :
    div p (fun _ => 1 / (Fintype.card A : ℝ)) =
      Real.log (Fintype.card A) - -∑ a, p a * Real.log (p a) := by
  have hk : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : ∀ a, p a * Real.log (p a / (1 / (Fintype.card A : ℝ))) =
      p a * Real.log (Fintype.card A) + p a * Real.log (p a) := by
    intro a
    rcases (hp a).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [div_div_eq_mul_div, div_one, Real.log_mul h0.ne' hk]; ring
  simp only [div, this, sum_add_distrib, ← sum_mul, h1, one_mul]
  ring

end Loss

end LoopMeasures
