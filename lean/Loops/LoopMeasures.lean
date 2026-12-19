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

  The loss of a loop without hypotheses on the whole (*Numbers on Loops*,
  Proposition 1). A loop of `K + 1` contexts has the variables `Fin (K + 1)`,
  context `i` on the variables `i` and `i + 1`; `LoopModel e`: non-negative
  tables of mass one agreeing on shared variables. `marg2` is the marginal of
  `LoopModels.lean`.

  * `cut_law`: cut at a context `C`, the loop is a line, and its law
    (`LoopModels.line_law`, shifted by `shift`) is a law of assignments of
    mass one that shows `e` on every context but `C`.
  * `loss_le`: **the upper bound**, for every model and `K ≥ 1`: the average
    of these `K + 1` laws has `p_C ≥ K/(K + 1) · e_C` in every context, so
    every divergence is at most `log ((K + 1)/K)`, by `div_le`.
  * `miss_of_fraction_zero`: if no subdistribution of positive mass lies below
    the model (noncontextual fraction zero), every assignment misses the
    support of some context.
  * `loss_ge_loop`: **the lower bound**: then the divergences from the
    marginals of every whole add up to at least `(K + 1) log ((K + 1)/K)`; the
    count that gives `hmiss` of `loss_ge` is done here. The whole is to give
    positive weight wherever the model does, the divergence being infinite
    otherwise (`div` has no infinite value).

  Not here: the convexity step that gives `(1 − φ) log (n/(n − 1))` for a
  fraction φ > 0, and so the "exactly when" of Proposition 1 in the direction
  φ > 0; "no other" in Proposition 2; the count of faces (by hand, and
  computed in `scripts/contextuality/loop_measures.py`).
-/
module

public import Mathlib
public import Loops.GroundedLoop
public import Loops.LoopModels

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

/-! ### The loss of a loop: the law cut at a random context, and the lower bound -/

section LoopLoss

open LoopModels

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

/-- A model of a loop of `K + 1` contexts: context `i` is the pair of variables `i`, `i + 1`
(modulo `K + 1`), and `e i` a distribution on it, the weights agreeing on shared variables. -/
def LoopModel (e : Fin (K + 1) → V → V → ℝ) : Prop :=
  (∀ i a b, 0 ≤ e i a b) ∧ (∀ i, ∑ a, ∑ b, e i a b = 1) ∧
    ∀ i b, ∑ a, e i a b = ∑ c, e (i + 1) b c

/-- The loop cut at context `C`, read as a line from variable `C + 1`. -/
def cutLine (e : Fin (K + 1) → V → V → ℝ) (C : Fin (K + 1)) : Fin K → V → V → ℝ :=
  fun j => e (C + 1 + j.castSucc)

/-- The shift of the variables that turns a line from `C + 1` into an assignment of the loop. -/
def shift (C : Fin (K + 1)) : (Fin (K + 1) → V) ≃ (Fin (K + 1) → V) :=
  Equiv.arrowCongr (Equiv.addLeft (C + 1)) (Equiv.refl V)

omit [Fintype V] [DecidableEq V] in
lemma shift_apply (C : Fin (K + 1)) (y : Fin (K + 1) → V) (v : Fin (K + 1)) :
    shift C y v = y (-(C + 1) + v) := by
  simp [shift, Equiv.arrowCongr_apply, Equiv.addLeft]

/-- **Cutting the loop at one context**: for every context `C` there is a law of assignments of
the loop that shows `e` on every other context. -/
theorem cut_law {e : Fin (K + 1) → V → V → ℝ} (he : LoopModel e) (C : Fin (K + 1)) :
    ∃ p : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ p g) ∧ (∑ g, p g = 1 ∨ K = 0) ∧
      ∀ D, D ≠ C → ∀ a b, marg2 p D (D + 1) a b = e D a b := by
  obtain ⟨he0, he1, hec⟩ := he
  obtain ⟨P, hP⟩ := line_law (cutLine e C) (fun j a b => he0 _ a b) fun i h b => by
    simp only [cutLine]
    rw [hec]
    have : (⟨i.val + 1, h⟩ : Fin K).castSucc = i.castSucc + 1 := by
      ext
      rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
      rfl
    rw [this, add_assoc (C + 1)]
  refine ⟨fun g => P (fun j => g (C + 1 + j)), fun g => hP.1 _, ?_, fun D hD a b => ?_⟩
  · rcases K with _ | K
    · right; rfl
    · left
      rw [← (shift C).sum_comp]
      have : ∀ y : Fin (K + 2) → V, (fun j => shift C y (C + 1 + j)) = y := fun y => by
        funext j; rw [shift_apply]; congr 1; abel
      simp only [this]
      rw [pathLaw_mass hP]
      exact he1 _
  · unfold marg2
    rw [← (shift C).sum_comp]
    have h1 : ∀ y : Fin (K + 1) → V, (fun j => shift C y (C + 1 + j)) = y := fun y => by
      funext j; rw [shift_apply]; congr 1; abel
    simp only [h1]
    simp only [shift_apply]
    set j := -(C + 1) + D with hj
    have hjl : j ≠ Fin.last K := by
      intro h
      have : j + 1 = 0 := by rw [h]; exact Fin.last_add_one K
      apply hD
      have e2 : D = C + 1 + j := by rw [hj]; abel
      rw [e2, add_assoc, add_comm 1 j, this, add_zero]
    have hlt : j.val < K := Fin.val_lt_last hjl
    have hc1 : (⟨j.val, hlt⟩ : Fin K).castSucc = j := Fin.ext rfl
    have hc2 : (⟨j.val, hlt⟩ : Fin K).succ = -(C + 1) + (D + 1) := by
      ext
      rw [show -(C + 1) + (D + 1) = j + 1 by rw [hj]; abel, Fin.val_add_one_of_lt
        (Fin.lt_last_iff_ne_last.2 hjl)]
      rfl
    have := hP.2 ⟨j.val, hlt⟩ a b
    rw [hc1, hc2] at this
    rw [this]
    simp only [cutLine, hc1]
    congr 1
    rw [hj]; abel

/-- The marginal of a mixture. -/
lemma marg2_mix {m : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → (Fin m → V) → ℝ)
    (j j' : Fin m) (a b : V) :
    marg2 (fun g => ∑ c ∈ s, w c * p c g) j j' a b = ∑ c ∈ s, w c * marg2 (p c) j j' a b := by
  unfold marg2
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

/-- **Proposition 1, the upper bound**, for every model of a loop of `K + 1 ≥ 2` contexts: the
average `p` of the laws cut at each context is a whole with `p_C ≥ K/(K + 1) · e_C` in every
context, so that every divergence is at most `log ((K + 1)/K)`. -/
theorem loss_le {e : Fin (K + 1) → V → V → ℝ} (he : LoopModel e) (hK : 1 ≤ K) :
    ∃ p : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1 ∧
      (∀ D a b, (K / (K + 1) : ℝ) * e D a b ≤ marg2 p D (D + 1) a b) ∧
      ∀ D, div (fun ab : V × V => e D ab.1 ab.2) (fun ab => marg2 p D (D + 1) ab.1 ab.2) ≤
        Real.log ((K + 1) / K) := by
  choose q hq0 hq1 hqm using cut_law he
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  have hKne : K ≠ 0 := by omega
  set p : (Fin (K + 1) → V) → ℝ := fun g => ∑ C, (1 / (K + 1 : ℝ)) * q C g with hp
  have key : ∀ D a b, (K / (K + 1) : ℝ) * e D a b ≤ marg2 p D (D + 1) a b := by
    intro D a b
    rw [hp, marg2_mix, ← Finset.add_sum_erase _ _ (mem_univ D)]
    have hnn : 0 ≤ (1 / (K + 1 : ℝ)) * marg2 (q D) D (D + 1) a b :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => by split_ifs <;> simp [hq0 D g])
    have hrest : ∑ C ∈ univ.erase D, (1 / (K + 1 : ℝ)) * marg2 (q C) D (D + 1) a b =
        (K / (K + 1) : ℝ) * e D a b := by
      rw [Finset.sum_congr rfl fun C hC => by rw [hqm C D (Finset.ne_of_mem_erase hC).symm a b],
        Finset.sum_const, Finset.card_erase_of_mem (mem_univ D), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    linarith
  refine ⟨p, fun g => Finset.sum_nonneg fun C _ => mul_nonneg (by positivity) (hq0 C g), ?_,
    key, fun D => ?_⟩
  · rw [hp, Finset.sum_comm]
    simp only [← Finset.mul_sum, fun C => (hq1 C).resolve_right hKne, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  · apply div_le (e := fun ab : V × V => e D ab.1 ab.2) (fun ab => he.1 D ab.1 ab.2)
      (by rw [Fintype.sum_prod_type]; exact he.2.1 D) (by positivity)
    intro ab
    have h2 : e D ab.1 ab.2 = (K + 1 : ℝ) / K * ((K / (K + 1) : ℝ) * e D ab.1 ab.2) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (key D ab.1 ab.2) (by positivity)

/-- **No section, no whole of positive mass.** If no subdistribution of positive mass on the
assignments of the loop lies below the model (noncontextual fraction zero), every assignment
misses the support of some context. -/
theorem miss_of_fraction_zero {e : Fin (K + 1) → V → V → ℝ} (he0 : ∀ i a b, 0 ≤ e i a b)
    (hφ : ∀ ν : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ ν g) →
      (∀ i a b, marg2 ν i (i + 1) a b ≤ e i a b) → ∑ g, ν g = 0)
    (g : Fin (K + 1) → V) : ∃ i, ¬ 0 < e i (g i) (g (i + 1)) := by
  by_contra hall
  push Not at hall
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image univ (fun i => e i (g i) (g (i + 1)))
    univ_nonempty
  set δ := e i0 (g i0) (g (i0 + 1))
  have hδ : 0 < δ := hall i0
  have h := hφ (fun x => if x = g then δ else 0) (fun x => by split_ifs <;> simp [hδ.le])
    fun i a b => by
      unfold marg2
      rw [Finset.sum_eq_single g]
      · simp only [↓reduceIte]
        split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1; exact hi0 i (mem_univ i)
        · exact he0 i a b
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (mem_univ g) h
  simp at h
  exact hδ.ne' h

/-- **Proposition 1, the lower bound.** If the noncontextual fraction is zero, the divergences of
the model from the marginals of any whole add up to at least `(K + 1) log ((K + 1)/K)`. The whole
is to give positive weight wherever the model does (where it does not the divergence is
infinite). -/
theorem loss_ge_loop {e : Fin (K + 1) → V → V → ℝ} (he : LoopModel e) (hK : 1 ≤ K)
    (hφ : ∀ ν : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ ν g) →
      (∀ i a b, marg2 ν i (i + 1) a b ≤ e i a b) → ∑ g, ν g = 0)
    {p : (Fin (K + 1) → V) → ℝ} (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∑ g, p g = 1)
    (hpos : ∀ i a b, 0 < e i a b → 0 < marg2 p i (i + 1) a b) :
    ((K + 1 : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) / ((K + 1 : ℕ) - 1)) ≤
      ∑ i, div (fun ab : V × V => e i ab.1 ab.2) (fun ab => marg2 p i (i + 1) ab.1 ab.2) := by
  classical
  let S : Fin (K + 1) → Finset (V × V) := fun i => univ.filter fun ab => 0 < e i ab.1 ab.2
  refine loss_ge (by omega) (fun i ab => he.1 i ab.1 ab.2)
    (fun i => by rw [Fintype.sum_prod_type]; exact he.2.1 i)
    (fun i ab => Finset.sum_nonneg fun g _ => by split_ifs <;> simp [hp0 g])
    (fun i ab h => hpos i ab.1 ab.2 h) S
    (fun i ab hab => by
      simp only [S, mem_filter, mem_univ, true_and, not_lt] at hab
      exact le_antisymm hab (he.1 i ab.1 ab.2)) ?_
  -- every assignment misses one context
  have hmiss := miss_of_fraction_zero he.1 hφ
  have hctx : ∀ i, ∑ ab ∈ S i, marg2 p i (i + 1) ab.1 ab.2 =
      ∑ g, if 0 < e i (g i) (g (i + 1)) then p g else 0 := by
    intro i
    unfold marg2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : ∀ ab : V × V, (g i = ab.1 ∧ g (i + 1) = ab.2) ↔ (g i, g (i + 1)) = ab := fun ab => by
      constructor
      · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]
      · rintro rfl; simp
    simp only [this]
    rw [Finset.sum_ite_eq]
    simp [S]
  simp only [hctx]
  rw [Finset.sum_comm]
  have hK' : ((K + 1 : ℕ) : ℝ) - 1 = K := by push_cast; ring
  rw [hK']
  refine le_trans (Finset.sum_le_sum fun g _ => ?_)
    (le_of_eq (show ∑ g, (K : ℝ) * p g = K by rw [← Finset.mul_sum, hp1, mul_one]))
  obtain ⟨i0, hi0⟩ := hmiss g
  rw [← Finset.add_sum_erase _ _ (mem_univ i0)]
  simp only [hi0, ↓reduceIte, zero_add]
  calc ∑ i ∈ univ.erase i0, (if 0 < e i (g i) (g (i + 1)) then p g else 0)
      ≤ ∑ _i ∈ univ.erase i0, p g := Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hp0 g]
    _ = K * p g := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp

end LoopLoss

end LoopMeasures
