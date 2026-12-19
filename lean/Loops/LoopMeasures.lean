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

  * `logsum2`, `div_add_le`: the log-sum inequality for two terms, so the
    divergence of a sum from a sum is at most the sum of the divergences (the
    convexity of the divergence in both arguments together).
  * `loss_le_fraction`: **the upper bound with the fraction**. For every law ν
    of assignments, not negative, whose marginals lie below the model, of mass
    φ, there is a whole, positive wherever the model is, every divergence from
    which is at most `(1 − φ) log ((K + 1)/K)`: the rest of the model, scaled
    to mass one, is a model, and ν plus `1 − φ` times its whole from
    `loss_le` is the whole. The noncontextual fraction is the largest such φ,
    so the bound of the note follows with it; the statement here holds for
    every such ν, the largest one not being needed.
  * `loss_reaches_iff`: **"exactly when"**. The divergences from every whole
    positive where the model is add up to at least `(K + 1) log ((K + 1)/K)`
    exactly when no law of positive mass lies below the model.
  * `place`, `sat`, `share`, `condorcet`, `div_certain`, `prop2_condorcet`:
    **Proposition 2**. The six rankings of three candidates, the three
    statements of the majority cycle, the share of an electorate agreeing with
    each; the divergence of a certain view from the electorate is
    log (1/share). For every electorate in which each statement has a positive
    share, the three divergences add up to at least 3 log (3/2), with equality
    exactly for one third each of abc, bca and cab ("no other").

  Not here: the count of faces (by hand, and computed in
  `scripts/contextuality/loop_measures.py`).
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

/-! ### Proposition 1 with the noncontextual fraction -/

lemma sum_marg2_left {m : ℕ} (P : (Fin m → V) → ℝ) (j j' : Fin m) (a : V) :
    ∑ b, marg2 P j j' a b = marg1 P j a := by
  unfold marg2 marg1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x j = a <;> simp [h]

lemma mass_marg2 {m : ℕ} (P : (Fin m → V) → ℝ) (j j' : Fin m) :
    ∑ a, ∑ b, marg2 P j j' a b = ∑ x, P x := by
  rw [Finset.sum_comm]
  simp only [sum_marg2, sum_marg1]

lemma marg2_nonneg {m : ℕ} {P : (Fin m → V) → ℝ} (hP : ∀ x, 0 ≤ P x) (j j' : Fin m) (a b : V) :
    0 ≤ marg2 P j j' a b :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hP x]

lemma marg2_add {m : ℕ} (P Q : (Fin m → V) → ℝ) (c : ℝ) (j j' : Fin m) (a b : V) :
    marg2 (fun x => P x + c * Q x) j j' a b = marg2 P j j' a b + c * marg2 Q j j' a b := by
  unfold marg2
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
/-- One term of the log-sum inequality: for u, s ≥ 0 with s > 0 where u > 0 and any W > 0,
    u − s W ≤ u log (u/s) − u log W. -/
lemma logsum_term {u s W : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hus : 0 < u → 0 < s) (hW : 0 < W) :
    u - s * W ≤ u * Real.log (u / s) - u * Real.log W := by
  rcases hu.eq_or_lt with rfl | hu
  · simp only [zero_sub, zero_mul, sub_zero, neg_nonpos]; positivity
  · have hs := hus hu
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < u / (s * W) by positivity)
    rw [Real.log_div hu.ne' (by positivity), Real.log_mul hs.ne' hW.ne'] at h
    rw [Real.log_div hu.ne' hs.ne']
    have e : u * (1 - (u / (s * W))⁻¹) = u - s * W := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hu.le]

omit [Fintype V] [DecidableEq V] in
/-- **The log-sum inequality for two terms**, the convexity of the divergence in both
    arguments together. -/
lemma logsum2 {u v s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hus : 0 < u → 0 < s) (hvt : 0 < v → 0 < t) :
    (u + v) * Real.log ((u + v) / (s + t)) ≤ u * Real.log (u / s) + v * Real.log (v / t) := by
  rcases (add_nonneg hu hv).eq_or_lt with h0 | h0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0 hv0; simp
  have hst : 0 < s + t := by
    rcases hu.eq_or_lt with h1 | h1
    · have : 0 < v := by linarith
      linarith [hvt this]
    · linarith [hus h1]
  have hW : 0 < (u + v) / (s + t) := div_pos h0 hst
  have h1 := logsum_term hu hs hus hW
  have h2 := logsum_term hv ht hvt hW
  have e : s * ((u + v) / (s + t)) + t * ((u + v) / (s + t)) = u + v := by field_simp
  nlinarith

/-- The divergence of a sum from a sum is at most the sum of the divergences. -/
lemma div_add_le {A : Type*} [Fintype A] {x y s t : A → ℝ} (hx : ∀ a, 0 ≤ x a)
    (hy : ∀ a, 0 ≤ y a) (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a) (hxs : ∀ a, 0 < x a → 0 < s a)
    (hyt : ∀ a, 0 < y a → 0 < t a) :
    LoopMeasures.div (fun a => x a + y a) (fun a => s a + t a) ≤
      LoopMeasures.div x s + LoopMeasures.div y t := by
  unfold LoopMeasures.div
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => logsum2 (hx a) (hy a) (hs a) (ht a) (hxs a) (hyt a)

lemma div_self_eq {A : Type*} [Fintype A] (x : A → ℝ) : LoopMeasures.div x x = 0 := by
  unfold LoopMeasures.div
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : x a = 0 <;> simp [h]

lemma div_smul {A : Type*} [Fintype A] {c : ℝ} (hc : 0 < c) (y t : A → ℝ) :
    LoopMeasures.div (fun a => c * y a) (fun a => c * t a) = c * LoopMeasures.div y t := by
  unfold LoopMeasures.div
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_div_mul_left _ _ hc.ne']; ring

/-- **Proposition 1, the upper bound with the noncontextual fraction.** If ν is a law of
assignments, not negative, whose marginals lie below the model, of mass φ, there is a whole p,
positive wherever the model is, every divergence from which is at most
`(1 − φ) log ((K + 1)/K)`. The noncontextual fraction is the largest such φ, so the bound holds
with it. -/
theorem loss_le_fraction {e : Fin (K + 1) → V → V → ℝ} (he : LoopModel e) (hK : 1 ≤ K)
    {ν : (Fin (K + 1) → V) → ℝ} (hν0 : ∀ g, 0 ≤ ν g)
    (hνe : ∀ i a b, marg2 ν i (i + 1) a b ≤ e i a b) :
    ∃ p : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1 ∧
      (∀ i a b, 0 < e i a b → 0 < marg2 p i (i + 1) a b) ∧
      ∀ D, div (fun ab : V × V => e D ab.1 ab.2) (fun ab => marg2 p D (D + 1) ab.1 ab.2) ≤
        (1 - ∑ g, ν g) * Real.log ((K + 1) / K) := by
  obtain ⟨he0, he1, hec⟩ := he
  set φ := ∑ g, ν g with hφ
  have hd0 : ∀ i a b, 0 ≤ e i a b - marg2 ν i (i + 1) a b := fun i a b => by
    linarith [hνe i a b]
  have hdm : ∀ i, ∑ a, ∑ b, (e i a b - marg2 ν i (i + 1) a b) = 1 - φ := fun i => by
    simp only [Finset.sum_sub_distrib, he1 i, mass_marg2, hφ]
  have hφ1 : φ ≤ 1 := by
    have := Finset.sum_nonneg fun a (_ : a ∈ univ) =>
      Finset.sum_nonneg fun b (_ : b ∈ univ) => hd0 0 a b
    linarith [hdm 0]
  rcases hφ1.eq_or_lt with h1 | h1
  · -- φ = 1: the marginals of ν are the model
    have heq : ∀ i a b, marg2 ν i (i + 1) a b = e i a b := fun i a b => by
      have h0 : ∑ a, ∑ b, (e i a b - marg2 ν i (i + 1) a b) = 0 := by rw [hdm, h1]; ring
      have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hd0 i a b).mp h0 a (mem_univ a)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hd0 i a b).mp ha b (mem_univ b)
      linarith
    refine ⟨ν, hν0, h1, fun i a b h => by rwa [heq], fun D => ?_⟩
    simp only [heq, div_self_eq, ← h1, sub_self, zero_mul, le_refl]
  · -- φ < 1: the rest of the model, scaled to mass one, is a model
    have hc : 0 < 1 - φ := by linarith
    set e' : Fin (K + 1) → V → V → ℝ := fun i a b => (e i a b - marg2 ν i (i + 1) a b) / (1 - φ)
    have he' : LoopModel e' := by
      refine ⟨fun i a b => div_nonneg (hd0 i a b) hc.le, fun i => ?_, fun i b => ?_⟩
      · simp only [e', ← Finset.sum_div, hdm i]; field_simp
      · simp only [e', ← Finset.sum_div, Finset.sum_sub_distrib, hec i b, sum_marg2,
          sum_marg2_left]
    obtain ⟨p', hp0, hp1, hkey, hdiv⟩ := loss_le he' hK
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hp'pos : ∀ i a b, 0 < e' i a b → 0 < marg2 p' i (i + 1) a b := fun i a b h => by
      have := hkey i a b
      have : 0 < (K / (K + 1) : ℝ) * e' i a b := by positivity
      linarith
    have hsplit : ∀ i a b, e i a b = marg2 ν i (i + 1) a b + (1 - φ) * e' i a b :=
      fun i a b => by simp only [e']; field_simp; ring
    refine ⟨fun g => ν g + (1 - φ) * p' g, fun g => by
      have := hp0 g; have := hν0 g; positivity, ?_, fun i a b h => ?_, fun D => ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1, ← hφ]; ring
    · rw [marg2_add]
      have h0 := marg2_nonneg hν0 i (i + 1) a b
      have h0' := marg2_nonneg hp0 i (i + 1) a b
      rw [hsplit] at h
      rcases h0.eq_or_lt with h2 | h2
      · rw [← h2] at h ⊢
        have : 0 < e' i a b := by
          by_contra hn; push Not at hn; nlinarith
        have := hp'pos i a b this
        positivity
      · positivity
    · have hD : (fun ab : V × V => e D ab.1 ab.2) = fun ab =>
          marg2 ν D (D + 1) ab.1 ab.2 + (1 - φ) * e' D ab.1 ab.2 := by
        funext ab; exact hsplit D ab.1 ab.2
      have hP : (fun ab : V × V => marg2 (fun g => ν g + (1 - φ) * p' g) D (D + 1) ab.1 ab.2) =
          fun ab => marg2 ν D (D + 1) ab.1 ab.2 + (1 - φ) * marg2 p' D (D + 1) ab.1 ab.2 := by
        funext ab; exact marg2_add _ _ _ _ _ _ _
      rw [hD, hP]
      refine le_trans (div_add_le (fun ab => marg2_nonneg hν0 _ _ _ _)
        (fun ab => mul_nonneg hc.le (he'.1 _ _ _)) (fun ab => marg2_nonneg hν0 _ _ _ _)
        (fun ab => mul_nonneg hc.le (marg2_nonneg hp0 _ _ _ _)) (fun _ h => h)
        (fun ab h => mul_pos hc (hp'pos D ab.1 ab.2 (pos_of_mul_pos_right h hc.le)))) ?_
      rw [div_self_eq, zero_add,
        div_smul hc (fun ab : V × V => e' D ab.1 ab.2) (fun ab => marg2 p' D (D + 1) ab.1 ab.2)]
      exact mul_le_mul_of_nonneg_left (hdiv D) hc.le

/-- **Proposition 1, "exactly when".** For a loop of `K + 1 ≥ 2` contexts the divergences from
every whole that is positive where the model is add up to at least `(K + 1) log ((K + 1)/K)`
exactly when the noncontextual fraction is zero, that is, when no law of assignments of positive
mass lies below the model. If one of mass φ > 0 does, some whole gives at most
`(K + 1)(1 − φ) log ((K + 1)/K)`, which is less. -/
theorem loss_reaches_iff {e : Fin (K + 1) → V → V → ℝ} (he : LoopModel e) (hK : 1 ≤ K) :
    (∀ p : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ p g) → ∑ g, p g = 1 →
      (∀ i a b, 0 < e i a b → 0 < marg2 p i (i + 1) a b) →
      ((K + 1 : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) / ((K + 1 : ℕ) - 1)) ≤
        ∑ i, div (fun ab : V × V => e i ab.1 ab.2) (fun ab => marg2 p i (i + 1) ab.1 ab.2)) ↔
    (∀ ν : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ ν g) →
      (∀ i a b, marg2 ν i (i + 1) a b ≤ e i a b) → ∑ g, ν g = 0) := by
  constructor
  · intro hall ν hν0 hνe
    by_contra hne
    have hpos : 0 < ∑ g, ν g := lt_of_le_of_ne (Finset.sum_nonneg fun g _ => hν0 g) (Ne.symm hne)
    obtain ⟨p, hp0, hp1, hpp, hdiv⟩ := loss_le_fraction he hK hν0 hνe
    have h := hall p hp0 hp1 hpp
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hL : 0 < Real.log ((K + 1) / K) :=
      Real.log_pos ((one_lt_div hK0).mpr (by linarith))
    have hK' : ((K + 1 : ℕ) : ℝ) - 1 = K := by push_cast; ring
    rw [hK'] at h
    push_cast at h
    have hsum : ∑ i : Fin (K + 1), div (fun ab : V × V => e i ab.1 ab.2)
        (fun ab => marg2 p i (i + 1) ab.1 ab.2) ≤
        ∑ _i : Fin (K + 1), (1 - ∑ g, ν g) * Real.log ((K + 1) / K) :=
      Finset.sum_le_sum fun i _ => hdiv i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    have : (K + 1 : ℝ) * ((1 - ∑ g, ν g) * Real.log ((K + 1) / K)) <
        (K + 1) * Real.log ((K + 1) / K) := by
      have := mul_pos hpos hL
      nlinarith
    linarith
  · intro hφ p hp0 hp1 hpp
    exact loss_ge_loop he hK hφ hp0 hp1 hpp

end LoopLoss

/-! ### Proposition 2: the electorate nearest to a certain majority cycle -/

section Condorcet

/-- The six rankings of a, b, c (candidates 0, 1, 2), in the order abc, acb, bac, bca, cab, cba,
    each given by the place of every candidate (0 at the top). -/
def place : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0]]

/-- The statement i of the majority cycle, "candidate i above candidate i + 1" (a above b,
    b above c, c above a), is one for a ranking that satisfies it and zero otherwise. -/
def sat (i : Fin 3) (r : Fin 6) : ℝ := if place r i < place r (i + 1) then 1 else 0

/-- The share of voters of the electorate w who agree with statement i. -/
noncomputable def share (w : Fin 6 → ℝ) (i : Fin 3) : ℝ := ∑ r, sat i r * w r

/-- The Condorcet electorate: one third each of abc, bca and cab. -/
noncomputable def condorcet : Fin 6 → ℝ := ![1 / 3, 0, 0, 1 / 3, 1 / 3, 0]

lemma share_eq (w : Fin 6 → ℝ) :
    share w 0 = w 0 + w 1 + w 4 ∧ share w 1 = w 0 + w 2 + w 3 ∧ share w 2 = w 3 + w 4 + w 5 := by
  simp only [share, sat, place, Fin.sum_univ_six]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- The divergence of the certain view of statement i from what the electorate gives it is
    log (1/share). -/
lemma div_certain (s : ℝ) :
    div (fun b : Bool => if b then 1 else 0) (fun b => if b then s else 1 - s) =
      Real.log (1 / s) := by
  simp [div]

/-- **Proposition 2.** For every electorate w of the six rankings in which each statement of the
    majority cycle has a positive share (else its divergence is infinite), the divergences
    log (1/share) add up to at least 3 log (3/2); they reach it exactly for the Condorcet
    electorate. -/
theorem prop2_condorcet {w : Fin 6 → ℝ} (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    (hpos : ∀ i, 0 < share w i) :
    3 * Real.log (3 / 2) ≤ ∑ i, Real.log (1 / share w i) ∧
      (∑ i, Real.log (1 / share w i) = 3 * Real.log (3 / 2) ↔ w = condorcet) := by
  obtain ⟨h0, h1, h2⟩ := share_eq w
  rw [Fin.sum_univ_six] at hw1
  have hsum : share w 0 + share w 1 + share w 2 = 2 - (w 1 + w 2 + w 5) := by
    rw [h0, h1, h2]; linarith
  have hmin : 0 ≤ w 1 + w 2 + w 5 := by linarith [hw0 1, hw0 2, hw0 5]
  have hlog : Real.log (3 / 2) = -Real.log (2 / 3) := by
    rw [← Real.log_inv]; norm_num
  -- the tangent at 2/3: log (1/s) ≥ log (3/2) + 1 − (3/2) s, with equality only at s = 2/3
  have tan : ∀ s : ℝ, 0 < s →
      Real.log (3 / 2) + 1 - 3 / 2 * s ≤ Real.log (1 / s) := fun s hs => by
    have := Real.log_le_sub_one_of_pos (show 0 < 3 / 2 * s by positivity)
    rw [Real.log_mul (by norm_num) hs.ne'] at this
    rw [one_div, Real.log_inv]; linarith
  have tan_eq : ∀ s : ℝ, 0 < s → s ≠ 2 / 3 →
      Real.log (3 / 2) + 1 - 3 / 2 * s < Real.log (1 / s) := fun s hs hne => by
    have := Real.log_lt_sub_one_of_pos (show 0 < 3 / 2 * s by positivity)
      (by intro h; apply hne; linarith)
    rw [Real.log_mul (by norm_num) hs.ne'] at this
    rw [one_div, Real.log_inv]; linarith
  have t0 := tan _ (hpos 0); have t1 := tan _ (hpos 1); have t2 := tan _ (hpos 2)
  rw [Fin.sum_univ_three]
  refine ⟨by linarith, ⟨fun heq => ?_, fun hc => ?_⟩⟩
  · have hz : w 1 + w 2 + w 5 = 0 := by
      by_contra hne
      have : 0 < w 1 + w 2 + w 5 := lt_of_le_of_ne hmin (Ne.symm hne)
      linarith
    have e0 : share w 0 = 2 / 3 := by
      by_contra hne; have := tan_eq _ (hpos 0) hne; linarith
    have e1 : share w 1 = 2 / 3 := by
      by_contra hne; have := tan_eq _ (hpos 1) hne; linarith
    have e2 : share w 2 = 2 / 3 := by
      by_contra hne; have := tan_eq _ (hpos 2) hne; linarith
    have z1 : w 1 = 0 := by linarith [hw0 1, hw0 2, hw0 5]
    have z2 : w 2 = 0 := by linarith [hw0 1, hw0 2, hw0 5]
    have z5 : w 5 = 0 := by linarith [hw0 1, hw0 2, hw0 5]
    funext r
    fin_cases r <;> simp [condorcet] <;> linarith
  · subst hc
    have : share condorcet 0 = 2 / 3 ∧ share condorcet 1 = 2 / 3 ∧ share condorcet 2 = 2 / 3 := by
      rw [h0, h1, h2]; simp [condorcet]; norm_num
    rw [this.1, this.2.1, this.2.2, one_div, Real.log_inv, ← hlog]; ring

end Condorcet

end LoopMeasures
