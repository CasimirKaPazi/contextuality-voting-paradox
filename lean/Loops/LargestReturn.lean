/-
  Largest values that are attained: *Runs, Models and Grounds of a Loop*
  (`notes/loops/runs-models-grounds.md`), Theorem 6, Corollary 11 and Theorem 10 (b), and *Numbers on
  Loops* (`notes/loops/numbers-on-loops.md`), Proposition 1.

  * `exists_largest`: among the weightings of a finite set that keep to finitely many upper
    bounds on sums, one has the largest total weight, if every point is in some bounded sum.
  * `fraction_attained`, `return_attained`: **Theorem 6**. The noncontextual fraction, the
    largest weight of a weighting of the returning paths below the model, is attained, and it
    is the largest probability that a law of paths for the model returns, attained too.
  * `corollary11`: a program that draws at random is given by the law `q` of what it produces, a
    path that returns or no answer (`none`). If the pairs it produces are nowhere more frequent
    than under the model, it answers with probability at most the fraction, and some such
    program reaches it.
  * `loss_le_largest`: the bound (1 − φ) log (n/(n − 1)) of *Numbers on Loops*, Proposition 1, with
    φ the largest weight below the model, for a loop of n = K + 1 contexts.
  * `approx_eq_series`, `series`: **Theorem 10 (b)**. The answers within k rounds are the first k
    terms of the series Σ ε (1 − ε)^t g K^t, and the series has the solution as its sum.
-/
module

public import Mathlib
public import Loops.LoopModels
public import Loops.GroundedLoop
public import Loops.LoopMeasures

@[expose] public section

open Finset

namespace LargestReturn

/-- Weightings that keep to upper bounds on sums: one has the largest total. -/
theorem exists_largest {X J : Type*} [Fintype X] (A : J → X → Prop) [∀ j, DecidablePred (A j)]
    (Z : X → Prop) {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) (hA : ∀ x, ∃ j, A j x) :
    ∃ ν : X → ℝ, ((∀ x, 0 ≤ ν x) ∧ (∀ x, Z x → ν x = 0) ∧
        ∀ j, (∑ x, if A j x then ν x else 0) ≤ b j) ∧
      ∀ ν' : X → ℝ, (∀ x, 0 ≤ ν' x) → (∀ x, Z x → ν' x = 0) →
        (∀ j, (∑ x, if A j x then ν' x else 0) ≤ b j) → ∑ x, ν' x ≤ ∑ x, ν x := by
  choose J' hJ' using hA
  let F : Set (X → ℝ) := {ν | (∀ x, 0 ≤ ν x) ∧ (∀ x, Z x → ν x = 0) ∧
    ∀ j, (∑ x, if A j x then ν x else 0) ≤ b j}
  have hF : F = (⋂ x, {ν : X → ℝ | 0 ≤ ν x}) ∩ ((⋂ x, ⋂ _ : Z x, {ν : X → ℝ | ν x = 0}) ∩
      ⋂ j, {ν : X → ℝ | (∑ x, if A j x then ν x else 0) ≤ b j}) := by
    ext ν; simp [F]
  have hcl : IsClosed F := by
    rw [hF]
    refine (isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_le ?_ (by fun_prop)))
    have h (x : X) : Continuous fun ν : X → ℝ => if A j x then ν x else 0 := by
      split_ifs <;> fun_prop
    fun_prop
  have hco : IsCompact F := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := b (J' x))) hcl
      fun ν hν x _ => ⟨hν.1 x, ?_⟩
    refine le_trans ?_ (hν.2.2 (J' x))
    have := single_le_sum (f := fun y => if A (J' x) y then ν y else 0)
      (fun y _ => by split_ifs; exacts [hν.1 y, le_rfl]) (mem_univ x)
    simpa [hJ' x] using this
  obtain ⟨ν, hν, hmax⟩ := hco.exists_isMaxOn ⟨0, ⟨fun _ => le_rfl, fun _ _ => rfl, fun j => by
    simpa using hb j⟩⟩ (f := fun ν => ∑ x, ν x) (by fun_prop)
  exact ⟨ν, hν, fun ν' h1 h2 h3 => isMaxOn_iff.1 hmax ν' ⟨h1, h2, h3⟩⟩

section Return

open LoopModels

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {e : Fin n → V → V → ℝ}

/-- The noncontextual fraction is attained. -/
theorem fraction_attained (hn : 0 < n) (he : ∀ i a b, 0 ≤ e i a b) :
    ∃ ν, BelowModel e ν ∧ ∀ ν', BelowModel e ν' → ∑ p, ν' p ≤ ∑ p, ν p := by
  obtain ⟨ν, ⟨h0, hZ, hb⟩, hmax⟩ := exists_largest (X := Fin (n + 1) → V)
    (J := Fin n × V × V) (fun j p => p j.1.castSucc = j.2.1 ∧ p j.1.succ = j.2.2)
    (fun p => p (Fin.last n) ≠ p 0) (b := fun j => e j.1 j.2.1 j.2.2) (fun j => he _ _ _)
    fun p => ⟨(⟨0, hn⟩, p (Fin.castSucc ⟨0, hn⟩), p (Fin.succ ⟨0, hn⟩)), rfl, rfl⟩
  refine ⟨ν, ⟨h0, fun p hp => ?_, fun i a b => hb (i, a, b)⟩, fun ν' hν' =>
    hmax ν' hν'.1 (fun p hp => ?_) fun j => hν'.2.2 _ _ _⟩
  · by_contra h; exact hp (hZ p h)
  · by_contra h; exact hp (hν'.2.1 p h)

/-- **Theorem 6**, with the largest values attained: some law of paths for the model returns with
the largest probability, and this is the largest weight below the model. -/
theorem return_attained (hn : 0 < n) (he : ∀ i a b, 0 ≤ e i a b)
    (hc : ∀ (i : Fin n) (h : i.val + 1 < n) b, ∑ a, e i a b = ∑ c, e ⟨i.val + 1, h⟩ b c) :
    ∃ P ν, PathLaw e P ∧ BelowModel e ν ∧ ∑ p, returning P p = ∑ p, ν p ∧
      (∀ P', PathLaw e P' → ∑ p, returning P' p ≤ ∑ p, returning P p) ∧
      ∀ ν', BelowModel e ν' → ∑ p, ν' p ≤ ∑ p, ν p := by
  obtain ⟨ν, hν, hmax⟩ := fraction_attained hn he
  obtain ⟨P, hP, -, hle⟩ := below_returning hc hν
  have heq := le_antisymm (hmax _ (returning_below hP)) hle
  exact ⟨P, ν, hP, hν, heq, fun P' hP' => heq ▸ hmax _ (returning_below hP'), hmax⟩

/-- **Corollary 11 (the diagonal with probabilities).** -/
theorem corollary11 (hn : 0 < n) (he : ∀ i a b, 0 ≤ e i a b) (h1 : ∀ i, ∑ a, ∑ b, e i a b = 1) :
    ∃ φ : ℝ, (∃ ν, BelowModel e ν ∧ ∑ p, ν p = φ) ∧ (∀ ν, BelowModel e ν → ∑ p, ν p ≤ φ) ∧
      (∀ q : Option (Fin (n + 1) → V) → ℝ, ∑ o, q o = 1 → BelowModel e (fun p => q (some p)) →
        ∑ p, q (some p) ≤ φ ∧ 1 - φ ≤ q none) ∧
      ∃ q : Option (Fin (n + 1) → V) → ℝ, (∀ o, 0 ≤ q o) ∧ ∑ o, q o = 1 ∧
        BelowModel e (fun p => q (some p)) ∧ ∑ p, q (some p) = φ := by
  obtain ⟨ν, hν, hmax⟩ := fraction_attained hn he
  have hle : ∑ p, ν p ≤ 1 := by
    rw [← h1 ⟨0, hn⟩]
    have : ∑ p, ν p = ∑ a, ∑ b, marg2 ν (Fin.castSucc ⟨0, hn⟩) (Fin.succ ⟨0, hn⟩) a b := by
      rw [sum_comm]
      simp only [sum_marg2, sum_marg1]
    rw [this]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => hν.2.2 _ a b
  refine ⟨∑ p, ν p, ⟨ν, hν, rfl⟩, hmax, fun q hq hb => ?_, fun o => o.elim (1 - ∑ p, ν p) ν,
    ?_, ?_, hν, rfl⟩
  · have h := hmax _ hb
    rw [Fintype.sum_option] at hq
    exact ⟨h, by linarith⟩
  · rintro (_ | p)
    · exact sub_nonneg.2 hle
    · exact hν.1 p
  · rw [Fintype.sum_option]
    simp

end Return

section Loss

open LoopModels LoopMeasures

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

/-- ***Numbers on Loops*, Proposition 1**, with the largest weight below the model. -/
theorem loss_le_largest {e : Fin (K + 1) → V → V → ℝ} (he : LoopModel e) (hK : 1 ≤ K) :
    ∃ ν : (Fin (K + 1) → V) → ℝ, ((∀ g, 0 ≤ ν g) ∧ ∀ i a b, marg2 ν i (i + 1) a b ≤ e i a b) ∧
      (∀ ν' : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ ν' g) →
        (∀ i a b, marg2 ν' i (i + 1) a b ≤ e i a b) → ∑ g, ν' g ≤ ∑ g, ν g) ∧
      ∃ p : (Fin (K + 1) → V) → ℝ, (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1 ∧
        (∀ i a b, 0 < e i a b → 0 < marg2 p i (i + 1) a b) ∧
        ∀ D, div (fun ab : V × V => e D ab.1 ab.2) (fun ab => marg2 p D (D + 1) ab.1 ab.2) ≤
          (1 - ∑ g, ν g) * Real.log ((K + 1) / K) := by
  obtain ⟨ν, ⟨h0, -, hb⟩, hmax⟩ := exists_largest (X := Fin (K + 1) → V)
    (J := Fin (K + 1) × V × V) (fun j g => g j.1 = j.2.1 ∧ g (j.1 + 1) = j.2.2)
    (fun _ => False) (b := fun j => e j.1 j.2.1 j.2.2) (fun j => he.1 _ _ _)
    fun g => ⟨(0, g 0, g (0 + 1)), rfl, rfl⟩
  have hb' : ∀ i a b, marg2 ν i (i + 1) a b ≤ e i a b := fun i a b => hb (i, a, b)
  exact ⟨ν, ⟨h0, hb'⟩, fun ν' h1 h2 => hmax ν' h1 (fun _ h => h.elim) fun j => h2 _ _ _,
    loss_le_fraction he hK h0 hb'⟩

end Loss

section Series

open GroundedLoop

variable {V : Type*} [Fintype V]

/-- The answers within k rounds are the first k terms of the series. -/
theorem approx_eq_series (K : V → V → ℝ) (g : V → ℝ) (ε : ℝ) (k : ℕ) (y : V) :
    approx K g ε k y = ∑ t ∈ range k, ε * (1 - ε) ^ t * (push K)^[t] g y := by
  induction k generalizing y with
  | zero => simp [approx]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [approx, step, Function.iterate_zero, id_eq, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    have : push K (approx K g ε k) y =
        ∑ t ∈ range k, ε * (1 - ε) ^ t * (push K)^[t + 1] g y := by
      simp only [Function.iterate_succ_apply']
      simp only [push, ih, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun v _ => by ring
    rw [this, mul_sum]
    exact sum_congr rfl fun t _ => by ring

/-- **Theorem 10 (b)**: the series has a sum, which is a lottery and solves the equation. -/
theorem series (K : V → V → ℝ) (hK0 : ∀ v y, 0 ≤ K v y) (hK : ∀ v, ∑ y, K v y = 1)
    (g : V → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg : ∑ y, g y = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x : V → ℝ, step K g ε x = x ∧ (∀ y, 0 ≤ x y) ∧ ∑ y, x y = 1 ∧
      ∀ y, HasSum (fun t : ℕ => ε * (1 - ε) ^ t * (push K)^[t] g y) (x y) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := fixed_exists K hK0 hK g hg0 hg hε0 hε1
  refine ⟨x, h1, h2, h3, fun y => ?_⟩
  have hnn : ∀ t y, 0 ≤ (push K)^[t] g y := fun t => by
    induction t with
    | zero => exact hg0
    | succ t ih =>
      intro y
      rw [Function.iterate_succ_apply']
      exact push_nonneg K hK0 _ ih y
  rw [hasSum_iff_tendsto_nat_of_nonneg fun t =>
    mul_nonneg (mul_nonneg hε0.le (pow_nonneg (sub_nonneg.2 hε1) t)) (hnn t y)]
  simpa only [approx_eq_series] using h4 y

end Series

end LargestReturn
