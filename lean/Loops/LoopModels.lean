/-
  *Runs, Models and Grounds of a Loop* (`notes/loops/runs-models-grounds.md`), Section 4,
  Proposition 5 and Theorem 6, and the law on a line used by *Numbers on Loops*,
  Proposition 1 (`LoopMeasures.lean`).

  Setting. One finite value set `V` for all variables. A model of a loop of n contexts is a
  family `e i : V → V → ℝ` of distributions on consecutive pairs. A path is a function
  `Fin (n + 1) → V`; it returns if its last value is its first.

  * `first_marginal`, `second_marginal`, `closes`: channels `K i` (rows summing to one) and
    lotteries with `π (i + 1) = π i · K i` give distributions `π i x * K i x y` whose
    marginals are `π i` and `π (i + 1)`; if `π n = π 0`, that is, if the product of the
    channels leaves `π 0` in place, the last marginal is the first, so they form a model of
    the loop.
  * `PathLaw e P`: `P` is a law of paths with `e i` on the i-th consecutive pair.
    `BelowModel e ν`: `ν` is non-negative, supported on returning paths, and its marginals lie
    below the model; such a `ν` is a subdistribution on global assignments of the loop.
  * `returning_below`: the part of a path law on the returning paths is below the model.
    `returning_mass`: its mass is the probability of return. So the noncontextual fraction is
    at least the probability that a run returns, for every path law.
  * `glue`: two non-negative tables f(x, y) and g(y, z) with the same weights on y are the
    marginals of f(x, y) g(y, z) / m(y). This is the step by which a family of distributions
    along a line, with equal marginals on shared variables, has a joint law.
  * The law on a line (Section 4). `marg2`, `marg1`: marginals of a law of paths on two
    variables and on one. `extend P f`: a law extended by one step, the table `f` on the last
    and a new variable divided by its weights on the last (the step of `glue`);
    `extend_old`, `extend_new`: it keeps the old marginals and has `f` on the new pair.
    `line_exists`, `line_law`: a family of non-negative tables along a line with equal weights
    on shared variables is the family of consecutive marginals of one law of paths
    (`PathLaw`), by `extend` iterated; `pathLaw_mass`: of the same mass.
  * `below_returning`, `theorem6`: **Theorem 6**, both directions. A weighting `ν` of the
    returning paths below the model is part of a law of paths for the model: the remainders
    `e i − ν_i` agree on the inner variables, are glued by `line_law`, and `ν` is added; so
    the law returns with probability at least the weight of `ν`. With `returning_below`, the
    largest weight below the model (the noncontextual fraction) is the largest probability of
    return. Corollary 11 is this, read for a program whose law of what it produces is `ν`;
    that the largest value is attained (a linear programme) is not formalised. The converse
    needs only that the tables agree on the inner variables, not that the loop closes.
  * `chain`, `lottery_chain`, `closes_iff`: **Proposition 5**, the first statement in both
    directions: the lotteries carried along the channels are `π₀` times the product of the
    channels, so they close into a model exactly when the product leaves `π₀` in place.
    `model_channels`: every family of non-negative tables agreeing on shared variables is
    `π i x · K i x y` with channels `K i` (division by `π i x` where positive, uniform
    elsewhere) and lotteries carried along them.
-/

module

public import Mathlib

@[expose] public section

namespace LoopModels

open Finset

variable {V : Type*} [Fintype V]

/-! ### Channels with a lottery left in place -/

theorem first_marginal (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ) (hK : ∀ i x, ∑ y, K i x y = 1)
    (i : ℕ) (x : V) : ∑ y, π i x * K i x y = π i x := by
  rw [← Finset.mul_sum, hK, mul_one]

theorem second_marginal (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ)
    (hπ : ∀ i y, π (i + 1) y = ∑ x, π i x * K i x y) (i : ℕ) (y : V) :
    ∑ x, π i x * K i x y = π (i + 1) y := (hπ i y).symm

/-- If the lottery is left in place once around, the last marginal is the first. -/
theorem closes (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ)
    (hπ : ∀ i y, π (i + 1) y = ∑ x, π i x * K i x y) (n : ℕ) (hst : π (n + 1) = π 0) (y : V) :
    ∑ x, π n x * K n x y = π 0 y := by
  rw [← hπ, hst]

/-! ### Paths and the part that returns -/

variable [DecidableEq V] {n : ℕ}

/-- `P` is a law of paths with `e i` on the i-th consecutive pair. -/
def PathLaw (e : Fin n → V → V → ℝ) (P : (Fin (n + 1) → V) → ℝ) : Prop :=
  (∀ p, 0 ≤ P p) ∧
    ∀ i a b, (∑ p, if p i.castSucc = a ∧ p i.succ = b then P p else 0) = e i a b

/-- A subdistribution on returning paths whose marginals lie below the model. -/
def BelowModel (e : Fin n → V → V → ℝ) (ν : (Fin (n + 1) → V) → ℝ) : Prop :=
  (∀ p, 0 ≤ ν p) ∧ (∀ p, ν p ≠ 0 → p (Fin.last n) = p 0) ∧
    ∀ i a b, (∑ p, if p i.castSucc = a ∧ p i.succ = b then ν p else 0) ≤ e i a b

/-- The part of a path law on the paths that return. -/
def returning (P : (Fin (n + 1) → V) → ℝ) : (Fin (n + 1) → V) → ℝ :=
  fun p => if p (Fin.last n) = p 0 then P p else 0

theorem returning_below {e : Fin n → V → V → ℝ} {P : (Fin (n + 1) → V) → ℝ}
    (h : PathLaw e P) : BelowModel e (returning P) := by
  refine ⟨fun p => ?_, fun p hp => ?_, fun i a b => ?_⟩
  · unfold returning; split_ifs
    · exact h.1 p
    · exact le_refl 0
  · unfold returning at hp
    by_contra hne
    exact hp (by simp [hne])
  · rw [← h.2 i a b]
    apply Finset.sum_le_sum
    intro p _
    unfold returning
    split_ifs
    · exact le_refl _
    · exact h.1 p
    · exact le_refl _

/-- The mass of the returning part is the probability of return. -/
theorem returning_mass (P : (Fin (n + 1) → V) → ℝ) :
    ∑ p, returning P p = ∑ p, if p (Fin.last n) = p 0 then P p else 0 := rfl

/-! ### Gluing along a shared variable -/

/-- Two non-negative tables with the same weights on the shared variable are the marginals of
one table on all three. -/
theorem glue {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → ℝ) (g : Y → Z → ℝ) (hf : ∀ x y, 0 ≤ f x y) (hg : ∀ y z, 0 ≤ g y z)
    (hm : ∀ y, ∑ x, f x y = ∑ z, g y z) :
    (∀ x y, ∑ z, f x y * g y z / (∑ x', f x' y) = f x y) ∧
      (∀ y z, ∑ x, f x y * g y z / (∑ x', f x' y) = g y z) ∧
      ∀ x y z, 0 ≤ f x y * g y z / (∑ x', f x' y) := by
  have hm0 : ∀ y, 0 ≤ ∑ x', f x' y := fun y => Finset.sum_nonneg fun x _ => hf x y
  refine ⟨fun x y => ?_, fun y z => ?_, fun x y z => ?_⟩
  · by_cases h0 : ∑ x', f x' y = 0
    · have hx : f x y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hf x' y).1 h0 x (Finset.mem_univ x)
      simp [h0, hx]
    · rw [← Finset.sum_div, ← Finset.mul_sum, ← hm y]
      field_simp
  · by_cases h0 : ∑ x', f x' y = 0
    · have hz : g y z = 0 := by
        have h0' : ∑ z', g y z' = 0 := by rw [← hm y]; exact h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => hg y z').1 h0' z (Finset.mem_univ z)
      simp [h0, hz]
    · rw [← Finset.sum_div, ← Finset.sum_mul]
      field_simp
  · exact div_nonneg (mul_nonneg (hf x y) (hg y z)) (hm0 y)

/-! ### A law of paths on a line -/

section Line

/-- The marginal of a law of paths on two of its variables. -/
def marg2 {m : ℕ} (P : (Fin m → V) → ℝ) (j j' : Fin m) (a b : V) : ℝ :=
  ∑ x, if x j = a ∧ x j' = b then P x else 0

/-- The marginal of a law of paths on one of its variables. -/
def marg1 {m : ℕ} (P : (Fin m → V) → ℝ) (j : Fin m) (b : V) : ℝ :=
  ∑ x, if x j = b then P x else 0

lemma sum_marg2 {m : ℕ} (P : (Fin m → V) → ℝ) (j j' : Fin m) (b : V) :
    ∑ a, marg2 P j j' a b = marg1 P j' b := by
  unfold marg2 marg1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_and]
  rw [Finset.sum_ite_eq]
  simp

lemma sum_marg1 {m : ℕ} (P : (Fin m → V) → ℝ) (j : Fin m) : ∑ b, marg1 P j b = ∑ x, P x := by
  unfold marg1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma marg1_zero {m : ℕ} {P : (Fin m → V) → ℝ} (hP : ∀ x, 0 ≤ P x) {j : Fin m} {y : Fin m → V}
    (h : marg1 P j (y j) = 0) : P y = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by split_ifs <;> simp [hP x]).1 h y
    (mem_univ y)
  simpa using this

omit [DecidableEq V] in
lemma sum_snoc {k : ℕ} (F : (Fin (k + 2) → V) → ℝ) :
    ∑ x, F x = ∑ y : Fin (k + 1) → V, ∑ v, F (Fin.snoc (α := fun _ => V) y v) := by
  rw [← (Fin.snocEquiv fun _ => V).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Fin.snocEquiv_apply]

/-- A law of paths extended by one step: the table `f` on the last variable and a new one,
divided by its weights on the last variable (the step of `glue`). -/
noncomputable def extend {k : ℕ} (P : (Fin (k + 1) → V) → ℝ) (f : V → V → ℝ) : (Fin (k + 2) → V) → ℝ :=
  fun x => P (Fin.init x) * f (x (Fin.last k).castSucc) (x (Fin.last (k + 1))) /
    ∑ c, f (x (Fin.last k).castSucc) c

omit [DecidableEq V] in
lemma extend_nonneg {k : ℕ} {P : (Fin (k + 1) → V) → ℝ} {f : V → V → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hf : ∀ a b, 0 ≤ f a b) (x : Fin (k + 2) → V) : 0 ≤ extend P f x :=
  div_nonneg (mul_nonneg (hP _) (hf _ _)) (Finset.sum_nonneg fun c _ => hf _ c)

/-- The extension keeps the marginals of the old variables. -/
lemma extend_old {k : ℕ} {P : (Fin (k + 1) → V) → ℝ} {f : V → V → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hm : ∀ b, marg1 P (Fin.last k) b = ∑ c, f b c) (i i' : Fin (k + 1)) (a b : V) :
    marg2 (extend P f) i.castSucc i'.castSucc a b = marg2 P i i' a b := by
  unfold marg2
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [extend, Fin.snoc_castSucc, Fin.init_snoc, Fin.snoc_last]
  split_ifs
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    by_cases hμ : ∑ c, f (y (Fin.last k)) c = 0
    · have : P y = 0 := marg1_zero hP (by rw [hm]; exact hμ)
      simp [this]
    · field_simp
  · simp

/-- The extension has the table `f` on the last two variables. -/
lemma extend_new {k : ℕ} {P : (Fin (k + 1) → V) → ℝ} {f : V → V → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hm : ∀ b, marg1 P (Fin.last k) b = ∑ c, f b c) (a b : V) :
    marg2 (extend P f) (Fin.last k).castSucc (Fin.last (k + 1)) a b = f a b := by
  unfold marg2
  rw [sum_snoc]
  simp only [extend, Fin.snoc_castSucc, Fin.init_snoc, Fin.snoc_last]
  have h1 : ∀ y : Fin (k + 1) → V, (∑ v, if y (Fin.last k) = a ∧ v = b then
      P y * f (y (Fin.last k)) v / ∑ c, f (y (Fin.last k)) c else 0) =
      (if y (Fin.last k) = a then P y else 0) * (f a b / ∑ c, f a c) := by
    intro y
    by_cases hy : y (Fin.last k) = a
    · simp [hy, mul_div_assoc]
    · simp [hy]
  simp only [h1, ← Finset.sum_mul]
  have h2 : (∑ y : Fin (k + 1) → V, if y (Fin.last k) = a then P y else 0) = ∑ c, f a c := hm a
  rw [h2]
  by_cases hμ : ∑ c, f a c = 0
  · have : f a b = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hf a c).1 hμ b (mem_univ b)
    simp [hμ, this]
  · field_simp

lemma extend_last {k : ℕ} {P : (Fin (k + 1) → V) → ℝ} {f : V → V → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hm : ∀ b, marg1 P (Fin.last k) b = ∑ c, f b c) (b : V) :
    marg1 (extend P f) (Fin.last (k + 1)) b = ∑ a, f a b := by
  rw [← sum_marg2 _ (Fin.last k).castSucc]
  exact Finset.sum_congr rfl fun a _ => extend_new hf hm a b

/-- Along a line of tables indexed by the natural numbers, with equal weights on shared
variables, the first `k` steps have a law of paths whose last variable has the weights of the
next table. -/
theorem line_exists (e : ℕ → V → V → ℝ) (he : ∀ j a b, 0 ≤ e j a b) :
    ∀ k, (∀ j < k, ∀ b, ∑ a, e j a b = ∑ c, e (j + 1) b c) →
      ∃ P : (Fin (k + 1) → V) → ℝ, (∀ x, 0 ≤ P x) ∧
        (∀ b, marg1 P (Fin.last k) b = ∑ c, e k b c) ∧
        ∀ j (hj : j < k) a b, marg2 P ⟨j, by omega⟩ ⟨j + 1, by omega⟩ a b = e j a b := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun y => ∑ c, e 0 (y 0) c, fun y => Finset.sum_nonneg fun c _ => he _ _ _,
      fun b => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    unfold marg1
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    simp [Fin.last]
  | succ k ih =>
    intro hc
    obtain ⟨P, hP, hm, hpairs⟩ := ih fun j hj => hc j (by omega)
    refine ⟨extend P (e k), extend_nonneg hP (he k), fun b => ?_, fun j hj a b => ?_⟩
    · rw [extend_last (he k) hm, hc k (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · have := extend_old (f := e k) hP hm ⟨j, by omega⟩ ⟨j + 1, by omega⟩ a b
        rw [hpairs j hj'] at this
        exact this
      · exact extend_new (he _) hm a b

/-- **The law on a line** (*Runs, Models and Grounds of a Loop*, Section 4): a family of
non-negative tables along a line, with equal weights on shared variables, is the family of
marginals of one law of paths, of the same mass. -/
theorem line_law {k : ℕ} (e : Fin k → V → V → ℝ) (he : ∀ i a b, 0 ≤ e i a b)
    (hc : ∀ (i : Fin k) (h : i.val + 1 < k) b, ∑ a, e i a b = ∑ c, e ⟨i.val + 1, h⟩ b c) :
    ∃ P, PathLaw e P := by
  rcases k with _ | K
  · exact ⟨fun _ => 0, fun _ => le_refl 0, fun i => i.elim0⟩
  let e' : ℕ → V → V → ℝ := fun j => if h : j < K + 1 then e ⟨j, h⟩ else fun _ _ => 0
  have he' : ∀ j a b, 0 ≤ e' j a b := fun j a b => by
    simp only [e']; split_ifs
    · exact he _ a b
    · exact le_refl 0
  obtain ⟨P, hP, hm, hpairs⟩ := line_exists e' he' K fun j hj b => by
    simp only [e', show j < K + 1 by omega, show j + 1 < K + 1 by omega, ↓reduceDIte]
    exact hc ⟨j, by omega⟩ (by simp; omega) b
  refine ⟨extend P (e' K), fun x => extend_nonneg hP (he' K) x, fun i a b => ?_⟩
  have hi : e i = e' i.val := by simp only [e', Fin.is_lt, ↓reduceDIte, Fin.eta]
  rw [hi]
  rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with hj | hj
  · have := extend_old (f := e' K) hP hm ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ a b
    rw [hpairs i.val hj] at this
    exact this
  · have := extend_new (he' K) hm a b
    have e1 : i.castSucc = (Fin.last K).castSucc := by ext; simp [hj]
    have e2 : i.succ = Fin.last (K + 1) := by ext; simp [hj]
    rw [hj]
    unfold marg2 at this
    rw [e1, e2]
    exact this

lemma pathLaw_mass {k : ℕ} {e : Fin (k + 1) → V → V → ℝ} {P : (Fin (k + 2) → V) → ℝ}
    (h : PathLaw e P) : ∑ x, P x = ∑ a, ∑ b, e 0 a b := by
  rw [← sum_marg1 P (Fin.succ 0), Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sum_marg2 P (Fin.castSucc 0)]
  exact Finset.sum_congr rfl fun a _ => h.2 0 a b

lemma sum_marg2_right {m : ℕ} (P : (Fin m → V) → ℝ) (j j' : Fin m) (a : V) :
    ∑ b, marg2 P j j' a b = marg1 P j a := by
  unfold marg2 marg1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_and]
  split_ifs <;> simp

/-! ### Theorem 6: the noncontextual fraction as the largest probability of return -/

/-- **Theorem 6, the converse.** A weighting `ν` of the returning paths below the model, at every
inner variable of which the model's two tables give the same weights, is part of a law of paths
for the model: the remainders `e i − ν_i` agree on the inner variables and are glued along the
path (`line_law`), and `ν` is added. So the law returns with probability at least the weight of
`ν`. -/
theorem below_returning {n : ℕ} {e : Fin n → V → V → ℝ}
    (hc : ∀ (i : Fin n) (h : i.val + 1 < n) b, ∑ a, e i a b = ∑ c, e ⟨i.val + 1, h⟩ b c)
    {ν : (Fin (n + 1) → V) → ℝ} (hν : BelowModel e ν) :
    ∃ P, PathLaw e P ∧ (∀ p, ν p ≤ P p) ∧ ∑ p, ν p ≤ ∑ p, returning P p := by
  obtain ⟨hν0, hνr, hνe⟩ := hν
  let r : Fin n → V → V → ℝ := fun i a b => e i a b - marg2 ν i.castSucc i.succ a b
  have hr0 : ∀ i a b, 0 ≤ r i a b := fun i a b => sub_nonneg.2 (hνe i a b)
  have hrc : ∀ (i : Fin n) (h : i.val + 1 < n) b, ∑ a, r i a b = ∑ c, r ⟨i.val + 1, h⟩ b c := by
    intro i h b
    simp only [r, Finset.sum_sub_distrib, sum_marg2, sum_marg2_right]
    have : (⟨i.val + 1, h⟩ : Fin n).castSucc = i.succ := Fin.ext rfl
    rw [hc i h b, this]
  obtain ⟨R, hR0, hRm⟩ := line_law r hr0 hrc
  refine ⟨fun p => R p + ν p, ⟨fun p => add_nonneg (hR0 p) (hν0 p), fun i a b => ?_⟩,
    fun p => le_add_of_nonneg_left (hR0 p), ?_⟩
  · have h1 := hRm i a b
    have : (∑ p, if p i.castSucc = a ∧ p i.succ = b then R p + ν p else 0) =
        (∑ p, if p i.castSucc = a ∧ p i.succ = b then R p else 0) +
          marg2 ν i.castSucc i.succ a b := by
      unfold marg2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [this, h1]
    simp [r]
  · unfold returning
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h
    · linarith [hR0 p]
    · have : ν p = 0 := by by_contra h'; exact h (hνr p h')
      rw [this]

/-- **Theorem 6.** For a model of a loop (tables that agree on the inner variables of the path),
the weights of the weightings of returning paths below the model are exactly the probabilities
of return of laws of paths for the model, or less: each law of paths gives one of the same
weight, and each weighting is reached or exceeded by a law of paths. So the largest of the
first, the noncontextual fraction, is the largest of the second. -/
theorem theorem6 {n : ℕ} {e : Fin n → V → V → ℝ}
    (hc : ∀ (i : Fin n) (h : i.val + 1 < n) b, ∑ a, e i a b = ∑ c, e ⟨i.val + 1, h⟩ b c) :
    (∀ P, PathLaw e P → ∃ ν, BelowModel e ν ∧ ∑ p, ν p = ∑ p, returning P p) ∧
      ∀ ν, BelowModel e ν → ∃ P, PathLaw e P ∧ ∑ p, ν p ≤ ∑ p, returning P p :=
  ⟨fun P hP => ⟨returning P, returning_below hP, rfl⟩,
    fun ν hν => by
      obtain ⟨P, hP, -, h⟩ := below_returning hc hν
      exact ⟨P, hP, h⟩⟩

end Line

/-! ### Proposition 5: models of a loop from channels -/

section Channels

omit [DecidableEq V]

/-- The product of the first `i` channels, as a matrix. -/
noncomputable def chain (K : ℕ → V → V → ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | i + 1 => chain K i * Matrix.of (K i)

lemma lottery_chain [DecidableEq V] (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ)
    (hπ : ∀ i y, π (i + 1) y = ∑ x, π i x * K i x y) (i : ℕ) :
    π i = Matrix.vecMul (π 0) (chain K i) := by
  induction i with
  | zero => simp [chain]
  | succ i ih =>
    funext y
    rw [hπ, chain, ← Matrix.vecMul_vecMul, ← ih]
    simp [Matrix.vecMul, dotProduct]

/-- **Proposition 5, the first statement in both directions.** Channels and lotteries carried
along them close into a model of the loop of `n + 1` contexts exactly when the product of the
channels leaves the first lottery in place. -/
theorem closes_iff [DecidableEq V] (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ)
    (hπ : ∀ i y, π (i + 1) y = ∑ x, π i x * K i x y) (n : ℕ) :
    (∀ y, ∑ x, π n x * K n x y = π 0 y) ↔ Matrix.vecMul (π 0) (chain K (n + 1)) = π 0 := by
  rw [← lottery_chain K π hπ (n + 1)]
  constructor
  · intro h; funext y; rw [hπ, h]
  · intro h y; rw [← hπ, h]

/-- **Proposition 5, every model arises from channels.** Non-negative tables `e i` along the
loop whose weights agree on shared variables are `π i x · K i x y`, with `π i` the weights of
`e i` on its first variable and `K i` channels (rows summing to one; `e i x y / π i x` where
`π i x > 0`, uniform elsewhere), and the lotteries are carried along the channels. -/
theorem model_channels [Nonempty V] (e : ℕ → V → V → ℝ) (he : ∀ i x y, 0 ≤ e i x y)
    (hc : ∀ i y, ∑ x, e i x y = ∑ z, e (i + 1) y z) :
    ∃ (K : ℕ → V → V → ℝ) (π : ℕ → V → ℝ), (∀ i x y, 0 ≤ K i x y) ∧ (∀ i x, ∑ y, K i x y = 1) ∧
      (∀ i x y, e i x y = π i x * K i x y) ∧ ∀ i y, π (i + 1) y = ∑ x, π i x * K i x y := by
  let π : ℕ → V → ℝ := fun i x => ∑ y, e i x y
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i x => Finset.sum_nonneg fun y _ => he i x y
  let K : ℕ → V → V → ℝ := fun i x y =>
    if π i x = 0 then 1 / Fintype.card V else e i x y / π i x
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hzero : ∀ i x y, π i x = 0 → e i x y = 0 := fun i x y h =>
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ => he i x z).1 h y (mem_univ y)
  have hfac : ∀ i x y, e i x y = π i x * K i x y := by
    intro i x y
    simp only [K]
    split_ifs with h
    · rw [h, zero_mul]; exact hzero i x y h
    · field_simp
  refine ⟨K, π, fun i x y => ?_, fun i x => ?_, hfac, fun i y => ?_⟩
  · simp only [K]; split_ifs
    · positivity
    · exact div_nonneg (he i x y) (hπ0 i x)
  · simp only [K]; split_ifs with h
    · simp [Finset.card_univ]
    · rw [← Finset.sum_div]; exact div_self h
  · simp only [← hfac]
    exact (hc i y).symm

end Channels

end LoopModels
