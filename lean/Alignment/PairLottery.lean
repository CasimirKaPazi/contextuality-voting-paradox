/-
  *The Pair Lottery* (`notes/alignment/pair-lottery.md`), Propositions 1 to 4.

  Setting. `M b x` is the margin of b over x as a share of the electorate, skew-symmetric (`Skew`).
  `ap M p b` is (Mp)_b − p_b, the entry of A p for A = M − I, and `sq p` is |p|². A *pair lottery* is a
  lottery p with (Mp)_b − p_b ≤ −|p|² for every b (`IsPairL`). For voters, `r v x` is the rank of x
  with voter v, smaller is better; `share r b x` is the share of voters who prefer b to x, `mrg r`
  the margins, and `defeat r p` is D(p), the largest over b of Σ_x p_x share(b, x).

  * `exists_pairL`, `pairL_unique`: **Proposition 2 (a)**. Existence is from the minimax theorem and
    needs no fixed point theorem: q·Ap − p·Ap = q·Mp − q·p + |p|² is convex in p and linear in q.
  * `defeat_le`, `defeat_eq`, `defeat_bound`: **Proposition 2 (b)**. D(p) ≤ (1 − |p|²)/2 for all rankings,
    also with ties, with equality for strict ones, and so at most (m − 1)/(2m).
  * `nearest_iff`, `full_support`, `sub_injective`: **Proposition 2 (c)**.
  * `meeting`, `motion_toward`: **Proposition 2 (d)**, the formula for the chance and the inequality by
    which the distance V falls. The convergence of the motion is in `PairMotion.lean`.
  * `prop1a`: **Proposition 1 (a)**, from the pair lottery; with ties.
  * `prop1b`: **Proposition 1 (b)**, one voter for each of the m rotations.
  * `prop1c`: **Proposition 1 (c)**.
  * `prop3a`, `prop3b`, `prop3c`, `prop3d`: **Proposition 3**.
  * `consistency`, `pareto`, `pareto_voters`, `key`, `odds`, `influence`, `influence_move`,
    `odds_voter`, `influence_voter`: **Proposition 4 (a) to (d)**, with the move of one voter in terms
    of the rankings.
-/
module

public import Mathlib
public import Symmetry.MaximalLotteries
public import Alignment.StrategyLottery

@[expose] public section

open Finset

namespace PairLottery

open ClonesMaximal MaximalLotteries StrategyLottery

variable {C : Type*} [Fintype C]

/-- (Mp)_b − p_b. -/
def ap (M : C → C → ℝ) (p : C → ℝ) (b : C) : ℝ := ∑ x, M b x * p x - p b

/-- |p|². -/
def sq (p : C → ℝ) : ℝ := ∑ x, p x ^ 2

/-- A lottery. -/
def IsLot (p : C → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- The pair lottery. -/
def IsPairL (M : C → C → ℝ) (p : C → ℝ) : Prop := IsLot p ∧ ∀ b, ap M p b ≤ -sq p

/-! ### The quadratic form -/

/-- z·Mz = 0. -/
lemma quad_zero {M : C → C → ℝ} (hM : Skew M) (z : C → ℝ) : ∑ b, z b * ∑ x, M b x * z x = 0 := by
  have h := inner_zero hM z
  have e : ∑ b, z b * ∑ x, M b x * z x = -∑ b, z b * ∑ a, z a * M a b := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_neg, ← sum_neg_distrib]
    exact congrArg _ (sum_congr rfl fun x _ => by rw [hM b x]; ring)
  rw [e, h, neg_zero]

/-- x·My = −y·Mx. -/
lemma bil_swap {M : C → C → ℝ} (hM : Skew M) (x y : C → ℝ) :
    ∑ b, x b * ∑ c, M b c * y c = -∑ b, y b * ∑ c, M b c * x c := by
  simp only [mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun c _ => by rw [hM c b]; ring

/-- p·Ap = −|p|². -/
lemma ap_self {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) : ∑ b, p b * ap M p b = -sq p := by
  have : ∑ b, p b * ap M p b = ∑ b, p b * ∑ x, M b x * p x - sq p := by
    unfold sq ap
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  rw [this, quad_zero hM, zero_sub]

/-- For every lottery q, q·Ap ≤ −|p|². -/
lemma ap_le {M : C → C → ℝ} {p q : C → ℝ} (hp : IsPairL M p) (hq : IsLot q) :
    ∑ b, q b * ap M p b ≤ -sq p := by
  calc ∑ b, q b * ap M p b ≤ ∑ b, q b * -sq p :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hp.2 b) (hq.1 b)
    _ = -sq p := by rw [← sum_mul, hq.2, one_mul]

/-- Equality holds wherever p_b > 0. -/
lemma ap_eq {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : IsPairL M p) {b : C} (hb : 0 < p b) :
    ap M p b = -sq p := by
  have h0 : ∑ b, p b * (-sq p - ap M p b) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [ap_self hM, ← sum_mul, hp.1.2, one_mul, sub_self]
  have h1 := (sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_nonneg (hp.1.1 b) (sub_nonneg.2 (hp.2 b))).1 h0 b (mem_univ b)
  have := (mul_eq_zero.1 h1).resolve_left hb.ne'
  linarith

/-! ### Proposition 4 (d) and (c), the inequality behind them -/

/-- For pair lotteries p of M and p' of M', |p' − p|² ≤ (p' − p)·(M' − M)p'. -/
theorem key {M M' : C → C → ℝ} (hM : Skew M) (hM' : Skew M') {p p' : C → ℝ}
    (hp : IsPairL M p) (hp' : IsPairL M' p') :
    ∑ b, (p' b - p b) ^ 2 ≤ ∑ b, (p' b - p b) * ∑ c, (M' b c - M b c) * p' c := by
  have h1 : ∑ b, p' b * ∑ c, M b c * p c - ∑ b, p b * p' b ≤ -sq p := by
    rw [← sum_sub_distrib]
    exact (sum_congr rfl fun b _ => by unfold ap; ring).trans_le (ap_le hp hp'.1)
  have h2 : ∑ b, p b * ∑ c, M' b c * p' c - ∑ b, p b * p' b ≤ -sq p' := by
    rw [← sum_sub_distrib]
    exact (sum_congr rfl fun b _ => by unfold ap; ring).trans_le (ap_le hp' hp.1)
  have h3 := bil_swap hM p p'
  have h4 := quad_zero hM p'
  have h5 := quad_zero hM' p'
  have e1 : ∑ b, (p' b - p b) ^ 2 = sq p' + sq p - 2 * ∑ b, p b * p' b := by
    unfold sq
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  have e2 : ∑ b, (p' b - p b) * ∑ c, (M' b c - M b c) * p' c =
      ∑ b, p' b * ∑ c, M' b c * p' c - ∑ b, p' b * ∑ c, M b c * p' c -
        ∑ b, p b * ∑ c, M' b c * p' c + ∑ b, p b * ∑ c, M b c * p' c := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [e1, e2, h3, h4, h5]
  linarith

/-! ### Proposition 2 (a) -/

lemma sq_convex (s : Set (C → ℝ)) (hs : Convex ℝ s) : ConvexOn ℝ s (sq (C := C)) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [sq, smul_eq_mul, mul_sum, Pi.add_apply, Pi.smul_apply]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have e : a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 = a * b * (x i - y i) ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    ring
  have := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))
  linarith

/-- **Proposition 2 (a)**, existence. -/
theorem exists_pairL [Nonempty C] {M : C → C → ℝ} (hM : Skew M) : ∃ p, IsPairL M p := by
  classical
  let f : (C → ℝ) → (C → ℝ) → ℝ := fun x y => ∑ b, y b * (ap M x b + sq x)
  have hf : ∀ x, ∀ y ∈ simplex C, f x y = ∑ i, x i * (∑ b, y b * M b i - y i) + sq x := by
    intro x y hy
    simp only [f, mul_add, sum_add_distrib, ← sum_mul, hy.2, one_mul, ap, mul_sub,
      sum_sub_distrib, mul_sum]
    congr 2
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have hsq : Continuous (sq (C := C)) := by unfold sq; fun_prop
  have hne : (simplex C).Nonempty :=
    ⟨fun _ => 1 / Fintype.card C, fun _ => by positivity, by simp [Finset.card_univ]⟩
  have hc := convex_simplex (α := C)
  have hk := isCompact_simplex (α := C)
  have hcont : ∀ y, Continuous fun x => f x y := fun y => by
    simp only [f, ap]
    fun_prop
  have hconv : ∀ y ∈ simplex C, ConvexOn ℝ (simplex C) fun x => f x y := fun y hy => by
    refine ((lin_convex (fun i => ∑ b, y b * M b i - y i) hc).1.add (sq_convex _ hc)).congr ?_
    intro x _
    exact (hf x y hy).symm
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := f) hne hc hk
    (fun y _ => (hcont y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y hy => (hconv y hy).quasiconvexOn)
    hc hne hk
    (fun x _ => (lin_cont _).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => (lin_convex _ hc).2.quasiconcaveOn)
  refine ⟨a, ha, fun j => ?_⟩
  have h1 := hab b hb (Pi.single j 1) ⟨fun i => by
    by_cases h : i = j <;> simp [h], by simp⟩
  have h0 : f b b = 0 := by
    simp only [f, mul_add, sum_add_distrib, ← sum_mul, hb.2, one_mul]
    rw [ap_self hM]; ring
  rw [h0] at h1
  simp only [f, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte] at h1
  linarith

/-- **Proposition 2 (a)**, uniqueness. -/
theorem pairL_unique {M : C → C → ℝ} (hM : Skew M) {p q : C → ℝ} (hp : IsPairL M p)
    (hq : IsPairL M q) : p = q := by
  have h := key hM hM hp hq
  simp only [sub_self, zero_mul, sum_const_zero, mul_zero] at h
  have h0 : ∑ b, (q b - p b) ^ 2 = 0 := le_antisymm h (sum_nonneg fun b _ => sq_nonneg _)
  funext b
  have := (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (q b - p b)).1 h0 b (mem_univ b)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

/-! ### Proposition 2 (c) -/

/-- **Proposition 2 (c)**: p is the pair lottery exactly when it is a lottery nearest to Mp. -/
theorem nearest_iff {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : IsLot p) :
    IsPairL M p ↔ ∀ q, IsLot q →
      ∑ b, (p b - ∑ x, M b x * p x) ^ 2 ≤ ∑ b, (q b - ∑ x, M b x * p x) ^ 2 := by
  classical
  have hexp : ∀ q : C → ℝ, ∑ b, (q b - ∑ x, M b x * p x) ^ 2 =
      ∑ b, (p b - ∑ x, M b x * p x) ^ 2 + ∑ b, (q b - p b) ^ 2 -
        2 * (∑ b, q b * ap M p b + sq p) := by
    intro q
    have : sq p = -∑ b, p b * ap M p b := by rw [ap_self hM, neg_neg]
    rw [this, ← sub_eq_add_neg, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold ap; ring
  constructor
  · intro h q hq
    rw [hexp q]
    have := ap_le h hq
    have := sum_nonneg fun b (_ : b ∈ univ) => sq_nonneg (q b - p b)
    linarith
  · refine fun h => ⟨hp, fun j => ?_⟩
    by_contra hlt
    push Not at hlt
    set A := ap M p j + sq p with hA
    have hA0 : 0 < A := by linarith
    set e : C → ℝ := Pi.single j 1 with he
    have he1 : ∑ b, e b = 1 := by simp [he]
    have he0 : ∀ b, 0 ≤ e b := fun b => by
      by_cases hb : b = j <;> simp [he, hb]
    have hej : ∑ b, e b * ap M p b = ap M p j := by
      simp [he, Pi.single_apply]
    set B := ∑ b, (e b - p b) ^ 2 with hB
    have hB0 : 0 ≤ B := sum_nonneg fun b _ => sq_nonneg _
    -- on the way from p to the vertex j the distance falls at first
    have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * A ≤ t * B := by
      intro t ht ht1
      have hq : IsLot fun b => (1 - t) * p b + t * e b :=
        ⟨fun b => add_nonneg (mul_nonneg (by linarith) (hp.1 b)) (mul_nonneg ht.le (he0 b)), by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, he1]; ring⟩
      have h1 := h _ hq
      rw [hexp fun b => (1 - t) * p b + t * e b] at h1
      have e1 : ∑ b, ((1 - t) * p b + t * e b - p b) ^ 2 = t ^ 2 * B := by
        rw [hB, mul_sum]; exact sum_congr rfl fun b _ => by ring
      have e2 : ∑ b, ((1 - t) * p b + t * e b) * ap M p b = -(1 - t) * sq p + t * ap M p j := by
        rw [← hej, neg_mul, ← mul_neg, ← ap_self hM p, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun b _ => by ring
      rw [e1, e2] at h1
      have : t * (2 * A) ≤ t * (t * B) := by rw [hA]; nlinarith
      exact le_of_mul_le_mul_left this ht
    have hd : 0 < A + B + 1 := by linarith
    have h2 := hstep (A / (A + B + 1)) (div_pos hA0 hd) ((div_le_one hd).2 (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ hd] at h2
    nlinarith

/-- I − M is injective. -/
theorem sub_injective {M : C → C → ℝ} (hM : Skew M) {z : C → ℝ}
    (hz : ∀ b, z b - ∑ x, M b x * z x = 0) : z = 0 := by
  have h : ∑ b, z b ^ 2 = 0 := by
    have h1 := quad_zero hM z
    rw [← h1]
    exact sum_congr rfl fun b _ => by rw [← sub_eq_zero.1 (hz b)]; ring
  funext b
  exact pow_eq_zero_iff (two_ne_zero) |>.1
    ((sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (z b)).1 h b (mem_univ b))

/-- **Proposition 2 (c)**, full support: (I − M)p = |p|² 1, so p is |p|² times the solution y of
    (I − M)y = 1. -/
theorem full_support {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : IsPairL M p)
    (hpos : ∀ b, 0 < p b) :
    (∀ b, p b - ∑ x, M b x * p x = sq p) ∧
      ∀ y : C → ℝ, (∀ b, y b - ∑ x, M b x * y x = 1) → ∀ b, p b = sq p * y b := by
  have h1 : ∀ b, p b - ∑ x, M b x * p x = sq p := fun b => by
    have := ap_eq hM hp (hpos b)
    unfold ap at this
    linarith
  refine ⟨h1, fun y hy b => ?_⟩
  have := sub_injective hM (z := fun b => p b - sq p * y b) fun b => by
    have e : ∑ x, M b x * (p x - sq p * y x) =
        ∑ x, M b x * p x - sq p * ∑ x, M b x * y x := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e]
    have h2 := h1 b
    have h3 := hy b
    linear_combination h2 - sq p * h3
  have := congrFun this b
  simp only [Pi.zero_apply] at this
  linarith

/-! ### Proposition 2 (d), the urn with two different draws -/

/-- The chance that the favourite of two different draws is a. -/
theorem meeting [DecidableEq C] {M : C → C → ℝ} (hM : Skew M) {μ : C → ℝ} (hμ : IsLot μ) (a : C) :
    ∑ b ∈ univ.erase a, 2 * μ a * μ b / (1 - sq μ) * ((1 + M a b) / 2) =
      μ a * (1 - μ a + ∑ x, M a x * μ x) / (1 - sq μ) := by
  have h0 : M a a = 0 := by have := hM a a; linarith
  have e1 : ∑ b ∈ univ.erase a, 2 * μ a * μ b / (1 - sq μ) * ((1 + M a b) / 2) =
      μ a / (1 - sq μ) * ∑ b ∈ univ.erase a, (μ b + M a b * μ b) := by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  have e2 := add_sum_erase univ (fun b => μ b + M a b * μ b) (mem_univ a)
  have e3 : ∑ x, (μ x + M a x * μ x) = 1 + ∑ x, M a x * μ x := by rw [sum_add_distrib, hμ.2]
  rw [e3, h0] at e2
  rw [e1, show ∑ b ∈ univ.erase a, (μ b + M a b * μ b) = 1 - μ a + ∑ x, M a x * μ x by linarith]
  ring

/-- (p − μ)·Aμ ≥ |p − μ|² for the pair lottery p and every lottery μ. -/
theorem motion_toward {M : C → C → ℝ} (hM : Skew M) {p μ : C → ℝ} (hp : IsPairL M p)
    (hμ : IsLot μ) : ∑ b, (p b - μ b) ^ 2 ≤ ∑ b, (p b - μ b) * ap M μ b := by
  have h1 := ap_le hp hμ
  have h2 := ap_self hM μ
  have h3 := bil_swap hM p μ
  have e1 : ∑ b, (p b - μ b) ^ 2 = sq p + sq μ - 2 * ∑ b, p b * μ b := by
    unfold sq
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  have e2 : ∑ b, μ b * ap M p b = ∑ b, μ b * ∑ x, M b x * p x - ∑ b, p b * μ b := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun b _ => by unfold ap; ring
  have e3 : ∑ b, (p b - μ b) * ap M μ b =
      ∑ b, p b * ∑ x, M b x * μ x - ∑ b, p b * μ b - ∑ b, μ b * ap M μ b := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold ap; ring
  rw [e1, e3, h2, h3]
  linarith

/-! ### Voters: the defeat share -/

section Voters

variable {V : Type*} [Fintype V]

/-- The share of voters who prefer b to x. -/
noncomputable def share (r : V → C → ℕ) (b x : C) : ℝ :=
  ((univ.filter fun v => r v b < r v x).card : ℝ) / Fintype.card V

/-- The margin of b over x as a share of the electorate. -/
noncomputable def mrg (r : V → C → ℕ) (b x : C) : ℝ := (mg r b x : ℝ) / Fintype.card V

omit [Fintype C] in
lemma mrg_skew (r : V → C → ℕ) : Skew (mrg r) := fun a b => by
  unfold mrg; rw [mg_anti r a b]; push_cast; ring

omit [Fintype C] in
lemma mrg_eq (r : V → C → ℕ) (b x : C) : mrg r b x = share r b x - share r x b := by
  unfold mrg share mg; push_cast; ring

omit [Fintype C] in
lemma share_self (r : V → C → ℕ) (b : C) : share r b b = 0 := by simp [share]

omit [Fintype C] in
lemma share_add_le [Nonempty V] (r : V → C → ℕ) (b x : C) : share r b x + share r x b ≤ 1 := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold share
  rw [← add_div, div_le_one hV]
  have h : Disjoint (univ.filter fun v => r v b < r v x) (univ.filter fun v => r v x < r v b) := by
    rw [disjoint_filter]; intro v _ h1 h2; omega
  have := (card_union_of_disjoint h).symm.trans_le (card_le_univ _)
  exact_mod_cast this

omit [Fintype C] in
lemma share_add [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {b x : C}
    (h : b ≠ x) : share r b x + share r x b = 1 := by
  classical
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := StrategyLottery.count hr h
  have h2 := StrategyLottery.count hr h.symm
  have h3 : (mg r x b : ℝ) = -mg r b x := by rw [mg_anti r x b]; push_cast; ring
  unfold share
  rw [← add_div, h1, h2, h3, div_eq_one_iff_eq hV]
  ring

/-- The expected share of voters who prefer b to the candidate drawn. -/
noncomputable def against (r : V → C → ℕ) (p : C → ℝ) (b : C) : ℝ := ∑ x, p x * share r b x

/-- The defeat share D(p). -/
noncomputable def defeat [Nonempty C] (r : V → C → ℕ) (p : C → ℝ) : ℝ :=
  univ.sup' univ_nonempty (against r p)

lemma against_diff (r : V → C → ℕ) {p : C → ℝ} (hp : IsLot p) (b : C) :
    (1 + ap (mrg r) p b) / 2 - against r p b =
      ∑ x, p x * ((1 - share r b x - share r x b) / 2) - p b / 2 := by
  have h1 : (1 : ℝ) = ∑ x, p x := hp.2.symm
  have e : (1 + ap (mrg r) p b) / 2 = ∑ x, p x * ((1 + mrg r b x) / 2) - p b / 2 := by
    unfold ap
    have : ∑ x, p x * ((1 + mrg r b x) / 2) = (∑ x, p x + ∑ x, mrg r b x * p x) / 2 := by
      rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun x _ => by ring
    rw [this, ← h1]; ring
  rw [e, against, sub_right_comm, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by rw [mrg_eq]; ring

lemma against_le [Nonempty V] (r : V → C → ℕ) {p : C → ℝ} (hp : IsLot p) (b : C) :
    against r p b ≤ (1 + ap (mrg r) p b) / 2 := by
  have h := against_diff r hp b
  have h1 : p b / 2 ≤ ∑ x, p x * ((1 - share r b x - share r x b) / 2) := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x =>
      p x * ((1 - share r b x - share r x b) / 2)) (fun x _ => ?_) (mem_univ b))
    · simp only [share_self]; ring
    · have := share_add_le r b x
      exact mul_nonneg (hp.1 x) (by linarith)
  linarith

lemma against_eq [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ}
    (hp : IsLot p) (b : C) : against r p b = (1 + ap (mrg r) p b) / 2 := by
  classical
  have h := against_diff r hp b
  have h1 : ∑ x, p x * ((1 - share r b x - share r x b) / 2) = p b / 2 := by
    rw [sum_eq_single b]
    · simp only [share_self]; ring
    · intro x _ hx
      have := share_add hr (Ne.symm hx)
      rw [show 1 - share r b x - share r x b = 0 by linarith]; ring
    · exact fun h => absurd (mem_univ b) h
  linarith

/-- **Proposition 2 (b)**, for all rankings. -/
theorem defeat_le [Nonempty V] [Nonempty C] (r : V → C → ℕ) {p : C → ℝ}
    (hp : IsPairL (mrg r) p) : defeat r p ≤ (1 - sq p) / 2 := by
  refine sup'_le _ _ fun b _ => (against_le r hp.1 b).trans ?_
  have := hp.2 b
  linarith

/-- **Proposition 2 (b)**, for strict rankings: half the chance that two draws differ. -/
theorem defeat_eq [Nonempty V] [Nonempty C] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v))
    {p : C → ℝ} (hp : IsPairL (mrg r) p) : defeat r p = (1 - sq p) / 2 := by
  refine le_antisymm (defeat_le r hp) ?_
  obtain ⟨b, hb⟩ : ∃ b, 0 < p b := by
    by_contra hno
    push Not at hno
    have := sum_nonpos fun b (_ : b ∈ univ) => hno b
    rw [hp.1.2] at this
    linarith
  have h := against_eq hr hp.1 b
  rw [ap_eq (mrg_skew r) hp hb] at h
  have : against r p b ≤ defeat r p := le_sup' (against r p) (mem_univ b)
  linarith

omit [Fintype C] in
lemma sq_ge [Fintype C] [Nonempty C] {p : C → ℝ} (hp : IsLot p) :
    1 / (Fintype.card C : ℝ) ≤ sq p := by
  have hm : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset C)) (f := p)
  rw [hp.2, card_univ] at h
  rw [div_le_iff₀ hm]
  unfold sq
  linarith

/-- The bound (m − 1)/(2m) for the pair lottery. -/
theorem defeat_bound [Nonempty V] [Nonempty C] (r : V → C → ℕ) {p : C → ℝ}
    (hp : IsPairL (mrg r) p) :
    defeat r p ≤ ((Fintype.card C : ℝ) - 1) / (2 * Fintype.card C) := by
  have hm : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h1 := defeat_le r hp
  have h2 := sq_ge hp.1
  have e : ((Fintype.card C : ℝ) - 1) / (2 * Fintype.card C) =
      (1 - 1 / (Fintype.card C : ℝ)) / 2 := by field_simp
  rw [e]
  linarith

/-- **Proposition 1 (a).** -/
theorem prop1a [Nonempty V] [Nonempty C] (r : V → C → ℕ) :
    ∃ p, IsLot p ∧ defeat r p ≤ ((Fintype.card C : ℝ) - 1) / (2 * Fintype.card C) := by
  obtain ⟨p, hp⟩ := exists_pairL (mrg_skew r)
  exact ⟨p, hp.1, defeat_bound r hp⟩

end Voters

/-- **Proposition 1 (b).** For the m rotations of one ranking, one voter each, every lottery has a
    defeat share of at least (m − 1)/(2m). -/
theorem prop1b {m : ℕ} [NeZero m] {p : Fin m → ℝ} (hp : IsLot p) :
    ((m : ℝ) - 1) / (2 * m) ≤ defeat (fun (i x : Fin m) => ((x - i : Fin m) : ℕ)) p := by
  set r : Fin m → Fin m → ℕ := fun i x => ((x - i : Fin m) : ℕ) with hr
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  -- every candidate has on average (m − 1)/2 candidates above it
  have hcol : ∀ x, ∑ b, share r b x = ((m : ℝ) - 1) / 2 := by
    intro x
    have h1 : ∀ i, (univ.filter fun b => r i b < r i x).card = ((x - i : Fin m) : ℕ) := by
      intro i
      rw [← Fin.card_Iio (x - i)]
      refine card_bij (fun b _ => b - i) (fun b hb => ?_) (fun b _ c _ h => ?_) fun c hc => ?_
      · rw [mem_Iio, Fin.lt_def]; exact (mem_filter.1 hb).2
      · exact sub_left_injective h
      · refine ⟨c + i, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
        simp only [hr, add_sub_cancel_right]
        exact Fin.lt_def.1 (mem_Iio.1 hc)
    have h2 : ∑ b, (univ.filter fun i => r i b < r i x).card =
        ∑ i, (univ.filter fun b => r i b < r i x).card := by
      simp only [card_filter]; exact sum_comm
    have h3 : ∑ i : Fin m, ((x - i : Fin m) : ℕ) = ∑ j : Fin m, (j : ℕ) :=
      (Equiv.subLeft x).sum_comp fun j : Fin m => (j : ℕ)
    have h4 : (∑ j : Fin m, (j : ℕ)) * 2 = m * (m - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => j) m, sum_range_id_mul_two]
    have h5 : ((∑ b, (univ.filter fun i => r i b < r i x).card : ℕ) : ℝ) * 2 = m * (m - 1) := by
      rw [h2, sum_congr rfl fun i _ => h1 i, h3]
      have : ((∑ j : Fin m, (j : ℕ) : ℕ) : ℝ) * 2 = (m * (m - 1 : ℕ) : ℕ) := by exact_mod_cast h4
      rw [this, Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne m)), Nat.cast_one]
    unfold share
    rw [← sum_div, Fintype.card_fin, ← Nat.cast_sum, div_eq_div_iff hm.ne' two_ne_zero, h5]
    ring
  have htotal : ∑ b, against r p b = ((m : ℝ) - 1) / 2 := by
    unfold against
    rw [sum_comm]
    simp only [← mul_sum, hcol, ← sum_mul, hp.2, one_mul]
  have hle : ∑ b, against r p b ≤ m * defeat r p := by
    have := sum_le_card_nsmul univ (against r p) (defeat r p) fun b hb => le_sup' (against r p) hb
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [htotal] at hle
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Proposition 1 (c).** Two candidates, a share s prefers a, and a has the chance x: the
    challenger a has (1 − x)s and the challenger b has x(1 − s). The larger is least at x = s. -/
theorem prop1c {s x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    s * (1 - s) ≤ max ((1 - x) * s) (x * (1 - s)) ∧
      (max ((1 - x) * s) (x * (1 - s)) = s * (1 - s) ↔ x = s) := by
  have hcase : x < s → s * (1 - s) < (1 - x) * s := fun h => by nlinarith
  have hcase' : s < x → s * (1 - s) < x * (1 - s) := fun h => by nlinarith
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy x s with h | h | h
    · exact (hcase h).le.trans (le_max_left _ _)
    · subst h; exact (le_max_right _ _)
    · exact (hcase' h).le.trans (le_max_right _ _)
  · rcases lt_trichotomy x s with h' | h' | h'
    · exact absurd h ((hcase h').trans_le (le_max_left _ _)).ne'
    · exact h'
    · exact absurd h ((hcase' h').trans_le (le_max_right _ _)).ne'
  · subst h; rw [mul_comm (1 - x) x, max_self]

/-! ### Proposition 3 -/

/-- **Proposition 3 (a).** Two candidates, the first preferred by the share s: the random ballot. -/
theorem prop3a {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    IsPairL ![![0, 2 * s - 1], ![1 - 2 * s, 0]] ![s, 1 - s] := by
  refine ⟨⟨fun a => ?_, by simp⟩, fun b => ?_⟩
  · fin_cases a <;> simp [h0, h1]
  · fin_cases b <;> simp [ap, sq, Fin.sum_univ_two] <;> nlinarith

/-- **Proposition 3 (b).** The rotations abc, bca, cab with the shares α, β, γ: the random ballot. -/
theorem prop3b {α β γ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (h : α + β + γ = 1) :
    IsPairL ![![0, 1 - 2 * β, 2 * α - 1], ![2 * β - 1, 0, 1 - 2 * γ], ![1 - 2 * α, 2 * γ - 1, 0]]
      ![α, β, γ] := by
  obtain rfl : γ = 1 - α - β := by linarith
  refine ⟨⟨fun a => ?_, by simp [Fin.sum_univ_three]⟩, fun b => ?_⟩
  · fin_cases a
    · exact ha
    · exact hb
    · exact hc
  · fin_cases b <;> simp [ap, sq, Fin.sum_univ_three] <;> nlinarith

/-- The margins of one candidate, `none`, that is ahead of each of the others by d, the others level. -/
def ahead {X : Type*} (d : ℝ) : Option X → Option X → ℝ
  | none, some _ => d
  | some _, none => -d
  | _, _ => 0

/-- **Proposition 3 (c).** The chance of the one ahead is 1/m + (1 − 1/m) d, with m − 1 others. -/
theorem prop3c {X : Type*} [Fintype X] [Nonempty X] {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    IsPairL (ahead (X := X) d) fun a => a.elim
      (1 / ((Fintype.card X : ℝ) + 1) + (1 - 1 / ((Fintype.card X : ℝ) + 1)) * d)
      fun _ => (1 - d) / ((Fintype.card X : ℝ) + 1) := by
  have hk : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  set k : ℝ := (Fintype.card X : ℝ) with hkdef
  have hk1 : (k + 1) ≠ 0 := by linarith
  have e : 1 / (k + 1) + (1 - 1 / (k + 1)) * d = (1 + k * d) / (k + 1) := by field_simp; ring
  have hsq : sq (fun a : Option X => a.elim (1 / (k + 1) + (1 - 1 / (k + 1)) * d)
      fun _ => (1 - d) / (k + 1)) = (1 + k * d ^ 2) / (k + 1) := by
    simp only [sq, Fintype.sum_option, Option.elim_none, Option.elim_some, sum_const, card_univ,
      nsmul_eq_mul, ← hkdef, e]
    field_simp; ring
  refine ⟨⟨fun a => ?_, ?_⟩, fun b => ?_⟩
  · cases a with
    | none => simp only [Option.elim_none, e]; positivity
    | some x => exact div_nonneg (by linarith) (by linarith)
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, sum_const, card_univ,
      nsmul_eq_mul, ← hkdef, e]
    field_simp; ring
  · rw [hsq]
    refine le_of_eq ?_
    cases b with
    | none =>
      simp only [ap, ahead, Fintype.sum_option, Option.elim_none, Option.elim_some, sum_const,
        card_univ, nsmul_eq_mul, ← hkdef, e]
      field_simp; ring
    | some x =>
      simp only [ap, ahead, Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul,
        sum_const_zero, e]
      field_simp; ring

/-- **Proposition 3 (d).** A candidate that is ahead of every other by the whole electorate, as one
    ranked first by everyone is, has chance one. -/
theorem prop3d [DecidableEq C] {M : C → C → ℝ} (hM : Skew M) {a : C} (ha : ∀ b, b ≠ a → M a b = 1) :
    IsPairL M (Pi.single a 1) := by
  refine ⟨⟨fun b => by by_cases h : b = a <;> simp [h], by simp⟩, fun b => le_of_eq ?_⟩
  have h0 : M a a = 0 := by have := hM a a; linarith
  have hsq : sq (Pi.single a (1 : ℝ)) = 1 := by
    unfold sq
    rw [sum_eq_single a] <;> simp +contextual
  have hs : ∑ x, M b x * (Pi.single a (1 : ℝ) : C → ℝ) x = M b a := by
    simp [Pi.single_apply]
  rw [ap, hsq, hs]
  by_cases h : b = a
  · subst h; simp [h0]
  · rw [hM b a, ha b h]; simp [h]

/-! ### Proposition 4 -/

/-- **Proposition 4 (a), consistency.** The margins of a union are the weighted average of the
    margins of the parts. -/
theorem consistency {M M' : C → C → ℝ} {p : C → ℝ} (h : IsPairL M p) (h' : IsPairL M' p) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1) : IsPairL (fun b x => w * M b x + (1 - w) * M' b x) p := by
  refine ⟨h.1, fun b => ?_⟩
  have e : ap (fun b x => w * M b x + (1 - w) * M' b x) p b = w * ap M p b + (1 - w) * ap M' p b := by
    have : ∑ x, (w * M b x + (1 - w) * M' b x) * p x =
        w * ∑ x, M b x * p x + (1 - w) * ∑ x, M' b x * p x := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    simp only [ap, this]; ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left (h.2 b) h0
  have h3 := mul_le_mul_of_nonneg_left (h'.2 b) (sub_nonneg.2 h1)
  linarith

/-- **Proposition 4 (b), Pareto**, for margins. -/
theorem pareto {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : IsPairL M p) {a b : C}
    (hab : M a b = 1) (hx : ∀ x, x ≠ a → x ≠ b → M b x ≤ M a x) : p b = 0 := by
  classical
  by_contra hne
  have hb : 0 < p b := lt_of_le_of_ne (hp.1.1 b) (Ne.symm hne)
  have hne' : a ≠ b := by
    rintro rfl
    have := hM a a; linarith
  have h1 := ap_eq hM hp hb
  have h2 := hp.2 a
  have haa : M a a = 0 := by have := hM a a; linarith
  have hbb : M b b = 0 := by have := hM b b; linarith
  have hba : M b a = -1 := by rw [hM b a, hab]
  have h3 : p a + p b ≤ ∑ x, (M a x - M b x) * p x := by
    calc p a + p b = ∑ x ∈ {a, b}, (M a x - M b x) * p x := by
          rw [sum_pair hne', haa, hba, hab, hbb]; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ hx' => by
          simp only [mem_insert, mem_singleton, not_or] at hx'
          exact mul_nonneg (sub_nonneg.2 (hx x hx'.1 hx'.2)) (hp.1.1 x)
  simp only [sub_mul, sum_sub_distrib] at h3
  unfold ap at h1 h2
  linarith

/-- **Proposition 4 (b)** for voters: a candidate whom all rank below another has chance zero. -/
theorem pareto_voters {V : Type*} [Fintype V] [Nonempty V] (r : V → C → ℕ) {p : C → ℝ}
    (hp : IsPairL (mrg r) p) {a b : C} (hab : ∀ v, r v a < r v b) : p b = 0 := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmono : ∀ x, share r b x ≤ share r a x ∧ share r x a ≤ share r x b := fun x => by
    unfold share
    constructor <;> refine div_le_div_of_nonneg_right ?_ hV.le <;>
      refine Nat.cast_le.2 (card_le_card fun v hv => ?_) <;>
      rw [mem_filter] at hv ⊢ <;> refine ⟨hv.1, ?_⟩ <;> have := hab v <;> omega
  refine pareto (a := a) (mrg_skew r) hp ?_ fun x _ _ => ?_
  · rw [mrg_eq]
    have h1 : share r a b = 1 := by
      unfold share
      rw [filter_true_of_mem fun v _ => hab v, card_univ, div_self hV.ne']
    have h2 : share r b a = 0 := by
      unfold share
      rw [filter_false_of_mem fun v _ => by have := hab v; omega]; simp
    rw [h1, h2, sub_zero]
  · rw [mrg_eq, mrg_eq]
    have := hmono x
    linarith

/-- **Proposition 4 (d), bounded influence**: |p' − p| ≤ |(M' − M)p'|. -/
theorem influence {M M' : C → C → ℝ} (hM : Skew M) (hM' : Skew M') {p p' : C → ℝ}
    (hp : IsPairL M p) (hp' : IsPairL M' p') :
    ∑ b, (p' b - p b) ^ 2 ≤ ∑ b, (∑ c, (M' b c - M b c) * p' c) ^ 2 := by
  have h1 := key hM hM' hp hp'
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun b => p' b - p b)
    fun b => ∑ c, (M' b c - M b c) * p' c
  set t := ∑ b, (p' b - p b) ^ 2
  set u := ∑ b, (p' b - p b) * ∑ c, (M' b c - M b c) * p' c
  have ht : 0 ≤ t := sum_nonneg fun b _ => sq_nonneg _
  rcases ht.eq_or_lt with h | h
  · rw [← h]; exact sum_nonneg fun b _ => sq_nonneg _
  · have : t * t ≤ t * ∑ b, (∑ c, (M' b c - M b c) * p' c) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this h

/-- The margins change by δ in favour of b against a, and nowhere else. -/
structure Shift (M M' : C → C → ℝ) (a b : C) (δ : ℝ) : Prop where
  ne : a ≠ b
  up : M' b a = M b a + δ
  down : M' a b = M a b - δ
  same : ∀ x y, ¬(x = a ∧ y = b) → ¬(x = b ∧ y = a) → M' x y = M x y

lemma shift_row [DecidableEq C] {M M' : C → C → ℝ} {a b : C} {δ : ℝ} (h : Shift M M' a b δ)
    (q : C → ℝ) (y : C) : ∑ c, (M' y c - M y c) * q c =
      if y = b then δ * q a else if y = a then -(δ * q b) else 0 := by
  split_ifs with hb ha
  · subst hb
    rw [sum_eq_single a (fun c _ hc => by rw [h.same y c (fun e => h.ne e.1.symm) fun e => hc e.2]; ring)
      fun hn => absurd (mem_univ a) hn, h.up]; ring
  · subst ha
    rw [sum_eq_single b (fun c _ hc => by rw [h.same y c (fun e => hc e.2) fun e => hb e.1]; ring)
      fun hn => absurd (mem_univ b) hn, h.down]; ring
  · exact sum_eq_zero fun c _ => by rw [h.same y c (fun e => ha e.1) fun e => hb e.1]; ring

/-- **Proposition 4 (c), odds**: δ(p_a p'_b − p_b p'_a) ≥ |p' − p|². -/
theorem odds {M M' : C → C → ℝ} (hM : Skew M) (hM' : Skew M') {p p' : C → ℝ}
    (hp : IsPairL M p) (hp' : IsPairL M' p') {a b : C} {δ : ℝ} (h : Shift M M' a b δ) :
    ∑ x, (p' x - p x) ^ 2 ≤ δ * (p a * p' b - p b * p' a) := by
  classical
  refine (key hM hM' hp hp').trans (le_of_eq ?_)
  simp only [shift_row h]
  rw [← sum_subset (subset_univ {a, b}) fun x _ hx => ?_, sum_pair h.ne]
  · rw [ite_eq_right h.ne, ite_eq_left rfl, ite_eq_left rfl]; ring
  · simp only [mem_insert, mem_singleton, not_or] at hx
    rw [ite_eq_right hx.2, ite_eq_right hx.1, mul_zero]

/-- **Proposition 4 (d)** for one such change: the lottery moves by at most δ. -/
theorem influence_move {M M' : C → C → ℝ} (hM : Skew M) (hM' : Skew M') {p p' : C → ℝ}
    (hp : IsPairL M p) (hp' : IsPairL M' p') {a b : C} {δ : ℝ} (h : Shift M M' a b δ) :
    ∑ x, (p' x - p x) ^ 2 ≤ δ ^ 2 := by
  classical
  refine (influence hM hM' hp hp').trans ?_
  simp only [shift_row h]
  rw [← sum_subset (subset_univ {a, b}) fun x _ hx => ?_, sum_pair h.ne]
  · rw [ite_eq_right h.ne, ite_eq_left rfl, ite_eq_left rfl]
    have h1 : p' a + p' b ≤ 1 := by
      rw [← hp'.1.2, ← sum_pair h.ne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp'.1.1 x
    have ha := hp'.1.1 a
    have hb := hp'.1.1 b
    have h2 : p' a ^ 2 + p' b ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)]
  · simp only [mem_insert, mem_singleton, not_or] at hx
    rw [ite_eq_right hx.2, ite_eq_right hx.1]; ring

section Move

variable {V : Type*} [Fintype V]

/-- Voter v moves b up one place, past a: the two change sides, and every other comparison stays. -/
structure MovesUp (r r' : V → C → ℕ) (v : V) (a b : C) : Prop where
  others : ∀ w, w ≠ v → r' w = r w
  before : r v a < r v b
  after : r' v b < r' v a
  same : ∀ x y, ¬(x = a ∧ y = b) → ¬(x = b ∧ y = a) → (r' v x < r' v y ↔ r v x < r v y)

omit [Fintype C] in
lemma mg_sum (r : V → C → ℕ) (x y : C) : (mg r x y : ℝ) =
    ∑ v, ((if r v x < r v y then (1 : ℝ) else 0) - if r v y < r v x then 1 else 0) := by
  unfold mg
  rw [sum_sub_distrib]
  push_cast
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

omit [Fintype C] in
lemma movesUp_shift {r r' : V → C → ℕ} {v : V} {a b : C} (h : MovesUp r r' v a b) :
    Shift (mrg r) (mrg r') a b (2 / Fintype.card V) := by
  classical
  -- only the term of v changes
  have hd : ∀ x y, (mg r' x y : ℝ) - mg r x y =
      ((if r' v x < r' v y then (1 : ℝ) else 0) - if r' v y < r' v x then 1 else 0) -
        ((if r v x < r v y then (1 : ℝ) else 0) - if r v y < r v x then 1 else 0) := by
    intro x y
    rw [mg_sum, mg_sum, ← sum_sub_distrib]
    exact sum_eq_single v (fun w _ hw => by rw [h.others w hw]; ring)
      fun hn => absurd (mem_univ v) hn
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ h.before
  have h1 := h.before
  have h2 := h.after
  refine ⟨hne, ?_, ?_, fun x y hx hy => ?_⟩
  · have e := hd b a
    rw [ite_eq_left h2, ite_eq_right h2.not_gt, ite_eq_right h1.not_gt, ite_eq_left h1] at e
    unfold mrg
    rw [← add_div]; congr 1; linarith
  · have e := hd a b
    rw [ite_eq_right h2.not_gt, ite_eq_left h2, ite_eq_left h1, ite_eq_right h1.not_gt] at e
    unfold mrg
    rw [← sub_div]; congr 1; linarith
  · have e := hd x y
    simp only [h.same x y hx hy, h.same y x (fun e => hy ⟨e.2, e.1⟩) fun e => hx ⟨e.2, e.1⟩,
      sub_self] at e
    unfold mrg
    congr 1; linarith

/-- **Proposition 4 (c)** for voters: the odds of b against a do not fall. -/
theorem odds_voter {r r' : V → C → ℕ} {v : V} {a b : C} (h : MovesUp r r' v a b) {p p' : C → ℝ}
    (hp : IsPairL (mrg r) p) (hp' : IsPairL (mrg r') p') :
    ∑ x, (p' x - p x) ^ 2 ≤ 2 / Fintype.card V * (p a * p' b - p b * p' a) ∧
      p b * p' a ≤ p a * p' b := by
  have h1 := odds (mrg_skew r) (mrg_skew r') hp hp' (movesUp_shift h)
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨v⟩
  refine ⟨h1, ?_⟩
  have h2 := (sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (p' x - p x)).trans h1
  have := nonneg_of_mul_nonneg_right h2 (div_pos two_pos hV)
  linarith

/-- **Proposition 4 (d)** for voters: one such move shifts the lottery by at most 2/n. -/
theorem influence_voter {r r' : V → C → ℕ} {v : V} {a b : C} (h : MovesUp r r' v a b) {p p' : C → ℝ}
    (hp : IsPairL (mrg r) p) (hp' : IsPairL (mrg r') p') :
    √(∑ x, (p' x - p x) ^ 2) ≤ 2 / Fintype.card V := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  exact influence_move (mrg_skew r) (mrg_skew r') hp hp' (movesUp_shift h)

end Move

end PairLottery
