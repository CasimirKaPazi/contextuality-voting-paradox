/-
  *An Urn with K Draws* (`notes/alignment/urn-with-samples.md`), Propositions 1 to 3.

  Setting. `r v x` is the rank of x with voter v, smaller is better, rankings strict. K names are drawn
  from a lottery p; n = K − 1 is the number of the others. `pr p d` is the chance of the draws
  d : Fin n → C. `fav u p n a` is the chance that a is the favourite, with ranks u, among n draws, and
  `win u p n a` the chance of winning for one who names a against n draws, shared equally with the draws
  that name a too. `FF r p n a` and `WW r p n a` are the averages over the voters.

  * `fav_eq`: the favourite among n draws is a with the chance (w + p_a)^n − w^n, w the weight below a.
  * `fav_win`, `prop1a`, `total_win`, `motion`: **Proposition 1 (a)**, F_K(p)_a = K p_a W_a(p), by asking
    which of the K draws that name a is counted as the winner, and so Σ p_a W_a = 1/K and the motion
    μ_a (K W_a − 1). `binomial`: the identity for the binomial sum in the note's proof.
  * `IsEq`, `prop1b`, `rests`: **Proposition 1 (b)**. W_a ≤ 1/K for every a says that no lottery wins more
    often against p than p does; such a p rests.
  * `prop2a`: **Proposition 2 (a)**: for K = 2 these are the maximal lotteries.
  * `prop2b`: **Proposition 2 (b)**: K − 1 draws from p are a stable lottery.
  * `prop2c`, `prop2c_note`, `prop2c_dist`: **Proposition 2 (c)**, in a stronger form: p_a ≥ t_a − 1/K for
    every K, t_a the share of first places, so p_a is within (m − 1)/K of t_a with m alternatives; and
    the bound of the note.
  * `prop3a`, `prop3b`, `prop3c`: **Proposition 3**, a random number of draws.

  Not here: existence of an equilibrium for K ≥ 3 (Nash's theorem); for K = 2 it is
  `MaximalLotteries.exists_maxL`. Nothing about the urn with λ < 1 or about attraction.
-/
module

public import Mathlib
public import Alignment.PairLottery

@[expose] public section

open Finset

namespace UrnDraws

open ClonesMaximal StrategyLottery PairLottery

variable {C : Type*} [Fintype C] [DecidableEq C]

/-! ### One voter -/

/-- The chance of the draws d. -/
def pr (p : C → ℝ) {n : ℕ} (d : Fin n → C) : ℝ := ∏ i, p (d i)

/-- How many of the draws are a. -/
def num {n : ℕ} (d : Fin n → C) (a : C) : ℝ := ∑ i, if d i = a then 1 else 0

/-- The chance that a is the favourite among n draws. -/
def fav (u : C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) : ℝ :=
  ∑ d : Fin n → C, pr p d * if (∃ i, d i = a) ∧ ∀ i, u a ≤ u (d i) then 1 else 0

/-- The chance of winning for one who names a against n draws, shared with the draws that are a. -/
noncomputable def win (u : C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) : ℝ :=
  ∑ d : Fin n → C, pr p d * if ∀ i, u a ≤ u (d i) then 1 / (num d a + 1) else 0

/-- The weight of what is ranked below a. -/
def below (u : C → ℕ) (p : C → ℝ) (a : C) : ℝ := ∑ b ∈ univ.filter fun b => u a < u b, p b

omit [Fintype C] [DecidableEq C] in
lemma pr_nonneg {p : C → ℝ} (h : ∀ a, 0 ≤ p a) {n : ℕ} (d : Fin n → C) : 0 ≤ pr p d :=
  prod_nonneg fun i _ => h (d i)

omit [Fintype C] in
lemma num_nonneg {n : ℕ} (d : Fin n → C) (a : C) : 0 ≤ num d a :=
  sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- All n draws fall into S with the chance p(S)^n. -/
lemma sum_in (p : C → ℝ) (n : ℕ) (S : Finset C) :
    ∑ d : Fin n → C, pr p d * (if ∀ i, d i ∈ S then 1 else 0) = (∑ b ∈ S, p b) ^ n := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => S) fun _ b => p b
  rw [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp [Fintype.mem_piFinset]

lemma sum_pr {p : C → ℝ} (hp : IsLot p) (n : ℕ) : ∑ d : Fin n → C, pr p d = 1 := by
  have h := sum_in p n univ
  simpa [hp.2] using h

lemma below_add {u : C → ℕ} (hu : Function.Injective u) (p : C → ℝ) (a : C) :
    ∑ b ∈ univ.filter (fun b => u a ≤ u b), p b = below u p a + p a := by
  have : (univ.filter fun b => u a ≤ u b) = insert a (univ.filter fun b => u a < u b) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      rcases h.eq_or_lt with h | h
      · exact Or.inl (hu h).symm
      · exact Or.inr h
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  rw [this, sum_insert (by simp), below, add_comm]

/-- The favourite among n draws is a when all are a or below, and not all below. -/
theorem fav_eq {u : C → ℕ} (hu : Function.Injective u) (p : C → ℝ) (n : ℕ) (a : C) :
    fav u p n a = (below u p a + p a) ^ n - below u p a ^ n := by
  rw [← below_add hu, below, ← sum_in, ← sum_in, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub]
  congr 1
  simp only [mem_filter, mem_univ, true_and]
  by_cases h1 : ∀ i, u a ≤ u (d i)
  · by_cases h2 : ∃ i, d i = a
    · have h3 : ¬∀ i, u a < u (d i) := fun h => by
        obtain ⟨i, hi⟩ := h2
        have := h i
        rw [hi] at this
        exact lt_irrefl _ this
      rw [ite_eq_left ⟨h2, h1⟩, ite_eq_left h1, ite_eq_right h3, sub_zero]
    · have h3 : ∀ i, u a < u (d i) := fun i =>
        lt_of_le_of_ne (h1 i) fun h => h2 ⟨i, (hu h).symm⟩
      rw [ite_eq_right fun h => h2 h.1, ite_eq_left h1, ite_eq_left h3, sub_self]
  · have h3 : ¬∀ i, u a < u (d i) := fun h => h1 fun i => (h i).le
    rw [ite_eq_right fun h => h1 h.2, ite_eq_right h1, ite_eq_right h3, sub_self]

/-- The chance that a is the favourite among n + 1 draws is n + 1 times the chance that a given draw is
    a and wins. -/
theorem fav_win (u : C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) :
    fav u p (n + 1) a = (n + 1) * p a * win u p n a := by
  -- the winner is counted once, with equal shares over the draws that are a
  have h1 : fav u p (n + 1) a = ∑ j : Fin (n + 1), ∑ d : Fin (n + 1) → C,
      pr p d * if d j = a ∧ ∀ i, u a ≤ u (d i) then 1 / num d a else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum]
    congr 1
    by_cases h : ∀ i, u a ≤ u (d i)
    · by_cases h2 : ∃ i, d i = a
      · have hpos : 0 < num d a := by
          obtain ⟨i, hi⟩ := h2
          refine lt_of_lt_of_le one_pos ?_
          have h3 : (if d i = a then (1 : ℝ) else 0) ≤ num d a :=
            single_le_sum (f := fun i => if d i = a then (1 : ℝ) else 0)
              (fun i _ => by split_ifs <;> norm_num) (mem_univ i)
          rwa [ite_eq_left hi] at h3
        rw [ite_eq_left ⟨h2, h⟩]
        have e : ∀ j, (if d j = a ∧ ∀ i, u a ≤ u (d i) then 1 / num d a else 0) =
            (if d j = a then 1 else 0) * (1 / num d a) := fun j => by
          by_cases hj : d j = a
          · rw [ite_eq_left ⟨hj, h⟩, ite_eq_left hj, one_mul]
          · rw [ite_eq_right fun h => hj h.1, ite_eq_right hj, zero_mul]
        simp only [e]
        rw [← sum_mul]
        exact (mul_one_div_cancel hpos.ne').symm
      · rw [ite_eq_right fun h => h2 h.1]
        exact (sum_eq_zero fun j _ => ite_eq_right fun h => h2 ⟨j, h.1⟩).symm
    · rw [ite_eq_right fun h' => h h'.2]
      exact (sum_eq_zero fun j _ => ite_eq_right fun h' => h h'.2).symm
  have h2 : ∀ j : Fin (n + 1), ∑ d : Fin (n + 1) → C,
      pr p d * (if d j = a ∧ ∀ i, u a ≤ u (d i) then 1 / num d a else 0) = p a * win u p n a := by
    intro j
    rw [← (Fin.insertNthEquiv (fun _ => C) j).sum_comp, Fintype.sum_prod_type,
      sum_eq_single a ?_ fun h => absurd (mem_univ a) h]
    · rw [win, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      have e1 : pr p (j.insertNth (α := fun _ => C) a d) = p a * pr p d := by
        unfold pr
        rw [Fin.prod_univ_succAbove _ j]
        simp
      have e2 : num (j.insertNth (α := fun _ => C) a d) a = num d a + 1 := by
        unfold num
        rw [Fin.sum_univ_succAbove _ j]
        simp [add_comm]
      have e3 : ((j.insertNth (α := fun _ => C) a d) j = a ∧
          ∀ i, u a ≤ u ((j.insertNth (α := fun _ => C) a d) i)) ↔ ∀ i, u a ≤ u (d i) := by
        rw [Fin.forall_iff_succAbove j]
        simp
      simp only [Fin.insertNthEquiv_apply, e1, e2, e3]
      ring
    · intro c _ hc
      refine sum_eq_zero fun d _ => mul_eq_zero_of_right _ (ite_eq_right fun h => hc ?_)
      simpa using h.1
  rw [h1, sum_congr rfl fun j _ => h2 j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The identity for the binomial sum, with q = p_a and w the weight below a. -/
theorem binomial (q w : ℝ) (n : ℕ) :
    (n + 1) * q * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * q ^ i * w ^ (n - i) / (i + 1) =
      (w + q) ^ (n + 1) - w ^ (n + 1) := by
  rw [add_comm w q, add_pow, sum_range_succ' _ (n + 1)]
  simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ((n + 1 : ℕ) : ℝ) * n.choose i = (n + 1).choose (i + 1) * ((i + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  push_cast at h
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [show n + 1 - (i + 1) = n - i by omega]
  field_simp
  linear_combination (q ^ (i + 1) * w ^ (n - i)) * h

/-- Some alternative is the favourite. -/
lemma fav_total {u : C → ℕ} (hu : Function.Injective u) {p : C → ℝ} (hp : IsLot p) (n : ℕ) :
    ∑ a, fav u p (n + 1) a = 1 := by
  unfold fav
  rw [sum_comm]
  refine (sum_congr rfl fun d _ => ?_).trans (sum_pr hp (n + 1))
  rw [← mul_sum]
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => u (d i)
  rw [sum_eq_single (d j) (fun b _ hb => ite_eq_right fun h => hb ?_)
    fun h => absurd (mem_univ _) h, ite_eq_left ⟨⟨j, rfl⟩, hj⟩, mul_one]
  obtain ⟨⟨i, rfl⟩, h⟩ := h
  exact hu (le_antisymm (h j) (hj i))

/-- The chance that a is preferred to each of n draws. -/
def alone (u : C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) : ℝ :=
  ∑ d : Fin n → C, pr p d * if ∀ i, u a < u (d i) then 1 else 0

lemma alone_le (u : C → ℕ) {p : C → ℝ} (hp : IsLot p) (n : ℕ) (a : C) :
    alone u p n a ≤ win u p n a := by
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp.1 d)
  by_cases h : ∀ i, u a < u (d i)
  · have h0 : num d a = 0 := sum_eq_zero fun i _ => ite_eq_right fun e => by
      have := h i
      rw [e] at this
      exact lt_irrefl _ this
    rw [ite_eq_left h, ite_eq_left fun i => (h i).le, h0]
    norm_num
  · rw [ite_eq_right h]
    split_ifs
    · exact div_nonneg zero_le_one (add_nonneg (num_nonneg d a) zero_le_one)
    · exact le_rfl

lemma win_nonneg (u : C → ℕ) {p : C → ℝ} (hp : IsLot p) (n : ℕ) (a : C) : 0 ≤ win u p n a :=
  (sum_nonneg fun d _ => mul_nonneg (pr_nonneg hp.1 d) (by split_ifs <;> norm_num)).trans
    (alone_le u hp n a)

/-! ### The voters -/

variable {V : Type*} [Fintype V]

/-- F_n(p)_a, for a voter drawn at random. -/
noncomputable def FF (r : V → C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) : ℝ :=
  (∑ v, fav (r v) p n a) / Fintype.card V

/-- W_a(p) against n other names. -/
noncomputable def WW (r : V → C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) : ℝ :=
  (∑ v, win (r v) p n a) / Fintype.card V

/-- **Proposition 1 (a)**: F_K(p)_a = K p_a W_a(p), for K = n + 1. -/
theorem prop1a (r : V → C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) :
    FF r p (n + 1) a = (n + 1) * p a * WW r p n a := by
  unfold FF WW
  rw [sum_congr rfl fun v _ => fav_win (r v) p n a, ← mul_sum, mul_div_assoc]

/-- Σ_a p_a W_a(p) = 1/K. -/
theorem total_win [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ}
    (hp : IsLot p) (n : ℕ) : ∑ a, p a * WW r p n a = 1 / (n + 1) := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h : ∑ a, FF r p (n + 1) a = 1 := by
    unfold FF
    rw [← sum_div, sum_comm, sum_congr rfl fun v _ => fav_total (hr v) hp n, sum_const, card_univ,
      nsmul_eq_mul, mul_one, div_self hV]
  rw [sum_congr rfl fun a _ => prop1a r p n a] at h
  simp only [mul_assoc, ← mul_sum] at h
  rw [eq_div_iff hn, mul_comm]
  exact h

/-- The mean motion of the urn for λ = 1. -/
theorem motion (r : V → C → ℕ) (μ : C → ℝ) (n : ℕ) (a : C) :
    FF r μ (n + 1) a - μ a = μ a * ((n + 1) * WW r μ n a - 1) := by
  rw [prop1a]; ring

/-- p is a symmetric equilibrium of the game of K = n + 1 namers. -/
def IsEq (r : V → C → ℕ) (p : C → ℝ) (n : ℕ) : Prop := IsLot p ∧ ∀ a, WW r p n a ≤ 1 / (n + 1)

/-- **Proposition 1 (b)**: the condition says that no lottery q wins more often against p than p. -/
theorem prop1b [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ}
    (hp : IsLot p) (n : ℕ) :
    IsEq r p n ↔ ∀ q, IsLot q → ∑ a, q a * WW r p n a ≤ ∑ a, p a * WW r p n a := by
  rw [total_win hr hp]
  constructor
  · intro h q hq
    calc ∑ a, q a * WW r p n a ≤ ∑ a, q a * (1 / ((n : ℝ) + 1)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h.2 a) (hq.1 a)
      _ = _ := by rw [← sum_mul, hq.2, one_mul]
  · refine fun h => ⟨hp, fun a => ?_⟩
    have := h (Pi.single a 1) ⟨fun b => by by_cases hb : b = a <;> simp [hb], by simp⟩
    simpa [Pi.single_apply] using this

/-- **Proposition 1 (b)**: a symmetric equilibrium is a resting point. -/
theorem rests [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ} {n : ℕ}
    (h : IsEq r p n) (a : C) : FF r p (n + 1) a = p a := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h0 : ∑ a, p a * (1 / ((n : ℝ) + 1) - WW r p n a) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [total_win hr h.1, ← sum_mul, h.1.2, one_mul, sub_self]
  have h1 := (sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (h.1.1 a) (sub_nonneg.2 (h.2 a))).1 h0 a (mem_univ a)
  rw [prop1a]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [h2]; ring
  · rw [← sub_eq_zero.1 h2]; field_simp

/-! ### Proposition 2 -/

/-- **Proposition 2 (a)**: for K = 2 the equilibria are the maximal lotteries. -/
theorem prop2a [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) (p : C → ℝ) :
    IsEq r p 1 ↔ IsMaxL (mrg r) p := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hwin : ∀ (v : V) (a : C), win (r v) p 1 a =
      ∑ b, p b * ((1 + ((if r v a < r v b then (1 : ℝ) else 0) -
        if r v b < r v a then 1 else 0)) / 2) := by
    intro v a
    unfold win
    rw [← (Equiv.funUnique (Fin 1) C).symm.sum_comp]
    refine sum_congr rfl fun b _ => ?_
    simp only [pr, num, Fin.prod_univ_one, Fin.sum_univ_one, Fin.forall_fin_one,
      Equiv.funUnique_symm_apply, uniqueElim_const]
    congr 1
    rcases lt_trichotomy (r v a) (r v b) with h | h | h
    · have hne : b ≠ a := by rintro rfl; exact lt_irrefl _ h
      rw [ite_eq_left h.le, ite_eq_right hne, ite_eq_left h, ite_eq_right h.not_gt]; norm_num
    · rw [ite_eq_left h.le, ite_eq_left (hr v h).symm, ite_eq_right h.not_lt,
        ite_eq_right h.not_gt]; norm_num
    · rw [ite_eq_right h.not_ge, ite_eq_right h.not_gt, ite_eq_left h]; norm_num
  have hW : ∀ a, IsLot p → WW r p 1 a = 1 / 2 + (∑ b, p b * mrg r a b) / 2 := by
    intro a hp
    have e : ∑ v, win (r v) p 1 a = ∑ b, p b * ((Fintype.card V + (mg r a b : ℝ)) / 2) := by
      rw [sum_congr rfl fun v _ => hwin v a, sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_sum, ← sum_div, sum_add_distrib, ← mg_sum, sum_const, card_univ, nsmul_eq_mul,
        mul_one]
    have e2 : ∀ b, p b * ((Fintype.card V + (mg r a b : ℝ)) / 2) =
        Fintype.card V * (p b * (1 / 2) + p b * mrg r a b / 2) := fun b => by
      unfold mrg; field_simp
    unfold WW
    rw [e, sum_congr rfl fun b _ => e2 b, ← mul_sum, mul_div_cancel_left₀ _ hV, sum_add_distrib,
      ← sum_mul, hp.2, ← sum_div, one_mul]
  have hswap : ∀ a, ∑ b, p b * mrg r a b = -∑ b, p b * mrg r b a := fun a => by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b _ => by rw [mrg_skew r a b]; ring
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp.1, hp.2, fun a => ?_⟩
    have := h a
    rw [hW a hp, hswap] at this
    push_cast at this
    linarith
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨h0, h1⟩, fun a => ?_⟩
    rw [hW a ⟨h0, h1⟩, hswap]
    push_cast
    linarith [h a]

/-- The expected share of voters who prefer a to each of n draws. -/
noncomputable def beats (r : V → C → ℕ) (p : C → ℝ) (n : ℕ) (a : C) : ℝ :=
  (∑ v, alone (r v) p n a) / Fintype.card V

lemma beats_le (r : V → C → ℕ) {p : C → ℝ} (hp : IsLot p) (n : ℕ) (a : C) :
    beats r p n a ≤ WW r p n a :=
  div_le_div_of_nonneg_right (sum_le_sum fun v _ => alone_le (r v) hp n a) (Nat.cast_nonneg _)

/-- **Proposition 2 (b)**: K − 1 draws from an equilibrium are a stable lottery. -/
theorem prop2b {r : V → C → ℕ} {p : C → ℝ} {n : ℕ} (h : IsEq r p n) (a : C) :
    beats r p n a ≤ 1 / (n + 1) := (beats_le r h.1 n a).trans (h.2 a)

/-- The voters who rank a first. -/
def tops (r : V → C → ℕ) (a : C) : Finset V := univ.filter fun v => ∀ b, b ≠ a → r v a < r v b

/-- The share of first places. -/
noncomputable def first (r : V → C → ℕ) (a : C) : ℝ := ((tops r a).card : ℝ) / Fintype.card V

/-- With x = p_a, 1 − (1 − x)^K ≥ K x/(1 + K x), which is at least half of min(K x, 1). -/
lemma pow_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (K : ℕ) : (1 - x) ^ K * (1 + K * x) ≤ 1 := by
  have h2 : 1 + (K : ℝ) * x ≤ (1 + x) ^ K := one_add_mul_le_pow (by linarith) K
  calc (1 - x) ^ K * (1 + K * x) ≤ (1 - x) ^ K * (1 + x) ^ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) K)
    _ = (1 - x ^ 2) ^ K := by rw [← mul_pow]; ring_nf
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

omit [DecidableEq C] in
lemma lot_le_one {p : C → ℝ} (hp : IsLot p) (a : C) : p a ≤ 1 := by
  rw [← hp.2]; exact single_le_sum (fun b _ => hp.1 b) (mem_univ a)

lemma below_top {u : C → ℕ} {p : C → ℝ} (hp : IsLot p) {a : C} (h : ∀ b, b ≠ a → u a < u b) :
    below u p a = 1 - p a := by
  have e : (univ.filter fun b => u a < u b) = univ.erase a := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun hb e => by rw [e] at hb; exact lt_irrefl _ hb, h b⟩
  have := add_sum_erase univ p (mem_univ a)
  rw [hp.2] at this
  rw [below, e]
  linarith

/-- An equilibrium gives a at least the chance t_a (1 − (1 − p_a)^K). -/
lemma ge_tops [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ} {n : ℕ}
    (h : IsEq r p n) (a : C) : first r a * (1 - (1 - p a) ^ (n + 1)) ≤ p a := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : ((tops r a).card : ℝ) * (1 - (1 - p a) ^ (n + 1)) ≤ ∑ v, fav (r v) p (n + 1) a := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun v hv => le_of_eq ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ (tops r a)) fun v _ _ => ?_)
    · rw [fav_eq (hr v), below_top h.1 (mem_filter.1 hv).2]
      ring_nf
    · exact sum_nonneg fun d _ => mul_nonneg (pr_nonneg h.1.1 d) (by split_ifs <;> norm_num)
  have e := rests hr h a
  unfold FF at e
  rw [div_eq_iff hV.ne'] at e
  unfold first
  rw [div_mul_eq_mul_div, div_le_iff₀ hV, ← e]
  exact h1

/-- If a has no chance, it is a first choice of at most a share 1/K. -/
lemma first_le_of_zero [Nonempty V] {r : V → C → ℕ} {p : C → ℝ} {n : ℕ} (h : IsEq r p n) {a : C}
    (ha : p a = 0) : first r a ≤ 1 / (n + 1) := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (prop2b h a)
  unfold first beats
  refine div_le_div_of_nonneg_right ?_ hV.le
  have e : ∀ v ∈ tops r a, (1 : ℝ) = alone (r v) p n a := fun v hv => by
    have h1 := sum_in p n (univ.filter fun b => r v a < r v b)
    have h2 := below_top h.1 (mem_filter.1 hv).2
    unfold below at h2
    rw [h2, ha, sub_zero, one_pow] at h1
    rw [← h1]
    unfold alone
    simp only [mem_filter, mem_univ, true_and]
  calc ((tops r a).card : ℝ) = ∑ _v ∈ tops r a, 1 := by simp
    _ = ∑ v ∈ tops r a, alone (r v) p n a := sum_congr rfl e
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      sum_nonneg fun d _ => mul_nonneg (pr_nonneg h.1.1 d) (by split_ifs <;> norm_num)

/-- **Proposition 2 (c)**, stronger than the note's bound: p_a ≥ t_a − 1/K for every K = n + 1. -/
theorem prop2c [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ} {n : ℕ}
    (h : IsEq r p n) (a : C) : first r a - 1 / (n + 1) ≤ p a := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rcases (h.1.1 a).eq_or_lt with h0 | h0
  · have := first_le_of_zero h h0.symm
    linarith
  have ht : 0 ≤ first r a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 := ge_tops hr h a
  have h2 := pow_bound h0.le (lot_le_one h.1 a) (n + 1)
  push_cast at h2
  set y := (1 - p a) ^ (n + 1)
  have hD : 0 < 1 + ((n : ℝ) + 1) * p a := by positivity
  -- 1 − y ≥ K p/(1 + K p), so p (1 + K p) ≥ t K p
  have h3 : first r a * (((n : ℝ) + 1) * p a) ≤ p a * (1 + ((n : ℝ) + 1) * p a) := by
    calc first r a * (((n : ℝ) + 1) * p a) ≤
          first r a * ((1 - y) * (1 + ((n : ℝ) + 1) * p a)) :=
          mul_le_mul_of_nonneg_left (by linarith) ht
      _ = first r a * (1 - y) * (1 + ((n : ℝ) + 1) * p a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hD.le
  have h4 : first r a * ((n : ℝ) + 1) ≤ 1 + ((n : ℝ) + 1) * p a :=
    le_of_mul_le_mul_left (by linarith) h0
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn]
  linarith

/-- **Proposition 2 (c)** as in the note: for K > 2/t_a, p_a ≥ t_a (1 − (1 − t_a/2)^K). -/
theorem prop2c_note [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ}
    {n : ℕ} (h : IsEq r p n) {a : C} (ht : 0 < first r a) (hK : 2 / first r a < n + 1) :
    first r a * (1 - (1 - first r a / 2) ^ (n + 1)) ≤ p a := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 := prop2c hr h a
  have h2 : 1 / ((n : ℝ) + 1) < first r a / 2 := by
    rw [div_lt_iff₀ ht] at hK
    rw [div_lt_div_iff₀ hn two_pos]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) (ge_tops hr h a)
  have h3 : (1 - p a) ^ (n + 1) ≤ (1 - first r a / 2) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith [lot_le_one h.1 a]) (by linarith) _
  linarith

/-- The shares of first places add up to one. -/
lemma first_total [Nonempty V] [Nonempty C] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) :
    ∑ a, first r a = 1 := by
  classical
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold first
  rw [← sum_div, div_eq_one_iff_eq hV]
  have h : ∀ v, (univ.filter fun a => v ∈ tops r a).card = 1 := fun v => by
    obtain ⟨a, ha⟩ := Finite.exists_min (r v)
    refine card_eq_one.2 ⟨a, ?_⟩
    ext b
    simp only [tops, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hb
      by_contra hne
      exact absurd (hb a fun e => hne e.symm) (ha b).not_gt
    · rintro rfl c hc
      exact lt_of_le_of_ne (ha c) fun e => hc (hr v e).symm
  have h2 : ∑ a, (tops r a).card = ∑ v, (univ.filter fun a => v ∈ tops r a).card := by
    have : ∀ a, (tops r a).card = ∑ v, if v ∈ tops r a then 1 else 0 := fun a => by simp
    simp only [card_filter, this]
    exact sum_comm
  rw [← Nat.cast_sum, h2, sum_congr rfl fun v _ => h v]
  simp

/-- **Proposition 2 (c)**: every equilibrium of K namers is within (m − 1)/K of the random ballot, for
    each of the m alternatives. -/
theorem prop2c_dist [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ}
    {n : ℕ} (h : IsEq r p n) (hm : 2 ≤ Fintype.card C) (a : C) :
    |p a - first r a| ≤ ((Fintype.card C : ℝ) - 1) / (n + 1) := by
  have : Nonempty C := ⟨a⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hm' : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  have h1 := prop2c hr h a
  have h2 : ∑ b ∈ univ.erase a, (first r b - 1 / ((n : ℝ) + 1)) ≤ ∑ b ∈ univ.erase a, p b :=
    sum_le_sum fun b _ => prop2c hr h b
  have h3 := add_sum_erase univ p (mem_univ a)
  have h4 := add_sum_erase univ (first r) (mem_univ a)
  rw [h.1.2] at h3
  rw [first_total hr] at h4
  rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one, mul_one_div] at h2
  have h5 : 1 / ((n : ℝ) + 1) ≤ ((Fintype.card C : ℝ) - 1) / (n + 1) :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  rw [abs_le]
  constructor <;> linarith

/-! ### Proposition 3: a random number of draws

The number of the other names is drawn from a finite set N with chances ρ. -/

/-- The chance of winning, averaged over the number of names. -/
noncomputable def WR (r : V → C → ℕ) (p : C → ℝ) (N : Finset ℕ) (ρ : ℕ → ℝ) (a : C) : ℝ :=
  ∑ n ∈ N, ρ n * WW r p n a

/-- E[1/K]. -/
noncomputable def inv (N : Finset ℕ) (ρ : ℕ → ℝ) : ℝ := ∑ n ∈ N, ρ n * (1 / ((n : ℝ) + 1))

/-- **Proposition 3 (a)**, the average. Existence is by Nash's theorem and is not shown. -/
theorem prop3a [Nonempty V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {p : C → ℝ}
    (hp : IsLot p) (N : Finset ℕ) (ρ : ℕ → ℝ) : ∑ a, p a * WR r p N ρ a = inv N ρ := by
  unfold WR inv
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← total_win hr hp n, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- **Proposition 3 (b)**: the inequality of a random-size stable lottery. -/
theorem prop3b (r : V → C → ℕ) {p : C → ℝ} (hp : IsLot p) {N : Finset ℕ} {ρ : ℕ → ℝ}
    (hρ : ∀ n ∈ N, 0 ≤ ρ n) (h : ∀ a, WR r p N ρ a ≤ inv N ρ) (a : C) :
    ∑ n ∈ N, ρ n * beats r p n a ≤ inv N ρ :=
  (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (beats_le r hp n a) (hρ n hn)).trans (h a)

/-- **Proposition 3 (c)**: the mean motion of the urn in which K = n + 1 draws are shown with the chance
    π n, and its condition of equilibrium, which is that of the namers with ρ n proportional to
    (n + 1) π n. -/
theorem prop3c (r : V → C → ℕ) (μ : C → ℝ) {N : Finset ℕ} {π : ℕ → ℝ} (hπ : ∑ n ∈ N, π n = 1) :
    (∀ a, ∑ n ∈ N, π n * FF r μ (n + 1) a - μ a =
      μ a * (∑ n ∈ N, π n * ((n + 1) * WW r μ n a) - 1)) ∧
    ∀ s : ℝ, 0 < s → ∀ a, (WR r μ N (fun n => (n + 1) * π n / s) a ≤
      inv N (fun n => (n + 1) * π n / s) ↔ ∑ n ∈ N, π n * ((n + 1) * WW r μ n a) ≤ 1) := by
  refine ⟨fun a => ?_, fun s hs a => ?_⟩
  · rw [mul_sub, mul_one, mul_sum]
    congr 1
    exact sum_congr rfl fun n _ => by rw [prop1a]; ring
  · have e1 : WR r μ N (fun n => (n + 1) * π n / s) a =
        (∑ n ∈ N, π n * ((n + 1) * WW r μ n a)) / s := by
      unfold WR; rw [sum_div]; exact sum_congr rfl fun n _ => by ring
    have e2 : inv N (fun n => (n + 1) * π n / s) = 1 / s := by
      unfold inv
      rw [show 1 / s = (∑ n ∈ N, π n) / s by rw [hπ], sum_div]
      exact sum_congr rfl fun n _ => by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    rw [e1, e2, div_le_div_iff_of_pos_right hs]

end UrnDraws
