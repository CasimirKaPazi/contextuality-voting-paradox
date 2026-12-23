module

public import Mathlib
public import Alignment.PowerLotteries

@[expose] public section

/-!
# Constraints in an order, read from the splits of a group

The statements of *Order from Splits* (`notes/consent/order-from-splits.md`).

* `strict_iff` (Proposition 1): comparing sums of weights is comparing in order exactly when each weight
  exceeds the sum of all later ones. `strict_of_half`: it is enough that each is at most half the one before.
* `Best`, `best_iff`: lotteries that maximise the sum of the logarithms of the expected utilities, over any
  set of outcomes, and the condition for them. `product_best` (Proposition 2): for independent questions the
  product of best lotteries is best.
* One question, evenly divided, with ideals at `1` and `−1` and `k = a²/s²`: `even_best` (Proposition 3),
  `zero_not_best`, `split_exists`, `sharper`, `forgets`.
* `floor_same` (Proposition 4): where the participants can be exchanged, the floor changes nothing.
-/

namespace OrderFromSplits

open Finset Real

/-! ## Weights and order -/

section weights

variable {n : ℕ}

/-- `A` comes before `B` in the order of the constraints: at the first constraint that only one of them
breaks, it is `B` that breaks it. -/
def Before (A B : Finset (Fin n)) : Prop := ∃ k, k ∉ A ∧ k ∈ B ∧ ∀ l < k, l ∈ A ↔ l ∈ B

/-- **Proposition 1.** -/
theorem strict_iff (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) :
    (∀ A B, Before A B → ∑ l ∈ A, w l < ∑ l ∈ B, w l) ↔ ∀ k, ∑ l ∈ Ioi k, w l < w k := by
  constructor
  · intro h k
    simpa using h (Ioi k) {k} ⟨k, by simp, by simp, fun l hl => by simp [hl.ne, hl.le]⟩
  · rintro h A B ⟨k, hA, hB, hk⟩
    have a : ∑ l ∈ A, w l ≤ ∑ l ∈ B.filter (· < k), w l + ∑ l ∈ Ioi k, w l := by
      rw [← sum_union (disjoint_left.2 fun l h1 h2 =>
        absurd (mem_filter.1 h1).2 (not_lt.2 (mem_Ioi.1 h2).le))]
      refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hw l
      rcases lt_trichotomy l k with e | e | e
      · exact mem_union_left _ (mem_filter.2 ⟨(hk l e).1 hl, e⟩)
      · exact absurd (e ▸ hl) hA
      · exact mem_union_right _ (mem_Ioi.2 e)
    have b : ∑ l ∈ B.filter (· < k), w l + w k ≤ ∑ l ∈ B, w l := by
      rw [add_comm, ← sum_insert (s := B.filter (· < k)) (a := k) (by simp)]
      refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hw l
      rcases mem_insert.1 hl with e | e
      · exact e ▸ hB
      · exact (mem_filter.1 e).1
    linarith [h k]

/-- If each weight is at most half the one before, the order is strict. -/
theorem strict_of_half (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (h : ∀ k, w (k + 1) ≤ w k / 2) (k m : ℕ) :
    ∑ l ∈ range m, w (k + 1 + l) < w k := by
  have : ∑ l ∈ range m, w (k + 1 + l) + w (k + m) ≤ w k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have := h (k + m)
      have e : k + 1 + m = k + m + 1 := by omega
      have e' : k + (m + 1) = k + m + 1 := by omega
      rw [e, e']
      linarith
  linarith [hw (k + m)]

end weights

/-! ## Independent questions -/

section product

variable {J X : Type*} [Fintype J]

/-- The expected utility of `j` under the lottery with weights `w` on the points `t`. -/
noncomputable def eu (u : J → X → ℝ) {ι : Type} [Fintype ι] (w : ι → ℝ) (t : ι → X) (j : J) : ℝ :=
  ∑ i, w i * u j (t i)

/-- The lottery is best: no finite lottery has a larger sum of logarithms (the zero lottery). -/
def Best (u : J → X → ℝ) {ι : Type} [Fintype ι] (w : ι → ℝ) (t : ι → X) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ (κ : Type) [Fintype κ] (w' : κ → ℝ) (t' : κ → X),
    (∀ i, 0 ≤ w' i) → ∑ i, w' i = 1 → ∑ j, log (eu u w' t' j) ≤ ∑ j, log (eu u w t j)

omit [Fintype J] in
theorem eu_pos {u : J → X → ℝ} (hu : ∀ j x, 0 < u j x) {ι : Type} [Fintype ι] {w : ι → ℝ} {t : ι → X}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (j : J) : 0 < eu u w t j := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  exact sum_pos' (fun i _ => mul_nonneg (hw i) (hu j _).le)
    ⟨i, mem_univ i, mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi)) (hu j _)⟩

/-- A lottery is best exactly when `Σ_j u_j(x) / E u_j ≤ n` at every outcome `x`. -/
theorem best_iff [DecidableEq J] {u : J → X → ℝ} (hu : ∀ j x, 0 < u j x) {ι : Type} [Fintype ι]
    {w : ι → ℝ} {t : ι → X} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    Best u w t ↔ ∀ x, ∑ j, u j x / eu u w t j ≤ Fintype.card J := by
  have hE := fun j => eu_pos hu hw h1 (t := t) j
  constructor
  · rintro ⟨-, -, h⟩ x
    have hfoc := PowerLotteries.foc (eu u w t) (fun j => u j x) hE (fun ε hε => by
      have hc : ∀ j, 0 < eu u w t j + ε * (u j x - eu u w t j) := fun j => by
        have e : eu u w t j + ε * (u j x - eu u w t j) = (1 - ε) * eu u w t j + ε * u j x := by ring
        rw [e]
        rcases eq_or_lt_of_le hε.2 with h1 | h1
        · rw [h1]; simpa using hu j x
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hE j)) (mul_nonneg hε.1 (hu j x).le)
      have hmix := h (Option ι) (fun o => o.elim ε fun i => (1 - ε) * w i) (fun o => o.elim x t)
        (by rintro (_ | i)
            · exact hε.1
            · exact mul_nonneg (by linarith [hε.2]) (hw i))
        (by simp [Fintype.sum_option, ← mul_sum, h1])
      have e : ∀ j, eu u (fun o : Option ι => o.elim ε fun i => (1 - ε) * w i) (fun o => o.elim x t) j
          = eu u w t j + ε * (u j x - eu u w t j) := fun j => by
        simp only [eu, Fintype.sum_option, Option.elim, mul_assoc, ← mul_sum]; ring
      simp only [e] at hmix
      rw [← log_prod (fun j _ => (hc j).ne'), ← log_prod (fun j _ => (hE j).ne')] at hmix
      exact (log_le_log_iff (prod_pos fun j _ => hc j) (prod_pos fun j _ => hE j)).1 hmix)
    have e : ∀ j, (u j x - eu u w t j) / eu u w t j = u j x / eu u w t j - 1 := fun j => by
      field_simp [(hE j).ne']
    simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hfoc
    linarith
  · intro h
    refine ⟨hw, h1, fun κ _ w' t' hw' h1' => ?_⟩
    have hE' := fun j => eu_pos hu hw' h1' (t := t') j
    have a : ∑ j, eu u w' t' j / eu u w t j ≤ Fintype.card J := by
      calc ∑ j, eu u w' t' j / eu u w t j = ∑ i, w' i * ∑ j, u j (t' i) / eu u w t j := by
            simp only [eu, sum_div, mul_sum, mul_div_assoc]; rw [sum_comm]
        _ ≤ ∑ i, w' i * (Fintype.card J : ℝ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hw' i)
        _ = _ := by rw [← sum_mul, h1', one_mul]
    have b : ∑ j, (log (eu u w' t' j) - log (eu u w t j)) ≤ ∑ j, (eu u w' t' j / eu u w t j - 1) :=
      sum_le_sum fun j _ => by
        rw [← log_div (hE' j).ne' (hE j).ne']
        exact log_le_sub_one_of_pos (div_pos (hE' j) (hE j))
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at b
    linarith

/-- **Proposition 2.** Two questions with outcomes `X` and `Y`, every pair of positions held by one
participant, utilities multiplied: the product of best lotteries is best. -/
theorem product_best {K Y : Type*} [Fintype K] [DecidableEq J] [DecidableEq K]
    {u : J → X → ℝ} {v : K → Y → ℝ} (hu : ∀ j x, 0 < u j x) (hv : ∀ j x, 0 < v j x)
    {ι κ : Type} [Fintype ι] [Fintype κ] {w : ι → ℝ} {t : ι → X} {w' : κ → ℝ} {t' : κ → Y}
    (h : Best u w t) (h' : Best v w' t') :
    Best (fun (j : J × K) (x : X × Y) => u j.1 x.1 * v j.2 x.2) (fun i : ι × κ => w i.1 * w' i.2)
      (fun i => (t i.1, t' i.2)) := by
  have s1 : ∑ i : ι × κ, w i.1 * w' i.2 = 1 := by
    rw [Fintype.sum_prod_type, ← sum_mul_sum, h.2.1, h'.2.1, one_mul]
  rw [best_iff (fun _ _ => mul_pos (hu _ _) (hv _ _)) (fun i => mul_nonneg (h.1 _) (h'.1 _)) s1]
  rintro ⟨x, y⟩
  have e : ∀ j : J × K, eu (fun (j : J × K) (x : X × Y) => u j.1 x.1 * v j.2 x.2)
      (fun i : ι × κ => w i.1 * w' i.2) (fun i => (t i.1, t' i.2)) j = eu u w t j.1 * eu v w' t' j.2 := by
    intro j
    simp only [eu, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e, mul_div_mul_comm, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [← sum_mul_sum]
  exact mul_le_mul ((best_iff hu h.1 h.2.1).1 h x) ((best_iff hv h'.1 h'.2.1).1 h' y)
    (sum_nonneg fun j _ => div_nonneg (hv _ _).le (eu_pos hv h'.1 h'.2.1 j).le) (Nat.cast_nonneg _)

end product

/-! ## One question, evenly divided -/

section even

theorem sinh_secant {a b : ℝ} (ha : 0 < a) (hab : a < b) : b * sinh a < a * sinh b := by
  have hc : StrictConvexOn ℝ (Set.Ici 0) sinh := by
    refine strictConvexOn_of_deriv2_pos (convex_Ici 0) continuous_sinh.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    simpa [Function.iterate_succ, Real.deriv_sinh, Real.deriv_cosh] using sinh_pos_iff.2 hx
  have hb := ha.trans hab
  have := hc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hb.le) hb.ne
    (show 0 < 1 - a / b by rw [sub_pos, div_lt_one hb]; exact hab) (div_pos ha hb) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sinh_zero, div_mul_cancel₀ _ hb.ne'] at this
  rw [div_mul_eq_mul_div, lt_div_iff₀ hb] at this
  linarith

/-- `tanh x / x` falls. -/
theorem tanh_ratio {x y : ℝ} (hx : 0 < x) (hxy : x < y) : x * tanh y < y * tanh x := by
  have h := sinh_secant (sub_pos.2 hxy) (show y - x < y + x by linarith)
  rw [sinh_sub, sinh_add] at h
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
  nlinarith

/-- The ideals are at `1` and `−1`; `k = a²/s²`, with the true ideals at `±a`. -/
noncomputable def ev (k : ℝ) (j : Bool) (x : ℝ) : ℝ := exp (-(k * (x - if j then 1 else -1) ^ 2) / 2)

/-- What decides between outcomes: `2 exp(−k/2) · cosh(k x) exp(−k x²/2)` is the sum of the utilities. -/
theorem ev_sum (k x : ℝ) :
    ev k true x + ev k false x = 2 * exp (-k / 2) * (cosh (k * x) * exp (-(k * x ^ 2) / 2)) := by
  have e1 : ev k true x = exp (-k / 2) * (exp (k * x) * exp (-(k * x ^ 2) / 2)) := by
    rw [ev, ← exp_add, ← exp_add]; congr 1; simp; ring
  have e2 : ev k false x = exp (-k / 2) * (exp (-(k * x)) * exp (-(k * x ^ 2) / 2)) := by
    rw [ev, ← exp_add, ← exp_add]; congr 1; simp; ring
  rw [e1, e2, cosh_eq]; ring

theorem peak {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hfix : tanh (k * t) = t) (hor : 0 < t ∨ k ≤ 1) (x : ℝ) :
    cosh (k * x) * exp (-(k * x ^ 2) / 2) ≤ cosh (k * t) * exp (-(k * t ^ 2) / 2) := by
  rcases ht.eq_or_lt with rfl | ht
  · have hk1 : k ≤ 1 := hor.resolve_left (lt_irrefl _)
    simp only [mul_zero, cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, exp_zero, mul_one]
    calc _ ≤ exp ((k * x) ^ 2 / 2) * exp (-(k * x ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (cosh_le_exp_half_sq _) (exp_pos _).le
      _ = exp (-(k * (1 - k) * x ^ 2) / 2) := by rw [← exp_add]; congr 1; ring
      _ ≤ 1 := exp_le_one_iff.2 (by
          have := mul_nonneg (mul_nonneg hk.le (sub_nonneg.2 hk1)) (sq_nonneg x); linarith)
  set f : ℝ → ℝ := fun x => cosh (k * x) * exp (-(k * x ^ 2) / 2) with hf
  have hd : ∀ x, HasDerivAt f (k * exp (-(k * x ^ 2) / 2) * (sinh (k * x) - x * cosh (k * x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
    have h2 : HasDerivAt (fun x : ℝ => -(k * x ^ 2) / 2) (-(k * x)) x := by
      have := (((hasDerivAt_pow 2 x).const_mul k).neg).div_const 2
      convert this using 1; simp; ring
    convert h1.cosh.mul h2.exp using 1; ring
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have fixs : sinh (k * t) = t * cosh (k * t) := by
    rw [tanh_eq_sinh_div_cosh, div_eq_iff (cosh_pos _).ne'] at hfix; exact hfix
  -- the sign of the derivative on either side of t
  have low : ∀ x, 0 < x → x < t → 0 ≤ sinh (k * x) - x * cosh (k * x) := by
    intro x h0 hx
    have := tanh_ratio (mul_pos hk h0) (mul_lt_mul_of_pos_left hx hk)
    rw [hfix, tanh_eq_sinh_div_cosh, ← mul_div_assoc, lt_div_iff₀ (cosh_pos _)] at this
    have : (k * t) * (x * cosh (k * x)) < (k * t) * sinh (k * x) := by linarith
    linarith [lt_of_mul_lt_mul_left this (mul_pos hk ht).le]
  have high : ∀ x, t < x → sinh (k * x) - x * cosh (k * x) ≤ 0 := by
    intro x hx
    have := tanh_ratio (mul_pos hk ht) (mul_lt_mul_of_pos_left hx hk)
    rw [hfix, tanh_eq_sinh_div_cosh, ← mul_div_assoc, div_lt_iff₀ (cosh_pos _)] at this
    have : (k * t) * sinh (k * x) < (k * t) * (x * cosh (k * x)) := by linarith
    linarith [lt_of_mul_lt_mul_left this (mul_pos hk ht).le]
  have mono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hc.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (by positivity) (low x hx.1 hx.2)
  have anti : AntitoneOn f (Set.Ici t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t) hc.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (high x hx)
  have pos : ∀ x, 0 ≤ x → f x ≤ f t := by
    intro x hx
    rcases le_total x t with h | h
    · exact mono ⟨hx, h⟩ ⟨ht.le, le_rfl⟩ h
    · exact anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  have ev : f x = f |x| := by
    rcases abs_choice x with h | h <;> rw [h]
    simp [hf]
  change f x ≤ f t
  rw [ev]
  exact pos _ (abs_nonneg x)

/-- The even lottery over `t` and `−t`. -/
noncomputable def half : Bool → ℝ := fun _ => 1 / 2
noncomputable def pair (t : ℝ) : Bool → ℝ := fun b => if b then t else -t

theorem ev_eu (k t : ℝ) (j : Bool) :
    eu (ev k) half (pair t) j = exp (-k / 2) * (cosh (k * t) * exp (-(k * t ^ 2) / 2)) := by
  have h := ev_sum k t
  have e1 : ev k true (-t) = ev k false t := by
    simp only [ev, ite_true, Bool.false_eq_true, ite_false]; congr 1; ring
  have e2 : ev k false (-t) = ev k true t := by
    simp only [ev, ite_true, Bool.false_eq_true, ite_false]; congr 1; ring
  cases j <;> simp only [eu, half, pair, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, e1, e2] <;>
    linarith

theorem ev_pos (k : ℝ) (j : Bool) (x : ℝ) : 0 < ev k j x := exp_pos _

/-- The even lottery over `±t` is best exactly when the sum of the utilities is greatest at `t`. -/
theorem pair_best_iff (k t : ℝ) : Best (ev k) half (pair t) ↔
    ∀ x, cosh (k * x) * exp (-(k * x ^ 2) / 2) ≤ cosh (k * t) * exp (-(k * t ^ 2) / 2) := by
  rw [best_iff (ev_pos k) (fun _ => by norm_num [half]) (by norm_num [half])]
  refine forall_congr' fun x => ?_
  have hE : 0 < exp (-k / 2) * (cosh (k * t) * exp (-(k * t ^ 2) / 2)) :=
    mul_pos (exp_pos _) (mul_pos (cosh_pos _) (exp_pos _))
  simp only [ev_eu, Fintype.sum_bool, ← add_div, ev_sum, Fintype.card_bool, Nat.cast_ofNat]
  rw [div_le_iff₀ hE, mul_assoc]
  constructor
  · intro h; exact le_of_mul_le_mul_left (by linarith) (exp_pos (-k / 2))
  · intro h; have := mul_le_mul_of_nonneg_left h (exp_pos (-k / 2)).le; linarith

/-- **Proposition 3.** With `t = tanh(k t)`, positive or with `k ≤ 1`, the even lottery over `±t` is best. -/
theorem even_best {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hfix : tanh (k * t) = t) (hor : 0 < t ∨ k ≤ 1) :
    Best (ev k) half (pair t) :=
  (pair_best_iff k t).2 (peak hk ht hfix hor)

/-- Below the width `a`, that is for `k > 1`, there is a positive solution. -/
theorem split_exists {k : ℝ} (hk : 1 < k) : ∃ t, 0 < t ∧ t < 1 ∧ tanh (k * t) = t := by
  have hk0 : 0 < k := by linarith
  -- near 0 the slope of sinh (k x) − x cosh (k x) is k − 1 > 0
  set g : ℝ → ℝ := fun x => sinh (k * x) - x * cosh (k * x) with hg
  have hgc : Continuous g := by fun_prop
  have hd : HasDerivAt g (k - 1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => k * x) k 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    exact (h1.sinh.sub ((hasDerivAt_id (0 : ℝ)).mul h1.cosh)).congr_deriv (by simp)
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < e⁻¹ • (g (0 + e) - g 0) :=
    (hs.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).eventually
      (lt_mem_nhds (by linarith : (0 : ℝ) < k - 1))
  obtain ⟨e, he, he0, he1⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have ge : 0 < g e := by
    have g0 : g 0 = 0 := by simp [hg]
    rw [zero_add, g0, sub_zero, smul_eq_mul] at he
    exact pos_of_mul_pos_right he (inv_pos.2 he0).le
  have g1 : g 1 < 0 := by simp only [hg, mul_one, one_mul]; linarith [sinh_lt_cosh k]
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc' he1.le hgc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g 1) (g e) from ⟨g1.le, ge.le⟩)
  refine ⟨t, he0.trans_le h1, lt_of_le_of_ne h2 ?_, ?_⟩
  · rintro rfl; linarith
  · rw [tanh_eq_sinh_div_cosh, div_eq_iff (cosh_pos _).ne']; simp only [hg] at h3; linarith

/-- For `k > 1` the single point in the middle is not best. -/
theorem zero_not_best {k : ℝ} (hk : 1 < k) : ¬ Best (ev k) half (pair 0) := by
  intro h
  rw [pair_best_iff] at h
  have hk0 : 0 < k := by linarith
  set x := sqrt ((k - 1) / k ^ 2) with hx
  have x2 : x ^ 2 = (k - 1) / k ^ 2 := sq_sqrt (by have : 0 < k - 1 := by linarith
                                                   positivity)
  have c : 1 + (k * x) ^ 2 / 2 ≤ cosh (k * x) := by
    have hy : 0 ≤ k * x / 2 := by positivity
    have h1 := self_le_sinh_iff.2 hy
    have h2 := cosh_two_mul (k * x / 2)
    have h3 := cosh_sq (k * x / 2)
    rw [show 2 * (k * x / 2) = k * x by ring] at h2
    nlinarith [mul_self_le_mul_self hy h1]
  have e := add_one_le_exp (-(k * x ^ 2) / 2)
  have a1 : (k * x) ^ 2 = k - 1 := by rw [mul_pow, x2]; field_simp
  have a2 : k * x ^ 2 = 1 - 1 / k := by rw [x2]; field_simp
  have i0 : 0 < 1 / k := by positivity
  have i1 : k * (1 / k) = 1 := by field_simp
  have := h x
  rw [a1] at c
  rw [a2] at e this
  have g := mul_le_mul c e (by linarith) (cosh_pos _).le
  simp only [mul_zero, cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, exp_zero, mul_one] at this
  nlinarith

theorem tanh_mono {a b : ℝ} (h : a < b) : tanh a < tanh b := by
  have := sinh_pos_iff.2 (sub_pos.2 h)
  rw [sinh_sub] at this
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
  linarith

/-- The sharper the width, the farther apart the two points. -/
theorem sharper {k k' t t' : ℝ} (hk : 0 < k) (hkk : k ≤ k') (h0 : 0 < t) (h0' : 0 < t')
    (h : tanh (k * t) = t) (h' : tanh (k' * t') = t') : t ≤ t' := by
  by_contra hlt
  push Not at hlt
  have a := tanh_ratio (mul_pos hk h0') (mul_lt_mul_of_pos_left hlt hk)
  rw [h] at a
  have b : tanh (k * t') ≤ tanh (k' * t') := by
    have := mul_le_mul_of_nonneg_right hkk h0'.le
    rcases this.eq_or_lt with e | e
    · rw [e]
    · exact (tanh_mono e).le
  rw [h'] at b
  have := mul_le_mul_of_nonneg_left b (mul_pos hk h0).le
  nlinarith

/-- What the point says about the side of a drawn participant: with an even draw and points `±t`, the
chance of the point on one's own side is `(1 + t)/2`. The wider reading is the sharper one passed through a
channel of the same form: it only forgets. -/
theorem forgets {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') (h' : 0 < t') :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧
      (1 + t) / 2 = (1 + t') / 2 * ((1 + r) / 2) + (1 - t') / 2 * ((1 - r) / 2) :=
  ⟨t / t', div_nonneg h0 h'.le, (div_le_one h').2 h, by field_simp; ring⟩

end even

/-! ## The floor -/

section floor

variable {J : Type*} [Fintype J] [Nonempty J]

/-- **Proposition 4.** `U` holds the utility vectors that lotteries can give. If with every vector the
one that gives everybody its mean is in `U`, and `v` is the most that everybody can have alike, then `v` for
everybody also maximises the product of the gains over a floor `e` that is the same for all. -/
theorem floor_same (U : Set (J → ℝ)) (hU : ∀ x ∈ U, (fun _ => (∑ j, x j) / Fintype.card J) ∈ U) (v e : ℝ)
    (hv : ∀ c, (fun _ => c) ∈ U → c ≤ v) (x : J → ℝ) (hx : x ∈ U) (he : ∀ j, e ≤ x j) :
    ∏ j, (x j - e) ≤ ∏ _j : J, (v - e) := by
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have m := hv _ (hU x hx)
  have a := geom_mean_le_arith_mean_weighted univ (fun _ : J => 1 / (Fintype.card J : ℝ)) (fun j => x j - e)
    (fun _ _ => by positivity) (by simp) (fun j _ => sub_nonneg.2 (he j))
  have b : ∑ j, 1 / (Fintype.card J : ℝ) * (x j - e) = (∑ j, x j) / Fintype.card J - e := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp
  rw [b] at a
  have p0 : 0 ≤ ∏ j, (x j - e) ^ (1 / (Fintype.card J : ℝ)) :=
    prod_nonneg fun j _ => rpow_nonneg (sub_nonneg.2 (he j)) _
  have c : ∏ j, (x j - e) = (∏ j, (x j - e) ^ (1 / (Fintype.card J : ℝ))) ^ Fintype.card J := by
    rw [← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    rw [← rpow_natCast, ← rpow_mul (sub_nonneg.2 (he j)), one_div_mul_cancel hn.ne', rpow_one]
  rw [c, prod_const, card_univ]
  exact pow_le_pow_left₀ p0 (a.trans (by linarith)) _

end floor

end OrderFromSplits
