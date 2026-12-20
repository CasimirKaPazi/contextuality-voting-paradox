module

public import Mathlib
public import Strategy.MeanMemory
public import Symmetry.MaximalLotteries

@[expose] public section

/-!
# Play with memory under the rule of the mean: the end exists and is reached

Proposition 3 of *The Rule of the Mean with Memory*
(`notes/strategy/strategic-information/mean-with-memory.md`), with the steps that
`Strategy/MeanMemory.lean` leaves out: the existence of an end, and the passage from the rate at one
moment to the limit. `B` is the matrix of tallies, for any finite set of candidates for the last
place.

A play (`Play`) is a path of frequencies in logarithmic time. Each frequency is absolutely
continuous, and at almost every time the path moves by `m - q`, where `m` is a lottery on the
candidates with the least tally against `q`. So the last candidate may change infinitely often in a
finite time, and where several tallies are least the weight may be divided between them. The proof by
hand computes the rate while one candidate stays last and adds that the gap is continuous where the
last candidate changes; that is enough only if the changes do not accumulate. Here the gap is
absolutely continuous, and at almost every time all candidates with `m x > 0` have tallies that change
at the rate of the least tally (`least_hasDerivAt`), which gives the rate without that assumption.

* `exists_end` (Proposition 3 (1), existence): if the form is not negative on vectors with sum zero,
  there is an end, by Sion's minimax theorem. `existsUnique_end`: exactly one, if it is positive.
* `gap_nonneg`, `gap_eq_zero_iff`: the gap is zero at the ends only.
* `Play.lottery`: a play that starts at a lottery stays among the lotteries.
* `gap_le` (Proposition 3 (2), the rate): the gap is at most `exp (-t)` times the gap at the start, if
  the form is not negative; `gap_le_rounds` is the same with the number of rounds, `1 / s`.
* `play_tendsto` (Proposition 3 (2), the limit): if the form is positive, every play that starts at a
  lottery tends to the one end.
* `liked_middle_reached` (Corollary 4 (1), from the voters): if all voters like their middle candidate
  better than the mean of the others and nobody is first for half of them, there is exactly one end,
  and every play reaches it.

That there is a play from every start is in `Strategy/MeanMemoryStart.lean`. Not here: the play in
rounds.
-/

namespace MeanMemory

open Finset Filter Topology MaximalLotteries

variable {X : Type*} [Fintype X]

/-- The tally of `x` against the frequencies `q`. -/
def tal (B : X → X → ℝ) (q : X → ℝ) (x : X) : ℝ := ∑ y, B x y * q y

lemma form_eq_tal (B : X → X → ℝ) (p q : X → ℝ) : form B p q = ∑ x, p x * tal B q x := by
  simp only [form, tal, mul_sum, mul_assoc]

/-! ### Existence of an end -/

lemma form_mix (B : X → X → ℝ) (p q : X → ℝ) {a b : ℝ} (h : a + b = 1) :
    form B (a • p + b • q) (a • p + b • q)
      = a * form B p p + b * form B q q - a * b * form B (fun x => p x - q x) (fun x => p x - q x) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [form, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- **Proposition 3 (1), existence.** -/
theorem exists_end [Nonempty X] {B : X → X → ℝ}
    (hnn : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → 0 ≤ form B ξ ξ) : ∃ q, End B q := by
  have hc := convex_simplex (α := X)
  have hk := isCompact_simplex (α := X)
  have hne : (simplex X).Nonempty :=
    ⟨fun _ => 1 / Fintype.card X, fun _ => by positivity, by simp [Finset.card_univ]⟩
  let f : (X → ℝ) → (X → ℝ) → ℝ := fun q p => form B q q - form B p q
  have hcont : Continuous fun z : (X → ℝ) × (X → ℝ) => f z.1 z.2 := by
    simp only [f, form]; fun_prop
  have hquad : ConvexOn ℝ (simplex X) fun q => form B q q := by
    refine ⟨hc, fun p hp q hq a b ha hb hab => ?_⟩
    beta_reduce
    rw [form_mix B p q hab, smul_eq_mul, smul_eq_mul]
    have := hnn (fun x => p x - q x) (by rw [sum_sub_distrib, hp.2, hq.2, sub_self])
    have := mul_nonneg (mul_nonneg ha hb) this
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := f) hne hc hk
    (fun p _ => (hcont.comp (by fun_prop : Continuous fun q : X → ℝ => (q, p))).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun p _ => by
      have h := (lin_convex (fun y => ∑ x, p x * B x y) hc).2
      have e : (fun q : X → ℝ => f q p) = (fun q => form B q q) - fun q => ∑ y, q y * ∑ x, p x * B x y := by
        funext q
        simp only [f, Pi.sub_apply, form, mul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
      rw [e]; exact (hquad.sub h).quasiconvexOn)
    hc hne hk
    (fun q _ => (hcont.comp (by fun_prop : Continuous fun p : X → ℝ => (q, p))).upperSemicontinuous.upperSemicontinuousOn _)
    (fun q _ => by
      have h := (lin_convex (tal B q) hc).1
      have e : (fun p : X → ℝ => f q p) = (fun _ => form B q q) - fun p => ∑ x, p x * tal B q x := by
        funext p; simp only [f, Pi.sub_apply, form_eq_tal]
      rw [e]; exact ((concaveOn_const _ hc).sub h).quasiconcaveOn)
  refine ⟨a, ha.1, ha.2, fun p hp hp1 => ?_⟩
  have h1 := hab b hb p ⟨hp, hp1⟩
  simp only [f, sub_self] at h1
  linarith

/-- **Proposition 3 (1).** If the form is positive there is exactly one end. -/
theorem existsUnique_end [Nonempty X] {B : X → X → ℝ}
    (hpos : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → ξ ≠ 0 → 0 < form B ξ ξ) : ∃! q, End B q := by
  obtain ⟨q, hq⟩ := exists_end (B := B) fun ξ h => by
    by_cases h0 : ξ = 0
    · simp [h0, form]
    · exact (hpos ξ h h0).le
  exact ⟨q, hq, fun p hp => ends_unique hpos hp hq⟩

/-! ### The gap -/

section Gap

variable [Nonempty X]

/-- The least tally against `q`. -/
noncomputable def least (B : X → X → ℝ) (q : X → ℝ) : ℝ := univ.inf' univ_nonempty (tal B q)

/-- The gap `qᵀBq - min_x (Bq)_x`. -/
noncomputable def gap (B : X → X → ℝ) (q : X → ℝ) : ℝ := form B q q - least B q

lemma least_le (B : X → X → ℝ) (q : X → ℝ) (x : X) : least B q ≤ tal B q x :=
  inf'_le _ (mem_univ x)

lemma least_le_form (B : X → X → ℝ) {p : X → ℝ} (q : X → ℝ) (hp : p ∈ simplex X) :
    least B q ≤ form B p q := by
  rw [form_eq_tal]
  calc least B q = ∑ x, p x * least B q := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (least_le B q x) (hp.1 x)

theorem gap_nonneg (B : X → X → ℝ) {q : X → ℝ} (hq : q ∈ simplex X) : 0 ≤ gap B q :=
  sub_nonneg.2 (least_le_form B q hq)

/-- The gap is zero at the ends only. -/
theorem gap_eq_zero_iff (B : X → X → ℝ) {q : X → ℝ} (hq : q ∈ simplex X) :
    gap B q = 0 ↔ End B q := by
  classical
  constructor
  · intro h
    refine ⟨hq.1, hq.2, fun p hp hp1 => ?_⟩
    have := least_le_form B q ⟨hp, hp1⟩
    unfold gap at h; linarith
  · intro h
    obtain ⟨x, -, hx⟩ := exists_mem_eq_inf' (univ_nonempty (α := X)) (tal B q)
    have h1 := h.2.2 (Pi.single x 1) (fun y => by
      by_cases e : y = x
      · subst e; simp
      · simp [e]) (by simp)
    have h2 : form B (Pi.single x 1) q = least B q := by
      rw [form_eq_tal, least, hx]; simp [Pi.single_apply]
    have := gap_nonneg B hq
    unfold gap at this ⊢; linarith

lemma continuous_gap (B : X → X → ℝ) : Continuous (gap B) := by
  refine Continuous.sub (by unfold form; fun_prop) ?_
  exact Continuous.finset_inf'_apply _ fun x _ => by unfold tal; fun_prop

end Gap

/-! ### Absolutely continuous functions -/

/-- An absolutely continuous function whose derivative is nowhere positive, up to a null set,
does not grow. -/
lemma le_of_ae_deriv_nonpos {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (h : ∀ᵐ t, 0 ≤ t → ∀ d, HasDerivAt f d t → d ≤ 0) : f T ≤ f 0 := by
  have h1 := hf.integral_deriv_eq_sub
  have h2 : ∫ t in (0 : ℝ)..T, deriv f t ≤ ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
    refine intervalIntegral.integral_mono_ae_restrict hT hf.intervalIntegrable_deriv (by simp) ?_
    rw [EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h, hf.ae_differentiableAt] with t ht hd hm
    exact ht hm.1 _ (hd (by rwa [Set.uIcc_of_le hT])).hasDerivAt
  simp only [intervalIntegral.integral_zero] at h2
  linarith

lemma ac_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i s hi ih => simpa [sum_insert hi] using (h i).fun_add ih

lemma ac_min {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (f ⊓ g) a b := by
  have h := ((hf.add hg).sub
    ((lipschitzWith_one_norm (E := ℝ)).comp_absolutelyContinuousOnInterval (hf.sub hg))).const_mul
      (1 / 2)
  convert h using 2 with t
  simp only [Pi.inf_apply, Pi.sub_apply, Pi.add_apply, Function.comp, Real.norm_eq_abs]
  rcases le_total (f t) (g t) with e | e
  · rw [min_eq_left e, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right e, abs_of_nonneg (by linarith)]; ring

lemma ac_exp (T : ℝ) : AbsolutelyContinuousOnInterval Real.exp 0 T :=
  (Real.contDiff_exp (n := 1)).contDiffOn.absolutelyContinuousOnInterval

/-! ### The play -/

/-- A play with memory, in logarithmic time from `0` on. -/
structure Play (B : X → X → ℝ) (q : ℝ → X → ℝ) : Prop where
  /-- Each frequency is absolutely continuous. -/
  ac : ∀ x T, 0 ≤ T → AbsolutelyContinuousOnInterval (fun t => q t x) 0 T
  /-- At almost every time the path moves towards a lottery on the least tallies. -/
  moves : ∀ᵐ t : ℝ, 0 ≤ t → ∃ m ∈ simplex X, (∀ x, 0 < m x → ∀ y, tal B (q t) x ≤ tal B (q t) y) ∧
    ∀ x, HasDerivAt (fun s => q s x) (m x - q t x) t

variable {B : X → X → ℝ} {q : ℝ → X → ℝ}

/-- A play that starts at a lottery stays among the lotteries. -/
theorem Play.lottery (h : Play B q) (h0 : q 0 ∈ simplex X) {T : ℝ} (hT : 0 ≤ T) :
    q T ∈ simplex X := by
  have e := Real.exp_pos T
  constructor
  · intro x
    have h1 := le_of_ae_deriv_nonpos (f := fun t => -(Real.exp t * q t x)) hT
      ((ac_exp T).fun_mul (h.ac x T hT)).fun_neg (by
        filter_upwards [h.moves] with t ht h0t d hd
        obtain ⟨m, hm, -, hq⟩ := ht h0t
        rw [hd.unique ((Real.hasDerivAt_exp t).mul (hq x)).neg]
        have := mul_nonneg (Real.exp_pos t).le (hm.1 x)
        linarith)
    have h2 := h0.1 x
    simp only [Real.exp_zero, one_mul] at h1
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ Real.exp T * q T x) e
  · have hder : ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (fun t => Real.exp t * (∑ x, q t x - 1)) 0 t := by
      filter_upwards [h.moves] with t ht h0t
      obtain ⟨m, hm, -, hq⟩ := ht h0t
      have h1 := (Real.hasDerivAt_exp t).mul
        ((HasDerivAt.fun_sum fun x (_ : x ∈ univ) => hq x).sub_const 1)
      rw [sum_sub_distrib, hm.2] at h1
      convert h1 using 1; ring
    have hac : AbsolutelyContinuousOnInterval (fun t => Real.exp t * (∑ x, q t x - 1)) 0 T :=
      (ac_exp T).fun_mul ((ac_sum univ fun x => h.ac x T hT).fun_sub
        (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
    have h1 := le_of_ae_deriv_nonpos hT hac (by
      filter_upwards [hder] with t ht h0t d hd
      exact (hd.unique (ht h0t)).le)
    have h2 := le_of_ae_deriv_nonpos hT hac.fun_neg (by
      filter_upwards [hder] with t ht h0t d hd
      rw [hd.unique (ht h0t).neg, neg_zero])
    simp only [h0.2, sub_self, mul_zero, neg_zero] at h1 h2
    have h3 : Real.exp T * (∑ x, q T x - 1) = 0 := by linarith
    have := (mul_eq_zero.1 h3).resolve_left e.ne'
    linarith

lemma tal_hasDerivAt (B : X → X → ℝ) {d : X → ℝ} {t : ℝ}
    (hq : ∀ x, HasDerivAt (fun s => q s x) (d x) t) (x : X) :
    HasDerivAt (fun s => tal B (q s) x) (tal B d x) t :=
  HasDerivAt.fun_sum fun y _ => (hq y).const_mul (B x y)

lemma form_hasDerivAt (B : X → X → ℝ) {d : X → ℝ} {t : ℝ}
    (hq : ∀ x, HasDerivAt (fun s => q s x) (d x) t) :
    HasDerivAt (fun s => form B (q s) (q s)) (form B d (q t) + form B (q t) d) t := by
  simp only [form_eq_tal, ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun x _ => (hq x).mul (tal_hasDerivAt B hq x)

section Limit

variable [Nonempty X]

lemma least_ac (h : Play B q) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => least B (q t)) 0 T := by
  have h1 : AbsolutelyContinuousOnInterval
      (univ.inf' univ_nonempty fun x t => tal B (q t) x) 0 T :=
    inf'_induction univ_nonempty (fun x t => tal B (q t) x)
      (p := fun f : ℝ → ℝ => AbsolutelyContinuousOnInterval f 0 T)
      (fun _ hf _ hg => ac_min hf hg)
      (fun x _ => ac_sum univ fun y => (h.ac y T hT).const_mul (B x y))
  convert h1 using 1
  funext t
  simp [least, Finset.inf'_apply]

/-- Where the least tally has a derivative, it is that of every candidate on which the lottery `m`
of least tallies lies, and so the mean of these. -/
lemma least_hasDerivAt {m d : X → ℝ} {t l : ℝ} (hm : m ∈ simplex X)
    (hmin : ∀ x, 0 < m x → ∀ y, tal B (q t) x ≤ tal B (q t) y)
    (hq : ∀ x, HasDerivAt (fun s => q s x) (d x) t)
    (hl : HasDerivAt (fun s => least B (q s)) l t) :
    l = form B m d ∧ least B (q t) = form B m (q t) := by
  have hat : ∀ x, 0 < m x → least B (q t) = tal B (q t) x := fun x hx =>
    le_antisymm (least_le B _ x) (le_inf' _ _ fun y _ => hmin x hx y)
  have hd : ∀ x, 0 < m x → l = tal B d x := fun x hx => by
    have h1 : IsLocalMin (fun s => tal B (q s) x - least B (q s)) t :=
      Eventually.of_forall fun s => by
        have := least_le B (q s) x
        have := hat x hx
        beta_reduce; linarith
    have := h1.hasDerivAt_eq_zero ((tal_hasDerivAt B hq x).sub hl)
    linarith
  have key : ∀ (c : ℝ) (g : X → ℝ), (∀ x, 0 < m x → c = g x) → c = ∑ x, m x * g x := by
    intro c g hg
    calc c = ∑ x, m x * c := by rw [← sum_mul, hm.2, one_mul]
      _ = _ := sum_congr rfl fun x _ => by
        rcases (hm.1 x).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · rw [hg x h]
  rw [form_eq_tal, form_eq_tal]
  exact ⟨key _ _ hd, key _ _ hat⟩

/-- **Proposition 3 (2), the rate.** -/
theorem gap_le (hnn : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → 0 ≤ form B ξ ξ) (h : Play B q)
    (h0 : q 0 ∈ simplex X) {T : ℝ} (hT : 0 ≤ T) :
    gap B (q T) ≤ Real.exp (-T) * gap B (q 0) := by
  have hform : AbsolutelyContinuousOnInterval (fun t => form B (q t) (q t)) 0 T := by
    simp only [form_eq_tal]
    exact ac_sum univ fun x => (h.ac x T hT).fun_mul
      (ac_sum univ fun y => (h.ac y T hT).const_mul (B x y))
  have hac : AbsolutelyContinuousOnInterval (fun t => Real.exp t * gap B (q t)) 0 T :=
    (ac_exp T).fun_mul (hform.fun_sub (least_ac h hT))
  have hlT : ∀ᵐ t : ℝ, t ∈ Set.uIcc 0 T → DifferentiableAt ℝ (fun t => least B (q t)) t :=
    (least_ac h hT).ae_differentiableAt
  -- outside `[0, T]` nothing is claimed, so the path is compared on `[0, T]` only
  have h1 : ∫ t in (0 : ℝ)..T, deriv (fun t => Real.exp t * gap B (q t)) t
      ≤ ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
    refine intervalIntegral.integral_mono_ae_restrict hT hac.intervalIntegrable_deriv (by simp) ?_
    rw [EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.moves, hlT] with t ht hl htm
    obtain ⟨m, hm, hmin, hq⟩ := ht htm.1
    have hl' := (hl (by rwa [Set.uIcc_of_le hT])).hasDerivAt
    obtain ⟨e1, e2⟩ := least_hasDerivAt hm hmin hq hl'
    have hd := (Real.hasDerivAt_exp t).mul ((form_hasDerivAt B hq).sub hl')
    have hr := gap_rate hnn hm.2 (h.lottery h0 htm.1).2
    rw [e1] at hd
    have hd' : deriv (fun t => Real.exp t * gap B (q t)) t = _ := hd.deriv
    rw [hd']
    simp only [Pi.sub_apply, e2]
    have := mul_nonneg (Real.exp_pos t).le (sub_nonneg.2 hr)
    nlinarith
  rw [hac.integral_deriv_eq_sub] at h1
  simp only [intervalIntegral.integral_zero, Real.exp_zero, one_mul] at h1
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos T)]
  linarith

/-- **Proposition 3 (2), the rate in rounds.** If the play starts after `s₀` rounds, the gap after
`s` rounds is at most `s₀ / s` times the gap at the start. -/
theorem gap_le_rounds (hnn : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → 0 ≤ form B ξ ξ) (h : Play B q)
    (h0 : q 0 ∈ simplex X) {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s) :
    gap B (q (Real.log (s / s₀))) ≤ s₀ / s * gap B (q 0) := by
  have h1 := gap_le hnn h h0 (Real.log_nonneg ((one_le_div hs₀).2 hs))
  rwa [Real.exp_neg, Real.exp_log (div_pos (hs₀.trans_le hs) hs₀), inv_div] at h1

/-- **Proposition 3 (2), the limit.** If the form is positive, a play from any lottery tends to the
one end. -/
theorem play_tendsto (hpos : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → ξ ≠ 0 → 0 < form B ξ ξ) (h : Play B q)
    (h0 : q 0 ∈ simplex X) {p : X → ℝ} (hp : End B p) : Tendsto q atTop (𝓝 p) := by
  have hnn : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → 0 ≤ form B ξ ξ := fun ξ hξ => by
    by_cases e : ξ = 0
    · simp [e, form]
    · exact (hpos ξ hξ e).le
  have hg : Tendsto (fun t => gap B (q t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t => Real.exp (-t) * gap B (q 0)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (gap B (q 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using gap_nonneg B (h.lottery h0 ht)
    · filter_upwards [eventually_ge_atTop 0] with t ht using gap_le hnn h h0 ht
  refine isCompact_simplex.tendsto_nhds_of_unique_mapClusterPt
    (by filter_upwards [eventually_ge_atTop 0] with t ht using h.lottery h0 ht) fun x hx hcl => ?_
  have h1 : MapClusterPt (gap B x) atTop (gap B ∘ q) :=
    hcl.continuousAt_comp (continuous_gap B).continuousAt
  have h2 : gap B x = 0 := by
    have : (𝓝 (gap B x) ⊓ 𝓝 0).NeBot := NeBot.mono h1 (inf_le_inf_left _ hg)
    exact eq_of_nhds_neBot this
  exact ends_unique hpos ((gap_eq_zero_iff B hx).1 h2) hp

end Limit

/-! ### From the voters -/

section Voters

open TiesOfThree Classical

variable {V : Type*} [Fintype V] {p : V → ℝ} {u : V → Fin 3 → ℝ}

/-- If every voter likes the middle candidate better than the mean of the others, each voter has
`z` first, last, or in the middle and above the mean. -/
lemma shares_sum (hp1 : ∑ v, p v = 1) (hmid : ∀ v z, Mid (u v) z → Above (u v) z) (hs : Strict u)
    (z : Fin 3) : fS p u z + lS p u z + kS p u z = 1 := by
  unfold fS lS kS share
  rw [← sum_add_distrib, ← sum_add_distrib, ← hp1]
  refine sum_congr rfl fun v _ => ?_
  have h1 : u v (o1 z) ≠ u v z := fun e => o1_ne z (hs v e)
  by_cases ht : TiesOfThree.Top (u v) z
  · have hb : ¬ TiesOfThree.Bot (u v) z := fun hb => by
      have := ht.1; have := hb.1; linarith
    simp [ht, hb, Mid]
  · by_cases hb : TiesOfThree.Bot (u v) z
    · simp [ht, hb, Mid]
    · have hM : Mid (u v) z := ⟨ht, hb⟩
      simp [ht, hb, hM, hmid v z hM]

/-- **Corollary 4 (1), from the voters.** -/
theorem liked_middle_reached (hs : Strict u) (hp1 : ∑ v, p v = 1)
    (hmid : ∀ v z, Mid (u v) z → Above (u v) z) (hf : ∀ z, fS p u z < 1 / 2) :
    ∃! e, End (T p u) e ∧
      ∀ q, Play (T p u) q → q 0 ∈ simplex (Fin 3) → Tendsto q atTop (𝓝 e) := by
  have hpos : ∀ ξ : Fin 3 → ℝ, ∑ x, ξ x = 0 → ξ ≠ 0 → 0 < form (T p u) ξ ξ := fun ξ h h0 => by
    rw [form_tallies hs hp1 h]
    have hc : ∀ z, 0 < lS p u z + kS p u z - 1 / 2 := liked_middle (shares_sum hp1 hmid hs) hf
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
    exact sum_pos' (fun x _ => mul_nonneg (sq_nonneg _) (hc x).le)
      ⟨z, mem_univ z, mul_pos (pow_pos (abs_pos.2 hz) 2 |>.trans_eq (sq_abs _)) (hc z)⟩
  obtain ⟨e, he, hu⟩ := existsUnique_end hpos
  exact ⟨e, ⟨he, fun q h h0 => play_tendsto hpos h h0 he⟩, fun e' h => hu e' h.1⟩

end Voters

end MeanMemory
