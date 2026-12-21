/-
  *Ties of Three* (`notes/strategy/strategic-information/ties-of-three.md`), Section 2, Proposition 1b: when the second
  need not fall, the leader has all the weight in the limit.

  The setting is that of `TiesOfThreeLimit.lean`: each mark is lost with the probability ε, the tallies are independent
  and binomial, the three candidates have M₁, M₂ and M₃ marks before the loss, about T₁, T₂ and T₃ times n, and the
  voter's marks for the two first lift them by a and b. The gain of a mark for the third is `total`.

  * `meet_exists`: if ρ₂ > 1 at the level t of the three (ρ₁ρ₂ρ₃ = 1), there is a level s above t and below T₃ where
    ρ₁ρ₃ = 1, the likeliest meeting of 1 and 3, and ρ₂ > 1 there as well.
  * `cum_div_top`, `loc_cum_one`: where a sequence falls by a factor σ < 1 from one level to the next, its value is small
    against the sum below it, and that sum grows by the factor 1 (the geometric series summed towards the peak).
  * `small_sum`: a sum whose terms are those of a sequence that lies near its level, each times a factor between 0
    and 1 that tends to zero near the level, is small against the sum of that sequence.
  * `high_limit`: **the expected gain, divided by the chance that 1 is level with 3 and 2 below them, tends to
    (1 + 1/ρ₁) (u₃ − u₁)/2**, with ρ₁ at the level s where ρ₁ρ₃ = 1, if ρ₂ > 1 there.
  * `high_approves`, `high_rejects`: so in large electorates the mark for the third is worth giving if u₃ > u₁ and not if
    u₃ < u₁, whatever the marks a and b; and `high_approves_at`, `high_rejects_at` with the hypothesis at the level t of
    the three, as in the note.

  Differences from the proof in the note. The terms in which 2 is on top (the ties of 3 with 2, and the ties of three)
  are bounded by p₂(k) ≤ C₂(k + 1) alone: the gain of such a term is at most the one of a sequence p₃ X C₂(· + 1) or
  p₃ X C₂(· + 2), with X the tally of 1 or the sum below it (shifted by at most one), and every such sequence lies near
  s. The order of likelihood ratios between the tallies of 1 and 2 is not needed, and the voter's marks a and b are
  arbitrary. The constant is (1 + 1/ρ₁(s)) times the gain (u₃ − u₁)/2 of the tie of 1 and 3 at the lower level, since the
  terms at the upper level are 1/ρ₁(s) times as many.

  Not here: an estimate of the error, and the case ρ₂ = 1.
-/
module

public import Mathlib
public import Strategy.TiesOfThreeLimit

@[expose] public section

open Finset Filter Topology

namespace TiesOfThreeLimitHigh

open TiesOfThreeLimit

/-! ### Sums towards the peak -/

/-- The value j levels below, against the value at the level. -/
lemma loc_down {f : ℕ → ℕ → ℝ} {t σ : ℝ} (hf : Loc f t σ) (ht : 0 < t) (hσ : σ ≠ 0) (j : ℕ) :
    Tendsto (fun p : ℕ × ℕ => f p.1 (p.2 - j) / f p.1 p.2) (near t) (𝓝 (σ⁻¹ ^ j)) := by
  induction j with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf.pos] with p h
    rw [Nat.sub_zero, div_self h.ne']
  | succ j ih =>
    rw [pow_succ]
    refine ((ih.comp (near_down ht 1)).mul (hf.below ht hσ)).congr' ?_
    filter_upwards [(near_down ht 1).eventually hf.pos] with p h1
    simp only [Function.comp]
    rw [div_mul_div_cancel₀ h1.ne', Nat.sub_sub, add_comm 1 j]

/-- Where the factor is below 1, the sum below a level is large against the value at the level. -/
lemma cum_div_top {f : ℕ → ℕ → ℝ} {t σ : ℝ} (hf : Loc f t σ) (hT : ∀ n, TP (f n)) (ht : 0 < t) (σ0 : 0 < σ)
    (σ1 : σ < 1) : Tendsto (fun p : ℕ × ℕ => cum (f p.1) p.2 / f p.1 p.2) (near t) atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * B)
  have each : ∀ j ∈ range m, ∀ᶠ p in near t, (1 : ℝ) / 2 < f p.1 (p.2 - (j + 1)) / f p.1 p.2 := fun j _ => by
    refine (loc_down hf ht σ0.ne' (j + 1)).eventually (lt_mem_nhds ?_)
    have : 1 ≤ σ⁻¹ ^ (j + 1) := one_le_pow₀ ((one_le_inv₀ σ0).2 σ1.le)
    linarith
  filter_upwards [(eventually_all_finset _).2 each, near_large ht m, hf.pos] with p h hk hp
  have sub : ∑ j ∈ range m, f p.1 (p.2 - (j + 1)) ≤ cum (f p.1) p.2 := by
    have e : cum (f p.1) p.2 = ∑ j ∈ range p.2, f p.1 (p.2 - (j + 1)) := by
      rw [cum]
      refine (sum_range_reflect (f p.1) p.2).symm.trans (sum_congr rfl fun j _ => ?_)
      rw [Nat.sub_sub, add_comm 1 j]
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun _ _ _ => (hT _).nn _
  have low : (m : ℝ) / 2 ≤ ∑ j ∈ range m, f p.1 (p.2 - (j + 1)) / f p.1 p.2 := by
    have := sum_le_sum fun j hj => (h j hj).le
    rwa [sum_const, card_range, nsmul_eq_mul, mul_one_div] at this
  rw [← sum_div] at low
  have := div_le_div_of_nonneg_right sub hp.le
  linarith

/-- So the value is small against the sum below it. -/
lemma tal_div_cum {f : ℕ → ℕ → ℝ} {t σ : ℝ} (hf : Loc f t σ) (hT : ∀ n, TP (f n)) (ht : 0 < t) (σ0 : 0 < σ)
    (σ1 : σ < 1) : Tendsto (fun p : ℕ × ℕ => f p.1 p.2 / cum (f p.1) p.2) (near t) (𝓝 0) :=
  (cum_div_top hf hT ht σ0 σ1).inv_tendsto_atTop.congr fun p => by simp only [Pi.inv_apply, inv_div]

/-- And the sum below the level grows by the factor 1. -/
lemma loc_cum_one {f : ℕ → ℕ → ℝ} {t σ : ℝ} (hf : Loc f t σ) (hT : ∀ n, TP (f n)) (ht : 0 < t) (σ0 : 0 < σ)
    (σ1 : σ < 1) : Loc (fun n => cum (f n)) t 1 := by
  have pos : ∀ᶠ p in near t, 0 < cum (f p.1) p.2 := by
    filter_upwards [(cum_div_top hf hT ht σ0 σ1).eventually_gt_atTop 0, hf.pos] with p a b
    exact (div_pos_iff_of_pos_right b).1 a
  refine ⟨pos, ?_⟩
  have l := (tal_div_cum hf hT ht σ0 σ1).const_add 1
  rw [add_zero] at l
  refine l.congr' ?_
  filter_upwards [pos] with p a
  rw [cum_succ, add_div, div_self a.ne']

/-- The value at a level against the sum up to it. -/
lemma tal_div_cum_succ {f : ℕ → ℕ → ℝ} {t σ : ℝ} (hf : Loc f t σ) (hT : ∀ n, TP (f n)) (ht : 0 < t) (σ0 : 0 < σ)
    (σ1 : σ < 1) : Tendsto (fun p : ℕ × ℕ => f p.1 p.2 / cum (f p.1) (p.2 + 1)) (near t) (𝓝 0) := by
  have L := loc_cum_one hf hT ht σ0 σ1
  have l := (tal_div_cum hf hT ht σ0 σ1).mul (L.lim.inv₀ one_ne_zero)
  rw [zero_mul] at l
  refine l.congr' ?_
  filter_upwards [L.pos] with p a
  rw [inv_div, div_mul_div_cancel₀ a.ne']

lemma tal_eq_cum_mul {f : ℕ → ℝ} (hf : TP f) (k : ℕ) : f k = cum f (k + 1) * (f k / cum f (k + 1)) := by
  rcases eq_or_ne (cum f (k + 1)) 0 with h | h
  · have a : f k ≤ cum f (k + 1) := by
      rw [cum_succ]; linarith [(hf.cum).nn k]
    rw [h] at a ⊢
    simp only [zero_mul]
    exact le_antisymm a (hf.nn k)
  · rw [mul_div_cancel₀ _ h]

lemma tal_div_cum_le {f : ℕ → ℝ} (hf : TP f) (k : ℕ) : f k / cum f (k + 1) ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (hf.cum.nn _)
  rw [cum_succ]; linarith [(hf.cum).nn k]

/-! ### Small parts of a sum that lies near its level -/

/-- A sum whose terms are those of a sequence that lies near its level, each times a factor between 0 and 1 that tends
to zero near the level, is small against the sum of that sequence. -/
lemma small_sum {N : ℕ → ℕ} {H z : ℕ → ℕ → ℝ} {t : ℝ} (hH : Peak N H t) (ht : 0 < t) (z0 : ∀ n k, 0 ≤ z n k)
    (z1 : ∀ n k, z n k ≤ 1) (hz : Tendsto (fun p : ℕ × ℕ => z p.1 p.2) (near t) (𝓝 0)) :
    Tendsto (fun n => (∑ k ∈ range (N n), H n k * z n k) / ∑ k ∈ range (N n), H n k) atTop (𝓝 0) := by
  have nn := fun n => (hH.tp n).nn
  rw [tendsto_order]
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · filter_upwards with n
    exact he.trans_le (div_nonneg (sum_nonneg fun k _ => mul_nonneg (nn n k) (z0 n k)) (sum_nonneg fun k _ => nn n k))
  · have η0 : 0 < e / 3 := by linarith
    obtain ⟨δ, hδ, win⟩ := window (hz.eventually (gt_mem_nhds η0))
    filter_upwards [win, conc hH ht hδ η0, sum_pos_of_peak hH ht] with n w o pos
    set P : ℕ → Prop := fun k => |(k : ℝ) / n - t| < δ
    have s1 := sum_filter_add_sum_filter_not (range (N n)) P (fun k => H n k * z n k)
    have s2 := sum_filter_add_sum_filter_not (range (N n)) P (H n)
    have i1 : ∑ k ∈ (range (N n)).filter P, H n k * z n k ≤ e / 3 * ∑ k ∈ (range (N n)).filter P, H n k := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [mul_comm (e / 3)]
      exact mul_le_mul_of_nonneg_left (w k (mem_filter.1 hk).2).le (nn n k)
    have i2 : ∑ k ∈ (range (N n)).filter (fun k => ¬ P k), H n k * z n k ≤
        ∑ k ∈ (range (N n)).filter (fun k => ¬ P k), H n k :=
      sum_le_sum fun k _ => mul_le_of_le_one_right (nn n k) (z1 n k)
    have i3 : 0 ≤ ∑ k ∈ (range (N n)).filter (fun k => ¬ P k), H n k := sum_nonneg fun k _ => nn n k
    have i4 : 0 ≤ ∑ k ∈ (range (N n)).filter P, H n k := sum_nonneg fun k _ => nn n k
    have i5 := mul_le_mul_of_nonneg_left (show ∑ k ∈ (range (N n)).filter P, H n k ≤ ∑ k ∈ range (N n), H n k by
      linarith) η0.le
    rw [div_lt_iff₀ pos]
    nlinarith

/-! ### The level of 1 and 3 -/

variable {ε T₁ T₂ T₃ s : ℝ} {M₁ M₂ M₃ : ℕ → ℕ}

lemma rho_lt (h1 : ε < 1) (hs : 0 < s) {T T' : ℝ} (hT : s < T) (hTT : T < T') (h0 : 0 < ε) :
    rho ε T' s < rho ε T s := by
  have b1 : 0 < 1 - ε := by linarith
  unfold rho
  exact div_lt_div_of_pos_left (by positivity) (mul_pos (by linarith) b1) (mul_lt_mul_of_pos_right (by linarith) b1)

/-- If ρ₂ > 1 at the level of the three, the level where ρ₁ρ₃ = 1 lies above it, and ρ₂ > 1 there as well. -/
theorem meet_exists {t : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (ht : 0 < t) (h3 : t < T₃) (h2 : T₃ < T₂) (h12 : T₂ < T₁)
    (hl : rho ε T₁ t * rho ε T₂ t * rho ε T₃ t = 1) (hr : 1 < rho ε T₂ t) :
    ∃ s, t < s ∧ s < T₃ ∧ rho ε T₁ s * rho ε T₃ s = 1 ∧ 1 < rho ε T₂ s := by
  have b : 0 < 1 - ε := by linarith
  have p1 := rho_pos h0 h1 ht (by linarith : t < T₁)
  have p3 := rho_pos h0 h1 ht h3
  have lt : rho ε T₁ t * rho ε T₃ t < 1 := by
    have : rho ε T₁ t * rho ε T₃ t * rho ε T₂ t = 1 := by rw [← hl]; ring
    nlinarith [mul_pos p1 p3]
  set g : ℝ → ℝ := fun x => (x * ε) ^ 2 - (T₁ - x) * (T₃ - x) * (1 - ε) ^ 2 with hg
  have c1 : 0 < T₁ - t := by linarith
  have c3 : 0 < T₃ - t := by linarith
  have gt : g t < 0 := by
    have e : rho ε T₁ t * rho ε T₃ t = (t * ε) ^ 2 / ((T₁ - t) * (T₃ - t) * (1 - ε) ^ 2) := by
      unfold rho; rw [div_mul_div_comm]; ring
    rw [e, div_lt_one (mul_pos (mul_pos c1 c3) (pow_pos b 2))] at lt
    simp only [hg]; linarith
  have g3 : 0 < g T₃ := by
    simp only [hg, sub_self, mul_zero, zero_mul, sub_zero]; exact pow_pos (mul_pos (by linarith) h0) 2
  obtain ⟨s, ⟨a1, a2⟩, e⟩ := intermediate_value_Icc h3.le (f := g) (by fun_prop) ⟨gt.le, g3.le⟩
  have st : t < s := lt_of_le_of_ne a1 fun h => by rw [← h] at e; exact gt.ne e
  have s3 : s < T₃ := lt_of_le_of_ne a2 fun h => by rw [h] at e; exact g3.ne' e
  refine ⟨s, st, s3, ?_, hr.trans (rho_mono h0 h1 ht st (by linarith))⟩
  have d1 : T₁ - s ≠ 0 := by linarith
  have d3 : T₃ - s ≠ 0 := by linarith
  have e' : (s * ε) ^ 2 = (T₁ - s) * (T₃ - s) * (1 - ε) ^ 2 := by simp only [hg] at e; linarith
  unfold rho
  rw [div_mul_div_comm, div_eq_one_iff_eq (by simp only [ne_eq, mul_eq_zero, d1, d3, b.ne', or_self,
    not_false_eq_true])]
  linear_combination e'

/-- The chance that 1 is level with 3 and 2 is below them, before the mark for the third. -/
noncomputable def pair (ε : ℝ) (M₁ M₂ M₃ a b : ℕ) : ℝ :=
  ∑ k ∈ range (M₃ + 1), bin ε M₃ k * (tal ε M₁ a k * cum (tal ε M₂ b) k)

/-- **Proposition 1b, the limit.** If ρ₂ > 1 at the level s where ρ₁ρ₃ = 1, the expected gain of the mark for the
third, divided by the chance that 1 is level with 3 and 2 below them, tends to (1 + 1/ρ₁(s)) (u₃ − u₁)/2. -/
theorem high_limit (h0 : 0 < ε) (h1 : ε < 1) (hM₁ : Tendsto (fun n => (M₁ n : ℝ) / n) atTop (𝓝 T₁))
    (hM₂ : Tendsto (fun n => (M₂ n : ℝ) / n) atTop (𝓝 T₂)) (hM₃ : Tendsto (fun n => (M₃ n : ℝ) / n) atTop (𝓝 T₃))
    (hs : 0 < s) (h3 : s < T₃) (h2 : T₃ < T₂) (h12 : T₂ < T₁)
    (hl : rho ε T₁ s * rho ε T₃ s = 1) (hr : 1 < rho ε T₂ s) (u : Fin 3 → ℝ) (a b : ℕ) :
    Tendsto (fun n => total ε u (M₁ n) (M₂ n) (M₃ n) a b / pair ε (M₁ n) (M₂ n) (M₃ n) a b) atTop
      (𝓝 ((1 + (rho ε T₁ s)⁻¹) * ((u 2 - u 0) / 2))) := by
  have p1 := rho_pos h0 h1 hs (by linarith : s < T₁)
  have p3 := rho_pos h0 h1 hs h3
  have hr1 : rho ε T₁ s < 1 := by
    have := rho_lt h1 hs h3 (by linarith : T₃ < T₁) h0
    nlinarith
  -- the three tallies
  have P : ∀ n, TP (tal ε (M₁ n) a) := fun n => (bin_tp h0 h1 _).back a
  have Q : ∀ n, TP (tal ε (M₂ n) b) := fun n => (bin_tp h0 h1 _).back b
  have R : ∀ n, TP (bin ε (M₃ n)) := fun n => bin_tp h0 h1 _
  have good : ∀ᶠ x in 𝓝 s, 0 < x ∧ x < T₃ ∧ rho ε T₁ x < 1 ∧ 1 < rho ε T₂ x := by
    filter_upwards [lt_mem_nhds hs, gt_mem_nhds h3,
      (rho_cont h1 (by linarith : s < T₁)).eventually (gt_mem_nhds hr1),
      (rho_cont h1 (by linarith : s < T₂)).eventually (lt_mem_nhds hr)] with x a b c d using ⟨a, b, c, d⟩
  have lp : ∀ x, 0 < x → x < T₃ → Loc (fun n => tal ε (M₁ n) a) x (rho ε T₁ x)⁻¹ := fun x x0 x3 =>
    (bin_loc h0 h1 hM₁ x0 (by linarith)).back x0 a
  have lq : ∀ x, 0 < x → x < T₃ → Loc (fun n => tal ε (M₂ n) b) x (rho ε T₂ x)⁻¹ := fun x x0 x3 =>
    (bin_loc h0 h1 hM₂ x0 (by linarith)).back x0 b
  have lr : ∀ x, 0 < x → x < T₃ → Loc (fun n => bin ε (M₃ n)) x (rho ε T₃ x)⁻¹ := fun x x0 x3 =>
    bin_loc h0 h1 hM₃ x0 x3
  have σ0 : ∀ x, 0 < x → x < T₃ → 0 < (rho ε T₂ x)⁻¹ := fun x x0 x3 => inv_pos.2 (rho_pos h0 h1 x0 (by linarith))
  have lc : ∀ x, 0 < x → x < T₃ → 1 < rho ε T₂ x → Loc (fun n => cum (tal ε (M₂ n) b)) x 1 := fun x x0 x3 r =>
    loc_cum_one (lq x x0 x3) Q x0 (σ0 x x0 x3) (inv_lt_one_of_one_lt₀ r)
  have lcp : ∀ x, 0 < x → x < T₃ → rho ε T₁ x < 1 → Loc (fun n => cum (tal ε (M₁ n) a)) x (rho ε T₁ x)⁻¹ :=
    fun x x0 x3 r => (lp x x0 x3).cum P x0 ((one_lt_inv₀ (rho_pos h0 h1 x0 (by linarith))).2 r)
  -- products of the tally of the third with a sequence that grows like the first and one that grows by the factor 1
  have peak : ∀ f g : ℕ → ℕ → ℝ, (∀ n, TP (f n)) → (∀ n, TP (g n)) →
      (∀ᶠ x in 𝓝 s, Loc f x (rho ε T₁ x)⁻¹ ∧ Loc g x 1) →
      Peak (fun n => M₃ n + 1) (fun n k => bin ε (M₃ n) k * (f n k * g n k)) s := by
    intro f g hf hg hfg
    refine ⟨fun n => (R n).mul ((hf n).mul (hg n)), fun n k hk => ?_, ?_⟩
    · rw [bin, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · filter_upwards [hfg, good] with x ⟨l1, l2⟩ ⟨x0, x3, _, _⟩
      refine ⟨_, (lr x x0 x3).mul (l1.mul l2), fun hx => ?_, fun hx => ?_⟩
      · have a1 := rho_mono h0 h1 hs hx (by linarith : x < T₁)
        have a3 := rho_mono h0 h1 hs hx x3
        rw [mul_one, ← mul_inv]
        refine inv_lt_one_of_one_lt₀ ?_
        calc 1 = rho ε T₁ s * rho ε T₃ s := hl.symm
          _ < rho ε T₁ x * rho ε T₃ x := mul_lt_mul'' a1 a3 p1.le p3.le
          _ = _ := by ring
      · have a1 := rho_mono h0 h1 x0 hx (by linarith : s < T₁)
        have a3 := rho_mono h0 h1 x0 hx h3
        have q1 := rho_pos h0 h1 x0 (by linarith : x < T₁)
        have q3 := rho_pos h0 h1 x0 x3
        rw [mul_one, ← mul_inv]
        refine (one_lt_inv₀ (by positivity)).2 ?_
        calc _ = rho ε T₁ x * rho ε T₃ x := by ring
          _ < rho ε T₁ s * rho ε T₃ s := mul_lt_mul'' a1 a3 q1.le q3.le
          _ = 1 := hl
  -- the sum of the ties of 1 and 3 with 2 below, at the lower and at the upper level
  have base := peak (fun n => tal ε (M₁ n) a) (fun n => cum (tal ε (M₂ n) b)) P (fun n => (Q n).cum) (by
    filter_upwards [good] with x ⟨x0, x3, _, r⟩ using ⟨lp x x0 x3, lc x x0 x3 r⟩)
  have up := peak (fun n k => tal ε (M₁ n) a (k + 1)) (fun n k => cum (tal ε (M₂ n) b) (k + 1))
    (fun n => (P n).shift) (fun n => (Q n).cum.shift) (by
      filter_upwards [good] with x ⟨x0, x3, _, r⟩ using ⟨(lp x x0 x3).shift, (lc x x0 x3 r).shift⟩)
  -- the sequences that bound the terms with 2 on top
  have H3 := peak (fun n => tal ε (M₁ n) a) (fun n k => cum (tal ε (M₂ n) b) (k + 1)) P (fun n => (Q n).cum.shift)
    (by filter_upwards [good] with x ⟨x0, x3, _, r⟩ using ⟨lp x x0 x3, (lc x x0 x3 r).shift⟩)
  have H3a := peak (fun n k => tal ε (M₁ n) a (k + 1)) (fun n k => cum (tal ε (M₂ n) b) (k + 1 + 1))
    (fun n => (P n).shift) (fun n => (Q n).cum.shift.shift) (by
      filter_upwards [good] with x ⟨x0, x3, _, r⟩ using ⟨(lp x x0 x3).shift, (lc x x0 x3 r).shift.shift⟩)
  have H2 := peak (fun n => cum (tal ε (M₁ n) a)) (fun n k => cum (tal ε (M₂ n) b) (k + 1)) (fun n => (P n).cum)
    (fun n => (Q n).cum.shift) (by
      filter_upwards [good] with x ⟨x0, x3, r1, r⟩ using ⟨lcp x x0 x3 r1, (lc x x0 x3 r).shift⟩)
  have H2a := peak (fun n k => cum (tal ε (M₁ n) a) (k + 1)) (fun n k => cum (tal ε (M₂ n) b) (k + 1 + 1))
    (fun n => (P n).cum.shift) (fun n => (Q n).cum.shift.shift) (by
      filter_upwards [good] with x ⟨x0, x3, r1, r⟩ using ⟨(lcp x x0 x3 r1).shift, (lc x x0 x3 r).shift.shift⟩)
  -- the ratios at the level s
  have Lp := lp s hs h3
  have Lq := lq s hs h3
  have Lr := lr s hs h3
  have Lc := lc s hs h3 hr
  have Lc2 := Lc.lim.comp (near_up s)
  have hp := Lp.cum_div P hs ((one_lt_inv₀ p1).2 hr1)
  have pos := sum_pos_of_peak base hs
  have qup := ratio_sum up base hs (c := (rho ε T₁ s)⁻¹ * 1) ((Lp.lim.mul Lc.lim).congr' (by
    filter_upwards [Lp.pos, Lc.pos, Lr.pos] with p a b c
    field_simp))
  have q3 := ratio_sum H3 base hs (c := 1) (Lc.lim.congr' (by
    filter_upwards [Lp.pos, Lc.pos, Lr.pos] with p a b c
    field_simp))
  have q3a := ratio_sum H3a base hs (c := (rho ε T₁ s)⁻¹ * (1 * 1)) ((Lp.lim.mul (Lc2.mul Lc.lim)).congr' (by
    filter_upwards [Lp.pos, Lc.pos, Lr.pos, (near_up s).eventually Lc.pos] with p ha hb hc hd
    simp only [Function.comp] at hd ⊢
    field_simp))
  have q2 := ratio_sum H2 base hs (c := ((rho ε T₁ s)⁻¹ - 1)⁻¹ * 1) ((hp.mul Lc.lim).congr' (by
    filter_upwards [Lp.pos, Lc.pos, Lr.pos] with p a b c
    field_simp))
  have q2a := ratio_sum H2a base hs (c := (((rho ε T₁ s)⁻¹ - 1)⁻¹ + 1) * (1 * 1))
    (((hp.add_const 1).mul (Lc2.mul Lc.lim)).congr' (by
      filter_upwards [Lp.pos, Lc.pos, Lr.pos, (near_up s).eventually Lc.pos] with p ha hb hc hd
      simp only [Function.comp] at hd ⊢
      rw [cum_succ (tal ε (M₁ p.1) a) p.2]
      field_simp))
  -- the factors by which the terms with 2 on top are smaller
  set z : ℕ → ℕ → ℝ := fun n k => tal ε (M₂ n) b k / cum (tal ε (M₂ n) b) (k + 1) with hz
  have z0 : ∀ n k, 0 ≤ z n k := fun n k => div_nonneg ((Q n).nn k) ((Q n).cum.nn _)
  have z1 : ∀ n k, z n k ≤ 1 := fun n k => tal_div_cum_le (Q n) k
  have zl : Tendsto (fun p : ℕ × ℕ => z p.1 p.2) (near s) (𝓝 0) :=
    tal_div_cum_succ Lq Q hs (σ0 s hs h3) (inv_lt_one_of_one_lt₀ hr)
  have zl' : Tendsto (fun p : ℕ × ℕ => z p.1 (p.2 + 1)) (near s) (𝓝 0) := zl.comp (near_up s)
  have zeq : ∀ n k, tal ε (M₂ n) b k = cum (tal ε (M₂ n) b) (k + 1) * z n k := fun n k => tal_eq_cum_mul (Q n) k
  have small : ∀ {H : ℕ → ℕ → ℝ} {w : ℕ → ℕ → ℝ} {c : ℝ}, Peak (fun n => M₃ n + 1) H s → (∀ n k, 0 ≤ w n k) →
      (∀ n k, w n k ≤ 1) → Tendsto (fun p : ℕ × ℕ => w p.1 p.2) (near s) (𝓝 0) →
      Tendsto (fun n => (∑ k ∈ range (M₃ n + 1), H n k) / pair ε (M₁ n) (M₂ n) (M₃ n) a b) atTop (𝓝 c) →
      Tendsto (fun n => (∑ k ∈ range (M₃ n + 1), H n k * w n k) / pair ε (M₁ n) (M₂ n) (M₃ n) a b) atTop (𝓝 0) := by
    intro H w c hH w0 w1 hw hc
    have l := (small_sum hH hs w0 w1 hw).mul hc
    rw [zero_mul] at l
    refine l.congr' ?_
    filter_upwards [sum_pos_of_peak hH hs] with n hn
    rw [div_mul_div_cancel₀ hn.ne']
  have s3 := small H3 z0 z1 zl q3
  have s3a := small H3a (fun n k => z0 n (k + 1)) (fun n k => z1 n (k + 1)) zl' q3a
  have s2 := small H2 z0 z1 zl q2
  have s2a := small H2a (fun n k => z0 n (k + 1)) (fun n k => z1 n (k + 1)) zl' q2a
  have all := (((s3a.mul_const ((2 * u 2 - u 0 - u 1) / 6)).add (s3.mul_const ((2 * u 2 - u 0 - u 1) / 3))).add
    ((qup.mul_const ((u 2 - u 0) / 2)).add_const ((u 2 - u 0) / 2))).add
    ((s2a.mul_const ((u 2 - u 1) / 2)).add (s2.mul_const ((u 2 - u 1) / 2)))
  have val : 0 * ((2 * u 2 - u 0 - u 1) / 6) + 0 * ((2 * u 2 - u 0 - u 1) / 3) +
      ((rho ε T₁ s)⁻¹ * 1 * ((u 2 - u 0) / 2) + (u 2 - u 0) / 2) +
      (0 * ((u 2 - u 1) / 2) + 0 * ((u 2 - u 1) / 2)) = (1 + (rho ε T₁ s)⁻¹) * ((u 2 - u 0) / 2) := by ring
  rw [val] at all
  refine all.congr' ?_
  filter_upwards [pos] with n hn
  change 0 < pair ε (M₁ n) (M₂ n) (M₃ n) a b at hn
  have e3a : ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (tal ε (M₁ n) a (k + 1) * tal ε (M₂ n) b (k + 1)) =
      ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (tal ε (M₁ n) a (k + 1) * cum (tal ε (M₂ n) b) (k + 1 + 1)) *
        z n (k + 1) := sum_congr rfl fun k _ => by rw [zeq n (k + 1)]; ring
  have e3 : level ε (M₁ n) (M₂ n) (M₃ n) a b =
      ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (tal ε (M₁ n) a k * cum (tal ε (M₂ n) b) (k + 1)) * z n k :=
    sum_congr rfl fun k _ => by rw [zeq n k]; ring
  have e2a : ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (tal ε (M₂ n) b (k + 1) * cum (tal ε (M₁ n) a) (k + 1)) =
      ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (cum (tal ε (M₁ n) a) (k + 1) * cum (tal ε (M₂ n) b) (k + 1 + 1)) *
        z n (k + 1) := sum_congr rfl fun k _ => by rw [zeq n (k + 1)]; ring
  have e2 : ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (tal ε (M₂ n) b k * cum (tal ε (M₁ n) a) k) =
      ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (cum (tal ε (M₁ n) a) k * cum (tal ε (M₂ n) b) (k + 1)) * z n k :=
    sum_congr rfl fun k _ => by rw [zeq n k]; ring
  have key : ∀ A B C E F X p q r w : ℝ, X ≠ 0 → A / X * p + B / X * q + (C / X * r + r) + (E / X * w + F / X * w) =
      (A * p + B * q + (C * r + X * r) + (E * w + F * w)) / X := fun A B C E F X p q r w hX => by
    field_simp
  rw [total_eq, e3a, e3, e2a, e2]
  exact key _ _ _ _ _ _ _ _ _ _ hn.ne'

lemma total_neg (u : Fin 3 → ℝ) (M₁ M₂ M₃ a b : ℕ) :
    total ε (fun x => -u x) M₁ M₂ M₃ a b = -total ε u M₁ M₂ M₃ a b := by
  rw [total_eq, total_eq]; ring

section Decision

variable (h0 : 0 < ε) (h1 : ε < 1) (hM₁ : Tendsto (fun n => (M₁ n : ℝ) / n) atTop (𝓝 T₁))
  (hM₂ : Tendsto (fun n => (M₂ n : ℝ) / n) atTop (𝓝 T₂)) (hM₃ : Tendsto (fun n => (M₃ n : ℝ) / n) atTop (𝓝 T₃))
  (h2 : T₃ < T₂) (h12 : T₂ < T₁) (u : Fin 3 → ℝ) (a b : ℕ)

include h0 h1 hM₁ hM₂ hM₃ h2 h12

/-- **In large electorates the mark for the third is worth giving** if its utility is above that of the leader. -/
theorem high_approves (hs : 0 < s) (h3 : s < T₃) (hl : rho ε T₁ s * rho ε T₃ s = 1) (hr : 1 < rho ε T₂ s)
    (hu : u 0 < u 2) : ∀ᶠ n in atTop, 0 < total ε u (M₁ n) (M₂ n) (M₃ n) a b := by
  have p1 := rho_pos h0 h1 hs (by linarith : s < T₁)
  have lim := high_limit h0 h1 hM₁ hM₂ hM₃ hs h3 h2 h12 hl hr u a b
  filter_upwards [lim.eventually (lt_mem_nhds (mul_pos (by positivity) (by linarith)))] with n hn
  have nn : 0 ≤ pair ε (M₁ n) (M₂ n) (M₃ n) a b := sum_nonneg fun k _ => mul_nonneg ((bin_tp h0 h1 _).nn k)
    (mul_nonneg (((bin_tp h0 h1 _).back a).nn k) (((bin_tp h0 h1 _).back b).cum.nn k))
  exact (div_pos_iff.1 hn).elim (fun h => h.1) fun h => absurd h.2 (not_lt.2 nn)

/-- **And not worth giving** if it is below. -/
theorem high_rejects (hs : 0 < s) (h3 : s < T₃) (hl : rho ε T₁ s * rho ε T₃ s = 1) (hr : 1 < rho ε T₂ s)
    (hu : u 2 < u 0) : ∀ᶠ n in atTop, total ε u (M₁ n) (M₂ n) (M₃ n) a b < 0 := by
  have := high_approves h0 h1 hM₁ hM₂ hM₃ h2 h12 (fun x => -u x) a b hs h3 hl hr (show -u 0 < -u 2 by linarith)
  filter_upwards [this] with n hn
  rw [total_neg] at hn
  linarith

/-- The same, with the hypothesis ρ₂ > 1 at the level t of the three, as in the note. -/
theorem high_approves_at {t : ℝ} (ht : 0 < t) (h3 : t < T₃) (hl : rho ε T₁ t * rho ε T₂ t * rho ε T₃ t = 1)
    (hr : 1 < rho ε T₂ t) (hu : u 0 < u 2) : ∀ᶠ n in atTop, 0 < total ε u (M₁ n) (M₂ n) (M₃ n) a b := by
  obtain ⟨s, ts, s3, hl', hr'⟩ := meet_exists h0 h1 ht h3 h2 h12 hl hr
  exact high_approves h0 h1 hM₁ hM₂ hM₃ h2 h12 u a b (ht.trans ts) s3 hl' hr' hu

theorem high_rejects_at {t : ℝ} (ht : 0 < t) (h3 : t < T₃) (hl : rho ε T₁ t * rho ε T₂ t * rho ε T₃ t = 1)
    (hr : 1 < rho ε T₂ t) (hu : u 2 < u 0) : ∀ᶠ n in atTop, total ε u (M₁ n) (M₂ n) (M₃ n) a b < 0 := by
  obtain ⟨s, ts, s3, hl', hr'⟩ := meet_exists h0 h1 ht h3 h2 h12 hl hr
  exact high_rejects h0 h1 hM₁ hM₂ hM₃ h2 h12 u a b (ht.trans ts) s3 hl' hr' hu

end Decision

end TiesOfThreeLimitHigh
