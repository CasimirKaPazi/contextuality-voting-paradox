/-
  *Ties of Three* (`notes/strategy/strategic-information/ties-of-three.md`), Proposition 1: the step from the binomial
  tallies to the geometric law near the level.

  Each mark is lost with the probability ε, independently, so the tallies are independent and binomial. The three
  candidates have M₁, M₂ and M₃ marks before the loss, about T₁, T₂ and T₃ times n. The gain of a mark for the third is
  summed over all tallies (`total`).

  * `TP`: the inequality f(i + 1) f(j) ≤ f(i) f(j + 1) for j ≤ i. Binomial weights satisfy it, and products, shifts and
    partial sums keep it (`TP.mul`, `TP.shift`, `TP.cum`).
  * `near t`: pairs of a size n and a level k with n large and k/n close to t. `Loc f t σ`: near t the sequence f grows by
    the factor σ from one level to the next.
  * `Loc.cum`: where the factor is above 1, the partial sum below a level is 1/(σ − 1) times the value at the level, as
    in a geometric series, by dominated convergence.
  * `conc`: a sequence of this kind whose factor passes 1 at t lies near the level t n, up to a small part. `ratio_sum`:
    so two of them have sums in the ratio that they have near that level.
  * `cut_limit`: **the expected gain, divided by the chance that all three are level, tends to the gain under the
    geometric law**, with the ratios ρ at the level t where ρ₁ρ₂ρ₃ = 1, if ρ₂ < 1.
  * `level_exists`: this level exists.
  * `approves`, `rejects`: so in large electorates the mark for the third is worth giving if its utility is above the
    weighted mean of Proposition 1, and not if it is below.

  Not here: an estimate of the error, and the case ρ₂ ≥ 1.
-/
module

public import Mathlib
public import Strategy.TiesOfThreeCut

@[expose] public section

open Finset Filter Topology

namespace TiesOfThreeLimit

open TiesOfThree (gain gain_eq weight weight_pos)

/-! ### Sequences with falling ratios -/

/-- Nonnegative, and the ratio of neighbours falls. -/
structure TP (f : ℕ → ℝ) : Prop where
  nn : ∀ k, 0 ≤ f k
  le : ∀ i j, j ≤ i → f (i + 1) * f j ≤ f i * f (j + 1)

/-- The sum of the values below k. -/
def cum (f : ℕ → ℝ) (k : ℕ) : ℝ := ∑ l ∈ range k, f l

lemma cum_succ (f : ℕ → ℝ) (k : ℕ) : cum f (k + 1) = cum f k + f k := sum_range_succ _ _

namespace TP

variable {f g : ℕ → ℝ}

lemma mul (hf : TP f) (hg : TP g) : TP fun k => f k * g k :=
  ⟨fun k => mul_nonneg (hf.nn k) (hg.nn k), fun i j h => by
    have := mul_le_mul (hf.le i j h) (hg.le i j h) (mul_nonneg (hg.nn _) (hg.nn _)) (mul_nonneg (hf.nn _) (hf.nn _))
    calc _ = f (i + 1) * f j * (g (i + 1) * g j) := by ring
      _ ≤ _ := this
      _ = _ := by ring⟩

lemma shift (hf : TP f) : TP fun k => f (k + 1) := ⟨fun k => hf.nn _, fun i j h => hf.le _ _ (by omega)⟩

/-- The sequence moved up by a places. -/
lemma back (hf : TP f) (a : ℕ) : TP fun k => if a ≤ k then f (k - a) else 0 := by
  have nn : ∀ k, 0 ≤ if a ≤ k then f (k - a) else 0 := fun k => by split_ifs; exacts [hf.nn _, le_rfl]
  refine ⟨nn, fun i j h => ?_⟩
  by_cases c : a ≤ j
  · rw [ite_eq_left (by omega), ite_eq_left c, ite_eq_left (by omega), ite_eq_left (by omega),
      show i + 1 - a = i - a + 1 by omega, show j + 1 - a = j - a + 1 by omega]
    exact hf.le _ _ (by omega)
  · rw [ite_eq_right c, mul_zero]
    exact mul_nonneg (nn _) (nn _)

lemma far (hf : TP f) : ∀ r i j, j + r ≤ i + 1 → f (i + r) * f j ≤ f i * f (j + r) := by
  intro r
  induction r with
  | zero => intro i j _; exact le_rfl
  | succ r ih =>
    intro i j h
    refine (hf.le (i + r) j (by omega)).trans ?_
    have := ih i (j + 1) (by omega)
    rwa [show j + 1 + r = j + (r + 1) by ring] at this

lemma many (hf : TP f) {a b : ℕ} (h : a ≤ b) (s : ℕ) : f (b + s) * f a ≤ f b * f (a + s) := by
  rcases le_total s (b - a) with c | c
  · exact hf.far s b a (by omega)
  · have := hf.far (b - a) (a + s) a (by omega)
    rw [show a + s + (b - a) = b + s by omega, show a + (b - a) = b by omega] at this
    linarith

/-- Partial sums keep the property. -/
lemma cum (hf : TP f) : TP (cum f) := by
  have nn : ∀ k, 0 ≤ TiesOfThreeLimit.cum f k := fun k => sum_nonneg fun _ _ => hf.nn _
  refine ⟨nn, fun i j h => ?_⟩
  have key : f i * TiesOfThreeLimit.cum f j ≤ TiesOfThreeLimit.cum f i * f j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have a : f (j + d) * TiesOfThreeLimit.cum f j ≤ f j * ∑ l ∈ range j, f (d + l) := by
      rw [TiesOfThreeLimit.cum, mul_sum, mul_sum]
      refine sum_le_sum fun l hl => ?_
      rw [add_comm d l]
      exact hf.many (mem_range.1 hl).le d
    have b : ∑ l ∈ range j, f (d + l) ≤ TiesOfThreeLimit.cum f (j + d) := by
      rw [TiesOfThreeLimit.cum, add_comm j d, sum_range_add]
      linarith [nn d, show TiesOfThreeLimit.cum f d = ∑ l ∈ range d, f l from rfl]
    have := mul_le_mul_of_nonneg_left b (hf.nn j)
    linarith
  rw [cum_succ, cum_succ]
  linarith

/-- Once the sequence falls by the factor q it goes on falling. -/
lemma fall (hf : TP f) {q : ℝ} {k : ℕ} (hk : 0 < f k) (h : f (k + 1) ≤ q * f k) (hq : 0 ≤ q) :
    ∀ s i, k ≤ i → f (i + s) ≤ q ^ s * f i := by
  have one : ∀ i, k ≤ i → f (i + 1) ≤ q * f i := fun i hi => by
    have a := hf.le i k hi
    have b := mul_le_mul_of_nonneg_left h (hf.nn i)
    have : f (i + 1) * f k ≤ q * f i * f k := by linarith
    exact le_of_mul_le_mul_right this hk
  intro s
  induction s with
  | zero => intro i _; simp
  | succ s ih =>
    intro i hi
    have a := one (i + s) (by omega)
    have b := mul_le_mul_of_nonneg_left (ih i hi) hq
    rw [← add_assoc, pow_succ]
    linarith

/-- As long as it rises by the factor 1/q it has risen before. -/
lemma rise (hf : TP f) {q : ℝ} {k : ℕ} (hk : 0 < f (k + 1)) (h : f k ≤ q * f (k + 1)) (hq : 0 ≤ q) :
    ∀ s i, i + s ≤ k + 1 → f i ≤ q ^ s * f (i + s) := by
  have one : ∀ i, i ≤ k → f i ≤ q * f (i + 1) := fun i hi => by
    have a := hf.le k i hi
    have b := mul_le_mul_of_nonneg_right h (hf.nn (i + 1))
    have : f i * f (k + 1) ≤ q * f (i + 1) * f (k + 1) := by linarith
    exact le_of_mul_le_mul_right this hk
  intro s
  induction s with
  | zero => intro i _; simp
  | succ s ih =>
    intro i hi
    have a := ih i (by omega)
    have b := mul_le_mul_of_nonneg_left (one (i + s) (by omega)) (pow_nonneg hq s)
    rw [← add_assoc, pow_succ]
    linarith

end TP

/-! ### Levels near t -/

/-- Pairs (n, k) with n large and k/n close to t. -/
noncomputable def near (t : ℝ) : Filter (ℕ × ℕ) := comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 t)

instance (t : ℝ) : (near t).IsCountablyGenerated := by unfold near; infer_instance

lemma near_iff {X : Type*} {l : Filter X} {g : X → ℕ × ℕ} {t : ℝ} : Tendsto g l (near t) ↔
    Tendsto (fun x => (g x).1) l atTop ∧ Tendsto (fun x => ((g x).2 : ℝ) / (g x).1) l (𝓝 t) := by
  rw [near, tendsto_comap_iff]
  exact tendsto_prod_iff'

lemma near_size (t : ℝ) : Tendsto (fun p : ℕ × ℕ => p.1) (near t) atTop := (near_iff.1 tendsto_id).1

lemma near_level (t : ℝ) : Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / p.1) (near t) (𝓝 t) := (near_iff.1 tendsto_id).2

lemma near_inv (t : ℝ) (c : ℝ) : Tendsto (fun p : ℕ × ℕ => c / (p.1 : ℝ)) (near t) (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat c).comp (near_size t)

lemma near_large {t : ℝ} (ht : 0 < t) (a : ℕ) : ∀ᶠ p in near t, a ≤ p.2 := by
  have h := (near_level t).sub (near_inv t a)
  rw [sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds ht), (near_size t).eventually_ge_atTop 1] with p h1 h2
  have : (0 : ℝ) < p.1 := by exact_mod_cast h2
  rw [← sub_div, div_pos_iff_of_pos_right this, sub_pos] at h1
  exact_mod_cast h1.le

lemma near_up (t : ℝ) : Tendsto (fun p : ℕ × ℕ => (p.1, p.2 + 1)) (near t) (near t) := by
  refine near_iff.2 ⟨near_size t, ?_⟩
  have h := (near_level t).add (near_inv t 1)
  rw [add_zero] at h
  refine h.congr fun p => ?_
  push_cast; ring

lemma near_down {t : ℝ} (ht : 0 < t) (a : ℕ) : Tendsto (fun p : ℕ × ℕ => (p.1, p.2 - a)) (near t) (near t) := by
  refine near_iff.2 ⟨near_size t, ?_⟩
  have h := (near_level t).sub (near_inv t a)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [near_large ht a] with p hp
  rw [Nat.cast_sub hp]; ring

lemma near_floor {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n : ℕ => (n, ⌊t * n⌋₊)) atTop (near t) :=
  near_iff.2 ⟨tendsto_id, (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop⟩

/-- What holds near t holds at all levels in a window, for large n. -/
lemma window {t : ℝ} {Q : ℕ × ℕ → Prop} (h : ∀ᶠ p in near t, Q p) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, |(k : ℝ) / n - t| < δ → Q (n, k) := by
  rw [near, eventually_comap, eventually_prod_iff] at h
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.1 hB
  exact ⟨δ, hδ, hA.mono fun n hn k hk => hAB hn (hB (by rwa [Real.dist_eq])) (n, k) rfl⟩

/-- Near t the sequence is positive and grows by the factor σ from one level to the next. -/
structure Loc (f : ℕ → ℕ → ℝ) (t σ : ℝ) : Prop where
  pos : ∀ᶠ p in near t, 0 < f p.1 p.2
  lim : Tendsto (fun p : ℕ × ℕ => f p.1 (p.2 + 1) / f p.1 p.2) (near t) (𝓝 σ)

namespace Loc

variable {f g : ℕ → ℕ → ℝ} {t σ τ : ℝ}

lemma mul (hf : Loc f t σ) (hg : Loc g t τ) : Loc (fun n k => f n k * g n k) t (σ * τ) :=
  ⟨by filter_upwards [hf.pos, hg.pos] with p a b using mul_pos a b,
    (hf.lim.mul hg.lim).congr fun p => by rw [div_mul_div_comm]⟩

lemma shift (hf : Loc f t σ) : Loc (fun n k => f n (k + 1)) t σ :=
  ⟨(near_up t).eventually hf.pos, hf.lim.comp (near_up t)⟩

lemma back (hf : Loc f t σ) (ht : 0 < t) (a : ℕ) : Loc (fun n k => if a ≤ k then f n (k - a) else 0) t σ := by
  refine ⟨?_, (hf.lim.comp (near_down ht a)).congr' ?_⟩
  · filter_upwards [(near_down ht a).eventually hf.pos, near_large ht a] with p h1 h2
    rw [ite_eq_left h2]; exact h1
  · filter_upwards [near_large ht a] with p hp
    simp only [Function.comp]
    rw [ite_eq_left hp, ite_eq_left (by omega), show p.2 + 1 - a = p.2 - a + 1 by omega]

/-- The value one level below. -/
lemma below (hf : Loc f t σ) (ht : 0 < t) (hσ : σ ≠ 0) :
    Tendsto (fun p : ℕ × ℕ => f p.1 (p.2 - 1) / f p.1 p.2) (near t) (𝓝 σ⁻¹) := by
  refine ((hf.lim.inv₀ hσ).comp (near_down ht 1)).congr' ?_
  filter_upwards [near_large ht 1] with p hp
  simp only [Function.comp]
  rw [inv_div, Nat.sub_add_cancel hp]

/-- The sum below a level, as in a geometric series. -/
lemma cum_div (hf : Loc f t σ) (hT : ∀ n, TP (f n)) (ht : 0 < t) (hσ : 1 < σ) :
    Tendsto (fun p : ℕ × ℕ => cum (f p.1) p.2 / f p.1 p.2) (near t) (𝓝 (σ - 1)⁻¹) := by
  have σ0 : 0 < σ := by linarith
  have s1 : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hσ
  obtain ⟨r, r1, r2⟩ := exists_between s1
  have r0 : 0 < r := (inv_pos.2 σ0).trans r1
  set G : ℕ × ℕ → ℕ → ℝ := fun p i => if i < p.2 then f p.1 (p.2 - 1 - i) / f p.1 p.2 else 0 with hG
  have low := hf.below ht σ0.ne'
  have term : ∀ i, Tendsto (fun p => G p i) (near t) (𝓝 (σ⁻¹ ^ (i + 1))) := by
    intro i
    induction i with
    | zero =>
      rw [zero_add, pow_one]
      refine low.congr' ?_
      filter_upwards [near_large ht 1] with p hp
      rw [hG]; simp only [Nat.sub_zero]; rw [ite_eq_left (by omega)]
    | succ i ih =>
      rw [pow_succ]
      refine ((ih.comp (near_down ht 1)).mul low).congr' ?_
      filter_upwards [near_large ht (i + 2), (near_down ht 1).eventually hf.pos] with p hp h1
      simp only [hG, Function.comp]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), div_mul_div_cancel₀ h1.ne',
        show p.2 - 1 - 1 - i = p.2 - 1 - (i + 1) by omega]
  have bound : ∀ᶠ p in near t, ∀ i, ‖G p i‖ ≤ r ^ (i + 1) := by
    filter_upwards [low.eventually (gt_mem_nhds r1), near_large ht 1, hf.pos] with p h1 h2 h3 i
    obtain ⟨k, hk⟩ : ∃ k, p.2 = k + 1 := ⟨p.2 - 1, by omega⟩
    rw [hk] at h1 h3
    have h4 : f p.1 k ≤ r * f p.1 (k + 1) := ((div_lt_iff₀ h3).1 (by simpa using h1)).le
    simp only [hG, hk]
    split_ifs with c
    · have := (hT p.1).rise h3 h4 r0.le (i + 1) (k + 1 - 1 - i) (by omega)
      rw [show k + 1 - 1 - i + (i + 1) = k + 1 by omega] at this
      rw [Real.norm_of_nonneg (div_nonneg ((hT p.1).nn _) h3.le), div_le_iff₀ h3]
      exact this
    · rw [norm_zero]; positivity
  have sr : Summable fun i : ℕ => r ^ (i + 1) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one r0.le r2)
  have main := tendsto_tsum_of_dominated_convergence sr term bound
  have e : ∑' i : ℕ, σ⁻¹ ^ (i + 1) = (σ - 1)⁻¹ := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (inv_pos.2 σ0).le s1, ← mul_inv, sub_mul, one_mul,
      inv_mul_cancel₀ σ0.ne']
  rw [e] at main
  refine main.congr fun p => ?_
  rw [tsum_eq_sum (s := range p.2) fun i hi => ite_eq_right (by simpa using hi), cum, sum_div,
    ← sum_range_reflect (fun l => f p.1 l / f p.1 p.2)]
  exact sum_congr rfl fun i hi => ite_eq_left (mem_range.1 hi)

lemma cum (hf : Loc f t σ) (hT : ∀ n, TP (f n)) (ht : 0 < t) (hσ : 1 < σ) : Loc (fun n => cum (f n)) t σ := by
  have h := hf.cum_div hT ht hσ
  have s0 : 0 < (σ - 1)⁻¹ := inv_pos.2 (by linarith)
  have pos : ∀ᶠ p in near t, 0 < TiesOfThreeLimit.cum (f p.1) p.2 := by
    filter_upwards [h.eventually (lt_mem_nhds s0), hf.pos] with p a b
    exact (div_pos_iff_of_pos_right b).1 a
  refine ⟨pos, ?_⟩
  have l := (h.inv₀ s0.ne').const_add 1
  rw [inv_inv, add_sub_cancel] at l
  refine l.congr' ?_
  filter_upwards [pos] with p a
  rw [cum_succ, add_div, div_self a.ne', inv_div]

end Loc

/-! ### Sums lie near the level where the factor is 1 -/

/-- A sequence with falling ratios whose factor passes 1 at t, zero from N on. -/
structure Peak (N : ℕ → ℕ) (E : ℕ → ℕ → ℝ) (t : ℝ) : Prop where
  tp : ∀ n, TP (E n)
  zero : ∀ n k, N n ≤ k → E n k = 0
  loc : ∀ᶠ s in 𝓝 t, ∃ σ, Loc E s σ ∧ (t < s → σ < 1) ∧ (s < t → 1 < σ)

variable {N : ℕ → ℕ} {E W : ℕ → ℕ → ℝ} {t : ℝ}

lemma floor_le_level {n k : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : b ≤ (k : ℝ) / n) :
    ⌊a * n⌋₊ + ⌊(b - a) * n⌋₊ ≤ k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Nat.floor_le (by positivity : 0 ≤ a * n)
  have h2 := Nat.floor_le (mul_nonneg (sub_nonneg.2 hab) n0.le)
  rw [le_div_iff₀ n0] at h
  have : ((⌊a * n⌋₊ + ⌊(b - a) * n⌋₊ : ℕ) : ℝ) ≤ k := by push_cast; linarith
  exact_mod_cast this

lemma pow_floor {q d : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (hd : 0 < d) :
    Tendsto (fun n : ℕ => q ^ ⌊d * n⌋₊) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).comp
    (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd))

/-- Outside a window around t there is only a small part of the sum. -/
lemma conc (h : Peak N E t) (ht : 0 < t) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ (range (N n)).filter (fun k : ℕ => ¬ |(k : ℝ) / n - t| < δ), E n k ≤ η * ∑ k ∈ range (N n), E n k := by
  obtain ⟨r, hr, hl⟩ := Metric.eventually_nhds_iff.1 h.loc
  set d := min (min δ r) t / 2 with hd
  have m1 : min (min δ r) t ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min δ r) t ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min δ r) t ≤ t := min_le_right _ _
  have d0 : 0 < d := half_pos (lt_min (lt_min hδ hr) ht)
  obtain ⟨σ, L, s1, -⟩ := hl (y := t + d) (by rw [Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos d0]; linarith)
  obtain ⟨σ', L', -, s2⟩ := hl (y := t - d) (by
    rw [Real.dist_eq, show t - d - t = -d by ring, abs_neg, abs_of_pos d0]; linarith)
  have s1 := s1 (by linarith)
  have s2 := s2 (by linarith)
  obtain ⟨q, a1, a2⟩ := exists_between (max_lt s1 one_pos)
  obtain ⟨q', b1, b2⟩ := exists_between (max_lt (inv_lt_one_of_one_lt₀ s2) one_pos)
  have q0 : 0 ≤ q := (le_max_right _ _).trans a1.le
  have q0' : 0 ≤ q' := (le_max_right _ _).trans b1.le
  have f1 := near_floor (t := t + d) (by linarith)
  have f2 := near_floor (t := t - d) (by linarith)
  have i2 := (near_up (t - d)).comp f2
  have inv := L'.lim.inv₀ (by linarith : σ' ≠ 0)
  have small : ∀ᶠ n : ℕ in atTop, q ^ ⌊(δ - d) * n⌋₊ < η / 2 :=
    (pow_floor q0 a2 (by linarith)).eventually (gt_mem_nhds (half_pos hη))
  have small' : ∀ᶠ n : ℕ in atTop, q' ^ ⌊(δ - d) * n⌋₊ < η / 2 :=
    (pow_floor q0' b2 (by linarith)).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [f1.eventually L.pos, f1.eventually (L.lim.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt a1))),
    f2.eventually L'.pos, i2.eventually L'.pos,
    f2.eventually (inv.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt b1))), small, small',
    eventually_gt_atTop 0] with n p1 p2 p3 p4 p5 p6 p7 n0
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  simp only [Function.comp] at p4
  set s := ⌊(δ - d) * n⌋₊
  have fall := (h.tp n).fall p1 ((div_lt_iff₀ p1).1 p2).le q0
  have rise := (h.tp n).rise p4 (by
    rw [inv_div] at p5; exact ((div_lt_iff₀ p4).1 p5).le) q0'
  have nn := (h.tp n).nn
  have T0 : 0 ≤ ∑ k ∈ range (N n), E n k := sum_nonneg fun _ _ => nn _
  -- above the window
  have up : ∑ k ∈ (range (N n)).filter (fun k : ℕ => t + δ ≤ (k : ℝ) / n), E n k ≤ q ^ s * ∑ k ∈ range (N n), E n k := by
    have le : ∀ k : ℕ, t + δ ≤ (k : ℝ) / n → ⌊(t + d) * n⌋₊ + s ≤ k := fun k hk => by
      have := floor_le_level n0 (a := t + d) (b := t + δ) (by linarith) (by linarith) hk
      rwa [show t + δ - (t + d) = δ - d by ring] at this
    rw [mul_sum]
    refine (sum_le_sum (g := fun k => q ^ s * E n (k - s)) fun k hk => ?_).trans ?_
    · have := le k (mem_filter.1 hk).2
      have e := fall s (k - s) (by omega)
      rwa [show k - s + s = k by omega] at e
    · rw [← sum_image (f := fun k => q ^ s * E n k) (g := fun k => k - s) (fun k hk l hl e => by
        have := le k (mem_filter.1 hk).2
        have := le l (mem_filter.1 hl).2
        simp only at e
        omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => mul_nonneg (pow_nonneg q0 _) (nn _)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hk
      have := mem_range.1 (mem_filter.1 hl).1
      exact mem_range.2 (by omega)
  -- below the window
  have down : ∑ k ∈ (range (N n)).filter (fun k : ℕ => (k : ℝ) / n ≤ t - δ), E n k ≤ q' ^ s * ∑ k ∈ range (N n), E n k := by
    have le : ∀ k : ℕ, (k : ℝ) / n ≤ t - δ → k + s ≤ ⌊(t - d) * n⌋₊ := fun k hk => by
      refine Nat.le_floor ?_
      have h2 : (s : ℝ) ≤ (δ - d) * n := Nat.floor_le (mul_nonneg (by linarith) nr.le)
      rw [div_le_iff₀ nr] at hk
      push_cast; linarith
    have top : ⌊(t - d) * n⌋₊ < N n := by
      by_contra hc
      exact p3.ne' (h.zero n _ (not_lt.1 hc))
    rw [mul_sum]
    refine (sum_le_sum (g := fun k => q' ^ s * E n (k + s)) fun k hk => ?_).trans ?_
    · exact rise s k ((le k (mem_filter.1 hk).2).trans (Nat.le_succ _))
    · rw [← sum_image (f := fun k => q' ^ s * E n k) (g := fun k => k + s) (fun k _ l _ e => by
        simp only at e
        omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => mul_nonneg (pow_nonneg q0' _) (nn _)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hk
      exact mem_range.2 ((le l (mem_filter.1 hl).2).trans_lt top)
  have split : ∑ k ∈ (range (N n)).filter (fun k : ℕ => ¬ |(k : ℝ) / n - t| < δ), E n k ≤
      ∑ k ∈ (range (N n)).filter (fun k : ℕ => t + δ ≤ (k : ℝ) / n), E n k + ∑ k ∈ (range (N n)).filter (fun k : ℕ => (k : ℝ) / n ≤ t - δ), E n k := by
    simp only [sum_filter]
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases c : |(k : ℝ) / n - t| < δ
    · rw [ite_eq_right (not_not.2 c)]
      split_ifs <;> linarith [nn k]
    · rw [ite_eq_left c]
      rcases le_abs.1 (not_lt.1 c) with c | c
      · rw [ite_eq_left (by linarith : t + δ ≤ (k : ℝ) / n)]
        split_ifs <;> linarith [nn k]
      · rw [ite_eq_left (by linarith : (k : ℝ) / n ≤ t - δ)]
        split_ifs <;> linarith [nn k]
  have e1 := mul_le_mul_of_nonneg_right p6.le T0
  have e2 := mul_le_mul_of_nonneg_right p7.le T0
  linarith

lemma sum_pos_of_peak (h : Peak N W t) (ht : 0 < t) : ∀ᶠ n in atTop, 0 < ∑ k ∈ range (N n), W n k := by
  obtain ⟨σ, L, -⟩ := h.loc.self_of_nhds
  filter_upwards [(near_floor ht.le).eventually L.pos] with n hn
  refine sum_pos' (fun k _ => (h.tp n).nn k) ⟨_, mem_range.2 ?_, hn⟩
  by_contra hc
  exact hn.ne' (h.zero n _ (not_lt.1 hc))

/-- Two sequences with the same level have sums in the ratio that they have near the level. -/
lemma ratio_sum (hE : Peak N E t) (hW : Peak N W t) (ht : 0 < t) {c : ℝ}
    (h : Tendsto (fun p : ℕ × ℕ => E p.1 p.2 / W p.1 p.2) (near t) (𝓝 c)) :
    Tendsto (fun n => (∑ k ∈ range (N n), E n k) / ∑ k ∈ range (N n), W n k) atTop (𝓝 c) := by
  obtain ⟨σ, L, -⟩ := hW.loc.self_of_nhds
  rw [Metric.tendsto_atTop']
  have main : ∀ η > 0, η ≤ 1 / 2 → ∀ᶠ n in atTop,
      |(∑ k ∈ range (N n), E n k) / (∑ k ∈ range (N n), W n k) - c| ≤ η * (3 + 3 * |c|) := by
    intro η hη h2
    obtain ⟨δ, hδ, win⟩ := window ((h.eventually (Metric.ball_mem_nhds c hη)).and L.pos)
    filter_upwards [win, conc hE ht hδ hη, conc hW ht hδ hη, sum_pos_of_peak hW ht] with n w o1 o2 pos
    have s1 := sum_filter_add_sum_filter_not (range (N n)) (fun k : ℕ => |(k : ℝ) / n - t| < δ) (E n)
    have s2 := sum_filter_add_sum_filter_not (range (N n)) (fun k : ℕ => |(k : ℝ) / n - t| < δ) (W n)
    have o3 : 0 ≤ ∑ k ∈ (range (N n)).filter (fun k : ℕ => ¬ |(k : ℝ) / n - t| < δ), E n k := sum_nonneg fun _ _ => (hE.tp n).nn _
    have o4 : 0 ≤ ∑ k ∈ (range (N n)).filter (fun k : ℕ => ¬ |(k : ℝ) / n - t| < δ), W n k := sum_nonneg fun _ _ => (hW.tp n).nn _
    have i : |∑ k ∈ (range (N n)).filter (fun k : ℕ => |(k : ℝ) / n - t| < δ), E n k -
        c * ∑ k ∈ (range (N n)).filter (fun k : ℕ => |(k : ℝ) / n - t| < δ), W n k| ≤
        η * ∑ k ∈ (range (N n)).filter (fun k : ℕ => |(k : ℝ) / n - t| < δ), W n k := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      obtain ⟨a, b⟩ := w k (mem_filter.1 hk).2
      change dist _ _ < η at a
      rw [Real.dist_eq, abs_lt] at a
      have e : E n k - c * W n k = (E n k / W n k - c) * W n k := by rw [sub_mul, div_mul_cancel₀ _ b.ne']
      rw [e, abs_mul, abs_of_pos b]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) b.le <;> linarith [a.1, a.2]
    set A := ∑ k ∈ range (N n), E n k
    set B := ∑ k ∈ range (N n), W n k
    set A1 := ∑ k ∈ (range (N n)).filter (fun k : ℕ => |(k : ℝ) / n - t| < δ), E n k
    set B1 := ∑ k ∈ (range (N n)).filter (fun k : ℕ => |(k : ℝ) / n - t| < δ), W n k
    have c1 := neg_abs_le c
    have c2 := le_abs_self c
    have c0 := abs_nonneg c
    obtain ⟨i1, i2⟩ := abs_le.1 i
    have B1le : B1 ≤ B := by linarith
    have B10 : 0 ≤ B1 := by nlinarith
    have j1 : c * B1 ≤ |c| * B := (mul_le_mul_of_nonneg_right c2 B10).trans (mul_le_mul_of_nonneg_left B1le c0)
    have j2 : η * B1 ≤ η * B := mul_le_mul_of_nonneg_left B1le hη.le
    have j3 : η * B ≤ 1 / 2 * B := mul_le_mul_of_nonneg_right h2 pos.le
    have A0 : 0 ≤ A := sum_nonneg fun _ _ => (hE.tp n).nn _
    have j4 : η * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right h2 A0
    have A2 : A ≤ (2 * |c| + 1) * B := by linarith
    have j5 : η * A ≤ η * ((2 * |c| + 1) * B) := mul_le_mul_of_nonneg_left A2 hη.le
    have j6 : |c * (B - B1)| ≤ |c| * (η * B) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ B - B1)]
      exact mul_le_mul_of_nonneg_left (by linarith) c0
    obtain ⟨k1, k2⟩ := abs_le.1 j6
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
    have cη : 0 ≤ |c| * (η * B) := by positivity
    have ηB : 0 ≤ η * B := by positivity
    constructor <;> nlinarith
  intro e he
  have b0 : 0 < 3 + 3 * |c| := by positivity
  have := main (min (1 / 2) (e / (2 * (3 + 3 * |c|)))) (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
  obtain ⟨n0, h0⟩ := eventually_atTop.1 this
  refine ⟨n0, fun n hn => ?_⟩
  rw [Real.dist_eq]
  refine (h0 n hn.le).trans_lt ?_
  have : min (1 / 2) (e / (2 * (3 + 3 * |c|))) * (3 + 3 * |c|) ≤ e / (2 * (3 + 3 * |c|)) * (3 + 3 * |c|) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) b0.le
  have e2 : e / (2 * (3 + 3 * |c|)) * (3 + 3 * |c|) = e / 2 := by field_simp
  linarith

/-! ### Binomial tallies -/

/-- The chance of k marks out of M, if each is lost with the probability ε. -/
noncomputable def bin (ε : ℝ) (M k : ℕ) : ℝ := M.choose k * (1 - ε) ^ k * ε ^ (M - k)

/-- The factor by which one vote less is less likely at the level t. -/
noncomputable def rho (ε T t : ℝ) : ℝ := t * ε / ((T - t) * (1 - ε))

lemma bin_eq {ε : ℝ} (h0 : 0 < ε) (M k : ℕ) : bin ε M k = ε ^ M * (M.choose k * ((1 - ε) / ε) ^ k) := by
  unfold bin
  rcases le_or_gt k M with h | h
  · rw [div_pow, show ε ^ M = ε ^ (M - k) * ε ^ k by rw [← pow_add, Nat.sub_add_cancel h]]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt h]; simp

lemma choose_step (M k : ℕ) : (M.choose (k + 1) : ℝ) * (k + 1) = M.choose k * (M - k) := by
  rcases le_or_gt k M with h | h
  · rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq M k
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma bin_tp {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (M : ℕ) : TP (bin ε M) := by
  have x0 : 0 < (1 - ε) / ε := div_pos (by linarith) h0
  refine ⟨fun k => ?_, fun i j h => ?_⟩
  · rw [bin_eq h0]; positivity
  · simp only [bin_eq h0]
    have key : (M.choose (i + 1) : ℝ) * M.choose j ≤ M.choose i * M.choose (j + 1) := by
      have a := choose_step M i
      have b := choose_step M j
      have hij : (j : ℝ) ≤ i := by exact_mod_cast h
      have pi : (0 : ℝ) < i + 1 := by positivity
      have pj : (0 : ℝ) < j + 1 := by positivity
      have c : (0 : ℝ) ≤ M.choose i * M.choose j := by positivity
      rcases le_or_gt i M with hM | hM
      · have hM' : (i : ℝ) ≤ M := by exact_mod_cast hM
        have e : ((M : ℝ) - i) * (j + 1) ≤ (M - j) * (i + 1) := by nlinarith
        have f : (M.choose (i + 1) : ℝ) * M.choose j * ((i + 1) * (j + 1)) ≤
            M.choose i * M.choose (j + 1) * ((i + 1) * (j + 1)) := by
          calc _ = (M.choose (i + 1) * (i + 1) : ℝ) * (M.choose j * (j + 1)) := by ring
            _ = M.choose i * M.choose j * ((M - i) * (j + 1)) := by rw [a]; ring
            _ ≤ M.choose i * M.choose j * ((M - j) * (i + 1)) := mul_le_mul_of_nonneg_left e c
            _ = M.choose i * (i + 1) * (M.choose j * (M - j)) := by ring
            _ = _ := by rw [← b]; ring
        exact le_of_mul_le_mul_right f (by positivity)
      · rw [Nat.choose_eq_zero_of_lt (by omega : M < i + 1)]
        simp only [Nat.cast_zero, zero_mul]; positivity
    have p : 0 ≤ ε ^ M * ε ^ M * ((1 - ε) / ε) ^ (i + 1 + j) := by positivity
    have := mul_le_mul_of_nonneg_left key p
    calc _ = ε ^ M * ε ^ M * ((1 - ε) / ε) ^ (i + 1 + j) * (M.choose (i + 1) * M.choose j) := by ring
      _ ≤ _ := this
      _ = _ := by ring

lemma bin_loc {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {M : ℕ → ℕ} {T t : ℝ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 T)) (ht : 0 < t) (hT : t < T) :
    Loc (fun n => bin ε (M n)) t (rho ε T t)⁻¹ := by
  have x0 : 0 < (1 - ε) / ε := div_pos (by linarith) h0
  have hM' := hM.comp (near_size t)
  have below : ∀ᶠ p in near t, p.2 < M p.1 := by
    filter_upwards [(near_level t).eventually_lt hM' hT, (near_size t).eventually_ge_atTop 1] with p a b
    have : (0 : ℝ) < p.1 := by exact_mod_cast b
    exact_mod_cast (div_lt_div_iff_of_pos_right this).1 a
  have pos : ∀ᶠ p in near t, 0 < bin ε (M p.1) p.2 := by
    filter_upwards [below] with p a
    have : (0 : ℝ) < (M p.1).choose p.2 := by exact_mod_cast Nat.choose_pos a.le
    rw [bin_eq h0]; positivity
  refine ⟨pos, ?_⟩
  have l := ((hM'.sub (near_level t)).const_mul ((1 - ε) / ε)).div ((near_level t).add (near_inv t 1)) (by
    rw [add_zero]; exact ht.ne')
  have e : (1 - ε) / ε * (T - t) / (t + 0) = (rho ε T t)⁻¹ := by
    rw [add_zero, rho, inv_div, div_mul_eq_mul_div, div_div, mul_comm ε t, mul_comm (1 - ε)]
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [below, (near_size t).eventually_ge_atTop 1] with p a b
  have n0 : (0 : ℝ) < p.1 := by exact_mod_cast b
  have c0 : (0 : ℝ) < (M p.1).choose p.2 := by exact_mod_cast Nat.choose_pos a.le
  have st := choose_step (M p.1) p.2
  have k1 : (0 : ℝ) < p.2 + 1 := by positivity
  have cs : ((M p.1).choose (p.2 + 1) : ℝ) = (M p.1).choose p.2 * (M p.1 - p.2) / (p.2 + 1) := by
    rw [eq_div_iff k1.ne', st]
  simp only [Function.comp, Pi.div_apply, bin_eq h0]
  rw [cs, pow_succ]
  field_simp

/-! ### The expected gain -/

/-- The gain of a mark for the third at its level k, summed over the tallies of the two others. -/
lemma inner (u : Fin 3 → ℝ) (p q : ℕ → ℝ) {I H : ℕ} (hp : ∀ i, I ≤ i → p i = 0) (hq : ∀ i, H ≤ i → q i = 0) (k : ℕ) :
    ∑ i ∈ range I, ∑ h ∈ range H, p i * q h * gain u ((i : ℤ) - k) ((h : ℤ) - k) =
      p (k + 1) * q (k + 1) * ((2 * u 2 - u 0 - u 1) / 6) + p k * q k * ((2 * u 2 - u 0 - u 1) / 3) +
      (p (k + 1) * cum q (k + 1) * ((u 2 - u 0) / 2) + p k * cum q k * ((u 2 - u 0) / 2)) +
      (q (k + 1) * cum p (k + 1) * ((u 2 - u 1) / 2) + q k * cum p k * ((u 2 - u 1) / 2)) := by
  have at1 : ∀ (f : ℕ → ℝ) (J : ℕ), (∀ i, J ≤ i → f i = 0) → ∀ c, ∑ i ∈ range J, f i * (if i = c then 1 else 0) = f c := by
    intro f J hf c
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    split_ifs with h
    · rfl
    · exact (hf c (not_lt.1 h)).symm
  have lt1 : ∀ (f : ℕ → ℝ) (J : ℕ), (∀ i, J ≤ i → f i = 0) → ∀ c,
      ∑ i ∈ range J, f i * (if i < c then 1 else 0) = cum f c := by
    intro f J hf c
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, cum]
    refine sum_subset (fun i hi => mem_range.2 (mem_filter.1 hi).2) fun i hi hn => hf i ?_
    by_contra hc
    exact hn (mem_filter.2 ⟨mem_range.2 (not_le.1 hc), mem_range.1 hi⟩)
  have prod : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (d : ℝ),
      ∑ i ∈ range I, ∑ h ∈ range H, p i * q h * (if P i ∧ Q h then d else 0) =
        (∑ i ∈ range I, p i * if P i then 1 else 0) * (∑ h ∈ range H, q h * if Q h then 1 else 0) * d := by
    intro P Q _ _ d
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun h _ => ?_
    by_cases a : P i <;> by_cases b : Q h <;> simp [a, b]
  have e : ∀ i h : ℕ, gain u ((i : ℤ) - k) ((h : ℤ) - k) =
      (if i = k + 1 ∧ h = k + 1 then (2 * u 2 - u 0 - u 1) / 6 else 0)
      + (if i = k ∧ h = k then (2 * u 2 - u 0 - u 1) / 3 else 0)
      + ((if i = k + 1 ∧ h < k + 1 then (u 2 - u 0) / 2 else 0) + (if i = k ∧ h < k then (u 2 - u 0) / 2 else 0))
      + ((if i < k + 1 ∧ h = k + 1 then (u 2 - u 1) / 2 else 0) + (if i < k ∧ h = k then (u 2 - u 1) / 2 else 0)) := by
    intro i h
    rw [gain_eq]
    congr 1
    · congr 1
      · congr 1 <;> exact if_congr (by omega) rfl rfl
      · congr 1 <;> exact if_congr (by omega) rfl rfl
    · congr 1 <;> exact if_congr (by omega) rfl rfl
  simp only [e, mul_add, sum_add_distrib, prod, at1 p I hp, at1 q H hq, lt1 p I hp, lt1 q H hq]
  ring

/-- The tally of a candidate with M marks of others and a marks of the voter. -/
noncomputable def tal (ε : ℝ) (M a k : ℕ) : ℝ := if a ≤ k then bin ε M (k - a) else 0

lemma tal_zero {ε : ℝ} {M a k : ℕ} (h : M + 1 + a ≤ k) : tal ε M a k = 0 := by
  rw [tal, ite_eq_left (by omega), bin, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- The expected gain of a mark for the third that is not lost, if the voter's marks for the two others lift them by a
and b: the sum over the tallies i, h and k that the marks of the others give. -/
noncomputable def total (ε : ℝ) (u : Fin 3 → ℝ) (M₁ M₂ M₃ a b : ℕ) : ℝ :=
  ∑ k ∈ range (M₃ + 1), ∑ i ∈ range (M₁ + 1), ∑ h ∈ range (M₂ + 1),
    bin ε M₃ k * (bin ε M₁ i * bin ε M₂ h * gain u (((i + a : ℕ) : ℤ) - k) (((h + b : ℕ) : ℤ) - k))

/-- The chance that all three are level before the mark for the third. -/
noncomputable def level (ε : ℝ) (M₁ M₂ M₃ a b : ℕ) : ℝ :=
  ∑ k ∈ range (M₃ + 1), bin ε M₃ k * (tal ε M₁ a k * tal ε M₂ b k)

lemma sum_tal (ε : ℝ) (M a : ℕ) (φ : ℕ → ℝ) :
    ∑ i ∈ range (M + 1), bin ε M i * φ (i + a) = ∑ i ∈ range (M + 1 + a), tal ε M a i * φ i := by
  rw [add_comm (M + 1) a, sum_range_add (fun i => tal ε M a i * φ i) a (M + 1), sum_eq_zero (s := range a), zero_add]
  · refine sum_congr rfl fun i _ => ?_
    rw [tal, ite_eq_left (by omega), Nat.add_sub_cancel_left, add_comm a i]
  · intro i hi
    rw [tal, ite_eq_right (by simpa using hi), zero_mul]

lemma total_eq (ε : ℝ) (u : Fin 3 → ℝ) (M₁ M₂ M₃ a b : ℕ) : total ε u M₁ M₂ M₃ a b =
    (∑ k ∈ range (M₃ + 1), bin ε M₃ k * (tal ε M₁ a (k + 1) * tal ε M₂ b (k + 1))) * ((2 * u 2 - u 0 - u 1) / 6) +
    level ε M₁ M₂ M₃ a b * ((2 * u 2 - u 0 - u 1) / 3) +
    ((∑ k ∈ range (M₃ + 1), bin ε M₃ k * (tal ε M₁ a (k + 1) * cum (tal ε M₂ b) (k + 1))) * ((u 2 - u 0) / 2) +
      (∑ k ∈ range (M₃ + 1), bin ε M₃ k * (tal ε M₁ a k * cum (tal ε M₂ b) k)) * ((u 2 - u 0) / 2)) +
    ((∑ k ∈ range (M₃ + 1), bin ε M₃ k * (tal ε M₂ b (k + 1) * cum (tal ε M₁ a) (k + 1))) * ((u 2 - u 1) / 2) +
      (∑ k ∈ range (M₃ + 1), bin ε M₃ k * (tal ε M₂ b k * cum (tal ε M₁ a) k)) * ((u 2 - u 1) / 2)) := by
  simp only [total, level, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h1 := inner u (tal ε M₁ a) (tal ε M₂ b) (fun i => tal_zero (ε := ε) (M := M₁) (a := a) (k := i))
    (fun i => tal_zero (ε := ε) (M := M₂) (a := b) (k := i)) k
  have h2 : ∑ i ∈ range (M₁ + 1), ∑ h ∈ range (M₂ + 1),
      bin ε M₁ i * bin ε M₂ h * gain u (((i + a : ℕ) : ℤ) - k) (((h + b : ℕ) : ℤ) - k) =
      ∑ i ∈ range (M₁ + 1 + a), ∑ h ∈ range (M₂ + 1 + b),
        tal ε M₁ a i * tal ε M₂ b h * gain u ((i : ℤ) - k) ((h : ℤ) - k) := by
    simp only [mul_assoc, ← mul_sum]
    rw [← sum_tal ε M₁ a fun i => ∑ h ∈ range (M₂ + 1 + b), tal ε M₂ b h * gain u ((i : ℤ) - k) ((h : ℤ) - k)]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_tal ε M₂ b fun h => gain u (((i + a : ℕ) : ℤ) - k) ((h : ℤ) - k)]
  have h3 : ∀ f : ℕ → ℕ → ℝ, ∑ i ∈ range (M₁ + 1), ∑ h ∈ range (M₂ + 1), bin ε M₃ k * f i h =
      bin ε M₃ k * ∑ i ∈ range (M₁ + 1), ∑ h ∈ range (M₂ + 1), f i h := fun f => by
    rw [mul_sum]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  rw [h3, h2, h1]
  ring

variable {ε T₁ T₂ T₃ : ℝ} {M₁ M₂ M₃ : ℕ → ℕ}

lemma rho_pos (h0 : 0 < ε) (h1 : ε < 1) {T : ℝ} (ht : 0 < t) (hT : t < T) : 0 < rho ε T t := by
  have : 0 < T - t := by linarith
  have : 0 < 1 - ε := by linarith
  unfold rho; positivity

lemma rho_mono (h0 : 0 < ε) (h1 : ε < 1) {T s : ℝ} (ht : 0 < t) (hst : t < s) (hT : s < T) : rho ε T t < rho ε T s := by
  have a : 0 < T - s := by linarith
  have b : 0 < 1 - ε := by linarith
  unfold rho
  exact div_lt_div₀ (by nlinarith) (by nlinarith) (by nlinarith) (by positivity)

lemma rho_cont (h1 : ε < 1) {T : ℝ} (hT : t < T) : ContinuousAt (rho ε T) t := by
  unfold rho
  exact ((continuousAt_id.mul continuousAt_const).div ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
    (mul_ne_zero (sub_pos.2 hT).ne' (sub_pos.2 h1).ne'))

/-- The level at which the meeting of all three is likeliest exists, below the tally of the third. -/
theorem level_exists (h0 : 0 < ε) (h1 : ε < 1) (h3 : 0 < T₃) (h2 : T₃ < T₂) (h12 : T₂ < T₁) :
    ∃ t, 0 < t ∧ t < T₃ ∧ rho ε T₁ t * rho ε T₂ t * rho ε T₃ t = 1 := by
  have b : 0 < 1 - ε := by linarith
  set g : ℝ → ℝ := fun t => (t * ε) ^ 3 - (T₁ - t) * (T₂ - t) * (T₃ - t) * (1 - ε) ^ 3 with hg
  have g0 : g 0 < 0 := by
    have : 0 < T₁ * T₂ * T₃ * (1 - ε) ^ 3 :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) h3) (pow_pos b 3)
    simp only [hg, zero_mul, sub_zero]; linarith
  have g3 : 0 < g T₃ := by
    simp only [hg, sub_self, mul_zero, zero_mul, sub_zero]; positivity
  obtain ⟨t, ⟨a1, a2⟩, e⟩ := intermediate_value_Icc h3.le (f := g) (by fun_prop) ⟨g0.le, g3.le⟩
  have t0 : 0 < t := lt_of_le_of_ne a1 fun h => by rw [← h] at e; exact g0.ne e
  have t3 : t < T₃ := lt_of_le_of_ne a2 fun h => by rw [h] at e; exact g3.ne' e
  refine ⟨t, t0, t3, ?_⟩
  have c1 : T₁ - t ≠ 0 := by linarith
  have c2 : T₂ - t ≠ 0 := by linarith
  have c3 : T₃ - t ≠ 0 := by linarith
  have e' : (t * ε) ^ 3 = (T₁ - t) * (T₂ - t) * (T₃ - t) * (1 - ε) ^ 3 := by
    simp only [hg] at e; linarith
  unfold rho
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (by simp only [ne_eq, mul_eq_zero, c1, c2, c3, b.ne', or_self, not_false_eq_true])]
  linarith

/-- **Proposition 1, the limit.** The expected gain of the mark for the third, divided by the chance that all three are
level, tends to the gain under the geometric law with the ratios at the level t where ρ₁ρ₂ρ₃ = 1. -/
theorem cut_limit (h0 : 0 < ε) (h1 : ε < 1) (hM₁ : Tendsto (fun n => (M₁ n : ℝ) / n) atTop (𝓝 T₁))
    (hM₂ : Tendsto (fun n => (M₂ n : ℝ) / n) atTop (𝓝 T₂)) (hM₃ : Tendsto (fun n => (M₃ n : ℝ) / n) atTop (𝓝 T₃))
    (ht : 0 < t) (h3 : t < T₃) (h2 : T₃ < T₂) (h12 : T₂ < T₁)
    (hl : rho ε T₁ t * rho ε T₂ t * rho ε T₃ t = 1) (hr : rho ε T₂ t < 1) (u : Fin 3 → ℝ) (a b : ℕ) :
    Tendsto (fun n => total ε u (M₁ n) (M₂ n) (M₃ n) a b / level ε (M₁ n) (M₂ n) (M₃ n) a b) atTop
      (𝓝 ((weight (rho ε T₁ t) (rho ε T₂ t) * (u 2 - u 0) + weight (rho ε T₂ t) (rho ε T₁ t) * (u 2 - u 1)) /
        (rho ε T₁ t * rho ε T₂ t))) := by
  have hr1 : rho ε T₁ t < 1 := by
    refine lt_trans ?_ hr
    have b1 : 0 < 1 - ε := by linarith
    unfold rho
    exact div_lt_div_of_pos_left (by positivity) (mul_pos (by linarith) b1) (mul_lt_mul_of_pos_right (by linarith) b1)
  -- the three tallies
  have P : ∀ n, TP (tal ε (M₁ n) a) := fun n => (bin_tp h0 h1 _).back a
  have Q : ∀ n, TP (tal ε (M₂ n) b) := fun n => (bin_tp h0 h1 _).back b
  have R : ∀ n, TP (bin ε (M₃ n)) := fun n => bin_tp h0 h1 _
  have good : ∀ᶠ s in 𝓝 t, 0 < s ∧ s < T₃ ∧ rho ε T₁ s < 1 ∧ rho ε T₂ s < 1 := by
    filter_upwards [lt_mem_nhds ht, gt_mem_nhds h3,
      (rho_cont h1 (by linarith : t < T₁)).eventually (gt_mem_nhds hr1),
      (rho_cont h1 (by linarith : t < T₂)).eventually (gt_mem_nhds hr)] with s a b c d using ⟨a, b, c, d⟩
  have lp : ∀ s, 0 < s → s < T₃ → Loc (fun n => tal ε (M₁ n) a) s (rho ε T₁ s)⁻¹ := fun s s0 s3 =>
    (bin_loc h0 h1 hM₁ s0 (by linarith)).back s0 a
  have lq : ∀ s, 0 < s → s < T₃ → Loc (fun n => tal ε (M₂ n) b) s (rho ε T₂ s)⁻¹ := fun s s0 s3 =>
    (bin_loc h0 h1 hM₂ s0 (by linarith)).back s0 b
  have lr : ∀ s, 0 < s → s < T₃ → Loc (fun n => bin ε (M₃ n)) s (rho ε T₃ s)⁻¹ := fun s s0 s3 =>
    bin_loc h0 h1 hM₃ s0 s3
  -- products of the tally of the third with two sequences that grow like the two others
  have peak : ∀ f g : ℕ → ℕ → ℝ, (∀ n, TP (f n)) → (∀ n, TP (g n)) →
      (∀ᶠ s in 𝓝 t, Loc f s (rho ε T₁ s)⁻¹ ∧ Loc g s (rho ε T₂ s)⁻¹) →
      Peak (fun n => M₃ n + 1) (fun n k => bin ε (M₃ n) k * (f n k * g n k)) t := by
    intro f g hf hg hfg
    refine ⟨fun n => (R n).mul ((hf n).mul (hg n)), fun n k hk => ?_, ?_⟩
    · rw [bin, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · filter_upwards [hfg, good] with s ⟨l1, l2⟩ ⟨s0, s3, _, _⟩
      refine ⟨_, (lr s s0 s3).mul (l1.mul l2), fun hs => ?_, fun hs => ?_⟩
      · have a1 := rho_mono h0 h1 ht hs (by linarith : s < T₁)
        have a2 := rho_mono h0 h1 ht hs (by linarith : s < T₂)
        have a3 := rho_mono h0 h1 ht hs s3
        have p1 := rho_pos h0 h1 ht (by linarith : t < T₁)
        have p2 := rho_pos h0 h1 ht (by linarith : t < T₂)
        have p3 := rho_pos h0 h1 ht h3
        rw [← mul_inv, ← mul_inv]
        refine inv_lt_one_of_one_lt₀ ?_
        calc 1 = rho ε T₁ t * rho ε T₂ t * rho ε T₃ t := hl.symm
          _ < rho ε T₁ s * rho ε T₂ s * rho ε T₃ s :=
            mul_lt_mul'' (mul_lt_mul'' a1 a2 p1.le p2.le) a3 (mul_pos p1 p2).le p3.le
          _ = _ := by ring
      · have a1 := rho_mono h0 h1 s0 hs (by linarith : t < T₁)
        have a2 := rho_mono h0 h1 s0 hs (by linarith : t < T₂)
        have a3 := rho_mono h0 h1 s0 hs h3
        have p1 := rho_pos h0 h1 s0 (by linarith : s < T₁)
        have p2 := rho_pos h0 h1 s0 (by linarith : s < T₂)
        have p3 := rho_pos h0 h1 s0 s3
        rw [← mul_inv, ← mul_inv]
        refine (one_lt_inv₀ (by positivity)).2 ?_
        calc _ = rho ε T₁ s * rho ε T₂ s * rho ε T₃ s := by ring
          _ < rho ε T₁ t * rho ε T₂ t * rho ε T₃ t :=
            mul_lt_mul'' (mul_lt_mul'' a1 a2 p1.le p2.le) a3 (mul_pos p1 p2).le p3.le
          _ = 1 := hl
  have inv1 : ∀ {T s : ℝ}, 0 < s → s < T → rho ε T s < 1 → 1 < (rho ε T s)⁻¹ := fun s0 s3 h =>
    (one_lt_inv₀ (rho_pos h0 h1 s0 s3)).2 h
  have base := peak (fun n => tal ε (M₁ n) a) (fun n => tal ε (M₂ n) b) P Q (by
    filter_upwards [good] with s ⟨s0, s3, _, _⟩ using ⟨lp s s0 s3, lq s s0 s3⟩)
  have e1 := peak (fun n k => tal ε (M₁ n) a (k + 1)) (fun n k => tal ε (M₂ n) b (k + 1)) (fun n => (P n).shift)
    (fun n => (Q n).shift) (by
      filter_upwards [good] with s ⟨s0, s3, _, _⟩ using ⟨(lp s s0 s3).shift, (lq s s0 s3).shift⟩)
  have cq : ∀ᶠ s in 𝓝 t, Loc (fun n => cum (tal ε (M₂ n) b)) s (rho ε T₂ s)⁻¹ := by
    filter_upwards [good] with s ⟨s0, s3, _, r2⟩ using (lq s s0 s3).cum Q s0 (inv1 s0 (by linarith) r2)
  have cp : ∀ᶠ s in 𝓝 t, Loc (fun n => cum (tal ε (M₁ n) a)) s (rho ε T₁ s)⁻¹ := by
    filter_upwards [good] with s ⟨s0, s3, r1, _⟩ using (lp s s0 s3).cum P s0 (inv1 s0 (by linarith) r1)
  have e3 := peak (fun n k => tal ε (M₁ n) a (k + 1)) (fun n k => cum (tal ε (M₂ n) b) (k + 1)) (fun n => (P n).shift)
    (fun n => (Q n).cum.shift) (by
      filter_upwards [good, cq] with s ⟨s0, s3, _, _⟩ c using ⟨(lp s s0 s3).shift, c.shift⟩)
  have e4 := peak (fun n => tal ε (M₁ n) a) (fun n => cum (tal ε (M₂ n) b)) P (fun n => (Q n).cum) (by
      filter_upwards [good, cq] with s ⟨s0, s3, _, _⟩ c using ⟨lp s s0 s3, c⟩)
  have e5 := peak (fun n k => cum (tal ε (M₁ n) a) (k + 1)) (fun n k => tal ε (M₂ n) b (k + 1))
    (fun n => (P n).cum.shift) (fun n => (Q n).shift) (by
      filter_upwards [good, cp] with s ⟨s0, s3, _, _⟩ c using ⟨c.shift, (lq s s0 s3).shift⟩)
  have e6 := peak (fun n => cum (tal ε (M₁ n) a)) (fun n => tal ε (M₂ n) b) (fun n => (P n).cum) Q (by
      filter_upwards [good, cp] with s ⟨s0, s3, _, _⟩ c using ⟨c, lq s s0 s3⟩)
  -- the ratios at the level
  have Lp := lp t ht h3
  have Lq := lq t ht h3
  have Lr := lr t ht h3
  have hq := Lq.cum_div Q ht (inv1 ht (by linarith) hr)
  have hp := Lp.cum_div P ht (inv1 ht (by linarith) hr1)
  have q1 := ratio_sum e1 base ht (c := (rho ε T₁ t)⁻¹ * (rho ε T₂ t)⁻¹) ((Lp.lim.mul Lq.lim).congr' (by
    filter_upwards [Lp.pos, Lq.pos, Lr.pos] with p a b c
    field_simp))
  have q3 := ratio_sum e3 base ht (c := (rho ε T₁ t)⁻¹ * (((rho ε T₂ t)⁻¹ - 1)⁻¹ + 1))
    ((Lp.lim.mul (hq.add_const 1)).congr' (by
      filter_upwards [Lp.pos, Lq.pos, Lr.pos] with p a b c
      rw [cum_succ]
      field_simp))
  have q4 := ratio_sum e4 base ht (c := ((rho ε T₂ t)⁻¹ - 1)⁻¹) (hq.congr' (by
    filter_upwards [Lp.pos, Lq.pos, Lr.pos] with p a b c
    field_simp))
  have q5 := ratio_sum e5 base ht (c := (((rho ε T₁ t)⁻¹ - 1)⁻¹ + 1) * (rho ε T₂ t)⁻¹)
    (((hp.add_const 1).mul Lq.lim).congr' (by
      filter_upwards [Lp.pos, Lq.pos, Lr.pos] with p a b c
      rw [cum_succ]
      field_simp))
  have q6 := ratio_sum e6 base ht (c := ((rho ε T₁ t)⁻¹ - 1)⁻¹) (hp.congr' (by
    filter_upwards [Lp.pos, Lq.pos, Lr.pos] with p a b c
    field_simp))
  have pos := sum_pos_of_peak base ht
  have all := (((q1.mul_const ((2 * u 2 - u 0 - u 1) / 6)).add_const ((2 * u 2 - u 0 - u 1) / 3)).add
    ((q3.mul_const ((u 2 - u 0) / 2)).add (q4.mul_const ((u 2 - u 0) / 2)))).add
    ((q5.mul_const ((u 2 - u 1) / 2)).add (q6.mul_const ((u 2 - u 1) / 2)))
  have val : (rho ε T₁ t)⁻¹ * (rho ε T₂ t)⁻¹ * ((2 * u 2 - u 0 - u 1) / 6) + (2 * u 2 - u 0 - u 1) / 3 +
      ((rho ε T₁ t)⁻¹ * (((rho ε T₂ t)⁻¹ - 1)⁻¹ + 1) * ((u 2 - u 0) / 2) + ((rho ε T₂ t)⁻¹ - 1)⁻¹ * ((u 2 - u 0) / 2)) +
      ((((rho ε T₁ t)⁻¹ - 1)⁻¹ + 1) * (rho ε T₂ t)⁻¹ * ((u 2 - u 1) / 2) + ((rho ε T₁ t)⁻¹ - 1)⁻¹ * ((u 2 - u 1) / 2)) =
      (weight (rho ε T₁ t) (rho ε T₂ t) * (u 2 - u 0) + weight (rho ε T₂ t) (rho ε T₁ t) * (u 2 - u 1)) /
        (rho ε T₁ t * rho ε T₂ t) := by
    have p1 := rho_pos h0 h1 ht (by linarith : t < T₁)
    have p2 := rho_pos h0 h1 ht (by linarith : t < T₂)
    generalize rho ε T₁ t = x at *
    generalize rho ε T₂ t = y at *
    have i1 : (x⁻¹ - 1)⁻¹ = x / (1 - x) := by rw [← one_div x, div_sub_one p1.ne', inv_div]
    have i2 : (y⁻¹ - 1)⁻¹ = y / (1 - y) := by rw [← one_div y, div_sub_one p2.ne', inv_div]
    have n1 : 1 - x ≠ 0 := by linarith
    have n2 : 1 - y ≠ 0 := by linarith
    rw [i1, i2, weight, weight]
    field_simp
    ring
  rw [val] at all
  refine all.congr' ?_
  filter_upwards [pos] with n hn
  have comm : ∀ f g : ℕ → ℝ, ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (f k * g k) =
      ∑ k ∈ range (M₃ n + 1), bin ε (M₃ n) k * (g k * f k) := fun f g => sum_congr rfl fun k _ => by ring
  rw [total_eq, comm (fun k => tal ε (M₂ n) b (k + 1)), comm (tal ε (M₂ n) b)]
  change 0 < level ε (M₁ n) (M₂ n) (M₃ n) a b at hn
  change _ / level ε (M₁ n) (M₂ n) (M₃ n) a b * _ + _ + (_ / level ε (M₁ n) (M₂ n) (M₃ n) a b * _ +
    _ / level ε (M₁ n) (M₂ n) (M₃ n) a b * _) + (_ / level ε (M₁ n) (M₂ n) (M₃ n) a b * _ +
    _ / level ε (M₁ n) (M₂ n) (M₃ n) a b * _) = _
  field_simp

section Decision

variable (h0 : 0 < ε) (h1 : ε < 1) (hM₁ : Tendsto (fun n => (M₁ n : ℝ) / n) atTop (𝓝 T₁))
  (hM₂ : Tendsto (fun n => (M₂ n : ℝ) / n) atTop (𝓝 T₂)) (hM₃ : Tendsto (fun n => (M₃ n : ℝ) / n) atTop (𝓝 T₃))
  (ht : 0 < t) (h3 : t < T₃) (h2 : T₃ < T₂) (h12 : T₂ < T₁)
  (hl : rho ε T₁ t * rho ε T₂ t * rho ε T₃ t = 1) (hr : rho ε T₂ t < 1) (u : Fin 3 → ℝ) (a b : ℕ)

include h0 h1 hM₁ hM₂ hM₃ ht h3 h2 h12 hl hr

/-- **In large electorates the mark for the third is worth giving** if its utility is above the weighted mean. -/
theorem approves (hu : (weight (rho ε T₁ t) (rho ε T₂ t) * u 0 + weight (rho ε T₂ t) (rho ε T₁ t) * u 1) /
    (weight (rho ε T₁ t) (rho ε T₂ t) + weight (rho ε T₂ t) (rho ε T₁ t)) < u 2) :
    ∀ᶠ n in atTop, 0 < total ε u (M₁ n) (M₂ n) (M₃ n) a b := by
  have p1 := rho_pos h0 h1 ht (by linarith : t < T₁)
  have p2 := rho_pos h0 h1 ht (by linarith : t < T₂)
  have r1 : rho ε T₁ t < 1 := by
    refine lt_trans ?_ hr
    have b1 : 0 < 1 - ε := by linarith
    unfold rho
    exact div_lt_div_of_pos_left (by positivity) (mul_pos (by linarith) b1) (mul_lt_mul_of_pos_right (by linarith) b1)
  rw [div_lt_iff₀ (add_pos (weight_pos p1 p2 hr) (weight_pos p2 p1 r1))] at hu
  have lim := cut_limit h0 h1 hM₁ hM₂ hM₃ ht h3 h2 h12 hl hr u a b
  filter_upwards [lim.eventually (lt_mem_nhds (div_pos (by linarith) (mul_pos p1 p2)))] with n hn
  have nn : 0 ≤ level ε (M₁ n) (M₂ n) (M₃ n) a b := sum_nonneg fun k _ => mul_nonneg ((bin_tp h0 h1 _).nn k)
    (mul_nonneg (((bin_tp h0 h1 _).back a).nn k) (((bin_tp h0 h1 _).back b).nn k))
  exact (div_pos_iff.1 hn).elim (fun h => h.1) fun h => absurd h.2 (not_lt.2 nn)

/-- **And not worth giving** if it is below. -/
theorem rejects (hu : u 2 < (weight (rho ε T₁ t) (rho ε T₂ t) * u 0 + weight (rho ε T₂ t) (rho ε T₁ t) * u 1) /
    (weight (rho ε T₁ t) (rho ε T₂ t) + weight (rho ε T₂ t) (rho ε T₁ t))) :
    ∀ᶠ n in atTop, total ε u (M₁ n) (M₂ n) (M₃ n) a b < 0 := by
  have neg : ∀ n, total ε (fun x => -u x) (M₁ n) (M₂ n) (M₃ n) a b = -total ε u (M₁ n) (M₂ n) (M₃ n) a b := fun n => by
    rw [total_eq, total_eq]; ring
  have := approves h0 h1 hM₁ hM₂ hM₃ ht h3 h2 h12 hl hr (fun x => -u x) a b (by
    rw [mul_neg, mul_neg, ← neg_add, neg_div]; linarith)
  filter_upwards [this] with n hn
  rw [neg] at hn
  linarith

end Decision

end TiesOfThreeLimit
