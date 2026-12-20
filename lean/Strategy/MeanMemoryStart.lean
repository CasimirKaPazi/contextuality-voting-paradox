/-
  Play with memory under the rule of the mean: there is a play from every start. *The Rule of the Mean with Memory*
  (`notes/strategy/strategic-information/mean-with-memory.md`, Proposition 3 (2)).

  `Strategy/MeanMemoryPlay.lean` shows where every play ends (`Play`, `play_tendsto`). Here a play is constructed
  from every lottery, for any matrix B of tallies on any finite set (`exists_play`), so that the proposition is
  not empty (`every_start`).

  The play in rounds with step h adds h at a candidate with the least tally, again and again (`grid`). As functions
  of time these polygons have a limit along an ultrafilter at every time, since they are bounded. The limit z does
  not decrease, its sum grows at rate 1, and it is constant in x near every time T at which the tally of x is not
  least (`still`): the polygons that are close to z at T are close to it near T as well, since they move at most at
  rate 1 up to a step, so none of them adds anything at x there. So wherever z has a derivative, this is a lottery on
  the least tallies, and q(t) = z(eᵗ − 1)/eᵗ is the play.
-/
module

public import Mathlib
public import Strategy.MeanMemoryPlay

@[expose] public section

namespace MeanMemory

open Finset Filter Topology MaximalLotteries

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

/-! ### The play in rounds -/

/-- A candidate with the least tally. -/
noncomputable def last (B : X → X → ℝ) (v : X → ℝ) : X :=
  (exists_min_image univ (tal B v) univ_nonempty).choose

omit [DecidableEq X] in
lemma last_le (B : X → X → ℝ) (v : X → ℝ) (y : X) : tal B v (last B v) ≤ tal B v y :=
  (exists_min_image univ (tal B v) univ_nonempty).choose_spec.2 y (mem_univ y)

/-- The counts after k rounds with step h. -/
noncomputable def grid (B : X → X → ℝ) (h : ℝ) (q₀ : X → ℝ) : ℕ → X → ℝ
  | 0 => q₀
  | k + 1 => fun x => grid B h q₀ k x + if x = last B (grid B h q₀ k) then h else 0

variable {B : X → X → ℝ} {q₀ : X → ℝ} {h : ℝ}

lemma grid_mono (hh : 0 ≤ h) (x : X) : Monotone fun k => grid B h q₀ k x :=
  monotone_nat_of_le_succ fun k => by
    change _ ≤ grid B h q₀ k x + _
    split_ifs <;> linarith

lemma grid_sum (k : ℕ) : ∑ x, grid B h q₀ k x = ∑ x, q₀ x + k * h := by
  induction k with
  | zero => simp [grid]
  | succ k ih =>
    simp only [grid, sum_add_distrib, ih, sum_ite_eq', mem_univ, ite_true]
    push_cast; ring

lemma grid_step (hh : 0 ≤ h) (x : X) {k l : ℕ} (hkl : k ≤ l) :
    grid B h q₀ l x - grid B h q₀ k x ≤ ((l : ℝ) - k) * h := by
  have h1 : ∑ y, (grid B h q₀ l y - grid B h q₀ k y) = ((l : ℝ) - k) * h := by
    rw [sum_sub_distrib, grid_sum, grid_sum]; ring
  rw [← h1]
  exact single_le_sum (f := fun y => grid B h q₀ l y - grid B h q₀ k y)
    (fun y _ => sub_nonneg.2 (grid_mono hh y hkl)) (mem_univ x)

lemma grid_still (x : X) {k l : ℕ} (hkl : k ≤ l)
    (hx : ∀ j, k ≤ j → j < l → last B (grid B h q₀ j) ≠ x) : grid B h q₀ l x = grid B h q₀ k x := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    change grid B h q₀ l x + _ = _
    rw [ih fun j h1 h2 => hx j h1 (by omega), ite_eq_right (hx l hl (by omega)).symm, add_zero]

/-! ### The polygons in time -/

/-- The step of the n-th polygon. -/
noncomputable def stp (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma stp_pos (n : ℕ) : 0 < stp n := by unfold stp; positivity

/-- The number of rounds of the n-th polygon up to the time T. -/
noncomputable def rounds (n : ℕ) (T : ℝ) : ℕ := ⌊T / stp n⌋₊

lemma rounds_mono (n : ℕ) {T T' : ℝ} (hT : T ≤ T') : rounds n T ≤ rounds n T' :=
  Nat.floor_mono (div_le_div_of_nonneg_right hT (stp_pos n).le)

lemma rounds_le (n : ℕ) {T : ℝ} (hT : 0 ≤ T) : rounds n T * stp n ≤ T :=
  (le_div_iff₀ (stp_pos n)).1 (Nat.floor_le (div_nonneg hT (stp_pos n).le))

lemma lt_rounds (n : ℕ) (T : ℝ) : T < rounds n T * stp n + stp n := by
  have h := (div_lt_iff₀ (stp_pos n)).1 (Nat.lt_floor_add_one (T / stp n))
  unfold rounds
  linarith

lemma rounds_sub (n : ℕ) {T T' : ℝ} (hT : T ≤ T') :
    ((rounds n T' : ℝ) - rounds n T) * stp n ≤ T' - T + stp n := by
  rcases le_or_gt 0 T' with h0 | h0
  · linarith [rounds_le n h0, lt_rounds n T]
  · have e : ∀ S : ℝ, S < 0 → rounds n S = 0 := fun S hS =>
      Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hS.le (stp_pos n).le)
    rw [e T' h0, e T (hT.trans_lt h0)]
    simp only [sub_self, zero_mul]
    linarith [stp_pos n]

/-- The n-th polygon at the time T. -/
noncomputable def poly (B : X → X → ℝ) (q₀ : X → ℝ) (n : ℕ) (T : ℝ) : X → ℝ :=
  grid B (stp n) q₀ (rounds n T)

lemma poly_mono (n : ℕ) (x : X) : Monotone fun T => poly B q₀ n T x := fun _ _ hT =>
  grid_mono (stp_pos n).le x (rounds_mono n hT)

lemma poly_sub (n : ℕ) (x : X) {T T' : ℝ} (hT : T ≤ T') :
    poly B q₀ n T' x - poly B q₀ n T x ≤ T' - T + stp n :=
  (grid_step (stp_pos n).le x (rounds_mono n hT)).trans (rounds_sub n hT)

lemma poly_zero (n : ℕ) : poly B q₀ n 0 = q₀ := by simp [poly, rounds, grid]

/-! ### The limit -/

lemma stp_tendsto : Tendsto stp (hyperfilter ℕ) (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop

/-- **The polygons have a limit at every time.** -/
lemma exists_limit (B : X → X → ℝ) (q₀ : X → ℝ) : ∃ z : ℝ → X → ℝ, ∀ T x,
    Tendsto (fun n => poly B q₀ n T x) (hyperfilter ℕ) (𝓝 (z T x)) := by
  have h1 : ∀ T x, ∃ a, Tendsto (fun n => poly B q₀ n T x) (hyperfilter ℕ) (𝓝 a) := fun T x => by
    have hb : ∀ n, poly B q₀ n T x ∈ Set.Icc (q₀ x - (|T| + 1)) (q₀ x + (|T| + 1)) := fun n => by
      have hs : stp n ≤ 1 := by
        unfold stp; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h0 : poly B q₀ n 0 x = q₀ x := by rw [poly_zero]
      rcases le_total 0 T with hT | hT
      · have a1 := poly_mono (B := B) (q₀ := q₀) n x hT
        have a2 := poly_sub (B := B) (q₀ := q₀) n x hT
        simp only [h0] at a1 a2
        rw [abs_of_nonneg hT]
        constructor <;> linarith
      · have a1 := poly_mono (B := B) (q₀ := q₀) n x hT
        have a2 := poly_sub (B := B) (q₀ := q₀) n x hT
        simp only [h0] at a1 a2
        rw [abs_of_nonpos hT]
        constructor <;> linarith
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n => poly B q₀ n T x)
      (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' hb)))
    exact ⟨a, ha⟩
  choose z hz using h1
  exact ⟨z, hz⟩

section Limit

variable {z : ℝ → X → ℝ}
  (hz : ∀ T x, Tendsto (fun n => poly B q₀ n T x) (hyperfilter ℕ) (𝓝 (z T x)))
include hz

lemma limit_zero : z 0 = q₀ := by
  funext x
  refine tendsto_nhds_unique (hz 0 x) ?_
  simp only [poly_zero]
  exact tendsto_const_nhds

lemma limit_mono (x : X) : Monotone fun T => z T x := fun T T' hT =>
  le_of_tendsto_of_tendsto' (hz T x) (hz T' x) fun n => poly_mono n x hT

lemma limit_sub (x : X) {T T' : ℝ} (hT : T ≤ T') : z T' x - z T x ≤ T' - T := by
  have h1 := (hz T' x).sub (hz T x)
  have h2 : Tendsto (fun n => T' - T + stp n) (hyperfilter ℕ) (𝓝 (T' - T + 0)) :=
    tendsto_const_nhds.add stp_tendsto
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 fun n => poly_sub n x hT

lemma limit_lipschitz (x : X) : LipschitzWith 1 fun T => z T x := by
  refine LipschitzWith.of_dist_le_mul fun T T' => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total T T' with hT | hT
  · rw [abs_sub_comm, abs_sub_comm T, abs_of_nonneg (sub_nonneg.2 (limit_mono hz x hT)),
      abs_of_nonneg (sub_nonneg.2 hT)]
    exact limit_sub hz x hT
  · rw [abs_of_nonneg (sub_nonneg.2 (limit_mono hz x hT)), abs_of_nonneg (sub_nonneg.2 hT)]
    exact limit_sub hz x hT

lemma limit_sum {T : ℝ} (hT : 0 ≤ T) : ∑ x, z T x = ∑ x, q₀ x + T := by
  have h1 : Tendsto (fun n => ∑ x, poly B q₀ n T x) (hyperfilter ℕ) (𝓝 (∑ x, z T x)) :=
    tendsto_finsetSum _ fun x _ => hz T x
  refine tendsto_nhds_unique h1 ?_
  have e : ∀ n, ∑ x, poly B q₀ n T x = ∑ x, q₀ x + rounds n T * stp n := fun n => grid_sum _
  simp only [e]
  refine tendsto_const_nhds.add ?_
  have h2 : Tendsto (fun n => T - stp n) (hyperfilter ℕ) (𝓝 (T - 0)) :=
    tendsto_const_nhds.sub stp_tendsto
  rw [sub_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds
    (fun n => by have := lt_rounds n T; dsimp only; linarith) fun n => rounds_le n hT

/-- **Near a time at which the tally of x is not least, z is constant in x.** -/
theorem still {T : ℝ} {x y : X} (hxy : tal B (z T) y < tal B (z T) x) :
    ∃ δ > 0, ∀ T', |T' - T| < δ → z T' x = z T x := by
  have hcont : Continuous fun v : X → ℝ => tal B v x - tal B v y := by unfold tal; fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hcont) (z T)
    (show (0 : ℝ) < tal B (z T) x - tal B (z T) y by linarith)
  refine ⟨ε / 4, by positivity, fun T' hT' => ?_⟩
  refine tendsto_nhds_unique (hz T' x) ((hz T x).congr' ?_)
  have e1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ u, |poly B q₀ n T u - z T u| < ε / 4 :=
    eventually_all.2 fun u => by
      have := Metric.tendsto_nhds.1 (hz T u) (ε / 4) (by positivity)
      simpa only [Real.dist_eq] using this
  have e2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), stp n < ε / 4 :=
    stp_tendsto.eventually_lt_const (by positivity)
  filter_upwards [e1, e2] with n h1 h2
  -- no round between the two times adds at x
  have key : ∀ j : ℕ, (∀ u, |grid B (stp n) q₀ j u - poly B q₀ n T u| < ε / 2) →
      last B (grid B (stp n) q₀ j) ≠ x := fun j hj hx => by
    have hmem : grid B (stp n) q₀ j ∈ Metric.ball (z T) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro u
      rw [Real.dist_eq]
      have := abs_sub_le (grid B (stp n) q₀ j u) (poly B q₀ n T u) (z T u)
      linarith [hj u, h1 u]
    have h3 : (0 : ℝ) < tal B (grid B (stp n) q₀ j) x - tal B (grid B (stp n) q₀ j) y := hball hmem
    have h4 := last_le B (grid B (stp n) q₀ j) y
    rw [hx] at h4
    linarith
  have hs := (stp_pos n).le
  rcases le_total T T' with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hT'
    refine (grid_still x (rounds_mono n hle) fun j hj hj' => key j fun u => ?_).symm
    have a1 := grid_mono (B := B) (q₀ := q₀) hs u hj
    have a2 := grid_mono (B := B) (q₀ := q₀) hs u hj'.le
    have a3 := poly_sub (B := B) (q₀ := q₀) n u hle
    unfold poly at a3 ⊢
    dsimp only at a1 a2
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 hle)] at hT'
    refine grid_still x (rounds_mono n hle) fun j hj hj' => key j fun u => ?_
    have a1 := grid_mono (B := B) (q₀ := q₀) hs u hj
    have a2 := grid_mono (B := B) (q₀ := q₀) hs u hj'.le
    have a3 := poly_sub (B := B) (q₀ := q₀) n u hle
    unfold poly at a3 ⊢
    dsimp only at a1 a2
    rw [abs_of_nonpos (by linarith)]
    linarith

end Limit

/-! ### The play -/

omit [Nonempty X] [DecidableEq X] in
lemma tal_smul (c : ℝ) (v : X → ℝ) (x : X) : tal B (fun y => c * v y) x = c * tal B v x := by
  unfold tal
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

omit [DecidableEq X] in
/-- **There is a play from every start**, for every matrix of tallies. -/
theorem exists_play (B : X → X → ℝ) {q₀ : X → ℝ} (h0 : q₀ ∈ simplex X) :
    ∃ q : ℝ → X → ℝ, q 0 = q₀ ∧ Play B q := by
  classical
  obtain ⟨z, hz⟩ := exists_limit B q₀
  let w : ℝ → X → ℝ := fun t x => z (Real.exp t - 1) x
  let q : ℝ → X → ℝ := fun t x => Real.exp (-t) * w t x
  have hw : ∀ t x, Real.exp t * q t x = w t x := fun t x => by
    change Real.exp t * (Real.exp (-t) * w t x) = _
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hac : ∀ x T, 0 ≤ T → AbsolutelyContinuousOnInterval (fun t => q t x) 0 T := fun x T _ => by
    have e1 : AbsolutelyContinuousOnInterval (fun t : ℝ => Real.exp t - 1) 0 T :=
      ((Real.contDiff_exp (n := 1)).sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    have e2 : AbsolutelyContinuousOnInterval (fun t : ℝ => Real.exp (-t)) 0 T :=
      ((Real.contDiff_exp (n := 1)).comp contDiff_neg).contDiffOn.absolutelyContinuousOnInterval
    exact e2.fun_mul ((limit_lipschitz hz x).comp_absolutelyContinuousOnInterval e1)
  refine ⟨q, ?_, hac, ?_⟩
  · funext x
    change Real.exp (-0) * z (Real.exp 0 - 1) x = _
    rw [neg_zero, Real.exp_zero, one_mul, sub_self, limit_zero hz]
  -- almost every time is a point of differentiability
  have hdiff : ∀ᵐ t : ℝ, ∀ (N : ℕ) (x : X), t ∈ Set.uIcc (0 : ℝ) N →
      DifferentiableAt ℝ (fun s => q s x) t :=
    MeasureTheory.ae_all_iff.2 fun N => MeasureTheory.ae_all_iff.2 fun x =>
      (hac x N (Nat.cast_nonneg N)).ae_differentiableAt
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp [MeasureTheory.ae_iff]
  filter_upwards [hdiff, hne] with t hd ht0 ht
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hD : ∀ x, HasDerivAt (fun s => q s x) (deriv (fun s => q s x) t) t := fun x =>
    (hd N x (by rw [Set.uIcc_of_le (Nat.cast_nonneg N)]; exact ⟨ht, hN⟩)).hasDerivAt
  set d : X → ℝ := fun x => deriv (fun s => q s x) t with hddef
  have hexp := Real.exp_pos t
  -- the derivative of the counts
  have hwD : ∀ x, HasDerivAt (fun s => w s x) (Real.exp t * (d x + q t x)) t := fun x => by
    have h1 := (Real.hasDerivAt_exp t).mul (hD x)
    have h2 : (fun s => w s x) = fun s => Real.exp s * q s x := funext fun s => (hw s x).symm
    rw [h2]
    convert h1 using 1
    ring
  have hwmono : ∀ x, Monotone fun s => w s x := fun x s s' hs =>
    limit_mono hz x (by linarith [Real.exp_le_exp.2 hs])
  have hsumw : ∀ s, 0 ≤ s → ∑ x, w s x = Real.exp s := fun s hs => by
    change ∑ x, z (Real.exp s - 1) x = _
    rw [limit_sum hz (by linarith [Real.one_le_exp hs]), h0.2]; ring
  have hpos : ∀ x, 0 ≤ d x + q t x := fun x => by
    have h1 : 0 ≤ deriv (fun s => w s x) t := (hwmono x).deriv_nonneg
    rw [(hwD x).deriv] at h1
    exact nonneg_of_mul_nonneg_right h1 hexp
  refine ⟨fun x => d x + q t x, ⟨hpos, ?_⟩, fun x hx y => ?_, fun x =>
    (hD x).congr_deriv (by change d x = d x + q t x - q t x; ring)⟩
  · have h1 : HasDerivAt (fun s => ∑ x, w s x) (∑ x, Real.exp t * (d x + q t x)) t :=
      HasDerivAt.fun_sum fun x _ => hwD x
    have h2 : (fun s => ∑ x, w s x) =ᶠ[𝓝 t] Real.exp := by
      filter_upwards [lt_mem_nhds htpos] with s hs
      exact hsumw s hs.le
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (Real.hasDerivAt_exp t)
    rw [← mul_sum] at h3
    exact mul_left_cancel₀ hexp.ne' (h3.trans (mul_one _).symm)
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : tal B (z (Real.exp t - 1)) y < tal B (z (Real.exp t - 1)) x := by
      have e : ∀ u, tal B (q t) u = Real.exp (-t) * tal B (z (Real.exp t - 1)) u := fun u =>
        tal_smul _ _ u
      rw [e, e] at hlt
      exact lt_of_mul_lt_mul_left hlt (Real.exp_pos _).le
    obtain ⟨δ, hδ, hstill⟩ := still hz h1
    have h2 : (fun s => w s x) =ᶠ[𝓝 t] fun _ => w t x := by
      have hc : Tendsto (fun s => Real.exp s - 1) (𝓝 t) (𝓝 (Real.exp t - 1)) :=
        (Real.continuous_exp.sub continuous_const).tendsto t
      filter_upwards [Metric.tendsto_nhds.1 hc δ hδ] with s hs
      exact hstill _ (by rwa [Real.dist_eq] at hs)
    have h3 := ((hwD x).congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const t (w t x))
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hexp.ne' h4
    · exact hx.ne' h4

omit [DecidableEq X] in
/-- **Proposition 3 (2), from every start**: if the form is positive, there is a play from every lottery, and it
tends to the one end. -/
theorem every_start {B : X → X → ℝ}
    (hpos : ∀ ξ : X → ℝ, ∑ x, ξ x = 0 → ξ ≠ 0 → 0 < form B ξ ξ) {e : X → ℝ} (he : End B e)
    {q₀ : X → ℝ} (h0 : q₀ ∈ simplex X) :
    ∃ q : ℝ → X → ℝ, q 0 = q₀ ∧ Play B q ∧ Tendsto q atTop (𝓝 e) := by
  obtain ⟨q, hq0, hq⟩ := exists_play B h0
  exact ⟨q, hq0, hq, play_tendsto hpos hq (by rw [hq0]; exact h0) he⟩

end MeanMemory
