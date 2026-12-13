/-
  The proposition on squared distance of *CORE and the Formal Results* (`notes/consent/core-connection.md`,
  Section 3b, "When the floor is the endowment").

  Setting. The outcomes are the points of a real inner product space E of any dimension, and a
  lottery is finitely supported: weights `w : ι → ℝ` on points `y : ι → E` for a finite type ι,
  non-negative and adding up to one. A utility is `β − α ‖x − p‖²` with peak p and `α > 0`; its
  expected value under a lottery is `eu`. The members of a group S (a finite set of
  participants) have peaks `q m` and slopes `α m > 0`, and the random ballot over S gives each
  member's peak the weight 1/|S| (`ballot`). The group can harm j at one step (`CanHarm`) if
  some lottery that every member weakly prefers to the random ballot is worse for j.

  * `loss_shift`: the expected squared distance to r of the lottery that moves the points `q m`
    of the members towards their mean `q̄` by the factor t and then by the vector a is
    ‖q̄ + a − r‖² + t² V, with V the variance of the random ballot: the decomposition by mean and
    variance.
  * `sq_identity`: if p = Σ λ_z z with weights adding up to one, then
    ‖x − p‖² − Σ λ_z ‖x − z‖² does not depend on x.
  * `no_harm_of_mem`: **inside the hull no harm**: if p_j lies in the convex hull of the
    members' peaks, every lottery that all members weakly prefer to the random ballot is worth
    at least the random ballot to j. Condition (∗) holds with equality everywhere.
  * `sep`: a point outside the convex hull of finitely many points is separated from it by a
    direction d, ⟪d, p⟫ < ⟪d, z⟫ for every point z of the hull, from the nearest point of the
    hull (which exists since the hull is compact).
  * `harm_of_not_mem`: **outside the hull harm**: if p_j lies outside and two members have
    different peaks, the lottery that moves the mean by ε d and shrinks the spread to keep
    every member's expected loss is worse for j.
  * `squared`: **the proposition**: a group with two different peaks can harm j at one step
    exactly when p_j lies outside the convex hull of the members' peaks.

  The note's proof lowers the variance by an amount bounded with the largest d·(q̄ − q_m) and
  takes ε small; here the factor t² = 1 − (2εM + ε²‖d‖²)/V is given explicitly, with
  ε = min(1, V/(2M + ‖d‖² + 1)), and the lottery puts weight 1/|S| on each moved peak.

  Not here: the criterion itself (linear programming duality) and its bound for one layer of
  groups.
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace CoreSquared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The expected utility of the lottery (w, y) for the utility `β − α ‖x − p‖²`. -/
noncomputable def eu {ι : Type} [Fintype ι] (w : ι → ℝ) (y : ι → E) (β α : ℝ) (p : E) : ℝ :=
  ∑ i, w i * (β - α * ‖y i - p‖ ^ 2)

/-- The expected squared distance from p. -/
noncomputable def loss {ι : Type} [Fintype ι] (w : ι → ℝ) (y : ι → E) (p : E) : ℝ :=
  ∑ i, w i * ‖y i - p‖ ^ 2

/-- A lottery: non-negative weights adding up to one. -/
def IsLot {ι : Type} [Fintype ι] (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

omit [InnerProductSpace ℝ E] in
lemma eu_eq {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsLot w) (y : ι → E) (β α : ℝ) (p : E) :
    eu w y β α p = β - α * loss w y p := by
  simp only [eu, loss, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul, mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

/-- The random ballot over S: weight 1/|S| on each member. -/
noncomputable def ballot (S : Finset V) (m : V) : ℝ := if m ∈ S then (S.card : ℝ)⁻¹ else 0

lemma ballot_lot {S : Finset V} (hS : S.Nonempty) : IsLot (ballot S) := by
  refine ⟨fun m => by unfold ballot; split_ifs <;> positivity, ?_⟩
  simp only [ballot]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  field_simp

/-- The group S can harm j (peak p, slope α_j > 0, any β_j) at one step. -/
def CanHarm (S : Finset V) (q : V → E) (α β : V → ℝ) (αj βj : ℝ) (p : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (y : ι → E), IsLot w ∧
    (∀ m ∈ S, eu (ballot S) q (β m) (α m) (q m) ≤ eu w y (β m) (α m) (q m)) ∧
    eu w y βj αj p < eu (ballot S) q βj αj p

/-! ### Inside the hull -/

/-- If p is a combination of the points z with weights adding up to one, then
‖x − p‖² − Σ λ_z ‖x − z‖² does not depend on x. -/
lemma sq_identity (P : Finset E) (lam : E → ℝ) (h1 : ∑ z ∈ P, lam z = 1)
    (x : E) : ‖x - ∑ z ∈ P, lam z • z‖ ^ 2 - ∑ z ∈ P, lam z * ‖x - z‖ ^ 2 =
      ‖∑ z ∈ P, lam z • z‖ ^ 2 - ∑ z ∈ P, lam z * ‖z‖ ^ 2 := by
  have e : ∀ z, ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x z + ‖z‖ ^ 2 := fun z => norm_sub_sq_real x z
  rw [e]
  simp only [e, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, one_mul,
    inner_sum, inner_smul_right, mul_sum]
  have : ∑ z ∈ P, lam z * (2 * inner ℝ x z) = ∑ z ∈ P, 2 * (lam z * inner ℝ x z) :=
    sum_congr rfl (fun z _ => by ring)
  rw [this]
  ring

/-- The expected loss from p is the λ-combination of the expected losses from the points z, plus
a constant. -/
lemma loss_comb {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsLot w) (y : ι → E) (P : Finset E)
    (lam : E → ℝ) (h1 : ∑ z ∈ P, lam z = 1) :
    loss w y (∑ z ∈ P, lam z • z) = ∑ z ∈ P, lam z * loss w y z +
      (‖∑ z ∈ P, lam z • z‖ ^ 2 - ∑ z ∈ P, lam z * ‖z‖ ^ 2) := by
  set K := ‖∑ z ∈ P, lam z • z‖ ^ 2 - ∑ z ∈ P, lam z * ‖z‖ ^ 2
  have hi : ∀ i, ‖y i - ∑ z ∈ P, lam z • z‖ ^ 2 = ∑ z ∈ P, lam z * ‖y i - z‖ ^ 2 + K :=
    fun i => by have := sq_identity P lam h1 (y i); linarith
  unfold loss
  simp only [hi, mul_add, sum_add_distrib, ← sum_mul, hw.2, one_mul, mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl (fun z _ => sum_congr rfl (fun i _ => by ring))

/-- **Inside the hull no harm**: if p lies in the convex hull of the members' peaks, every
lottery that all members weakly prefer to the random ballot is worth at least as much to j. -/
theorem no_harm_of_mem {S : Finset V} (hS : S.Nonempty) (q : V → E) (α β : V → ℝ)
    (hα : ∀ m ∈ S, 0 < α m) {αj : ℝ} (βj : ℝ) (hαj : 0 ≤ αj) {p : E}
    (hp : p ∈ convexHull ℝ (q '' (S : Set V))) : ¬ CanHarm S q α β αj βj p := by
  classical
  rintro ⟨ι, _, w, y, hw, hmem, hj⟩
  have hb := ballot_lot hS
  rw [← coe_image, Finset.mem_convexHull] at hp
  obtain ⟨lam, hlam0, hlam1, hc⟩ := hp
  rw [Finset.centerMass_eq_of_sum_1 _ _ hlam1] at hc
  simp only [id] at hc
  -- every peak loses no more under the lottery than under the random ballot
  have hz : ∀ z ∈ S.image q, loss w y z ≤ loss (ballot S) q z := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
    have := hmem m hm
    rw [eu_eq hb, eu_eq hw] at this
    have := hα m hm
    nlinarith
  have hL := loss_comb hw y (S.image q) lam hlam1
  have hE := loss_comb hb q (S.image q) lam hlam1
  rw [hc] at hL hE
  have hle : loss w y p ≤ loss (ballot S) q p := by
    rw [hL, hE]
    have := sum_le_sum fun z hz' => mul_le_mul_of_nonneg_left (hz z hz') (hlam0 z hz')
    linarith
  rw [eu_eq hb, eu_eq hw] at hj
  nlinarith

/-! ### Outside the hull -/

/-- A point outside the convex hull of finitely many points is separated from it by a
direction, through the nearest point of the hull. -/
lemma sep {P : Finset E} (hP : P.Nonempty) {p : E} (hp : p ∉ convexHull ℝ (P : Set E)) :
    ∃ d : E, ∀ z ∈ convexHull ℝ (P : Set E), inner ℝ d p < inner ℝ d z := by
  set K := convexHull ℝ (P : Set E)
  have hK : IsCompact K := P.finite_toSet.isCompact_convexHull ℝ
  have hne : K.Nonempty := by
    obtain ⟨z0, hz0⟩ := hP
    exact ⟨z0, subset_convexHull ℝ _ (by exact_mod_cast hz0)⟩
  obtain ⟨c, hcK, hmin⟩ := hK.exists_isMinOn hne (f := fun c => ‖p - c‖ ^ 2)
    (by fun_prop)
  refine ⟨c - p, fun z hz => ?_⟩
  -- the variational inequality ⟪p − c, z − c⟫ ≤ 0
  have hvar : inner ℝ (p - c) (z - c) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set a := inner ℝ (p - c) (z - c)
    set B := ‖z - c‖ ^ 2
    have hB : 0 < B := by
      have : z - c ≠ 0 := by
        intro h0
        have : a = 0 := by simp only [a, h0, inner_zero_right]
        linarith
      positivity
    set t := min 1 (a / B)
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos hB)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htB : t * B ≤ a := by
      have := min_le_right 1 (a / B)
      calc t * B ≤ a / B * B := mul_le_mul_of_nonneg_right this hB.le
        _ = a := div_mul_cancel₀ a hB.ne'
    have hmem : c + t • (z - c) ∈ K := by
      have := (convex_convexHull ℝ (P : Set E)).add_smul_sub_mem hcK hz ⟨ht0.le, ht1⟩
      exact this
    have hm : ‖p - c‖ ^ 2 ≤ ‖p - (c + t • (z - c))‖ ^ 2 := hmin hmem
    have e : p - (c + t • (z - c)) = (p - c) - t • (z - c) := by abel
    rw [e, norm_sub_sq_real (p - c) (t • (z - c)), inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at hm
    -- ‖p − c‖² ≤ ‖p − c‖² − 2ta + t²B, so 2a ≤ tB ≤ a
    have h2 : 2 * a ≤ t * B := by nlinarith
    linarith
  have hd : c - p ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hp (h0 ▸ hcK)
  have e : inner ℝ (c - p) z - inner ℝ (c - p) p = ‖c - p‖ ^ 2 - inner ℝ (p - c) (z - c) := by
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
    have : z - p = (z - c) + (c - p) := by abel
    rw [this, inner_add_right, show p - c = -(c - p) by abel, inner_neg_left]
    ring
  have : 0 < ‖c - p‖ ^ 2 := by positivity
  linarith

/-- The expected squared distance to r after moving the points towards their mean qbar by the
factor t and then by a: the decomposition by mean and variance. -/
lemma loss_shift {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsLot w) (q : ι → E) (a : E) (t : ℝ)
    (r : E) :
    loss w (fun i => (∑ k, w k • q k) + a + t • (q i - ∑ k, w k • q k)) r =
      ‖(∑ k, w k • q k) + a - r‖ ^ 2 + t ^ 2 * loss w q (∑ k, w k • q k) := by
  set qbar := ∑ k, w k • q k
  have h0 : ∑ i, w i • (q i - qbar) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw.2, one_smul, qbar, sub_self]
  unfold loss
  have e : ∀ i, qbar + a + t • (q i - qbar) - r = (qbar + a - r) + t • (q i - qbar) :=
    fun i => by abel
  simp only [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, mul_add, sum_add_distrib, ← sum_mul, hw.2, one_mul]
  have hin : ∑ i, w i * (2 * (t * inner ℝ (qbar + a - r) (q i - qbar))) = 0 := by
    have : ∑ i, w i * (2 * (t * inner ℝ (qbar + a - r) (q i - qbar))) =
        2 * t * inner ℝ (qbar + a - r) (∑ i, w i • (q i - qbar)) := by
      rw [inner_sum, mul_sum]
      exact sum_congr rfl (fun i _ => by rw [inner_smul_right]; ring)
    rw [this, h0, inner_zero_right, mul_zero]
  rw [hin, add_zero, mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

/-- **Outside the hull harm**: with two different peaks in the group and p outside their convex
hull, moving the mean away from p and shrinking the spread harms j and no member. -/
theorem harm_of_not_mem {S : Finset V} {m₁ m₂ : V} (h₁ : m₁ ∈ S) (h₂ : m₂ ∈ S) (q : V → E)
    (hq : q m₁ ≠ q m₂) (α β : V → ℝ) (hα : ∀ m ∈ S, 0 < α m) {αj : ℝ} (βj : ℝ) (hαj : 0 < αj)
    {p : E} (hp : p ∉ convexHull ℝ (q '' (S : Set V))) : CanHarm S q α β αj βj p := by
  classical
  have hS : S.Nonempty := ⟨m₁, h₁⟩
  have hb := ballot_lot hS
  set w := ballot S
  set qbar := ∑ k, w k • q k
  set Var := loss w q qbar
  -- the separating direction
  rw [← coe_image] at hp
  obtain ⟨d, hd⟩ := sep (hS.image q) hp
  have hdq : ∀ m ∈ S, inner ℝ d p < inner ℝ d (q m) := fun m hm =>
    hd _ (subset_convexHull ℝ _ (by simp only [coe_image]; exact ⟨m, hm, rfl⟩))
  -- the ballot has positive variance
  have hVar : 0 < Var := by
    have hw1 : 0 < w m₁ := by simp only [w, ballot, h₁, ↓reduceIte]; positivity
    have hw2 : 0 < w m₂ := by simp only [w, ballot, h₂, ↓reduceIte]; positivity
    have hne : q m₁ ≠ qbar ∨ q m₂ ≠ qbar := by
      by_contra h
      push Not at h
      exact hq (h.1.trans h.2.symm)
    have hle : ∀ m, 0 ≤ w m * ‖q m - qbar‖ ^ 2 := fun m => mul_nonneg (hb.1 m) (by positivity)
    rcases hne with h | h
    · have : 0 < w m₁ * ‖q m₁ - qbar‖ ^ 2 :=
        mul_pos hw1 (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2)
      exact lt_of_lt_of_le this (single_le_sum (fun m _ => hle m) (mem_univ m₁))
    · have : 0 < w m₂ * ‖q m₂ - qbar‖ ^ 2 :=
        mul_pos hw2 (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2)
      exact lt_of_lt_of_le this (single_le_sum (fun m _ => hle m) (mem_univ m₂))
  -- the largest gain of a member from the mean, and the step ε
  set M := S.sup' hS (fun m => inner ℝ d (qbar - q m))
  obtain ⟨mst, hmst, hM⟩ := exists_mem_eq_sup' hS (fun m => inner ℝ d (qbar - q m))
  set D := ‖d‖ ^ 2
  set ε := min 1 (Var / (2 * |M| + D + 1))
  have hden : 0 < 2 * |M| + D + 1 := by positivity
  have hε0 : 0 < ε := lt_min one_pos (div_pos hVar hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεV : ε * (2 * |M| + D + 1) ≤ Var := by
    have := min_le_right 1 (Var / (2 * |M| + D + 1))
    calc ε * (2 * |M| + D + 1) ≤ Var / (2 * |M| + D + 1) * (2 * |M| + D + 1) :=
          mul_le_mul_of_nonneg_right this hden.le
      _ = Var := div_mul_cancel₀ _ hden.ne'
  set s2 := 1 - (2 * ε * M + ε ^ 2 * D) / Var
  have hs2 : 0 ≤ s2 := by
    have hM' : M ≤ |M| := le_abs_self M
    have hD : 0 ≤ D := by positivity
    have h1 : 2 * ε * M ≤ 2 * ε * |M| := mul_le_mul_of_nonneg_left hM' (by linarith)
    have h2 : ε ^ 2 * D ≤ ε * D :=
      mul_le_mul_of_nonneg_right (by nlinarith) hD
    have : 2 * ε * M + ε ^ 2 * D ≤ Var := by nlinarith
    simp only [s2, sub_nonneg]
    rwa [div_le_one hVar]
  set t := Real.sqrt s2
  have ht : t ^ 2 = s2 := Real.sq_sqrt hs2
  -- the lottery and its losses
  have hloss : ∀ r, loss w (fun m => qbar + ε • d + t • (q m - qbar)) r =
      ‖qbar - r‖ ^ 2 + 2 * ε * inner ℝ d (qbar - r) + ε ^ 2 * D + s2 * Var := by
    intro r
    rw [loss_shift hb q (ε • d) t r, ht]
    have e : qbar + ε • d - r = (qbar - r) + ε • d := by abel
    rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    ring
  have hE : ∀ r, loss w q r = ‖qbar - r‖ ^ 2 + Var := by
    intro r
    have := loss_shift hb q 0 1 r
    simp only [add_zero, one_smul, add_sub_cancel, one_pow, one_mul] at this
    exact this
  have hs2V : s2 * Var = Var - (2 * ε * M + ε ^ 2 * D) := by
    simp only [s2]
    field_simp
  refine ⟨V, inferInstance, w, fun m => qbar + ε • d + t • (q m - qbar), hb, fun m hm => ?_, ?_⟩
  · rw [eu_eq hb, eu_eq hb, hloss, hE, hs2V]
    have hle : inner ℝ d (qbar - q m) ≤ M := le_sup' (fun m => inner ℝ d (qbar - q m)) hm
    have hl : 2 * ε * inner ℝ d (qbar - q m) ≤ 2 * ε * M :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have := mul_le_mul_of_nonneg_left (show ‖qbar - q m‖ ^ 2 + 2 * ε * inner ℝ d (qbar - q m) +
      ε ^ 2 * D + (Var - (2 * ε * M + ε ^ 2 * D)) ≤ ‖qbar - q m‖ ^ 2 + Var by linarith)
      (hα m hm).le
    linarith
  · rw [eu_eq hb, eu_eq hb, hloss, hE, hs2V]
    have hgap : 0 < inner ℝ d (qbar - p) - M := by
      have : M = inner ℝ d (qbar - q mst) := hM
      rw [this, inner_sub_right, inner_sub_right]
      linarith [hdq mst hmst]
    have hl : 0 < 2 * ε * (inner ℝ d (qbar - p) - M) := by positivity
    have := mul_lt_mul_of_pos_left (show ‖qbar - p‖ ^ 2 + Var < ‖qbar - p‖ ^ 2 +
      2 * ε * inner ℝ d (qbar - p) + ε ^ 2 * D + (Var - (2 * ε * M + ε ^ 2 * D)) by linarith) hαj
    linarith

/-- **The proposition on squared distance**: a group with two different peaks can harm j at one
step exactly when j's peak lies outside the convex hull of the members' peaks. -/
theorem squared {S : Finset V} {m₁ m₂ : V} (h₁ : m₁ ∈ S) (h₂ : m₂ ∈ S) (q : V → E)
    (hq : q m₁ ≠ q m₂) (α β : V → ℝ) (hα : ∀ m ∈ S, 0 < α m) {αj : ℝ} (βj : ℝ) (hαj : 0 < αj)
    (p : E) : CanHarm S q α β αj βj p ↔ p ∉ convexHull ℝ (q '' (S : Set V)) :=
  ⟨fun h hp => no_harm_of_mem ⟨m₁, h₁⟩ q α β hα βj hαj.le hp h,
    harm_of_not_mem h₁ h₂ q hq α β hα βj hαj⟩

end CoreSquared
