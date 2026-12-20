/-
  The distance to the maximal lotteries: *The Leader Rule with Memory as Fictitious Play*
  (`notes/alignment/leader-rule-fictitious-play.md`, Section 3, the closing clauses of Propositions 6 and 7).

  The propositions bound the margins of the candidates against the lottery of past leaders by a constant over
  √t. For the distance of that lottery from the set of maximal lotteries the note cites Hoffman's bound
  for systems of linear inequalities. Here the case that is needed is proved.

  * `extreme_finite`: a set given by finitely many linear inequalities has finitely many extreme points, since
    an extreme point is determined by the inequalities that are equalities there.
  * `near_face`: in a compact set of this kind let a linear function s be non-negative, and zero somewhere.
    Every point x is a point with s = 0 moved by at most K s(x) times a difference of two points of the
    set. Write x as a mixture of extreme points: those with s > 0 have together at most the weight s(x)
    over the least positive value.
  * `hoffman`: if every candidate's margin against a lottery is at most e, a maximal lottery lies within K e
    of it, with K depending on the margins only.
  * `components_distance`, `three_distance`: so the frequencies of the leaders are within a constant over √t
    of a maximal lottery, under the conditions of Propositions 7 and 6.
-/
module

public import Mathlib
public import Alignment.LeaderLayers
public import Symmetry.MaximalLotteries

@[expose] public section

open Finset ClonesMaximal

namespace DistanceToMaximal

/-! ### Extreme points -/

section Polytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {I : Type*} [Finite I]

/-- The points that satisfy finitely many linear inequalities. -/
def Poly (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E := {x | ∀ i, a i x ≤ b i}

omit [Finite I] in
lemma poly_convex (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Convex ℝ (Poly a b) := by
  intro x hx y hy s t hs ht hst i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx i) hs
  have h2 := mul_le_mul_of_nonneg_left (hy i) ht
  have : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
  linarith

/-- **Two extreme points with the same equalities are equal.** -/
lemma extreme_eq {a : I → E →ₗ[ℝ] ℝ} {b : I → ℝ} {x y : E} (hx : x ∈ (Poly a b).extremePoints ℝ)
    (h : ∀ i, a i x = b i → a i y = b i) : x = y := by
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i, t * |a i (x - y)| ≤ b i - a i x := by
    have hi : ∀ i, ∃ t : ℝ, 0 < t ∧ ∀ r, 0 < r → r ≤ t → r * |a i (x - y)| ≤ b i - a i x := by
      intro i
      rcases (hx.1 i).eq_or_lt with e | hlt
      · refine ⟨1, one_pos, fun r _ _ => ?_⟩
        rw [map_sub, e, h i e, sub_self, abs_zero, mul_zero]
      · have hp : 0 < |a i (x - y)| + 1 := by positivity
        refine ⟨(b i - a i x) / (|a i (x - y)| + 1), div_pos (by linarith) hp, fun r hr hrt => ?_⟩
        rw [le_div_iff₀ hp] at hrt
        nlinarith [abs_nonneg (a i (x - y))]
    choose t ht0 ht using hi
    have := Fintype.ofFinite I
    rcases isEmpty_or_nonempty I with hI | hI
    · exact ⟨1, one_pos, fun i => hI.elim i⟩
    · obtain ⟨j, -, hj⟩ := exists_min_image univ t univ_nonempty
      exact ⟨t j, ht0 j, fun i => ht i _ (ht0 j) (hj i (mem_univ i))⟩
  have hmem : ∀ s : ℝ, |s| = t → x + s • (x - y) ∈ Poly a b := fun s hs i => by
    have h1 : s * a i (x - y) ≤ t * |a i (x - y)| := by
      rw [← hs, ← abs_mul]; exact le_abs_self _
    rw [map_add, map_smul, smul_eq_mul]
    linarith [ht i]
  have hseg : x ∈ openSegment ℝ (x + t • (x - y)) (x + (-t) • (x - y)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h2 := hx.2 (hmem t (abs_of_pos ht0)) (hmem (-t) (by rw [abs_neg, abs_of_pos ht0])) hseg
  have h3 : t • (x - y) = 0 := by simpa using h2
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left ht0.ne')

/-- **Finitely many extreme points.** -/
theorem extreme_finite (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : ((Poly a b).extremePoints ℝ).Finite := by
  refine Set.Finite.of_finite_image (f := fun x => {i | a i x = b i}) (Set.toFinite _) ?_
  intro x hx y _ hxy
  exact extreme_eq hx fun i hi => by
    have h1 : {i | a i x = b i} = {i | a i y = b i} := hxy
    have h2 : i ∈ {i | a i x = b i} := hi
    rw [h1] at h2
    exact h2

end Polytope

/-- **Near a face.** -/
theorem near_face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*} [Finite I]
    {a : I → E →ₗ[ℝ] ℝ} {b : I → ℝ} (hc : IsCompact (Poly a b)) (s : E →ₗ[ℝ] ℝ)
    (hs : ∀ x ∈ Poly a b, 0 ≤ s x) {p : E} (hp : p ∈ Poly a b) (hp0 : s p = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Poly a b, ∃ y ∈ Poly a b, s y = 0 ∧ ∃ u ∈ Poly a b, ∃ θ : ℝ,
      0 ≤ θ ∧ θ ≤ K * s x ∧ x - y = θ • (u - p) := by
  classical
  have hconv := poly_convex a b
  have hfin := extreme_finite a b
  have hhull : convexHull ℝ ((Poly a b).extremePoints ℝ) = Poly a b := by
    exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq.symm.trans
      (closure_convexHull_extremePoints hc hconv)
  -- the least positive value of s at an extreme point
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ v ∈ (Poly a b).extremePoints ℝ, 0 < s v → m ≤ s v := by
    rcases (hfin.toFinset.filter fun v => 0 < s v).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun v hv hsv => ?_⟩
      have : v ∈ hfin.toFinset.filter fun v => 0 < s v := by simp [hv, hsv]
      rw [he] at this; simp at this
    · obtain ⟨v, hv, hmin⟩ := exists_min_image _ s hne
      exact ⟨s v, (mem_filter.1 hv).2, fun w hw hsw => hmin w (by simp [hw, hsw])⟩
  refine ⟨1 / m, by positivity, fun x hx => ?_⟩
  rw [← hhull] at hx
  obtain ⟨J, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hzP : ∀ j, z j ∈ Poly a b := fun j => (hz j).1
  let B := univ.filter fun j => 0 < s (z j)
  let θ := ∑ j ∈ B, w j
  have hθ0 : 0 ≤ θ := sum_nonneg fun j _ => hw0 j
  have hsx : s x = ∑ j, w j * s (z j) := by rw [← hsum, map_sum]; simp
  have hθ : θ ≤ 1 / m * s x := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm0, hsx, sum_mul]
    calc ∑ j ∈ B, w j * m ≤ ∑ j ∈ B, w j * s (z j) := sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hm _ (hz j) (mem_filter.1 hj).2) (hw0 j)
      _ ≤ ∑ j, w j * s (z j) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
          mul_nonneg (hw0 j) (hs _ (hzP j))
  -- the point with the bad extreme points replaced by p
  let z' : J → E := fun j => if 0 < s (z j) then p else z j
  have hz'P : ∀ j, z' j ∈ Poly a b := fun j => by
    dsimp only [z']; split_ifs; exacts [hp, hzP j]
  have hz's : ∀ j, s (z' j) = 0 := fun j => by
    dsimp only [z']; split_ifs with h
    · exact hp0
    · exact le_antisymm (not_lt.1 h) (hs _ (hzP j))
  have hdiff : x - ∑ j, w j • z' j = ∑ j ∈ B, w j • (z j - p) := by
    rw [← hsum, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [z']
    split_ifs <;> simp [smul_sub]
  refine ⟨∑ j, w j • z' j, hconv.sum_mem (fun j _ => hw0 j) hw1 fun j _ => hz'P j,
    by rw [map_sum]; simp [hz's], ?_⟩
  rw [hdiff]
  rcases hθ0.eq_or_lt with h0 | hpos
  · refine ⟨p, hp, 0, le_rfl, by rw [h0]; exact hθ, ?_⟩
    rw [zero_smul]
    refine sum_eq_zero fun j hj => ?_
    rw [(sum_eq_zero_iff_of_nonneg fun j _ => hw0 j).1 h0.symm j hj, zero_smul]
  · refine ⟨∑ j ∈ B, (w j / θ) • z j, hconv.sum_mem (fun j _ => div_nonneg (hw0 j) hθ0)
      (by rw [← sum_div, div_self hpos.ne']) fun j _ => hzP j, θ, hθ0, hθ, ?_⟩
    rw [smul_sub, smul_sum]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [smul_smul, mul_div_cancel₀ _ hpos.ne']

/-! ### The maximal lotteries -/

section Lotteries

variable {C : Type*} [Fintype C]

/-- The inequalities for a lottery p and a number e between 0 and 1: p is a lottery and no margin against it is
larger than e. -/
noncomputable def ineqA (G : C → C → ℝ) : C ⊕ C ⊕ Fin 4 → ((C → ℝ) × ℝ) →ₗ[ℝ] ℝ
  | .inl x => -(LinearMap.proj x ∘ₗ LinearMap.fst ℝ (C → ℝ) ℝ)
  | .inr (.inl b) => -(∑ a, G a b • (LinearMap.proj a ∘ₗ LinearMap.fst ℝ (C → ℝ) ℝ)) -
      LinearMap.snd ℝ (C → ℝ) ℝ
  | .inr (.inr k) => ![∑ a, LinearMap.proj a ∘ₗ LinearMap.fst ℝ (C → ℝ) ℝ,
      -∑ a, LinearMap.proj a ∘ₗ LinearMap.fst ℝ (C → ℝ) ℝ, LinearMap.snd ℝ (C → ℝ) ℝ,
      -LinearMap.snd ℝ (C → ℝ) ℝ] k

def ineqB : C ⊕ C ⊕ Fin 4 → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr k) => ![1, -1, 1, 0] k

lemma mem_ineq (G : C → C → ℝ) (p : C → ℝ) (e : ℝ) : (p, e) ∈ Poly (ineqA G) ineqB ↔
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ (∀ b, -e ≤ ∑ a, p a * G a b) ∧ 0 ≤ e ∧ e ≤ 1 := by
  have h2 : ∀ b, (ineqA G (.inr (.inl b)) (p, e) ≤ 0) ↔ -e ≤ ∑ a, p a * G a b := fun b => by
    have : ineqA G (.inr (.inl b)) (p, e) = -(∑ a, p a * G a b) - e := by
      simp [ineqA, mul_comm]
    rw [this]; constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine ⟨fun x => ?_, ?_, fun b => (h2 b).1 (h (.inr (.inl b))), ?_, ?_⟩
    · have := h (.inl x); simpa [ineqA, ineqB] using this
    · have h0 := h (.inr (.inr 0))
      have h1 := h (.inr (.inr 1))
      simp [ineqA, ineqB] at h0 h1
      exact le_antisymm h0 h1
    · have := h (.inr (.inr 3)); simpa [ineqA, ineqB] using this
    · have := h (.inr (.inr 2)); simpa [ineqA, ineqB] using this
  · rintro ⟨h0, h1, h3, h4, h5⟩ (x | b | k)
    · simpa [ineqA, ineqB] using h0 x
    · exact (h2 b).2 (h3 b)
    · fin_cases k
      · simp [ineqA, ineqB, h1]
      · simp [ineqA, ineqB, h1]
      · simpa [ineqA, ineqB] using h5
      · simpa [ineqA, ineqB] using h4

lemma ineq_compact (G : C → C → ℝ) : IsCompact (Poly (ineqA G) ineqB) := by
  refine (isCompact_Icc (a := ((0 : C → ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · have : Poly (ineqA G) ineqB = ⋂ i, {x | ineqA G i x ≤ ineqB i} := by ext; simp [Poly]
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_le (LinearMap.continuous_of_finiteDimensional _) continuous_const
  · rintro ⟨p, e⟩ h
    obtain ⟨h0, h1, -, h4, h5⟩ := (mem_ineq G p e).1 h
    exact ⟨⟨h0, h4⟩, ⟨fun x => (single_le_sum (fun y _ => h0 y) (mem_univ x)).trans_eq h1, h5⟩⟩

/-- **The distance to the maximal lotteries.** If no candidate has a margin larger than e against a lottery, a
maximal lottery lies within K e of it. (`G a b` is the margin of a over b.) -/
theorem hoffman (G : C → C → ℝ) {p₀ : C → ℝ} (hp₀ : IsMaxL G p₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : C → ℝ) (e : ℝ), (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (∀ b, -e ≤ ∑ a, p a * G a b) → 0 ≤ e → ∃ π, IsMaxL G π ∧ ∀ x, |p x - π x| ≤ K * e := by
  have unit : ∀ p : C → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → ∀ x, p x ≤ 1 := fun p h0 h1 x =>
    (single_le_sum (fun y _ => h0 y) (mem_univ x)).trans_eq h1
  have diff : ∀ p r : C → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → (∀ x, 0 ≤ r x) → ∑ x, r x = 1 →
      ∀ x, |p x - r x| ≤ 1 := fun p r h0 h1 h2 h3 x => abs_le.2
    ⟨by linarith [h0 x, unit r h2 h3 x], by linarith [h2 x, unit p h0 h1 x]⟩
  have hp₀' : (p₀, (0 : ℝ)) ∈ Poly (ineqA G) ineqB := (mem_ineq G p₀ 0).2
    ⟨hp₀.1, hp₀.2.1, fun b => by rw [neg_zero]; exact hp₀.2.2 b, le_rfl, zero_le_one⟩
  obtain ⟨K, hK0, hK⟩ := near_face (ineq_compact G) (LinearMap.snd ℝ (C → ℝ) ℝ)
    (fun x hx => ((mem_ineq G x.1 x.2).1 hx).2.2.2.1) hp₀' rfl
  refine ⟨K + 1, by linarith, fun p e h0 h1 h2 he => ?_⟩
  rcases le_or_gt e 1 with he1 | he1
  · obtain ⟨⟨π, e'⟩, hy, hy0, ⟨u, d⟩, hu, θ, hθ0, hθ, hdiff⟩ :=
      hK (p, e) ((mem_ineq G p e).2 ⟨h0, h1, h2, he, he1⟩)
    obtain rfl : e' = 0 := hy0
    obtain ⟨y0, y1, y2, -, -⟩ := (mem_ineq G π 0).1 hy
    obtain ⟨u0, u1, -, -, -⟩ := (mem_ineq G u d).1 hu
    refine ⟨π, ⟨y0, y1, fun b => by have := y2 b; rwa [neg_zero] at this⟩, fun x => ?_⟩
    have hx : p x - π x = θ * (u x - p₀ x) := congrFun (congrArg Prod.fst hdiff) x
    rw [hx, abs_mul, abs_of_nonneg hθ0]
    have h3 := diff u p₀ u0 u1 hp₀.1 hp₀.2.1 x
    have hθ' : θ ≤ K * e := hθ
    nlinarith
  · refine ⟨p₀, hp₀, fun x => (diff p p₀ h0 h1 hp₀.1 hp₀.2.1 x).trans ?_⟩
    nlinarith

end Lotteries

/-! ### The frequencies of the leaders -/

section Leaders

open LeaderFictitious LeaderLayers

variable {C : Type*} [Fintype C] [DecidableEq C] {W : Walk C}

/-- From a bound on the margins to a bound on the distance. -/
lemma distance_of_rate (hs : W.Skew) {K' : ℝ}
    (hK' : ∀ t : ℕ, 1 ≤ t → ∀ x, ∑ y, freq W t y * W.m x y ≤ K' / Real.sqrt t) :
    ∃ K, ∀ t : ℕ, 1 ≤ t → ∃ π, IsMaxL W.m π ∧ ∀ y, |freq W t y - π y| ≤ K / Real.sqrt t := by
  have : Nonempty C := ⟨W.L 0⟩
  obtain ⟨p₀, hp₀⟩ := MaximalLotteries.exists_maxL (G := W.m) hs
  obtain ⟨K, hK0, hK⟩ := hoffman W.m hp₀
  refine ⟨K * |K'|, fun t ht => ?_⟩
  obtain ⟨h0, h1⟩ := freq_lot (W := W) t ht
  have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  obtain ⟨π, hπ, hd⟩ := hK (freq W t) (|K'| / Real.sqrt t) h0 h1 (fun b => by
    have h2 := (hK' t ht b).trans (div_le_div_of_nonneg_right (le_abs_self K') hsq)
    have e : ∑ a, freq W t a * W.m a b = -∑ a, freq W t a * W.m b a := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by rw [hs a b]; ring
    rw [e]; linarith) (div_nonneg (abs_nonneg _) hsq)
  exact ⟨π, hπ, fun y => by rw [mul_div_assoc]; exact hd y⟩

/-- **The closing clause of Proposition 7, for the frequencies**: they are within a constant over √t of a
maximal lottery. -/
theorem components_distance (hs : W.Skew) (ht : W.Top) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ)
    (hnz : ∀ x y, x ≠ y → W.m x y ≠ 0) (hcomp : ∀ x, (comp W x).card ≤ 3) :
    ∃ K, ∀ t : ℕ, 1 ≤ t → ∃ π, IsMaxL W.m π ∧ ∀ y, |freq W t y - π y| ≤ K / Real.sqrt t := by
  obtain ⟨K', hK'⟩ := small_components_rate hs ht hμ hnz hcomp
  exact distance_of_rate hs hK'

end Leaders

/-- **The closing clause of Proposition 6, for the frequencies**, three candidates in a cycle. -/
theorem three_distance {W : LeaderFictitious.Walk (Fin 3)} (hs : W.Skew) (ht : W.Top)
    (hc : LeaderThree.Cycle W) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) :
    ∃ K, ∀ t : ℕ, 1 ≤ t → ∃ π, IsMaxL W.m π ∧
      ∀ y, |LeaderLayers.freq W t y - π y| ≤ K / Real.sqrt t := by
  obtain ⟨K', hK'⟩ := LeaderLayers.three_rate hs ht hc hμ
  exact distance_of_rate hs hK'

end DistanceToMaximal
