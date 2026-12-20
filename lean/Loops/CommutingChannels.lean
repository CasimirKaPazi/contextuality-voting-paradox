/-
  Channels that commute leave a lottery in place together: *Flat Squares: What a Product of Loops Keeps*
  (`notes/loops/flat-squares.md`, Section 4, Proposition 4 (a) to (c)).

  A channel on a finite set X is a matrix with non-negative entries whose rows add up to one; it moves the lottery
  p to p ᵥ* M.

  * `rest`: a linear map that takes a compact convex set into itself leaves a point of it in place, by the
    averages of the points p, Np, N²p, …
  * `common`: Proposition 4 (a), for any finite family of channels that commute in pairs; this is the theorem of
    Markov and Kakutani for lotteries on a finite set. `common_two` is the case of two loops.
  * `rest_perm`: Proposition 4 (b). A one-to-one map leaves exactly the lotteries in place that are constant along
    it, so a lottery left in place by several maps is constant on the orbits.
  * `none`: Proposition 4 (c). Two channels that send everything to one value each, and not to the same, leave no
    lottery in place together.

  Part (d) on noncontextual fractions is in `Loops/TorusFraction.lean`; part (e) in `Loops/CopiesFraction.lean`.
-/
module

public import Mathlib
public import Symmetry.MaximalLotteries

@[expose] public section

open Finset Filter Topology Matrix MaximalLotteries

namespace CommutingChannels

variable {X : Type*} [Fintype X]

/-- A linear map of a compact convex set into itself leaves a point in place. -/
theorem rest {K : Set (X → ℝ)} (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (N : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hN : ∀ p ∈ K, N p ∈ K) : ∃ p ∈ K, N p = p := by
  obtain ⟨p₀, h₀⟩ := hne
  let o : ℕ → X → ℝ := fun j => N^[j] p₀
  have ho : ∀ j, o j ∈ K := fun j => by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      change N^[j + 1] p₀ ∈ K
      rw [Function.iterate_succ_apply']; exact hN _ ih
  have hstep : ∀ j, N (o j) = o (j + 1) := fun j => (Function.iterate_succ_apply' N j p₀).symm
  let a : ℕ → X → ℝ := fun k => ∑ j ∈ range (k + 1), (1 / ((k : ℝ) + 1)) • o j
  have ha : ∀ k, a k ∈ K := fun k => hc.sum_mem (fun _ _ => by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp) fun j _ => ho j
  have hdiff : ∀ k, N (a k) - a k = (1 / ((k : ℝ) + 1)) • (o (k + 1) - o 0) := fun k => by
    change N (∑ j ∈ range (k + 1), _) - ∑ j ∈ range (k + 1), _ = _
    rw [map_sum, ← sum_sub_distrib, ← Finset.sum_range_sub, smul_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, hstep, smul_sub]
  obtain ⟨c, hcb⟩ := hK.isBounded.exists_norm_le
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hK.tendsto_subseq ha
  refine ⟨p, hp, ?_⟩
  have hzero : Tendsto (fun k => N (a k) - a k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ => 1 / ((k : ℝ) + 1) * (c + c)) (fun k => ?_) ?_
    · rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hcb _ (ho _)) (hcb _ (ho _)))) (by positivity)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (c + c)
  have hcont : Continuous N := N.continuous_of_finiteDimensional
  have h1 : Tendsto (fun k => N (a (φ k)) - a (φ k)) atTop (𝓝 (N p - p)) :=
    ((hcont.tendsto p).comp hlim).sub hlim
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 (hzero.comp hφ.tendsto_atTop))

/-- A channel: non-negative entries, and every row adds up to one. -/
def IsChannel (M : Matrix X X ℝ) : Prop := (∀ x y, 0 ≤ M x y) ∧ ∀ x, ∑ y, M x y = 1

lemma channel_simplex {M : Matrix X X ℝ} (hM : IsChannel M) {p : X → ℝ} (hp : p ∈ simplex X) :
    p ᵥ* M ∈ simplex X := by
  refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hM.1 x y), ?_⟩
  change ∑ y, ∑ x, p x * M x y = 1
  rw [sum_comm]
  simp only [← mul_sum, hM.2, mul_one]
  exact hp.2

/-- **Proposition 4 (a)** for a finite family of channels that commute in pairs. -/
theorem common [Nonempty X] {ι : Type*} (M : ι → Matrix X X ℝ) (hM : ∀ i, IsChannel (M i))
    (hcomm : ∀ i j, M i * M j = M j * M i) (s : Finset ι) :
    ∃ p ∈ simplex X, ∀ i ∈ s, p ᵥ* M i = p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Pi.single (Classical.arbitrary X) 1, ⟨fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩, by simp⟩
  | insert i s _ ih =>
    let K : Set (X → ℝ) := simplex X ∩ {p | ∀ j ∈ s, p ᵥ* M j = p}
    have hcl : IsClosed {p : X → ℝ | ∀ j ∈ s, p ᵥ* M j = p} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (Matrix.vecMulLinear (M j)).continuous_of_finiteDimensional continuous_id
    have hconv : Convex ℝ K := by
      refine (convex_simplex).inter fun p hp q hq a b _ _ _ j hj => ?_
      rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hp j hj, hq j hj]
    obtain ⟨p, ⟨hp, hps⟩, hfix⟩ := rest ((isCompact_simplex).inter_right hcl) hconv
      (let ⟨p, hp, h⟩ := ih; ⟨p, hp, h⟩) (Matrix.vecMulLinear (M i)) fun p hp =>
        ⟨channel_simplex (hM i) hp.1, fun j hj => by
          change (p ᵥ* M i) ᵥ* M j = p ᵥ* M i
          rw [Matrix.vecMul_vecMul, hcomm, ← Matrix.vecMul_vecMul, hp.2 j hj]⟩
    refine ⟨p, hp, fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact hfix
    · exact hps j hj

/-- **Proposition 4 (a)**: two channels that commute leave a lottery in place together. -/
theorem common_two [Nonempty X] {M N : Matrix X X ℝ} (hM : IsChannel M) (hN : IsChannel N)
    (h : M * N = N * M) : ∃ p ∈ simplex X, p ᵥ* M = p ∧ p ᵥ* N = p := by
  obtain ⟨p, hp, hfix⟩ := common (fun b : Bool => if b then M else N)
    (by intro b; cases b <;> simpa) (by intro a b; cases a <;> cases b <;> simp [h]) univ
  exact ⟨p, hp, by simpa using hfix true (mem_univ _), by simpa using hfix false (mem_univ _)⟩

variable [DecidableEq X]

/-- The channel of a map. -/
def ofMap (m : X → X) : Matrix X X ℝ := fun x y => if y = m x then 1 else 0

lemma ofMap_channel (m : X → X) : IsChannel (ofMap m) :=
  ⟨fun x y => by unfold ofMap; split_ifs <;> norm_num, fun x => by simp [ofMap]⟩

/-- **Proposition 4 (b)**: a one-to-one map leaves exactly the lotteries in place that are constant along it. -/
theorem rest_perm (m : Equiv.Perm X) (p : X → ℝ) : p ᵥ* ofMap m = p ↔ ∀ x, p (m x) = p x := by
  have e : ∀ x, (p ᵥ* ofMap m) (m x) = p x := fun x => by
    change ∑ z, p z * (if m x = m z then (1 : ℝ) else 0) = p x
    simp [m.injective.eq_iff]
  constructor
  · intro h x; rw [← e x, h]
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := m.surjective y
    rw [e, h]

/-- **Proposition 4 (c)**: without flat squares there may be no common lottery. -/
theorem none {a b : X} (hab : a ≠ b) :
    ¬ ∃ p ∈ simplex X, p ᵥ* ofMap (fun _ => a) = p ∧ p ᵥ* ofMap (fun _ => b) = p := by
  rintro ⟨p, hp, h1, h2⟩
  have e : ∀ c y, (p ᵥ* ofMap fun _ => c) y = if y = c then 1 else 0 := fun c y => by
    change ∑ z, p z * (if y = c then (1 : ℝ) else 0) = _
    rw [← sum_mul, hp.2, one_mul]
  have := (congrFun h1 a).trans (congrFun h2 a).symm
  rw [e, e, ite_eq_left rfl, ite_eq_right hab] at this
  exact one_ne_zero this

end CommutingChannels
