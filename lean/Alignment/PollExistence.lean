/-
  A poll that confirms itself exists: *The Leader Rule with Memory as Fictitious Play*
  (`notes/alignment/leader-rule-fictitious-play.md`), Section 5, Proposition 5, from Brouwer's theorem for the simplex
  (`SimplexCover.lean`).

  Ballots B, finitely many; a poll p is a lottery over them; a voter of type i expects v_i(b, p) from ballot b.

  * `with_division`: for finitely many types with weights w_i and v_i continuous in the poll there are a poll p and
    lotteries σ_i over ballots best for i at p, with p = Σ w_i σ_i. The note takes Kakutani's theorem. Here each type
    first spreads over the ballots within ε of its best in proportion to how far they are within, which is continuous
    in the poll, and then ε goes to 0.
  * `without_division`: for types drawn from any probability space, if at every poll the types indifferent between two
    given ballots have chance zero, there is a poll at which the share of every ballot is the chance of the types for
    which it is best.

  Not here: that the beliefs of the Dirichlet model depend continuously on the poll.
-/
module

public import Mathlib
public import Alignment.SimplexCover

@[expose] public section

open Finset Filter Topology MeasureTheory SimplexCover

namespace PollExistence

variable {B : Type*} [Fintype B]

section Division

variable [Nonempty B] {I : Type*}

/-- The value of the best ballot for i. -/
noncomputable def top (v : I → B → (B → ℝ) → ℝ) (i : I) (p : B → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun b => v i b p

/-- How far the ballot b is within ε of the best. -/
noncomputable def slack (v : I → B → (B → ℝ) → ℝ) (ε : ℝ) (i : I) (b : B) (p : B → ℝ) : ℝ :=
  max 0 (v i b p - top v i p + ε)

/-- The reply spread over the ballots within ε of the best. -/
noncomputable def reply (v : I → B → (B → ℝ) → ℝ) (ε : ℝ) (i : I) (p : B → ℝ) (b : B) : ℝ :=
  slack v ε i b p / ∑ c, slack v ε i c p

lemma slack_sum_pos (v : I → B → (B → ℝ) → ℝ) {ε : ℝ} (hε : 0 < ε) (i : I) (p : B → ℝ) :
    0 < ∑ c, slack v ε i c p := by
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty fun b => v i b p
  have h1 : ε ≤ slack v ε i b p := by
    refine le_max_of_le_right ?_
    have : top v i p = v i b p := hb
    rw [this]; linarith
  exact (hε.trans_le h1).trans_le
    (single_le_sum (f := fun c => slack v ε i c p) (fun _ _ => le_max_left _ _) (mem_univ b))

lemma reply_lot (v : I → B → (B → ℝ) → ℝ) {ε : ℝ} (hε : 0 < ε) (i : I) (p : B → ℝ) : Lot (reply v ε i p) := by
  have h := slack_sum_pos v hε i p
  refine ⟨fun b => div_nonneg (le_max_left _ _) h.le, ?_⟩
  unfold reply
  rw [← sum_div, div_self h.ne']

lemma reply_cont {v : I → B → (B → ℝ) → ℝ} (hv : ∀ i b, ContinuousOn (v i b) {x | Lot x}) {ε : ℝ} (hε : 0 < ε)
    (i : I) (b : B) : ContinuousOn (fun p => reply v ε i p b) {x | Lot x} := by
  have h1 : ContinuousOn (top v i) {x | Lot x} := by
    unfold top
    exact ContinuousOn.finset_sup'_apply _ fun b _ => hv i b
  have h2 : ∀ c, ContinuousOn (slack v ε i c) {x | Lot x} := fun c =>
    (continuous_const.max continuous_id).comp_continuousOn (((hv i c).sub h1).add continuousOn_const)
  exact (h2 b).div (continuousOn_finsetSum _ fun c _ => h2 c) fun p _ => (slack_sum_pos v hε i p).ne'

/-- A ballot that is used is within ε of every other. -/
lemma reply_near {v : I → B → (B → ℝ) → ℝ} {ε : ℝ} {i : I} {p : B → ℝ} {b : B} (h : reply v ε i p b ≠ 0) (c : B) :
    v i c p ≤ v i b p + ε := by
  have h1 : slack v ε i b p ≠ 0 := fun h0 => h (by unfold reply; rw [h0, zero_div])
  have h2 : 0 < v i b p - top v i p + ε := by
    by_contra h3
    exact h1 (max_eq_left (not_lt.1 h3))
  have h3 : v i c p ≤ top v i p := le_sup' (fun b => v i b p) (mem_univ c)
  linarith

/-- **Proposition 5, with division.** -/
theorem with_division [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {v : I → B → (B → ℝ) → ℝ}
    (hv : ∀ i b, ContinuousOn (v i b) {x | Lot x}) : ∃ (p : B → ℝ) (σ : I → B → ℝ), Lot p ∧ (∀ i, Lot (σ i)) ∧
      (∀ i b, σ i b ≠ 0 → ∀ c, v i c p ≤ v i b p) ∧ ∀ b, p b = ∑ i, w i * σ i b := by
  have mix : ∀ σ : I → B → ℝ, (∀ i, Lot (σ i)) → Lot fun b => ∑ i, w i * σ i b := fun σ hσ => by
    refine ⟨fun b => sum_nonneg fun i _ => mul_nonneg (hw i) ((hσ i).1 b), ?_⟩
    rw [sum_comm]
    simp only [← mul_sum, (hσ _).2, mul_one, hw1]
  -- a fixed point for every ε
  have fix : ∀ k : ℕ, ∃ p, Lot p ∧ (fun b => ∑ i, w i * reply v (1 / ((k : ℝ) + 1)) i p b) = p := fun k =>
    brouwer (continuousOn_pi.2 fun b => continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (reply_cont hv (by positivity) i b)) fun p _ =>
        mix _ fun i => reply_lot v (by positivity) i p
  choose P hP hfix using fix
  have hK : IsCompact (Set.pi Set.univ fun _ : I => {x : B → ℝ | Lot x}) := isCompact_univ_pi fun _ => lot_compact
  obtain ⟨σ, hσ, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k i => reply v (1 / ((k : ℝ) + 1)) i (P k))
    fun k i _ => reply_lot v (by positivity) i (P k)
  have hσ' : ∀ i, Lot (σ i) := fun i => hσ i (Set.mem_univ i)
  have hlim' : ∀ i b, Tendsto (fun k => reply v (1 / ((φ k : ℝ) + 1)) i (P (φ k)) b) atTop (𝓝 (σ i b)) :=
    fun i b => (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hlim) i)) b
  have hp := mix σ hσ'
  have hPlim : Tendsto (fun k => P (φ k)) atTop (𝓝[{x | Lot x}] fun b => ∑ i, w i * σ i b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun b => ?_, Eventually.of_forall fun k => hP _⟩
    have h1 : Tendsto (fun k => ∑ i, w i * reply v (1 / ((φ k : ℝ) + 1)) i (P (φ k)) b) atTop
        (𝓝 (∑ i, w i * σ i b)) := tendsto_finsetSum _ fun i _ => (hlim' i b).const_mul _
    exact h1.congr fun k => congrFun (hfix (φ k)) b
  refine ⟨_, σ, hp, hσ', fun i b hb c => ?_, fun b => rfl⟩
  have h0 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h1 := (hv i c _ hp).tendsto.comp hPlim
  have h2 := ((hv i b _ hp).tendsto.comp hPlim).add h0
  rw [add_zero] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [(hlim' i b).eventually_ne hb] with k hk
  exact reply_near hk c

end Division

section Spread

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]

/-- The types for which the ballot b is best at the poll p. -/
def best (v : T → B → (B → ℝ) → ℝ) (p : B → ℝ) (b : B) : Set T := {t | ∀ c, v t c p ≤ v t b p}

/-- **Proposition 5, without division.** -/
theorem without_division [Nonempty B] {v : T → B → (B → ℝ) → ℝ} (hm : ∀ b p, Lot p → Measurable fun t => v t b p)
    (hv : ∀ t b, ContinuousOn (v t b) {x | Lot x})
    (hu : ∀ p, Lot p → ∀ b c, b ≠ c → μ {t | v t b p = v t c p} = 0) :
    ∃ p, Lot p ∧ ∀ b, p b = μ.real (best v p b) := by
  classical
  have hms : ∀ p, Lot p → ∀ b, MeasurableSet (best v p b) := fun p hp b => by
    have : best v p b = ⋂ c, {t | v t c p ≤ v t b p} := by ext t; simp [best]
    rw [this]
    exact MeasurableSet.iInter fun c => measurableSet_le (hm c p hp) (hm b p hp)
  have lot : ∀ p, Lot p → Lot fun b => μ.real (best v p b) := fun p hp => by
    refine ⟨fun b => measureReal_nonneg, ?_⟩
    have h1 : (⋃ b, best v p b) = Set.univ := Set.eq_univ_of_forall fun t => by
      obtain ⟨b, -, hb⟩ := exists_max_image univ (fun b => v t b p) univ_nonempty
      exact Set.mem_iUnion.2 ⟨b, fun c => hb c (mem_univ c)⟩
    have h2 : Pairwise (Function.onFun (AEDisjoint μ) (best v p)) := fun b c hbc =>
      measure_mono_null (fun t ht => le_antisymm (ht.2 b) (ht.1 c)) (hu p hp b c hbc)
    have h3 := measure_iUnion₀ h2 fun b => (hms p hp b).nullMeasurableSet
    rw [h1, measure_univ, tsum_fintype] at h3
    unfold Measure.real
    rw [← ENNReal.toReal_sum fun b _ => measure_ne_top _ _, ← h3, ENNReal.toReal_one]
  have cont : ContinuousOn (fun p b => μ.real (best v p b)) {x | Lot x} := by
    refine continuousOn_pi.2 fun b p hp => ?_
    have e : ∀ q, Lot q → μ.real (best v q b) = ∫ t, (best v q b).indicator (fun _ => (1 : ℝ)) t ∂μ :=
      fun q hq => by rw [integral_indicator (hms q hq b)]; simp
    have h1 : ContinuousWithinAt (fun q => ∫ t, (best v q b).indicator (fun _ => (1 : ℝ)) t ∂μ) {x | Lot x} p := by
      refine continuousWithinAt_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact (measurable_const.indicator (hms q hq b)).aestronglyMeasurable
      · exact Eventually.of_forall fun q => ae_of_all _ fun t => by
          by_cases h : t ∈ best v q b <;> simp [h]
      · have h2 : ∀ᵐ t ∂μ, ∀ c, b ≠ c → v t b p ≠ v t c p := by
          refine ae_all_iff.2 fun c => ?_
          by_cases h : b = c
          · exact ae_of_all _ fun t h' => absurd h h'
          · have := hu p hp b c h
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with t ht _ using ht
        filter_upwards [h2] with t ht
        by_cases hb : t ∈ best v p b
        · -- b is strictly best at p, so it is near p
          have h3 : ∀ᶠ q in 𝓝[{x | Lot x}] p, ∀ c, v t c q ≤ v t b q := by
            refine eventually_all.2 fun c => ?_
            by_cases h : b = c
            · subst h; exact Eventually.of_forall fun _ => le_rfl
            · have hlt : v t c p < v t b p := lt_of_le_of_ne (hb c) (ht c h).symm
              exact ((hv t c p hp).eventually_lt (hv t b p hp) hlt).mono fun _ h => h.le
          refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ (by simp [hb])
          filter_upwards [h3] with q hq
          exact Set.indicator_of_mem (show t ∈ best v q b from hq) _
        · obtain ⟨c, hc⟩ : ∃ c, v t b p < v t c p := by
            simpa [best] using hb
          refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [hb])
          filter_upwards [(hv t b p hp).eventually_lt (hv t c p hp) hc] with q hq
          exact Set.indicator_of_notMem (fun h : ∀ c, v t c q ≤ v t b q => absurd (h c) (not_le.2 hq)) _
    exact h1.congr (fun q hq => e q hq) (e p hp)
  obtain ⟨p, hp, h⟩ := brouwer cont lot
  exact ⟨p, hp, fun b => (congrFun h b).symm⟩

end Spread

end PollExistence
