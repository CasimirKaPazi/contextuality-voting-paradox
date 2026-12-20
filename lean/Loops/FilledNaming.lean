/-
  A naming without jumps has a lottery at rest, and so has a naming whose jumps are filled: *Loops of Relations*
  (`notes/loops/loops-of-relations.md`), Section 5b, Proposition 12 (c); (a) and (b) are in `NamedMember.lean`. From
  Brouwer's theorem for the simplex (`Alignment/SimplexCover.lean`).

  Q is a compact convex set in a normed space, F_q(μ) is continuous in q and μ together and gives lotteries.

  * `continuous_naming`: a naming ν continuous in μ has a lottery μ with F_{ν(μ)}(μ) = μ.
  * `filled_naming`: if N gives every lottery a non-empty convex subset of Q and has a closed graph, some lottery μ
    is at rest under a member of N(μ). It is not needed that F_q(μ) respects mixtures in q, as it would be for
    applying Kakutani's theorem to the lotteries F_q(μ): N is approached by continuous namings (`approach`), each
    with a lottery at rest, and a limit of these is at rest under a member that N names (`upper`).
  * `kakutani`: Kakutani's theorem for the simplex, the case F_q(μ) = q.
-/
module

public import Mathlib
public import Alignment.SimplexCover

@[expose] public section

open Finset Filter Topology SimplexCover

namespace FilledNaming

variable {C E : Type*} [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E}
  {F : E → (C → ℝ) → C → ℝ} {N : (C → ℝ) → Set E}

omit [NormedSpace ℝ E] in
/-- **Proposition 12 (c), first part.** -/
theorem continuous_naming [Nonempty C] (hF : ContinuousOn (fun z : E × (C → ℝ) => F z.1 z.2) (Q ×ˢ {x | Lot x}))
    (hFl : ∀ q ∈ Q, ∀ x, Lot x → Lot (F q x)) {ν : (C → ℝ) → E} (hν : ContinuousOn ν {x | Lot x})
    (hνQ : ∀ x, Lot x → ν x ∈ Q) : ∃ x, Lot x ∧ F (ν x) x = x :=
  brouwer (f := fun x => F (ν x) x) (hF.comp (hν.prodMk continuousOn_id) fun x hx => ⟨hνQ x hx, hx⟩)
    fun x hx => hFl _ (hνQ x hx) x hx

/-- A continuous naming whose value at x is a mixture of values that N allows within ε of x. -/
lemma approach (h0 : ∀ x, Lot x → (N x).Nonempty) {ε : ℝ} (hε : 0 < ε) : ∃ ν : (C → ℝ) → E,
    ContinuousOn ν {x | Lot x} ∧ ∀ x, Lot x → ∀ K : Set E, Convex ℝ K →
      (∀ y, Lot y → dist x y < ε → N y ⊆ K) → ν x ∈ K := by
  classical
  obtain ⟨t, ht, hfin, hcov⟩ := (lot_compact (C := C)).finite_cover_balls hε
  let s := hfin.toFinset
  have hs : ∀ y ∈ s, Lot y := fun y hy => ht (hfin.mem_toFinset.1 hy)
  let q : (C → ℝ) → E := fun y => if h : Lot y then (h0 y h).choose else 0
  have hq : ∀ y, Lot y → q y ∈ N y := fun y h => by
    simp only [q, dite_eq_left h]; exact (h0 y h).choose_spec
  let w : (C → ℝ) → (C → ℝ) → ℝ := fun x y => max 0 (ε - dist x y)
  have hw : ∀ y, Continuous fun x => w x y := fun y => by fun_prop
  have hpos : ∀ x, Lot x → 0 < ∑ y ∈ s, w x y := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
    have h1 : 0 < w x y := lt_max_of_lt_right (by linarith [Metric.mem_ball.1 hxy])
    exact h1.trans_le (single_le_sum (f := w x) (fun _ _ => le_max_left _ _) (hfin.mem_toFinset.2 hy))
  refine ⟨fun x => s.centerMass (w x) q, ?_, fun x hx K hK h => ?_⟩
  · unfold Finset.centerMass
    exact ((continuous_finsetSum _ fun y _ => hw y).continuousOn.inv₀ fun x hx => (hpos x hx).ne').smul
      (continuous_finsetSum _ fun y _ => (hw y).smul continuous_const).continuousOn
  · show s.centerMass (w x) q ∈ K
    rw [← Finset.centerMass_filter_ne_zero]
    refine hK.centerMass_mem (fun _ _ => le_max_left _ _) ?_ fun y hy => ?_
    · rw [sum_filter_ne_zero]; exact hpos x hx
    · obtain ⟨hy, hne⟩ := mem_filter.1 hy
      refine h y (hs y hy) ?_ (hq y (hs y hy))
      by_contra hge
      exact hne (max_eq_left (by linarith [not_lt.1 hge]))

omit [NormedSpace ℝ E] in
/-- With a closed graph, the values near x stay near N(x). -/
lemma upper (hQ : IsCompact Q) (hNQ : ∀ x, Lot x → N x ⊆ Q)
    (hg : IsClosed {z : (C → ℝ) × E | Lot z.1 ∧ z.2 ∈ N z.1}) {x : C → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ y, Lot y → dist x y < η → N y ⊆ Metric.thickening δ (N x) := by
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have h1 : ∀ k : ℕ, ∃ y q, Lot y ∧ dist x y < 1 / ((k : ℝ) + 1) ∧ q ∈ N y ∧ q ∉ Metric.thickening δ (N x) :=
    fun k => by
      obtain ⟨y, hy, hd, hn⟩ := hcon _ (hk k)
      obtain ⟨q, hq, hq'⟩ := Set.not_subset.1 hn
      exact ⟨y, q, hy, hd, hq, hq'⟩
  choose y q hy hd hq hq' using h1
  obtain ⟨q₀, -, φ, hφ, hlim⟩ := hQ.tendsto_subseq fun k => hNQ _ (hy k) (hq k)
  have hy0 : Tendsto y atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_comm]; exact (hd k).le
  have h2 : (x, q₀) ∈ {z : (C → ℝ) × E | Lot z.1 ∧ z.2 ∈ N z.1} :=
    hg.mem_of_tendsto ((hy0.comp hφ.tendsto_atTop).prodMk_nhds hlim)
      (Eventually.of_forall fun k => ⟨hy _, hq _⟩)
  have h3 : ∀ᶠ k in atTop, q (φ k) ∈ Metric.thickening δ (N x) :=
    hlim.eventually (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ _ h2.2))
  obtain ⟨k, hk'⟩ := h3.exists
  exact hq' _ hk'

/-- **Proposition 12 (c), second part**: a naming whose jumps are filled has a lottery at rest. -/
theorem filled_naming [Nonempty C] (hQ : IsCompact Q) (hQc : Convex ℝ Q)
    (hF : ContinuousOn (fun z : E × (C → ℝ) => F z.1 z.2) (Q ×ˢ {x | Lot x}))
    (hFl : ∀ q ∈ Q, ∀ x, Lot x → Lot (F q x)) (h0 : ∀ x, Lot x → (N x).Nonempty) (hNQ : ∀ x, Lot x → N x ⊆ Q)
    (hNc : ∀ x, Lot x → Convex ℝ (N x)) (hg : IsClosed {z : (C → ℝ) × E | Lot z.1 ∧ z.2 ∈ N z.1}) :
    ∃ x, Lot x ∧ ∃ q ∈ N x, F q x = x := by
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose ν hν hmix using fun k : ℕ => approach (N := N) h0 (hk k)
  have hνQ : ∀ k x, Lot x → ν k x ∈ Q := fun k x hx => hmix k x hx Q hQc fun y hy _ => hNQ y hy
  choose X hX hfix using fun k : ℕ => continuous_naming hF hFl (hν k) (hνQ k)
  obtain ⟨⟨q, x⟩, hqx, φ, hφ, hlim⟩ := (hQ.prod (lot_compact (C := C))).tendsto_subseq
    (x := fun k => (ν k (X k), X k)) fun k => ⟨hνQ k _ (hX k), hX k⟩
  have hx : Lot x := hqx.2
  have hq1 : Tendsto (fun k => ν (φ k) (X (φ k))) atTop (𝓝 q) := (continuous_fst.tendsto _).comp hlim
  have hx1 : Tendsto (fun k => X (φ k)) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hlim
  refine ⟨x, hx, q, ?_, ?_⟩
  · -- q is in every thickening of N(x), and N(x) is closed
    have hcl : IsClosed (N x) := by
      have : N x = (fun q => (x, q)) ⁻¹' {z : (C → ℝ) × E | Lot z.1 ∧ z.2 ∈ N z.1} := by
        ext q; simp [hx]
      rw [this]
      exact hg.preimage (by fun_prop)
    rw [← hcl.closure_eq, Metric.closure_eq_iInter_cthickening]
    refine Set.mem_iInter₂.2 fun δ hδ => ?_
    obtain ⟨η, hη, hnear⟩ := upper hQ hNQ hg (x := x) hδ
    refine Metric.isClosed_cthickening.mem_of_tendsto hq1 ?_
    have h1 : Tendsto (fun k => dist x (X (φ k)) + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
      have h2 := (tendsto_const_nhds (x := x)).dist hx1
      have h3 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hφ.tendsto_atTop
      simpa using h2.add h3
    filter_upwards [h1.eventually_lt_const hη] with k hk'
    refine Metric.thickening_subset_cthickening _ _ (hmix _ _ (hX _) _ ((hNc x hx).thickening δ) fun y hy hd => ?_)
    exact hnear y hy ((dist_triangle _ (X (φ k)) _).trans_lt (by linarith))
  · have h1 : Tendsto (fun k => F (ν (φ k) (X (φ k))) (X (φ k))) atTop (𝓝 (F q x)) :=
      (hF (q, x) hqx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim,
        Eventually.of_forall fun k => ⟨hνQ _ _ (hX _), hX _⟩⟩)
    simp only [hfix] at h1
    exact tendsto_nhds_unique h1 hx1

/-- **Kakutani's theorem for the simplex.** -/
theorem kakutani [Nonempty C] {N : (C → ℝ) → Set (C → ℝ)} (h0 : ∀ x, Lot x → (N x).Nonempty)
    (hNl : ∀ x, Lot x → ∀ y ∈ N x, Lot y) (hNc : ∀ x, Lot x → Convex ℝ (N x))
    (hg : IsClosed {z : (C → ℝ) × (C → ℝ) | Lot z.1 ∧ z.2 ∈ N z.1}) : ∃ x, Lot x ∧ x ∈ N x := by
  have hF : ContinuousOn (fun z : (C → ℝ) × (C → ℝ) => (fun q _ => q : (C → ℝ) → (C → ℝ) → C → ℝ) z.1 z.2)
      ({x | Lot x} ×ˢ {x | Lot x}) := continuous_fst.continuousOn
  obtain ⟨x, hx, q, hq, e⟩ := filled_naming (Q := {x : C → ℝ | Lot x}) (N := N) (F := fun q _ => q)
    lot_compact lot_convex hF (fun q hq _ _ => hq) h0 hNl hNc hg
  have e' : q = x := e
  exact ⟨x, hx, e' ▸ hq⟩

end FilledNaming
