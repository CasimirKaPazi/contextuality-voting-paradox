/-
  Proposition 7 of *Bounds from Criteria*
  (`notes/strategic-information/bounds.md`, Section 5), in the frame of
  `Certification.lean`: a graph G of comparisons, its edges e : E the pairs
  `x e`, `y e` whose majority comparison is in question, with margins
  `sgn (ρ t) (x e) (y e)`. The first part of the proposition, that the
  strategic ballot determines the voter's preference on every edge, is
  `Certification.same_pref`.

  * `adj_flip`: for two candidates a ≠ x there are two rankings that agree on
    the comparison of every pair other than {a, x} and disagree on that one:
    put x next to a, then exchange their positions.
  * `margins_indep_edges`: the margins of edges that are different pairs,
    together with the constant, are linearly independent as functions of the
    ranking.
  * `prop7_count`: a count that certifies G uses at least as many different
    columns as there are directions of the edges of G given by rankings.
  * `prop7_rank`: a count that certifies G has, with the size of the
    electorate, rank at least the number of edges plus one, and without it
    at least the number of edges (`prop7_rank'`).

  Not here: that the directions given by rankings are exactly the
  directions without a cycle, so that the count is a(G) (every direction
  without a cycle comes from a ranking, by ordering the candidates along
  it), and Corollary 8.
-/

module

public import Mathlib
public import LeaderRank

@[expose] public section

open Finset Matrix StrategicCount Certification Module

namespace Ladder

variable {m : ℕ}

/-! ### Exchanging two adjacent candidates -/

/-- Two rankings that differ only in the comparison of a and x. -/
lemma adj_flip {a x : Fin m} (hax : a ≠ x) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin m),
      (∀ u v, ¬ (u = a ∧ v = x) → ¬ (u = x ∧ v = a) → (σ₁ u < σ₁ v ↔ σ₂ u < σ₂ v)) ∧
      (σ₁ a < σ₁ x ↔ ¬ σ₂ a < σ₂ x) := by
  have hv : a.val ≠ x.val := fun h => hax (Fin.ext h)
  have ha := a.isLt
  have hx := x.isLt
  obtain ⟨q, hq⟩ : ∃ q : Fin m, q.val = a.val + 1 ∨ q.val + 1 = a.val := by
    by_cases h : a.val + 1 < m
    · exact ⟨⟨a.val + 1, h⟩, Or.inl rfl⟩
    · exact ⟨⟨a.val - 1, by omega⟩, Or.inr (by show a.val - 1 + 1 = a.val; omega)⟩
  have haq : a ≠ q := fun h => by subst h; omega
  let σ₁ : Equiv.Perm (Fin m) := Equiv.swap x q
  let σ₂ : Equiv.Perm (Fin m) := σ₁.trans (Equiv.swap a q)
  have h1a : σ₁ a = a := Equiv.swap_apply_of_ne_of_ne hax haq
  have h1x : σ₁ x = q := Equiv.swap_apply_left x q
  have h2a : σ₂ a = q := by
    show Equiv.swap a q (σ₁ a) = q
    rw [h1a, Equiv.swap_apply_left]
  have h2x : σ₂ x = a := by
    show Equiv.swap a q (σ₁ x) = a
    rw [h1x, Equiv.swap_apply_right]
  -- every candidate is a, or x, or keeps its position
  have cls : ∀ z, (z = a ∧ σ₁ z = a ∧ σ₂ z = q) ∨ (z = x ∧ σ₁ z = q ∧ σ₂ z = a) ∨
      (σ₂ z = σ₁ z ∧ σ₁ z ≠ a ∧ σ₁ z ≠ q) := by
    intro z
    by_cases hza : z = a
    · subst hza
      exact Or.inl ⟨rfl, h1a, h2a⟩
    by_cases hzx : z = x
    · subst hzx
      exact Or.inr (Or.inl ⟨rfl, h1x, h2x⟩)
    have hz1 : σ₁ z ≠ a := fun h => hza (σ₁.injective (h.trans h1a.symm))
    have hz2 : σ₁ z ≠ q := fun h => hzx (σ₁.injective (h.trans h1x.symm))
    exact Or.inr (Or.inr ⟨Equiv.swap_apply_of_ne_of_ne hz1 hz2, hz1, hz2⟩)
  have hqv : q.val ≠ a.val := fun h => haq (Fin.ext h).symm
  refine ⟨σ₁, σ₂, fun u v hn1 hn2 => ?_, ?_⟩
  · rcases cls u with ⟨hu, hu1, hu2⟩ | ⟨hu, hu1, hu2⟩ | ⟨hu2, hu1, hu3⟩ <;>
      rcases cls v with ⟨hv', hv1, hv2⟩ | ⟨hv', hv1, hv2⟩ | ⟨hv2, hv1, hv3⟩
    -- u = a
    · rw [hu1, hv1, hu2, hv2]
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact absurd ⟨hu, hv'⟩ hn1
    · rw [hu1, hu2, hv2]
      rw [Fin.lt_def, Fin.lt_def]
      have : (σ₁ v).val ≠ a.val := fun h => hv1 (Fin.ext h)
      have : (σ₁ v).val ≠ q.val := fun h => hv3 (Fin.ext h)
      omega
    -- u = x
    · exact absurd ⟨hu, hv'⟩ hn2
    · rw [hu1, hv1, hu2, hv2]
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · rw [hu1, hu2, hv2]
      rw [Fin.lt_def, Fin.lt_def]
      have : (σ₁ v).val ≠ a.val := fun h => hv1 (Fin.ext h)
      have : (σ₁ v).val ≠ q.val := fun h => hv3 (Fin.ext h)
      omega
    -- u keeps its position
    · rw [hv1, hv2, hu2]
      rw [Fin.lt_def, Fin.lt_def]
      have : (σ₁ u).val ≠ a.val := fun h => hu1 (Fin.ext h)
      have : (σ₁ u).val ≠ q.val := fun h => hu3 (Fin.ext h)
      omega
    · rw [hv1, hv2, hu2]
      rw [Fin.lt_def, Fin.lt_def]
      have : (σ₁ u).val ≠ a.val := fun h => hu1 (Fin.ext h)
      have : (σ₁ u).val ≠ q.val := fun h => hu3 (Fin.ext h)
      omega
    · rw [hu2, hv2]
  · rw [h1a, h1x, h2a, h2x, Fin.lt_def, Fin.lt_def]
    omega

lemma sgn_eq_of_iff {σ₁ σ₂ : Equiv.Perm (Fin m)} {u v : Fin m}
    (h : σ₁ u < σ₁ v ↔ σ₂ u < σ₂ v) : sgn σ₁ u v = sgn σ₂ u v := by
  simp only [sgn, h]

lemma sgn_ne_of_flip {σ₁ σ₂ : Equiv.Perm (Fin m)} {u v : Fin m}
    (h : σ₁ u < σ₁ v ↔ ¬ σ₂ u < σ₂ v) : sgn σ₁ u v ≠ sgn σ₂ u v := by
  unfold sgn
  by_cases h' : σ₁ u < σ₁ v
  · have h2 : ¬ σ₂ u < σ₂ v := h.mp h'
    simp [h', h2]
  · have h2 : σ₂ u < σ₂ v := by
      by_contra hc
      exact h' (h.mpr hc)
    simp [h', h2]

/-! ### Independence of the margins of the edges -/

variable {E : Type*} [Fintype E] (x y : E → Fin m)

/-- Different edges are different pairs. -/
def Distinct : Prop :=
  ∀ e e', e ≠ e' → ¬ (x e' = x e ∧ y e' = y e) ∧ ¬ (x e' = y e ∧ y e' = x e)

/-- **Independence.** The margins of the edges and the constant are linearly
    independent as functions of the ranking. -/
lemma margins_indep_edges (hxy : ∀ e, x e ≠ y e) (hd : Distinct x y) (g : Option E → ℚ)
    (h : ∀ σ : Equiv.Perm (Fin m), g none + ∑ e, g (some e) * (sgn σ (x e) (y e) : ℚ) = 0) :
    ∀ i, g i = 0 := by
  classical
  have hsome : ∀ e, g (some e) = 0 := fun e => by
    obtain ⟨σ₁, σ₂, hsame, hflip⟩ := adj_flip (hxy e)
    have hsub : ∑ e', g (some e') * ((sgn σ₁ (x e') (y e') : ℚ) - sgn σ₂ (x e') (y e')) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith [h σ₁, h σ₂]
    rw [Finset.sum_eq_single e] at hsub
    · rcases mul_eq_zero.mp hsub with h0 | h0
      · exact h0
      · exact absurd (by exact_mod_cast sub_eq_zero.mp h0) (sgn_ne_of_flip hflip)
    · intro e' _ hne
      obtain ⟨hd1, hd2⟩ := hd e e' (Ne.symm hne)
      rw [sgn_eq_of_iff (hsame _ _ hd1 hd2), sub_self, mul_zero]
    · intro he
      exact absurd (mem_univ e) he
  intro i
  cases i with
  | some e => exact hsome e
  | none =>
    have := h 1
    simp only [hsome, zero_mul, Finset.sum_const_zero, add_zero] at this
    exact this

/-! ### In the frame of the strategic count -/

variable {T ι : Type*} [Fintype T] (ρ : T → Equiv.Perm (Fin m))

/-- The size of the electorate and the margins of the edges, as functions of
    the type. -/
def edgeRow : Option E → (T → ℚ)
  | none => fun _ => 1
  | some e => fun t => (sgn (ρ t) (x e) (y e) : ℚ)

omit [Fintype T] in
lemma edges_indep_types (hρ : Function.Surjective ρ) (hxy : ∀ e, x e ≠ y e)
    (hd : Distinct x y) : LinearIndependent ℚ (edgeRow x y ρ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  apply margins_indep_edges x y hxy hd g
  intro σ
  obtain ⟨t, ht⟩ := hρ σ
  have := congr_fun hg t
  rw [Fintype.sum_option] at this
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeRow,
    Pi.zero_apply, mul_one, ht] at this
  exact this

variable [Fintype ι] [DecidableEq ι] [DecidableEq T]

omit [Fintype E] in
lemma span_le_edges (hρ : Function.Surjective ρ) (hxy : ∀ e, x e ≠ y e) (M : Matrix ι T ℤ)
    (hC : Certifies M (fun e t => sgn (ρ t) (x e) (y e))) :
    Submodule.span ℚ (Set.range (edgeRow x y ρ)) ≤
      Submodule.span ℚ (Set.range (qM (withSize M)).row) := by
  have hK : KerCond M (fun e t => sgn (ρ t) (x e) (y e)) := (lemma1 ρ hρ M x y hxy).mp hC
  obtain ⟨K, hKM⟩ := (kerCond_iff_rows M (fun e t => sgn (ρ t) (x e) (y e))).mp hK
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  cases i with
  | none =>
    exact Submodule.subset_span ⟨none, funext fun t => by simp [qM, withSize, edgeRow, Matrix.row]⟩
  | some e =>
    have hrow : edgeRow x y ρ (some e) = ∑ j, K e j • (qM (withSize M)).row j := by
      funext t
      have := congr_fun (congr_fun hKM e) t
      rw [qM_margM, Matrix.mul_apply] at this
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.row]
      exact this
    rw [hrow]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Proposition 7, the rank.** A count that certifies G has, with the size
    of the electorate, rank at least the number of edges plus one. -/
theorem prop7_rank (hρ : Function.Surjective ρ) (hxy : ∀ e, x e ≠ y e) (hd : Distinct x y)
    (M : Matrix ι T ℤ) (hC : Certifies M (fun e t => sgn (ρ t) (x e) (y e))) :
    Fintype.card E + 1 ≤ (qM (withSize M)).rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  calc Fintype.card E + 1 = Fintype.card (Option E) := (Fintype.card_option).symm
    _ = finrank ℚ (Submodule.span ℚ (Set.range (edgeRow x y ρ))) :=
        (finrank_span_eq_card (edges_indep_types x y ρ hρ hxy hd)).symm
    _ ≤ finrank ℚ (Submodule.span ℚ (Set.range (qM (withSize M)).row)) :=
        Submodule.finrank_mono (span_le_edges x y ρ hρ hxy M hC)

/-- **Proposition 7, the rank, not counting the size.** -/
theorem prop7_rank' (hρ : Function.Surjective ρ) (hxy : ∀ e, x e ≠ y e) (hd : Distinct x y)
    (M : Matrix ι T ℤ) (hC : Certifies M (fun e t => sgn (ρ t) (x e) (y e))) :
    Fintype.card E ≤ (qM M).rank := by
  have h1 := prop7_rank x y ρ hρ hxy hd M hC
  have h2 := LeaderRank.rank_withSize_le M
  omega

/-! ### The count -/

/-- The direction a ranking gives the edges. -/
def dir (σ : Equiv.Perm (Fin m)) : E → Bool := fun e => decide (σ (x e) < σ (y e))

omit [DecidableEq ι] in
/-- **Proposition 7, the count.** A count that certifies G uses at least as
    many different columns as there are directions of the edges given by
    rankings. -/
theorem prop7_count (hρ : Function.Surjective ρ) (hxy : ∀ e, x e ≠ y e) (M : Matrix ι T ℤ)
    (hC : Certifies M (fun e t => sgn (ρ t) (x e) (y e))) :
    (univ.image (dir x y)).card ≤ (univ.image (fun t => fun i => M i t)).card := by
  classical
  have hex : ∀ d ∈ univ.image (dir x y), ∃ t, dir x y (ρ t) = d := fun d hd => by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨t, rfl⟩ := hρ σ
    exact ⟨t, rfl⟩
  choose t ht using hex
  let g : (E → Bool) → (ι → ℤ) := fun d =>
    if h : d ∈ univ.image (dir x y) then (fun i => M i (t d h)) else 0
  have g_eq : ∀ d (h : d ∈ univ.image (dir x y)), g d = fun i => M i (t d h) :=
    fun d h => dite_eq_left h
  refine Finset.card_le_card_of_injOn g (by
    intro d hd
    rw [g_eq d hd]
    exact Finset.mem_image_of_mem _ (mem_univ _)) ?_
  intro d hd d' hd' hdd
  rw [g_eq d hd, g_eq d' hd'] at hdd
  have hcol : ∀ i, M i (t d hd) = M i (t d' hd') := fun i => congr_fun hdd i
  rw [← ht d hd, ← ht d' hd']
  funext e
  have hp := same_pref ρ hρ (x := x) (y := y) hxy hC hcol e
  simp only [dir, hp]

end Ladder
