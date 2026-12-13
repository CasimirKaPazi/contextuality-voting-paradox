/-
  Proposition 6 of *The Global Form* (`notes/symmetry/global-form.md`, Section 9), for
  strategy-proof rules into outcomes, three alternatives, any finite set of
  voters; the case of IIA rules into rankings is in `LocalPareto.lean`
  (`prop6_iia`, `prop6_anonymous`). Encoding and degree as in
  `GlobalFormSP.lean`: rankings are positions on the hexagon, outcomes the
  vertices of the triangle, the degree `degSP` the winding divided by 3.

  * `rmap τ`: the renaming τ of the alternatives acting on rankings. It moves
    the hexagon by a rotation when τ is a rotation of the triangle and by a
    reflection when τ is a transposition (`rmap_affine`, `rmap_dir`).
  * `wind_perm`: renaming the outcomes of a walk by τ and its steps by `rmap τ`
    leaves the winding unchanged. The two orientations cancel: a reflection of
    the hexagon reverses the walk, and a transposition reverses the triangle.
  * `Equivariant G σ τ`: G is symmetric under the permutation σ of the voters
    together with the renaming τ. Neutrality is σ = 1, anonymity τ = 1.
  * `prop6_sp`: for a strategy-proof rule, such a symmetry gives
    deg(σ i) = deg(i). The renaming of the alternatives drops out, so
    neutrality puts no constraint on the degrees.
  * `prop6_anonymous`: a unanimous strategy-proof rule symmetric under every
    permutation of the voters (each with some renaming) has n · d = 1 for the
    common degree, so there is one voter.

  Reversal symmetry is not a symmetry of rules into outcomes and does not
  appear. The interpretation of the three ways out (Section 9) is not here.
-/

module

public import Symmetry.GlobalFormSP

@[expose] public section

open Finset GlobalForm GlobalFormSP

namespace SPSymmetry

/-- The ranking k with the alternatives renamed by τ. -/
def rmap (τ : Equiv.Perm (Fin 3)) (k : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun k' => decide (∀ x, rpos k' (τ x) = rpos k x)).getD 0

lemma rmap_spec : ∀ (τ : Equiv.Perm (Fin 3)) (k : Fin 6) (x : Fin 3),
    rpos (rmap τ k) (τ x) = rpos k x := by decide

lemma rmap_symm : ∀ (τ : Equiv.Perm (Fin 3)) (k : Fin 6), rmap τ (rmap τ.symm k) = k := by
  decide

lemma rmap_affine : ∀ (τ : Equiv.Perm (Fin 3)) (k : Fin 6),
    rmap τ k = rmap τ 0 + (rmap τ 1 - rmap τ 0) * k := by decide

lemma rmap_dir : ∀ τ : Equiv.Perm (Fin 3),
    (rmap τ.symm 1 - rmap τ.symm 0 = 1 ∧ ∀ a b, d3 (τ a) (τ b) = d3 a b) ∨
      (rmap τ.symm 1 - rmap τ.symm 0 = 5 ∧ ∀ a b, d3 (τ a) (τ b) = -d3 a b) := by decide

lemma d3_anti : ∀ a b : Fin 3, d3 a b = -d3 b a := by decide

lemma wind3_sum (w : Fin 6 → Fin 3) : wind3 w = ∑ k : Fin 6, d3 (w k) (w (k + 1)) := by
  simp [wind3, Fin.sum_univ_six]

theorem wind_perm (τ : Equiv.Perm (Fin 3)) (w : Fin 6 → Fin 3) :
    wind3 (fun k => τ (w (rmap τ.symm k))) = wind3 w := by
  rw [wind3_sum, wind3_sum]
  set a := rmap τ.symm 0
  have hr := rmap_affine τ.symm
  rcases rmap_dir τ with ⟨he, hd⟩ | ⟨he, hd⟩
  · rw [he] at hr
    simp only [hd]
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun k => ?_
    simp only [Equiv.coe_addLeft, hr (k + 1), hr k, one_mul, add_assoc]
    rfl
  · rw [he] at hr
    simp only [hd]
    refine Fintype.sum_equiv (Equiv.subLeft (a - 1)) _ _ fun k => ?_
    simp only [Equiv.subLeft_apply, hr (k + 1), hr k]
    rw [d3_anti, neg_neg]
    have h1 : ∀ a k : Fin 6, a + 5 * (k + 1) = a - 1 - k := by decide
    have h2 : ∀ a k : Fin 6, a + 5 * k = a - 1 - k + 1 := by decide
    rw [h1, h2]

/-! ### Symmetries of rules into outcomes -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (ι → Fin 6) → Fin 3}

/-- G is symmetric under the permutation σ of the voters together with the
    renaming τ of the alternatives: renaming the alternatives in every ballot
    and handing voter j the ballot of σ j renames the outcome. Anonymity is
    τ = 1 for every σ, neutrality σ = 1 for every τ. -/
def Equivariant (G : (ι → Fin 6) → Fin 3) (σ : Equiv.Perm ι) (τ : Equiv.Perm (Fin 3)) :
    Prop :=
  ∀ π, G (fun j => rmap τ (π (σ j))) = τ (G π)

omit [Fintype ι] in
/-- The walk of voter i in the transformed context is the walk of voter σ i,
    renamed; it winds the same. -/
lemma W3_equivariant {σ : Equiv.Perm ι} {τ : Equiv.Perm (Fin 3)} (hE : Equivariant G σ τ)
    (i : ι) (c : ι → Fin 6) :
    W3 G {i} (fun j => rmap τ (c (σ j))) = W3 G {σ i} c := by
  unfold W3
  rw [← wind_perm τ (fun k => G (setS {σ i} k c))]
  congr 1
  funext k
  rw [← hE]
  congr 1
  funext j
  simp only [setS, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp [rmap_symm]

/-- **Proposition 6 of *The Global Form*, for strategy-proof rules into
    outcomes.** The symmetries of the alternatives act on the degrees only
    through the voters they permute: a neutral rule (σ = 1) has no constraint
    on its degrees, and σ makes the degrees of i and σ i equal. -/
theorem prop6_sp (hG : SP G) {σ : Equiv.Perm ι} {τ : Equiv.Perm (Fin 3)}
    (hE : Equivariant G σ τ) (i : ι) (c : ι → Fin 6) : degSP G (σ i) c = degSP G i c := by
  unfold degSP
  rw [← W3_equivariant hE i c]
  exact lemma5 hG i _ c

/-- **Anonymity is the whole constraint.** A unanimous strategy-proof rule
    symmetric under every permutation of the voters, each with some renaming of
    the alternatives, has n · d = 1 for the common degree d, so n = 1. -/
theorem prop6_anonymous (hG : SP G) (hU : UnanimousSP G)
    (hA : ∀ σ : Equiv.Perm ι, ∃ τ, Equivariant G σ τ) : Fintype.card ι = 1 := by
  let c : ι → Fin 6 := fun _ => 0
  have hsum := degree_sum hG hU c
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · simp at hsum
  · have hall : ∀ v, degSP G v c = degSP G i0 c := fun v => by
      obtain ⟨τ, hE⟩ := hA (Equiv.swap i0 v)
      have h := prop6_sp hG hE i0 c
      rwa [Equiv.swap_apply_left] at h
    rw [sum_congr rfl fun v _ => hall v, sum_const, card_univ, nsmul_eq_mul] at hsum
    exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) hsum

end SPSymmetry
