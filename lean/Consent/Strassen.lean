/-
  Strassen's theorem for finitely supported lotteries (Strassen 1965), cited in
  *CORE and the Formal Results* (`notes/consent/core-connection.md`, Section 3f): if
  every concave utility weakly prefers the lottery L to M, there is a joint law
  of a pair (A, B) with A distributed as L, B as M and E[B | A] = A. This is
  the hypothesis `CoreStrassen.StrassenFin`, now proved (`strassenFin`), for
  finitely many points of any real vector space.

  The proof is by duality. The points span a finite-dimensional subspace, with
  coordinates. A coupling is a point of the convex hull of finitely many
  generators, one for each pair (x, y), in a product of three coordinate spaces
  (the two marginals and the conditional sums). If the target point lies
  outside that hull, a separating functional (Hahn–Banach) gives numbers φ_x,
  ψ_y and linear functionals ℓ_x with φ_x + ψ_y + ℓ_x(b_y) above the level and
  the target below it. The utility u(z) = min_x (φ_x + ℓ_x(z)), with ℓ_x
  extended to the whole space, is concave (`concave_min`) and prefers M to L
  strictly, a contradiction.

  * `strassenFin`: the theorem. The hypothesis is needed only for minima of
    finitely many affine functions.
  * `part3`: part 3 of the proposition on safe agreements, from
    `CoreStrassen.part3` without the hypothesis.

  Utilities are concave on the whole space; the note takes them concave on a
  convex set of outcomes, a stronger hypothesis, so the result covers it.
-/

module

public import Consent.CoreStrassen

@[expose] public section

open Finset

namespace Strassen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The minimum of finitely many affine functions is concave. -/
lemma concave_min {X : Type} [Fintype X] (hX : (univ : Finset X).Nonempty) (φ : X → ℝ)
    (ℓ : X → E →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ Set.univ (fun z => univ.inf' hX (fun x => φ x + ℓ x z)) := by
  refine ⟨convex_univ, fun z1 _ z2 _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  refine Finset.le_inf' _ _ fun x _ => ?_
  have h1 := Finset.inf'_le (fun x => φ x + ℓ x z1) (mem_univ x)
  have h2 := Finset.inf'_le (fun x => φ x + ℓ x z2) (mem_univ x)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have : φ x = s * φ x + t * φ x := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- A point of a product of three function spaces as a sum of singles. -/
lemma decomp {X Y W : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup W] [Module ℝ W] (p : X → ℝ) (q : Y → ℝ) (r : X → W) :
    ((p, q, r) : (X → ℝ) × (Y → ℝ) × (X → W)) =
      ∑ x, p x • ((Pi.single x 1, 0, 0) : (X → ℝ) × (Y → ℝ) × (X → W)) +
        ∑ y, q y • ((0, Pi.single y 1, 0) : (X → ℝ) × (Y → ℝ) × (X → W)) +
          ∑ x, ((0, 0, Pi.single x (r x)) : (X → ℝ) × (Y → ℝ) × (X → W)) := by
  ext i
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- **Strassen's theorem for finitely supported lotteries.** -/
theorem strassenFin : CoreStrassen.StrassenFin E := by
  intro X Y _ _ a b L M hL0 hL1 hM0 hM1 hdom
  classical
  -- the points span a finite-dimensional subspace; coordinates on it
  set F : Submodule ℝ E := Submodule.span ℝ (Set.range a ∪ Set.range b)
  have : FiniteDimensional ℝ F :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range a).union (Set.finite_range b))
  let a' : X → F := fun x => ⟨a x, Submodule.subset_span (Or.inl ⟨x, rfl⟩)⟩
  let b' : Y → F := fun y => ⟨b y, Submodule.subset_span (Or.inr ⟨y, rfl⟩)⟩
  let e : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  let A : X → Fin (Module.finrank ℝ F) → ℝ := fun x => e (a' x)
  let B : Y → Fin (Module.finrank ℝ F) → ℝ := fun y => e (b' y)
  -- the couplings, mapped to their marginals and their conditional sums
  let g : X × Y → (X → ℝ) × (Y → ℝ) × (X → Fin (Module.finrank ℝ F) → ℝ) :=
    fun z => (Pi.single z.1 1, Pi.single z.2 1, Pi.single z.1 (B z.2))
  let P := Fintype.linearCombination ℝ g
  let t : (X → ℝ) × (Y → ℝ) × (X → Fin (Module.finrank ℝ F) → ℝ) :=
    (L, M, fun x => L x • A x)
  have hP : ∀ w, P w = (fun x => ∑ y, w (x, y), fun y => ∑ x, w (x, y),
      fun x => ∑ y, w (x, y) • B y) := by
    intro w
    simp only [P, g, Fintype.linearCombination_apply]
    ext i
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, Fintype.sum_prod_type]
    · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply,
        Fintype.sum_prod_type]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Fintype.sum_prod_type, ite_apply]
  by_cases ht : t ∈ convexHull ℝ (Set.range g)
  · rw [convexHull_range_eq_exists_affineCombination] at ht
    obtain ⟨s, w0, hw0', hw1, hwt0⟩ := ht
    let w : X × Y → ℝ := fun z => if z ∈ s then w0 z else 0
    have hw0 : ∀ z, 0 ≤ w z := fun z => by
      simp only [w]; split_ifs with h
      · exact hw0' z h
      · exact le_rfl
    have hwt : P w = t := by
      rw [← hwt0, Finset.affineCombination_eq_linear_combination s g w0 hw1]
      simp only [P, Fintype.linearCombination_apply, w, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hP] at hwt
    simp only [t, Prod.mk.injEq, funext_iff] at hwt
    obtain ⟨h1, h2, h3⟩ := hwt
    refine ⟨fun x y => w (x, y), fun x y => hw0 _, h1, h2, fun x => ?_⟩
    have h := congrArg (fun v => (F.subtype (e.symm v) : E)) (funext (h3 x))
    simpa [map_sum, map_smul, A, B, a', b'] using h
  · exfalso
    have hconv : Convex ℝ (convexHull ℝ (Set.range g)) := convex_convexHull ℝ _
    have hcl : IsClosed (convexHull ℝ (Set.range g)) :=
      ((Set.finite_range g).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, u, hft, hfu⟩ := geometric_hahn_banach_point_closed hconv hcl ht
    -- the dual variables
    let φ : X → ℝ := fun x => f (Pi.single x 1, 0, 0)
    let ψ : Y → ℝ := fun y => f (0, Pi.single y 1, 0)
    let ℓ : X → (Fin (Module.finrank ℝ F) → ℝ) →ₗ[ℝ] ℝ := fun x =>
      f.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ
        LinearMap.single ℝ (fun _ : X => Fin (Module.finrank ℝ F) → ℝ) x
    have hℓ : ∀ x v, ℓ x v = f (0, 0, Pi.single x v) := fun x v => rfl
    have hgen : ∀ x y, u < φ x + ψ y + ℓ x (B y) := by
      intro x y
      have h := hfu (g (x, y)) (subset_convexHull ℝ _ ⟨(x, y), rfl⟩)
      have hg : g (x, y) = ((Pi.single x 1, 0, 0) : (X → ℝ) × (Y → ℝ) × _) +
          (0, Pi.single y 1, 0) + (0, 0, Pi.single x (B y)) := by
        simp [g]
      rw [hg, map_add, map_add] at h
      simpa [φ, ψ, hℓ] using h
    have hft' : ∑ x, L x * φ x + ∑ y, M y * ψ y + ∑ x, L x * ℓ x (A x) < u := by
      have hd := decomp L M (fun x => L x • A x)
      have : f t = ∑ x, L x * φ x + ∑ y, M y * ψ y + ∑ x, L x * ℓ x (A x) := by
        simp only [t]
        rw [hd, map_add, map_add, map_sum, map_sum, map_sum]
        simp only [map_smul, smul_eq_mul, hℓ, φ, ψ]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hℓ, ← hℓ, map_smul]
        rfl
      linarith
    -- a concave utility that prefers M to L
    have hX : (univ : Finset X).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hL1
      exact zero_ne_one hL1
    have hext : ∀ x, ∃ m : E →ₗ[ℝ] ℝ, m ∘ₗ F.subtype = ℓ x ∘ₗ e.toLinearMap :=
      fun x => LinearMap.exists_extend _
    choose m hm using hext
    have hma : ∀ x z, m z (F.subtype (a' x)) = ℓ z (A x) := fun x z =>
      LinearMap.congr_fun (hm z) (a' x)
    have hmb : ∀ y z, m z (F.subtype (b' y)) = ℓ z (B y) := fun y z =>
      LinearMap.congr_fun (hm z) (b' y)
    let U : E → ℝ := fun v => univ.inf' hX (fun x => (φ x - u) + m x v)
    have hU := hdom U (concave_min hX _ m)
    have hUa : ∀ x, U (a x) ≤ φ x - u + ℓ x (A x) := fun x => by
      have := Finset.inf'_le (fun z => (φ z - u) + m z (a x)) (mem_univ x)
      rw [← hma x x]; exact this
    have hUb : ∀ y, -ψ y ≤ U (b y) := fun y => by
      refine Finset.le_inf' _ _ fun x _ => ?_
      have := hgen x y
      have h := hmb y x
      simp only [Submodule.subtype_apply] at h
      show -ψ y ≤ φ x - u + m x (b y)
      rw [show b y = ((b' y : F) : E) from rfl, h]
      linarith
    have s1 : ∑ y, M y * -ψ y ≤ ∑ y, M y * U (b y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hUb y) (hM0 y)
    have s2 : ∑ x, L x * U (a x) ≤ ∑ x, L x * (φ x - u + ℓ x (A x)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hUa x) (hL0 x)
    have e1 : ∑ x, L x * (φ x - u + ℓ x (A x)) =
        ∑ x, L x * φ x - u + ∑ x, L x * ℓ x (A x) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hL1, one_mul]
    have e2 : ∑ y, M y * -ψ y = -∑ y, M y * ψ y := by
      simp [Finset.sum_neg_distrib]
    linarith

variable {V X : Type} [DecidableEq V] [Fintype X]

open CoreDraw in
/-- **Part 3 of the proposition on safe agreements**, without hypothesis:
    under safe behaviour, the outcome law from a reached group S is E[p_D | Z],
    a joint law of the outcome Z and a uniformly drawn member D of S with the
    expected ideal of D given Z = x the point of x. -/
theorem part3 (pos : X → E) (ideal : V → X) (R : Finset V → X → ℝ)
    (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hsafe : ∀ f : E → ℝ, ConcaveOn ℝ Set.univ f → ∀ S : Finset V, 2 ≤ S.card →
      avg S (fun k => eu (R (S.erase k)) (fun x => f (pos x))) ≤ eu (R S) (fun x => f (pos x)))
    (S : Finset V) (hne : S.Nonempty) :
    ∃ π : X → S → ℝ, (∀ x k, 0 ≤ π x k) ∧ (∀ x, ∑ k, π x k = R S x) ∧
      (∀ k, ∑ x, π x k = (S.card : ℝ)⁻¹) ∧
      ∀ x, ∑ k, π x k • pos (ideal k) = R S x • pos x :=
  CoreStrassen.part3 strassenFin pos ideal R hR0 hR1 h1 hsafe S hne

end Strassen
