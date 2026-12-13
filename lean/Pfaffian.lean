/-
  Pfaffians, for Section 5 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`). Mathlib has none.

  * `q`: the Pfaffian of an alternating form at a list of vectors, over any
    commutative ring, by its expansion along the first vector; 0 for an odd
    number. `exists_alt`: it is an alternating map. The others are alternating by
    `AlternatingMap.alternatizeUncurryFin`. That two equal vectors, the first
    among them, give zero is the fact that the twice alternated sum of a
    symmetric form vanishes, which Mathlib has for the exterior derivative.
  * `pf G n e`: the Pfaffian of the margins among the candidates e 0, e 1, … in
    this order. `pf_four`: for four candidates the note's formula. `pf_eq_zero`
    (two equal candidates), `pf_perm` (another order).
  * `vec`, `prop8a`, `prop8a_ker`: Proposition 8 (a).

  Not here: that the square of the Pfaffian is the determinant. The statements on
  lotteries do not need it (`PfaffianLotteries.ker_zero'`).
-/

module

public import Mathlib

@[expose] public section

open Finset Function

namespace Pfaffian

/-! ### Pfaffians of an alternating form -/

section Form

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The Pfaffian of the form B at a list of vectors, by its expansion along the
    first. It is 0 for an odd number of vectors. -/
def q (B : M →ₗ[R] M →ₗ[R] R) : (n : ℕ) → (Fin n → M) → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, v => ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) *
      (B (v 0) (Fin.tail v i) * q B n (i.removeNth (Fin.tail v)))

/-- The expansion along a vector x, as an alternating map of the others. -/
noncomputable def row (B : M →ₗ[R] M →ₗ[R] R) {n : ℕ} (Q : M [⋀^Fin n]→ₗ[R] R) (x : M) :
    M [⋀^Fin (n + 1)]→ₗ[R] R :=
  AlternatingMap.alternatizeUncurryFin ((B x).smulRight Q)

lemma row_apply (B : M →ₗ[R] M →ₗ[R] R) {n : ℕ} (Q : M [⋀^Fin n]→ₗ[R] R) (x : M)
    (w : Fin (n + 1) → M) : row B Q x w =
      ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * (B x (w i) * Q (i.removeNth w)) := by
  rw [row, AlternatingMap.alternatizeUncurryFin_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul]

/-- **The Pfaffian is alternating.** -/
theorem exists_alt (B : M →ₗ[R] M →ₗ[R] R) (hB : ∀ x, B x x = 0) (n : ℕ) :
    ∃ Q : M [⋀^Fin n]→ₗ[R] R, ∀ v, Q v = q B n v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | n
  · exact ⟨AlternatingMap.constOfIsEmpty R M (Fin 0) 1, fun v => by simp [q]⟩
  · exact ⟨0, fun v => by simp [q]⟩
  obtain ⟨Q, hQ⟩ := ih n (by omega)
  have hrow : ∀ v : Fin (n + 2) → M, q B (n + 2) v = row B Q (v 0) (Fin.tail v) := fun v => by
    rw [row_apply, q]
    simp only [hQ]
  -- the expansion along x vanishes if x is among the others
  have hzero : ∀ (x : M) (u : Fin n → M), row B Q x (Fin.cons x u) = 0 := by
    intro x u
    rw [row_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, hB, zero_mul, mul_zero, zero_add, Fin.cons_succ]
    rcases n with _ | _ | n
    · simp
    · refine sum_eq_zero fun i _ => ?_
      rw [hQ]
      simp [q]
    · obtain ⟨P, hP⟩ := ih n (by omega)
      let f : M →ₗ[R] M →ₗ[R] M [⋀^Fin n]→ₗ[R] R :=
        (B x).smulRight ((B x).smulRight P)
      have h1 := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
        (f := f) fun y z => by simp only [f, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_smul, mul_comm]
      have h2 := congrArg (fun F : M [⋀^Fin (n + 2)]→ₗ[R] R => F u) h1
      simp only [AlternatingMap.alternatizeUncurryFin_apply, zero_apply] at h2
      have h3 : ∑ i : Fin (n + 2), (-1) ^ (i.succ : ℕ) * (B x (u i) *
          Q (i.succ.removeNth (Fin.cons x u : Fin (n + 3) → M))) =
          - ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) • ((AlternatingMap.alternatizeUncurryFinLM ∘ₗ f) (u i))
            (i.removeNth u) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        have e1 : i.succ.removeNth (Fin.cons x u : Fin (n + 3) → M) =
            (Fin.cons x (i.removeNth u) : Fin (n + 2) → M) := by
          funext j
          refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.removeNth]
        have e2 : ((AlternatingMap.alternatizeUncurryFinLM ∘ₗ f) (u i)) (i.removeNth u) =
            B x (u i) * row B P x (i.removeNth u) := by
          simp only [LinearMap.comp_apply, f, LinearMap.smulRight_apply, map_smul,
            smul_apply, smul_eq_mul]
          rfl
        rw [e1, e2, hQ, q, row_apply]
        simp only [Fin.cons_zero, Fin.tail_cons, hP, Fin.val_succ, pow_succ, zsmul_eq_mul]
        push_cast
        ring
      rw [h3, h2, neg_zero]
  let F : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) => M) R := MultilinearMap.mk' (q B (n + 2))
    (fun v i x y => by
      simp only [hrow]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.tail_update_zero, update_self, row_apply, map_add, LinearMap.add_apply,
          add_mul, mul_add, sum_add_distrib]
      · simp only [Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero i).symm]
        exact (row B Q (v 0)).map_update_add _ _ _ _)
    (fun v i c x => by
      simp only [hrow]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.tail_update_zero, update_self, row_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, mul_sum, RingHom.id_apply]
        exact sum_congr rfl fun _ _ => by ring
      · simp only [Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero i).symm]
        exact (row B Q (v 0)).map_update_smul _ _ _ _)
  have h0 : ∀ (v : Fin (n + 2) → M) (i : Fin (n + 1)), v 0 = v i.succ → q B (n + 2) v = 0 := by
    intro v i h
    rw [hrow]
    have e : Fin.tail v = i.insertNth (v 0) (i.removeNth (Fin.tail v)) := by
      rw [h]; exact (Fin.insertNth_self_removeNth i (Fin.tail v)).symm
    rw [e, AlternatingMap.map_insertNth]
    have := hzero (v 0) (i.removeNth (Fin.tail v))
    rw [show Matrix.vecCons (v 0) (i.removeNth (Fin.tail v)) =
      (Fin.cons (v 0) (i.removeNth (Fin.tail v)) : Fin (n + 1) → M) from rfl, this, smul_zero]
  refine ⟨{ F with map_eq_zero_of_eq' := fun v i j hv hij => ?_ }, fun v => rfl⟩
  show q B (n + 2) v = 0
  revert hv hij
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro _ h; exact absurd rfl h
  · intro hv _; exact h0 v j hv
  · intro hv _; exact h0 v i hv.symm
  · intro hv hij
    rw [hrow]
    exact (row B Q (v 0)).map_eq_zero_of_eq _ hv fun h => hij (by rw [h])

end Form

/-! ### Pfaffians of margins -/

section Margins

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Pfaffian of the margins among the candidates e 0, e 1, …, in this order,
    by its expansion along the first. -/
def pf (G : α → α → ℝ) : (n : ℕ) → (Fin n → α) → ℝ
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, e => ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) *
      (G (e 0) (e i.succ) * pf G n fun j => e (i.succAbove j).succ)

/-- The margins as a bilinear form. -/
noncomputable def form (G : α → α → ℝ) : (α → ℝ) →ₗ[ℝ] (α → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, ∑ j, x i * G i j * y j)
    (fun x x' y => by
      simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (fun x y y' => by
      simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

lemma form_single (G : α → α → ℝ) (a b : α) :
    form G (Pi.single a 1) (Pi.single b 1) = G a b := by
  simp only [form, LinearMap.mk₂_apply]
  simp [Pi.single_apply]

omit [DecidableEq α] in
lemma form_self {G : α → α → ℝ} (hG : ∀ a b, G a b = - G b a) (x : α → ℝ) : form G x x = 0 := by
  simp only [form, LinearMap.mk₂_apply]
  have h2 : ∑ i, ∑ j, x i * G i j * x j = - ∑ i, ∑ j, x i * G i j * x j := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hG j i]; ring
  linarith

lemma pf_eq_q (G : α → α → ℝ) : ∀ (n : ℕ) (e : Fin n → α),
    pf G n e = q (form G) n fun i => Pi.single (e i) 1
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, e => by
    rw [pf, q]
    refine sum_congr rfl fun i _ => ?_
    rw [pf_eq_q G n]
    simp only [Fin.tail, form_single]
    rfl

/-- The Pfaffian as an alternating map. -/
lemma exists_map {G : α → α → ℝ} (hG : ∀ a b, G a b = - G b a) (n : ℕ) :
    ∃ Q : (α → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ, ∀ e : Fin n → α, pf G n e = Q fun i => Pi.single (e i) 1 := by
  obtain ⟨Q, hQ⟩ := exists_alt (form G) (form_self hG) n
  exact ⟨Q, fun e => by rw [pf_eq_q, hQ]⟩

/-- Two equal candidates make it zero. -/
lemma pf_eq_zero {G : α → α → ℝ} (hG : ∀ a b, G a b = - G b a) {n : ℕ} {e : Fin n → α}
    {i j : Fin n} (h : e i = e j) (hij : i ≠ j) : pf G n e = 0 := by
  obtain ⟨Q, hQ⟩ := exists_map hG n
  rw [hQ]
  exact Q.map_eq_zero_of_eq _ (by simp only [h]) hij

/-- Another order changes at most the sign, and the sign does not depend on the
    margins. -/
lemma pf_perm {G : α → α → ℝ} (hG : ∀ a b, G a b = - G b a) {n : ℕ} (e : Fin n → α)
    (σ : Equiv.Perm (Fin n)) : pf G n (e ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * pf G n e := by
  obtain ⟨Q, hQ⟩ := exists_map hG n
  rw [hQ, hQ]
  have := Q.map_perm (fun i => Pi.single (e i) (1 : ℝ)) σ
  rw [show (fun i => Pi.single ((e ∘ σ) i) (1 : ℝ)) = (fun i => Pi.single (e i) (1 : ℝ)) ∘ σ from rfl,
    this, Units.smul_def, zsmul_eq_mul]

lemma pf_insert {G : α → α → ℝ} (hG : ∀ a b, G a b = - G b a) {n : ℕ} (e : Fin n → α) (y : α)
    (p : Fin (n + 1)) : pf G (n + 1) (p.insertNth y e) =
      (-1) ^ (p : ℕ) * pf G (n + 1) (Fin.cons y e : Fin (n + 1) → α) := by
  obtain ⟨Q, hQ⟩ := exists_map hG (n + 1)
  rw [hQ, hQ]
  have h1 := Q.map_insertNth p (Pi.single y (1 : ℝ)) fun i => Pi.single (e i) 1
  have e1 : (fun i => Pi.single ((p.insertNth y e : Fin (n + 1) → α) i) (1 : ℝ)) =
      (p.insertNth (Pi.single y (1 : ℝ)) fun i => Pi.single (e i) 1 : Fin (n + 1) → α → ℝ) := by
    funext i
    refine Fin.succAboveCases p ?_ (fun i => ?_) i <;> simp
  have e2 : (fun i => Pi.single ((Fin.cons y e : Fin (n + 1) → α) i) (1 : ℝ)) =
      Matrix.vecCons (Pi.single y (1 : ℝ)) fun i => Pi.single (e i) 1 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [e1, e2, h1, zsmul_eq_mul]
  push_cast; rfl

/-- The vector of Proposition 8, v_j = (−1)^j Pf(E without e_j), with j from 0. -/
def vec (G : α → α → ℝ) {n : ℕ} (e : Fin (n + 1) → α) (j : Fin (n + 1)) : ℝ :=
  (-1) ^ (j : ℕ) * pf G n fun i => e (j.succAbove i)

omit [Fintype α] [DecidableEq α] in
/-- The expansion along the first candidate. -/
lemma pf_cons (G : α → α → ℝ) {n : ℕ} (e : Fin (n + 1) → α) (y : α) :
    pf G (n + 2) (Fin.cons y e : Fin (n + 2) → α) = ∑ j, vec G e j * G y (e j) := by
  rw [pf]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.cons_zero, Fin.cons_succ, vec]
  ring

/-- **Proposition 8 (a).** For an odd number of candidates, Σ_j v_j G(e_j, y) is
    the Pfaffian of e_1, …, e_n, y. -/
theorem prop8a {G : α → α → ℝ} (hG : ∀ a b, G a b = - G b a) {k : ℕ} (e : Fin (2 * k + 1) → α)
    (y : α) : ∑ j, vec G e j * G (e j) y = pf G (2 * k + 2) (Fin.snoc e y : Fin (2 * k + 2) → α) := by
  have h1 := pf_insert hG e y (Fin.last (2 * k + 1))
  rw [Fin.insertNth_last'] at h1
  rw [h1, pf_cons, Fin.val_last, pow_succ, pow_mul]
  simp only [even_two, Even.neg_pow, one_pow, one_mul, neg_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [hG (e j) y]; ring

/-- **Proposition 8 (a), the kernel.** -/
theorem prop8a_ker {G : α → α → ℝ} (hG : ∀ a b, G a b = - G b a) {k : ℕ}
    (e : Fin (2 * k + 1) → α) (i : Fin (2 * k + 1)) : ∑ j, vec G e j * G (e j) (e i) = 0 := by
  rw [prop8a hG]
  exact pf_eq_zero hG (i := i.castSucc) (j := Fin.last _) (by simp) (Fin.castSucc_lt_last i).ne

omit [Fintype α] [DecidableEq α] in
/-- For four candidates the Pfaffian is the note's m_ab m_cd − m_ac m_bd + m_ad m_bc. -/
lemma pf_four (G : α → α → ℝ) (a b c d : α) :
    pf G 4 ![a, b, c, d] = G a b * G c d - G a c * G b d + G a d * G b c := by
  simp [pf, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Margins

end Pfaffian
