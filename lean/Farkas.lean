/-
Tucker's key lemma below (`tucker_key`) is adapted from `TauCeti/Geometry/Convex/Cone/Alternative.lean`
in the Tau Ceti library (https://github.com/TauCetiProject/TauCeti, tag `v4.36.0`),
Copyright (c) 2026 The Tau Ceti contributors, released under the Apache License 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Farkas' lemma for finitely many inequalities

A tool for statements that are linear programming duality on finitely many outcomes, such as the
criterion for the floor of *CORE and the Formal Results* (`notes/consent/core-connection.md`, Section 3b;
used in `CoreCriterion.lean`).

Mathlib proves Farkas' lemma for closed convex cones (`ProperCone.hyperplane_separation`), but not
that a finitely generated cone is closed, so it does not give the finite form directly. The finite
form follows from Tucker's key lemma, proved by induction on the number of vectors, over any
linearly ordered field and without topology.

* **Tucker's key lemma** (`tucker_key`). For finitely many vectors `a j` of a vector space over a
  linearly ordered field and an index `k`, there are a non-negative linear relation `x` among the
  `a j` and a linear functional `y` non-negative on every `a j` with `x k + y (a k) > 0`. The proof
  is that of the Tau Ceti library (Tucker 1956, Lemma 1; Broyden 1998), copied with its
  attribution above.
* **Farkas' lemma** (`farkas`). If a linear form `g` on `n → K`, `n` finite, is non-negative
  wherever finitely many linear forms `a i` are, then `g` is a non-negative combination of the
  `a i`. Linear forms are written as coefficient vectors, paired with points by `⬝ᵥ`.
* **Duality for lotteries** (`lottery_dual`). If every lottery on a finite set that gives each of
  finitely many functions `f i` an expectation of at least `r i` gives `g` an expectation of at
  least `r₀`, then `g` lies above a non-negative combination of the `f i` plus a constant, whose
  value on the bounds is at least `r₀`. This is Farkas' lemma for the cone of unnormalised
  lotteries, with one coordinate for the scale.
-/

namespace Farkas

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Tucker's key lemma for the vectors indexed by `insert k s` (Tau Ceti). -/
private theorem tucker_key_finset [DecidableEq ι] (k : ι) (s : Finset ι) (a : ι → V) :
    ∃ x : ι → K, ∃ y : Module.Dual K V, (∀ j ∈ insert k s, 0 ≤ x j ∧ 0 ≤ y (a j)) ∧
      ∑ j ∈ insert k s, x j • a j = 0 ∧ 0 < x k + y (a k) := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    by_cases ha : a k = 0
    · exact ⟨Pi.single k 1, 0, by simp, by simp [ha], by simp⟩
    · obtain ⟨y, hy⟩ := Module.Projective.exists_dual_eq_one K ha
      exact ⟨0, y, by simp [hy], by simp, by simp [hy]⟩
  | insert n s hn ih =>
    by_cases hnk : n = k
    · subst hnk
      simpa only [Finset.insert_idem] using ih a
    have hn' : n ∉ insert k s := by simp [hn, hnk]
    have hne : ∀ j ∈ insert k s, j ≠ n := fun j hj h => hn' (h ▸ hj)
    rw [Finset.insert_comm]
    obtain ⟨x, y, hxy, hsum, hpos⟩ := ih a
    by_cases hy : 0 ≤ y (a n)
    · -- `y` is already non-negative on the new vector: extend `x` by zero.
      refine ⟨Function.update x n 0, y, Finset.forall_mem_insert _ _ _ |>.2 ⟨by simp [hy],
        fun j hj => by simpa [Function.update_of_ne (hne j hj)] using hxy j hj⟩, ?_, ?_⟩
      · rw [Finset.sum_insert hn', Function.update_self, zero_smul, zero_add, ← hsum]
        exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (hne j hj)]
      · rwa [Function.update_of_ne (Ne.symm hnk)]
    · -- Otherwise project the old vectors along `a n` onto `ker y` and apply the induction
      -- hypothesis to the projected family `b j = a j + c j • a n`, where `y (b j) = 0`.
      push Not at hy
      set d := y (a n)
      have hd : d ≠ 0 := hy.ne
      set c : ι → K := fun j => -y (a j) / d
      have hc : ∀ j ∈ insert k s, 0 ≤ c j := fun j hj =>
        div_nonneg_of_nonpos (neg_nonpos.2 (hxy j hj).2) hy.le
      obtain ⟨u, z, huz, hsum', hpos'⟩ := ih fun j => a j + c j • a n
      set w : Module.Dual K V := z + (-z (a n) / d) • y
      have hw : ∀ j, w (a j) = z (a j + c j • a n) := fun j => by
        simp only [w, c, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          smul_eq_mul]
        field_simp
      refine ⟨Function.update u n (∑ j ∈ insert k s, c j * u j), w, ?_, ?_, ?_⟩
      · refine Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨?_, by simp [w, d, hd]⟩, fun j hj => ?_⟩
        · simpa using Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (huz i hi).1
        · simpa only [Function.update_of_ne (hne j hj), hw] using huz j hj
      · rw [Finset.sum_insert hn', Function.update_self, ← hsum', Finset.sum_smul]
        simp only [smul_add, smul_smul, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (hne j hj)]
        · exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
      · simpa only [Function.update_of_ne (Ne.symm hnk), hw] using hpos'

/-- **Tucker's key lemma** (Tau Ceti). For a finite family of vectors `a j` and an index `k`, there
are a non-negative linear relation `x` among the `a j` and a linear functional `y` that is
non-negative on every `a j`, such that `x k + y (a k) > 0`. -/
theorem tucker_key [Fintype ι] (a : ι → V) (k : ι) :
    ∃ x : ι → K, ∃ y : Module.Dual K V, 0 ≤ x ∧ ∑ j, x j • a j = 0 ∧ (∀ j, 0 ≤ y (a j)) ∧
      0 < x k + y (a k) := by
  classical
  obtain ⟨x, y, hxy, hsum, hpos⟩ :=
    tucker_key_finset (K := K) k (Finset.univ.erase k) a
  rw [Finset.insert_erase (Finset.mem_univ k)] at hxy hsum
  exact ⟨x, y, fun j => (hxy j (Finset.mem_univ j)).1, hsum,
    fun j => (hxy j (Finset.mem_univ j)).2, hpos⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A linear functional on `n → K` is the pairing with its values at the unit vectors. -/
lemma dual_eq_dot {n : Type*} [Fintype n] [DecidableEq n] (y : Module.Dual K (n → K))
    (v : n → K) : y v = (fun j => y (Pi.single j 1)) ⬝ᵥ v := by
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ y v]
  simp only [dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 2
  ext i
  simp [Pi.single_apply, eq_comm]

/-- **Farkas' lemma** for finitely many linear forms on `n → K`. If `g ⬝ᵥ v ≥ 0` for every `v`
with `a i ⬝ᵥ v ≥ 0` for all `i`, then `g` is a non-negative combination of the `a i`. -/
theorem farkas {n : Type*} [Fintype ι] [Fintype n] (a : ι → n → K) (g : n → K)
    (h : ∀ v : n → K, (∀ i, 0 ≤ a i ⬝ᵥ v) → 0 ≤ g ⬝ᵥ v) :
    ∃ x : ι → K, 0 ≤ x ∧ g = ∑ i, x i • a i := by
  classical
  let b : Option ι → n → K := fun o => o.elim (-g) a
  obtain ⟨x, y, hx, hsum, hy, hpos⟩ := tucker_key (K := K) b none
  set v : n → K := fun j => y (Pi.single j 1)
  have hyv : ∀ w, y w = w ⬝ᵥ v := fun w => by rw [dual_eq_dot y w, dotProduct_comm]
  have hav : ∀ i, 0 ≤ a i ⬝ᵥ v := fun i => by
    have := hy (some i); rwa [hyv] at this
  have hgv : 0 ≤ g ⬝ᵥ v := h v hav
  have hn : y (b none) ≤ 0 := by
    rw [hyv]; simp only [b, Option.elim_none, neg_dotProduct]; linarith
  have hx0 : 0 < x none := by linarith
  refine ⟨fun i => x (some i) / x none, fun i => div_nonneg (hx (some i)) hx0.le, ?_⟩
  rw [Fintype.sum_option] at hsum
  simp only [b, Option.elim_none, Option.elim_some, smul_neg] at hsum
  have hg : x none • g = ∑ i, x (some i) • a i := neg_add_eq_zero.1 hsum
  calc g = (x none)⁻¹ • (x none • g) := by rw [smul_smul, inv_mul_cancel₀ hx0.ne', one_smul]
    _ = ∑ i, (x (some i) / x none) • a i := by
      rw [hg, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]

/-- **Duality for lotteries.** Let `L` range over the lotteries on a finite set `X`. If every
lottery that gives each constraint `f i` an expectation of at least `r i` gives `g` an expectation
of at least `r₀`, then `g` lies above a non-negative combination of the `f i` plus a constant `c`,
and the same combination of the bounds `r i`, plus `c`, is at least `r₀`. -/
theorem lottery_dual {X : Type*} [Fintype ι] [Fintype X] (f : ι → X → K) (r : ι → K)
    (g : X → K) (r₀ : K)
    (h : ∀ L : X → K, (∀ x, 0 ≤ L x) → ∑ x, L x = 1 → (∀ i, r i ≤ ∑ x, L x * f i x) →
      r₀ ≤ ∑ x, L x * g x) :
    ∃ a : ι → K, 0 ≤ a ∧ ∃ c : K, (∀ x, ∑ i, a i * f i x + c ≤ g x) ∧
      r₀ ≤ ∑ i, a i * r i + c := by
  classical
  -- points `v : Option X → K`, with `v none` the scale `t` of an unnormalised lottery
  let A : Option X ⊕ (ι ⊕ Bool) → Option X → K := fun k => match k with
    | .inl o => Pi.single o 1
    | .inr (.inl i) => fun o => o.elim (-r i) (f i)
    | .inr (.inr true) => fun o => o.elim (-1) (fun _ => 1)
    | .inr (.inr false) => fun o => o.elim 1 (fun _ => -1)
  let G : Option X → K := fun o => o.elim (-r₀) g
  have hdot : ∀ (w v : Option X → K), w ⬝ᵥ v = w none * v none + ∑ x, w (some x) * v (some x) :=
    fun w v => by simp [dotProduct, Fintype.sum_option]
  have hcone : ∀ v : Option X → K, (∀ k, 0 ≤ A k ⬝ᵥ v) → 0 ≤ G ⬝ᵥ v := by
    intro v hv
    have hpos : ∀ o, 0 ≤ v o := fun o => by
      have := hv (.inl o); simpa [A, dotProduct, Pi.single_apply] using this
    have hs1 := hv (.inr (.inr true))
    have hs2 := hv (.inr (.inr false))
    simp only [A, hdot, Option.elim_none, Option.elim_some] at hs1 hs2
    have hsum : ∑ x, v (some x) = v none := by
      simp only [one_mul, mul_comm (-1 : K), mul_neg, mul_one,
        Finset.sum_neg_distrib] at hs1 hs2
      linarith
    rw [hdot]
    simp only [G, Option.elim_none, Option.elim_some]
    rcases (hpos none).lt_or_eq with ht | ht
    · set t := v none
      have hL := h (fun x => v (some x) / t) (fun x => div_nonneg (hpos _) ht.le)
        (by rw [← Finset.sum_div, hsum, div_self ht.ne'])
        (fun i => by
          have := hv (.inr (.inl i))
          simp only [A, hdot, Option.elim_none, Option.elim_some] at this
          change 0 ≤ -r i * t + _ at this
          have e : ∑ x, v (some x) / t * f i x = (∑ x, f i x * v (some x)) / t := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
          rw [e, le_div_iff₀ ht]; linarith)
      have e : ∑ x, v (some x) / t * g x = (∑ x, g x * v (some x)) / t := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e, le_div_iff₀ ht] at hL
      linarith
    · have h0 : ∀ x, v (some x) = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hpos (some y)).1
          (by rw [hsum, ← ht]) x (Finset.mem_univ x)
      simp [← ht, h0]
  obtain ⟨y, hy, hG⟩ := farkas A G hcone
  have hcoord : ∀ o, G o = ∑ k, y k * A k o := fun o => by
    rw [hG]; simp [Finset.sum_apply]
  refine ⟨fun i => y (.inr (.inl i)), fun i => hy _, y (.inr (.inr true)) - y (.inr (.inr false)),
    fun x => ?_, ?_⟩
  · have := hcoord (some x)
    simp only [G, A, Option.elim_some, Fintype.sum_sum_type, Fintype.sum_bool, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, mul_neg] at this
    have h0 : 0 ≤ y (.inl (some x)) := hy _
    linarith
  · have := hcoord none
    simp only [G, A, Option.elim_none, Fintype.sum_sum_type, Fintype.sum_bool, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_neg] at this
    have h0 : 0 ≤ y (.inl none) := hy _
    rw [Finset.sum_neg_distrib] at this
    simp only
    linarith

end Farkas
