module

public import Mathlib
public import Consent.Farkas

@[expose] public section

/-!
# Rational points of a rational polytope

A tool for *Covers and Division* (`notes/consistency/covers-and-division.md`, Section 3, Proposition 3 (3)):
the empirical models form a polytope given by linear equations with rational coefficients and
non-negativity, and every model is a mixture of models with rational probabilities.

The setting: finitely many coordinates `ι`, finitely many equations `∑ i, A k i * x i = b k` with
rational `A` and `b`, and `x ≥ 0` (`poly A b`). The polytope is assumed to have no direction of
recession, that is, no non-zero `d ≥ 0` with `A d = 0` (`hb`), which holds for bounded polytopes
and in particular when the coordinates are split into blocks each of which adds up to one.

* **Rational solutions** (`exists_rat_solution`). If the equations have a real solution supported
  on a set of coordinates, they have a rational one supported on the same set. This is Farkas'
  lemma over `ℚ` (`Farkas.farkas`): a rational certificate of insolvability would contradict the
  real solution.
* **Every point is a mixture of rational points** (`mem_convexHull_rat`). By induction on the
  number of non-zero coordinates: if a non-zero `d` with `A d = 0` is supported where `x` is,
  moving from `x` along `d` and along `−d` to the boundary gives two points with fewer non-zero
  coordinates whose mixture is `x`; if there is none, the rational solution with the support of
  `x` is `x` itself.

The usual proof goes through the vertices, which are rational because they are the unique
solutions of rational systems; the induction here avoids naming them.
-/

open Finset

namespace RationalPolytope

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The polytope `x ≥ 0`, `A x = b`, for rational `A` and `b`. -/
def poly (A : κ → ι → ℚ) (b : κ → ℚ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ k, ∑ i, (A k i : ℝ) * x i = b k}

/-- The points with rational coordinates. -/
def ratPts : Set (ι → ℝ) := {x | ∀ i, ∃ r : ℚ, x i = r}

/-- **Rational solutions.** If `A x = b` has a real solution vanishing outside `S`, it has a
rational one vanishing outside `S`. -/
theorem exists_rat_solution (A : κ → ι → ℚ) (b : κ → ℚ) (S : Set ι) (x : ι → ℝ)
    (hx : ∀ k, ∑ i, (A k i : ℝ) * x i = b k) (hS : ∀ i, i ∉ S → x i = 0) :
    ∃ q : ι → ℚ, (∀ k, ∑ i, A k i * q i = b k) ∧ ∀ i, i ∉ S → q i = 0 := by
  classical
  -- generators: the columns of `S` with both signs
  let a : S × Bool → κ → ℚ := fun p k => (if p.2 then 1 else -1) * A k p.1
  have hcol : ∀ v : κ → ℚ, (∀ p, 0 ≤ a p ⬝ᵥ v) → ∀ i ∈ S, ∑ k, A k i * v k = 0 := by
    intro v hv i hi
    have h1 := hv (⟨i, hi⟩, true)
    have h2 := hv (⟨i, hi⟩, false)
    simp only [a, dotProduct, ite_true, one_mul, Bool.false_eq_true, ite_false, neg_mul,
      Finset.sum_neg_distrib, neg_nonneg] at h1 h2
    linarith
  obtain ⟨w, hw, hb⟩ := Farkas.farkas a b (fun v hv => by
    -- `b ⬝ v = 0`, computed over the reals from the real solution
    have hzero : ((b ⬝ᵥ v : ℚ) : ℝ) = 0 := by
      simp only [dotProduct, Rat.cast_sum, Rat.cast_mul]
      simp_rw [← hx]
      rw [Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _, Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ S
      · have := hcol v hv i hi
        have e : ∑ k, (A k i : ℝ) * x i * (v k : ℝ) = x i * ((∑ k, A k i * v k : ℚ) : ℝ) := by
          push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e, this]; simp
      · simp [hS i hi]
    exact le_of_eq (by exact_mod_cast hzero.symm))
  refine ⟨fun i => if hi : i ∈ S then w (⟨i, hi⟩, true) - w (⟨i, hi⟩, false) else 0,
    fun k => ?_, fun i hi => by simp [hi]⟩
  have hk := congrFun hb k
  simp only [Finset.sum_apply, a, Fintype.sum_prod_type, Fintype.sum_bool,
    ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul] at hk
  rw [hk, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S)]
  have h0 : ∑ i : {i // i ∉ S}, A k i * (if hi : (i : ι) ∈ S then
      w (⟨i, hi⟩, true) - w (⟨i, hi⟩, false) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [i.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.2, dite_true, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Every point is a mixture of rational points.** If no non-zero `d ≥ 0` has `A d = 0`, every
point of the polytope `x ≥ 0`, `A x = b` lies in the convex hull of its rational points. -/
theorem mem_convexHull_rat (A : κ → ι → ℚ) (b : κ → ℚ)
    (hb : ∀ d : ι → ℝ, (∀ k, ∑ i, (A k i : ℝ) * d i = 0) → (∀ i, 0 ≤ d i) → d = 0)
    (x : ι → ℝ) (hx : x ∈ poly A b) : x ∈ convexHull ℝ (poly A b ∩ ratPts) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (univ.filter fun i => x i ≠ 0).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  obtain ⟨hx0, hxA⟩ := hx
  by_cases hd : ∃ d : ι → ℝ, d ≠ 0 ∧ (∀ k, ∑ i, (A k i : ℝ) * d i = 0) ∧ ∀ i, x i = 0 → d i = 0
  · obtain ⟨d, hd0, hdA, hdS⟩ := hd
    -- moving along `d` (or `−d`) until a coordinate of `x` reaches zero
    have step : ∀ e : ι → ℝ, e ≠ 0 → (∀ k, ∑ i, (A k i : ℝ) * e i = 0) →
        (∀ i, x i = 0 → e i = 0) → ∃ t : ℝ, 0 < t ∧ x + t • e ∈ poly A b ∧
          (univ.filter fun i => (x + t • e) i ≠ 0).card < n := by
      intro e he0 heA heS
      have hneg : (univ.filter fun i => e i < 0).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
        exact he0 (hb e heA fun i => not_lt.1 (hne (Finset.mem_univ i)))
      obtain ⟨i₁, hi₁, hmin⟩ := Finset.exists_min_image _ (fun i => x i / -e i) hneg
      have he₁ : e i₁ < 0 := (Finset.mem_filter.1 hi₁).2
      have hx₁ : 0 < x i₁ := lt_of_le_of_ne (hx0 i₁) fun h => he₁.ne (heS i₁ h.symm)
      refine ⟨x i₁ / -e i₁, div_pos hx₁ (neg_pos.2 he₁), ⟨fun i => ?_, fun k => ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases lt_or_ge (e i) 0 with h | h
        · have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
          rw [le_div_iff₀ (neg_pos.2 h)] at this
          nlinarith [this]
        · exact add_nonneg (hx0 i) (mul_nonneg (div_pos hx₁ (neg_pos.2 he₁)).le h)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        rw [hxA k]
        have : ∑ i, (A k i : ℝ) * (x i₁ / -e i₁ * e i) = x i₁ / -e i₁ * ∑ i, (A k i : ℝ) * e i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, heA k, mul_zero, add_zero]
      · rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨i₁, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul] at hi ⊢
          intro h0; exact hi (by simp [h0, heS i h0])
        · simp [hx₁.ne']
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, not_not]
          rw [div_neg, neg_mul, div_mul_cancel₀ _ he₁.ne, add_neg_cancel]
    obtain ⟨t₁, ht₁, hy, hyc⟩ := step d hd0 hdA hdS
    obtain ⟨t₂, ht₂, hz, hzc⟩ := step (-d) (neg_ne_zero.2 hd0)
      (fun k => by simp [Finset.sum_neg_distrib, hdA k]) (fun i h => by simp [hdS i h])
    have hY := ih _ hyc _ hy rfl
    have hZ := ih _ hzc _ hz rfl
    have hconv := convex_convexHull ℝ (poly A b ∩ ratPts) hY hZ
      (div_pos ht₂ (add_pos ht₁ ht₂)).le (div_pos ht₁ (add_pos ht₁ ht₂)).le
      (by field_simp; ring)
    convert hconv using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    field_simp
    ring
  · -- no direction inside the support: `x` is the rational solution with its support
    push Not at hd
    obtain ⟨q, hqA, hqS⟩ := exists_rat_solution A b {i | x i ≠ 0} x hxA
      (fun i hi => by simpa using hi)
    have hxq : x = fun i => (q i : ℝ) := by
      by_contra hne
      have h1 : x - (fun i => (q i : ℝ)) ≠ 0 := sub_ne_zero.2 hne
      obtain ⟨i, hi0, hi⟩ := hd (x - fun i => (q i : ℝ)) h1 (fun k => by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hxA k]
        have := congrArg (fun r : ℚ => (r : ℝ)) (hqA k)
        push_cast at this
        rw [this, sub_self])
      exact hi (by simp [hi0, hqS i (by simpa using hi0)])
    exact subset_convexHull ℝ _ ⟨⟨hx0, hxA⟩, fun i => ⟨q i, by rw [hxq]⟩⟩

end RationalPolytope
