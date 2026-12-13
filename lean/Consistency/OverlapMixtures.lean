module

public import Mathlib
public import Consistency.OverlapCovers
public import Consistency.RationalPolytope

@[expose] public section

/-!
# Every empirical model is a mixture of descents

*Covers and Division* (`notes/consistency/covers-and-division.md`), Section 3: Proposition 3 (3) and the
corollary, part 1 "only if" and part 3, for any finite scenario in the frame of `Scenarios.lean`,
with the covers and descents of `OverlapCovers.lean`.

The empirical models are the points of a polytope with rational data (`modelA`, `modelB`): one
coordinate for each context and local assignment, the equations that each context adds up to one,
that two contexts have the same marginal on their intersection, and that an assignment that is not
admissible, or not a restriction of a global one, has probability zero; and non-negativity. A point
of this polytope is a model (`model_of_mem`), and a model is a point (`mem_of_model`). Each context
adds up to one, so the polytope has no direction of recession.

* `mixture_rat` : every empirical model is a mixture of empirical models with rational
  probabilities, by `RationalPolytope.mem_convexHull_rat`. The note argues through the vertices of
  the polytope; the proof here needs no vertices.
* `prop3_3` (**Proposition 3 (3)**): every empirical model is a mixture of descents of sections of
  covers of the graph of overlaps, all with the same number k of copies (a common denominator of
  the rational models), by `OverlapCovers.exists_section`.
* `section_of_model` (**the corollary, part 1, "only if"**): if the scenario has an empirical
  model, some finite cover of its graph of overlaps has a section.
* `no_section_of_level1` (**the corollary, part 3**): at level 1 no finite cover has a section.

Not here: part 2 of the corollary (a group acting freely on a cover).
-/

open Finset Scenarios OverlapCovers

namespace OverlapMixtures

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

/-- The coordinates: a context and a local assignment. -/
abbrev Coord (S : Scenario V O) := S.ctx × Loc V O

/-- The equations: one for the total of each context, one for each pair of contexts and value on
their intersection, one for each coordinate (forcing zero where the assignment is not allowed). -/
abbrev Eqn (S : Scenario V O) := S.ctx ⊕ (S.ctx × S.ctx × Loc V O) ⊕ Coord S

/-- An assignment `ρ` of the context `c` that a model must not use. -/
def Bad (S : Scenario V O) (c : Finset V) (ρ : Loc V O) : Prop :=
  ¬ (S.adm c ρ ∧ ∃ f, ρ = ofGlobal c f)

open Classical in
/-- The coefficients of the equations. -/
noncomputable def modelA (S : Scenario V O) : Eqn S → Coord S → ℚ
  | .inl c, p => if p.1 = c then 1 else 0
  | .inr (.inl (c, c', τ)), p =>
      (if p.1 = c ∧ restr ((c : Finset V) ∩ c') p.2 = τ then 1 else 0)
        - (if p.1 = c' ∧ restr ((c : Finset V) ∩ c') p.2 = τ then 1 else 0)
  | .inr (.inr q), p => if p = q ∧ Bad S q.1 q.2 then 1 else 0

/-- The right-hand sides. -/
def modelB (S : Scenario V O) : Eqn S → ℚ
  | .inl _ => 1
  | .inr _ => 0

/-- The model of a point: zero away from the contexts. -/
noncomputable def toModel (S : Scenario V O) (x : Coord S → ℝ) : Finset V → Loc V O → ℝ :=
  fun c ρ => if h : c ∈ S.ctx then x (⟨c, h⟩, ρ) else 0

/-- The point of a model. -/
def ofModel (S : Scenario V O) (e : Finset V → Loc V O → ℝ) : Coord S → ℝ :=
  fun p => e p.1 p.2

omit [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] in
lemma cast_ite01 (P : Prop) [Decidable P] : ((if P then 1 else 0 : ℚ) : ℝ) = if P then 1 else 0 := by
  split_ifs <;> simp

lemma sum_inl (S : Scenario V O) (x : Coord S → ℝ) (c : S.ctx) :
    ∑ p, (modelA S (.inl c) p : ℝ) * x p = ∑ ρ, x (c, ρ) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp [modelA]
  · intro b _ hb; simp [modelA, hb]
  · simp

lemma sum_compat (S : Scenario V O) (x : Coord S → ℝ) (c c' : S.ctx) (τ : Loc V O) :
    ∑ p, (modelA S (.inr (.inl (c, c', τ))) p : ℝ) * x p
      = marg (fun ρ => x (c, ρ)) ((c : Finset V) ∩ c') τ
        - marg (fun ρ => x (c', ρ)) ((c : Finset V) ∩ c') τ := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [marg, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hr : restr ((c : Finset V) ∩ c') ρ = τ
  · simp only [modelA, hr, and_true, Rat.cast_sub, cast_ite01, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [modelA, hr]

open Classical in
lemma sum_bad (S : Scenario V O) (x : Coord S → ℝ) (q : Coord S) :
    ∑ p, (modelA S (.inr (.inr q)) p : ℝ) * x p = if Bad S q.1 q.2 then x q else 0 := by
  rw [Finset.sum_eq_single q (fun p _ hp => by simp [modelA, hp]) (by simp)]
  by_cases hb : Bad S q.1 q.2 <;> simp [modelA, hb]

open Classical in
/-- A point of the polytope is an empirical model. -/
theorem model_of_mem (S : Scenario V O) (x : Coord S → ℝ)
    (hx : x ∈ RationalPolytope.poly (modelA S) (modelB S)) : Model S (toModel S x) where
  nonneg c ρ := by unfold toModel; split_ifs <;> simp [hx.1]
  total c hc := by
    have := hx.2 (.inl ⟨c, hc⟩)
    rw [sum_inl] at this
    simpa [toModel, hc, modelB] using this
  supp c hc ρ hρ := by
    by_contra hb
    have hb' : Bad S c ρ := hb
    have := hx.2 (.inr (.inr (⟨c, hc⟩, ρ)))
    rw [sum_bad] at this
    simp only [hb', ite_true, modelB, Rat.cast_zero] at this
    exact hρ (by simp [toModel, hc, this])
  compat c hc c' hc' τ := by
    have := hx.2 (.inr (.inl (⟨c, hc⟩, ⟨c', hc'⟩, τ)))
    rw [sum_compat] at this
    simp only [modelB, Rat.cast_zero, sub_eq_zero] at this
    have e1 : toModel S x c = fun ρ => x (⟨c, hc⟩, ρ) := funext fun ρ => by simp [toModel, hc]
    have e2 : toModel S x c' = fun ρ => x (⟨c', hc'⟩, ρ) := funext fun ρ => by simp [toModel, hc']
    rw [e1, e2]
    exact this

open Classical in
/-- An empirical model is a point of the polytope. -/
theorem mem_of_model (S : Scenario V O) {e : Finset V → Loc V O → ℝ} (he : Model S e) :
    ofModel S e ∈ RationalPolytope.poly (modelA S) (modelB S) := by
  refine ⟨fun p => he.nonneg _ _, ?_⟩
  rintro (c | ⟨c, c', τ⟩ | q)
  · rw [sum_inl]; simpa [ofModel, modelB] using he.total c c.2
  · rw [sum_compat]; simpa [ofModel, modelB, sub_eq_zero] using he.compat c c.2 c' c'.2 τ
  · rw [sum_bad]
    split_ifs with hb
    · show e q.1 q.2 = ((0 : ℚ) : ℝ)
      by_contra h0
      push_cast at h0
      exact hb (he.supp q.1 q.1.2 q.2 h0)
    · simp [modelB]

/-- The polytope has no direction of recession: each context adds up to one. -/
lemma no_recession (S : Scenario V O) (d : Coord S → ℝ)
    (hd : ∀ k, ∑ p, (modelA S k p : ℝ) * d p = 0) (h0 : ∀ p, 0 ≤ d p) : d = 0 := by
  funext ⟨c, ρ⟩
  have := hd (.inl c)
  rw [sum_inl] at this
  exact (Finset.sum_eq_zero_iff_of_nonneg fun ρ _ => h0 (c, ρ)).1 this ρ (Finset.mem_univ _)

/-- **Every empirical model is a mixture of empirical models with rational probabilities.** -/
theorem mixture_rat (S : Scenario V O) {e : Finset V → Loc V O → ℝ} (he : Model S e) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (z : J → Coord S → ℝ), (∀ j, 0 ≤ w j) ∧
      ∑ j, w j = 1 ∧ (∀ j, Model S (toModel S (z j))) ∧
      (∀ j p, ∃ r : ℚ, 0 ≤ r ∧ z j p = r) ∧
      ∀ c ∈ S.ctx, ∀ ρ, e c ρ = ∑ j, w j * toModel S (z j) c ρ := by
  have hx := RationalPolytope.mem_convexHull_rat (modelA S) (modelB S) (no_recession S)
    (ofModel S e) (mem_of_model S he)
  obtain ⟨J, hJ, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx
  refine ⟨J, hJ, w, z, hw0, hw1, fun j => model_of_mem S (z j) (hz j).1, fun j p => ?_,
    fun c hc ρ => ?_⟩
  · obtain ⟨r, hr⟩ := (hz j).2 p
    exact ⟨r, by have := (hz j).1.1 p; rw [hr] at this; exact_mod_cast this, hr⟩
  · have := congrFun hsum (⟨c, hc⟩, ρ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofModel] at this
    simp [toModel, hc, this]

/-- Rationals with a common denominator: `r * k` is a natural number for every `r` of a finite
family of non-negative rationals, with `k` the product of their denominators. -/
lemma common_denominator {J : Type*} [Fintype J] (r : J → ℚ) (hr : ∀ j, 0 ≤ r j) :
    ∃ k : ℕ, 0 < k ∧ ∀ j, ∃ m : ℕ, (r j : ℝ) * k = m := by
  classical
  refine ⟨∏ j, (r j).den, Finset.prod_pos fun j _ => (r j).den_pos, fun j => ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ j)
  refine ⟨(r j).num.toNat * t, ?_⟩
  have hnum : ((r j).num.toNat : ℝ) = ((r j).num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (hr j))
  rw [ht]
  push_cast
  rw [hnum]
  have : (r j : ℝ) * ((r j).den : ℝ) = ((r j).num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num (r j)
  rw [← mul_assoc, this]

/-- **Proposition 3 (3).** Every empirical model is a mixture of descents of sections of finite
covers of the graph of overlaps, all with the same number `k` of copies. -/
theorem prop3_3 (S : Scenario V O) {e : Finset V → Loc V O → ℝ} (he : Model S e) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (k : ℕ) (_ : NeZero k)
      (X : J → Cover V k) (val ov : J → Finset V → Fin k → Loc V O),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, IsSection S (X j) (val j) (ov j)) ∧
      ∀ c ∈ S.ctx, ∀ ρ, e c ρ = ∑ j, w j * descent k (val j) c ρ := by
  classical
  obtain ⟨J, hJ, w, z, hw0, hw1, hz, hrat, hsum⟩ := mixture_rat S he
  choose r hr0 hr using hrat
  obtain ⟨k, hk, hkm⟩ := common_denominator (fun q : J × Coord S => r q.1 q.2)
    (fun q => hr0 q.1 q.2)
  have : NeZero k := ⟨hk.ne'⟩
  have hsec : ∀ j, ∃ X : Cover V k, ∃ val ov : Finset V → Fin k → Loc V O,
      IsSection S X val ov ∧ ∀ c ∈ S.ctx, ∀ ρ, descent k val c ρ = toModel S (z j) c ρ :=
    fun j => exists_section (hz j) fun c hc ρ => by
      obtain ⟨m, hm⟩ := hkm (j, (⟨c, hc⟩, ρ))
      exact ⟨m, by simp only [toModel, hc, dite_true, hr]; exact hm⟩
  choose X val ov hXs hXd using hsec
  refine ⟨J, hJ, w, k, this, X, val, ov, hw0, hw1, hXs, fun c hc ρ => ?_⟩
  rw [hsum c hc ρ]
  exact Finset.sum_congr rfl fun j _ => by rw [hXd j c hc ρ]

/-- **The corollary, part 1, "only if".** A scenario with an empirical model has a finite cover of
its graph of overlaps with a section. -/
theorem section_of_model (S : Scenario V O) (h : ∃ e, Model S e) :
    ∃ k : ℕ, 0 < k ∧ ∃ X : Cover V k, ∃ val ov : Finset V → Fin k → Loc V O,
      IsSection S X val ov := by
  obtain ⟨e, he⟩ := h
  obtain ⟨J, hJ, w, k, hk, X, val, ov, -, hw1, hXs, -⟩ := prop3_3 S he
  obtain ⟨j⟩ : Nonempty J := by
    by_contra hJe
    rw [not_nonempty_iff] at hJe
    simp at hw1
  exact ⟨k, Nat.pos_of_ne_zero (NeZero.ne k), X j, val j, ov j, hXs j⟩

/-- **The corollary, part 3.** At level 1 no finite cover of the graph of overlaps has a
section. -/
theorem no_section_of_level1 (S : Scenario V O) (h : Level1 S) {k : ℕ} [NeZero k] (X : Cover V k)
    (val ov : Finset V → Fin k → Loc V O) : ¬ IsSection S X val ov :=
  fun hs => h (model_of_section hs)

end OverlapMixtures
