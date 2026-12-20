/-
  Propositions 2, 3 and 4 of *The Ballot Polytope*
  (`notes/strategy/strategic-information/ballot-polytope.md`, Sections 2 to 4), in
  the linear regime: the value of a ballot is g · τ(b) for the gradient g, a
  linear function on the space E of count vectors, and S is the finite set of
  count vectors of the ballots. The ballot polytope is the convex hull of S;
  its vertices are the extreme points of the hull.

  * `IsUniqueMax g S s`: s is in S and every other point of S has a smaller
    value of g; a voter with gradient g has the unique best reply s.
  * `prop2_unique` (Proposition 2, part 1, the unique case): a unique best
    reply is a vertex. The points of the hull with value at least g(s) are s
    alone (`eq_of_unique`), since s together with the points of smaller value
    is a convex set containing S.
  * `prop2_not_vertex` (Proposition 2, part 2): a count vector that is not a
    vertex is a unique best reply for no gradient.
  * `prop4` (Proposition 4): if the count vectors are symmetric about c/2
    (`Sym S c`), the unique best reply for −g is c − s when that for g is s,
    so opposite voters add c together. `sym_of_reverse`: if a ballot and its
    reverse always add c, as the Equality Criterion asks, the count vectors
    are symmetric. `prop4_conv`: conversely, if the unique best replies for g
    and −g always add up to c, then with every vertex that is a unique best
    reply also c minus it is a count vector, and a vertex.

  The general case, for best replies that need not be unique:
  * `exists_vertices`, `convexHull_extremePoints`: the hull of a finite set is
    the hull of its vertices, and a nonempty finite set has one
    (`extremePoints_nonempty`); a point outside the hull of the others is a
    vertex (`ext_of_notMem`).
  * `isExtreme_best`: the hull of the best replies for g is a face of the
    polytope, so its vertices are vertices of the polytope.
  * `prop2_exists` (Proposition 2, part 1): some best reply is a vertex.
  * `prop2_tie` (Proposition 2, part 2): a best reply that is not a vertex has
    two different vertices among the best replies. `prop2_perturb`: some
    vertex v among the best replies for g is the unique best reply for
    g + ε k, for every ε > 0 and one k, so an arbitrarily small change of the
    gradient removes every other best reply. The change is of the gradient;
    whether it comes from a change of utilities or beliefs is not said here.
  * `prop2_vertex` (Proposition 2, part 3): every vertex is the unique best
    reply for some gradient. `separate`: a point outside the hull of finitely
    many points is separated from them by a linear function, in any real
    vector space (through a basis of their span and the geometric
    Hahn–Banach theorem in coordinates).
  * `hull_sym`: count vectors symmetric about c/2 have a centrally symmetric
    hull. `prop4_conv_sym` (Proposition 4, the converse for all vertices): if
    the unique best replies for g and −g always add up to c, then c minus a
    vertex is a vertex, and the polytope is centrally symmetric. The
    hypothesis speaks only of gradients with a unique best reply; at a
    gradient with several best replies, such as g = 0, the best ballots for g
    and −g do not all add up to one vector.
  * `prop3_voter`, `prop3` (Proposition 3): for two methods whose polytopes have
    the same vertices up to a factor k > 0, every voter with a unique best reply
    adds the same count vector under both up to k, so the strategic counts agree
    up to k, and with them the outcome and the poll, which do not see the factor.

  Not here: corners (best replies step by step on faces).
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace BallotPolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- s is the unique maximiser of g on S. -/
def IsUniqueMax (g : E →ₗ[ℝ] ℝ) (S : Finset E) (s : E) : Prop :=
  s ∈ S ∧ ∀ t ∈ S, t ≠ s → g t < g s

/-! ### Proposition 2 -/

lemma le_on_hull (g : E →ₗ[ℝ] ℝ) (S : Finset E) {M : ℝ} (hM : ∀ t ∈ S, g t ≤ M) {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) : g x ≤ M :=
  convexHull_min (fun t ht => hM t ht) (convex_halfSpace_le g.isLinear M) hx

/-- s with the points of smaller value is convex. -/
lemma convex_below (g : E →ₗ[ℝ] ℝ) (s : E) : Convex ℝ {x : E | x = s ∨ g x < g s} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hgs : a * g s + b * g s = g s := by rw [← add_mul, hab, one_mul]
  have hval : g (a • x + b • y) = a * g x + b * g y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    rw [hx, hy]
    exact Convex.combo_self hab s
  · rcases eq_or_lt_of_le hb with hb0 | hbpos
    · left
      have ha1 : a = 1 := by linarith
      rw [← hb0, ha1, zero_smul, add_zero, one_smul, hx]
    · right
      rw [hval, hx]
      have h1 : b * g y < b * g s := mul_lt_mul_of_pos_left hy hbpos
      linarith
  · rcases eq_or_lt_of_le ha with ha0 | hapos
    · left
      have hb1 : b = 1 := by linarith
      rw [← ha0, hb1, zero_smul, zero_add, one_smul, hy]
    · right
      rw [hval, hy]
      have h1 : a * g x < a * g s := mul_lt_mul_of_pos_left hx hapos
      linarith
  · right
    rw [hval]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [← ha0, hb1]
      linarith
    · have h1 : a * g x < a * g s := mul_lt_mul_of_pos_left hx hapos
      have h2 : b * g y ≤ b * g s := mul_le_mul_of_nonneg_left hy.le hb
      linarith

/-- The only point of the hull with value at least g(s) is s. -/
lemma eq_of_unique {g : E →ₗ[ℝ] ℝ} {S : Finset E} {s : E} (h : IsUniqueMax g S s) {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) (hgx : g s ≤ g x) : x = s := by
  have hsub : (S : Set E) ⊆ {x : E | x = s ∨ g x < g s} := fun t ht => by
    by_cases hts : t = s
    · exact Or.inl hts
    · exact Or.inr (h.2 t ht hts)
  rcases convexHull_min hsub (convex_below g s) hx with hxs | hlt
  · exact hxs
  · exact absurd hgx (not_le.mpr hlt)

/-- **Proposition 2, part 1.** A unique best reply is a vertex. -/
theorem prop2_unique {g : E →ₗ[ℝ] ℝ} {S : Finset E} {s : E} (h : IsUniqueMax g S s) :
    s ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
  have hle : ∀ t ∈ S, g t ≤ g s := fun t ht => by
    by_cases hts : t = s
    · rw [hts]
    · exact (h.2 t ht hts).le
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ h.1, fun x hx y hy hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
  have hgx := le_on_hull g S hle hx
  have hgy := le_on_hull g S hle hy
  have hval : g s = a * g x + b * g y := by
    rw [← hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hgs : a * g s + b * g s = g s := by rw [← add_mul, hab, one_mul]
  have hx' : g s ≤ g x := by
    by_contra hlt
    push Not at hlt
    have h1 : a * g x < a * g s := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * g y ≤ b * g s := mul_le_mul_of_nonneg_left hgy hb.le
    linarith
  have hy' : g s ≤ g y := by
    by_contra hlt
    push Not at hlt
    have h1 : b * g y < b * g s := mul_lt_mul_of_pos_left hlt hb
    have h2 : a * g x ≤ a * g s := mul_le_mul_of_nonneg_left hgx ha.le
    linarith
  exact ⟨eq_of_unique h hx hx', eq_of_unique h hy hy'⟩

/-- **Proposition 2, part 2.** A count vector that is not a vertex is the
    unique best reply for no gradient. -/
theorem prop2_not_vertex {S : Finset E} {s : E}
    (hs : s ∉ (convexHull ℝ (S : Set E)).extremePoints ℝ) (g : E →ₗ[ℝ] ℝ) :
    ¬ IsUniqueMax g S s := fun h => hs (prop2_unique h)

/-! ### Proposition 4 -/

/-- The count vectors are symmetric about c/2. -/
def Sym (S : Finset E) (c : E) : Prop := ∀ v ∈ S, c - v ∈ S

omit [Module ℝ E] in
/-- If a ballot and its reverse always add c, the count vectors are
    symmetric. -/
theorem sym_of_reverse {Bal : Type*} [DecidableEq E] (τ : Bal → E) (rev : Bal → Bal)
    (B : Finset Bal) (hB : ∀ b ∈ B, rev b ∈ B) {c : E} (hc : ∀ b, τ b + τ (rev b) = c) :
    Sym (B.image τ) c := by
  intro v hv
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  refine Finset.mem_image.mpr ⟨rev b, hB b hb, ?_⟩
  rw [← hc b]
  abel

/-- **Proposition 4.** On a symmetric set of count vectors, the unique best
    reply for −g is c − s when that for g is s: opposite voters add c. -/
theorem prop4 {S : Finset E} {c : E} (hS : Sym S c) {g : E →ₗ[ℝ] ℝ} {s : E}
    (h : IsUniqueMax g S s) : IsUniqueMax (-g) S (c - s) := by
  refine ⟨hS s h.1, fun t ht hts => ?_⟩
  have hct : c - t ≠ s := fun e => hts (by rw [← e]; abel)
  have := h.2 (c - t) (hS t ht) hct
  simp only [LinearMap.neg_apply, map_sub] at this ⊢
  linarith

/-- **Proposition 4, converse.** If the unique best replies for g and −g
    always add up to c, then with every unique best reply v also c − v is a
    count vector, and a vertex. -/
theorem prop4_conv {S : Finset E} {c : E}
    (hconv : ∀ (g : E →ₗ[ℝ] ℝ) s, IsUniqueMax g S s → ∃ s', IsUniqueMax (-g) S s' ∧ s + s' = c)
    {g : E →ₗ[ℝ] ℝ} {v : E} (h : IsUniqueMax g S v) :
    c - v ∈ S ∧ c - v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
  obtain ⟨s', hs', hsum⟩ := hconv g v h
  have : s' = c - v := by rw [← hsum]; abel
  subst this
  exact ⟨hs'.1, prop2_unique hs'⟩

/-! ### The vertices of the hull of a finite set -/

/-- A best reply: s is in S and no point of S has a larger value of g. -/
def IsMax (g : E →ₗ[ℝ] ℝ) (S : Finset E) (s : E) : Prop :=
  s ∈ S ∧ ∀ t ∈ S, g t ≤ g s

lemma IsUniqueMax.isMax {g : E →ₗ[ℝ] ℝ} {S : Finset E} {s : E} (h : IsUniqueMax g S s) :
    IsMax g S s :=
  ⟨h.1, fun t ht => by
    by_cases hts : t = s
    · rw [hts]
    · exact (h.2 t ht hts).le⟩

/-- A point of T outside the hull of the other points is a vertex of the
    hull of T. -/
lemma ext_of_notMem {T : Set E} {t : E} (ht : t ∈ T) (hn : t ∉ convexHull ℝ (T \ {t})) :
    t ∈ (convexHull ℝ T).extremePoints ℝ := by
  rcases (T \ {t}).eq_empty_or_nonempty with he | hne
  · have hT : T = {t} := by
      ext y
      refine ⟨fun hy => ?_, fun hy => (Set.mem_singleton_iff.mp hy) ▸ ht⟩
      by_contra hyt
      have : y ∈ T \ {t} := ⟨hy, hyt⟩
      rw [he] at this
      exact this
    rw [hT, convexHull_singleton, extremePoints_singleton]
    exact Set.mem_singleton t
  have hC : Convex ℝ (convexHull ℝ (T \ {t})) := convex_convexHull ℝ _
  have hT : convexHull ℝ T = ⋃ y ∈ convexHull ℝ (T \ {t}), segment ℝ t y := by
    rw [← convexJoin_singleton_left, ← convexHull_insert hne, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem ht]
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ T ht, ?_⟩
  rw [hT]
  intro x₁ hx₁ x₂ hx₂ hx
  obtain ⟨c₁, hc₁, hx₁⟩ := Set.mem_iUnion₂.mp hx₁
  obtain ⟨c₂, hc₂, hx₂⟩ := Set.mem_iUnion₂.mp hx₂
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx₁
  obtain ⟨p', q', hp', hq', hpq', rfl⟩ := hx₂
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hx
  obtain rfl : p = 1 - q := by linarith
  obtain rfl : p' = 1 - q' := by linarith
  set w := a * q + b * q' with hw
  have hw0 : 0 ≤ w := by positivity
  have key : w • t = (a * q) • c₁ + (b * q') • c₂ := by
    rw [hw]
    linear_combination (norm := module) -hx + hab • t
  rcases eq_or_lt_of_le hw0 with hw0' | hwpos
  · have hq0 : q = 0 := by nlinarith
    have hq0' : q' = 0 := by nlinarith
    subst hq0 hq0'
    simp
  · exfalso
    apply hn
    have hmem := hC hc₁ hc₂ (div_nonneg (by positivity) hwpos.le)
      (div_nonneg (by positivity) hwpos.le)
      (show a * q / w + b * q' / w = 1 by rw [← add_div, ← hw, div_self hwpos.ne'])
    convert hmem using 1
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul w⁻¹ (a * q), mul_smul w⁻¹ (b * q'), ← smul_add,
      ← key, smul_smul,
      inv_mul_cancel₀ hwpos.ne', one_smul]

/-- The hull of a finite set S is the hull of some T ⊆ S all of whose points
    are vertices. -/
lemma exists_vertices (S : Finset E) :
    ∃ T ⊆ S, convexHull ℝ (T : Set E) = convexHull ℝ (S : Set E) ∧
      ∀ t ∈ T, t ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
  classical
  obtain ⟨T, hTP, hmin⟩ := Finset.exists_min_image
    (S.powerset.filter fun T : Finset E => convexHull ℝ (T : Set E) = convexHull ℝ (S : Set E))
    Finset.card ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, rfl⟩⟩
  obtain ⟨hTS, hT⟩ := Finset.mem_filter.mp hTP
  refine ⟨T, Finset.mem_powerset.mp hTS, hT, fun t ht => ?_⟩
  rw [← hT]
  refine ext_of_notMem (Finset.mem_coe.mpr ht) fun hin => ?_
  have hsub : convexHull ℝ (T.erase t : Set E) = convexHull ℝ (T : Set E) := by
    refine le_antisymm (convexHull_mono (by simp)) (convexHull_min (fun y hy => ?_)
      (convex_convexHull ℝ _))
    by_cases hyt : y = t
    · rw [hyt, Finset.coe_erase]
      exact hin
    · exact subset_convexHull ℝ _ (by simp [hyt, Finset.mem_coe.mp hy])
  have := hmin (T.erase t) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((T.erase_subset t).trans (Finset.mem_powerset.mp hTS)),
      hsub.trans hT⟩)
  have := Finset.card_erase_lt_of_mem ht
  omega

/-- The hull of a finite set is the hull of its vertices. -/
lemma convexHull_extremePoints (S : Finset E) :
    convexHull ℝ ((convexHull ℝ (S : Set E)).extremePoints ℝ) = convexHull ℝ (S : Set E) := by
  obtain ⟨T, -, hT, hTv⟩ := exists_vertices S
  refine le_antisymm (convexHull_min extremePoints_subset (convex_convexHull ℝ _)) ?_
  have : convexHull ℝ (T : Set E) ⊆
      convexHull ℝ ((convexHull ℝ (S : Set E)).extremePoints ℝ) :=
    convexHull_mono fun t ht => hTv t ht
  rwa [hT] at this

/-- A nonempty finite set has a vertex. -/
lemma extremePoints_nonempty {S : Finset E} (hS : S.Nonempty) :
    ((convexHull ℝ (S : Set E)).extremePoints ℝ).Nonempty := by
  obtain ⟨T, -, hT, hTv⟩ := exists_vertices S
  have : (convexHull ℝ (T : Set E)).Nonempty := by
    rw [hT]
    exact (Finset.coe_nonempty.mpr hS).convexHull
  obtain ⟨t, ht⟩ := convexHull_nonempty_iff.mp this
  exact ⟨t, hTv t ht⟩

/-! ### Proposition 2, parts 1 and 2 in general -/

/-- s with the points of smaller value is convex, for a convex set K on
    which g is constant. -/
lemma convex_below_set (g : E →ₗ[ℝ] ℝ) {K : Set E} {M : ℝ} (hK : Convex ℝ K)
    (hKM : ∀ x ∈ K, g x = M) : Convex ℝ {x : E | x ∈ K ∨ g x < M} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hval : g (a • x + b • y) = a * g x + b * g y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hgs : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
  have hx' : g x ≤ M := by rcases hx with hx | hx; exacts [(hKM x hx).le, hx.le]
  have hy' : g y ≤ M := by rcases hy with hy | hy; exacts [(hKM y hy).le, hy.le]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (hK hx hy ha hb hab)
  · rcases eq_or_lt_of_le hb with hb0 | hbpos
    · have ha1 : a = 1 := by linarith
      left; rw [← hb0, ha1, zero_smul, add_zero, one_smul]; exact hx
    · right; rw [hval]; have := mul_lt_mul_of_pos_left hy hbpos; nlinarith
  · rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      left; rw [← ha0, hb1, zero_smul, zero_add, one_smul]; exact hy
    · right; rw [hval]; have := mul_lt_mul_of_pos_left hx hapos; nlinarith
  · right; rw [hval]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [← ha0, hb1]; linarith
    · have := mul_lt_mul_of_pos_left hx hapos; nlinarith

/-- The best replies of S for g. -/
noncomputable def best (g : E →ₗ[ℝ] ℝ) (S : Finset E) (M : ℝ) : Finset E := by
  classical exact S.filter fun t => g t = M

/-- The hull of the best replies is a face of the ballot polytope. -/
lemma isExtreme_best {g : E →ₗ[ℝ] ℝ} {S : Finset E} {M : ℝ} (hM : ∀ t ∈ S, g t ≤ M) :
    IsExtreme ℝ (convexHull ℝ (S : Set E)) (convexHull ℝ (best g S M : Set E)) := by
  classical
  have hFS : (best g S M : Set E) ⊆ S := by
    intro t ht; simp only [best, Finset.coe_filter, Set.mem_ofPred_eq] at ht; exact ht.1
  have hFM : ∀ x ∈ convexHull ℝ (best g S M : Set E), g x = M := by
    intro x hx
    refine convexHull_min (t := {x | g x = M}) (fun t ht => ?_) ?_ hx
    · simp only [best, Finset.coe_filter, Set.mem_ofPred_eq] at ht; exact ht.2
    · exact convex_hyperplane g.isLinear M
  have hK := convex_below_set g (convex_convexHull ℝ _) hFM
  have hSK : convexHull ℝ (S : Set E) ⊆ {x | x ∈ convexHull ℝ (best g S M : Set E) ∨ g x < M} :=
    convexHull_min (fun t ht => by
      rcases eq_or_lt_of_le (hM t ht) with h | h
      · left; exact subset_convexHull ℝ _ (by simp [best, h, Finset.mem_coe.mp ht])
      · right; exact h) hK
  refine ⟨convexHull_mono hFS, fun x₁ hx₁ x₂ hx₂ z hz hseg => ?_⟩
  have hg₁ := le_on_hull g S hM hx₁
  have hg₂ := le_on_hull g S hM hx₂
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have hgz := hFM _ hz
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hgz
  rcases hSK hx₁ with h | h
  · exact h
  · exfalso
    have h1 := mul_lt_mul_of_pos_left h ha
    have h2 := mul_le_mul_of_nonneg_left hg₂ hb.le
    have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith

/-- **Proposition 2, part 1.** Some best reply is a vertex. -/
theorem prop2_exists (g : E →ₗ[ℝ] ℝ) {S : Finset E} (hS : S.Nonempty) :
    ∃ s, IsMax g S s ∧ s ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
  classical
  obtain ⟨s₀, hs₀, hmax⟩ := S.exists_max_image g hS
  have hne : (best g S (g s₀)).Nonempty := ⟨s₀, by simp [best, hs₀]⟩
  obtain ⟨v, hv⟩ := extremePoints_nonempty hne
  have hvF : v ∈ best g S (g s₀) := Finset.mem_coe.mp (extremePoints_convexHull_subset hv)
  simp only [best, Finset.mem_filter] at hvF
  exact ⟨v, ⟨hvF.1, fun t ht => hvF.2 ▸ hmax t ht⟩,
    (isExtreme_best hmax).extremePoints_subset_extremePoints hv⟩

/-- **Proposition 2, part 2.** A best reply that is not a vertex has two
    different vertices among the best replies. -/
theorem prop2_tie {g : E →ₗ[ℝ] ℝ} {S : Finset E} {s : E} (h : IsMax g S s)
    (hs : s ∉ (convexHull ℝ (S : Set E)).extremePoints ℝ) :
    ∃ v w, v ≠ w ∧ IsMax g S v ∧ IsMax g S w ∧
      v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ ∧
      w ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
  classical
  obtain ⟨T, hTF, hT, hTv⟩ := exists_vertices (best g S (g s))
  have hface := isExtreme_best h.2
  have hvert : ∀ t ∈ T, IsMax g S t ∧ t ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
    intro t ht
    have htF := hTF ht
    simp only [best, Finset.mem_filter] at htF
    exact ⟨⟨htF.1, fun u hu => htF.2 ▸ h.2 u hu⟩,
      hface.extremePoints_subset_extremePoints (hTv t ht)⟩
  have hsT : s ∈ convexHull ℝ (T : Set E) := by
    rw [hT]; exact subset_convexHull ℝ _ (by simp [best, h.1])
  have hcard : 1 < T.card := by
    by_contra hle
    push Not at hle
    rcases Nat.lt_or_ge T.card 1 with h0 | h1
    · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h0
      rw [h0, Finset.coe_empty, convexHull_empty] at hsT
      exact hsT
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hle h1)
      rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hsT
      exact hs (hsT ▸ (hvert v (Finset.mem_singleton_self v)).2)
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hcard
  exact ⟨v, w, hvw, (hvert v hv).1, (hvert w hw).1, (hvert v hv).2, (hvert w hw).2⟩

/-! ### Proposition 2, part 3: separation -/

/-- A point outside the hull of a finite set T is separated from T by a
    linear function. The proof moves the finitely many points into a
    coordinate space through a basis of their span and uses the geometric
    Hahn–Banach theorem there. -/
lemma separate {T : Finset E} {v : E} (hv : v ∉ convexHull ℝ (T : Set E)) :
    ∃ k : E →ₗ[ℝ] ℝ, ∀ t ∈ T, k t < k v := by
  classical
  let W := Submodule.span ℝ (insert v (T : Set E))
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((T.finite_toSet).insert v)
  let e := (Module.finBasis ℝ W).equivFun
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend e.toLinearMap
  have hψW : ∀ x (hx : x ∈ W), ψ x = e ⟨x, hx⟩ := fun x hx => by
    have := LinearMap.congr_fun hψ ⟨x, hx⟩
    simpa using this
  have hsubW : convexHull ℝ (T : Set E) ⊆ W :=
    convexHull_min (fun t ht => Submodule.subset_span (Set.mem_insert_of_mem _ ht))
      (Submodule.convex W)
  have hvW : v ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hnot : ψ v ∉ convexHull ℝ (ψ '' (T : Set E)) := by
    rw [← LinearMap.image_convexHull]
    rintro ⟨x, hx, hxv⟩
    rw [hψW x (hsubW hx), hψW v hvW] at hxv
    have hxv' : x = v := by simpa using congrArg Subtype.val (e.injective hxv)
    exact hv (hxv' ▸ hx)
  have hclosed : IsClosed (convexHull ℝ (ψ '' (T : Set E))) :=
    ((T.finite_toSet.image ψ).isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hnot
  refine ⟨(f : _ →ₗ[ℝ] ℝ) ∘ₗ ψ, fun t ht => ?_⟩
  have := hf (ψ t) (subset_convexHull ℝ _ ⟨t, ht, rfl⟩)
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
  linarith

/-- A vertex lies outside the hull of the other count vectors. -/
lemma notMem_hull_erase [DecidableEq E] {S : Finset E} {v : E}
    (hv : v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ) :
    v ∉ convexHull ℝ ((S.erase v : Finset E) : Set E) := by
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at hv
  refine fun h => hv.2 (convexHull_mono ?_ h)
  rw [Finset.coe_erase]
  exact Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)

/-- **Proposition 2, part 3.** Every vertex is the unique best reply for some
    gradient. -/
theorem prop2_vertex {S : Finset E} {v : E}
    (hv : v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ) :
    ∃ g : E →ₗ[ℝ] ℝ, IsUniqueMax g S v := by
  classical
  obtain ⟨k, hk⟩ := separate (notMem_hull_erase hv)
  exact ⟨k, Finset.mem_coe.mp (extremePoints_convexHull_subset hv), fun t ht hts =>
    hk t (Finset.mem_erase.mpr ⟨hts, ht⟩)⟩

/-- **Proposition 2, part 2, the slight change.** If the best replies for g
    are not unique, some vertex v among them is the unique best reply for
    g + ε k, for every ε > 0, with the same k: an arbitrarily small change of
    the gradient leaves v alone, and every other ballot, a best reply that is
    not a vertex included, stops being a best reply. -/
theorem prop2_perturb (g : E →ₗ[ℝ] ℝ) {S : Finset E} (hS : S.Nonempty) :
    ∃ v, IsMax g S v ∧ ∃ k : E →ₗ[ℝ] ℝ, ∀ ε : ℝ, 0 < ε → IsUniqueMax (g + ε • k) S v := by
  obtain ⟨v, hvmax, hvert⟩ := prop2_exists g hS
  obtain ⟨k, hk⟩ := prop2_vertex hvert
  refine ⟨v, hvmax, k, fun ε hε => ⟨hvmax.1, fun t ht hts => ?_⟩⟩
  have h1 := hvmax.2 t ht
  have h2 := hk.2 t ht hts
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  nlinarith

/-! ### Proposition 4: central symmetry of the polytope -/

/-- A set of count vectors symmetric about c/2 has a centrally symmetric
    hull. -/
theorem hull_sym {S : Finset E} {c : E} (hS : Sym S c) {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) : c - x ∈ convexHull ℝ (S : Set E) := by
  have hconv : Convex ℝ {x : E | c - x ∈ convexHull ℝ (S : Set E)} := by
    intro x hx y hy a b ha hb hab
    have := convex_convexHull ℝ (S : Set E) hx hy ha hb hab
    simp only [Set.mem_ofPred_eq]
    convert this using 1
    linear_combination (norm := module) -hab • c
  exact convexHull_min (t := {x : E | c - x ∈ convexHull ℝ (S : Set E)})
    (fun v hv => subset_convexHull ℝ _ (hS v hv)) hconv hx

/-- **Proposition 4, the converse for all vertices.** If the unique best
    replies for g and −g always add up to c, then c minus a vertex is a
    vertex, and the ballot polytope is centrally symmetric. -/
theorem prop4_conv_sym {S : Finset E} {c : E}
    (hconv : ∀ (g : E →ₗ[ℝ] ℝ) s, IsUniqueMax g S s → ∃ s', IsUniqueMax (-g) S s' ∧ s + s' = c) :
    (∀ v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ,
        c - v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ) ∧
      ∀ x ∈ convexHull ℝ (S : Set E), c - x ∈ convexHull ℝ (S : Set E) := by
  have hvert : ∀ v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ,
      c - v ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := fun v hv => by
    obtain ⟨g, hg⟩ := prop2_vertex hv
    exact (prop4_conv hconv hg).2
  refine ⟨hvert, fun x hx => ?_⟩
  rw [← convexHull_extremePoints S] at hx ⊢
  have hconv' : Convex ℝ {x : E | c - x ∈ convexHull ℝ
      ((convexHull ℝ (S : Set E)).extremePoints ℝ)} := by
    intro x hx y hy a b ha hb hab
    have := convex_convexHull ℝ _ hx hy ha hb hab
    simp only [Set.mem_ofPred_eq]
    convert this using 1
    linear_combination (norm := module) -hab • c
  exact convexHull_min (t := {x : E | c - x ∈ convexHull ℝ
      ((convexHull ℝ (S : Set E)).extremePoints ℝ)})
    (fun v hv => subset_convexHull ℝ _ (hvert v hv)) hconv' hx

/-! ### Proposition 3 -/

open scoped Pointwise

/-- If the vertices of T's polytope are k times those of S's, so are the polytopes. -/
lemma hull_smul {S T : Finset E} {k : ℝ} (hv : (convexHull ℝ (T : Set E)).extremePoints ℝ =
    k • (convexHull ℝ (S : Set E)).extremePoints ℝ) :
    convexHull ℝ (T : Set E) = k • convexHull ℝ (S : Set E) := by
  rw [← convexHull_extremePoints T, hv, convexHull_smul, convexHull_extremePoints]

/-- **Proposition 3, one voter.** Two methods whose ballot polytopes have the same vertices up to a
factor k > 0: the unique best reply under the first, times k, is the unique best reply under the
second. -/
theorem prop3_voter {S T : Finset E} {k : ℝ} (hk : 0 < k)
    (hv : (convexHull ℝ (T : Set E)).extremePoints ℝ =
      k • (convexHull ℝ (S : Set E)).extremePoints ℝ) {g : E →ₗ[ℝ] ℝ} {s : E}
    (h : IsUniqueMax g S s) : IsUniqueMax g T (k • s) := by
  have hks : k • s ∈ (convexHull ℝ (T : Set E)).extremePoints ℝ := by
    rw [hv]; exact Set.smul_mem_smul_set (prop2_unique h)
  refine ⟨by exact_mod_cast extremePoints_convexHull_subset hks, fun t ht hne => ?_⟩
  by_contra hle
  have htT : t ∈ convexHull ℝ (T : Set E) := subset_convexHull ℝ _ ht
  rw [hull_smul hv] at htT
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 htT
  refine hne ?_
  rw [eq_of_unique h hx ?_]
  rw [not_lt, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_left hle hk

lemma IsUniqueMax.eq {S : Finset E} {g : E →ₗ[ℝ] ℝ} {s t : E} (hs : IsUniqueMax g S s)
    (ht : IsUniqueMax g S t) : s = t := by
  by_contra hne
  exact lt_asymm (hs.2 t ht.1 (Ne.symm hne)) (ht.2 s hs.1 hne)

/-- **Proposition 3.** Voters v with weights w and gradients g v, each with a unique best reply under both
methods: every voter adds the same count vector under both, up to the factor; so do all together; and
whatever is read off the count without regard to a positive factor, such as the outcome or the belief
about the shares that the poll reports, is the same. -/
theorem prop3 {V O : Type*} [Fintype V] {S T : Finset E} {k : ℝ} (hk : 0 < k)
    (hv : (convexHull ℝ (T : Set E)).extremePoints ℝ =
      k • (convexHull ℝ (S : Set E)).extremePoints ℝ) (w : V → ℝ) {g : V → E →ₗ[ℝ] ℝ}
    {s t : V → E} (hs : ∀ v, IsUniqueMax (g v) S (s v)) (ht : ∀ v, IsUniqueMax (g v) T (t v)) :
    (∀ v, t v = k • s v) ∧ ∑ v, w v • t v = k • ∑ v, w v • s v ∧
      ∀ F : E → O, (∀ r : ℝ, 0 < r → ∀ x, F (r • x) = F x) →
        F (∑ v, w v • t v) = F (∑ v, w v • s v) := by
  have h1 : ∀ v, t v = k • s v := fun v => (ht v).eq (prop3_voter hk hv (hs v))
  have h2 : ∑ v, w v • t v = k • ∑ v, w v • s v := by
    rw [smul_sum]
    exact sum_congr rfl fun v _ => by rw [h1 v, smul_comm]
  exact ⟨h1, h2, fun F hF => by rw [h2, hF k hk]⟩

end BallotPolytope
