/-
  Loops and their covers in the frame of `Scenarios.lean` (*Four Levels of Obstruction in Social
  Choice*, Section 2, "A converse on loops"; *Covers and Division*, the corollary).

  A loop of length N ≥ 3 with relations `R i` (of period N) as a scenario (`scen`): the variables
  are `ZMod N`, the contexts the edges {i, i + 1} (`edge`), and an assignment on an edge is
  admissible when its two values are related by `R i`. Its k-fold cover is the loop of length
  k · N with the relations `Covers.Cover R N`, and the deck group ℤ/k
  (`Multiplicative (ZMod k)`) acts by moving every variable by N (`deck`).

  Bridges to the loop encoding of `Covers.lean` and `CoversDecomp.lean`:
  * `global_iff_section`: the scenario has a global section exactly when the loop has one in
    the sense of `Loops.Section`;
  * `model_toPair`, `model_ofPair`, `model_iff`: its empirical models correspond to the models
    of `CoversDecomp.Model` (distributions on the pairs of each context with equal marginals on
    shared variables); full compatibility reduces to these marginals because contexts are pairs
    (`GSScenario.compat_of_pairs`).

  The corollary of *Covers and Division* in the frame:
  * `level1_iff`, `level2_iff`: the levels of the loop scenario in the loop encoding;
  * `model_iff_cover`: the loop scenario has an empirical model exactly when the scenario of
    some finite cover has a global section;
  * `cover_level3`: if the loop scenario is at level 2, the scenario of a finite cover is at
    level 3 relative to its deck group;
  * `cover_division`: and division (Proposition 1) gives a symmetric, non-contextual empirical
    model of that cover with no symmetric global section;
  * `cover_level1`: if the loop scenario is at level 1, no finite cover has a global section.

  That the loop's models are exactly the descents of the divisions of the cover, and their
  mixtures, is `CoversDecomp.prop2_lcm` and `CoversDecomp.model_of_section` in the loop encoding;
  the descent is not restated in the frame.
-/

module

public import Consistency.CoversDecomp
public import Strategy.GSScenario

@[expose] public section

open Finset Scenarios GSScenario

namespace LoopScenario

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The loop as a scenario -/

section Loop

variable {N : ℕ} [NeZero N]

/-- The context {i, i + 1}. -/
def edge (i : ZMod N) : Finset (ZMod N) := {i, i + 1}

/-- The loop of length N with relations `R` as a scenario. -/
def scen (N : ℕ) [NeZero N] (R : ℕ → V → V → Prop) : Scenario (ZMod N) V where
  ctx := univ.image edge
  adm c ρ := ∀ i, c = edge i → ∀ x y, ρ i = some x → ρ (i + 1) = some y → R i.val x y

omit [NeZero N] in
lemma natCast_ne_zero {m : ℕ} (h0 : 0 < m) (hm : m < N) : ((m : ℕ) : ZMod N) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

omit [NeZero N] in
lemma ne_succ (hN : 3 ≤ N) (i : ZMod N) : i ≠ i + 1 := by
  intro h
  have : ((1 : ℕ) : ZMod N) = 0 := by
    have := congrArg (· - i) h
    simpa using this.symm
  exact natCast_ne_zero (by norm_num) (by omega) this

omit [NeZero N] in
lemma edge_inj (hN : 3 ≤ N) {i j : ZMod N} (h : edge i = edge j) : i = j := by
  have hi : i ∈ edge j := h ▸ mem_insert_self i _
  rcases mem_insert.mp hi with e | e
  · exact e
  · rw [mem_singleton] at e
    have hj : j ∈ edge i := h.symm ▸ mem_insert_self j _
    rcases mem_insert.mp hj with e' | e'
    · exact e'.symm
    · rw [mem_singleton] at e'
      exfalso
      have : ((2 : ℕ) : ZMod N) = 0 := by
        have := congrArg (· - i) (e'.trans (congrArg (· + 1) e))
        push_cast at this ⊢
        linear_combination -this
      exact natCast_ne_zero (by norm_num) (by omega) this

omit [Fintype V] [DecidableEq V] in
lemma mem_ctx {R : ℕ → V → V → Prop} {c : Finset (ZMod N)} :
    c ∈ (scen N R).ctx ↔ ∃ i, c = edge i := by
  simp [scen, eq_comm]

omit [NeZero N] in
lemma card_edge (hN : 3 ≤ N) (i : ZMod N) : (edge i).card = 2 :=
  card_pair (ne_succ hN i)

omit [Fintype V] [DecidableEq V] in
/-- Global sections are the assignments whose consecutive values are related. -/
lemma isGlobal_iff {R : ℕ → V → V → Prop} (f : ZMod N → V) :
    IsGlobal (scen N R) f ↔ ∀ i : ZMod N, R i.val (f i) (f (i + 1)) := by
  constructor
  · intro h i
    apply h (edge i) (mem_ctx.mpr ⟨i, rfl⟩) i rfl (f i) (f (i + 1)) <;> simp [ofGlobal, edge]
  · intro h c hc i hci x y hx hy
    rw [hci] at hx hy
    simp only [ofGlobal, edge, mem_insert, mem_singleton, true_or, or_true, ite_true,
      Option.some.injEq] at hx hy
    rw [← hx, ← hy]
    exact h i

/-- The assignment on ℕ of an assignment on `ZMod N`. -/
def lift (f : ZMod N → V) : ℕ → V := fun m => f m

omit [Fintype V] [DecidableEq V] in
/-- The scenario has a global section exactly when the loop has one. -/
theorem global_iff_section (hN : 3 ≤ N) {R : ℕ → V → V → Prop} :
    (∃ f, IsGlobal (scen N R) f) ↔ Loops.Section R N := by
  rw [Covers.section_iff]
  constructor
  · rintro ⟨f, hf⟩
    rw [isGlobal_iff] at hf
    refine ⟨lift f, fun i => by simp [lift], fun m => ?_⟩
    have := hf (m : ZMod N)
    rw [ZMod.val_natCast] at this
    simpa [lift] using this
  · rintro ⟨g, hper, hrel⟩
    have hmod : ∀ m, g (m % N) = g m := by
      intro m
      conv_rhs => rw [← Nat.mod_add_div m N, mul_comm]
      exact (Covers.periodic_mul hper (m / N) (m % N)).symm
    refine ⟨fun i => g i.val, (isGlobal_iff _).mpr fun i => ?_⟩
    have := hrel i.val
    rw [Nat.mod_eq_of_lt (ZMod.val_lt i)] at this
    rwa [ZMod.val_add, ZMod.val_one'' (by omega : N ≠ 1), hmod]

/-! ### Empirical models -/

/-- The local assignment with `x` at `i` and `y` at `i + 1`. -/
def loc (i : ZMod N) (x y : V) : Loc (ZMod N) V := ofGlobal (edge i) (two i x y)

/-- The sum of the marginals at one variable of a context is the total. -/
lemma sum_marg_single {μ : Loc (ZMod N) V → ℝ} {c : Finset (ZMod N)}
    (hs : ∀ ρ, μ ρ ≠ 0 → ∃ f, ρ = ofGlobal c f) {v : ZMod N} (hv : v ∈ c) :
    ∑ x, marg μ {v} (ptG v x) = ∑ ρ, μ ρ := by
  unfold marg
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun ρ _ => ?_)
  by_cases h0 : μ ρ = 0
  · simp [h0]
  obtain ⟨f, rfl⟩ := hs ρ h0
  rw [restr_single_ofGlobal hv, Fintype.sum_eq_single (f v)]
  · simp
  · intro y hy
    exact ite_eq_right (fun h => hy (ptG_inj (V := ZMod N) h).symm)

/-- The pair distributions of a family of context distributions. -/
def toPair (e : Finset (ZMod N) → Loc (ZMod N) V → ℝ) : ℕ → V → V → ℝ :=
  fun i x y => e (edge (i : ZMod N)) (loc (i : ZMod N) x y)

/-- The marginal at `i + 1` of the context `i`, through its pairs. -/
lemma marg_right {μ : Loc (ZMod N) V → ℝ} (hN : 3 ≤ N) {i : ZMod N}
    (hs : ∀ ρ, μ ρ ≠ 0 → ∃ f, ρ = ofGlobal (edge i) f) (y : V) :
    marg μ {i + 1} (ptG (i + 1) y) = ∑ x, μ (loc i x y) := by
  have hne : i + 1 ≠ i := (ne_succ hN i).symm
  have hs' : ∀ ρ, μ ρ ≠ 0 → ∃ f, ρ = ofGlobal {i + 1, i} f := by
    intro ρ h
    obtain ⟨f, hf⟩ := hs ρ h
    exact ⟨f, by rw [hf, edge, pair_comm]⟩
  rw [marg_pt hne hs' y]
  refine sum_congr rfl (fun x _ => ?_)
  rw [loc, edge, pair_comm, two_swap (ne_succ hN i)]

/-- The marginal at `i` of the context `i`, through its pairs. -/
lemma marg_left {μ : Loc (ZMod N) V → ℝ} (hN : 3 ≤ N) {i : ZMod N}
    (hs : ∀ ρ, μ ρ ≠ 0 → ∃ f, ρ = ofGlobal (edge i) f) (x : V) :
    marg μ {i} (ptG i x) = ∑ y, μ (loc i x y) :=
  marg_pt (ne_succ hN i) hs x

omit [Fintype V] [DecidableEq V] [NeZero N] in
lemma loc_at (hN : 3 ≤ N) (i : ZMod N) (x y : V) :
    loc i x y i = some x ∧ loc i x y (i + 1) = some y := by
  simp [loc, ofGlobal, edge, two, (ne_succ hN i).symm]

/-- An empirical model of the loop scenario gives a model in the loop encoding. -/
theorem model_toPair (hN : 3 ≤ N) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % N))
    {e : Finset (ZMod N) → Loc (ZMod N) V → ℝ} (he : Model (scen N R) e) :
    CoversDecomp.Model R N (toPair e) := by
  have hc : ∀ i : ZMod N, edge i ∈ (scen N R).ctx := fun i => mem_ctx.mpr ⟨i, rfl⟩
  have hs : ∀ (i : ZMod N) ρ, e (edge i) ρ ≠ 0 → ∃ f, ρ = ofGlobal (edge i) f :=
    fun i ρ h => (he.supp _ (hc i) ρ h).2
  refine ⟨⟨fun i x y => he.nonneg _ _, fun i => ?_, fun i y => ?_⟩, ?_, fun i x y hpos => ?_⟩
  · funext x y
    simp [toPair]
  · have h1 := marg_right hN (hs (i : ZMod N)) y
    have h2 := marg_left hN (hs ((i : ZMod N) + 1)) y
    have hcomp := he.weak.compat _ (hc (i : ZMod N)) _ (hc ((i : ZMod N) + 1)) ((i : ZMod N) + 1)
      (mem_inter.mpr ⟨by simp [edge], by simp [edge]⟩) (ptG ((i : ZMod N) + 1) y)
    simp only [toPair, Nat.cast_add, Nat.cast_one]
    rw [← h1, ← h2, hcomp]
  · simp only [toPair, Nat.cast_zero]
    simp_rw [← marg_left hN (hs 0)]
    rw [sum_marg_single (hs 0) (by simp [edge]), he.total _ (hc 0)]
  · have hadm := (he.supp _ (hc (i : ZMod N)) _ (ne_of_gt hpos)).1
    have := hadm (i : ZMod N) rfl x y (loc_at hN _ x y).1 (loc_at hN _ x y).2
    rw [ZMod.val_natCast] at this
    rwa [hR i]

/-- The context distributions of pair distributions. -/
noncomputable def ofPair (e' : ℕ → V → V → ℝ) (c : Finset (ZMod N)) (ρ : Loc (ZMod N) V) : ℝ :=
  ∑ i : ZMod N, if c = edge i then ∑ x, ∑ y, if ρ = loc i x y then e' i.val x y else 0 else 0

lemma ofPair_edge (hN : 3 ≤ N) (e' : ℕ → V → V → ℝ) (i : ZMod N) (ρ : Loc (ZMod N) V) :
    ofPair e' (edge i) ρ = ∑ x, ∑ y, if ρ = loc i x y then e' i.val x y else 0 := by
  unfold ofPair
  rw [Fintype.sum_eq_single i (fun j hj => ite_eq_right (fun h => absurd (edge_inj hN h).symm hj))]
  simp

omit [Fintype V] [DecidableEq V] [NeZero N] in
lemma loc_inj (hN : 3 ≤ N) {i : ZMod N} {x y x' y' : V} :
    loc i x y = loc i x' y' ↔ x = x' ∧ y = y' :=
  two_iff (ne_succ hN i)

lemma ofPair_loc (hN : 3 ≤ N) (e' : ℕ → V → V → ℝ) (i : ZMod N) (x y : V) :
    ofPair e' (edge i) (loc i x y) = e' i.val x y := by
  rw [ofPair_edge hN, Fintype.sum_eq_single x, Fintype.sum_eq_single y]
  · simp
  · intro y' hy'
    exact ite_eq_right (fun h => absurd ((loc_inj hN).mp h).2.symm hy')
  · intro x' hx'
    exact sum_eq_zero (fun y' _ => ite_eq_right (fun h => absurd ((loc_inj hN).mp h).1.symm hx'))

/-- A model in the loop encoding gives an empirical model of the loop scenario. -/
theorem model_ofPair (hN : 3 ≤ N) {R : ℕ → V → V → Prop}
    {e' : ℕ → V → V → ℝ} (he : CoversDecomp.Model R N e') : Model (scen N R) (ofPair e') := by
  have hper : ∀ m, e' (m % N) = e' m := fun m => (CoversDecomp.f_mod he.circ m).symm
  -- support
  have hsupp : ∀ (i : ZMod N) ρ, ofPair e' (edge i) ρ ≠ 0 →
      ∃ x y, ρ = loc i x y ∧ 0 < e' i.val x y := by
    intro i ρ h
    rw [ofPair_edge hN] at h
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases hρ : ρ = loc i x y
    · simp only [hρ, ite_true] at hy
      exact ⟨x, y, hρ, lt_of_le_of_ne (he.circ.nonneg _ _ _) (Ne.symm hy)⟩
    · simp [hρ] at hy
  have hs : ∀ c ∈ (scen N R).ctx, ∀ ρ, ofPair e' c ρ ≠ 0 → ∃ f, ρ = ofGlobal c f := by
    intro c hc ρ h
    obtain ⟨i, rfl⟩ := mem_ctx.mp hc
    obtain ⟨x, y, rfl, -⟩ := hsupp i ρ h
    exact ⟨two i x y, rfl⟩
  have htot : ∀ c ∈ (scen N R).ctx, ∑ ρ, ofPair e' c ρ = 1 := by
    intro c hc
    obtain ⟨i, rfl⟩ := mem_ctx.mp hc
    simp_rw [ofPair_edge hN]
    rw [sum_comm]
    simp_rw [sum_comm (γ := Loc (ZMod N) V)]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [CoversDecomp.total_eq he.circ, he.total]
  refine ⟨fun c ρ => sum_nonneg (fun i _ => ?_), htot, fun c hc ρ h => ⟨?_, hs c hc ρ h⟩, ?_⟩
  · split_ifs
    · exact sum_nonneg (fun x _ => sum_nonneg (fun y _ => by
        split_ifs
        · exact he.circ.nonneg _ _ _
        · exact le_refl 0))
    · exact le_refl 0
  · obtain ⟨i, rfl⟩ := mem_ctx.mp hc
    obtain ⟨x, y, rfl, hpos⟩ := hsupp i ρ h
    intro j hj x' y' hx hy
    have hij := edge_inj hN hj
    subst hij
    rw [(loc_at hN i x y).1, Option.some.injEq] at hx
    rw [(loc_at hN i x y).2, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact he.supp _ _ _ hpos
  · refine compat_of_pairs (scen N R) (fun c hc => ?_) htot hs
      (fun v x => ∑ y, e' v.val x y) ?_
    · obtain ⟨i, rfl⟩ := mem_ctx.mp hc
      exact card_edge hN i
    · intro c hc v hv x
      obtain ⟨i, rfl⟩ := mem_ctx.mp hc
      have hsi : ∀ ρ, ofPair e' (edge i) ρ ≠ 0 → ∃ f, ρ = ofGlobal (edge i) f :=
        hs _ (mem_ctx.mpr ⟨i, rfl⟩)
      rcases mem_insert.mp hv with rfl | hv
      · rw [marg_left hN hsi]
        simp_rw [ofPair_loc hN]
      · rw [mem_singleton] at hv
        subst hv
        rw [marg_right hN hsi]
        simp_rw [ofPair_loc hN]
        rw [he.circ.cons, ZMod.val_add, ZMod.val_one'' (by omega : N ≠ 1), hper]

/-- The loop scenario has an empirical model exactly when the loop has one in the loop
encoding. -/
theorem model_iff (hN : 3 ≤ N) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % N)) :
    (∃ e, Model (scen N R) e) ↔ ∃ e', CoversDecomp.Model R N e' :=
  ⟨fun ⟨_, he⟩ => ⟨_, model_toPair hN hR he⟩, fun ⟨_, he⟩ => ⟨_, model_ofPair hN he⟩⟩

end Loop

/-! ### The levels of the loop -/

section Levels

variable {N : ℕ} [NeZero N]

theorem level1_iff (hN : 3 ≤ N) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % N)) :
    Level1 (scen N R) ↔ ¬ ∃ e', CoversDecomp.Model R N e' := by
  unfold Level1
  rw [model_iff hN hR]

theorem level2_iff (hN : 3 ≤ N) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % N)) :
    Level2 (scen N R) ↔ (∃ e', CoversDecomp.Model R N e') ∧ ¬ Loops.Section R N := by
  unfold Level2
  rw [model_iff hN hR, global_iff_section hN]

end Levels

/-! ### Covers and the deck group -/

section Cover

variable {K n : ℕ} [NeZero K] [NeZero n]

instance : NeZero (K * n) := ⟨Nat.mul_ne_zero (NeZero.ne K) (NeZero.ne n)⟩

/-- The shift of the deck transformation `g`: `n` times its value. -/
def sh (g : Multiplicative (ZMod K)) : ZMod (K * n) :=
  ((n * (Multiplicative.toAdd g).val : ℕ) : ZMod (K * n))

omit [NeZero n] in
lemma sh_mul (g h : Multiplicative (ZMod K)) : sh (n := n) (g * h) = sh g + sh h := by
  unfold sh
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', toAdd_mul, ZMod.val_add,
    ← Nat.mul_mod_mul_left, mul_comm n K, Nat.mod_mod, mul_add]

omit [NeZero K] [NeZero n] in
lemma sh_one : sh (K := K) (n := n) 1 = 0 := by
  simp [sh]

omit [NeZero K] [NeZero n] in
lemma sh_gen : sh (K := K) (n := n) (Multiplicative.ofAdd 1) = (n : ZMod (K * n)) := by
  unfold sh
  rw [ZMod.natCast_eq_natCast_iff', toAdd_ofAdd, ZMod.val_one_eq_one_mod,
    ← Nat.mul_mod_mul_left, mul_comm n K, Nat.mod_mod, mul_one]

/-- Shifting by a deck transformation keeps the place in the loop. -/
lemma val_sh_mod (g : Multiplicative (ZMod K)) (j : ZMod (K * n)) :
    (j + sh g).val % n = j.val % n := by
  unfold sh
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left n K), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (dvd_mul_left n K), Nat.mul_mod_right, add_zero, Nat.mod_mod]

omit [NeZero K] [NeZero n] in
lemma edge_image (s : ZMod (K * n)) (i : ZMod (K * n)) :
    (edge i).image (· + s) = edge (i + s) := by
  simp [edge, image_insert, add_right_comm]

/-- The deck group of the K-fold cover acting on its scenario. -/
noncomputable def deck (R : ℕ → V → V → Prop) :
    Symmetry (scen (K * n) (Covers.Cover R n)) (Multiplicative (ZMod K)) where
  onC g c := c.image (· + sh g)
  onA g f := fun v => f (v - sh g)
  onL g ρ := fun v => ρ (v - sh g)
  onC_mul g h c := by
    rw [image_image]
    congr 1
    funext v
    simp only [Function.comp, sh_mul]
    ring
  onC_one c := by simp [sh_one]
  onA_mul g h f := by
    funext v
    simp only [sh_mul]
    congr 1
    ring
  onL_inj g ρ ρ' hρ := by
    funext v
    have := congrFun hρ (v + sh g)
    simpa using this
  ctx_mem g c hc := by
    obtain ⟨i, rfl⟩ := mem_ctx.mp hc
    exact mem_ctx.mpr ⟨i + sh g, edge_image _ _⟩
  adm_iff g c ρ := by
    have hmod : ∀ j : ZMod (K * n), Covers.Cover R n (j + sh g).val = Covers.Cover R n j.val :=
      fun j => by simp only [Covers.Cover]; rw [val_sh_mod]
    have himg : ∀ j, c.image (· + sh g) = edge j ↔ c = edge (j - sh g) := by
      intro j
      constructor
      · intro h
        have := congrArg (fun d => d.image (· + -sh g)) h
        have e : ((fun x : ZMod (K * n) => x + -sh g) ∘ fun x : ZMod (K * n) => x + sh g) = id := by
          funext x; simp
        simp only [image_image, e, image_id] at this
        rw [this, edge_image, sub_eq_add_neg]
      · intro h
        rw [h, edge_image, sub_add_cancel]
    constructor
    · intro h i hci x y hx hy
      have := h (i + sh g) (by rw [hci, edge_image]) x y (by simpa using hx)
        (by show ρ (i + sh g + 1 - sh g) = some y; rw [show i + sh g + 1 - sh g = i + 1 by ring]; exact hy)
      rwa [hmod] at this
    · intro h j hcj x y hx hy
      have := h (j - sh g) ((himg j).mp hcj) x y hx (by simpa [sub_add_eq_add_sub] using hy)
      rwa [← hmod, sub_add_cancel] at this
  res g c f := by
    funext v
    simp only [ofGlobal, mem_image]
    congr 1
    apply propext
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hv
      exact ⟨v - sh g, hv, by simp⟩

omit [Fintype V] [DecidableEq V] in
/-- A global section of the cover fixed by the deck group descends to the loop. -/
lemma descend {R : ℕ → V → V → Prop} {f : ZMod (K * n) → V}
    (hf : IsGlobal (scen (K * n) (Covers.Cover R n)) f) (hsym : ∀ g, (deck R).onA g f = f) :
    Loops.Section R n := by
  rw [Covers.section_iff_cover R n K]
  refine ⟨lift f, ⟨fun i => by simp [lift], fun m => ?_⟩, ?_⟩
  · have := (isGlobal_iff f).mp hf (m : ZMod (K * n))
    rw [ZMod.val_natCast] at this
    simpa [lift] using this
  · funext m
    have := congrFun (hsym (Multiplicative.ofAdd 1)) ((m : ZMod (K * n)) + n)
    simp only [deck, sh_gen, add_sub_cancel_right] at this
    simp [Covers.deck, lift, this]

end Cover

/-! ### The corollary in the frame -/

section Corollary

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma three_le_mul (K : ℕ) [NeZero K] (hN : 3 ≤ n) : 3 ≤ K * n :=
  le_trans hN (Nat.le_mul_of_pos_left n (NeZero.pos K))

omit [Fintype V] [DecidableEq V] in
/-- The scenario of the K-fold cover has a global section exactly when the cover has one in the
loop encoding. -/
lemma cover_global_iff (K : ℕ) [NeZero K] (hN : 3 ≤ n) {R : ℕ → V → V → Prop} :
    (∃ f, IsGlobal (scen (K * n) (Covers.Cover R n)) f) ↔
      ∃ g, Covers.IsSection (Covers.Cover R n) (K * n) g := by
  rw [global_iff_section (three_le_mul K hN)]
  rfl

/-- **The corollary, part 1.** The loop scenario has an empirical model exactly when the
scenario of some finite cover has a global section. -/
theorem model_iff_cover (hN : 3 ≤ n) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % n)) :
    (∃ e, Model (scen n R) e) ↔
      ∃ K, ∃ _ : NeZero K, ∃ f, IsGlobal (scen (K * n) (Covers.Cover R n)) f := by
  rw [model_iff hN hR, CoversDecomp.model_iff_cover (by omega) hR]
  constructor
  · rintro ⟨K, hK, hg⟩
    have : NeZero K := ⟨hK.ne'⟩
    exact ⟨K, this, (cover_global_iff K hN).mpr hg⟩
  · rintro ⟨K, hK, hf⟩
    exact ⟨K, NeZero.pos K, (cover_global_iff K hN).mp hf⟩

/-- **The corollary, part 2.** If the loop scenario is at level 2, the scenario of a finite cover
is at level 3 relative to its deck group. -/
theorem cover_level3 (hN : 3 ≤ n) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % n))
    (h : Level2 (scen n R)) : ∃ K, ∃ _ : NeZero K, Level3 (deck (K := K) (n := n) R) := by
  obtain ⟨⟨e, he⟩, hno⟩ := h
  have hno' : ¬ Loops.Section R n := fun hs => hno ((global_iff_section hN).mpr hs)
  obtain ⟨⟨g, hg⟩, -⟩ := CoversDecomp.cor_level2 (by omega) (model_toPair hN hR he) hno'
    (j := 0) (by omega) univ (fun x _ _ => mem_univ x)
  have : NeZero ((Icc 1 (univ : Finset V).card).lcm id) := ⟨(CoversDecomp.lcm_Icc _).1.ne'⟩
  refine ⟨_, this, (cover_global_iff _ hN).mpr ⟨g, hg⟩, ?_⟩
  rintro ⟨f, hf, hsym⟩
  exact hno' (descend hf hsym)

/-- **Division on the cover.** At level 2, a finite cover carries a symmetric, non-contextual
empirical model, the average of a global section over the deck group, with no symmetric global
section. -/
theorem cover_division (hN : 3 ≤ n) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % n))
    (h : Level2 (scen n R)) :
    ∃ K, ∃ _ : NeZero K,
      (∃ e, Model (scen (K * n) (Covers.Cover R n)) e ∧
        NonContextual (scen (K * n) (Covers.Cover R n)) e ∧
        SymModel (deck (K := K) (n := n) R) e) ∧
      ¬ ∃ f, IsSymGlobal (deck (K := K) (n := n) R) f := by
  obtain ⟨K, hK, h3⟩ := cover_level3 hN hR h
  exact ⟨K, hK, division_of_level3 _ h3⟩

/-- **The corollary, part 3.** If the loop scenario is at level 1, no finite cover has a global
section. -/
theorem cover_level1 (hN : 3 ≤ n) {R : ℕ → V → V → Prop} (hR : ∀ i, R i = R (i % n))
    (h : Level1 (scen n R)) (K : ℕ) [NeZero K] :
    ¬ ∃ f, IsGlobal (scen (K * n) (Covers.Cover R n)) f :=
  fun hf => h ((model_iff_cover hN hR).mpr ⟨K, inferInstance, hf⟩)

end Corollary

end LoopScenario
