module

public import Mathlib

@[expose] public section

/-!
# Scenarios, empirical models and the four levels

*Four Levels of Obstruction in Social Choice*, Section 2, with Proposition 1 (division).

* Variables `V` and values `O`, both finite. A *local assignment* is a map `V → Option O`; the
  restriction of a global assignment `f : V → O` to a set `c` of variables is `ofGlobal c f`,
  which is `none` outside `c`. This avoids subtypes: a local assignment on `c` is a map that is
  `none` outside `c`.
* A scenario: a finite set of contexts (sets of variables) and, for each context, a predicate of
  admissibility on local assignments. Boundary conditions are part of admissibility.
* A *global section*: a global assignment admissible in every context.
* An *empirical model*: a distribution `e c` on local assignments for each context, supported on
  admissible assignments on `c`, with *full compatibility*: two contexts give the same marginal on
  their intersection. *Weak compatibility* asks this only for single shared variables
  (`Model.weak`).
* *Non-contextual*: the image of one distribution on global sections (`mix`).
* A *symmetry*: a group acting on contexts, global assignments and local assignments, compatible
  with restriction and admissibility. *Levels* 1–4 as in the draft.

`mix_model`: every distribution on global sections gives an empirical model.
`division`: averaging a global section over a finite symmetry group gives a symmetric,
non-contextual empirical model; at level 3 there is no symmetric global section to explain it.

The corollary of Section 2 (no further levels):
* `nonContextual_iff`: a non-contextual empirical model exists exactly when a global section does;
* `symModel_iff`: a symmetric empirical model exists exactly when an empirical model does, by
  averaging the images of a model over the group (`symAvg`, `Symmetry.Lawful.symAvg_model`);
* `symNonContextual_iff`: a symmetric non-contextual model exists exactly when a global section
  does;
* `levels`: every scenario is at exactly one of the four levels.

`symModel_iff` needs more of the action than `Symmetry` asks for: an action on local assignments
that is a group action and commutes with intersection and restriction (`Symmetry.Lawful`). The
draft's symmetries, which act on variables and values, have these properties; for Arrow's scenario
this is `voters_lawful` in `ArrowScenario.lean`. The other statements hold for every `Symmetry`.
-/

open Finset

namespace Scenarios

/-- Local assignments: `none` marks a variable outside the context. -/
abbrev Loc (V O : Type*) := V → Option O

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

/-- Restriction of a local assignment to a set of variables. -/
def restr (T : Finset V) (ρ : Loc V O) : Loc V O := fun v => if v ∈ T then ρ v else none

/-- Restriction of a global assignment to a set of variables. -/
def ofGlobal (T : Finset V) (f : V → O) : Loc V O := fun v => if v ∈ T then some (f v) else none

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma restr_ofGlobal (T c : Finset V) (f : V → O) :
    restr T (ofGlobal c f) = ofGlobal (T ∩ c) f := by
  funext v
  simp only [restr, ofGlobal, mem_inter]
  by_cases hT : v ∈ T <;> by_cases hc : v ∈ c <;> simp [hT, hc]

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma restr_restr {T T' : Finset V} (h : T ⊆ T') (ρ : Loc V O) :
    restr T (restr T' ρ) = restr T ρ := by
  funext v
  simp only [restr]
  by_cases hv : v ∈ T
  · simp [hv, h hv]
  · simp [hv]

/-- A scenario: contexts and admissible local assignments. -/
structure Scenario (V O : Type*) where
  ctx : Finset (Finset V)
  adm : Finset V → Loc V O → Prop

variable (S : Scenario V O)

/-- A global section. -/
def IsGlobal (f : V → O) : Prop := ∀ c ∈ S.ctx, S.adm c (ofGlobal c f)

/-- Marginal of a distribution on local assignments on a set `T` of variables. -/
def marg (μ : Loc V O → ℝ) (T : Finset V) (τ : Loc V O) : ℝ :=
  ∑ ρ ∈ univ.filter (fun ρ => restr T ρ = τ), μ ρ

/-- Empirical model with full compatibility. -/
structure Model (e : Finset V → Loc V O → ℝ) : Prop where
  nonneg : ∀ c ρ, 0 ≤ e c ρ
  total : ∀ c ∈ S.ctx, ∑ ρ, e c ρ = 1
  supp : ∀ c ∈ S.ctx, ∀ ρ, e c ρ ≠ 0 → S.adm c ρ ∧ ∃ f, ρ = ofGlobal c f
  compat : ∀ c ∈ S.ctx, ∀ c' ∈ S.ctx, ∀ τ, marg (e c) (c ∩ c') τ = marg (e c') (c ∩ c') τ

/-- Empirical model with weak compatibility: agreement on single shared variables. -/
structure WeakModel (e : Finset V → Loc V O → ℝ) : Prop where
  nonneg : ∀ c ρ, 0 ≤ e c ρ
  total : ∀ c ∈ S.ctx, ∑ ρ, e c ρ = 1
  supp : ∀ c ∈ S.ctx, ∀ ρ, e c ρ ≠ 0 → S.adm c ρ ∧ ∃ f, ρ = ofGlobal c f
  compat : ∀ c ∈ S.ctx, ∀ c' ∈ S.ctx, ∀ v ∈ c ∩ c', ∀ τ,
    marg (e c) {v} τ = marg (e c') {v} τ

/-- The model induced by a distribution `d` on global assignments. -/
def mix (d : (V → O) → ℝ) (c : Finset V) (ρ : Loc V O) : ℝ :=
  ∑ f ∈ univ.filter (fun f => ofGlobal c f = ρ), d f

/-- Non-contextual: induced by a distribution on global sections. -/
def NonContextual (e : Finset V → Loc V O → ℝ) : Prop :=
  ∃ d : (V → O) → ℝ, (∀ f, 0 ≤ d f) ∧ ∑ f, d f = 1 ∧ (∀ f, d f ≠ 0 → IsGlobal S f) ∧
    ∀ c ∈ S.ctx, ∀ ρ, e c ρ = mix d c ρ

/-! ### Marginals -/

lemma marg_of_sub (μ : Loc V O → ℝ) {T T' : Finset V} (h : T ⊆ T') (τ : Loc V O) :
    marg μ T τ = ∑ τ' ∈ univ.filter (fun τ' => restr T τ' = τ), marg μ T' τ' := by
  unfold marg
  rw [sum_comm' (t' := univ.filter (fun ρ => restr T (restr T' ρ) = τ))
    (s' := fun ρ => {restr T' ρ})]
  · simp only [sum_singleton, restr_restr h]
  · intro τ' ρ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h2⟩; exact ⟨h2, rfl⟩

/-- Full compatibility implies weak compatibility. -/
theorem Model.weak {e : Finset V → Loc V O → ℝ} (h : Model S e) : WeakModel S e where
  nonneg := h.nonneg
  total := h.total
  supp := h.supp
  compat := by
    intro c hc c' hc' v hv τ
    have hsub : ({v} : Finset V) ⊆ c ∩ c' := singleton_subset_iff.mpr hv
    rw [marg_of_sub _ hsub, marg_of_sub _ hsub]
    exact sum_congr rfl (fun τ' _ => h.compat c hc c' hc' τ')

lemma marg_mix (d : (V → O) → ℝ) (c T : Finset V) (τ : Loc V O) :
    marg (mix d c) T τ = ∑ f ∈ univ.filter (fun f => ofGlobal (T ∩ c) f = τ), d f := by
  unfold marg mix
  rw [sum_comm' (t' := univ.filter (fun f => restr T (ofGlobal c f) = τ))
    (s' := fun f => {ofGlobal c f})]
  · simp only [sum_singleton, restr_ofGlobal]
  · intro ρ f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h2⟩; exact ⟨h2, rfl⟩

/-- Every distribution on global sections induces an empirical model. -/
theorem mix_model {d : (V → O) → ℝ} (h0 : ∀ f, 0 ≤ d f) (h1 : ∑ f, d f = 1)
    (hg : ∀ f, d f ≠ 0 → IsGlobal S f) : Model S (mix d) where
  nonneg := fun c ρ => sum_nonneg (fun f _ => h0 f)
  total := by
    intro c _
    unfold mix
    simp only [sum_filter]
    rw [sum_comm]
    simp [h1]
  supp := by
    intro c hc ρ hρ
    unfold mix at hρ
    obtain ⟨f, hf, hdf⟩ := exists_ne_zero_of_sum_ne_zero hρ
    simp only [mem_filter, mem_univ, true_and] at hf
    rw [← hf]
    exact ⟨hg f hdf c hc, f, rfl⟩
  compat := by
    intro c _ c' _ τ
    rw [marg_mix, marg_mix]
    have e1 : c ∩ c' ∩ c = c ∩ c' := by ext v; simp only [mem_inter]; tauto
    have e2 : c ∩ c' ∩ c' = c ∩ c' := by ext v; simp only [mem_inter]; tauto
    rw [e1, e2]

theorem mix_nonContextual {d : (V → O) → ℝ} (h0 : ∀ f, 0 ≤ d f) (h1 : ∑ f, d f = 1)
    (hg : ∀ f, d f ≠ 0 → IsGlobal S f) : NonContextual S (mix d) :=
  ⟨d, h0, h1, hg, fun _ _ _ => rfl⟩

/-! ### Symmetry and levels -/

/-- A group acting on contexts, global and local assignments, compatibly with restriction and
admissibility. -/
structure Symmetry (G : Type*) [Group G] where
  onC : G → Finset V → Finset V
  onA : G → (V → O) → (V → O)
  onL : G → Loc V O → Loc V O
  onC_mul : ∀ g h c, onC (g * h) c = onC g (onC h c)
  onC_one : ∀ c, onC 1 c = c
  onA_mul : ∀ g h f, onA (g * h) f = onA g (onA h f)
  onL_inj : ∀ g, Function.Injective (onL g)
  ctx_mem : ∀ g c, c ∈ S.ctx → onC g c ∈ S.ctx
  adm_iff : ∀ g c ρ, S.adm (onC g c) (onL g ρ) ↔ S.adm c ρ
  res : ∀ g c f, ofGlobal (onC g c) (onA g f) = onL g (ofGlobal c f)

variable {S} {G : Type*} [Group G]

/-- A symmetric family of context distributions. -/
def SymModel (Y : Symmetry S G) (e : Finset V → Loc V O → ℝ) : Prop :=
  ∀ g, ∀ c ∈ S.ctx, ∀ ρ, e (Y.onC g c) (Y.onL g ρ) = e c ρ

/-- A symmetric global section. -/
def IsSymGlobal (Y : Symmetry S G) (f : V → O) : Prop := IsGlobal S f ∧ ∀ g, Y.onA g f = f

variable (S) in
def Level1 : Prop := ¬ ∃ e, Model S e
variable (S) in
def Level2 : Prop := (∃ e, Model S e) ∧ ¬ ∃ f, IsGlobal S f
def Level3 (Y : Symmetry S G) : Prop := (∃ f, IsGlobal S f) ∧ ¬ ∃ f, IsSymGlobal Y f
def Level4 (Y : Symmetry S G) : Prop := ∃ f, IsSymGlobal Y f

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma isGlobal_act (Y : Symmetry S G) {f : V → O} (hf : IsGlobal S f) (g : G) :
    IsGlobal S (Y.onA g f) := by
  intro c hc
  have hc0 : Y.onC g (Y.onC g⁻¹ c) = c := by rw [← Y.onC_mul, mul_inv_cancel, Y.onC_one]
  rw [← hc0, Y.res, Y.adm_iff]
  exact hf _ (Y.ctx_mem _ _ hc)

/-- The uniform average of the images of `s` under the group. -/
noncomputable def avg (Y : Symmetry S G) [Fintype G] (s : V → O) (f : V → O) : ℝ :=
  ∑ g : G, if Y.onA g s = f then (Fintype.card G : ℝ)⁻¹ else 0

omit [Group G] in
lemma mix_avg [Fintype G] (a : G → (V → O)) (k : ℝ) (c : Finset V) (ρ : Loc V O) :
    mix (fun f => ∑ g, if a g = f then k else 0) c ρ =
      ∑ g, if ofGlobal c (a g) = ρ then k else 0 := by
  simp only [mix]
  rw [sum_comm]
  refine sum_congr rfl (fun g _ => ?_)
  rw [sum_ite_eq]
  simp [mem_filter]

/-- Proposition 1 of *Four Levels* (division): the average of a global section over a finite
symmetry group is a symmetric, non-contextual empirical model. -/
theorem division (Y : Symmetry S G) [Fintype G] {s : V → O} (hs : IsGlobal S s) :
    Model S (mix (avg Y s)) ∧ NonContextual S (mix (avg Y s)) ∧ SymModel Y (mix (avg Y s)) := by
  have hk : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : ∀ f, 0 ≤ avg Y s f := fun f =>
    sum_nonneg (fun g _ => by split_ifs <;> positivity)
  have h1 : ∑ f, avg Y s f = 1 := by
    unfold avg
    rw [sum_comm]
    simp [hk]
  have hg : ∀ f, avg Y s f ≠ 0 → IsGlobal S f := by
    intro f hf
    unfold avg at hf
    obtain ⟨g, -, hgf⟩ := exists_ne_zero_of_sum_ne_zero hf
    by_cases h : Y.onA g s = f
    · rw [← h]; exact isGlobal_act Y hs g
    · simp [h] at hgf
  refine ⟨mix_model S h0 h1 hg, mix_nonContextual S h0 h1 hg, ?_⟩
  intro g c _ ρ
  unfold avg
  rw [mix_avg, mix_avg, ← Equiv.sum_comp (Equiv.mulLeft g)]
  refine sum_congr rfl (fun h _ => ?_)
  simp only [Equiv.coe_mulLeft, Y.onA_mul, Y.res, (Y.onL_inj g).eq_iff]

/-- At level 3, the averaged model is symmetric and non-contextual, while no symmetric global
section exists: among symmetric objects the scenario is at level 2. -/
theorem division_of_level3 (Y : Symmetry S G) [Fintype G] (h : Level3 Y) :
    (∃ e, Model S e ∧ NonContextual S e ∧ SymModel Y e) ∧ ¬ ∃ f, IsSymGlobal Y f := by
  obtain ⟨⟨s, hs⟩, hno⟩ := h
  exact ⟨⟨_, division Y hs⟩, hno⟩

/-! ### No further levels -/

/-- A symmetry whose action on local assignments is a group action compatible with intersection
and restriction, as when the group acts on variables and values. -/
structure Symmetry.Lawful (Y : Symmetry S G) : Prop where
  onL_mul : ∀ g h ρ, Y.onL (g * h) ρ = Y.onL g (Y.onL h ρ)
  onL_one : ∀ ρ, Y.onL 1 ρ = ρ
  onC_inter : ∀ g c c', Y.onC g (c ∩ c') = Y.onC g c ∩ Y.onC g c'
  restr_onL : ∀ g T ρ, restr (Y.onC g T) (Y.onL g ρ) = Y.onL g (restr T ρ)

/-- The average of the images of a family of context distributions under the group. -/
noncomputable def symAvg (Y : Symmetry S G) [Fintype G] (e : Finset V → Loc V O → ℝ)
    (c : Finset V) (ρ : Loc V O) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g : G, e (Y.onC g c) (Y.onL g ρ)

lemma Symmetry.Lawful.marg_act {Y : Symmetry S G} (hY : Y.Lawful) (μ : Loc V O → ℝ) (g : G)
    (T : Finset V) (τ : Loc V O) :
    marg (fun ρ => μ (Y.onL g ρ)) T τ = marg μ (Y.onC g T) (Y.onL g τ) := by
  have hb : Function.Bijective (Y.onL g) := Finite.injective_iff_bijective.mp (Y.onL_inj g)
  unfold marg
  rw [sum_filter, sum_filter,
    ← hb.sum_comp (fun ρ => if restr (Y.onC g T) ρ = Y.onL g τ then μ ρ else 0)]
  refine sum_congr rfl (fun ρ _ => ?_)
  simp only [hY.restr_onL, (Y.onL_inj g).eq_iff]

/-- The average over the group of an empirical model is a symmetric empirical model. -/
theorem Symmetry.Lawful.symAvg_model {Y : Symmetry S G} (hY : Y.Lawful) [Fintype G]
    {e : Finset V → Loc V O → ℝ} (he : Model S e) :
    Model S (symAvg Y e) ∧ SymModel Y (symAvg Y e) := by
  have hk : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨⟨fun c ρ => mul_nonneg (by positivity) (sum_nonneg fun g _ => he.nonneg _ _), ?_, ?_, ?_⟩,
    ?_⟩
  · intro c hc
    unfold symAvg
    rw [← mul_sum, sum_comm]
    have : ∀ g : G, ∑ ρ, e (Y.onC g c) (Y.onL g ρ) = 1 := fun g => by
      rw [(Finite.injective_iff_bijective.mp (Y.onL_inj g)).sum_comp
        (fun ρ => e (Y.onC g c) ρ)]
      exact he.total _ (Y.ctx_mem g c hc)
    simp [this, hk]
  · intro c hc ρ hρ
    unfold symAvg at hρ
    obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hρ)
    obtain ⟨ha, f, hf⟩ := he.supp _ (Y.ctx_mem g c hc) _ hg
    refine ⟨(Y.adm_iff g c ρ).mp ha, Y.onA g⁻¹ f, Y.onL_inj g ?_⟩
    rw [hf, ← Y.res, ← Y.onA_mul, mul_inv_cancel]
    have h1 := Y.res 1 (Y.onC g c) f
    rw [hY.onL_one, Y.onC_one] at h1
    exact h1.symm
  · intro c hc c' hc' τ
    unfold symAvg
    have hl : ∀ (a : Finset V) (T : Finset V) (τ : Loc V O),
        marg (fun ρ => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, e (Y.onC g a) (Y.onL g ρ)) T τ =
          (Fintype.card G : ℝ)⁻¹ * ∑ g : G, marg (fun ρ => e (Y.onC g a) (Y.onL g ρ)) T τ := by
      intro a T τ
      unfold marg
      rw [← mul_sum, sum_comm]
    rw [hl, hl]
    congr 1
    refine sum_congr rfl (fun g _ => ?_)
    rw [hY.marg_act, hY.marg_act, hY.onC_inter]
    exact he.compat _ (Y.ctx_mem g c hc) _ (Y.ctx_mem g c' hc') _
  · intro h c _ ρ
    unfold symAvg
    congr 1
    symm
    rw [← Equiv.sum_comp (Equiv.mulRight h)]
    refine sum_congr rfl (fun g _ => ?_)
    simp only [Equiv.coe_mulRight, Y.onC_mul, hY.onL_mul]

/-- The model of a single global assignment. -/
noncomputable def point (s : V → O) : (V → O) → ℝ := fun f => if f = s then 1 else 0

lemma point_model {s : V → O} (hs : IsGlobal S s) :
    Model S (mix (point s)) ∧ NonContextual S (mix (point s)) := by
  have h0 : ∀ f, 0 ≤ point s f := fun f => by unfold point; split_ifs <;> norm_num
  have h1 : ∑ f, point s f = 1 := by simp [point]
  have hg : ∀ f, point s f ≠ 0 → IsGlobal S f := fun f hf => by
    unfold point at hf; split_ifs at hf with h
    · exact h ▸ hs
    · exact absurd rfl hf
  exact ⟨mix_model S h0 h1 hg, mix_nonContextual S h0 h1 hg⟩

variable (S) in
/-- The corollary of *Four Levels*, first statement: a non-contextual empirical model exists
exactly when a global section exists. -/
theorem nonContextual_iff : (∃ e, Model S e ∧ NonContextual S e) ↔ ∃ f, IsGlobal S f := by
  constructor
  · rintro ⟨e, -, d, -, h1, hg, -⟩
    obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ f, d f ≠ 0)
    exact ⟨f, hg f hf⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, point_model hs⟩

/-- The corollary, second statement: for a finite group acting lawfully, a symmetric empirical
model exists exactly when an empirical model exists. -/
theorem symModel_iff {Y : Symmetry S G} (hY : Y.Lawful) [Fintype G] :
    (∃ e, Model S e ∧ SymModel Y e) ↔ ∃ e, Model S e :=
  ⟨fun ⟨e, he, _⟩ => ⟨e, he⟩, fun ⟨_, he⟩ => ⟨_, hY.symAvg_model he⟩⟩

/-- The corollary, third statement: for a finite group, a symmetric non-contextual empirical
model exists exactly when a global section exists. -/
theorem symNonContextual_iff (Y : Symmetry S G) [Fintype G] :
    (∃ e, Model S e ∧ NonContextual S e ∧ SymModel Y e) ↔ ∃ f, IsGlobal S f :=
  ⟨fun ⟨e, he, hn, _⟩ => (nonContextual_iff S).mp ⟨e, he, hn⟩,
    fun ⟨_, hs⟩ => ⟨_, division Y hs⟩⟩

/-- The corollary, last part: every scenario is at exactly one of the four levels. -/
theorem levels (Y : Symmetry S G) :
    (Level1 S ∨ Level2 S ∨ Level3 Y ∨ Level4 Y) ∧ ¬ (Level1 S ∧ Level2 S) ∧
      ¬ (Level1 S ∧ Level3 Y) ∧ ¬ (Level1 S ∧ Level4 Y) ∧ ¬ (Level2 S ∧ Level3 Y) ∧
      ¬ (Level2 S ∧ Level4 Y) ∧ ¬ (Level3 Y ∧ Level4 Y) := by
  have hgm : (∃ f, IsGlobal S f) → ∃ e, Model S e := fun ⟨_, hs⟩ => ⟨_, (point_model hs).1⟩
  have hsg : (∃ f, IsSymGlobal Y f) → ∃ f, IsGlobal S f := fun ⟨f, hf, _⟩ => ⟨f, hf⟩
  unfold Level1 Level2 Level3 Level4
  tauto

end Scenarios
