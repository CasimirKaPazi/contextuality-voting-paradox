/-
  The converse of division for any finite scenario: *Covers and Division* (`notes/consistency/covers-and-division.md`),
  Section 3, part 2 of the corollary, in the frame of `Scenarios.lean`.

  Let e be an empirical model with probabilities in k-ths. By Proposition 3 it is the descent of a section of a k-fold
  cover of the graph of overlaps (`OverlapCovers.lean`). From this cover we take another one, whose copies are the
  permutations d of the k copies: copy d of a context carries the value of copy d(0), and over the edge from a context c
  to an overlap F copy d is joined to the copy X d of F, with X the permutation over this edge. The group of all
  permutations acts on the copies from the right, so freely, and commutes with the edges.

  * `cov`: this cover as a scenario. Its variables are the copies of the contexts and the overlaps, its contexts the
    single copies of a context and the edges.
  * `deck`: the group as a symmetry of it; `deck_free`: it moves every copy.
  * `pull_global`: the section pulled back is a global section of the cover.
  * `not_fixed`: a global section fixed by the group would be a global section of the scenario.
  * `division_eq`: the average of the translates of the pulled back section (division, Proposition 1 of *Four Levels*)
    has at every copy of a context c the distribution e c. A permutation takes 0 to every copy equally often
    (`count_perm`).
  * `converse_division`: all of it together. The cover need not be connected, and e need not be a vertex.
  * `vertex_kths`: a vertex of the polytope of models has probabilities in k-ths for some k, so it is covered
    (`vertex_division`).
-/
module

public import Mathlib
public import Consistency.OverlapMixtures

@[expose] public section

open Finset Scenarios OverlapCovers

namespace ConverseDivision

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] {k : ℕ}

/-- The copies of the contexts (`true`) and of the overlaps (`false`). -/
abbrev Node (V : Type*) (k : ℕ) := Finset V × Bool × Equiv.Perm (Fin k)

/-- A copy of a context. -/
def single (c : Finset V) (d : Equiv.Perm (Fin k)) : Finset (Node V k) := {(c, true, d)}

/-- An edge of the cover. -/
def edge (X : Cover V k) (c F : Finset V) (d : Equiv.Perm (Fin k)) : Finset (Node V k) :=
  {(c, true, d), (F, false, X c F * d)}

open Classical in
/-- The cover whose copies are the permutations, as a scenario. -/
noncomputable def cov (S : Scenario V O) (X : Cover V k) : Scenario (Node V k) (Loc V O) where
  ctx := (univ.filter fun p : Finset V × Equiv.Perm (Fin k) => p.1 ∈ S.ctx).image (fun p => single p.1 p.2) ∪
    (univ.filter fun p : Finset V × Finset V × Equiv.Perm (Fin k) => p.1 ∈ S.ctx ∧ IsOverlap S p.2.1 ∧ p.2.1 ⊆ p.1).image
      fun p => edge X p.1 p.2.1 p.2.2
  adm _ ρ := ∀ c d τ, ρ (c, true, d) = some τ → (S.adm c τ ∧ ∃ f, τ = ofGlobal c f) ∧
    ∀ F d' σ, ρ (F, false, d') = some σ → σ = restr F τ

variable {S : Scenario V O} {X : Cover V k}

omit [Fintype O] [DecidableEq O] in
lemma mem_cov {C : Finset (Node V k)} : C ∈ (cov S X).ctx ↔ (∃ c ∈ S.ctx, ∃ d, C = single c d) ∨
    ∃ c ∈ S.ctx, ∃ F, IsOverlap S F ∧ F ⊆ c ∧ ∃ d, C = edge X c F d := by
  classical
  simp only [cov, mem_union, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨c, d, h, rfl⟩ | ⟨c, F, d, ⟨h1, h2, h3⟩, rfl⟩)
    · exact Or.inl ⟨c, h, d, rfl⟩
    · exact Or.inr ⟨c, h1, F, h2, h3, d, rfl⟩
  · rintro (⟨c, h, d, rfl⟩ | ⟨c, h1, F, h2, h3, d, rfl⟩)
    · exact Or.inl ⟨c, d, h, rfl⟩
    · exact Or.inr ⟨c, F, d, ⟨h1, h2, h3⟩, rfl⟩

/-! ### The group -/

/-- A permutation moves the copies from the right. -/
def act (g : Equiv.Perm (Fin k)) (v : Node V k) : Node V k := (v.1, v.2.1, v.2.2 * g⁻¹)

omit [Fintype V] [DecidableEq V] in
lemma act_mul (g h : Equiv.Perm (Fin k)) (v : Node V k) : act (g * h) v = act g (act h v) := by
  simp [act, mul_assoc]

omit [Fintype V] [DecidableEq V] in
lemma act_one (v : Node V k) : act 1 v = v := by simp [act]

omit [Fintype V] [DecidableEq V] in
lemma act_inv (g : Equiv.Perm (Fin k)) (v : Node V k) : act g (act g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

omit [Fintype V] [DecidableEq V] in
lemma act_inv' (g : Equiv.Perm (Fin k)) (v : Node V k) : act g⁻¹ (act g v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

omit [Fintype V] in
lemma mem_act (g : Equiv.Perm (Fin k)) (C : Finset (Node V k)) (v : Node V k) :
    v ∈ C.image (act g) ↔ act g⁻¹ v ∈ C := by
  rw [mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [act_inv']
  · exact fun h => ⟨_, h, act_inv g v⟩

omit [Fintype V] in
lemma single_act (g : Equiv.Perm (Fin k)) (c : Finset V) (d : Equiv.Perm (Fin k)) :
    (single c d).image (act g) = single c (d * g⁻¹) := by
  simp [single, act]

omit [Fintype V] in
lemma edge_act (g : Equiv.Perm (Fin k)) (c F : Finset V) (d : Equiv.Perm (Fin k)) :
    (edge X c F d).image (act g) = edge X c F (d * g⁻¹) := by
  simp [edge, act, image_insert, mul_assoc]

/-- The group of all permutations as a symmetry of the cover. -/
noncomputable def deck (S : Scenario V O) (X : Cover V k) : Symmetry (cov S X) (Equiv.Perm (Fin k)) where
  onC g C := C.image (act g)
  onA g f := fun v => f (act g⁻¹ v)
  onL g ρ := fun v => ρ (act g⁻¹ v)
  onC_mul g h C := by
    rw [image_image]
    exact image_congr fun v _ => act_mul g h v
  onC_one C := by
    rw [show (act 1 : Node V k → Node V k) = id from funext act_one, image_id]
  onA_mul g h f := funext fun v => by rw [mul_inv_rev, act_mul]
  onL_inj g ρ ρ' h := funext fun v => by
    have := congrFun h (act g v)
    simpa only [act_inv'] using this
  ctx_mem g C h := by
    rw [mem_cov] at h ⊢
    rcases h with ⟨c, hc, d, rfl⟩ | ⟨c, hc, F, h1, h2, d, rfl⟩
    · exact Or.inl ⟨c, hc, _, single_act g c d⟩
    · exact Or.inr ⟨c, hc, F, h1, h2, _, edge_act g c F d⟩
  adm_iff g C ρ := by
    have e : ∀ (A : Finset V) (b : Bool) (d : Equiv.Perm (Fin k)), act g⁻¹ (A, b, d * g⁻¹) = (A, b, d) :=
      fun A b d => by simp [act]
    constructor
    · intro h c d τ hτ
      obtain ⟨h1, h2⟩ := h c (d * g⁻¹) τ (by simpa only [e] using hτ)
      exact ⟨h1, fun F d' σ hσ => h2 F (d' * g⁻¹) σ (by simpa only [e] using hσ)⟩
    · intro h c d τ hτ
      obtain ⟨h1, h2⟩ := h c _ τ hτ
      exact ⟨h1, fun F d' σ hσ => h2 F _ σ hσ⟩
  res g C f := funext fun v => by simp only [ofGlobal, mem_act]

omit [Fintype V] [DecidableEq V] in
/-- The group acts freely on the copies. -/
theorem deck_free {g : Equiv.Perm (Fin k)} {v : Node V k} (h : act g v = v) : g = 1 := by
  have := congrArg (fun v : Node V k => v.2.2) h
  simpa [act] using this

/-! ### Sections of the cover -/

/-- The section pulled back to the permutations. -/
def pull [NeZero k] (val ov : Finset V → Fin k → Loc V O) : Node V k → Loc V O
  | (c, true, d) => val c (d 0)
  | (F, false, d) => ov F (d 0)

omit [Fintype O] [DecidableEq O] in
theorem pull_global [NeZero k] {val ov : Finset V → Fin k → Loc V O} (h : IsSection S X val ov) :
    IsGlobal (cov S X) (pull val ov) := by
  intro C hC
  rcases mem_cov.1 hC with ⟨c, hc, d, rfl⟩ | ⟨c, hc, F, hF, hFc, d, rfl⟩
  · intro c' d' τ hτ
    simp only [ofGlobal, single, mem_singleton] at hτ
    split_ifs at hτ with e
    · simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨Option.some.inj hτ ▸ h.1 _ hc _, fun F d'' σ hσ => ?_⟩
      simp [ofGlobal, single] at hσ
  · intro c' d' τ hτ
    simp only [ofGlobal, edge, mem_insert, mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and, and_false,
      or_false, true_and] at hτ
    split_ifs at hτ with e
    · obtain ⟨rfl, rfl⟩ := e
      refine ⟨Option.some.inj hτ ▸ h.1 _ hc _, fun F' d'' σ hσ => ?_⟩
      simp only [ofGlobal, edge, mem_insert, mem_singleton, Prod.mk.injEq, Bool.false_eq_true, false_and, and_false,
        false_or, true_and] at hσ
      split_ifs at hσ with e'
      · obtain ⟨rfl, rfl⟩ := e'
        rw [← Option.some.inj hσ, ← Option.some.inj hτ]
        exact (h.2 _ hc _ hF hFc _).symm

omit [Fintype V] [Fintype O] [DecidableEq O] in
/-- Values on the contexts that agree on the overlaps come from one global section. -/
lemma glue (hne : S.ctx.Nonempty) {a b : Finset V → Loc V O} (h1 : ∀ c ∈ S.ctx, S.adm c (a c) ∧ ∃ f, a c = ofGlobal c f)
    (h2 : ∀ c ∈ S.ctx, ∀ F, IsOverlap S F → F ⊆ c → restr F (a c) = b F) : ∃ f, IsGlobal S f := by
  classical
  obtain ⟨c0, h0⟩ := hne
  have hO : Nonempty (V → O) := (h1 c0 h0).2.nonempty
  choose! f hf using fun c (hc : c ∈ S.ctx) => (h1 c hc).2
  let h : V → O := fun v => if H : ∃ c ∈ S.ctx, v ∈ c then f H.choose v else f c0 v
  have key : ∀ c ∈ S.ctx, ofGlobal c h = a c := fun c hc => by
    rw [hf c hc]
    funext v
    simp only [ofGlobal]
    split_ifs with hv
    · have H : ∃ c ∈ S.ctx, v ∈ c := ⟨c, hc, hv⟩
      obtain ⟨m1, m2⟩ := H.choose_spec
      have e : h v = f H.choose v := dite_eq_left H
      rw [e]
      by_cases hcc : H.choose = c
      · rw [hcc]
      · have hF : IsOverlap S (H.choose ∩ c) := ⟨_, m1, c, hc, hcc, rfl, v, mem_inter.2 ⟨m2, hv⟩⟩
        have e1 := (h2 _ m1 _ hF inter_subset_left).trans (h2 c hc _ hF inter_subset_right).symm
        rw [hf _ m1, hf c hc] at e1
        have e2 := congrFun e1 v
        simpa [restr, ofGlobal, m2, hv] using e2
    · rfl
  exact ⟨h, fun c hc => by rw [key c hc]; exact (h1 c hc).1⟩

omit [Fintype O] [DecidableEq O] in
/-- A global section of the cover that the group leaves fixed gives a global section of the scenario. -/
theorem not_fixed (hne : S.ctx.Nonempty) (h : ¬ ∃ f, IsGlobal S f) : ¬ ∃ s, IsSymGlobal (deck S X) s := by
  rintro ⟨s, hs, hfix⟩
  have hinv : ∀ (A : Finset V) (b : Bool) (d : Equiv.Perm (Fin k)), s (A, b, d) = s (A, b, 1) := fun A b d => by
    have h2 := congrFun (hfix d) (A, b, 1)
    simp only [deck, act, inv_inv, one_mul] at h2
    exact h2
  refine h (glue hne (a := fun c => s (c, true, 1)) (b := fun F => s (F, false, 1)) (fun c hc => ?_)
    fun c hc F hF hFc => ?_)
  · exact (hs _ (mem_cov.2 (Or.inl ⟨c, hc, 1, rfl⟩)) c 1 _ (by simp [ofGlobal, single])).1
  · have := (hs _ (mem_cov.2 (Or.inr ⟨c, hc, F, hF, hFc, 1, rfl⟩)) c 1 _ (by simp [ofGlobal, edge]; rfl)).2 F
      (X c F * 1) _ (by simp [ofGlobal, edge]; rfl)
    rw [← this, hinv]

/-! ### The division of the cover -/

/-- A permutation takes 0 to every copy equally often. -/
lemma count_perm [NeZero k] (P : Fin k → Prop) [DecidablePred P] :
    (#(univ.filter fun g : Equiv.Perm (Fin k) => P (g 0)) : ℝ) / Fintype.card (Equiv.Perm (Fin k)) =
      (#(univ.filter P) : ℝ) / k := by
  have fib : ∀ i : Fin k, #(univ.filter fun g : Equiv.Perm (Fin k) => g 0 = i) =
      #(univ.filter fun g : Equiv.Perm (Fin k) => g 0 = 0) := fun i =>
    card_equiv (Equiv.mulLeft (Equiv.swap i 0)) fun g => by
      simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have all : ∀ (Q : Fin k → Prop) [DecidablePred Q], #(univ.filter fun g : Equiv.Perm (Fin k) => Q (g 0)) =
      #(univ.filter Q) * #(univ.filter fun g : Equiv.Perm (Fin k) => g 0 = 0) := fun Q _ => by
    rw [card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm (Fin k) => g 0) (t := univ.filter Q)
      fun g hg => by simpa using hg]
    rw [sum_congr rfl fun i hi => ?_, sum_const, smul_eq_mul]
    rw [← fib i, filter_filter]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
  have hk : Fintype.card (Equiv.Perm (Fin k)) = k * #(univ.filter fun g : Equiv.Perm (Fin k) => g 0 = 0) := by
    have := all fun _ => True
    simpa using this
  have hk0 : Fintype.card (Equiv.Perm (Fin k)) ≠ 0 := Fintype.card_ne_zero
  rw [hk] at hk0
  have hm : (#(univ.filter fun g : Equiv.Perm (Fin k) => g 0 = 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (right_ne_zero_of_mul hk0)
  rw [all P, hk]
  push_cast
  exact mul_div_mul_right _ _ hm

/-- The division of the cover has at every copy of a context the descent of the section. -/
theorem division_eq [NeZero k] (S : Scenario V O) (X : Cover V k) (val ov : Finset V → Fin k → Loc V O) (c : Finset V)
    (d : Equiv.Perm (Fin k)) (ρ : Loc V O) :
    mix (avg (deck S X) (pull val ov)) (single c d) (ofGlobal (single c d) fun _ => ρ) = descent k val c ρ := by
  have e : ∀ g, ofGlobal (single c d) ((deck S X).onA g (pull val ov)) = (ofGlobal (single c d) fun _ => ρ) ↔
      val c ((d * g) 0) = ρ := fun g => by
    have hv : (deck S X).onA g (pull val ov) (c, true, d) = val c ((d * g) 0) := by
      simp [deck, act, pull]
    constructor
    · intro h
      have := congrFun h (c, true, d)
      simpa [ofGlobal, single, hv] using this
    · intro h
      funext v
      simp only [ofGlobal, single, mem_singleton]
      split_ifs with hvv
      · rw [hvv, hv, h]
      · rfl
  unfold avg
  rw [mix_avg]
  simp only [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, descent, ← count_perm fun i => val c i = ρ]
  congr 2
  exact card_equiv (Equiv.mulLeft d) fun g => by
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, Equiv.coe_mulLeft]

/-- **The converse of division** (*Covers and Division*, corollary of Section 3, part 2). A scenario without a global
section that has an empirical model e with probabilities in k-ths has a finite cover with these properties: a group acts
freely on its copies, it is at level 3 for this group, and the division of one of its global sections has at every copy
of a context c the distribution e c. -/
theorem converse_division [NeZero k] (hne : S.ctx.Nonempty) (h : ¬ ∃ f, IsGlobal S f) {e : Finset V → Loc V O → ℝ}
    (he : Model S e) (hk : ∀ c ∈ S.ctx, ∀ ρ, ∃ m : ℕ, e c ρ = m / k) :
    ∃ X : Cover V k, Level3 (deck S X) ∧ ∃ s, IsGlobal (cov S X) s ∧
      ∀ c ∈ S.ctx, ∀ d ρ, mix (avg (deck S X) s) (single c d) (ofGlobal (single c d) fun _ => ρ) = e c ρ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  obtain ⟨X, val, ov, hX, hd⟩ := exists_section he fun c hc ρ => by
    obtain ⟨m, hm⟩ := hk c hc ρ
    exact ⟨m, by rw [hm, div_mul_cancel₀ _ hk0]⟩
  refine ⟨X, ⟨⟨_, pull_global hX⟩, not_fixed hne h⟩, _, pull_global hX, fun c hc d ρ => ?_⟩
  rw [division_eq, hd c hc]

/-! ### Vertices -/

/-- A vertex of the polytope of models: a model that is not a proper mixture of two others. -/
def Vertex (S : Scenario V O) (e : Finset V → Loc V O → ℝ) : Prop :=
  Model S e ∧ ∀ a b, Model S a → Model S b → ∀ t : ℝ, 0 < t → t < 1 →
    (∀ c ∈ S.ctx, ∀ ρ, e c ρ = t * a c ρ + (1 - t) * b c ρ) → ∀ c ∈ S.ctx, ∀ ρ, e c ρ = a c ρ

/-- A mixture of models is a model. -/
lemma model_mix {J : Type*} [Fintype J] {w : J → ℝ} (h0 : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    {m : J → Finset V → Loc V O → ℝ} (hm : ∀ j, Model S (m j)) : Model S fun c ρ => ∑ j, w j * m j c ρ where
  nonneg c ρ := sum_nonneg fun j _ => mul_nonneg (h0 j) ((hm j).nonneg c ρ)
  total c hc := by
    rw [sum_comm]
    simp only [← mul_sum, (hm _).total c hc, mul_one, h1]
  supp c hc ρ h := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (hm j).supp c hc ρ (right_ne_zero_of_mul hj)
  compat c hc c' hc' τ := by
    have e : ∀ d, marg (fun ρ => ∑ j, w j * m j d ρ) (c ∩ c') τ = ∑ j, w j * marg (m j d) (c ∩ c') τ := fun d => by
      unfold marg
      rw [sum_comm]
      simp only [mul_sum]
    rw [e, e]
    exact sum_congr rfl fun j _ => by rw [(hm j).compat c hc c' hc']

/-- A vertex has probabilities in k-ths for some k. -/
theorem vertex_kths {e : Finset V → Loc V O → ℝ} (he : Vertex S e) :
    ∃ k : ℕ, 0 < k ∧ ∀ c ∈ S.ctx, ∀ ρ, ∃ m : ℕ, e c ρ = m / k := by
  classical
  obtain ⟨J, _, w, k, hk0, X, val, ov, h0, h1, hX, hs⟩ := OverlapMixtures.prop3_3 S he.1
  have hm : ∀ j, Model S (descent k (val j)) := fun j => descent_model (hX j)
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  refine ⟨k, Nat.pos_of_ne_zero (NeZero.ne k), fun c hc ρ => ?_⟩
  suffices h : e c ρ = descent k (val j) c ρ from ⟨_, h⟩
  have hle : w j ≤ 1 := h1 ▸ single_le_sum (fun i _ => h0 i) (mem_univ j)
  have hrest : ∀ f : J → ℝ, ∑ i, w i * f i = w j * f j + ∑ i ∈ univ.erase j, w i * f i := fun f =>
    (add_sum_erase _ _ (mem_univ j)).symm
  have hsum : ∑ i ∈ univ.erase j, w i = 1 - w j := by
    rw [← h1, ← add_sum_erase _ _ (mem_univ j)]; ring
  rcases hle.lt_or_eq with hlt | heq
  · have hpos : 0 < 1 - w j := sub_pos.2 hlt
    let w' : J → ℝ := fun i => if i = j then 0 else w i / (1 - w j)
    have hw' : ∀ f : J → ℝ, ∑ i, w' i * f i = (∑ i ∈ univ.erase j, w i * f i) / (1 - w j) := fun f => by
      rw [← add_sum_erase _ _ (mem_univ j), sum_div]
      simp only [w', ite_true, zero_mul, zero_add]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (ne_of_mem_erase hi)]; ring
    refine he.2 _ (fun c ρ => ∑ i, w' i * descent k (val i) c ρ) (hm j) (model_mix (fun i => ?_) ?_ hm) (w j)
      (lt_of_le_of_ne (h0 j) (Ne.symm hj)) hlt (fun c hc ρ => ?_) c hc ρ
    · simp only [w']; split_ifs
      · exact le_rfl
      · exact div_nonneg (h0 i) hpos.le
    · have := hw' fun _ => 1
      simp only [mul_one] at this
      rw [this, hsum, div_self hpos.ne']
    · rw [hs c hc ρ, hrest, hw', mul_div_cancel₀ _ hpos.ne']
  · have hz : ∀ i ∈ univ.erase j, w i = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 (by rw [hsum, heq, sub_self])
    rw [hs c hc ρ, hrest, heq, one_mul, sum_eq_zero fun i hi => by rw [hz i hi, zero_mul], add_zero]

/-- Part 2 of the corollary as it is stated: every vertex is such a division. -/
theorem vertex_division (hne : S.ctx.Nonempty) (h : ¬ ∃ f, IsGlobal S f) {e : Finset V → Loc V O → ℝ}
    (he : Vertex S e) : ∃ k : ℕ, ∃ X : Cover V k, Level3 (deck S X) ∧ ∃ s, IsGlobal (cov S X) s ∧
      ∀ c ∈ S.ctx, ∀ d ρ, mix (avg (deck S X) s) (single c d) (ofGlobal (single c d) fun _ => ρ) = e c ρ := by
  obtain ⟨k, hk, hkk⟩ := vertex_kths he
  have : NeZero k := ⟨hk.ne'⟩
  exact ⟨k, converse_division hne h he.1 hkk⟩

end ConverseDivision
