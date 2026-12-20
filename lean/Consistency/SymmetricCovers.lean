/-
  Symmetric models as descents of symmetric sections: *Covers and Division* (`notes/consistency/covers-and-division.md`),
  Proposition 4, in the frame of `Scenarios.lean`.

  A finite group G acts on a scenario, as a group action that commutes with intersection and restriction
  (`Symmetry.Lawful`). The action lifts to a cover of the graph of overlaps if every element takes the copies of a
  context c to the copies of g c, and those of an overlap F to those of g F, as a group action that respects the edges
  (`Lift`). Nothing asks this action to be free.

  * `sym_of_fixed`: the descent of a section fixed by a lifted action is a model fixed by G.
  * `bigX`, `bigVal`, `bigOv`: for a cover X with a section the disjoint union of its translates g X, with the
    translates of the section. Copy (g, i) of a context c carries the value of copy i of g⁻¹ c, moved by g, and h takes
    copy (g, i) to copy (h g, i) (`bigLift`, `big_section`, `big_fixed`).
  * `big_descent`: its descent is the average of the translates of the descent.
  * `prop4`: **Proposition 4**: the empirical models fixed by G are exactly the mixtures of descents of fixed sections on
    finite covers to which the action lifts.
  * `sym_model_iff`: a model fixed by G exists exactly when some finite cover with a lifted action has a fixed section.
-/
module

public import Mathlib
public import Consistency.OverlapMixtures

@[expose] public section

open Finset Scenarios OverlapCovers OverlapMixtures

namespace SymmetricCovers

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] {S : Scenario V O} {G : Type*} [Group G]

/-- A lift of the action to a cover: copy i of the context c goes to copy `onCtx g c i` of g c, copy j of the overlap F
to copy `onOv g F j` of g F, as a group action that respects the edges. -/
structure Lift (Y : Symmetry S G) {k : ℕ} (X : Cover V k) where
  onCtx : G → Finset V → Equiv.Perm (Fin k)
  onOv : G → Finset V → Equiv.Perm (Fin k)
  ctx_mul : ∀ g h c i, onCtx (g * h) c i = onCtx g (Y.onC h c) (onCtx h c i)
  ov_mul : ∀ g h F j, onOv (g * h) F j = onOv g (Y.onC h F) (onOv h F j)
  edge : ∀ g, ∀ c ∈ S.ctx, ∀ F, IsOverlap S F → F ⊆ c → ∀ i,
    X (Y.onC g c) (Y.onC g F) (onCtx g c i) = onOv g F (X c F i)

/-- The section is fixed by the lifted action. -/
def Fixed {Y : Symmetry S G} {k : ℕ} {X : Cover V k} (L : Lift Y X) (val ov : Finset V → Fin k → Loc V O) : Prop :=
  (∀ g, ∀ c ∈ S.ctx, ∀ i, val (Y.onC g c) (L.onCtx g c i) = Y.onL g (val c i)) ∧
    ∀ g F, IsOverlap S F → ∀ j, ov (Y.onC g F) (L.onOv g F j) = Y.onL g (ov F j)

omit [Fintype O] in
/-- The descent of a fixed section is fixed. -/
theorem sym_of_fixed {Y : Symmetry S G} {k : ℕ} {X : Cover V k} {L : Lift Y X} {val ov : Finset V → Fin k → Loc V O}
    (h : Fixed L val ov) : SymModel Y (descent k val) := by
  intro g c hc ρ
  unfold descent
  congr 2
  refine (card_equiv (L.onCtx g c) fun i => ?_).symm
  simp only [mem_filter, mem_univ, true_and, h.1 g c hc i, (Y.onL_inj g).eq_iff]

/-! ### The action on contexts and overlaps -/

variable (Y : Symmetry S G)

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma onC_inv (g : G) (c : Finset V) : Y.onC g (Y.onC g⁻¹ c) = c := by rw [← Y.onC_mul, mul_inv_cancel, Y.onC_one]

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma inv_onC (g : G) (c : Finset V) : Y.onC g⁻¹ (Y.onC g c) = c := by rw [← Y.onC_mul, inv_mul_cancel, Y.onC_one]

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma onC_sub (hY : Y.Lawful) (g : G) {F c : Finset V} (h : F ⊆ c) : Y.onC g F ⊆ Y.onC g c := by
  rw [← inter_eq_left] at h ⊢
  rw [← hY.onC_inter, h]

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma onC_empty (hY : Y.Lawful) (g : G) : Y.onC g ∅ = ∅ := by
  have := onC_sub Y hY g (empty_subset (Y.onC g⁻¹ ∅))
  rwa [onC_inv, subset_empty] at this

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma overlap_act (hY : Y.Lawful) (g : G) {F : Finset V} (h : IsOverlap S F) : IsOverlap S (Y.onC g F) := by
  obtain ⟨c, hc, c', hc', hne, rfl, hn⟩ := h
  refine ⟨_, Y.ctx_mem g c hc, _, Y.ctx_mem g c' hc', fun e => hne ?_, hY.onC_inter g c c', ?_⟩
  · rw [← inv_onC Y g c, e, inv_onC]
  · rw [nonempty_iff_ne_empty] at hn ⊢
    intro e
    apply hn
    rw [← inv_onC Y g (c ∩ c'), e, onC_empty Y hY]

/-! ### The union of the translates of a cover -/

variable [Fintype G] {k : ℕ}

/-- The copies (g, i), numbered. -/
noncomputable def num (G : Type*) [Fintype G] (k : ℕ) : G × Fin k ≃ Fin (Fintype.card G * k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Over an edge copy (g, i) is joined as copy i in the cover moved by g. -/
noncomputable def bigX (X : Cover V k) : Cover V (Fintype.card G * k) := fun c F =>
  (num G k).permCongr
    { toFun := fun p => (p.1, X (Y.onC p.1⁻¹ c) (Y.onC p.1⁻¹ F) p.2)
      invFun := fun p => (p.1, (X (Y.onC p.1⁻¹ c) (Y.onC p.1⁻¹ F)).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

/-- Copy (g, i) carries the value of copy i at g⁻¹ c, moved by g. -/
noncomputable def bigVal (val : Finset V → Fin k → Loc V O) (c : Finset V) (j : Fin (Fintype.card G * k)) : Loc V O :=
  Y.onL ((num G k).symm j).1 (val (Y.onC ((num G k).symm j).1⁻¹ c) ((num G k).symm j).2)

/-- h takes copy (g, i) to copy (h g, i). -/
noncomputable def shift (k : ℕ) (h : G) : Equiv.Perm (Fin (Fintype.card G * k)) :=
  (num G k).permCongr (Equiv.prodCongr (Equiv.mulLeft h) (Equiv.refl _))

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma bigX_num (X : Cover V k) (c F : Finset V) (g : G) (i : Fin k) :
    bigX Y X c F (num G k (g, i)) = num G k (g, X (Y.onC g⁻¹ c) (Y.onC g⁻¹ F) i) := by
  simp [bigX, Equiv.permCongr_apply]

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma bigVal_num (val : Finset V → Fin k → Loc V O) (c : Finset V) (g : G) (i : Fin k) :
    bigVal Y val c (num G k (g, i)) = Y.onL g (val (Y.onC g⁻¹ c) i) := by
  simp [bigVal]

lemma shift_num (h g : G) (i : Fin k) : shift k h (num G k (g, i)) = num G k (h * g, i) := by
  simp [shift, Equiv.permCongr_apply]

omit [Fintype V] [Fintype O] [DecidableEq O] [Fintype G] in
lemma back (h g : G) (c : Finset V) : Y.onC (h * g)⁻¹ (Y.onC h c) = Y.onC g⁻¹ c := by
  rw [← Y.onC_mul, mul_inv_rev, inv_mul_cancel_right]

/-- The action of G lifts to the union of the translates. -/
noncomputable def bigLift (X : Cover V k) : Lift Y (bigX Y X) where
  onCtx h _ := shift k h
  onOv h _ := shift k h
  ctx_mul g h _ j := by
    obtain ⟨⟨a, i⟩, rfl⟩ := (num G k).surjective j
    rw [shift_num, shift_num, shift_num, mul_assoc]
  ov_mul g h _ j := by
    obtain ⟨⟨a, i⟩, rfl⟩ := (num G k).surjective j
    rw [shift_num, shift_num, shift_num, mul_assoc]
  edge g c _ F _ _ j := by
    obtain ⟨⟨a, i⟩, rfl⟩ := (num G k).surjective j
    rw [shift_num, bigX_num, bigX_num, shift_num, back, back]

variable {Y}

omit [Fintype V] [Fintype O] [DecidableEq O] in
/-- The translates of a section form a section of the union. -/
theorem big_section (hY : Y.Lawful) {X : Cover V k} {val ov : Finset V → Fin k → Loc V O} (h : IsSection S X val ov) :
    IsSection S (bigX Y X) (bigVal Y val) (bigVal Y ov) := by
  refine ⟨fun c hc j => ?_, fun c hc F hF hFc j => ?_⟩
  · obtain ⟨⟨g, i⟩, rfl⟩ := (num G k).surjective j
    obtain ⟨h1, f, h2⟩ := h.1 _ (Y.ctx_mem g⁻¹ c hc) i
    rw [bigVal_num]
    constructor
    · have := (Y.adm_iff g _ _).2 h1
      rwa [onC_inv] at this
    · refine ⟨Y.onA g f, ?_⟩
      have := Y.res g (Y.onC g⁻¹ c) f
      rw [onC_inv] at this
      rw [this, h2]
  · obtain ⟨⟨g, i⟩, rfl⟩ := (num G k).surjective j
    rw [bigX_num, bigVal_num, bigVal_num,
      ← h.2 _ (Y.ctx_mem g⁻¹ c hc) _ (overlap_act Y hY g⁻¹ hF) (onC_sub Y hY g⁻¹ hFc), ← hY.restr_onL, onC_inv]

omit [Fintype V] [Fintype O] [DecidableEq O] in
/-- This section is fixed by the lifted action. -/
theorem big_fixed (hY : Y.Lawful) (X : Cover V k) (val ov : Finset V → Fin k → Loc V O) :
    Fixed (bigLift Y X) (bigVal Y val) (bigVal Y ov) := by
  constructor
  · intro g c _ j
    obtain ⟨⟨a, i⟩, rfl⟩ := (num G k).surjective j
    show bigVal Y val _ (shift k g _) = _
    rw [shift_num, bigVal_num, bigVal_num, back, hY.onL_mul]
  · intro g F _ j
    obtain ⟨⟨a, i⟩, rfl⟩ := (num G k).surjective j
    show bigVal Y ov _ (shift k g _) = _
    rw [shift_num, bigVal_num, bigVal_num, back, hY.onL_mul]

omit [Fintype O] in
/-- The descent of the union is the average of the translates of the descent. -/
theorem big_descent (hY : Y.Lawful) (val : Finset V → Fin k → Loc V O) (c : Finset V) (ρ : Loc V O) :
    descent (Fintype.card G * k) (bigVal Y val) c ρ =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, descent k val (Y.onC g⁻¹ c) (Y.onL g⁻¹ ρ) := by
  have e : #(univ.filter fun j => bigVal Y val c j = ρ) =
      ∑ g : G, #(univ.filter fun i => val (Y.onC g⁻¹ c) i = Y.onL g⁻¹ ρ) := by
    rw [← card_sigma]
    refine (card_equiv ((Equiv.sigmaEquivProd G (Fin k)).trans (num G k)) fun p => ?_).symm
    obtain ⟨g, i⟩ := p
    simp only [mem_sigma, mem_univ, true_and, mem_filter, Equiv.trans_apply, Equiv.sigmaEquivProd_apply, bigVal_num]
    constructor
    · intro h; rw [h, ← hY.onL_mul, mul_inv_cancel, hY.onL_one]
    · intro h; rw [← h, ← hY.onL_mul, inv_mul_cancel, hY.onL_one]
  unfold descent
  rw [e, ← sum_div]
  push_cast
  rw [div_mul_eq_div_div, div_right_comm, inv_mul_eq_div, div_right_comm]

/-! ### Proposition 4 -/

/-- A mixture of models is a model. -/
lemma mixture_model {J : Type*} [Fintype J] {w : J → ℝ} {d : J → Finset V → Loc V O → ℝ} (h0 : ∀ j, 0 ≤ w j)
    (h1 : ∑ j, w j = 1) (hd : ∀ j, Model S (d j)) : Model S fun c ρ => ∑ j, w j * d j c ρ where
  nonneg c ρ := sum_nonneg fun j _ => mul_nonneg (h0 j) ((hd j).nonneg c ρ)
  total c hc := by
    rw [sum_comm]
    simp only [← mul_sum, (hd _).total c hc, mul_one, h1]
  supp c hc ρ h := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (hd j).supp c hc ρ (right_ne_zero_of_mul hj)
  compat c hc c' hc' τ := by
    have e : ∀ c T, marg (fun ρ => ∑ j, w j * d j c ρ) T τ = ∑ j, w j * marg (d j c) T τ := fun c T => by
      unfold marg
      rw [sum_comm]
      simp only [mul_sum]
    rw [e, e]
    exact sum_congr rfl fun j _ => by rw [(hd j).compat c hc c' hc' τ]

/-- **Proposition 4**: the models fixed by G are exactly the mixtures of descents of fixed sections, on finite covers to
which the action lifts. (The equation is asked at the contexts, where alone a model has a meaning.) -/
theorem prop4 (hY : Y.Lawful) (e : Finset V → Loc V O → ℝ) :
    (∃ e', Model S e' ∧ SymModel Y e' ∧ ∀ c ∈ S.ctx, ∀ ρ, e c ρ = e' c ρ) ↔
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (k : ℕ) (_ : NeZero k) (X : J → Cover V k) (L : ∀ j, Lift Y (X j))
        (val ov : J → Finset V → Fin k → Loc V O), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        (∀ j, IsSection S (X j) (val j) (ov j)) ∧ (∀ j, Fixed (L j) (val j) (ov j)) ∧
        ∀ c ∈ S.ctx, ∀ ρ, e c ρ = ∑ j, w j * descent k (val j) c ρ := by
  constructor
  · rintro ⟨e', he, hs, hee⟩
    obtain ⟨J, hJ, w, k, hk, X, val, ov, h0, h1, hX, hsum⟩ := prop3_3 S he
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨J, hJ, w, Fintype.card G * k, ⟨mul_ne_zero Fintype.card_ne_zero (NeZero.ne k)⟩, fun j => bigX Y (X j),
      fun j => bigLift Y (X j), fun j => bigVal Y (val j), fun j => bigVal Y (ov j), h0, h1,
      fun j => big_section hY (hX j), fun j => big_fixed hY (X j) (val j) (ov j), fun c hc ρ => ?_⟩
    have a : ∀ g : G, e' c ρ = ∑ j, w j * descent k (val j) (Y.onC g⁻¹ c) (Y.onL g⁻¹ ρ) := fun g => by
      rw [← hsum _ (Y.ctx_mem g⁻¹ c hc), hs g⁻¹ c hc]
    have b : (Fintype.card G : ℝ) * e' c ρ = ∑ g : G, ∑ j, w j * descent k (val j) (Y.onC g⁻¹ c) (Y.onL g⁻¹ ρ) := by
      rw [← sum_congr rfl fun g _ => a g, sum_const, card_univ, nsmul_eq_mul]
    rw [hee c hc]
    rw [← mul_right_inj' hG, b, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, big_descent hY, mul_left_comm (Fintype.card G : ℝ), mul_inv_cancel_left₀ hG]
  · rintro ⟨J, hJ, w, k, hk, X, L, val, ov, h0, h1, hX, hL, hsum⟩
    refine ⟨_, mixture_model h0 h1 fun j => descent_model (hX j), fun g c hc ρ => ?_, hsum⟩
    exact sum_congr rfl fun j _ => by rw [sym_of_fixed (hL j) g c hc ρ]

/-- A model fixed by G exists exactly when some finite cover with a lifted action has a fixed section. -/
theorem sym_model_iff (hY : Y.Lawful) : (∃ e, Model S e ∧ SymModel Y e) ↔
    ∃ (k : ℕ) (_ : NeZero k) (X : Cover V k) (L : Lift Y X) (val ov : Finset V → Fin k → Loc V O),
      IsSection S X val ov ∧ Fixed L val ov := by
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨J, hJ, w, k, hk, X, L, val, ov, -, h1, hX, hL, -⟩ := (prop4 hY e).1 ⟨e, he, hs, fun _ _ _ => rfl⟩
    obtain ⟨j⟩ : Nonempty J := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at h1
    exact ⟨k, hk, X j, L j, val j, ov j, hX j, hL j⟩
  · rintro ⟨k, hk, X, L, val, ov, hX, hL⟩
    exact ⟨_, descent_model hX, sym_of_fixed hL⟩

end SymmetricCovers
