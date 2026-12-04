/-
  The converse of division beyond loops: *Covers and Division*, Section 3, Proposition 3 (1) and
  (2), for any finite scenario in the frame of `Scenarios.lean` (*Four Levels of Obstruction in
  Social Choice*, Section 2).

  The graph of overlaps of a scenario has a node for every context and for every overlap, a
  non-empty intersection of two different contexts (`IsOverlap`), and an edge from a context to
  every overlap it contains. A k-fold cover is given by a bijection of the k copies over every
  edge (`Cover k`: copy i of the context c is joined to copy `X c F i` of the overlap F). A
  section of it (`IsSection`) gives every copy of a context an admissible local assignment on that
  context, and every copy of an overlap a local assignment, so that each copy of a context
  restricts on an overlap to the value of the copy it is joined to. Its descent (`descent`) gives
  every context the uniform distribution over the values of its k copies.

  * `marg_descent`: the marginal of a descent counts the copies with the given restriction.
  * `descent_model` (Proposition 3 (1)): the descent of a section of a k-fold cover is an
    empirical model, with full compatibility.
  * `exists_section` (Proposition 3 (2)): an empirical model whose probabilities are multiples of
    1/k is the descent of a section of a k-fold cover. The bijection over an edge comes from two
    lists of the same values up to order (`exists_perm`).
  * `descent_kths`: a descent from k copies has probabilities in k-ths; with `exists_section`
    this is part 4 of the corollary of Section 3 (the least number of copies is the least common
    denominator of the probabilities).
  * `model_of_section`: the direction "if" of part 1 of the corollary.

  Not here: Proposition 3 (3), that every empirical model is a mixture of such descents, and with
  it the direction "only if" of part 1 of the corollary and part 3. They rest on the vertices of the
  polytope of models having rational coordinates, which is not formalised. Part 2 of the corollary
  (a group acting freely on a cover) uses coverings of graphs and is not here either; for loops it
  is `LoopScenario.cover_level3`. The lemma on the presentation by overlaps is not restated: the
  sections here are stated directly on the contexts and overlaps of the scenario.
-/

module

public import Scenarios

@[expose] public section

open Finset Scenarios

namespace OverlapCovers

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

/-! ### Covers of the graph of overlaps and their sections -/

/-- An overlap: a non-empty intersection of two different contexts. -/
def IsOverlap (S : Scenario V O) (F : Finset V) : Prop :=
  ∃ c ∈ S.ctx, ∃ c' ∈ S.ctx, c ≠ c' ∧ F = c ∩ c' ∧ F.Nonempty

/-- A k-fold cover of the graph of overlaps: over the edge from the context c to the overlap F,
copy i of c is joined to copy `X c F i` of F. (Values away from the edges play no role.) -/
abbrev Cover (V : Type*) (k : ℕ) := Finset V → Finset V → Equiv.Perm (Fin k)

/-- A section of the cover `X`: copy i of the context c carries the local assignment `val c i`,
copy j of the overlap F carries `ov F j`. -/
def IsSection (S : Scenario V O) {k : ℕ} (X : Cover V k) (val ov : Finset V → Fin k → Loc V O) :
    Prop :=
  (∀ c ∈ S.ctx, ∀ i, S.adm c (val c i) ∧ ∃ f, val c i = ofGlobal c f) ∧
  ∀ c ∈ S.ctx, ∀ F, IsOverlap S F → F ⊆ c → ∀ i, restr F (val c i) = ov F (X c F i)

/-- The descent of the values on the copies: the uniform distribution over the copies. -/
noncomputable def descent (k : ℕ) (val : Finset V → Fin k → Loc V O) (c : Finset V)
    (ρ : Loc V O) : ℝ :=
  (#(univ.filter (fun i => val c i = ρ)) : ℝ) / k

omit [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] in
lemma card_fiber_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (P : β → Prop) [DecidablePred P] :
    ∑ b ∈ univ.filter P, (#(univ.filter (fun a => g a = b)) : ℝ) =
      #(univ.filter (fun a => P (g a))) := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := univ.filter P)
    (fun a ha => by simpa using ha)]
  push_cast
  refine sum_congr rfl (fun b hb => ?_)
  congr 2
  ext a
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  constructor
  · intro h; exact ⟨h ▸ hb, h⟩
  · exact fun h => h.2

/-- The marginal of a descent counts the copies with the given restriction. -/
lemma marg_descent (k : ℕ) (val : Finset V → Fin k → Loc V O) (c T : Finset V)
    (τ : Loc V O) :
    marg (descent k val c) T τ = (#(univ.filter (fun i => restr T (val c i) = τ)) : ℝ) / k := by
  unfold marg descent
  rw [← sum_div, card_fiber_sum (val c) (fun ρ => restr T ρ = τ)]

lemma sum_descent (k : ℕ) [NeZero k] (val : Finset V → Fin k → Loc V O) (c : Finset V) :
    ∑ ρ, descent k val c ρ = 1 := by
  have := marg_descent k val c ∅ (fun _ => none)
  have hr : ∀ ρ : Loc V O, restr ∅ ρ = fun _ => none := fun ρ => by funext v; simp [restr]
  unfold marg at this
  simp only [hr, filter_true, card_univ, Fintype.card_fin] at this
  rw [this, div_self (Nat.cast_ne_zero.mpr (NeZero.ne k))]

/-! ### Proposition 3 (1): descents are empirical models -/

omit [Fintype O] in
/-- The bijection over an edge carries the copies of a context with a given restriction to the
copies of the overlap with that value. -/
lemma card_restr {S : Scenario V O} {k : ℕ} {X : Cover V k} {val ov : Finset V → Fin k → Loc V O}
    (h : IsSection S X val ov) {c F : Finset V} (hc : c ∈ S.ctx) (hF : IsOverlap S F)
    (hFc : F ⊆ c) (τ : Loc V O) :
    #(univ.filter (fun i => restr F (val c i) = τ)) = #(univ.filter (fun j => ov F j = τ)) := by
  simp_rw [h.2 c hc F hF hFc]
  exact card_equiv (X c F) (fun i => by simp)

/-- **Proposition 3 (1).** The descent of a section of a k-fold cover of the graph of overlaps
is an empirical model. -/
theorem descent_model {S : Scenario V O} {k : ℕ} [NeZero k] {X : Cover V k}
    {val ov : Finset V → Fin k → Loc V O} (h : IsSection S X val ov) :
    Model S (descent k val) where
  nonneg c ρ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total c _ := sum_descent k val c
  supp c hc ρ hρ := by
    obtain ⟨i, hi⟩ : ∃ i, val c i = ρ := by
      by_contra hn
      push Not at hn
      apply hρ
      simp [descent, filter_false_of_mem (fun i _ => hn i)]
    rw [← hi]
    exact h.1 c hc i
  compat c hc c' hc' τ := by
    by_cases hcc : c = c'
    · rw [hcc]
    by_cases hne : (c ∩ c').Nonempty
    · have hF : IsOverlap S (c ∩ c') := ⟨c, hc, c', hc', hcc, rfl, hne⟩
      rw [marg_descent, marg_descent, card_restr h hc hF inter_subset_left,
        card_restr h hc' hF inter_subset_right]
    · rw [not_nonempty_iff_eq_empty] at hne
      have hr : ∀ ρ : Loc V O, restr (c ∩ c') ρ = fun _ => none := fun ρ => by
        funext v; simp [restr, hne]
      simp only [marg, hr]
      by_cases hτ : (fun _ => none : Loc V O) = τ
      · simp only [hτ, filter_true]
        rw [sum_descent, sum_descent]
      · simp [hτ]

/-- **The corollary, part 1, "if".** If some finite cover of the graph of overlaps has a section,
the scenario has an empirical model. -/
theorem model_of_section {S : Scenario V O} {k : ℕ} [NeZero k] {X : Cover V k}
    {val ov : Finset V → Fin k → Loc V O} (h : IsSection S X val ov) : ∃ e, Model S e :=
  ⟨_, descent_model h⟩

/-! ### Proposition 3 (2): models in k-ths are descents -/

omit [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] in
/-- Two lists of the same values up to order differ by a bijection of the places. -/
lemma exists_perm {k : ℕ} {β : Type*} [DecidableEq β] (f g : Fin k → β)
    (h : ∀ b, #(univ.filter (fun i => f i = b)) = #(univ.filter (fun i => g i = b))) :
    ∃ π : Equiv.Perm (Fin k), ∀ i, g (π i) = f i := by
  have e : ∀ b, {i // f i = b} ≃ {i // g i = b} := fun b =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h b])
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun i => ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (e (f i) _).2

omit [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] in
/-- A list of length k in which every value `a` appears `n a` times. -/
lemma exists_list {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (n : α → ℕ)
    (hn : ∑ a, n a = k) : ∃ g : Fin k → α, ∀ a, #(univ.filter (fun i => g i = a)) = n a := by
  let e : (Σ a, Fin (n a)) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using hn)
  refine ⟨fun i => (e.symm i).1, fun a => ?_⟩
  rw [← Fintype.card_subtype, ← Fintype.card_fin (n a)]
  exact Fintype.card_congr
    ((e.symm.subtypeEquiv (p := fun i => (e.symm i).1 = a) (q := fun x => x.1 = a)
      (fun i => Iff.rfl)).trans
    { toFun := fun x => Fin.cast (by rw [x.2]) x.1.2
      invFun := fun j => ⟨⟨a, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨b, j⟩, rfl⟩; rfl
      right_inv := fun j => rfl })

/-- **Proposition 3 (2).** An empirical model whose probabilities are multiples of 1/k is the
descent of a section of a k-fold cover of the graph of overlaps. -/
theorem exists_section {S : Scenario V O} {k : ℕ} [NeZero k] {e : Finset V → Loc V O → ℝ}
    (he : Model S e) (hk : ∀ c ∈ S.ctx, ∀ ρ, ∃ m : ℕ, e c ρ * k = m) :
    ∃ X : Cover V k, ∃ val ov : Finset V → Fin k → Loc V O,
      IsSection S X val ov ∧ ∀ c ∈ S.ctx, ∀ ρ, descent k val c ρ = e c ρ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  -- the number of copies of each local assignment
  set n : Finset V → Loc V O → ℕ := fun c ρ => ⌊e c ρ * k⌋₊ with hn_def
  have hn : ∀ c ∈ S.ctx, ∀ ρ, (n c ρ : ℝ) = e c ρ * k := by
    intro c hc ρ
    obtain ⟨m, hm⟩ := hk c hc ρ
    simp [hn_def, hm]
  -- the lists of the contexts
  have hval : ∀ c, ∃ L : Fin k → Loc V O,
      c ∈ S.ctx → ∀ ρ, #(univ.filter (fun i => L i = ρ)) = n c ρ := by
    intro c
    by_cases hc : c ∈ S.ctx
    · obtain ⟨L, hL⟩ := exists_list (n c) (by
        have : ((∑ ρ, n c ρ : ℕ) : ℝ) = k := by
          push_cast
          simp_rw [hn c hc, ← sum_mul, he.total c hc, one_mul]
        exact_mod_cast this)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨fun _ _ => none, fun h => absurd h hc⟩
  choose val hval using hval
  have hdesc : ∀ c ∈ S.ctx, ∀ ρ, descent k val c ρ = e c ρ := by
    intro c hc ρ
    rw [descent, hval c hc, hn c hc, mul_div_cancel_right₀ _ hk0]
  -- the marginals of the model count the copies
  have hcount : ∀ c ∈ S.ctx, ∀ T τ,
      (#(univ.filter (fun i => restr T (val c i) = τ)) : ℝ) = marg (e c) T τ * k := by
    intro c hc T τ
    have : marg (e c) T τ = marg (descent k val c) T τ := by
      unfold marg
      exact sum_congr rfl (fun ρ _ => (hdesc c hc ρ).symm)
    rw [this, marg_descent, div_mul_cancel₀ _ hk0]
  -- for every overlap, a context containing it
  have hsel : ∀ F, ∃ c, IsOverlap S F → c ∈ S.ctx ∧ F ⊆ c := by
    intro F
    by_cases hF : IsOverlap S F
    · obtain ⟨c, hc, c', -, -, rfl, -⟩ := hF
      exact ⟨c, fun _ => ⟨hc, inter_subset_left⟩⟩
    · exact ⟨∅, fun h => absurd h hF⟩
  choose sel hsel using hsel
  let ov : Finset V → Fin k → Loc V O := fun F j => restr F (val (sel F) j)
  -- the bijections over the edges
  have hX : ∀ c F, ∃ π : Equiv.Perm (Fin k),
      c ∈ S.ctx → IsOverlap S F → F ⊆ c → ∀ i, restr F (val c i) = ov F (π i) := by
    intro c F
    by_cases hall : c ∈ S.ctx ∧ IsOverlap S F ∧ F ⊆ c
    · obtain ⟨hc, hF, hFc⟩ := hall
      obtain ⟨hs, hFs⟩ := hsel F hF
      obtain ⟨π, hπ⟩ := exists_perm (fun i => restr F (val c i)) (ov F) (fun τ => by
        apply Nat.cast_injective (R := ℝ)
        simp only [ov]
        rw [hcount c hc, hcount _ hs]
        congr 1
        obtain ⟨c1, hc1, c2, hc2, -, rfl, -⟩ := hF
        rw [marg_of_sub (e (sel (c1 ∩ c2))) (show c1 ∩ c2 ⊆ c ∩ sel (c1 ∩ c2) from
          subset_inter hFc hFs) τ, marg_of_sub (e c) (show c1 ∩ c2 ⊆ c ∩ sel (c1 ∩ c2) from
          subset_inter hFc hFs) τ]
        exact sum_congr rfl (fun τ' _ => he.compat c hc _ hs τ'))
      exact ⟨π, fun _ _ _ i => (hπ i).symm⟩
    · exact ⟨1, fun hc hF hFc => absurd ⟨hc, hF, hFc⟩ hall⟩
  choose X hX using hX
  refine ⟨X, val, ov, ⟨fun c hc i => ?_, fun c hc F hF hFc i => hX c F hc hF hFc i⟩, hdesc⟩
  have hpos : e c (val c i) ≠ 0 := by
    rw [← hdesc c hc]
    have : 0 < #(univ.filter (fun j => val c j = val c i)) :=
      card_pos.mpr ⟨i, by simp⟩
    exact div_ne_zero (by exact_mod_cast this.ne') hk0
  exact he.supp c hc _ hpos

omit [DecidableEq V] [Fintype O] in
/-- **The corollary, part 4**, the other half: a descent from k copies has probabilities in
k-ths. With `exists_section`, the least number of copies of which a model is the descent is the
least common denominator of its probabilities. -/
theorem descent_kths (k : ℕ) [NeZero k] (val : Finset V → Fin k → Loc V O) (c : Finset V)
    (ρ : Loc V O) : ∃ m : ℕ, descent k val c ρ * k = m :=
  ⟨#(univ.filter (fun i => val c i = ρ)),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k))⟩

end OverlapCovers
