/-
  The Gibbard–Satterthwaite scenario as a level (*Four Levels of Obstruction in Social Choice*,
  Section 5, "Gibbard–Satterthwaite"), in the frame of `Scenarios.lean`.

  The scenario `GSScenario.GS` (profiles as variables, pairs of profiles that differ in one
  voter's ballot as contexts, no gain by switching as admissibility) with unanimity added as a
  boundary condition (`UnanLoc`, scenario `GSU`): where every voter ranks a first, a is elected.
  The permutations of the voters act on profiles (`actP`) and so on contexts and assignments
  (`votersU`, `votersGS`); both actions are lawful (`votersU_lawful`).

  * `dict_global`: the dictatorships are global sections of `GSU`.
  * `margOf`: the one-profile marginals of an empirical model, read off any context holding the
    profile (`hasMarginals_margOf`, `margOf_nonneg`, `margOf_sum`).
  * `models_dict`: with at least three alternatives, the marginals of every empirical model of
    `GSU` are a mixture of dictatorships (from `RandomDictatorship.random_dictatorship`).
  * `sym_uniform`: the marginals of a symmetric empirical model are random dictatorship, each
    voter with weight 1/n (from `GSCorollary.anonymous_uniform`).
  * `level3`: with at least three alternatives and two voters, `GSU` is at level 3 relative to
    the voters' permutations: the dictatorships are global sections, and none is symmetric, since
    a symmetric one would be a deterministic rule with weights 1/n.
  * `division_gs`: its division is random dictatorship: a symmetric, non-contextual empirical
    model exists, has no symmetric global section, and every symmetric empirical model has
    random dictatorship as its marginals.
  * `level4_no_unanimity`: without unanimity the scenario is at level 4: a constant rule is a
    symmetric global section. Its contextual models are in `GSTopTwo.lean`.
-/

module

public import Strategy.RandomDictatorship

@[expose] public section

open Finset Scenarios GSScenario GSCorollary

namespace GSLevels

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

local notation "Rk" => PathPinning.Rk

/-! ### Unanimity as a boundary condition -/

/-- Unanimity on a context: where every voter ranks `a` first, the value is `a`. -/
def UnanLoc (c : Finset (Prof ι α)) (ρ : Loc (Prof ι α) α) : Prop :=
  ∀ π ∈ c, ∀ x a, ρ π = some x → (∀ k, IsTop (π k) a) → x = a

/-- The Gibbard–Satterthwaite scenario with unanimity. -/
noncomputable def GSU : Scenario (Prof ι α) α := ⟨ctxs, fun c ρ => admGS c ρ ∧ UnanLoc c ρ⟩

/-- An empirical model of `GSU` is one of `GS`. -/
lemma model_GS {e : Finset (Prof ι α) → Loc (Prof ι α) α → ℝ} (h : Model GSU e) :
    Model GS e where
  nonneg := h.nonneg
  total := h.total
  supp c hc ρ hρ := ⟨(h.supp c hc ρ hρ).1.1, (h.supp c hc ρ hρ).2⟩
  compat := h.compat

/-! ### The voters' permutations -/

/-- A permutation of the voters acts on a profile. -/
def actP (g : Equiv.Perm ι) (π : Prof ι α) : Prof ι α := fun k => π (g⁻¹ k)

omit [Fintype ι] [DecidableEq ι] in
lemma actP_mul (g h : Equiv.Perm ι) (π : Prof ι α) : actP (g * h) π = actP g (actP h π) := by
  funext k; simp [actP, mul_inv_rev]

omit [Fintype ι] [DecidableEq ι] in
lemma actP_one (π : Prof ι α) : actP 1 π = π := by
  funext k; simp [actP]

omit [Fintype ι] [DecidableEq ι] in
lemma actP_inv_actP (g : Equiv.Perm ι) (π : Prof ι α) : actP g⁻¹ (actP g π) = π := by
  rw [← actP_mul, inv_mul_cancel, actP_one]

omit [Fintype ι] [DecidableEq ι] in
lemma actP_actP_inv (g : Equiv.Perm ι) (π : Prof ι α) : actP g (actP g⁻¹ π) = π := by
  rw [← actP_mul, mul_inv_cancel, actP_one]

omit [DecidableEq ι] in
lemma mem_image_actP {c : Finset (Prof ι α)} {g : Equiv.Perm ι} {π : Prof ι α} :
    π ∈ c.image (actP g) ↔ actP g⁻¹ π ∈ c := by
  constructor
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h
    rwa [actP_inv_actP]
  · intro h
    exact mem_image.mpr ⟨_, h, actP_actP_inv g π⟩

omit [Fintype ι] [DecidableEq ι] in
lemma nb_act {k : ι} {π π' : Prof ι α} (h : Nb k π π') (g : Equiv.Perm ι) :
    Nb (g k) (actP g π) (actP g π') := by
  refine ⟨fun e => h.1 ?_, fun j hj => ?_⟩
  · have := congrArg (actP g⁻¹) e
    rwa [actP_inv_actP, actP_inv_actP] at this
  · show π (g⁻¹ j) = π' (g⁻¹ j)
    refine h.2 _ (fun e => hj ?_)
    rw [← e]; simp

/-- The action on contexts. -/
def onCf (g : Equiv.Perm ι) (c : Finset (Prof ι α)) : Finset (Prof ι α) := c.image (actP g)

/-- The action on global assignments. -/
def onAf (g : Equiv.Perm ι) (f : Prof ι α → α) : Prof ι α → α := fun π => f (actP g⁻¹ π)

/-- The action on local assignments. -/
def onLf (g : Equiv.Perm ι) (ρ : Loc (Prof ι α) α) : Loc (Prof ι α) α :=
  fun π => ρ (actP g⁻¹ π)

lemma ctx_act {c : Finset (Prof ι α)} (hc : c ∈ (ctxs : Finset (Finset (Prof ι α))))
    (g : Equiv.Perm ι) : onCf g c ∈ (ctxs : Finset (Finset (Prof ι α))) := by
  obtain ⟨π, π', k, hnb, rfl⟩ := mem_ctxs.mp hc
  refine mem_ctxs.mpr ⟨actP g π, actP g π', g k, nb_act hnb g, ?_⟩
  simp [onCf, image_insert]

omit [DecidableEq ι] in
lemma admGS_act (g : Equiv.Perm ι) (c : Finset (Prof ι α)) (ρ : Loc (Prof ι α) α) :
    admGS (onCf g c) (onLf g ρ) ↔ admGS c ρ := by
  constructor
  · intro h σ1 h1 σ2 h2 k hnb x x' e1 e2
    have := h (actP g σ1) (mem_image_of_mem _ h1) (actP g σ2) (mem_image_of_mem _ h2) (g k)
      (nb_act hnb g) x x' (by simpa [onLf, actP_inv_actP] using e1)
      (by simpa [onLf, actP_inv_actP] using e2)
    simpa [actP] using this
  · intro h π1 h1 π2 h2 k hnb x x' e1 e2
    rw [onCf, mem_image_actP] at h1 h2
    have hnb' := nb_act hnb g⁻¹
    have := h _ h1 _ h2 (g⁻¹ k) hnb' x x' e1 e2
    simpa [actP] using this

omit [DecidableEq ι] in
lemma unan_act (g : Equiv.Perm ι) (c : Finset (Prof ι α)) (ρ : Loc (Prof ι α) α) :
    UnanLoc (onCf g c) (onLf g ρ) ↔ UnanLoc c ρ := by
  constructor
  · intro h π hπ x a e ha
    refine h (actP g π) (mem_image_of_mem _ hπ) x a (by simpa [onLf, actP_inv_actP] using e) ?_
    intro k
    exact ha _
  · intro h π hπ x a e ha
    rw [onCf, mem_image_actP] at hπ
    refine h _ hπ x a e ?_
    intro k
    simpa [actP] using ha (g k)

omit [DecidableEq ι] in
lemma res_act (g : Equiv.Perm ι) (c : Finset (Prof ι α)) (f : Prof ι α → α) :
    ofGlobal (onCf g c) (onAf g f) = onLf g (ofGlobal c f) := by
  funext π
  simp only [ofGlobal, onCf, onAf, onLf, mem_image_actP]

omit [DecidableEq ι] in
lemma onCf_mul (g h : Equiv.Perm ι) (c : Finset (Prof ι α)) :
    onCf (g * h) c = onCf g (onCf h c) := by
  unfold onCf
  rw [image_image]
  exact congrArg (fun f => c.image f) (funext fun π => actP_mul g h π)

omit [DecidableEq ι] in
lemma onCf_one (c : Finset (Prof ι α)) : onCf 1 c = c := by
  unfold onCf
  have : actP (1 : Equiv.Perm ι) = (id : Prof ι α → Prof ι α) := funext actP_one
  rw [this, image_id]

omit [Fintype ι] [DecidableEq ι] in
lemma onLf_inj (g : Equiv.Perm ι) : Function.Injective (onLf (α := α) g) := by
  intro ρ ρ' h
  funext π
  have := congrFun h (actP g π)
  simpa [onLf, actP_inv_actP] using this

/-- The voters' permutations as a symmetry of the scenario with unanimity. -/
noncomputable def votersU : Symmetry (GSU : Scenario (Prof ι α) α) (Equiv.Perm ι) where
  onC := onCf
  onA := onAf
  onL := onLf
  onC_mul := onCf_mul
  onC_one := onCf_one
  onA_mul g h f := by funext π; simp only [onAf]; rw [mul_inv_rev, actP_mul]
  onL_inj := onLf_inj
  ctx_mem g c hc := ctx_act hc g
  adm_iff g c ρ := and_congr (admGS_act g c ρ) (unan_act g c ρ)
  res := res_act

/-- The voters' permutations as a symmetry of the scenario without unanimity. -/
noncomputable def votersGS : Symmetry (GS : Scenario (Prof ι α) α) (Equiv.Perm ι) where
  onC := onCf
  onA := onAf
  onL := onLf
  onC_mul := onCf_mul
  onC_one := onCf_one
  onA_mul g h f := by funext π; simp only [onAf]; rw [mul_inv_rev, actP_mul]
  onL_inj := onLf_inj
  ctx_mem g c hc := ctx_act hc g
  adm_iff := admGS_act
  res := res_act

theorem votersU_lawful : (votersU (ι := ι) (α := α)).Lawful where
  onL_mul g h ρ := by funext π; simp only [votersU, onLf]; rw [mul_inv_rev, actP_mul]
  onL_one ρ := by funext π; simp [votersU, onLf, actP_one]
  onC_inter g c c' := by ext π; simp only [votersU, onCf, mem_inter, mem_image_actP]
  restr_onL g T ρ := by funext π; simp only [votersU, onCf, onLf, restr, mem_image_actP]

/-! ### The dictatorships -/

/-- The dictatorship of voter `k`. -/
noncomputable def dict [Nonempty α] (k : ι) : Prof ι α → α := fun π => topOf (π k)

omit [DecidableEq ι] in
lemma ofGlobal_some {c : Finset (Prof ι α)} {f : Prof ι α → α} {π : Prof ι α} {x : α}
    (h : ofGlobal c f π = some x) : f π = x := by
  unfold ofGlobal at h
  split_ifs at h
  exact Option.some.inj h

theorem dict_global [Nonempty α] (k : ι) : IsGlobal (GSU : Scenario (Prof ι α) α) (dict k) := by
  intro c _
  refine ⟨?_, ?_⟩
  · intro π1 _ π2 _ j hnb x x' e1 e2
    rw [← ofGlobal_some e1, ← ofGlobal_some e2]
    by_cases hjk : j = k
    · subst hjk
      exact ⟨(eq_or_ne _ _).imp_right (fun h => topOf_spec _ _ (Ne.symm h)),
        (eq_or_ne _ _).imp_right (fun h => topOf_spec _ _ (Ne.symm h))⟩
    · have he : π1 k = π2 k := hnb.2 k (Ne.symm hjk)
      simp only [dict, he]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  · intro π _ x a e ha
    rw [← ofGlobal_some e]
    exact isTop_unique (topOf_spec _) (ha k)

/-! ### Marginals of an empirical model -/

section Marginals

variable [Nonempty ι]

/-- Another ballot than `ρ`, when there are two alternatives. -/
noncomputable def other (h2 : 2 ≤ Fintype.card α) (ρ : Rk α) : Rk α :=
  have h := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  if ρ = GSTopTwo.ballot h.choose h.choose then
    GSTopTwo.ballot h.choose_spec.choose h.choose_spec.choose
  else GSTopTwo.ballot h.choose h.choose

lemma other_ne (h2 : 2 ≤ Fintype.card α) (ρ : Rk α) : ρ ≠ other h2 ρ := by
  have h := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  unfold other
  dsimp only
  split_ifs with he
  · intro e
    rw [he] at e
    exact h.choose_spec.choose_spec
      (isTop_unique (isTop_ballot _) (e ▸ isTop_ballot h.choose_spec.choose))
  · exact he

/-- A context holding `π`. -/
noncomputable def ctx0 (h2 : 2 ≤ Fintype.card α) (π : Prof ι α) : Finset (Prof ι α) :=
  {π, Function.update π (Classical.arbitrary ι) (other h2 (π (Classical.arbitrary ι)))}

lemma ctx0_mem (h2 : 2 ≤ Fintype.card α) (π : Prof ι α) :
    ctx0 h2 π ∈ (ctxs : Finset (Finset (Prof ι α))) := by
  refine mem_ctxs.mpr ⟨π, _, Classical.arbitrary ι, ?_, rfl⟩
  have := nb_update π (Classical.arbitrary ι) (other_ne h2 (π (Classical.arbitrary ι)))
  simpa using this

lemma self_mem_ctx0 (h2 : 2 ≤ Fintype.card α) (π : Prof ι α) :
    π ∈ ctx0 h2 π := mem_insert_self _ _

/-- The marginal of an empirical model at a profile. -/
noncomputable def margOf (h2 : 2 ≤ Fintype.card α) (e : Finset (Prof ι α) → Loc (Prof ι α) α → ℝ)
    (π : Prof ι α) (x : α) : ℝ :=
  marg (e (ctx0 h2 π)) {π} (ptG π x)

variable {e : Finset (Prof ι α) → Loc (Prof ι α) α → ℝ}

lemma hasMarginals_margOf (h2 : 2 ≤ Fintype.card α) (he : Model GS e) :
    HasMarginals e (margOf h2 e) := by
  intro c hc π hπ x
  exact he.weak.compat c hc _ (ctx0_mem h2 π) π (mem_inter.mpr ⟨hπ, self_mem_ctx0 h2 π⟩) _

lemma margOf_nonneg (h2 : 2 ≤ Fintype.card α) (he : Model GS e) (π : Prof ι α) (x : α) :
    0 ≤ margOf h2 e π x :=
  sum_nonneg (fun _ _ => he.nonneg _ _)

lemma margOf_sum (h2 : 2 ≤ Fintype.card α) (he : Model GS e) (π : Prof ι α) :
    ∑ x, margOf h2 e π x = 1 := by
  have hc := ctx0_mem h2 π
  unfold margOf marg
  simp only [sum_filter]
  rw [sum_comm, ← he.total _ hc]
  refine sum_congr rfl (fun ρ _ => ?_)
  by_cases h0 : e (ctx0 h2 π) ρ = 0
  · simp [h0]
  obtain ⟨f, rfl⟩ := (he.supp _ hc ρ h0).2
  rw [restr_single_ofGlobal (self_mem_ctx0 h2 π)]
  rw [Fintype.sum_eq_single (f π)]
  · simp [ptG]
  · intro y hy
    exact ite_eq_right (fun h => hy (ptG_inj (V := Prof ι α) h).symm)

/-- The marginals of an empirical model of `GSU` are unanimous. -/
lemma margOf_unanimous (h2 : 2 ≤ Fintype.card α) (he : Model GSU e) :
    Unanimous (margOf h2 e) := by
  intro π a ha
  have hc := ctx0_mem h2 π
  have hz : ∀ x, x ≠ a → margOf h2 e π x = 0 := by
    intro x hx
    unfold margOf marg
    refine sum_eq_zero (fun ρ hρ => ?_)
    by_contra h0
    simp only [mem_filter, mem_univ, true_and] at hρ
    obtain ⟨⟨-, hun⟩, f, rfl⟩ := he.supp _ hc ρ h0
    rw [restr_single_ofGlobal (self_mem_ctx0 h2 π)] at hρ
    have hfx : f π = x := ptG_inj hρ
    exact hx (hfx ▸ hun π (self_mem_ctx0 h2 π) (f π) a
      (by simp [ofGlobal, self_mem_ctx0 h2 π]) ha)
  have hs := margOf_sum h2 (model_GS he) π
  rw [Fintype.sum_eq_single a hz] at hs
  exact hs

/-- **The models of `GSU`.** With at least three alternatives, the marginals of every empirical
model are a mixture of dictatorships. -/
theorem models_dict (h3 : 3 ≤ Fintype.card α) (he : Model GSU e) :
    IsMixtureDict (margOf (by omega) e) :=
  RandomDictatorship.random_dictatorship h3 (margOf_nonneg _ (model_GS he))
    (margOf_sum _ (model_GS he))
    ((gs_prop1 (margOf_nonneg _ (model_GS he)) (margOf_sum _ (model_GS he))).mp
      ⟨e, model_GS he, hasMarginals_margOf _ (model_GS he)⟩)
    (margOf_unanimous _ he)

/-- The marginals of a symmetric empirical model are anonymous. -/
lemma margOf_anonymous (h2 : 2 ≤ Fintype.card α) (he : Model GSU e) (hs : SymModel votersU e) :
    Anonymous (margOf h2 e) := by
  intro s π
  funext x
  -- the permuted profile is `actP s⁻¹ π`
  have hπ : (fun k => π (s k)) = actP s⁻¹ π := by funext k; simp [actP]
  rw [hπ]
  set g := s⁻¹
  have hc := ctx0_mem h2 π
  have hgc : onCf g (ctx0 h2 π) ∈ (ctxs : Finset (Finset (Prof ι α))) := ctx_act hc g
  have hmem : actP g π ∈ onCf g (ctx0 h2 π) := mem_image_of_mem _ (self_mem_ctx0 h2 π)
  rw [← hasMarginals_margOf h2 (model_GS he) _ hgc _ hmem x]
  -- move the marginal back along the symmetry
  have hsym : (fun ρ => e (onCf g (ctx0 h2 π)) (onLf g ρ)) = e (ctx0 h2 π) := by
    funext ρ
    exact hs g _ hc ρ
  have hm := votersU_lawful.marg_act (e (onCf g (ctx0 h2 π))) g {π} (ptG π x)
  simp only [votersU] at hm
  rw [hsym] at hm
  have h1 : onCf g {π} = ({actP g π} : Finset (Prof ι α)) := by simp [onCf]
  have h2' : onLf g (ptG π x) = ptG (actP g π) x := by
    rw [ptG, ← res_act, h1]
    rfl
  rw [h1, h2'] at hm
  exact hm.symm

/-- **The symmetric models of `GSU`.** With at least three alternatives, the marginals of a
symmetric empirical model are random dictatorship. -/
theorem sym_uniform (h3 : 3 ≤ Fintype.card α) (he : Model GSU e) (hs : SymModel votersU e) :
    ∀ π x, margOf (by omega) e π x = LD (fun _ => 1 / (Fintype.card ι : ℝ)) π x := by
  obtain ⟨lam, -, h1, hL⟩ := models_dict h3 he
  have hLD : margOf (by omega) e = LD lam := funext fun π => funext fun x => hL π x
  have hanon := margOf_anonymous (by omega) he hs
  rw [hLD] at hanon
  have hu : lam = fun _ => 1 / (Fintype.card ι : ℝ) :=
    funext (anonymous_uniform (by omega) h1 hanon)
  intro π x
  rw [hL, hu]

end Marginals

/-! ### The levels -/

lemma mix_point (f : Prof ι α → α) (c : Finset (Prof ι α)) (ρ : Loc (Prof ι α) α) :
    mix (point f) c ρ = if ofGlobal c f = ρ then 1 else 0 := by
  unfold mix point
  rw [sum_filter, Fintype.sum_eq_single f]
  · simp
  · intro f' hf'
    simp [hf']

/-- **Level 3.** With at least three alternatives and two voters, the Gibbard–Satterthwaite
scenario with unanimity has global sections, the dictatorships, and none is fixed by the
permutations of the voters. -/
theorem level3 (h3 : 3 ≤ Fintype.card α) (hι : 2 ≤ Fintype.card ι) :
    Level3 (votersU (ι := ι) (α := α)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨dict (Classical.arbitrary ι), dict_global _⟩, ?_⟩
  rintro ⟨f, hf, hsym⟩
  -- the model of the single section is symmetric
  have hm := (point_model hf).1
  have hs : SymModel votersU (mix (point f)) := by
    intro g c _ ρ
    rw [mix_point, mix_point]
    have : ofGlobal (votersU.onC g c) f = votersU.onL g (ofGlobal c f) := by
      rw [← votersU.res, hsym g]
    simp only [this, (votersU.onL_inj g).eq_iff]
  have hu := sym_uniform h3 hm hs
  -- one voter ranks b first, the others a: the marginal of b is 1/n, but it is 0 or 1
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  let k₀ := Classical.arbitrary ι
  let P : Prof ι α := fun k => if k = k₀ then GSTopTwo.ballot b b else GSTopTwo.ballot a a
  have hval : LD (fun _ => 1 / (Fintype.card ι : ℝ)) P b = 1 / Fintype.card ι := by
    unfold LD
    rw [Fintype.sum_eq_single k₀]
    · simp [P, isTop_ballot]
    · intro k hk
      have : ¬ IsTop (P k) b := by
        simp only [P, hk, ite_false]
        exact fun h => hab (isTop_unique (isTop_ballot a) h)
      simp [this]
  have h01 : margOf (by omega) (mix (point f)) P b = 0 ∨
      margOf (by omega) (mix (point f)) P b = 1 := by
    unfold margOf
    rw [marg_mix]
    change mix (point f) _ _ = 0 ∨ mix (point f) _ _ = 1
    rw [mix_point]
    split_ifs <;> simp
  rw [hu, hval] at h01
  have hn : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  rcases h01 with h | h
  · have : (0 : ℝ) < 1 / Fintype.card ι := by positivity
    linarith
  · rw [div_eq_one_iff_eq (by positivity)] at h
    linarith

/-- **Division.** The Gibbard–Satterthwaite scenario with unanimity, divided by the voters'
permutations: a symmetric, non-contextual empirical model exists, no symmetric global section
explains it, and every symmetric empirical model has random dictatorship as its marginals. -/
theorem division_gs [Nonempty ι] (h3 : 3 ≤ Fintype.card α) (hι : 2 ≤ Fintype.card ι) :
    (∃ e, Model GSU e ∧ NonContextual GSU e ∧ SymModel (votersU (ι := ι) (α := α)) e) ∧
      (¬ ∃ f, IsSymGlobal (votersU (ι := ι) (α := α)) f) ∧
      ∀ e, Model GSU e → SymModel (votersU (ι := ι) (α := α)) e →
        ∀ π x, margOf (by omega) e π x = LD (fun _ => 1 / (Fintype.card ι : ℝ)) π x := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h1, h2⟩ := division_of_level3 _ (level3 h3 hι)
  exact ⟨h1, h2, fun e he hs => sym_uniform h3 he hs⟩

/-- **Without unanimity, level 4.** A constant rule is a symmetric global section of the
scenario without boundary condition. -/
theorem level4_no_unanimity [Nonempty α] : Level4 (votersGS (ι := ι) (α := α)) := by
  let a₀ := Classical.arbitrary α
  refine ⟨fun _ => a₀, ?_, fun g => rfl⟩
  intro c _ π1 _ π2 _ k _ x x' e1 e2
  rw [← ofGlobal_some e1, ← ofGlobal_some e2]
  exact ⟨Or.inl rfl, Or.inl rfl⟩

end GSLevels
