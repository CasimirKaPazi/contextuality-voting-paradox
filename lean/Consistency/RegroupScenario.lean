/-
  *A Table of Conflicts by Level and Exit* (`notes/consistency/table-of-conflicts.md`, Section 3.4):
  regrouping with voters who are told apart, as a scenario.

  A variable is a set of voters with their votes, written as a map from the voters to an optional
  vote; its value is the winner. A division gives every voter the name of a district. The context of
  a profile and a division (`ctxP`) has the profile, the districts in which somebody votes, and every
  profile that the winners of the districts can produce. A joint value is admissible if every winner is
  voted for and the winner of the profile is the winner of the profile that the districts' winners do
  produce. The symmetries are the permutations of the voters with the renamings of the alternatives.

  * `first_global`: following the first voter present, in a fixed order, is a global section.
  * `regroup_level3`: with at least two voters and two alternatives the scenario is at level 3. No
    section is symmetric, by the profile of one vote each for two alternatives.
-/
module

public import Mathlib
public import Consistency.Scenarios

@[expose] public section

open Finset

namespace RegroupScenario

open Scenarios

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

/-! ### The scenario -/

/-- Somebody votes for a. -/
def Voted (p : ι → Option α) (a : α) : Prop := ∃ i, p i = some a

/-- Somebody votes. -/
def Some' (p : ι → Option α) : Prop := ∃ a, Voted p a

/-- The voters of district d with their votes. -/
def dis (p : ι → Option α) (k : ι → ι) (d : ι) : ι → Option α :=
  fun i => if k i = d then p i else none

/-- Every voter present votes for the winner w of their district. -/
def reg (p : ι → Option α) (k : ι → ι) (w : ι → α) : ι → Option α :=
  fun i => (p i).map fun _ => w (k i)

/-- w names in every district where somebody votes an alternative voted for there. -/
def Good (p : ι → Option α) (k : ι → ι) (w : ι → α) : Prop :=
  ∀ d, Some' (dis p k d) → Voted (dis p k d) (w d)

open Classical in
/-- The context of a profile and a division. -/
noncomputable def ctxP (p : ι → Option α) (k : ι → ι) : Finset (ι → Option α) :=
  insert p ((univ.filter fun d => Some' (dis p k d)).image (dis p k) ∪
    (univ.filter fun w => Good p k w).image (reg p k))

lemma mem_ctxP {p q : ι → Option α} {k : ι → ι} : q ∈ ctxP p k ↔
    q = p ∨ (∃ d, Some' (dis p k d) ∧ dis p k d = q) ∨ ∃ w, Good p k w ∧ reg p k w = q := by
  classical
  simp [ctxP]

open Classical in
/-- The scenario of regrouping. -/
noncomputable def regScen : Scenario (ι → Option α) α where
  ctx := (univ.filter fun x : (ι → Option α) × (ι → ι) => Some' x.1).image fun x => ctxP x.1 x.2
  adm c ρ := (∀ p ∈ c, ∀ a, ρ p = some a → Voted p a) ∧
    ∀ p k, Some' p → c = ctxP p k → ∀ w : ι → α,
      (∀ d, Some' (dis p k d) → ρ (dis p k d) = some (w d)) → ρ p = ρ (reg p k w)

lemma mem_ctx {c : Finset (ι → Option α)} :
    c ∈ (regScen (ι := ι) (α := α)).ctx ↔ ∃ p k, Some' p ∧ ctxP p k = c := by
  classical
  simp [regScen]

/-! ### The symmetries -/

/-- A permutation of the voters with a renaming of the alternatives, acting on profiles. -/
def act (g : Equiv.Perm ι × Equiv.Perm α) (p : ι → Option α) : ι → Option α :=
  fun i => (p (g.1⁻¹ i)).map g.2

/-- The action on divisions. -/
def conj (g : Equiv.Perm ι × Equiv.Perm α) (k : ι → ι) : ι → ι := fun i => g.1 (k (g.1⁻¹ i))

/-- The action on the winners of the districts. -/
def mov (g : Equiv.Perm ι × Equiv.Perm α) (w : ι → α) : ι → α := fun d => g.2 (w (g.1⁻¹ d))

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma act_mul (g h : Equiv.Perm ι × Equiv.Perm α) (p : ι → Option α) :
    act (g * h) p = act g (act h p) := by
  funext i
  simp [act, mul_inv_rev, Function.comp_def]

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma act_one (p : ι → Option α) : act 1 p = p := by
  funext i
  simp [act]

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma act_inv (g : Equiv.Perm ι × Equiv.Perm α) (p : ι → Option α) : act g⁻¹ (act g p) = p := by
  rw [← act_mul, inv_mul_cancel, act_one]

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma inv_act (g : Equiv.Perm ι × Equiv.Perm α) (p : ι → Option α) : act g (act g⁻¹ p) = p := by
  rw [← act_mul, mul_inv_cancel, act_one]

omit [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α] in
lemma conj_inv (g : Equiv.Perm ι × Equiv.Perm α) (k : ι → ι) : conj g⁻¹ (conj g k) = k := by
  funext i
  simp [conj]

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma voted_act {g : Equiv.Perm ι × Equiv.Perm α} {p : ι → Option α} {a : α} (h : Voted p a) :
    Voted (act g p) (g.2 a) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨g.1 i, by simp [act, hi]⟩

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma some_act {g : Equiv.Perm ι × Equiv.Perm α} {p : ι → Option α} :
    Some' (act g p) ↔ Some' p := by
  constructor
  · rintro ⟨a, h⟩
    have := voted_act (g := g⁻¹) h
    rw [act_inv] at this
    exact ⟨_, this⟩
  · rintro ⟨a, h⟩
    exact ⟨_, voted_act h⟩

omit [Fintype ι] [Fintype α] [DecidableEq α] in
lemma dis_act (g : Equiv.Perm ι × Equiv.Perm α) (p : ι → Option α) (k : ι → ι) (d : ι) :
    dis (act g p) (conj g k) d = act g (dis p k (g.1⁻¹ d)) := by
  funext i
  have e : g.1 (k (g.1⁻¹ i)) = d ↔ k (g.1⁻¹ i) = g.1⁻¹ d := by
    rw [Equiv.Perm.eq_inv_iff_eq]
  simp only [dis, act, conj, e]
  split_ifs <;> rfl

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma reg_act (g : Equiv.Perm ι × Equiv.Perm α) (p : ι → Option α) (k : ι → ι) (w : ι → α) :
    reg (act g p) (conj g k) (mov g w) = act g (reg p k w) := by
  funext i
  simp [reg, act, conj, mov, Function.comp_def]

lemma mem_act {g : Equiv.Perm ι × Equiv.Perm α} {p q : ι → Option α} {k : ι → ι}
    (h : q ∈ ctxP p k) : act g q ∈ ctxP (act g p) (conj g k) := by
  rw [mem_ctxP] at h ⊢
  rcases h with rfl | ⟨d, hd, rfl⟩ | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨g.1 d, ?_, ?_⟩) <;>
      rw [dis_act, show g.1⁻¹ (g.1 d) = d by simp]
    exact some_act.2 hd
  · refine Or.inr (Or.inr ⟨mov g w, fun d hd => ?_, reg_act g p k w⟩)
    rw [dis_act] at hd ⊢
    exact voted_act (hw _ (some_act.1 hd))

lemma ctxP_act (g : Equiv.Perm ι × Equiv.Perm α) (p : ι → Option α) (k : ι → ι) :
    (ctxP p k).image (act g) = ctxP (act g p) (conj g k) := by
  ext q
  rw [mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact mem_act hr
  · intro h
    refine ⟨act g⁻¹ q, ?_, inv_act g q⟩
    have := mem_act (g := g⁻¹) h
    rwa [act_inv, conj_inv] at this

omit [LinearOrder ι] [Fintype α] in
lemma mem_image_act {c : Finset (ι → Option α)} {g : Equiv.Perm ι × Equiv.Perm α}
    {p : ι → Option α} : p ∈ c.image (act g) ↔ act g⁻¹ p ∈ c := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    rwa [act_inv]
  · intro h
    exact mem_image.mpr ⟨_, h, inv_act g p⟩

/-- The action on local assignments. -/
def actL (g : Equiv.Perm ι × Equiv.Perm α) (ρ : Loc (ι → Option α) α) : Loc (ι → Option α) α :=
  fun p => (ρ (act g⁻¹ p)).map g.2

omit [Fintype ι] [Fintype α] [LinearOrder ι] [DecidableEq α] in
lemma actL_inv (g : Equiv.Perm ι × Equiv.Perm α) (ρ : Loc (ι → Option α) α) :
    actL g⁻¹ (actL g ρ) = ρ := by
  funext p
  simp [actL, act_inv, Function.comp_def]

omit [LinearOrder ι] [Fintype α] in
lemma image_inv (g : Equiv.Perm ι × Equiv.Perm α) (c : Finset (ι → Option α)) :
    (c.image (act g)).image (act g⁻¹) = c := by
  rw [image_image, show act g⁻¹ ∘ act g = id from funext (act_inv g), image_id]

lemma adm_act (g : Equiv.Perm ι × Equiv.Perm α) {c : Finset (ι → Option α)}
    {ρ : Loc (ι → Option α) α} (h : regScen.adm c ρ) :
    regScen.adm (c.image (act g)) (actL g ρ) := by
  refine ⟨fun p hp a ha => ?_, fun p k hp hc w hw => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    have := voted_act (g := g) (h.1 _ (mem_image_act.1 hp) b hb)
    rwa [inv_act] at this
  · have hc' : c = ctxP (act g⁻¹ p) (conj g⁻¹ k) := by
      rw [← ctxP_act, ← hc, image_inv]
    have key := h.2 (act g⁻¹ p) (conj g⁻¹ k) (some_act.2 hp) hc' (mov g⁻¹ w) fun d hd => by
      rw [dis_act] at hd ⊢
      have h1 := hw _ (some_act.1 hd)
      obtain ⟨b, hb, h2⟩ := Option.map_eq_some_iff.1 h1
      rw [hb]
      simp only [mov, ← h2]
      simp
    rw [reg_act] at key
    exact congrArg (Option.map g.2) key

/-- The symmetry of the scenario: permutations of the voters and renamings of the alternatives. -/
noncomputable def regSym : Symmetry (regScen (ι := ι) (α := α)) (Equiv.Perm ι × Equiv.Perm α) where
  onC g c := c.image (act g)
  onA g f := fun p => g.2 (f (act g⁻¹ p))
  onL := actL
  onC_mul g h c := by
    rw [image_image]
    exact congrArg (fun f => c.image f) (funext fun p => act_mul g h p)
  onC_one c := by rw [show act (1 : Equiv.Perm ι × Equiv.Perm α) = id from funext act_one, image_id]
  onA_mul g h f := by
    funext p
    simp only [mul_inv_rev, act_mul, Prod.snd_mul, Equiv.Perm.coe_mul, Function.comp_apply]
  onL_inj g := Function.LeftInverse.injective (g := actL g⁻¹) (actL_inv g)
  ctx_mem g c hc := by
    obtain ⟨p, k, hp, rfl⟩ := mem_ctx.1 hc
    exact mem_ctx.2 ⟨_, _, some_act.2 hp, (ctxP_act g p k).symm⟩
  adm_iff g c ρ := by
    refine ⟨fun h => ?_, adm_act g⟩
    have := adm_act g⁻¹ h
    rwa [image_inv, actL_inv] at this
  res g c f := by
    funext p
    simp only [ofGlobal, mem_image_act, actL]
    split_ifs <;> rfl

/-! ### Following the first voter -/

/-- The first voter present votes for a. -/
def FirstVote (p : ι → Option α) (a : α) : Prop := ∃ m, p m = some a ∧ ∀ i < m, p i = none

omit [Fintype α] [DecidableEq α] in
lemma exists_first {p : ι → Option α} (h : Some' p) : ∃ a, FirstVote p a := by
  classical
  obtain ⟨b, j, hj⟩ := h
  have hne : (univ.filter fun i => p i ≠ none).Nonempty := ⟨j, by simp [hj]⟩
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 (min'_mem _ hne)).2
  refine ⟨a, _, ha, fun i hi => ?_⟩
  by_contra hn
  exact absurd (min'_le _ i (by simp [hn])) (not_le.2 hi)

omit [Fintype ι] [Fintype α] [DecidableEq α] in
lemma first_unique {p : ι → Option α} {a b : α} (ha : FirstVote p a) (hb : FirstVote p b) :
    a = b := by
  obtain ⟨m, hm, h1⟩ := ha
  obtain ⟨n, hn, h2⟩ := hb
  rcases lt_trichotomy m n with h | h | h
  · rw [h2 m h] at hm; cases hm
  · subst h; rw [hm] at hn; exact Option.some.inj hn
  · rw [h1 n h] at hn; cases hn

open Classical in
/-- The rule that follows the first voter present. -/
noncomputable def firstRule [Inhabited α] (p : ι → Option α) : α :=
  if h : ∃ a, FirstVote p a then h.choose else default

omit [DecidableEq α] in
lemma firstRule_spec [Inhabited α] {p : ι → Option α} (h : Some' p) : FirstVote p (firstRule p) := by
  have h' := exists_first h
  unfold firstRule
  rw [dite_eq_left h']
  exact h'.choose_spec

/-- Following the first voter present is a global section. -/
theorem first_global [Inhabited α] : IsGlobal (regScen (ι := ι) (α := α)) firstRule := by
  intro c hc
  obtain ⟨p₀, k₀, hp₀, hc₀⟩ := mem_ctx.1 hc
  constructor
  · intro q hq a ha
    simp only [ofGlobal, hq, ite_true, Option.some.injEq] at ha
    -- in every profile of a context somebody votes
    have hs : Some' q := by
      rw [← hc₀, mem_ctxP] at hq
      rcases hq with rfl | ⟨d, hd, rfl⟩ | ⟨w, -, rfl⟩
      · exact hp₀
      · exact hd
      · obtain ⟨b, i, hi⟩ := hp₀
        exact ⟨w (k₀ i), i, by simp [reg, hi]⟩
    obtain ⟨m, hm, -⟩ := firstRule_spec hs
    exact ⟨m, by rw [hm, ha]⟩
  · intro p k hp hck w hw
    have hdis : ∀ d, Some' (dis p k d) → firstRule (dis p k d) = w d := fun d hd => by
      have h1 := hw d hd
      have h2 : dis p k d ∈ c := by rw [hck]; exact mem_ctxP.2 (Or.inr (Or.inl ⟨d, hd, rfl⟩))
      simpa only [ofGlobal, h2, ite_true, Option.some.injEq] using h1
    have hgood : Good p k w := fun d hd => by
      obtain ⟨m, hm, -⟩ := firstRule_spec hd
      exact ⟨m, by rw [hm, hdis d hd]⟩
    have hpc : p ∈ c := by rw [hck]; exact mem_ctxP.2 (Or.inl rfl)
    have hrc : reg p k w ∈ c := by rw [hck]; exact mem_ctxP.2 (Or.inr (Or.inr ⟨w, hgood, rfl⟩))
    simp only [ofGlobal, hpc, hrc, ite_true, Option.some.injEq]
    -- the first voter of the whole is the first of its district and casts the first vote afterwards
    obtain ⟨m, hm, hmin⟩ := firstRule_spec hp
    have hd : FirstVote (dis p k (k m)) (firstRule p) :=
      ⟨m, by simp [dis, hm], fun i hi => by simp [dis, hmin i hi]⟩
    have hds : Some' (dis p k (k m)) := ⟨_, m, by simp [dis, hm]; rfl⟩
    have hwm : w (k m) = firstRule p := by
      rw [← hdis _ hds]; exact first_unique (firstRule_spec hds) hd
    have hr : FirstVote (reg p k w) (firstRule p) :=
      ⟨m, by simp [reg, hm, hwm], fun i hi => by simp [reg, hmin i hi]⟩
    have hrs : Some' (reg p k w) := by obtain ⟨n, hn, -⟩ := hr; exact ⟨_, n, hn⟩
    exact first_unique hr (firstRule_spec hrs)

/-! ### No section is symmetric -/

/-- **Regrouping is at level 3**, for at least two voters and two alternatives. -/
theorem regroup_level3 [Nontrivial ι] [Nontrivial α] : Level3 (regSym (ι := ι) (α := α)) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨⟨_, @first_global ι α _ _ _ _ ⟨a⟩⟩, ?_⟩
  rintro ⟨f, hf, hsym⟩
  -- one vote for a, one for b
  let p : ι → Option α := fun l => if l = i then some a else if l = j then some b else none
  let g : Equiv.Perm ι × Equiv.Perm α := (Equiv.swap i j, Equiv.swap a b)
  have hfix : act g⁻¹ p = p := by
    funext l
    simp only [act, g, p, Prod.fst_inv, Prod.snd_inv, Equiv.swap_inv]
    by_cases h1 : l = i
    · subst h1; simp [hij.symm]
    · by_cases h2 : l = j
      · subst h2; simp [hij.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
  have h1 : Equiv.swap a b (f p) = f p := by
    have := congrFun (hsym g) p
    simpa only [regSym, hfix] using this
  have hp : Some' p := ⟨a, i, by simp [p]⟩
  have hmem : p ∈ ctxP p id := mem_ctxP.2 (Or.inl rfl)
  obtain ⟨l, hl⟩ := (hf _ (mem_ctx.2 ⟨p, id, hp, rfl⟩)).1 p hmem (f p) (by simp [ofGlobal, hmem])
  have h2 : f p = a ∨ f p = b := by
    simp only [p] at hl
    split_ifs at hl
    · exact Or.inl (Option.some.inj hl).symm
    · exact Or.inr (Option.some.inj hl).symm
  rcases h2 with h | h <;> rw [h] at h1 <;> simp at h1
  · exact hab h1.symm
  · exact hab h1

end RegroupScenario
