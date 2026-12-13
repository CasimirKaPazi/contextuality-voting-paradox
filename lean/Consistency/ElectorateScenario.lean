/-
  The electorate scenario of *Four Levels of Obstruction in Social Choice*, Section 4 (the table
  of finite electorates), and of *Consistency as an Extension Problem*, Sections 3c and 3d, as one
  scenario in the frame of `Scenarios.lean`, for three alternatives and anonymous rules.

  Encoding as in `ConsistencyCertificates.lean`: a profile counts the voters holding each of the
  six rankings. The scenario for electorates of at most n voters (`scen n`):
  * the variables are the non-empty profiles of at most n voters (`V n`), with the winner as
    value; the empty electorate is left out, since every renaming fixes it;
  * the contexts are the joins {p, q, p + q} (`mem_ctx`). The join of p with itself is the
    context {p, 2p}: p is one variable (the reading of p + p with one variable);
  * admissible are the assignments that elect the Condorcet winner of every profile of the
    context that has one, and that elect at p + q the candidate elected at both p and q, if
    there is one (consistency).
  The renamings of the alternatives act on rankings (`renV`, from `NeutralTwo.lean`), profiles
  (`actP`) and winners, and form a symmetry of the scenario (`neut`), lawfully
  (`neut_lawful`); a symmetric global section is a neutral rule.

  * `global_iff`: a global section is a consistent Condorcet extension in the sense of
    `ConsistencyCertificates` (`CondDet`, `ConsDet`) on electorates of at most n voters.
  * `level4` (at most two voters): level 4, by the neutral rule `NeutralTwo.W2`.
  * `level3` (three to seven voters): level 3, by the rule `ConsistencyExistence.W7` and the
    Condorcet profile, which the cyclic renaming fixes (`no_neutral`, for every n ≥ 3).
  * `no_global` (eight voters and more): no global section, by `ConsistencyCertificates.det8`.
  * `level1` (nine voters and more): level 1. An empirical model gives a lottery at every
    profile (its marginal, `lot`) that elects the Condorcet winner with probability 1 and
    satisfies the join inequality (J) of Lemma 3 inside each join context (`lot_cons`), against
    `ConsistencyCertificates.lot9`.

  Not here: that at eight voters the scenario has an empirical model, which completes level 2.
  `ConsistencyModels.model8` gives one for the reading of p + p with two separate draws; for the
  reading with one variable it is to come from the double covering of
  `scripts/consistency/complex_covers.py`.
-/

module

public import Consistency.NeutralTwo
public import Consistency.Scenarios

@[expose] public section

open Finset Scenarios ConsistencyCertificates ConsistencyExistence NeutralTwo

namespace ElectorateScenario

/-! ### Renamings of the alternatives as a group action -/

lemma renV_mul : ∀ (σ τ : Equiv.Perm (Fin 3)) (v : Fin 6),
    renV ⇑(σ * τ) v = renV σ (renV τ v) := by decide +kernel

lemma renV_one : ∀ v : Fin 6, renV ⇑(1 : Equiv.Perm (Fin 3)) v = v := by decide

lemma rk_renV : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 6) (x : Fin 3), rk (renV σ v) (σ x) = rk v x := by
  decide

lemma renV_inv (σ : Equiv.Perm (Fin 3)) (v : Fin 6) : renV ⇑σ⁻¹ (renV σ v) = v := by
  rw [← renV_mul, inv_mul_cancel, renV_one]

lemma renV_inv' (σ : Equiv.Perm (Fin 3)) (v : Fin 6) : renV σ (renV ⇑σ⁻¹ v) = v := by
  rw [← renV_mul, mul_inv_cancel, renV_one]

/-- The renaming of the rankings as a bijection. -/
def renE (σ : Equiv.Perm (Fin 3)) : Fin 6 ≃ Fin 6 :=
  ⟨renV σ, renV ⇑σ⁻¹, renV_inv σ, renV_inv' σ⟩

/-- The renaming acting on a profile: the count of a ranking is the count of the ranking renamed
to it. -/
def actP (σ : Equiv.Perm (Fin 3)) (p : Prof) : Prof := fun u => p (renV ⇑σ⁻¹ u)

lemma pref_sum (p : Prof) (x y : Fin 3) :
    pref p x y = ∑ v, if rk v x < rk v y then p v else 0 := by
  simp [pref, Fin.sum_univ_six]

lemma size_sum (p : Prof) : size p = ∑ v, p v := by
  simp [size, Fin.sum_univ_six]

lemma pref_act (σ : Equiv.Perm (Fin 3)) (p : Prof) (x y : Fin 3) :
    pref (actP σ p) (σ x) (σ y) = pref p x y := by
  rw [pref_sum, pref_sum, ← Equiv.sum_comp (renE σ)]
  refine sum_congr rfl (fun v _ => ?_)
  simp only [renE, Equiv.coe_fn_mk, actP, renV_inv, rk_renV]

lemma size_act (σ : Equiv.Perm (Fin 3)) (p : Prof) : size (actP σ p) = size p := by
  rw [size_sum, size_sum, ← Equiv.sum_comp (renE σ)]
  refine sum_congr rfl (fun v _ => ?_)
  simp only [renE, Equiv.coe_fn_mk, actP, renV_inv]

lemma act_add (σ : Equiv.Perm (Fin 3)) (p q : Prof) : actP σ (p + q) = actP σ p + actP σ q := rfl

lemma act_mul (σ τ : Equiv.Perm (Fin 3)) (p : Prof) : actP (σ * τ) p = actP σ (actP τ p) := by
  funext u
  simp only [actP, mul_inv_rev, renV_mul]

lemma act_one (p : Prof) : actP 1 p = p := by
  funext u
  simp only [actP, inv_one, renV_one]

lemma cw_act (σ : Equiv.Perm (Fin 3)) (p : Prof) (x : Fin 3) : CW (actP σ p) (σ x) ↔ CW p x := by
  constructor
  · intro h y hy
    have := h (σ y) (fun e => hy (σ.injective e))
    rwa [pref_act, pref_act] at this
  · intro h y hy
    obtain ⟨y', rfl⟩ := σ.surjective y
    rw [pref_act, pref_act]
    exact h y' (fun e => hy (e ▸ rfl))

/-! ### The variables: non-empty profiles of at most n voters -/

/-- The non-empty profiles of at most n voters. -/
def V (n : ℕ) := {p : Prof // 0 < size p ∧ size p ≤ n}

instance (n : ℕ) : DecidableEq (V n) := inferInstanceAs (DecidableEq {p : Prof // 0 < size p ∧ size p ≤ n})

lemma le_size (p : Prof) (i : Fin 6) : p i ≤ size p := by
  fin_cases i <;> simp [size] <;> omega

/-- The profiles of at most n voters, as a finite set. -/
def profs (n : ℕ) : Finset Prof :=
  ((univ : Finset (Fin 6 → Fin (n + 1))).image (fun v i => (v i : ℕ))).filter
    (fun p => 0 < size p ∧ size p ≤ n)

instance (n : ℕ) : Fintype (V n) :=
  Fintype.subtype (profs n) (fun p => by
    simp only [profs, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    exact ⟨fun i => ⟨p i, Nat.lt_succ_of_le ((le_size p i).trans h.2)⟩, rfl⟩)

/-- The renaming acting on the variables. -/
def onP {n : ℕ} (σ : Equiv.Perm (Fin 3)) (v : V n) : V n := ⟨actP σ v.1, by rw [size_act]; exact v.2⟩

lemma onP_mul {n : ℕ} (σ τ : Equiv.Perm (Fin 3)) (v : V n) : onP (σ * τ) v = onP σ (onP τ v) :=
  Subtype.ext (act_mul σ τ v.1)

lemma onP_one {n : ℕ} (v : V n) : onP 1 v = v := Subtype.ext (act_one v.1)

lemma onP_inv {n : ℕ} (σ : Equiv.Perm (Fin 3)) (v : V n) : onP σ⁻¹ (onP σ v) = v := by
  rw [← onP_mul, inv_mul_cancel, onP_one]

lemma onP_inv' {n : ℕ} (σ : Equiv.Perm (Fin 3)) (v : V n) : onP σ (onP σ⁻¹ v) = v := by
  rw [← onP_mul, mul_inv_cancel, onP_one]

/-! ### The scenario -/

/-- The scenario of the joins of electorates of at most n voters. -/
def scen (n : ℕ) : Scenario (V n) (Fin 3) where
  ctx := (univ.filter (fun t : V n × V n × V n => t.2.2.1 = t.1.1 + t.2.1.1)).image
    (fun t => {t.1, t.2.1, t.2.2})
  adm c ρ := (∀ r ∈ c, ∀ x y, CW r.1 x → ρ r = some y → y = x) ∧
    ∀ p q r : V n, r.1 = p.1 + q.1 → c = {p, q, r} → ∀ x, ρ p = some x → ρ q = some x →
      ρ r = some x

lemma mem_ctx {n : ℕ} {c : Finset (V n)} :
    c ∈ (scen n).ctx ↔ ∃ p q r : V n, r.1 = p.1 + q.1 ∧ c = {p, q, r} := by
  simp only [scen, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨p, q, r, h, rfl⟩; exact ⟨p, q, r, h, rfl⟩
  · rintro ⟨p, q, r, h, rfl⟩; exact ⟨p, q, r, h, rfl⟩

lemma ofG_mem {n : ℕ} {c : Finset (V n)} {v : V n} (f : V n → Fin 3) (hv : v ∈ c) :
    ofGlobal c f v = some (f v) := by
  simp [ofGlobal, hv]

/-! ### Global sections are consistent Condorcet extensions -/

lemma cw?_some {p : Prof} {x : Fin 3} (h : cw? p = some x) : CW p x := by
  unfold cw? at h
  have hy := List.find?_some h
  exact of_decide_eq_true hy

lemma cw?_eq {p : Prof} {x : Fin 3} (h : CW p x) : cw? p = some x := by
  cases hc : cw? p with
  | none =>
    unfold cw? at hc
    rw [List.find?_eq_none] at hc
    exact absurd (decide_eq_true h) (hc x (List.mem_finRange x))
  | some y => rw [NeutralTwo.cw_unique (cw?_some hc) h]

lemma cons_mono {N n : ℕ} {W : Prof → Fin 3} (h : ConsDet N W) (hn : n ≤ N) : ConsDet n W :=
  fun p q hp hq hs => h p q hp hq (hs.trans hn)

lemma cond_mono {N n : ℕ} {W : Prof → Fin 3} (h : CondDet N W) (hn : n ≤ N) : CondDet n W :=
  fun p x hs => h p x (hs.trans hn)

lemma size_le_left (p q : Prof) : size p ≤ size (p + q) := by rw [size_add]; omega

lemma size_le_right (p q : Prof) : size q ≤ size (p + q) := by rw [size_add]; omega

/-- A consistent Condorcet extension gives a global section. -/
lemma isGlobal_of {n : ℕ} {W : Prof → Fin 3} (hD : CondDet n W) (hC : ConsDet n W) :
    IsGlobal (scen n) (fun v => W v.1) := by
  intro c hc
  refine ⟨fun r hr x y hcw hy => ?_, fun p q r hr hcq x hp hq => ?_⟩
  · rw [ofG_mem _ hr, Option.some.injEq] at hy
    rw [← hy]
    exact hD _ _ r.2.2 hcw
  · have hpm : p ∈ c := by rw [hcq]; simp
    have hqm : q ∈ c := by rw [hcq]; simp
    have hrm : r ∈ c := by rw [hcq]; simp
    rw [ofG_mem _ hpm, Option.some.injEq] at hp
    rw [ofG_mem _ hqm, Option.some.injEq] at hq
    rw [ofG_mem _ hrm, Option.some.injEq, hr]
    rw [hC p.1 q.1 p.2.1 q.2.1 (hr ▸ r.2.2) (hp.trans hq.symm), hp]

/-- **Global sections are consistent Condorcet extensions** on electorates of at most n
voters. -/
theorem global_iff {n : ℕ} :
    (∃ f, IsGlobal (scen n) f) ↔ ∃ W : Prof → Fin 3, CondDet n W ∧ ConsDet n W := by
  constructor
  · rintro ⟨f, hf⟩
    let W : Prof → Fin 3 := fun P => match cw? P with
      | some x => x
      | none => if h : 0 < size P ∧ size P ≤ n then f ⟨P, h⟩ else 0
    have hD : CondDet n W := fun P x _ h => by simp only [W, cw?_eq h]
    have hW : ∀ c ∈ (scen n).ctx, ∀ v ∈ c, W v.1 = f v := by
      intro c hc v hv
      cases h : cw? v.1 with
      | none => simp only [W, h, dite_eq_left_of_eq_true (eq_true v.2)]; rfl
      | some x =>
        simp only [W, h]
        exact ((hf c hc).1 v hv x (f v) (cw?_some h) (ofG_mem f hv)).symm
    refine ⟨W, hD, fun p q hp hq hs hpq => ?_⟩
    let vp : V n := ⟨p, hp, (size_le_left p q).trans hs⟩
    let vq : V n := ⟨q, hq, (size_le_right p q).trans hs⟩
    let vr : V n := ⟨p + q, hp.trans_le (size_le_left p q), hs⟩
    have hc : ({vp, vq, vr} : Finset (V n)) ∈ (scen n).ctx := mem_ctx.mpr ⟨vp, vq, vr, rfl, rfl⟩
    have ep := hW _ hc vp (by simp)
    have eq := hW _ hc vq (by simp)
    have er := hW _ hc vr (by simp)
    have := (hf _ hc).2 vp vq vr rfl rfl (f vp) (ofG_mem f (by simp))
      (by rw [ofG_mem f (by simp)]; rw [← eq, ← ep]; exact congrArg some hpq.symm)
    rw [ofG_mem f (by simp), Option.some.injEq] at this
    change W (p + q) = W p
    rw [show W (p + q) = W vr.1 from rfl, er, this, ← ep]
  · rintro ⟨W, hD, hC⟩
    exact ⟨_, isGlobal_of hD hC⟩

/-- **From eight voters, no global section** (`det8`). -/
theorem no_global {n : ℕ} (h8 : 8 ≤ n) : ¬ ∃ f, IsGlobal (scen n) f := by
  rw [global_iff]
  rintro ⟨W, hD, hC⟩
  exact det8 ⟨W, cond_mono hD h8, cons_mono hC h8⟩

/-! ### The renamings as a symmetry -/

lemma mem_onC {n : ℕ} (σ : Equiv.Perm (Fin 3)) (c : Finset (V n)) (v : V n) :
    v ∈ c.image (onP σ) ↔ onP σ⁻¹ v ∈ c := by
  constructor
  · rintro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    rwa [onP_inv]
  · intro h
    exact mem_image.mpr ⟨_, h, onP_inv' σ v⟩

lemma image_inv {n : ℕ} (σ : Equiv.Perm (Fin 3)) (c : Finset (V n)) :
    (c.image (onP σ)).image (onP σ⁻¹) = c := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := c)]
  congr 1
  funext v
  exact onP_inv σ v

/-- The renaming acting on local assignments: rename the profile and the winner. -/
def onLe {n : ℕ} (σ : Equiv.Perm (Fin 3)) (ρ : Loc (V n) (Fin 3)) : Loc (V n) (Fin 3) :=
  fun v => (ρ (onP σ⁻¹ v)).map σ

lemma onLe_inv {n : ℕ} (σ : Equiv.Perm (Fin 3)) (ρ : Loc (V n) (Fin 3)) :
    onLe σ⁻¹ (onLe σ ρ) = ρ := by
  funext v
  simp only [onLe, inv_inv, onP_inv, Option.map_map]
  have : (⇑σ⁻¹ ∘ ⇑σ) = id := by funext x; simp
  rw [this, Option.map_id]; rfl

lemma adm_act {n : ℕ} (σ : Equiv.Perm (Fin 3)) {c : Finset (V n)} {ρ : Loc (V n) (Fin 3)}
    (h : (scen n).adm c ρ) : (scen n).adm (c.image (onP σ)) (onLe σ ρ) := by
  refine ⟨fun r hr x y hcw hy => ?_, fun p q r hr hcq x hp hq => ?_⟩
  · rw [mem_onC] at hr
    simp only [onLe, Option.map_eq_some_iff] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    have hx : σ (σ⁻¹ x) = x := by simp
    have hcw' : CW (onP σ⁻¹ r).1 (σ⁻¹ x) := by
      rw [← cw_act σ]
      simp only [onP, ← act_mul, mul_inv_cancel, act_one, hx]
      exact hcw
    have := h.1 _ hr _ _ hcw' hy'
    rw [this, hx]
  · have hc : c = {onP σ⁻¹ p, onP σ⁻¹ q, onP σ⁻¹ r} := by
      rw [← image_inv σ c, hcq]
      simp [image_insert]
    simp only [onLe, Option.map_eq_some_iff] at hp hq ⊢
    obtain ⟨xp, hxp, ex⟩ := hp
    obtain ⟨xq, hxq, ex'⟩ := hq
    have hxq' : xq = xp := σ.injective (ex'.trans ex.symm)
    subst hxq'
    refine ⟨xq, h.2 _ _ _ ?_ hc xq hxp hxq, ex⟩
    simp only [onP]
    rw [hr]
    rfl

/-- **The renamings of the alternatives** as a symmetry of the electorate scenario. -/
def neut (n : ℕ) : Symmetry (scen n) (Equiv.Perm (Fin 3)) where
  onC σ c := c.image (onP σ)
  onA σ f := fun v => σ (f (onP σ⁻¹ v))
  onL := onLe
  onC_mul σ τ c := by
    rw [image_image]
    congr 1
    funext v
    exact onP_mul σ τ v
  onC_one c := by
    conv_rhs => rw [← image_id (s := c)]
    congr 1
    funext v
    exact onP_one v
  onA_mul σ τ f := by
    funext v
    simp only [mul_inv_rev, onP_mul, Equiv.Perm.mul_apply]
  onL_inj σ ρ ρ' h := by
    rw [← onLe_inv σ ρ, h, onLe_inv]
  ctx_mem σ c hc := by
    obtain ⟨p, q, r, hr, rfl⟩ := mem_ctx.mp hc
    refine mem_ctx.mpr ⟨onP σ p, onP σ q, onP σ r, ?_, by simp [image_insert]⟩
    simp only [onP, hr, act_add]
  adm_iff σ c ρ := by
    constructor
    · intro h
      have := adm_act σ⁻¹ h
      rwa [image_inv, onLe_inv] at this
    · exact adm_act σ
  res σ c f := by
    funext v
    simp only [ofGlobal, onLe, mem_onC]
    split_ifs <;> rfl

theorem neut_lawful (n : ℕ) : (neut n).Lawful where
  onL_mul σ τ ρ := by
    funext v
    simp only [neut, onLe, mul_inv_rev, onP_mul, Option.map_map]
    rfl
  onL_one ρ := by
    funext v
    simp only [neut, onLe, inv_one, onP_one, Equiv.Perm.coe_one]
    cases ρ v <;> rfl
  onC_inter σ c c' := image_inter _ _ (fun a b h => by
    have := congrArg (onP σ⁻¹) h
    rwa [onP_inv, onP_inv] at this)
  restr_onL σ T ρ := by
    funext v
    simp only [neut, restr, onLe, mem_onC]
    split_ifs <;> rfl

/-! ### The rows of the table -/

lemma neutral_W2 : ∀ (τ : Equiv.Perm (Fin 3)) (u v : Fin 6),
    W2 (actP τ (one u)) = τ (W2 (one u)) ∧ W2 (actP τ (one u + one v)) = τ (W2 (one u + one v)) := by
  decide +kernel

/-- **Up to two voters: level 4**, by the neutral rule `W2`. -/
theorem level4 {n : ℕ} (hn : n ≤ 2) : Level4 (neut n) := by
  refine ⟨fun v => W2 v.1, isGlobal_of (W2_cond n) (cons_mono W2_cons hn), fun σ => ?_⟩
  funext v
  change σ (W2 (actP σ⁻¹ v.1)) = W2 v.1
  rcases le_two (v.2.2.trans hn) with h | ⟨u, h⟩ | ⟨u, w, h⟩
  · exact absurd v.2.1 (by rw [h]; simp [size])
  · rw [h, (neutral_W2 σ⁻¹ u u).1]; simp
  · rw [h, (neutral_W2 σ⁻¹ u w).2]; simp

/-- The cyclic renaming fixes the Condorcet profile. -/
lemma act_Q0 : actP (finRotate 3)⁻¹ Q0 = Q0 := by decide

lemma rot_ne : ∀ x : Fin 3, finRotate 3 x ≠ x := by decide

/-- **From three voters no neutral assignment**: the Condorcet profile is fixed by the cyclic
renaming, which fixes no candidate. -/
theorem no_neutral {n : ℕ} (h3 : 3 ≤ n) : ¬ ∃ f, IsSymGlobal (neut n) f := by
  rintro ⟨f, -, hsym⟩
  let q : V n := ⟨Q0, by decide, le_trans (by decide) h3⟩
  have := congrFun (hsym (finRotate 3)) q
  change finRotate 3 (f (onP (finRotate 3)⁻¹ q)) = f q at this
  rw [show onP (finRotate 3)⁻¹ q = q from Subtype.ext act_Q0] at this
  exact rot_ne _ this

/-- **Three to seven voters: level 3**, by the rule `W7` and the Condorcet profile. -/
theorem level3 {n : ℕ} (h3 : 3 ≤ n) (h7 : n ≤ 7) : Level3 (neut n) :=
  ⟨⟨_, isGlobal_of (W7_cond n) (cons_mono W7_cons h7)⟩, no_neutral h3⟩

/-! ### Nine voters and more: level 1 -/

/-- The local assignment with the winner `x` at `v` alone. -/
def pt {n : ℕ} (v : V n) (x : Fin 3) : Loc (V n) (Fin 3) := fun w => if w = v then some x else none

lemma marg_pt {n : ℕ} (μ : Loc (V n) (Fin 3) → ℝ) (v : V n) (x : Fin 3) :
    marg μ {v} (pt v x) = ∑ ρ, if ρ v = some x then μ ρ else 0 := by
  unfold marg
  rw [sum_filter]
  refine sum_congr rfl (fun ρ _ => ?_)
  congr 1
  apply propext
  constructor
  · intro h
    have := congrFun h v
    simpa [restr, pt] using this
  · intro h
    funext w
    by_cases hw : w = v
    · subst hw; simp [restr, pt, h]
    · simp [restr, pt, hw]

/-- Every non-empty profile lies in a join context, once electorates of two voters count. -/
lemma exists_ctx {n : ℕ} (hn : 2 ≤ n) (v : V n) : ∃ c ∈ (scen n).ctx, v ∈ c := by
  by_cases hs : size v.1 < n
  · let w : V n := ⟨one 0, by decide, by have := size_one 0; omega⟩
    let r : V n := ⟨v.1 + one 0, by rw [size_add]; have := v.2.1; omega, by rw [size_add, size_one]; omega⟩
    exact ⟨{v, w, r}, mem_ctx.mpr ⟨v, w, r, rfl, rfl⟩, by simp⟩
  · obtain ⟨u, q, hq, hsq⟩ := peel v.2.1
    have hq0 : 0 < size q := by have := v.2.2; omega
    let w : V n := ⟨one u, by rw [size_one]; omega, by have := size_one u; omega⟩
    let q' : V n := ⟨q, hq0, by have := v.2.2; omega⟩
    exact ⟨{w, q', v}, mem_ctx.mpr ⟨w, q', v, hq, rfl⟩, by simp⟩

/-- The marginal at one variable does not depend on the context. -/
lemma marg_indep {n : ℕ} {e : Finset (V n) → Loc (V n) (Fin 3) → ℝ} (he : Model (scen n) e)
    {c c' : Finset (V n)} (hc : c ∈ (scen n).ctx) (hc' : c' ∈ (scen n).ctx) {v : V n}
    (hv : v ∈ c) (hv' : v ∈ c') (x : Fin 3) :
    marg (e c) {v} (pt v x) = marg (e c') {v} (pt v x) := by
  have hs : ({v} : Finset (V n)) ⊆ c ∩ c' := by simp [hv, hv']
  rw [marg_of_sub _ hs, marg_of_sub _ hs]
  exact sum_congr rfl (fun τ _ => he.compat c hc c' hc' τ)

/-- The marginals at one variable sum to 1. -/
lemma sum_marg {n : ℕ} {e : Finset (V n) → Loc (V n) (Fin 3) → ℝ} (he : Model (scen n) e)
    {c : Finset (V n)} (hc : c ∈ (scen n).ctx) {v : V n} (hv : v ∈ c) :
    ∑ x, marg (e c) {v} (pt v x) = 1 := by
  simp_rw [marg_pt]
  rw [sum_comm, ← he.total c hc]
  refine sum_congr rfl (fun ρ _ => ?_)
  by_cases h0 : e c ρ = 0
  · simp [h0]
  obtain ⟨f, rfl⟩ := (he.supp c hc ρ h0).2
  rw [ofG_mem f hv, Fintype.sum_eq_single (f v)]
  · simp
  · intro y hy; simp [Ne.symm hy]

/-- The lottery of an empirical model at a profile: its marginal in some context containing the
profile (the first candidate where the profile is empty or too large). -/
noncomputable def lot {n : ℕ} (hn : 2 ≤ n) (e : Finset (V n) → Loc (V n) (Fin 3) → ℝ) (P : Prof)
    (x : Fin 3) : ℝ :=
  if h : 0 < size P ∧ size P ≤ n then
    marg (e (exists_ctx hn ⟨P, h⟩).choose) {⟨P, h⟩} (pt ⟨P, h⟩ x)
  else if x = 0 then 1 else 0

lemma lot_eq {n : ℕ} (hn : 2 ≤ n) {e : Finset (V n) → Loc (V n) (Fin 3) → ℝ}
    (he : Model (scen n) e) {c : Finset (V n)} (hc : c ∈ (scen n).ctx) {v : V n} (hv : v ∈ c)
    (x : Fin 3) : lot hn e v.1 x = marg (e c) {v} (pt v x) := by
  unfold lot
  rw [dite_eq_left_of_eq_true (eq_true v.2)]
  obtain ⟨hc0, hv0⟩ := (exists_ctx hn v).choose_spec
  exact marg_indep he hc0 hc hv0 hv x

/-- The join inequality (J) inside a join context. -/
lemma lot_cons {n : ℕ} (hn : 2 ≤ n) {e : Finset (V n) → Loc (V n) (Fin 3) → ℝ}
    (he : Model (scen n) e) (p q : Prof) (hp : 0 < size p) (hq : 0 < size q)
    (hs : size (p + q) ≤ n) (a : Fin 3) :
    lot hn e p a + lot hn e q a - 1 ≤ lot hn e (p + q) a := by
  let vp : V n := ⟨p, hp, (size_le_left p q).trans hs⟩
  let vq : V n := ⟨q, hq, (size_le_right p q).trans hs⟩
  let vr : V n := ⟨p + q, hp.trans_le (size_le_left p q), hs⟩
  have hc : ({vp, vq, vr} : Finset (V n)) ∈ (scen n).ctx := mem_ctx.mpr ⟨vp, vq, vr, rfl, rfl⟩
  rw [show p = vp.1 from rfl, show q = vq.1 from rfl, show p + q = vr.1 from rfl,
    lot_eq hn he hc (by simp), lot_eq hn he hc (by simp), lot_eq hn he hc (by simp),
    marg_pt, marg_pt, marg_pt, ← he.total _ hc, sub_le_iff_le_add, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum (fun ρ _ => ?_)
  have h0 := he.nonneg {vp, vq, vr} ρ
  by_cases hz : e {vp, vq, vr} ρ = 0
  · simp [hz]
  have hadm := (he.supp _ hc ρ hz).1
  by_cases h1 : ρ vp = some a <;> by_cases h2 : ρ vq = some a
  · simp [h1, h2, hadm.2 vp vq vr rfl rfl a h1 h2]
  all_goals simp only [h1, h2, ite_true, ite_false]
  all_goals split_ifs <;> linarith

/-- **From nine voters: level 1.** The electorate scenario has no empirical model (`lot9`). -/
theorem level1 {n : ℕ} (h9 : 9 ≤ n) : Level1 (scen n) := by
  rintro ⟨e, he⟩
  have hn : 2 ≤ n := by omega
  apply lot9
  refine ⟨lot hn e, fun P hP => ?_, fun P x hP hcw => ?_,
    fun p q hp hq hs a => lot_cons hn he p q hp hq (hs.trans h9) a⟩
  · by_cases h0 : 0 < size P
    · let v : V n := ⟨P, h0, hP.trans h9⟩
      obtain ⟨c, hc, hv⟩ := exists_ctx hn v
      refine ⟨fun x => ?_, ?_⟩
      · rw [show P = v.1 from rfl, lot_eq hn he hc hv]
        unfold marg
        exact sum_nonneg (fun ρ _ => he.nonneg c ρ)
      · rw [show P = v.1 from rfl, lot_eq hn he hc hv, lot_eq hn he hc hv,
          lot_eq hn he hc hv, ← sum_marg he hc hv, Fin.sum_univ_three]
    · have hd : ¬ (0 < size P ∧ size P ≤ n) := fun h => h0 h.1
      refine ⟨fun x => ?_, ?_⟩ <;> simp [lot, hd]
      split_ifs <;> norm_num
  · have h0 : 0 < size P := by
      by_contra h
      have hP0 : P = 0 := size_zero (by omega)
      have := hcw (x + 1) (by fin_cases x <;> decide)
      simp [hP0, pref] at this
    let v : V n := ⟨P, h0, hP.trans h9⟩
    obtain ⟨c, hc, hv⟩ := exists_ctx hn v
    have hy : ∀ y, y ≠ x → marg (e c) {v} (pt v y) = 0 := by
      intro y hy
      rw [marg_pt]
      refine sum_eq_zero (fun ρ _ => ?_)
      split_ifs with hρ
      · by_contra hz
        exact hy ((he.supp c hc ρ hz).1.1 v hv x y hcw hρ)
      · rfl
    have hsum := sum_marg he hc hv
    rw [Fintype.sum_eq_single x hy] at hsum
    rw [show P = v.1 from rfl, lot_eq hn he hc hv, hsum]

end ElectorateScenario
