/-
  *Four Levels of Obstruction in Social Choice* (`papers/drafts/levels-of-obstruction.md`), Section 4,
  "Electing nobody", as a level.

  The electorate scenario of `ElectorateScenario.lean` for three alternatives, with nobody (`none`) as a
  further result: the variables are the non-empty profiles of at most n voters, given by counts, so
  that rules are anonymous; a Condorcet winner is elected; and if both parts of a join elect the same
  candidate, the join elects that candidate. The condition says nothing on parts that elect nobody.

  * `nobody_level4`: for every n the scenario is at level 4 relative to the renamings of the
    alternatives, by the rule that elects the Condorcet winner or nobody.
  * `cwOrNobody_perm`, `cwOrNobody_rename`: the same rule on weighted electorates over any candidates,
    in the setting of `JoinLotteries.lean`, depends neither on the order of the ballots nor on the
    names of the candidates.
-/
module

public import Mathlib
public import Consistency.ElectorateScenario
public import Consistency.JoinLotteries

@[expose] public section

open Finset Scenarios ConsistencyCertificates ConsistencyExistence NeutralTwo

namespace ElectorateNobody

open ElectorateScenario

/-- The scenario with nobody as a further result. -/
def scenN (n : ℕ) : Scenario (V n) (Option (Fin 3)) where
  ctx := (scen n).ctx
  adm c ρ := (∀ r ∈ c, ∀ x y, CW r.1 x → ρ r = some y → y = some x) ∧
    ∀ p q r : V n, r.1 = p.1 + q.1 → c = {p, q, r} → ∀ x : Fin 3, ρ p = some (some x) →
      ρ q = some (some x) → ρ r = some (some x)

/-- The renaming acting on local assignments; nobody keeps its name. -/
def onLN {n : ℕ} (σ : Equiv.Perm (Fin 3)) (ρ : Loc (V n) (Option (Fin 3))) :
    Loc (V n) (Option (Fin 3)) := fun v => (ρ (onP σ⁻¹ v)).map (Option.map σ)

lemma map_inv_map (σ : Equiv.Perm (Fin 3)) (o : Option (Fin 3)) :
    (o.map σ).map ⇑σ⁻¹ = o := by cases o <;> simp

lemma onLN_inv {n : ℕ} (σ : Equiv.Perm (Fin 3)) (ρ : Loc (V n) (Option (Fin 3))) :
    onLN σ⁻¹ (onLN σ ρ) = ρ := by
  funext v
  simp only [onLN, inv_inv, onP_inv]
  cases ρ v with
  | none => rfl
  | some o => simp only [Option.map_some, map_inv_map]

lemma admN_act {n : ℕ} (σ : Equiv.Perm (Fin 3)) {c : Finset (V n)}
    {ρ : Loc (V n) (Option (Fin 3))} (h : (scenN n).adm c ρ) :
    (scenN n).adm (c.image (onP σ)) (onLN σ ρ) := by
  have back : ∀ (v : V n) (x : Fin 3), onLN σ ρ v = some (some x) →
      ρ (onP σ⁻¹ v) = some (some (σ⁻¹ x)) := fun v x hv => by
    obtain ⟨o, ho, h1⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 h1
    rw [ho]; simp
  refine ⟨fun r hr x y hcw hy => ?_, fun p q r hr hcq x hp hq => ?_⟩
  · rw [mem_onC] at hr
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hy
    have hcw' : CW (onP σ⁻¹ r).1 (σ⁻¹ x) := by
      rw [← cw_act σ]
      simp only [onP, ← act_mul, mul_inv_cancel, act_one]
      simpa using hcw
    rw [h.1 _ hr _ _ hcw' ho]
    simp
  · have hc : c = {onP σ⁻¹ p, onP σ⁻¹ q, onP σ⁻¹ r} := by
      rw [← image_inv σ c, hcq]
      simp [image_insert]
    have := h.2 _ _ _ (by simp only [onP]; rw [hr]; rfl) hc _ (back p x hp) (back q x hq)
    simp only [onLN, this, Option.map_some]
    simp

/-- The renamings of the alternatives as a symmetry. -/
def neutN (n : ℕ) : Symmetry (scenN n) (Equiv.Perm (Fin 3)) where
  onC := (neut n).onC
  onA σ f := fun v => (f (onP σ⁻¹ v)).map σ
  onL := onLN
  onC_mul := (neut n).onC_mul
  onC_one := (neut n).onC_one
  onA_mul σ τ f := by
    funext v
    simp only [mul_inv_rev, onP_mul, Option.map_map]
    rfl
  onL_inj σ ρ ρ' h := by rw [← onLN_inv σ ρ, h, onLN_inv]
  ctx_mem := (neut n).ctx_mem
  adm_iff σ c ρ := by
    refine ⟨fun h => ?_, admN_act σ⟩
    have := admN_act σ⁻¹ h
    rwa [show ((neut n).onC σ c).image (onP σ⁻¹) = c from image_inv σ c, onLN_inv] at this
  res σ c f := by
    funext v
    by_cases hv : onP σ⁻¹ v ∈ c
    · have : v ∈ (neut n).onC σ c := (mem_onC ..).2 hv
      simp only [ofGlobal, onLN, this, hv, ite_true, Option.map_some]
    · have : v ∉ (neut n).onC σ c := fun h => hv ((mem_onC ..).1 h)
      simp only [ofGlobal, onLN, this, hv, ite_false, Option.map_none]

lemma cw_add {p q : Prof} {x : Fin 3} (hp : CW p x) (hq : CW q x) : CW (p + q) x := by
  intro y hy
  have h1 := hp y hy
  have h2 := hq y hy
  rw [pref_add, pref_add]
  omega

/-- **With nobody admitted the scenario is at level 4**, for electorates of any size. -/
theorem nobody_level4 (n : ℕ) : Level4 (neutN n) := by
  refine ⟨fun v => cw? v.1, fun c _ => ⟨fun r hr x y hcw hy => ?_, fun p q r hr hcq x hp hq => ?_⟩,
    fun σ => funext fun v => ?_⟩
  · simp only [ofGlobal, hr, ite_true, Option.some.injEq] at hy
    rw [← hy, cw?_eq hcw]
  · have hpm : p ∈ c := by rw [hcq]; simp
    have hqm : q ∈ c := by rw [hcq]; simp
    have hrm : r ∈ c := by rw [hcq]; simp
    simp only [ofGlobal, hpm, hqm, hrm, ite_true, Option.some.injEq] at hp hq ⊢
    rw [hr]
    exact cw?_eq (cw_add (cw?_some hp) (cw?_some hq))
  · change (cw? (onP σ⁻¹ v).1).map σ = cw? v.1
    have e : actP σ (onP σ⁻¹ v).1 = v.1 := congrArg Subtype.val (onP_inv' σ v)
    cases h : cw? (onP σ⁻¹ v).1 with
    | some x =>
      have := (cw_act σ _ _).2 (cw?_some h)
      rw [e] at this
      rw [cw?_eq this]; rfl
    | none =>
      cases h' : cw? v.1 with
      | none => rfl
      | some x =>
        have h1 := cw?_some h'
        rw [← e, show x = σ (σ⁻¹ x) by simp, cw_act] at h1
        rw [cw?_eq h1] at h
        cases h

/-! ### Weighted electorates over any candidates -/

section weighted

open JoinLotteries

variable {α : Type*} [Fintype α]

/-- The rule that elects the Condorcet winner or nobody is anonymous. -/
theorem cwOrNobody_perm {p q : Elec α} (h : p.Perm q) : cwOrNobody p = cwOrNobody q := by
  have hs : ∀ a b, sup p a b = sup q a b := fun a b => (h.map _).sum_eq
  refine Option.ext fun x => ?_
  rw [cwOrNobody_eq_some, cwOrNobody_eq_some]
  simp only [JoinLotteries.CW, beats, hs]

/-- The electorate with the candidates renamed. -/
def rename (σ : Equiv.Perm α) (p : Elec α) : Elec α := p.map fun e => (e.1 ∘ σ.symm, e.2)

/-- And it is neutral. -/
theorem cwOrNobody_rename (σ : Equiv.Perm α) (p : Elec α) :
    cwOrNobody (rename σ p) = (cwOrNobody p).map σ := by
  have hs : ∀ a b, sup (rename σ p) (σ a) (σ b) = sup p a b := fun a b => by
    simp [JoinLotteries.sup, rename, Function.comp_def]
  have hcw : ∀ x, JoinLotteries.CW (rename σ p) (σ x) ↔ JoinLotteries.CW p x := fun x => by
    unfold JoinLotteries.CW beats
    rw [← σ.forall_congr_right]
    simp only [hs, ne_eq, σ.injective.eq_iff]
  refine Option.ext fun y => ?_
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [cwOrNobody_eq_some, hcw, ← cwOrNobody_eq_some]
  simp [Option.map_eq_some_iff]

end weighted

end ElectorateNobody
