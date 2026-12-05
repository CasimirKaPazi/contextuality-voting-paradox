/-
  Merging participants in Arrow's scenario, from *A Table of Conflicts by Level and Exit*
  (`notes/table-of-conflicts.md`, Section 5, "Merging participants is a restriction"), with the
  lemma on restriction of `Restriction.lean` and Arrow's scenario of `ArrowScenario.lean`.

  Let a surjection m : ι → ι′ merge the voters of ι into the composite voters ι′. A variable of
  the merged scenario, a pair with a column of the composite voters' bits, becomes the variable
  of the original with the column read through m (`mergeV`): the profiles in which the merged
  voters cast the same ballot.

  * `merge`: Arrow's scenario for ι′ is a restriction of Arrow's scenario for ι along `mergeV`:
    contexts go to contexts (`ctxOf_merge`), and an admissible assignment of the original on a
    merged context is one of the merged scenario, since unanimity of all voters is unanimity of
    the composite ones.
  * `merge_level_le`: so, for any permutations of ι that lift the permutations of ι′ along m,
    the level of the merged scenario is at least that of the original.
  * `level4_one`, `level_left`: with one voter left, the dictatorship of that voter is a
    symmetric global section, level 4; with two or more left the level stays 3
    (`ArrowScenario.level3`), for at least three alternatives.

  Not here: the case of two alternatives and four voters (the tie in May's theorem), whose
  scenario is not in Lean.
-/

module

public import Restriction
public import ArrowScenario

@[expose] public section

open Finset Scenarios ArrowScenario PathPinning

namespace Merging

variable {ι ι' α : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype α] [DecidableEq α]

/-- A variable of the merged scenario as one of the original: the column read through m. -/
def mergeV (m : ι → ι') (v : Var ι' α) : Var ι α := (v.1, v.2 ∘ m)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype α] [DecidableEq α] in
lemma mergeV_inj {m : ι → ι'} (hm : Function.Surjective m) : Function.Injective (mergeV (α := α) m) := by
  intro v w h
  simp only [mergeV, Prod.mk.injEq] at h
  exact Prod.ext h.1 (hm.injective_comp_right h.2)

omit [DecidableEq ι] [DecidableEq ι'] in
lemma ctxOf_merge (m : ι → ι') (π : ι' → Rk α) :
    (ctxOf π).image (mergeV m) = ctxOf (π ∘ m) := by
  ext v
  simp only [mem_image, mem_ctxOf_iff]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, by show w.2 ∘ m = _; rw [h2]; rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(v.1, col π v.1.1 v.1.2), ⟨h1, rfl⟩, Prod.ext rfl (by rw [h2]; rfl)⟩

/-- **Merging is a restriction**: Arrow's scenario for the composite voters ι′ is a restriction
of Arrow's scenario for ι. -/
noncomputable def merge {m : ι → ι'} (hm : Function.Surjective m) :
    Restriction.Restr (scen : Scenario (Var ι' α) Bool) (scen : Scenario (Var ι α) Bool) where
  ι := mergeV m
  inj := mergeV_inj hm
  ctx c hc := by
    obtain ⟨π, -, rfl⟩ := mem_image.mp hc
    rw [ctxOf_merge]
    exact mem_ctx _
  adm c hc ρ h := by
    obtain ⟨π', -, rfl⟩ := mem_image.mp hc
    obtain ⟨π, σ, hπ, hρ, hu⟩ := h
    rw [ctxOf_merge] at hπ
    have hπ' : π = π' ∘ m := ctxOf_inj hπ.symm
    subst hπ'
    refine ⟨π', σ, rfl, ?_, fun x y hxy => hu x y (fun k => hxy (m k))⟩
    funext v
    have := congrFun hρ (mergeV m v)
    rw [Restriction.push_apply (mergeV_inj hm)] at this
    rw [this]
    simp only [locOf, ofGlobal, ← ctxOf_merge m π',
      (mergeV_inj hm).mem_finset_image]
    rfl

/-- **Merging never lowers the level**, for permutations of ι that lift those of ι′ along m. -/
theorem merge_level_le {m : ι → ι'} (hm : Function.Surjective m)
    (φ : Equiv.Perm ι' → Equiv.Perm ι) (hφ : ∀ h k, m (φ h k) = h (m k)) :
    Restriction.level (voters (ι := ι) (α := α)) ≤ Restriction.level (voters (ι := ι') (α := α)) :=
  (merge hm).level_le voters voters φ (fun h f => by
    funext v
    simp only [Function.comp, voters, onAf, actV, inv_inv]
    show f (mergeV m (v.1, fun k => v.2 (h k))) = f (v.1, fun k => (v.2 ∘ m) (φ h k))
    simp only [mergeV, Function.comp, hφ]
    rfl)

/-- **One voter left: level 4.** The dictatorship of the only voter is a symmetric global
section. -/
theorem level4_one [Subsingleton ι] (k : ι) : Level4 (voters (ι := ι) (α := α)) := by
  refine ⟨dict k, dict_global k, fun g => ?_⟩
  funext v
  simp only [voters, onAf, actV, dict, inv_inv]
  rw [Subsingleton.elim (g k) k]

/-- The level of Arrow's scenario by the number of voters left, with at least three
alternatives: 3 while two or more are left, 4 with one. -/
theorem level_left (hα : 3 ≤ Fintype.card α) :
    (2 ≤ Fintype.card ι' → Restriction.level (voters (ι := ι') (α := α)) = 3) ∧
      (Fintype.card ι' = 1 → Restriction.level (voters (ι := ι') (α := α)) = 4) := by
  refine ⟨fun h => (Restriction.level_eq_three_iff _).mpr (level3 hα h), fun h => ?_⟩
  obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp h
  have : Subsingleton ι' := ⟨fun a b => (hk a).trans (hk b).symm⟩
  exact (Restriction.level_eq_four_iff _).mpr (level4_one k)

end Merging
