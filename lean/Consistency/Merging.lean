/-
  Merging participants in Arrow's scenario, from *A Table of Conflicts by Level and Exit*
  (`notes/consistency/table-of-conflicts.md`, Section 5, "Merging participants is a restriction"), with the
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

  The tie in May's theorem (Section 3.2 of the note), for two alternatives: a variable is a
  profile, its value the winner, and every winner is admissible (`mayScen`); the symmetry is the
  permutations of the voters in a subgroup K together with the exchange of the alternatives
  (`maySym`).

  * `may4_level3`: with four voters and all their permutations, level 3: the exchange of the
    alternatives with the exchange of the two halves fixes the tied profile.
  * `may_even_level3`, `may_odd_level4`: for every number of voters. With 2k voters and all
    their permutations, level 3: the exchange of the alternatives with the exchange of the two
    halves (`halves`, i ↔ i + k) fixes the tied profile (`tiedEven`); for k = 0 the empty
    profile is fixed by the exchange of the alternatives alone. With 2k + 1 voters and any
    group K of their permutations, level 4: majority rule (`majority`, from the number
    `forTrue` of voters for `true`) is a symmetric global section.
  * `mergeMay`: merging the first two voters is a restriction, onto the profiles of three
    voters.
  * `may_merged_level4`: with the permutations that keep the composite voter, level 4: the rule
    that follows the composite voter is a symmetric global section.
-/

module

public import Consistency.Restriction
public import Consistency.ArrowScenario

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

/-! ### The tie in May's theorem -/

section May

/-- The scenario of the tie in May's theorem for n voters and two alternatives: a variable is a
profile (each voter's choice between the alternatives `true` and `false`), its value the winner,
each profile is a context, and every winner is admissible. -/
def mayScen (n : ℕ) : Scenario (Fin n → Bool) Bool where
  ctx := univ.image fun π => {π}
  adm _ _ := True

variable {n : ℕ} (K : Subgroup (Equiv.Perm (Fin n)))

/-- A permutation of voters in K together with a renaming of the alternatives, acting on
profiles. -/
def act (g : K × Equiv.Perm Bool) (π : Fin n → Bool) : Fin n → Bool :=
  fun i => g.2 (π ((g.1 : Equiv.Perm (Fin n))⁻¹ i))

lemma act_mul (g h : K × Equiv.Perm Bool) (π : Fin n → Bool) :
    act K (g * h) π = act K g (act K h π) := by
  funext i
  simp [act, mul_inv_rev]

lemma act_one (π : Fin n → Bool) : act K 1 π = π := by
  funext i
  simp [act]

lemma act_inv_act (g : K × Equiv.Perm Bool) (π : Fin n → Bool) : act K g⁻¹ (act K g π) = π := by
  rw [← act_mul, inv_mul_cancel, act_one]

lemma act_act_inv (g : K × Equiv.Perm Bool) (π : Fin n → Bool) : act K g (act K g⁻¹ π) = π := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma mem_image_act {c : Finset (Fin n → Bool)} {g : K × Equiv.Perm Bool} {π : Fin n → Bool} :
    π ∈ c.image (act K g) ↔ act K g⁻¹ π ∈ c := by
  constructor
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h
    rwa [act_inv_act]
  · intro h
    exact mem_image.mpr ⟨_, h, act_act_inv K g π⟩

/-- The symmetry of May's scenario: permutations of the voters in K and the exchange of the
alternatives. -/
noncomputable def maySym : Symmetry (mayScen n) (K × Equiv.Perm Bool) where
  onC g c := c.image (act K g)
  onA g f := fun π => g.2 (f (act K g⁻¹ π))
  onL g ρ := fun π => (ρ (act K g⁻¹ π)).map g.2
  onC_mul g h c := by
    rw [image_image]
    exact congrArg (fun f => c.image f) (funext fun π => act_mul K g h π)
  onC_one c := by
    have : act K (1 : K × Equiv.Perm Bool) = id := funext (act_one K)
    rw [this, image_id]
  onA_mul g h f := by
    funext π
    simp only [mul_inv_rev, act_mul, Prod.snd_mul, Equiv.Perm.coe_mul, Function.comp_apply]
  onL_inj g ρ ρ' h := by
    funext π
    have := congrFun h (act K g π)
    simp only [act_inv_act] at this
    exact Option.map_injective g.2.injective this
  ctx_mem g c hc := by
    obtain ⟨π, -, rfl⟩ := mem_image.mp hc
    rw [image_singleton]
    exact mem_image_of_mem _ (mem_univ _)
  adm_iff _ _ _ := Iff.rfl
  res g c f := by
    funext π
    simp only [ofGlobal, mem_image_act]
    split_ifs <;> rfl

/-- The tied profile of four voters: the first two for `true`, the last two for `false`. -/
def tied : Fin 4 → Bool := ![true, true, false, false]

/-- **Two alternatives, four voters: level 3.** Every assignment of winners is a global section,
and none is fixed by the exchange of the alternatives together with the exchange of the two
halves of the voters, which fixes the tied profile. -/
theorem may4_level3 : Level3 (maySym (n := 4) ⊤) := by
  refine ⟨⟨fun _ => true, fun _ _ => trivial⟩, ?_⟩
  rintro ⟨f, -, hsym⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let g : (⊤ : Subgroup (Equiv.Perm (Fin 4))) × Equiv.Perm Bool :=
    (⟨σ, Subgroup.mem_top σ⟩, Equiv.swap true false)
  have hfix : act ⊤ g⁻¹ tied = tied := by
    funext i
    fin_cases i <;> rfl
  have := congrFun (hsym g) tied
  simp only [maySym, hfix] at this
  have e : Equiv.swap true false (f tied) = f tied := this
  cases h : f tied <;> rw [h] at e <;> simp at e

/-- Merging the first two voters: a profile of the composite voter and the other two is the
profile of four voters in which the first two vote alike. -/
def m3 : Fin 4 → Fin 3 := ![0, 0, 1, 2]

lemma m3_surj : Function.Surjective m3 := by decide

/-- **Merging is a restriction** here as well. -/
noncomputable def mergeMay : Restriction.Restr (mayScen 3) (mayScen 4) where
  ι := fun π => π ∘ m3
  inj := m3_surj.injective_comp_right
  ctx c hc := by
    obtain ⟨π, -, rfl⟩ := mem_image.mp hc
    rw [image_singleton]
    exact mem_image_of_mem _ (mem_univ _)
  adm _ _ _ _ := trivial

/-- The permutations of the three voters that keep the composite voter. -/
abbrev keep0 : Subgroup (Equiv.Perm (Fin 3)) := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)

/-- **Two alternatives, four voters, two merged: level 4.** No remaining symmetry exchanges the
composite voter with the others, and the rule that follows the composite voter is a symmetric
global section. -/
theorem may_merged_level4 : Level4 (maySym keep0) := by
  refine ⟨fun π => π 0, fun _ _ => trivial, fun g => ?_⟩
  funext π
  have h0 : ((g.1 : Equiv.Perm (Fin 3)))⁻¹ 0 = 0 := by
    have := g.1.2
    rw [MulAction.mem_stabilizer_iff] at this
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact this.symm
  simp only [maySym, act, Prod.snd_inv, Prod.fst_inv]
  rw [show ((g.1⁻¹ : keep0) : Equiv.Perm (Fin 3))⁻¹ 0 = 0 by
    rw [Subgroup.coe_inv, inv_inv]
    have := g.1.2
    rw [MulAction.mem_stabilizer_iff] at this
    exact this]
  simp

/-! ### May's tie for every number of voters -/

/-- The exchange of the two halves of 2k voters, `i ↔ i + k`. -/
def halves (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun i := ⟨if i.val < k then i.val + k else i.val - k, by split_ifs <;> omega⟩
  invFun i := ⟨if i.val < k then i.val + k else i.val - k, by split_ifs <;> omega⟩
  left_inv i := by ext; simp only; split_ifs <;> omega
  right_inv i := by ext; simp only; split_ifs <;> omega

/-- The tied profile of 2k voters: the first k for `true`, the others for `false`. -/
def tiedEven (k : ℕ) : Fin (2 * k) → Bool := fun i => decide (i.val < k)

/-- **Two alternatives, an even number of voters: level 3.** Every assignment of winners is a
global section, and none is fixed by the exchange of the alternatives together with the
exchange of the two halves of the voters, which fixes the tied profile. For k = 0 the empty
profile is fixed by the exchange of the alternatives alone. -/
theorem may_even_level3 (k : ℕ) : Level3 (maySym (n := 2 * k) ⊤) := by
  refine ⟨⟨fun _ => true, fun _ _ => trivial⟩, ?_⟩
  rintro ⟨f, -, hsym⟩
  let g : (⊤ : Subgroup (Equiv.Perm (Fin (2 * k)))) × Equiv.Perm Bool :=
    (⟨halves k, Subgroup.mem_top _⟩, Equiv.swap true false)
  have hfix : act ⊤ g⁻¹ (tiedEven k) = tiedEven k := by
    funext i
    simp only [act, g, Prod.snd_inv, Prod.fst_inv, Subgroup.coe_inv, inv_inv, tiedEven,
      Equiv.swap_inv]
    show Equiv.swap true false (decide ((halves k i).val < k)) = decide (i.val < k)
    simp only [halves, Equiv.coe_fn_mk]
    by_cases h : i.val < k
    · simp [h]
    · have h' : i.val - k < k := by omega
      simp [h, h']
  have := congrFun (hsym g) (tiedEven k)
  simp only [maySym, hfix] at this
  have e : Equiv.swap true false (f (tiedEven k)) = f (tiedEven k) := this
  cases h : f (tiedEven k) <;> rw [h] at e <;> simp at e

/-- The number of voters for `true`. -/
def forTrue {n : ℕ} (π : Fin n → Bool) : ℕ := ∑ i, if π i = true then 1 else 0

lemma forTrue_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → Bool) :
    forTrue (fun i => π (σ i)) = forTrue π :=
  Equiv.sum_comp σ (fun i => if π i = true then 1 else 0)

lemma forTrue_not {n : ℕ} (π : Fin n → Bool) : forTrue (fun i => !π i) + forTrue π = n := by
  unfold forTrue
  rw [← Finset.sum_add_distrib]
  have : ∀ i, ((if (!π i) = true then 1 else 0) + if π i = true then 1 else 0) = 1 := fun i => by
    cases π i <;> rfl
  rw [Finset.sum_congr rfl fun i _ => this i]; simp

/-- Majority rule for an odd number of voters. -/
def majority {n : ℕ} (π : Fin n → Bool) : Bool := decide (n < 2 * forTrue π)

/-- **Two alternatives, an odd number of voters: level 4**, for any group of permutations of
the voters together with the exchange of the alternatives: majority rule is a symmetric global
section. -/
theorem may_odd_level4 (k : ℕ) (K : Subgroup (Equiv.Perm (Fin (2 * k + 1)))) :
    Level4 (maySym K) := by
  refine ⟨majority, fun _ _ => trivial, fun g => ?_⟩
  funext π
  have hact : act K g⁻¹ π = fun i => g.2⁻¹ (π ((g.1 : Equiv.Perm (Fin (2 * k + 1))) i)) := by
    funext i; simp [act]
  show g.2 (majority (act K g⁻¹ π)) = majority π
  rw [hact]
  have two : ∀ e : Equiv.Perm Bool, e = 1 ∨ e = Equiv.swap true false := by decide
  rcases two g.2 with h | h
  · rw [h]
    simp only [inv_one, Equiv.Perm.coe_one, id_eq]
    unfold majority
    rw [forTrue_perm (g.1 : Equiv.Perm (Fin (2 * k + 1))) π]
  · rw [h]
    simp only [Equiv.swap_inv]
    set σ : Equiv.Perm (Fin (2 * k + 1)) := (g.1 : Equiv.Perm (Fin (2 * k + 1)))
    have e1 : (fun i => Equiv.swap true false (π (σ i))) = fun i => !π (σ i) := by
      funext i; cases π (σ i) <;> rfl
    rw [e1]
    have h1 := forTrue_not (fun j => π (σ j))
    rw [forTrue_perm σ π] at h1
    unfold majority
    by_cases hc : 2 * k + 1 < 2 * forTrue π
    · have : ¬ 2 * k + 1 < 2 * forTrue (fun i => !π (σ i)) := by omega
      rw [decide_eq_false this, decide_eq_true hc]; rfl
    · have : 2 * k + 1 < 2 * forTrue (fun i => !π (σ i)) := by omega
      rw [decide_eq_true this, decide_eq_false hc]; rfl

end May

end Merging
