/-
  Contextual joint draws under unanimity (*Gibbard–Satterthwaite as a Scenario*, Section 3, the
  example under "No contextual rule, but contextual joint draws"), in the frame of
  `Scenarios.lean` with the scenario `GSLevels.GSU`.

  Two voters (`Fin 2`) and three alternatives (`Fin 3`; a = 0, b = 1, c = 2). At the profile `πA`
  the first voter has a > c > b, at `πB` the ballot b > c > a; the second voter has c > a > b at
  both. The two profiles form the context `c0`.

  * `eJ`: the mixture of the two dictatorships with weights 1/2 (`mix half`) at every context
    but `c0`; at `c0` the draw (a, c) or (c, b), each with probability 1/2, in place of the
    mixture's (a, b) or (c, c).
  * `eJ_model`: `eJ` is an empirical model of `GSU` (full compatibility, admissibility and
    unanimity checked); `eJ_marginals`: its one-profile marginals are random dictatorship.
  * `eJ_contextual`: `eJ` is not non-contextual: no distribution on global sections induces it.
    A global section with a at `πA` and c at `πB` would be a deterministic rule whose marginals
    are, by the random dictatorship theorem (`GSLevels.models_dict`), a mixture of
    dictatorships; a at `πA` gives the first voter weight 1 and c at `πB` the second voter weight
    1 (`no_global_ac`).
  * `weights_fixed`: the marginals fix the weights: a mixture of dictatorships with the
    marginals of `eJ` gives each voter 1/2, and `eJ_ne_dict` shows that at `c0` it draws
    otherwise than `eJ`.

  The proof of `eJ_contextual` does not go through the weights: it uses only that the joint draw
  (a, c) has positive probability at `c0`. The note's argument (the weights are fixed, and the
  mixture with these weights draws otherwise) is `weights_fixed` with `eJ_ne_dict`, and it needs
  in addition that every global section is a dictatorship, which is the same appeal to the random
  dictatorship theorem.
-/

module

public import Consistency.GSLevels

@[expose] public section

open Finset Scenarios GSScenario GSCorollary GSLevels

namespace GSJointDraws

local notation "Rk" => PathPinning.Rk

/-! ### The ballots and the context -/

/-- a > c > b. -/
def rACB : Rk (Fin 3) := Rankings.toRk ![0, 2, 1] (by decide)
/-- b > c > a. -/
def rBCA : Rk (Fin 3) := Rankings.toRk ![2, 0, 1] (by decide)
/-- c > a > b. -/
def rCAB : Rk (Fin 3) := Rankings.toRk ![1, 2, 0] (by decide)

lemma top_ACB (x : Fin 3) : IsTop rACB x ↔ x = 0 := by
  revert x; decide
lemma top_BCA (x : Fin 3) : IsTop rBCA x ↔ x = 1 := by
  revert x; decide
lemma top_CAB (x : Fin 3) : IsTop rCAB x ↔ x = 2 := by
  revert x; decide

/-- The profile with a > c > b for the first voter. -/
def πA : Prof (Fin 2) (Fin 3) := ![rACB, rCAB]
/-- The profile with b > c > a for the first voter. -/
def πB : Prof (Fin 2) (Fin 3) := ![rBCA, rCAB]

lemma πA_ne_πB : πA ≠ πB := by
  intro h
  have := congrArg (fun π : Prof (Fin 2) (Fin 3) => (π 0).1 0 1) h
  revert this; decide

lemma nb_AB : Nb 0 πA πB := by
  refine ⟨πA_ne_πB, fun j hj => ?_⟩
  fin_cases j
  · exact absurd rfl hj
  · rfl

/-- The context `{πA, πB}`. -/
def c0 : Finset (Prof (Fin 2) (Fin 3)) := {πA, πB}

lemma c0_mem : c0 ∈ (ctxs : Finset (Finset (Prof (Fin 2) (Fin 3)))) := by
  rw [mem_ctxs]
  exact ⟨πA, πB, 0, nb_AB, rfl⟩

lemma A_mem : πA ∈ c0 := mem_insert_self _ _
lemma B_mem : πB ∈ c0 := mem_insert_of_mem (mem_singleton_self _)

/-! ### The mixture of the two dictatorships -/

/-- The weights 1/2 on the two dictatorships. -/
noncomputable def half (f : Prof (Fin 2) (Fin 3) → Fin 3) : ℝ :=
  (if f = dict 0 then 1 / 2 else 0) + (if f = dict 1 then 1 / 2 else 0)

lemma half_nonneg (f : Prof (Fin 2) (Fin 3) → Fin 3) : 0 ≤ half f := by
  unfold half; split_ifs <;> norm_num

lemma half_sum : ∑ f, half f = 1 := by
  simp only [half, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  norm_num

lemma half_global (f : Prof (Fin 2) (Fin 3) → Fin 3) (h : half f ≠ 0) :
    IsGlobal (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)) f := by
  unfold half at h
  by_cases h0 : f = dict 0
  · rw [h0]; exact dict_global 0
  by_cases h1 : f = dict 1
  · rw [h1]; exact dict_global 1
  simp [h0, h1] at h

lemma ofGlobal_single_iff {σ : Prof (Fin 2) (Fin 3)} {f : Prof (Fin 2) (Fin 3) → Fin 3}
    {x : Fin 3} : ofGlobal {σ} f = ptG σ x ↔ f σ = x := by
  constructor
  · intro h
    have := congrFun h σ
    rw [ptG, ofGlobal_mem (mem_singleton_self σ), ofGlobal_mem (mem_singleton_self σ)] at this
    exact Option.some_injective _ this
  · intro h
    exact ofGlobal_eq_of (fun v hv => by rw [mem_singleton.mp hv, h])

lemma dict_eq_iff (k : Fin 2) (σ : Prof (Fin 2) (Fin 3)) (x : Fin 3) :
    dict k σ = x ↔ IsTop (σ k) x :=
  ⟨fun h => h ▸ topOf_spec _, fun h => isTop_unique (topOf_spec _) h⟩

/-- Random dictatorship for the two voters. -/
noncomputable def RD : Prof (Fin 2) (Fin 3) → Fin 3 → ℝ := LD (fun _ => 1 / 2)

/-- The one-profile marginals of the mixture are random dictatorship. -/
lemma marg_half {c : Finset (Prof (Fin 2) (Fin 3))} {σ : Prof (Fin 2) (Fin 3)} (hσ : σ ∈ c)
    (x : Fin 3) : marg (mix half c) {σ} (ptG σ x) = RD σ x := by
  rw [marg_mix, singleton_inter_of_mem hσ]
  simp only [ofGlobal_single_iff, sum_filter, half, sum_add_distrib]
  have key : ∀ g : Prof (Fin 2) (Fin 3) → Fin 3,
      ∑ a : Prof (Fin 2) (Fin 3) → Fin 3, (if a σ = x then if a = g then (1 / 2 : ℝ) else 0
        else 0) = if g σ = x then 1 / 2 else 0 := by
    intro g
    rw [Fintype.sum_eq_single g]
    · simp
    · intro b hb; simp [hb]
  rw [key, key]
  simp only [RD, LD, Fin.sum_univ_two, dict_eq_iff]

/-! ### The model -/

/-- The joint draw at `c0`: (a, c) or (c, b), each with probability 1/2. -/
noncomputable def J (x y : Fin 3) : ℝ := if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1 / 2 else 0

/-- The family of context distributions: the mixture of the dictatorships, with the joint draw
`J` at `c0`. -/
noncomputable def eJ (c : Finset (Prof (Fin 2) (Fin 3))) (ρ : Loc (Prof (Fin 2) (Fin 3)) (Fin 3)) :
    ℝ := by
  classical
  exact if c = c0 then ∑ x, ∑ y, if ρ = ofGlobal c0 (two πA x y) then J x y else 0
    else mix half c ρ

lemma eJ_c0 (ρ : Loc (Prof (Fin 2) (Fin 3)) (Fin 3)) :
    eJ c0 ρ = ∑ x, ∑ y, if ρ = ofGlobal c0 (two πA x y) then J x y else 0 := by
  simp [eJ]

lemma eJ_ne {c : Finset (Prof (Fin 2) (Fin 3))} (hc : c ≠ c0) (ρ : Loc (Prof (Fin 2) (Fin 3)) (Fin 3)) :
    eJ c ρ = mix half c ρ := by
  simp [eJ, hc]

lemma RD_A (x : Fin 3) : RD πA x = if x = 0 ∨ x = 2 then 1 / 2 else 0 := by
  simp only [RD, LD, Fin.sum_univ_two]
  change ((if IsTop rACB x then _ else _) + (if IsTop rCAB x then _ else _) : ℝ) = _
  simp only [top_ACB, top_CAB]
  fin_cases x <;> norm_num

lemma RD_B (x : Fin 3) : RD πB x = if x = 1 ∨ x = 2 then 1 / 2 else 0 := by
  simp only [RD, LD, Fin.sum_univ_two]
  change ((if IsTop rBCA x then _ else _) + (if IsTop rCAB x then _ else _) : ℝ) = _
  simp only [top_BCA, top_CAB]
  fin_cases x <;> norm_num

lemma J_props : (∀ a b, 0 ≤ J a b) ∧ (∀ a, ∑ b, J a b = RD πA a) ∧
    (∀ b, ∑ a, J a b = RD πB b) ∧
    (∀ a b, J a b ≠ 0 → Rankings.AdmR (πA 0) (πB 0) a b) := by
  refine ⟨fun a b => by unfold J; split_ifs <;> norm_num, fun a => ?_, fun b => ?_, ?_⟩
  · rw [RD_A]; fin_cases a <;> simp [J]
  · rw [RD_B]; fin_cases b <;> simp [J]
  · intro a b h
    have h' : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
      by_contra hn; exact h (by simp [J, hn])
    change Rankings.AdmR rACB rBCA a b
    unfold Rankings.AdmR
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma local_c0 : (∀ ρ, 0 ≤ eJ c0 ρ) ∧ ∑ ρ, eJ c0 ρ = 1 ∧
    (∀ ρ, eJ c0 ρ ≠ 0 → admGS c0 ρ ∧ ∃ f, ρ = ofGlobal c0 f) ∧
    (∀ x, marg (eJ c0) {πA} (ptG πA x) = RD πA x) ∧
    (∀ x, marg (eJ c0) {πB} (ptG πB x) = RD πB x) :=
  local_props (L := RD) (fun σ => LD_sum (by simp) σ) nb_AB J_props c0 rfl (eJ c0)
    eJ_c0

lemma unan_c0 (ρ : Loc (Prof (Fin 2) (Fin 3)) (Fin 3)) : UnanLoc c0 ρ := by
  intro σ hσ x a _ ha
  have h1 := ha 0
  have h2 := ha 1
  rcases mem_insert.mp hσ with e | e
  · rw [e] at h1 h2
    have := (top_ACB a).mp h1
    have := (top_CAB a).mp h2
    omega
  · rw [mem_singleton.mp e] at h1 h2
    have := (top_BCA a).mp h1
    have := (top_CAB a).mp h2
    omega

/-- **The model.** `eJ` is an empirical model of the scenario with unanimity. -/
theorem eJ_model : Model (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)) eJ := by
  have hM := mix_model GSU half_nonneg half_sum half_global
  obtain ⟨l1, l2, l3, l4, l5⟩ := local_c0
  have hloc : ∀ c ∈ (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)).ctx,
      ∀ v ∈ c, ∀ x, marg (eJ c) {v} (ptG v x) = RD v x := by
    intro c _ v hv x
    by_cases hc : c = c0
    · subst hc
      rcases mem_insert.mp hv with e | e
      · rw [e]; exact l4 x
      · rw [mem_singleton.mp e]; exact l5 x
    · have : eJ c = mix half c := funext (eJ_ne hc)
      rw [this]; exact marg_half hv x
  have hsupp : ∀ c ∈ (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)).ctx, ∀ ρ, eJ c ρ ≠ 0 →
      GSU.adm c ρ ∧ ∃ f, ρ = ofGlobal c f := by
    intro c hc ρ hρ
    by_cases h0 : c = c0
    · subst h0
      obtain ⟨ha, hf⟩ := l3 ρ hρ
      exact ⟨⟨ha, unan_c0 ρ⟩, hf⟩
    · rw [eJ_ne h0] at hρ
      exact hM.supp c hc ρ hρ
  have htot : ∀ c ∈ (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)).ctx, ∑ ρ, eJ c ρ = 1 := by
    intro c hc
    by_cases h0 : c = c0
    · subst h0; exact l2
    · simp only [eJ_ne h0]; exact hM.total c hc
  refine ⟨fun c ρ => ?_, htot, hsupp, ?_⟩
  · by_cases h0 : c = c0
    · subst h0; exact l1 ρ
    · rw [eJ_ne h0]; exact hM.nonneg c ρ
  · refine compat_of_pairs GSU (fun c hc => ?_) htot (fun c hc ρ h => (hsupp c hc ρ h).2) RD hloc
    obtain ⟨π, π', k, hnb, rfl⟩ := mem_ctxs.mp hc
    exact card_pair hnb.1

/-- The one-profile marginals of `eJ` are random dictatorship. -/
theorem eJ_marginals : HasMarginals eJ RD := by
  intro c hc v hv x
  by_cases h0 : c = c0
  · subst h0
    obtain ⟨-, -, -, l4, l5⟩ := local_c0
    rcases mem_insert.mp hv with e | e
    · rw [e]; exact l4 x
    · rw [mem_singleton.mp e]; exact l5 x
  · have : eJ c = mix half c := funext (eJ_ne h0)
    rw [this]; exact marg_half hv x

/-! ### Not a mixture of global sections -/

lemma margOf_point (h2 : 2 ≤ Fintype.card (Fin 3)) (f : Prof (Fin 2) (Fin 3) → Fin 3)
    (σ : Prof (Fin 2) (Fin 3)) (x : Fin 3) :
    margOf h2 (mix (point f)) σ x = if f σ = x then 1 else 0 := by
  unfold margOf
  rw [marg_mix]
  change mix (point f) _ _ = _
  rw [mix_point, singleton_inter_of_mem (self_mem_ctx0 h2 σ)]
  simp only [ofGlobal_single_iff]

lemma LD_A (lam : Fin 2 → ℝ) : LD lam πA 0 = lam 0 := by
  simp only [LD, Fin.sum_univ_two]
  change ((if IsTop rACB 0 then _ else _) + (if IsTop rCAB 0 then _ else _) : ℝ) = _
  rw [ite_eq_left ((top_ACB 0).mpr rfl), ite_eq_right (fun h => absurd ((top_CAB 0).mp h) (by decide))]
  ring

lemma LD_B (lam : Fin 2 → ℝ) : LD lam πB 2 = lam 1 := by
  simp only [LD, Fin.sum_univ_two]
  change ((if IsTop rBCA 2 then _ else _) + (if IsTop rCAB 2 then _ else _) : ℝ) = _
  rw [ite_eq_right (fun h => absurd ((top_BCA 2).mp h) (by decide)), ite_eq_left ((top_CAB 2).mpr rfl)]
  ring

/-- No global section of `GSU` elects a at `πA` and c at `πB`. -/
theorem no_global_ac {f : Prof (Fin 2) (Fin 3) → Fin 3}
    (hf : IsGlobal (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)) f) (hA : f πA = 0)
    (hB : f πB = 2) : False := by
  obtain ⟨lam, -, h1, hL⟩ := models_dict (by simp) (point_model hf).1
  have eA := hL πA 0
  have eB := hL πB 2
  rw [margOf_point, ite_eq_left hA, LD_A] at eA
  rw [margOf_point, ite_eq_left hB, LD_B] at eB
  rw [Fin.sum_univ_two] at h1
  linarith

lemma eJ_ac : eJ c0 (ofGlobal c0 (two πA 0 2)) = 1 / 2 := by
  rw [eJ_c0]
  have hpq := πA_ne_πB
  rw [Fintype.sum_eq_single 0, Fintype.sum_eq_single 2]
  · simp [J]
  · intro y hy
    exact ite_eq_right (fun h => hy ((two_iff hpq).mp h).2.symm)
  · intro x hx
    exact sum_eq_zero (fun y _ => ite_eq_right (fun h => hx ((two_iff hpq).mp h).1.symm))

set_option linter.constructorNameAsVariable false in
/-- **The example of the note.** `eJ` is an empirical model of the Gibbard–Satterthwaite
scenario with unanimity that is not induced by any distribution on global sections. -/
theorem eJ_contextual :
    Model (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)) eJ ∧
      ¬ NonContextual (GSU : Scenario (Prof (Fin 2) (Fin 3)) (Fin 3)) eJ := by
  refine ⟨eJ_model, ?_⟩
  rintro ⟨d, -, -, hg, he⟩
  have h := he c0 c0_mem (ofGlobal c0 (two πA 0 2))
  rw [eJ_ac] at h
  unfold mix at h
  obtain ⟨f, hf, hdf⟩ := exists_ne_zero_of_sum_ne_zero (h ▸ (by norm_num : (1 / 2 : ℝ) ≠ 0))
  simp only [mem_filter, mem_univ, true_and] at hf
  have hA := congrFun hf πA
  have hB := congrFun hf πB
  rw [ofGlobal_mem A_mem, ofGlobal_mem A_mem] at hA
  rw [ofGlobal_mem B_mem, ofGlobal_mem B_mem] at hB
  simp only [two, ite_true, Option.some.injEq] at hA
  simp only [two, ite_eq_right πA_ne_πB.symm, Option.some.injEq] at hB
  exact no_global_ac (hg f hdf) hA hB

/-! ### The weights are fixed by the marginals -/

/-- A mixture of dictatorships with the marginals of `eJ` gives each voter weight 1/2. -/
theorem weights_fixed {lam : Fin 2 → ℝ} (h : ∀ σ x, LD lam σ x = RD σ x) :
    lam = fun _ => 1 / 2 := by
  have e0 := h πA 0
  have e1 := h πB 2
  rw [LD_A, RD_A] at e0
  rw [LD_B, RD_B] at e1
  funext k
  fin_cases k
  · simpa using e0
  · simpa using e1

set_option linter.constructorNameAsVariable false in
/-- The mixture of dictatorships with these weights draws otherwise at `c0`: it gives the pair
(a, c) probability 0, `eJ` gives it 1/2. -/
theorem eJ_ne_dict : mix half c0 (ofGlobal c0 (two πA 0 2)) = 0 ∧
    eJ c0 (ofGlobal c0 (two πA 0 2)) = 1 / 2 := by
  refine ⟨?_, eJ_ac⟩
  unfold mix
  refine sum_eq_zero (fun f hf => ?_)
  simp only [mem_filter, mem_univ, true_and] at hf
  have hA := congrFun hf πA
  have hB := congrFun hf πB
  rw [ofGlobal_mem A_mem, ofGlobal_mem A_mem] at hA
  rw [ofGlobal_mem B_mem, ofGlobal_mem B_mem] at hB
  simp only [two, ite_true, Option.some.injEq] at hA
  simp only [two, ite_eq_right πA_ne_πB.symm, Option.some.injEq] at hB
  unfold half
  have n0 : f ≠ dict 0 := by
    rintro rfl
    have := (dict_eq_iff 0 πB 2).mp hB
    exact absurd ((top_BCA 2).mp this) (by decide)
  have n1 : f ≠ dict 1 := by
    rintro rfl
    have := (dict_eq_iff 1 πA 0).mp hA
    exact absurd ((top_CAB 0).mp this) (by decide)
  simp [n0, n1]

end GSJointDraws
