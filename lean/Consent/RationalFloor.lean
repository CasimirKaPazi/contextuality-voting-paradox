/-
  The rational floor: *CORE and the Formal Results* (`notes/consent/core-connection.md`, Section 3b, the
  proposition of that name).

  A behaviour R gives every group S the lottery R S that the process leads to from S on, as in
  `CoreCriterion.lean`; it is individually rational (`IR`) if no member gets less than from a call.
  Participant i refuses every proposal if every group with i in it calls (`Calls`).

  * `refuse`, `refuse_IR`, `refuse_le`: from an individually rational behaviour one gets another in
    which i refuses everything and the groups without i act as before, and i holds no more in it. So
    refusing is the least i can hold given what the groups without i do: the others can bring the
    surpluses of the groups with i to zero.
  * `least_exists`: the least value to i is attained, among the individually rational behaviours in which i
    refuses (G_i), and among all behaviours in which i refuses (f_i, the paper's floor).
  * `guarantee`: G_i is also the least value to i over all individually rational behaviours, those in which
    i accepts some proposals included. So it is what i can guarantee, and refusing guarantees it.
  * `floor_between`: f_i ≤ G_i ≤ e_i, with e_i the endowment.

  The conditions on a behaviour are linear in its lotteries by definition of `IR` and `Calls`, which is the
  last sentence of the proposition.
-/
module

public import Mathlib
public import Consent.CoreCriterion

@[expose] public section

open Finset CoreDraw CoreCriterion

namespace RationalFloor

variable {V : Type*} [DecidableEq V] {X : Type*} [Fintype X]

/-- Participant i refuses everything: every group of two or more with i in it calls. -/
def Calls (R : Finset V → X → ℝ) (i : V) : Prop :=
  ∀ T : Finset V, i ∈ T → 2 ≤ T.card → R T = callLaw R T

/-- A behaviour without the condition of rationality: lotteries, and the ideal of a single participant. -/
def Behaviour (ideal : V → X) (R : Finset V → X → ℝ) : Prop :=
  (∀ S x, 0 ≤ R S x) ∧ (∀ S, ∑ x, R S x = 1) ∧ ∀ j u, eu (R {j}) u = u (ideal j)

/-- The behaviour R changed so that every group with i in it calls. -/
noncomputable def refuse (R : Finset V → X → ℝ) (i : V) (T : Finset V) : X → ℝ :=
  if i ∈ T ∧ 2 ≤ T.card then fun x => (T.card : ℝ)⁻¹ * ∑ k : T, refuse R i (T.erase k) x else R T
termination_by T.card
decreasing_by exact card_lt_card (erase_ssubset k.2)

omit [Fintype X] in
lemma refuse_else (R : Finset V → X → ℝ) (i : V) {T : Finset V} (h : ¬ (i ∈ T ∧ 2 ≤ T.card)) :
    refuse R i T = R T := by
  rw [refuse, ite_eq_right h]

omit [Fintype X] in
/-- In the new behaviour i refuses everything. -/
theorem refuse_calls (R : Finset V → X → ℝ) (i : V) : Calls (refuse R i) i := by
  intro T hi hT
  rw [refuse, ite_eq_left ⟨hi, hT⟩]
  funext x
  unfold callLaw avg
  rw [← sum_coe_sort T fun k => refuse R i (T.erase k) x]

lemma eu_call (R : Finset V → X → ℝ) (T : Finset V) (u : X → ℝ) :
    eu (callLaw R T) u = avg T fun k => eu (R (T.erase k)) u := eu_avg T _ u

lemma refuse_lot {R : Finset V → X → ℝ} (h0 : ∀ S x, 0 ≤ R S x) (h1 : ∀ S, ∑ x, R S x = 1) (i : V) :
    ∀ (n : ℕ) (T : Finset V), T.card = n →
      (∀ x, 0 ≤ refuse R i T x) ∧ ∑ x, refuse R i T x = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT
    by_cases h : i ∈ T ∧ 2 ≤ T.card
    · have hne : T.Nonempty := ⟨i, h.1⟩
      have hk := fun k (hk : k ∈ T) => ih _ (by rw [← hT]; exact card_erase_lt_of_mem hk)
        (T.erase k) rfl
      rw [refuse_calls R i T h.1 h.2]
      constructor
      · intro x
        unfold callLaw avg
        exact mul_nonneg (by positivity) (sum_nonneg fun k hk' => (hk k hk').1 x)
      · have := eu_call (refuse R i) T fun _ => 1
        simp only [eu, mul_one] at this
        rw [this, avg_congr T fun k hk' => (hk k hk').2, avg_const T hne]
    · rw [refuse_else R i h]; exact ⟨h0 T, h1 T⟩

/-- **The others can let i refuse**: the new behaviour is individually rational. -/
theorem refuse_IR {U : V → X → ℝ} {ideal : V → X} {R : Finset V → X → ℝ} (h : IR U ideal R) (i : V) :
    IR U ideal (refuse R i) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨fun S => (refuse_lot h0 h1 i _ S rfl).1, fun S => (refuse_lot h0 h1 i _ S rfl).2,
    fun j u => ?_, fun S hS m hm => ?_⟩
  · rw [refuse_else R i (by simp)]; exact h2 j u
  · by_cases hi : i ∈ S
    · rw [refuse_calls R i S hi hS, eu_call]
    · rw [refuse_else R i fun h => hi h.1, avg_congr S fun k _ => by
        rw [refuse_else R i fun h => hi (mem_of_mem_erase h.1)]]
      exact h3 S hS m hm

/-- **Refusing gives i no more** than accepting what is worth the call does. -/
theorem refuse_le {U : V → X → ℝ} {ideal : V → X} {R : Finset V → X → ℝ} (h : IR U ideal R) (i : V) :
    ∀ (n : ℕ) (T : Finset V), T.card = n → eu (refuse R i T) (U i) ≤ eu (R T) (U i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT
    by_cases hi : i ∈ T ∧ 2 ≤ T.card
    · rw [refuse_calls R i T hi.1 hi.2, eu_call]
      exact (avg_mono T fun k hk => ih _ (by rw [← hT]; exact card_erase_lt_of_mem hk)
        (T.erase k) rfl).trans (h.2.2.2 T hi.2 i hi.1)
    · rw [refuse_else R i hi]

/-! ### The least value -/

variable [Fintype V]

/-- g is the least value to the utility u, at the whole group, over the behaviours with the property P. -/
def Least (P : (Finset V → X → ℝ) → Prop) (u : X → ℝ) (g : ℝ) : Prop :=
  (∃ R, P R ∧ eu (R univ) u = g) ∧ ∀ R, P R → g ≤ eu (R univ) u

variable [DecidableEq X]

/-- The behaviour in which every group calls. -/
noncomputable def allCall (ideal : V → X) (S : Finset V) : X → ℝ :=
  rb ideal (if S = ∅ then univ else S)

lemma allCall_IR (U : V → X → ℝ) (ideal : V → X) [Nonempty V] (i : V) :
    IR U ideal (allCall ideal) ∧ Calls (allCall ideal) i ∧
      ∀ u, eu (allCall ideal univ) u = avg univ fun k => u (ideal k) := by
  have hne : ∀ T : Finset V, T.Nonempty → allCall ideal T = rb ideal T := fun T hT => by
    unfold allCall; rw [ite_eq_right hT.ne_empty]
  have hcall : ∀ T : Finset V, 2 ≤ T.card → allCall ideal T = callLaw (allCall ideal) T :=
    fun T hT => by
      funext x
      rw [hne T (card_pos.1 (by omega)), ← rb_call ideal T hT x]
      exact avg_congr T fun k hk => by
        rw [hne _ (card_pos.1 (by rw [card_erase_of_mem hk]; omega))]
  refine ⟨⟨fun S x => rb_nonneg ideal _ x, fun S => ?_, fun j u => ?_, fun S hS m _ => ?_⟩,
    fun T _ hT => hcall T hT, fun u => ?_⟩
  · unfold allCall
    split_ifs with h
    · exact rb_sum ideal _ univ_nonempty
    · exact rb_sum ideal _ (nonempty_iff_ne_empty.2 h)
  · rw [hne _ (singleton_nonempty j), eu_rb, avg_singleton]
  · rw [← eu_call, ← hcall S hS]
  · rw [hne _ univ_nonempty, eu_rb]

omit [DecidableEq V] [Fintype V] [DecidableEq X] in
lemma cont_eu (S : Finset V) (u : X → ℝ) :
    Continuous fun R : Finset V → X → ℝ => eu (R S) u := by
  unfold eu; fun_prop

omit [Fintype V] [DecidableEq X] in
lemma closed_behaviour (ideal : V → X) (i : V) :
    IsCompact {R : Finset V → X → ℝ | Behaviour ideal R ∧ Calls R i} := by
  have hc : ∀ S x, Continuous fun R : Finset V → X → ℝ => R S x := fun S x => by fun_prop
  refine (isCompact_Icc (a := (0 : Finset V → X → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [Behaviour, Calls, Set.ofPred_and, Set.ofPred_forall, funext_iff]
    refine ((isClosed_iInter fun S => isClosed_iInter fun x => isClosed_le continuous_const
      (hc S x)).inter ((isClosed_iInter fun S => isClosed_eq
        (continuous_finsetSum _ fun x _ => hc S x) continuous_const).inter
      (isClosed_iInter fun j => isClosed_iInter fun u => isClosed_eq (cont_eu _ u)
        continuous_const))).inter
      (isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun x => isClosed_eq (hc T x) ?_)
    unfold callLaw avg
    fun_prop
  · rintro R ⟨⟨h0, h1, -⟩, -⟩
    exact ⟨fun S x => h0 S x, fun S x => (single_le_sum (f := fun x => R S x)
      (fun y _ => h0 S y) (mem_univ x)).trans_eq (h1 S)⟩

omit [DecidableEq V] [DecidableEq X] in
lemma least_of_compact {P : (Finset V → X → ℝ) → Prop} (hP : IsCompact {R | P R}) (hne : ∃ R, P R)
    (u : X → ℝ) : ∃ g, Least P u g := by
  obtain ⟨R, hR, hmin⟩ := hP.exists_isMinOn hne (cont_eu univ u).continuousOn
  exact ⟨_, ⟨R, hR, rfl⟩, fun R' hR' => hmin hR'⟩

/-- **Both floors exist**: G_i, over the individually rational behaviours in which i refuses, and f_i, over
all behaviours in which i refuses. -/
theorem least_exists (U : V → X → ℝ) (ideal : V → X) (i : V) :
    (∃ G, Least (fun R => IR U ideal R ∧ Calls R i) (U i) G) ∧
      ∃ f, Least (fun R => Behaviour ideal R ∧ Calls R i) (U i) f := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨h1, h2, -⟩ := allCall_IR U ideal i
  have hK := closed_behaviour ideal i
  refine ⟨least_of_compact ?_ ⟨_, h1, h2⟩ _,
    least_of_compact hK ⟨_, ⟨h1.1, h1.2.1, h1.2.2.1⟩, h2⟩ _⟩
  refine hK.of_isClosed_subset ?_ fun R hR => ⟨⟨hR.1.1, hR.1.2.1, hR.1.2.2.1⟩, hR.2⟩
  have e : {R : Finset V → X → ℝ | IR U ideal R ∧ Calls R i} =
      {R | Behaviour ideal R ∧ Calls R i} ∩ {R | ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
        avg S (fun k => eu (R (S.erase k)) (U m)) ≤ eu (R S) (U m)} := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, IR, Behaviour]
    tauto
  rw [e]
  refine hK.isClosed.inter ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun m =>
    isClosed_iInter fun _ => isClosed_le ?_ (cont_eu S _)
  unfold avg
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => cont_eu _ _)

omit [DecidableEq X] in
/-- **What i can guarantee.** The least value over the individually rational behaviours in which i refuses
is the least over all individually rational behaviours. -/
theorem guarantee {U : V → X → ℝ} {ideal : V → X} {i : V} {G : ℝ}
    (h : Least (fun R => IR U ideal R ∧ Calls R i) (U i) G) : Least (IR U ideal) (U i) G := by
  obtain ⟨⟨R, hR, e⟩, hmin⟩ := h
  exact ⟨⟨R, hR.1, e⟩, fun R' hR' => (hmin _ ⟨refuse_IR hR' i, refuse_calls R' i⟩).trans
    (refuse_le hR' i _ univ rfl)⟩

/-- **The rational floor lies between the paper's floor and the endowment.** -/
theorem floor_between {U : V → X → ℝ} {ideal : V → X} {i : V} {f G : ℝ}
    (hf : Least (fun R => Behaviour ideal R ∧ Calls R i) (U i) f)
    (hG : Least (fun R => IR U ideal R ∧ Calls R i) (U i) G) :
    f ≤ G ∧ G ≤ avg univ fun k => U i (ideal k) := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨h1, h2, h3⟩ := allCall_IR U ideal i
  obtain ⟨R, hR, e⟩ := hG.1
  exact ⟨e ▸ hf.2 R ⟨⟨hR.1.1, hR.1.2.1, hR.1.2.2.1⟩, hR.2⟩, (hG.2 _ ⟨h1, h2⟩).trans_eq (h3 _)⟩

end RationalFloor
