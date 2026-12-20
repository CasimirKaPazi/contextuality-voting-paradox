/-
  Without a bound on sharpness unsharp questions produce every model: *What Amplitudes Hold*
  (`notes/loops/what-amplitudes-hold.md`, Section 2, Proposition 1), for the scenarios of
  `Consistency/Scenarios.lean` and the operators of `UnsharpOperators.lean`.

  Unsharp questions for a scenario (`Unsharp`) are an effect for every variable and answer and, for every context, one
  joint measurement with positive effects that add up to 1 and to the effects of its variables.

  * `every_model`: for every model there are unsharp questions that give it in every state, on a space of any
    dimension. Each effect is a number times the identity. It is enough that the views agree on single variables
    (`WeakModel`); `every_model_full` is the case of full agreement, where the joint effects also agree on all shared
    variables.
-/
module

public import Mathlib
public import Consistency.Scenarios
public import Loops.UnsharpOperators

@[expose] public section

open Finset RealInnerProductSpace UnsharpOperators Scenarios

namespace CoinEffects

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unsharp questions: the effects E of the answers to single variables and, for every context, a joint measurement J
that adds up to them. -/
structure Unsharp (S : Scenario V O) (E : V → O → H →ₗ[ℝ] H) (J : Finset V → Loc V O → H →ₗ[ℝ] H) : Prop where
  pos : ∀ c ρ, Pos (J c ρ)
  total : ∀ c ∈ S.ctx, ∑ ρ, J c ρ = 1
  adds : ∀ c ∈ S.ctx, ∀ v ∈ c, ∀ o, ∑ ρ ∈ univ.filter (fun ρ => ρ v = some o), J c ρ = E v o

/-- The assignment of o to the variable v alone. -/
def only (v : V) (o : O) : Loc V O := fun w => if w = v then some o else none

omit [Fintype V] [Fintype O] [DecidableEq O] in
lemma restr_only (v : V) (o : O) (ρ : Loc V O) : restr {v} ρ = only v o ↔ ρ v = some o := by
  constructor
  · intro h
    have := congrFun h v
    simpa [restr, only] using this
  · intro h
    funext w
    by_cases hw : w = v
    · subst hw; simp [restr, only, h]
    · simp [restr, only, hw]

/-- The chance of the answer o to v in the context c. -/
lemma marg_only (μ : Loc V O → ℝ) (v : V) (o : O) :
    marg μ {v} (only v o) = ∑ ρ ∈ univ.filter (fun ρ => ρ v = some o), μ ρ := by
  unfold marg
  simp only [restr_only]

/-- The joint effects: the chances of the model times the identity. -/
def joint (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : Finset V → Loc V O → ℝ)
    (c : Finset V) (ρ : Loc V O) : H →ₗ[ℝ] H := e c ρ • 1

omit [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] in
lemma joint_chance (e : Finset V → Loc V O → ℝ) (c : Finset V) (ρ : Loc V O) (x : H) :
    ⟪joint H e c ρ x, x⟫ = e c ρ * ‖x‖ ^ 2 := by
  unfold joint
  rw [LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **Proposition 1.** Every model in which the views agree on single variables is produced by unsharp questions, in
every state, on a space of any dimension. -/
theorem every_model (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Scenario V O}
    {e : Finset V → Loc V O → ℝ} (he : WeakModel S e) :
    (∃ E : V → O → H →ₗ[ℝ] H, Unsharp S E (joint H e)) ∧
      ∀ ψ : H, ‖ψ‖ = 1 → ∀ c ρ, ⟪joint H e c ρ ψ, ψ⟫ = e c ρ := by
  classical
  refine ⟨⟨fun v o => (if h : ∃ c ∈ S.ctx, v ∈ c then marg (e h.choose) {v} (only v o) else 0) • 1,
    fun c ρ x => ?_, fun c hc => ?_, fun c hc v hv o => ?_⟩, fun ψ hψ c ρ => ?_⟩
  · rw [joint_chance]
    exact mul_nonneg (he.nonneg c ρ) (sq_nonneg _)
  · unfold joint
    rw [← sum_smul, he.total c hc, one_smul]
  · have h : ∃ c ∈ S.ctx, v ∈ c := ⟨c, hc, hv⟩
    unfold joint
    rw [← sum_smul, dite_eq_left h, ← marg_only,
      he.compat c hc _ h.choose_spec.1 v (mem_inter.2 ⟨hv, h.choose_spec.2⟩)]
  · rw [joint_chance, hψ]; ring

/-- If the views agree on all shared variables, so do the joint effects. -/
theorem every_model_full {S : Scenario V O} {e : Finset V → Loc V O → ℝ} (he : Model S e) {c c' : Finset V}
    (hc : c ∈ S.ctx) (hc' : c' ∈ S.ctx) (τ : Loc V O) :
    ∑ ρ ∈ univ.filter (fun ρ => restr (c ∩ c') ρ = τ), joint H e c ρ =
      ∑ ρ ∈ univ.filter (fun ρ => restr (c ∩ c') ρ = τ), joint H e c' ρ := by
  have h := he.compat c hc c' hc' τ
  unfold marg at h
  unfold joint
  rw [← sum_smul, ← sum_smul, h]

end CoinEffects
