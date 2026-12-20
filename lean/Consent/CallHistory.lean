/-
  The call game with strategies that may depend on the whole history: Section 3g of *CORE and the Formal Results*
  (`notes/consent/core-connection.md`), on top of `CallGame.lean`, which has Markov strategies.

  A history (`Hist`) records for every earlier round the proposer, the proposal, the votes of the members and who was
  removed; participants already removed have no vote, so nothing of theirs is recorded (`ballots`). A
  profile (`HProfile`) gives proposals and votes for every history and group; its outcome law is `T`.

  * `one_shot`: if at no history a participant gains by one other vote or one other proposal (`OneShot`), then no
    participant gains by any other strategy, however it depends on the history, at any history, before the proposer is
    drawn and at the vote on any proposal.
  * `markov_perfect`: so an equilibrium in Markov strategies (`CallGame.SPE`) withstands every deviation.
  * `history_values`: if each proposer's best acceptable lotteries all give every participant the same value (the
    hypothesis of `CallGame.spe_unique`), every equilibrium with histories in which votes follow the acceptance rule
    (`HSPE`) gives at every history the values of the Markov equilibrium.

  Without that hypothesis histories can matter: what follows a call may then depend on the proposal and the votes.
-/
module

public import Mathlib
public import Consent.CallGame

@[expose] public section

open Finset CoreDraw CallGame

namespace CallHistory

variable {V : Type*} [DecidableEq V] {X : Type*} [Fintype X] [DecidableEq X]

/-- The earlier rounds, the last one first: proposer, proposal, votes, and who was removed. -/
abbrev Hist (V X : Type*) := List (V × (X → ℝ) × (V → Bool) × V)

/-- Proposals and votes for every history and group. -/
structure HProfile (V X : Type*) where
  prop : Hist V X → Finset V → V → X → ℝ
  vote : Hist V X → Finset V → V → (X → ℝ) → V → Bool

/-- The votes as recorded: those of the members. -/
def ballots (S : Finset V) (v : V → Bool) : V → Bool := fun i => decide (i ∈ S) && v i

/-- The lottery of the call after the round (k, L, v). -/
noncomputable def call (T : Hist V X → Finset V → X → ℝ) (h : Hist V X) (S : Finset V) (k : V) (L : X → ℝ)
    (v : V → Bool) : X → ℝ := fun x => avg S fun j => T ((k, L, ballots S v, j) :: h) (S.erase j) x

/-- What the votes v on the proposal L of k enact. -/
noncomputable def enact (T : Hist V X → Finset V → X → ℝ) (h : Hist V X) (S : Finset V) (k : V) (L : X → ℝ)
    (v : V → Bool) : X → ℝ := if ∀ m ∈ S, v m = true then L else call T h S k L v

/-- T is the outcome law of τ. -/
structure IsLaw (τ : HProfile V X) (ideal : V → X) (T : Hist V X → Finset V → X → ℝ) : Prop where
  single : ∀ h j, T h {j} = delta ideal {j}
  step : ∀ h (S : Finset V), 2 ≤ S.card →
    T h S = fun x => avg S fun k => enact T h S k (τ.prop h S k) (τ.vote h S k (τ.prop h S k)) x

/-- At no history does a participant gain by one other vote or one other proposal. -/
structure OneShot (U : V → X → ℝ) (τ : HProfile V X) (T : Hist V X → Finset V → X → ℝ) : Prop where
  vote : ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, ∀ L, ∀ m ∈ S, ∀ b : Bool,
    eu (enact T h S k L (Function.update (τ.vote h S k L) m b)) (U m) ≤ eu (enact T h S k L (τ.vote h S k L)) (U m)
  prop : ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, ∀ L, IsLot L →
    eu (enact T h S k L (τ.vote h S k L)) (U k) ≤
      eu (enact T h S k (τ.prop h S k) (τ.vote h S k (τ.prop h S k))) (U k)

/-- τ' differs from τ in the strategy of m only, and proposes lotteries. -/
structure Deviates (m : V) (τ τ' : HProfile V X) : Prop where
  prop : ∀ h S k, k ≠ m → τ'.prop h S k = τ.prop h S k
  vote : ∀ h S k L i, i ≠ m → τ'.vote h S k L i = τ.vote h S k L i
  lot : ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, IsLot (τ'.prop h S k)

omit [DecidableEq X] in
lemma eu_call (T : Hist V X → Finset V → X → ℝ) (h : Hist V X) (S : Finset V) (k : V) (L : X → ℝ) (v : V → Bool)
    (u : X → ℝ) : eu (call T h S k L v) u = avg S fun j => eu (T ((k, L, ballots S v, j) :: h) (S.erase j)) u :=
  eu_avg S (fun j => T ((k, L, ballots S v, j) :: h) (S.erase j)) u

omit [DecidableEq X] [Fintype X] in
/-- Only the votes of the members count. -/
lemma enact_congr (T : Hist V X → Finset V → X → ℝ) (h : Hist V X) (S : Finset V) (k : V) (L : X → ℝ)
    {v w : V → Bool} (e : ∀ i ∈ S, v i = w i) : enact T h S k L v = enact T h S k L w := by
  have h1 : ballots S v = ballots S w := by
    funext i
    by_cases hi : i ∈ S
    · simp [ballots, hi, e i hi]
    · simp [ballots, hi]
  have h2 : (∀ m ∈ S, v m = true) ↔ ∀ m ∈ S, w m = true :=
    forall₂_congr fun i hi => by rw [e i hi]
  unfold enact call
  simp only [h1, h2]

omit [DecidableEq X] in
/-- At a vote, if the deviation gains nothing after any call, it gains nothing now. -/
lemma vote_step {U : V → X → ℝ} {τ τ' : HProfile V X} {T T' : Hist V X → Finset V → X → ℝ} {m : V}
    (hone : OneShot U τ T) (hd : Deviates m τ τ') {S : Finset V} (hS : 2 ≤ S.card)
    (ih : ∀ h, ∀ j ∈ S, eu (T' h (S.erase j)) (U m) ≤ eu (T h (S.erase j)) (U m)) (h : Hist V X) {k : V} (hk : k ∈ S)
    (L : X → ℝ) : eu (enact T' h S k L (τ'.vote h S k L)) (U m) ≤ eu (enact T h S k L (τ.vote h S k L)) (U m) := by
  have hv : τ'.vote h S k L = Function.update (τ.vote h S k L) m (τ'.vote h S k L m) := by
    funext i
    by_cases hi : i = m
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi, hd.vote h S k L i hi]
  have h1 : eu (enact T' h S k L (τ'.vote h S k L)) (U m) ≤ eu (enact T h S k L (τ'.vote h S k L)) (U m) := by
    unfold enact
    split_ifs
    · exact le_rfl
    · rw [eu_call, eu_call]
      exact avg_mono S fun j hj => ih _ j hj
  refine h1.trans ?_
  by_cases hm : m ∈ S
  · rw [hv]; exact hone.vote h S hS k hk L m hm _
  · rw [enact_congr T h S k L fun i hi => hd.vote h S k L i fun e => hm (e ▸ hi)]

/-- **The one-shot principle**: if no participant gains by one other vote or one other proposal, no participant gains
by any other strategy, at any history, before the draw of the proposer and at the vote on any proposal. -/
theorem one_shot {U : V → X → ℝ} {ideal : V → X} {τ τ' : HProfile V X} {T T' : Hist V X → Finset V → X → ℝ} {m : V}
    (hT : IsLaw τ ideal T) (hT' : IsLaw τ' ideal T') (hone : OneShot U τ T) (hd : Deviates m τ τ') :
    (∀ h (S : Finset V), S.Nonempty → eu (T' h S) (U m) ≤ eu (T h S) (U m)) ∧
      ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, ∀ L,
        eu (enact T' h S k L (τ'.vote h S k L)) (U m) ≤ eu (enact T h S k L (τ.vote h S k L)) (U m) := by
  have main : ∀ n, ∀ S : Finset V, S.card = n → S.Nonempty → ∀ h, eu (T' h S) (U m) ≤ eu (T h S) (U m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hn hS h
      have h1 : 1 ≤ n := hn ▸ hS.card_pos
      rcases (by omega : n = 1 ∨ 2 ≤ n) with h2 | h2
      · obtain ⟨j, rfl⟩ := card_eq_one.mp (hn.trans h2)
        rw [hT.single, hT'.single]
      · have hc : 2 ≤ S.card := hn ▸ h2
        have ih' : ∀ h, ∀ j ∈ S, eu (T' h (S.erase j)) (U m) ≤ eu (T h (S.erase j)) (U m) := fun h j hj => by
          have e := card_erase_of_mem hj
          exact ih _ (by rw [e]; omega) _ rfl (card_pos.mp (by rw [e]; omega)) h
        rw [hT.step h S hc, hT'.step h S hc, eu_avg, eu_avg]
        refine avg_mono S fun k hk => (vote_step hone hd hc ih' h hk _).trans ?_
        by_cases hkm : k = m
        · subst hkm; exact hone.prop h S hc k hk _ (hd.lot h S hc k hk)
        · rw [hd.prop h S k hkm]
  refine ⟨fun h S hS => main _ S rfl hS h, fun h S hS k hk L => vote_step hone hd hS (fun h j hj => ?_) h hk L⟩
  have e := card_erase_of_mem hj
  exact main _ _ rfl (card_pos.mp (by rw [e]; omega)) h

/-! ### Markov equilibria -/

/-- A Markov profile, with histories that it ignores. -/
def lift (σ : Profile V X) : HProfile V X := ⟨fun _ S k => σ.prop S k, fun _ S k L => σ.vote S k L⟩

omit [Fintype X] in
lemma lift_law {σ : Profile V X} {ideal : V → X} {R : Finset V → X → ℝ} (hO : IsOutcome σ ideal R) :
    IsLaw (lift σ) ideal fun _ => R := ⟨fun _ => hO.single, fun _ S hS => hO.step S hS⟩

omit [DecidableEq X] in
lemma lift_one_shot {U : V → X → ℝ} {σ : Profile V X} {R : Finset V → X → ℝ} (hσ : SPE U σ R) :
    OneShot U (lift σ) fun _ => R := by
  refine ⟨fun h S _ k _ L m hm b => ?_, fun h S hS k hk L hL => hσ.prop S hS k hk L hL⟩
  have hcall : ∀ v, call (fun _ => R) h S k L v = callLaw R S := fun _ => rfl
  have hv : σ.vote S k L m = decide (thr U R S m ≤ eu L (U m)) := hσ.vote S k L m
  show eu (enact (fun _ => R) h S k L (Function.update (σ.vote S k L) m b)) (U m) ≤
    eu (enact (fun _ => R) h S k L (σ.vote S k L)) (U m)
  unfold enact
  rw [hcall, hcall]
  by_cases hA : ∀ i ∈ S, Function.update (σ.vote S k L) m b i = true <;>
    by_cases hB : ∀ i ∈ S, σ.vote S k L i = true
  · rw [ite_eq_left hA, ite_eq_left hB]
  · -- only m rejects L, which is worth less than the call
    rw [ite_eq_left hA, ite_eq_right hB]
    have h1 : σ.vote S k L m ≠ true := fun h2 => hB fun i hi => by
      by_cases him : i = m
      · rw [him, h2]
      · have := hA i hi; rwa [Function.update_of_ne him] at this
    rw [hv, ne_eq, decide_eq_true_eq] at h1
    exact (not_le.1 h1).le
  · rw [ite_eq_right hA, ite_eq_left hB]
    have h1 := hB m hm
    rw [hv, decide_eq_true_eq] at h1
    exact h1
  · rw [ite_eq_right hA, ite_eq_right hB]

/-- **A Markov equilibrium withstands every deviation**, however it depends on the history. -/
theorem markov_perfect {U : V → X → ℝ} {ideal : V → X} {σ : Profile V X} {R : Finset V → X → ℝ}
    (hO : IsOutcome σ ideal R) (hσ : SPE U σ R) {m : V} {τ' : HProfile V X} {T' : Hist V X → Finset V → X → ℝ}
    (hT' : IsLaw τ' ideal T') (hd : Deviates m (lift σ) τ') (h : Hist V X) (S : Finset V) (hS : S.Nonempty) :
    eu (T' h S) (U m) ≤ eu (R S) (U m) :=
  (one_shot (lift_law hO) hT' (lift_one_shot hσ) hd).1 h S hS

/-! ### The values of the equilibria with histories -/

/-- An equilibrium with histories in undominated votes: a member accepts exactly what is worth at least the call that
would follow their rejection, and no proposer gains by another lottery. -/
structure HSPE (U : V → X → ℝ) (τ : HProfile V X) (T : Hist V X → Finset V → X → ℝ) : Prop where
  lot : ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, IsLot (τ.prop h S k)
  vote : ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, ∀ L, ∀ m ∈ S, τ.vote h S k L m =
    decide (eu (call T h S k L (Function.update (τ.vote h S k L) m false)) (U m) ≤ eu L (U m))
  prop : ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, ∀ L, IsLot L →
    eu (enact T h S k L (τ.vote h S k L)) (U k) ≤
      eu (enact T h S k (τ.prop h S k) (τ.vote h S k (τ.prop h S k))) (U k)

lemma law_isLot {τ : HProfile V X} {ideal : V → X} {T : Hist V X → Finset V → X → ℝ} (hT : IsLaw τ ideal T)
    (hp : ∀ h (S : Finset V), 2 ≤ S.card → ∀ k ∈ S, IsLot (τ.prop h S k)) :
    ∀ n, ∀ S : Finset V, S.card = n → S.Nonempty → ∀ h, IsLot (T h S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS h
    have h1 : 1 ≤ n := hn ▸ hS.card_pos
    rcases (by omega : n = 1 ∨ 2 ≤ n) with h2 | h2
    · obtain ⟨j, rfl⟩ := card_eq_one.mp (hn.trans h2)
      rw [hT.single]; exact isLot_delta ideal j
    · have hc : 2 ≤ S.card := hn ▸ h2
      rw [hT.step h S hc]
      refine isLot_avg S hS _ fun k hk => ?_
      unfold enact
      split_ifs
      · exact hp h S hc k hk
      · refine isLot_avg S hS _ fun j hj => ?_
        have e := card_erase_of_mem hj
        exact ih _ (by rw [e]; omega) _ rfl (card_pos.mp (by rw [e]; omega)) _

/-- **Histories do not matter** where each proposer's best acceptable lotteries all give every participant the same
value: every equilibrium with histories has at every history the values of the Markov equilibrium. -/
theorem history_values {U : V → X → ℝ} {ideal : V → X} {σ : Profile V X} {R : Finset V → X → ℝ}
    {τ : HProfile V X} {T : Hist V X → Finset V → X → ℝ} (hO : IsOutcome σ ideal R) (hσ : SPE U σ R)
    (hT : IsLaw τ ideal T) (hτ : HSPE U τ T)
    (huniq : ∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ P P',
      BestAcc U S (thr U R S) k P → BestAcc U S (thr U R S) k P' → ∀ m, eu P (U m) = eu P' (U m)) :
    ∀ n, ∀ S : Finset V, S.card = n → S.Nonempty → ∀ h m, eu (T h S) (U m) = eu (R S) (U m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS h m
    have h1 : 1 ≤ n := hn ▸ hS.card_pos
    rcases (by omega : n = 1 ∨ 2 ≤ n) with h2 | h2
    · obtain ⟨j, rfl⟩ := card_eq_one.mp (hn.trans h2)
      rw [hT.single, hO.single]
    · have hc : 2 ≤ S.card := hn ▸ h2
      have small : ∀ j ∈ S, (S.erase j).card < n ∧ (S.erase j).Nonempty := fun j hj => by
        have e := card_erase_of_mem hj
        exact ⟨by rw [e]; omega, card_pos.mp (by rw [e]; omega)⟩
      -- every call has the values of the Markov call, whatever was proposed and voted
      have hcall : ∀ k L v i, eu (call T h S k L v) (U i) = thr U R S i := fun k L v i => by
        rw [eu_call]
        unfold thr callLaw
        rw [eu_avg]
        exact avg_congr S fun j hj => ih _ (small j hj).1 _ rfl (small j hj).2 _ i
      have hacc : ∀ k ∈ S, ∀ L, (∀ i ∈ S, τ.vote h S k L i = true) ↔ ∀ i ∈ S, thr U R S i ≤ eu L (U i) :=
        fun k hk L => forall₂_congr fun i hi => by rw [hτ.vote h S hc k hk L i hi, decide_eq_true_eq, hcall]
      have best : ∀ k ∈ S, BestAcc U S (thr U R S) k
          (enact T h S k (τ.prop h S k) (τ.vote h S k (τ.prop h S k))) := fun k hk => by
        refine ⟨?_, fun L hL => ?_⟩
        · unfold enact
          split_ifs with hA
          · exact ⟨hτ.lot h S hc k hk, (hacc k hk _).1 hA⟩
          · exact ⟨isLot_avg S hS _ fun j hj => law_isLot hT hτ.lot _ _ rfl (small j hj).2 _,
              fun i _ => (hcall _ _ _ i).ge⟩
        · have h3 := hτ.prop h S hc k hk L hL.1
          have h4 : enact T h S k L (τ.vote h S k L) = L := ite_eq_left ((hacc k hk L).2 hL.2)
          rwa [h4] at h3
      obtain ⟨P, hP, hb⟩ := spe_raiffa hO hσ S hc
      rw [hT.step h S hc, hP, eu_avg, eu_avg]
      exact avg_congr S fun k hk => huniq S hc k hk _ _ (best k hk) (hb k hk) m

end CallHistory
