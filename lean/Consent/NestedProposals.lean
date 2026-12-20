/-
  Proposals inside the call: *CORE and the Formal Results* (`notes/consent/core-connection.md`, Section 3i,
  the proposition on what the protocol keeps, items 3 and 4).

  A proposer group T works for a target set B of lotteries. If T has one member, the proposal is that
  member's best lottery in B. Otherwise T falls back on the average of the proposals that T without one
  member would make; its members accept only lotteries in B that each of them weakly prefers to that
  fallback (`target`), and a smaller group drawn from T works for this smaller target. `Made T B P` says
  that P can come out of this, for whatever groups are drawn.

  * `made_mem`: every proposal lies in the target, if that is convex. So a proposal made at a group S, whose
    target is the set of lotteries that every member of S weakly prefers to an exclusion, passes the
    vote of S, however the proposer groups inside worked and whom they excluded.
  * `made_accepts`: every member of a proposer group gets at least its fallback.
  * `made_exists`: for a compact, convex and nonempty target every nonempty group has a proposal; and by
    `target_ok` the smaller target is again of this kind, so this holds at every level, whichever groups
    are drawn (`made_step`).
  * `made_single`: with one proposer the proposal is the proposer's best acceptable lottery, as in
    `CallGame.lean`.
-/
module

public import Mathlib
public import Consent.CallGame

@[expose] public section

open Finset CoreDraw CallGame

namespace NestedProposals

variable {V : Type*} [DecidableEq V] {X : Type*} [Fintype X]

/-- The fallback of T: the average of the proposals of T without one member. -/
noncomputable def fallback (T : Finset V) (F : V → X → ℝ) : X → ℝ := fun x => avg T fun k => F k x

/-- The lotteries in B that every member of T weakly prefers to the fallback. -/
def target (U : V → X → ℝ) (B : Set (X → ℝ)) (T : Finset V) (F : V → X → ℝ) : Set (X → ℝ) :=
  {L ∈ B | ∀ m ∈ T, eu (fallback T F) (U m) ≤ eu L (U m)}

/-- P can be the proposal of the group T working for the target B. -/
inductive Made (U : V → X → ℝ) : Finset V → Set (X → ℝ) → (X → ℝ) → Prop
  | one (k : V) (B : Set (X → ℝ)) (P : X → ℝ) (hP : P ∈ B) (hbest : ∀ L ∈ B, eu L (U k) ≤ eu P (U k)) :
      Made U {k} B P
  | many (T D : Finset V) (B : Set (X → ℝ)) (F : V → X → ℝ) (P : X → ℝ) (hT : 2 ≤ T.card) (hD : D ⊂ T)
      (hF : ∀ k ∈ T, Made U (T.erase k) B (F k)) (hP : Made U D (target U B T F) P) : Made U T B P

omit [DecidableEq V] [Fintype X] in
lemma fallback_mem {B : Set (X → ℝ)} (hB : Convex ℝ B) {T : Finset V} (hT : T.Nonempty)
    {F : V → X → ℝ} (hF : ∀ k ∈ T, F k ∈ B) : fallback T F ∈ B := by
  have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hT).ne'
  have h := hB.sum_mem (t := T) (w := fun _ => (T.card : ℝ)⁻¹) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn]) hF
  convert h using 1
  funext x
  simp [fallback, avg, mul_sum]

omit [DecidableEq V] in
lemma convex_target (U : V → X → ℝ) {B : Set (X → ℝ)} (hB : Convex ℝ B) (T : Finset V)
    (F : V → X → ℝ) : Convex ℝ (target U B T F) := by
  intro L hL M hM a b ha hb hab
  refine ⟨hB hL.1 hM.1 ha hb hab, fun m hm => ?_⟩
  have e : eu (a • L + b • M) (U m) = a * eu L (U m) + b * eu M (U m) := by
    unfold eu
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (hL.2 m hm) ha
  have h2 := mul_le_mul_of_nonneg_left (hM.2 m hm) hb
  have h3 : eu (fallback T F) (U m) =
      a * eu (fallback T F) (U m) + b * eu (fallback T F) (U m) := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Every proposal lies in its target.** -/
theorem made_mem {U : V → X → ℝ} {T : Finset V} {B : Set (X → ℝ)} {P : X → ℝ} (h : Made U T B P)
    (hB : Convex ℝ B) : P ∈ B := by
  induction h with
  | one k B P hP _ => exact hP
  | many T D B F P _ _ _ _ _ ih => exact (ih (convex_target U hB T F)).1

/-- **Every member of a proposer group gets at least the group's fallback.** -/
theorem made_accepts {U : V → X → ℝ} {T D : Finset V} {B : Set (X → ℝ)} {F : V → X → ℝ} {P : X → ℝ}
    (hB : Convex ℝ B) (hP : Made U D (target U B T F) P) :
    ∀ m ∈ T, eu (fallback T F) (U m) ≤ eu P (U m) :=
  (made_mem hP (convex_target U hB T F)).2

omit [DecidableEq V] in
/-- The smaller target is again compact, convex and nonempty. -/
lemma target_ok (U : V → X → ℝ) {B : Set (X → ℝ)} (hc : IsCompact B) (hB : Convex ℝ B)
    {T : Finset V} (hT : T.Nonempty) {F : V → X → ℝ} (hF : ∀ k ∈ T, F k ∈ B) :
    IsCompact (target U B T F) ∧ Convex ℝ (target U B T F) ∧ (target U B T F).Nonempty := by
  refine ⟨?_, convex_target U hB T F, fallback T F, fallback_mem hB hT hF, fun _ _ => le_rfl⟩
  have e : target U B T F = B ∩ {L | ∀ m ∈ T, eu (fallback T F) (U m) ≤ eu L (U m)} := rfl
  rw [e]
  refine hc.inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le continuous_const
    (by unfold eu; fun_prop)

/-- **Proposals exist**, by induction on the size of the proposer group. -/
theorem made_exists (U : V → X → ℝ) : ∀ (n : ℕ) (T : Finset V), T.card = n → T.Nonempty →
    ∀ B : Set (X → ℝ), IsCompact B → Convex ℝ B → B.Nonempty → ∃ P, Made U T B P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hTn hT B hc hB hne
    rcases Nat.lt_or_ge T.card 2 with h | h
    · obtain ⟨k, rfl⟩ := card_eq_one.1 (by have := card_pos.2 hT; omega : T.card = 1)
      obtain ⟨P, hP, hmax⟩ := hc.exists_isMaxOn hne
        (f := fun L : X → ℝ => eu L (U k)) (by unfold eu; fun_prop)
      exact ⟨P, .one k B P hP fun L hL => hmax hL⟩
    · have hF : ∀ k, ∃ P, k ∈ T → Made U (T.erase k) B P := fun k => by
        by_cases hk : k ∈ T
        · obtain ⟨P, hP⟩ := ih _ (by rw [← hTn]; exact card_erase_lt_of_mem hk) (T.erase k) rfl
            (card_pos.1 (by rw [card_erase_of_mem hk]; omega)) B hc hB hne
          exact ⟨P, fun _ => hP⟩
        · exact ⟨0, fun h => absurd h hk⟩
      choose F hF using hF
      obtain ⟨k, hk⟩ := hT
      obtain ⟨h1, h2, h3⟩ := target_ok U hc hB ⟨k, hk⟩ fun j hj => made_mem (hF j hj) hB
      have hD : ({k} : Finset V) ⊂ T := by
        refine ssubset_of_subset_of_ne (singleton_subset_iff.2 hk) fun e => ?_
        rw [← e, card_singleton] at h
        omega
      obtain ⟨P, hP⟩ := ih 1 (by omega) {k} (card_singleton k) (singleton_nonempty k) _ h1 h2 h3
      exact ⟨P, .many T {k} B F P h hD hF hP⟩

/-- Whichever smaller group is drawn, it has a proposal for the smaller target. -/
theorem made_step (U : V → X → ℝ) {B : Set (X → ℝ)} (hc : IsCompact B) (hB : Convex ℝ B)
    {T D : Finset V} (hT : 2 ≤ T.card) (hD : D ⊂ T) (hne : D.Nonempty) {F : V → X → ℝ}
    (hF : ∀ k ∈ T, Made U (T.erase k) B (F k)) :
    ∃ P, Made U D (target U B T F) P ∧ Made U T B P := by
  obtain ⟨h1, h2, h3⟩ := target_ok U hc hB (card_pos.1 (by omega)) fun j hj => made_mem (hF j hj) hB
  obtain ⟨P, hP⟩ := made_exists U _ D rfl hne _ h1 h2 h3
  exact ⟨P, hP, .many T D B F P hT hD hF hP⟩

/-- **One proposer**: the best lottery that every member of S accepts against the call values t. -/
theorem made_single (U : V → X → ℝ) (S : Finset V) (t : V → ℝ) (k : V) (P : X → ℝ) :
    Made U {k} {L | Acc U S t L} P ↔ BestAcc U S t k P := by
  constructor
  · intro h
    generalize hT : ({k} : Finset V) = T at h
    cases h with
    | one j _ _ hP hb => obtain rfl := singleton_injective hT; exact ⟨hP, hb⟩
    | many _ _ _ _ _ h2 => rw [← hT, card_singleton] at h2; omega
  · exact fun h => .one k _ P h.1 h.2

end NestedProposals
