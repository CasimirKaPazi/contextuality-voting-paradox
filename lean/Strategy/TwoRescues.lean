/-
  Two rescues under instant runoff (*What Decides the Loss: Plurality and Instant Runoff*,
  `notes/strategy/strategic-information/loss-by-method.md`, Section 2a, Proposition 5), in the
  encoding of `OneRescue.lean` (`Event`, `val`, `value`, `supports`).

  Four candidates `L = 0`, `R = 1`, `d = 2`, `b = 3`. The poll expects `b` to be last in the first
  round and last again in the second, whoever goes out first; in the final `L` beats `R` and `d`,
  and `R` beats `d`. The count after the first elimination is then fixed (`winnerAfter`): if `b`
  goes out first, `L` wins; if another candidate goes out first, `b` goes out second and the
  better of the two others in the final wins. The events with weight are the ties of two
  candidates for last place in the first round (`first4`, weights `e x y`), whose winners either
  way are read off `winnerAfter`, and later events in which `b` is no longer present (`Later`),
  with winners among the candidates present; a later event with `b` present would need `b` to
  have passed a tie before, and has no weight.

  * `winnerAfter_ne_b`, `winnerAfter_vals`: whoever goes out first, `b` does not win; only when
    `L` goes out first does the winner change, to `R`.
  * `value_indep_b` (first statement): no ballot's value depends on the utility of `b`.
  * `gain_L_over_b` (second statement): for a strict ballot with `L` first and `b` second, the
    ballot with the two exchanged loses exactly `(2 e_bL + e_LR + e_Ld) (u_L - u_R)`, whatever the
    later events.
  * `b_first_not_best`: a voter who prefers `L` to `R`, with `e_bL > 0`, does not have a best
    ballot with `b` first and `L` second.

  `LossByMethod.irv_four_L` is the sign of the gain once its formula is given; here the formula is
  derived from the events. Not here: that the weights are those of instant runoff with an
  electorate and a model of errors.
-/

module

public import Strategy.OneRescue

@[expose] public section

open Finset Classical OneRescue

namespace TwoRescues

/-- The winner when `x` goes out first and the count then goes as the poll expects. -/
def winnerAfter (x : Fin 4) : Fin 4 := if x = 3 then 0 else if x = 0 then 1 else 0

theorem winnerAfter_ne_b (x : Fin 4) : winnerAfter x ≠ 3 := by
  fin_cases x <;> decide

theorem winnerAfter_vals : winnerAfter 3 = 0 ∧ winnerAfter 0 = 1 ∧ winnerAfter 1 = 0 ∧
    winnerAfter 2 = 0 := by decide

/-- The pairs of candidates. -/
def pairs : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The ties for last place in the first round: if `x` stays, `y` goes out first, and conversely. -/
def first4 (e : Fin 4 → Fin 4 → ℝ) (i : Fin 6) : Event (Fin 4) :=
  ⟨univ, (pairs i).1, (pairs i).2, winnerAfter (pairs i).2, winnerAfter (pairs i).1,
    e (pairs i).1 (pairs i).2⟩

/-- Later events: `b` is no longer present, and the winners are among those present. -/
structure Later {κ : Type*} (lt : κ → Event (Fin 4)) : Prop where
  nb : ∀ k, 3 ∉ (lt k).S
  ox : ∀ k, (lt k).ox ∈ (lt k).S
  oy : ∀ k, (lt k).oy ∈ (lt k).S

/-- All events. -/
def ev4 {κ : Type*} (e : Fin 4 → Fin 4 → ℝ) (lt : κ → Event (Fin 4)) : Fin 6 ⊕ κ → Event (Fin 4) :=
  Sum.elim (first4 e) lt

/-- **Proposition 5, first statement.** No ballot's value depends on the utility of `b`. -/
theorem value_indep_b {κ : Type*} [Fintype κ] (e : Fin 4 → Fin 4 → ℝ) {lt : κ → Event (Fin 4)}
    (hl : Later lt) {u u' : Fin 4 → ℝ} (hu : ∀ c, c ≠ 3 → u c = u' c) (r : Fin 4 → ℕ) :
    value (ev4 e lt) u r = value (ev4 e lt) u' r := by
  unfold value
  refine sum_congr rfl fun i _ => ?_
  rcases i with i | k
  · simp only [ev4, Sum.elim_inl, OneRescue.val, first4]
    rw [hu _ (winnerAfter_ne_b _), hu _ (winnerAfter_ne_b _)]
  · simp only [ev4, Sum.elim_inr, OneRescue.val]
    rw [hu _ (ne_of_mem_of_not_mem (hl.ox k) (hl.nb k)),
      hu _ (ne_of_mem_of_not_mem (hl.oy k) (hl.nb k))]

/-- The ballot with `L` and `b` exchanged. -/
def swapLb (r : Fin 4 → ℕ) : Fin 4 → ℕ := fun c => if c = 0 then r 3 else if c = 3 then r 0 else r c

/-- Where `b` is absent, a ballot with `L` first and `b` second supports what the exchanged one
supports. -/
lemma supports_swap_absent {r : Fin 4 → ℕ} (hr : Function.Injective r) (h0 : r 0 = 0)
    (h3 : r 3 = 1) {S : Finset (Fin 4)} (hS : 3 ∉ S) (c : Fin 4) :
    supports r S c ↔ supports (swapLb r) S c := by
  have big : ∀ z, z ≠ 0 → z ≠ 3 → 2 ≤ r z := by
    intro z hz0 hz3
    have a : r z ≠ 0 := fun e => hz0 (hr (e.trans h0.symm))
    have b : r z ≠ 1 := fun e => hz3 (hr (e.trans h3.symm))
    omega
  have hle : ∀ z w, z ≠ 3 → w ≠ 3 → (r z ≤ r w ↔ swapLb r z ≤ swapLb r w) := by
    intro z w hz hw
    by_cases z0 : z = 0 <;> by_cases w0 : w = 0
    · subst z0; subst w0; simp
    · subst z0; have := big w w0 hw; simp [swapLb, w0, hw, h0, h3]; omega
    · subst w0; have := big z z0 hz; simp [swapLb, z0, hz, h0, h3]; omega
    · simp [swapLb, z0, w0, hz, hw]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun z hz => (hle c z (ne_of_mem_of_not_mem hc hS)
      (ne_of_mem_of_not_mem hz hS)).mp (h z hz)⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun z hz => (hle c z (ne_of_mem_of_not_mem hc hS)
      (ne_of_mem_of_not_mem hz hS)).mpr (h z hz)⟩

lemma supports_univ_iff {r : Fin 4 → ℕ} (hr : Function.Injective r) {t : Fin 4} (ht : r t = 0)
    (c : Fin 4) : supports r univ c ↔ c = t := by
  constructor
  · rintro ⟨-, h⟩
    have := h t (mem_univ t)
    exact hr (by omega)
  · rintro rfl
    exact ⟨mem_univ _, fun z _ => by omega⟩

lemma swapLb_injective {r : Fin 4 → ℕ} (hr : Function.Injective r) :
    Function.Injective (swapLb r) := by
  intro c c' h
  unfold swapLb at h
  by_cases c0 : c = 0 <;> by_cases c3 : c = 3 <;> by_cases d0 : c' = 0 <;> by_cases d3 : c' = 3 <;>
    simp only [c0, c3, d0, d3, ite_true, ite_false] at h <;> subst_vars <;>
    first | rfl | (exact absurd (hr h) (by decide)) | (exact absurd (hr h) ‹_›) |
      (exact absurd (hr h).symm ‹_›) | exact hr h

/-- **Proposition 5, second statement.** For a strict ballot with `L` first and `b` second, the
ballot with `b` first and `L` second has a value lower by `(2 e_bL + e_LR + e_Ld) (u_L - u_R)`. -/
theorem gain_L_over_b {κ : Type*} [Fintype κ] (e : Fin 4 → Fin 4 → ℝ) {lt : κ → Event (Fin 4)}
    (hl : Later lt) (u : Fin 4 → ℝ) {r : Fin 4 → ℕ} (hr : Function.Injective r) (h0 : r 0 = 0)
    (h3 : r 3 = 1) :
    value (ev4 e lt) u r - value (ev4 e lt) u (swapLb r)
      = (2 * e 0 3 + e 0 1 + e 0 2) * (u 0 - u 1) := by
  have hs : ∀ c, supports r univ c ↔ c = 0 := supports_univ_iff hr h0
  have hs' : ∀ c, supports (swapLb r) univ c ↔ c = 3 :=
    supports_univ_iff (swapLb_injective hr) (by simp [swapLb, h0])
  have hlater : ∀ k, OneRescue.val u r (lt k) = OneRescue.val u (swapLb r) (lt k) := by
    intro k
    simp only [OneRescue.val, supports_swap_absent hr h0 h3 (hl.nb k)]
  unfold value
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ev4, Sum.elim_inl, Sum.elim_inr, hlater, add_sub_add_right_eq_sub]
  simp only [Fin.sum_univ_six, OneRescue.val, first4, pairs, hs, hs', winnerAfter]
  simp
  ring

/-- **Voters who prefer `L` to `R` do not put `b` first and `L` second.** If the tie of `b` and `L`
has weight and the others are not negative, a ballot with `b` first and `L` second is not best. -/
theorem b_first_not_best {κ : Type*} [Fintype κ] {e : Fin 4 → Fin 4 → ℝ} {lt : κ → Event (Fin 4)}
    (hl : Later lt) {u : Fin 4 → ℝ} (huLR : u 1 < u 0) (he : 0 < e 0 3) (he1 : 0 ≤ e 0 1)
    (he2 : 0 ≤ e 0 2) {r' : Fin 4 → ℕ} (hr' : Function.Injective r') (h3 : r' 3 = 0)
    (h0 : r' 0 = 1) :
    value (ev4 e lt) u r' < value (ev4 e lt) u (swapLb r') := by
  have hr : Function.Injective (swapLb r') := swapLb_injective hr'
  have hss : swapLb (swapLb r') = r' := by
    funext c; by_cases c0 : c = 0 <;> by_cases c3 : c = 3 <;> simp [swapLb, c0, c3]
  have g := gain_L_over_b e hl u hr (by simp [swapLb, h3]) (by simp [swapLb, h0])
  rw [hss] at g
  have := LossByMethod.irv_four_L he he1 he2 huLR
  linarith

end TwoRescues
