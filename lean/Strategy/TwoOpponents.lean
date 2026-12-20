/-
  Two opponents who answer each other: *Loops inside a System* (`notes/loops/loops-in-systems.md`,
  Section 10b), Propositions 4 to 6. The strategist chooses a row in `A`, the opponents an action
  each, in `C₁` and `C₂`, and read the lottery over the rows.

  * `Answer`: neither opponent gains by changing alone, ties included. `Right2`: there is an answer,
    and at every answer every row of the support gives the strategist its best outcome.
  * `AnswerL`, `RightL`: the same for a list of rows, when each opponent compares two pairs of actions
    by the first row of the list in which the outcomes differ.
  * `falling`: weights on a list that fall fast enough decide finitely many comparisons as the
    list does. `prop4b`: **Proposition 4 (b)**. If the list is right, some lottery whose support is
    the list is right, for all utilities without ties.
  * `prop5`: **Proposition 5**. In the form with the rows cbab and bccb the lottery with the weight
    p on the first row is right exactly between the two bounds. `prop5_rows`, `prop5_lists`: neither
    row and no list is right. `prop5_one`: against one opponent who chooses both actions the first
    row is right, and so is every weight p > 0 below the upper bound.
  * `prop6`: **Proposition 6**. In the form with the rows abac and aaca the first row is right
    against two opponents with different aims, and no lottery is right against either alone.
-/
module

public import Mathlib
public import Strategy.LotteryLists

@[expose] public section

open Finset

namespace TwoOpponents

open LotteryLists (IsLottery Right mean)

section General

variable {A C₁ C₂ X : Type*}

/-- The mean utility of a pair of actions. -/
def mean2 [Fintype A] (g : A → C₁ → C₂ → X) (v : X → ℝ) (β : A → ℝ) (c₁ : C₁) (c₂ : C₂) : ℝ :=
  ∑ b, β b * v (g b c₁ c₂)

/-- Neither opponent gains by changing alone. -/
def Answer [Fintype A] (g : A → C₁ → C₂ → X) (v₁ v₂ : X → ℝ) (β : A → ℝ) (c₁ : C₁) (c₂ : C₂) :
    Prop :=
  (∀ d, mean2 g v₁ β d c₂ ≤ mean2 g v₁ β c₁ c₂) ∧ ∀ d, mean2 g v₂ β c₁ d ≤ mean2 g v₂ β c₁ c₂

/-- There is an answer, and at every answer every row of the support is best. -/
def Right2 [Fintype A] (g : A → C₁ → C₂ → X) (u v₁ v₂ : X → ℝ) (β : A → ℝ) : Prop :=
  (∃ c₁ c₂, Answer g v₁ v₂ β c₁ c₂) ∧ ∀ c₁ c₂, Answer g v₁ v₂ β c₁ c₂ →
    ∀ b, 0 < β b → ∀ x, u (g x c₁ c₂) ≤ u (g b c₁ c₂)

/-- The first entry of the list at which `d` is not zero is positive. -/
def LexPos (d : A → ℝ) : List A → Prop
  | [] => False
  | b :: L => 0 < d b ∨ d b = 0 ∧ LexPos d L

/-- What an opponent gains along the rows by going from `g b c₁ c₂` to `g b d₁ d₂`. -/
def gain (g : A → C₁ → C₂ → X) (v : X → ℝ) (c₁ : C₁) (c₂ : C₂) (d₁ : C₁) (d₂ : C₂) (b : A) : ℝ :=
  v (g b d₁ d₂) - v (g b c₁ c₂)

/-- Neither opponent gains by changing alone, compared along the list. -/
def AnswerL (g : A → C₁ → C₂ → X) (v₁ v₂ : X → ℝ) (L : List A) (c₁ : C₁) (c₂ : C₂) : Prop :=
  (∀ d, ¬LexPos (gain g v₁ c₁ c₂ d c₂) L) ∧ ∀ d, ¬LexPos (gain g v₂ c₁ c₂ c₁ d) L

/-- The list is right. -/
def RightL (g : A → C₁ → C₂ → X) (u v₁ v₂ : X → ℝ) (L : List A) : Prop :=
  (∃ c₁ c₂, AnswerL g v₁ v₂ L c₁ c₂) ∧ ∀ c₁ c₂, AnswerL g v₁ v₂ L c₁ c₂ →
    ∀ b ∈ L, ∀ x, u (g x c₁ c₂) ≤ u (g b c₁ c₂)

/-- Where the list sees no gain, it sees a loss or no difference. -/
lemma lexPos_or (d : A → ℝ) (L : List A) :
    LexPos d L ∨ LexPos (fun b => -d b) L ∨ ∀ b ∈ L, d b = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rcases lt_trichotomy (d b) 0 with h | h | h
    · exact Or.inr (Or.inl (Or.inl (by simpa using h)))
    · rcases ih with ih | ih | ih
      · exact Or.inl (Or.inr ⟨h, ih⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨by simpa using h, ih⟩))
      · exact Or.inr (Or.inr (by simpa [h] using ih))
    · exact Or.inl (Or.inl h)

/-- Weights that fall fast enough decide finitely many comparisons as the list does. -/
theorem falling [Fintype A] {ι : Type*} [Finite ι] (d : ι → A → ℝ) (L : List A)
    (hL : L.Nodup) :
    ∃ W : A → ℝ, (∀ a, 0 ≤ W a) ∧ (∀ a, 0 < W a ↔ a ∈ L) ∧
      ∀ i, LexPos (d i) L → 0 < ∑ a, W a * d i a := by
  classical
  induction L with
  | nil => exact ⟨fun _ => 0, by simp, by simp, fun i h => h.elim⟩
  | cons b L ih =>
    obtain ⟨hb, hL'⟩ := List.nodup_cons.1 hL
    obtain ⟨W, h0, hs, hp⟩ := ih hL'
    obtain ⟨M, hM⟩ := Finite.bddAbove_range fun i => -(∑ a, W a * d i a) / d i b
    have hWb : W b = 0 := le_antisymm (not_lt.1 fun h => hb ((hs b).1 h)) (h0 b)
    have hsum : ∀ i, ∑ a, (W a + if a = b then |M| + 1 else 0) * d i a =
        ∑ a, W a * d i a + (|M| + 1) * d i b := fun i => by
      simp only [add_mul, sum_add_distrib]
      congr 1
      rw [sum_eq_single b (fun a _ ha => by simp [ha]) (by simp)]
      simp only [↓reduceIte]
      ring
    have hM0 : 0 < |M| + 1 := by positivity
    refine ⟨fun a => W a + if a = b then |M| + 1 else 0, fun a => ?_, fun a => ?_, fun i h => ?_⟩
    · have := h0 a
      dsimp only
      split_ifs <;> linarith
    · by_cases h : a = b
      · subst h; simp [hWb, hM0]
      · simp [h, hs a]
    · rw [hsum i]
      rcases h with h | ⟨h, h'⟩
      · have h1 : -(∑ a, W a * d i a) / d i b ≤ M := hM ⟨i, rfl⟩
        rw [div_le_iff₀ h] at h1
        nlinarith [le_abs_self M]
      · rw [h]; simpa using hp i h'

/-- **Proposition 4 (b).** -/
theorem prop4b [Fintype A] [Finite C₁] [Finite C₂] {g : A → C₁ → C₂ → X} {u v₁ v₂ : X → ℝ}
    {L : List A} (hL : L.Nodup) (hne : L ≠ []) (h : RightL g u v₁ v₂ L) :
    ∃ β : A → ℝ, IsLottery β ∧ (∀ a, 0 < β a ↔ a ∈ L) ∧ Right2 g u v₁ v₂ β := by
  let V : Bool → X → ℝ := fun i => if i then v₁ else v₂
  obtain ⟨W, h0, hs, hp⟩ := falling
    (fun (i : Bool × (C₁ × C₂) × (C₁ × C₂)) => gain g (V i.1) i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2) L hL
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil L hne
  have hS : 0 < ∑ a, W a := sum_pos' (fun a _ => h0 a) ⟨b, mem_univ _, (hs b).2 hb⟩
  have hkey : ∀ (i : Bool) (c₁ : C₁) (c₂ : C₂) (d₁ : C₁) (d₂ : C₂),
      mean2 g (V i) (fun a => W a / ∑ a, W a) d₁ d₂ ≤ mean2 g (V i) (fun a => W a / ∑ a, W a) c₁ c₂ ↔
        ¬LexPos (gain g (V i) c₁ c₂ d₁ d₂) L := by
    intro i c₁ c₂ d₁ d₂
    have e : mean2 g (V i) (fun a => W a / ∑ a, W a) d₁ d₂ -
        mean2 g (V i) (fun a => W a / ∑ a, W a) c₁ c₂ =
          (∑ a, W a * gain g (V i) c₁ c₂ d₁ d₂ a) / ∑ a, W a := by
      unfold mean2 gain
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun a _ => by ring
    rw [← sub_nonpos, e]
    constructor
    · intro h1 h2
      exact absurd (div_pos (hp (i, (c₁, c₂), (d₁, d₂)) h2) hS) (not_lt.2 h1)
    · intro h1
      refine div_nonpos_of_nonpos_of_nonneg ?_ hS.le
      rcases lexPos_or (gain g (V i) c₁ c₂ d₁ d₂) L with h2 | h2 | h2
      · exact absurd h2 h1
      · have h3 : (fun b => -gain g (V i) c₁ c₂ d₁ d₂ b) = gain g (V i) d₁ d₂ c₁ c₂ := by
          funext b; unfold gain; ring
        have h4 := hp (i, (d₁, d₂), (c₁, c₂)) (h3 ▸ h2)
        simp only [← h3, mul_neg, sum_neg_distrib] at h4
        linarith
      · refine (sum_eq_zero fun a _ => ?_).le
        by_cases ha : a ∈ L
        · rw [h2 a ha, mul_zero]
        · rw [le_antisymm (not_lt.1 fun h => ha ((hs a).1 h)) (h0 a), zero_mul]
  have hans : ∀ c₁ c₂, Answer g v₁ v₂ (fun a => W a / ∑ a, W a) c₁ c₂ ↔ AnswerL g v₁ v₂ L c₁ c₂ :=
    fun c₁ c₂ => and_congr (forall_congr' fun d => hkey true c₁ c₂ d c₂)
      (forall_congr' fun d => hkey false c₁ c₂ c₁ d)
  have hsup : ∀ a, 0 < W a / ∑ a, W a ↔ a ∈ L := fun a => by
    rw [div_pos_iff_of_pos_right hS, hs]
  refine ⟨fun a => W a / ∑ a, W a, ⟨fun a => div_nonneg (h0 a) hS.le, ?_⟩, hsup, ?_, ?_⟩
  · rw [← sum_div, div_self hS.ne']
  · obtain ⟨c₁, c₂, hc⟩ := h.1
    exact ⟨c₁, c₂, (hans c₁ c₂).2 hc⟩
  · intro c₁ c₂ hc a ha x
    exact h.2 c₁ c₂ ((hans c₁ c₂).1 hc) a ((hsup a).1 ha) x

end General

/-! ### Proposition 5 -/

/-- The outcomes are a = 0, b = 1, c = 2; the rows are cbab and bccb over Ll, Lr, Rl, Rr. -/
def g5 : Fin 2 → Fin 2 → Fin 2 → Fin 3 := ![![![2, 1], ![0, 1]], ![![1, 2], ![2, 1]]]

section Five

variable {u v : Fin 3 → ℝ} {p : ℝ}

lemma m5 (v : Fin 3 → ℝ) (p : ℝ) : mean2 g5 v ![p, 1 - p] 0 0 = p * v 2 + (1 - p) * v 1 ∧
    mean2 g5 v ![p, 1 - p] 0 1 = p * v 1 + (1 - p) * v 2 ∧
    mean2 g5 v ![p, 1 - p] 1 0 = p * v 0 + (1 - p) * v 2 ∧
    mean2 g5 v ![p, 1 - p] 1 1 = v 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp [mean2, g5, Fin.sum_univ_two]
  ring

/-- **Proposition 5.** -/
theorem prop5 (hu1 : u 1 < u 2) (hu2 : u 2 < u 0) (hv1 : v 2 < v 1) (hv2 : v 1 < v 0)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Right2 g5 u v v ![p, 1 - p] ↔
      (v 1 - v 2) / (v 0 + v 1 - 2 * v 2) < p ∧ p < (v 1 - v 2) / (v 0 - v 2) := by
  obtain ⟨m00, m01, m10, m11⟩ := m5 v p
  rw [div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
  constructor
  · rintro ⟨-, h⟩
    constructor
    · by_contra hlo
      rw [not_lt] at hlo
      have hp : p ≤ 1 / 2 := by nlinarith
      have := h 0 0 ⟨by simp only [Fin.forall_fin_two, m00, m10]; constructor <;> nlinarith,
        by simp only [Fin.forall_fin_two, m00, m01]; constructor <;> nlinarith⟩ 1
        (by simp; linarith) 0
      simp [g5] at this
      linarith
    · by_contra hhi
      rw [not_lt] at hhi
      rcases h1.eq_or_lt with hp | hp
      · subst hp
        have := h 0 1 ⟨by simp only [Fin.forall_fin_two, m01, m11]; constructor <;> linarith,
          by simp only [Fin.forall_fin_two, m00, m01]; constructor <;> linarith⟩ 0 (by simp) 1
        simp [g5] at this
        linarith
      · have := h 1 0 ⟨by simp only [Fin.forall_fin_two, m00, m10]; constructor <;> nlinarith,
          by simp only [Fin.forall_fin_two, m10, m11]; constructor <;> nlinarith⟩ 1
          (by simp; linarith) 0
        simp [g5] at this
        linarith
  · rintro ⟨lo, hi⟩
    have hp : p < 1 := by nlinarith
    have hp0 : 0 < p := by nlinarith
    refine ⟨⟨1, 1, by simp only [Fin.forall_fin_two, m01, m11]; constructor <;> nlinarith,
      by simp only [Fin.forall_fin_two, m10, m11]; constructor <;> nlinarith⟩, ?_⟩
    intro c₁ c₂ hc b _ x
    have : c₁ = 1 ∧ c₂ = 1 := by
      obtain ⟨a1, a2⟩ := hc
      fin_cases c₁ <;> fin_cases c₂
      · have := a1 1; simp only [Fin.zero_eta, m00, m10] at this; nlinarith
      · have := a1 1
        simp only [Fin.zero_eta, Fin.mk_one, m01, m11] at this; nlinarith
      · have := a2 1
        simp only [Fin.zero_eta, Fin.mk_one, m10, m11] at this; nlinarith
      · exact ⟨rfl, rfl⟩
    rw [this.1, this.2]
    fin_cases b <;> fin_cases x <;> simp [g5]

/-- Neither row is right. -/
theorem prop5_rows (hu1 : u 1 < u 2) (hu2 : u 2 < u 0) (hv1 : v 2 < v 1) (hv2 : v 1 < v 0) :
    ¬Right2 g5 u v v ![1, 0] ∧ ¬Right2 g5 u v v ![0, 1] := by
  constructor
  · have h := prop5 (p := 1) hu1 hu2 hv1 hv2 zero_le_one le_rfl
    rw [sub_self] at h
    rw [h, lt_div_iff₀ (by linarith)]
    rintro ⟨-, h⟩
    linarith
  · have h := prop5 (p := 0) hu1 hu2 hv1 hv2 le_rfl zero_le_one
    rw [sub_zero] at h
    rw [h, div_lt_iff₀ (by linarith)]
    rintro ⟨h, -⟩
    linarith

/-- No list is right. -/
theorem prop5_lists (hu1 : u 1 < u 2) (hu2 : u 2 < u 0) (hv1 : v 2 < v 1) (hv2 : v 1 < v 0)
    {L : List (Fin 2)} (hL : L.Nodup) (hne : L ≠ []) : ¬RightL g5 u v v L := by
  intro h
  have hcases : L = [0] ∨ L = [1] ∨ L = [0, 1] ∨ L = [1, 0] := by
    match L, hL, hne with
    | [a], _, _ => fin_cases a <;> simp
    | [a, b], h, _ => fin_cases a <;> fin_cases b <;> simp at h ⊢
    | a :: b :: c :: L, h, _ =>
      exfalso
      have := h.length_le_card
      simp at this
  rcases hcases with rfl | rfl | rfl | rfl
  · have := h.2 0 1 (by
      simp [AnswerL, Fin.forall_fin_two, LexPos, gain, g5]; linarith) 0 (by simp) 1
    simp [g5] at this; linarith
  · have := h.2 0 0 (by
      simp [AnswerL, Fin.forall_fin_two, LexPos, gain, g5]; linarith) 1 (by simp) 0
    simp [g5] at this; linarith
  · have := h.2 1 0 (by
      simp only [AnswerL, Fin.forall_fin_two, LexPos, gain, g5]
      simp
      refine ⟨⟨by linarith, fun h => by linarith⟩, by linarith, fun h => by linarith⟩) 1 (by simp) 0
    simp [g5] at this; linarith
  · have := h.2 0 0 (by
      simp only [AnswerL, Fin.forall_fin_two, LexPos, gain, g5]
      simp
      refine ⟨⟨by linarith, fun h => by linarith⟩, by linarith, fun h => by linarith⟩) 1 (by simp) 0
    simp [g5] at this; linarith

/-- The form as one opponent sees it who chooses both actions. -/
def both (g : Fin 2 → Fin 2 → Fin 2 → Fin 3) : Fin 2 → Fin 2 × Fin 2 → Fin 3 :=
  fun b c => g b c.1 c.2

lemma mean_both (g : Fin 2 → Fin 2 → Fin 2 → Fin 3) (v : Fin 3 → ℝ) (β : Fin 2 → ℝ)
    (c : Fin 2 × Fin 2) : mean (both g) v β c = mean2 g v β c.1 c.2 := rfl

/-- Against one opponent the first row is right, and so is every weight p > 0 below the upper
    bound. -/
theorem prop5_one (hu2 : u 2 < u 0) (hv1 : v 2 < v 1) (hv2 : v 1 < v 0)
    (h0 : 0 < p) (hp : p = 1 ∨ p < (v 1 - v 2) / (v 0 - v 2)) :
    Right (both g5) u v ![p, 1 - p] := by
  obtain ⟨m00, m01, m10, m11⟩ := m5 v p
  rintro ⟨c₁, c₂⟩ hc b hb x
  simp only [mean_both, Prod.forall, Fin.forall_fin_two, m00, m01, m10, m11] at hc
  rcases hp with rfl | hp
  · have hb0 : b = 0 := by
      fin_cases b
      · rfl
      · simp at hb
    subst hb0
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, m00, m01, m10, m11] at hc
    · linarith [hc.2.1]
    · linarith [hc.2.1]
    · fin_cases x <;> simp [both, g5]; exact hu2.le
    · linarith [hc.2.1]
  · rw [lt_div_iff₀ (by linarith)] at hp
    have hp1 : p < 1 := by nlinarith
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, m00, m01, m10, m11] at hc
    · nlinarith [hc.2.2]
    · nlinarith [hc.2.2]
    · nlinarith [hc.2.2]
    · fin_cases b <;> fin_cases x <;> simp [both, g5]

end Five

/-! ### Proposition 6 -/

/-- The rows abac and aaca over Ll, Lr, Rl, Rr. -/
def g6 : Fin 2 → Fin 2 → Fin 2 → Fin 3 := ![![![0, 1], ![0, 2]], ![![0, 0], ![2, 0]]]

lemma m6 (v : Fin 3 → ℝ) (β : Fin 2 → ℝ) : mean2 g6 v β 0 0 = β 0 * v 0 + β 1 * v 0 ∧
    mean2 g6 v β 0 1 = β 0 * v 1 + β 1 * v 0 ∧ mean2 g6 v β 1 0 = β 0 * v 0 + β 1 * v 2 ∧
    mean2 g6 v β 1 1 = β 0 * v 2 + β 1 * v 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mean2, g6, Fin.sum_univ_two]

/-- Where Ll is not best for one opponent alone, no lottery is right against it, if it likes b or c
    better than a under the first row. -/
lemma six_alone {u v : Fin 3 → ℝ} (hu1 : u 1 < u 2) (hu2 : u 2 < u 0) (hv : v 0 < v 2)
    {β : Fin 2 → ℝ} (hβ : IsLottery β) : ¬Right (both g6) u v β := by
  intro h
  obtain ⟨m00, m01, m10, m11⟩ := m6 v β
  have b0 := hβ.1 0
  have b1 := hβ.1 1
  have bs := hβ.2
  rw [Fin.sum_univ_two] at bs
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := Finite.exists_max (mean (both g6) v β)
  have hr := h (c₁, c₂) hc
  simp only [mean_both, Prod.forall, Fin.forall_fin_two, m00, m01, m10, m11] at hc
  have r0 := hr 0
  have r1 := hr 1
  rcases b0.eq_or_lt with e0 | p0
  · have e1 : β 1 = 1 := by linarith
    rw [← e0, e1] at hc
    have r := r1 (by rw [e1]; norm_num) 0
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, m00, m01, m10, m11, ← e0, e1] at hc <;>
      simp [both, g6] at r <;> linarith [hc.2.1]
  · rcases b1.eq_or_lt with e1 | p1
    · have e0 : β 0 = 1 := by linarith
      rw [← e1, e0] at hc
      have r := r0 p0 1
      fin_cases c₁ <;> fin_cases c₂ <;>
        simp only [Fin.zero_eta, Fin.mk_one, m00, m01, m10, m11, ← e1, e0] at hc <;>
        simp [both, g6] at r <;> linarith [hc.2.2]
    · have q0 := r0 p0 1
      have q1 := r1 p1 0
      fin_cases c₁ <;> fin_cases c₂ <;>
        simp only [Fin.zero_eta, Fin.mk_one, m00, m01, m10, m11] at hc <;>
        simp [both, g6] at q0 q1 <;> first | linarith | nlinarith [hc.2.1, hc.2.2]

/-- **Proposition 6.** The strategist has the order a, c, b, the first opponent b, c, a and the second
    c, a, b. -/
theorem prop6 {u v₁ v₂ : Fin 3 → ℝ} (hu1 : u 1 < u 2) (hu2 : u 2 < u 0) (h11 : v₁ 2 < v₁ 1)
    (h12 : v₁ 0 < v₁ 2) (h21 : v₂ 0 < v₂ 2) (h22 : v₂ 1 < v₂ 0) :
    Right2 g6 u v₁ v₂ ![1, 0] ∧
      ∀ β, IsLottery β → ¬Right (both g6) u v₁ β ∧ ¬Right (both g6) u v₂ β := by
  refine ⟨?_, fun β hβ => ⟨six_alone hu1 hu2 h12 hβ, six_alone hu1 hu2 h21 hβ⟩⟩
  obtain ⟨a00, a01, a10, a11⟩ := m6 v₁ ![1, 0]
  obtain ⟨b00, b01, b10, b11⟩ := m6 v₂ ![1, 0]
  simp at a00 a01 a10 a11 b00 b01 b10 b11
  refine ⟨⟨0, 0, by simp [Fin.forall_fin_two, a00, a10],
    by simp [Fin.forall_fin_two, b00, b01, h22.le]⟩, ?_⟩
  rintro c₁ c₂ ⟨a1, a2⟩ b hb x
  have hb0 : b = 0 := by
    fin_cases b
    · rfl
    · simp at hb
  subst hb0
  fin_cases c₁ <;> fin_cases c₂
  · fin_cases x <;> simp [g6]
  · have := a2 0; simp [b00, b01] at this; linarith
  · have := a2 1; simp [b10, b11] at this; linarith
  · have := a1 0; simp [a01, a11] at this; linarith

end TwoOpponents
