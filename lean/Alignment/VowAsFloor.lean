module

public import Mathlib

@[expose] public section

/-!
# The vow as a floor

The statements of *The Vow as a Floor* (`notes/alignment/the-vow-as-a-floor.md`). A state of belief
is a lottery `p` over finitely many answers; evidence is a positive likelihood `l i` for every
answer, and `upd p l` is the state after it.

* `reach_iff` (Proposition 1): one state can be reached from another by evidence exactly when both
  hold the same answers possible.
* `kept_iff` (Proposition 1): a commitment, as a set of states, is kept under all evidence exactly
  when it depends only on which answers are possible.
* `alike_card` (Proposition 2): if it also treats all answers alike, it depends only on how many are.
* `open_iff` (Proposition 3): every answer can still become as likely as one wants exactly when
  none is ruled out.
* `room_costs` (Proposition 4): what a weight `e` for other answers costs at most.
* `learning_gains` (Proposition 5, Savage and Good): deciding after evidence is worth at least as much.
  `gain_le`, `gain_pos_iff`: what the full answer would add is at most the weight of the answers
  under which the present act is not best times the stakes, and positive exactly when there are any.
* `right_closed_form`, `open_better_iff` (Proposition 6): with repairs at rate `r` and failures at rate `f`,
  staying open is better at every later stage exactly when `r (1 - p) > f p`.
-/

namespace VowAsFloor

open Finset

variable {I : Type*} [Fintype I]

/-- A lottery over the answers. -/
def IsLottery (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The state after evidence with likelihoods `l`. -/
noncomputable def upd (p l : I → ℝ) (i : I) : ℝ := p i * l i / ∑ j, p j * l j

/-- The same answers are possible. -/
def SamePossible (p q : I → ℝ) : Prop := ∀ i, 0 < p i ↔ 0 < q i

lemma total_pos {p l : I → ℝ} (hp : IsLottery p) (hl : ∀ i, 0 < l i) : 0 < ∑ j, p j * l j := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < p i := by
    by_contra h
    push Not at h
    have := sum_nonpos h
    rw [hp.2] at this; linarith
  exact sum_pos' (fun j _ => mul_nonneg (hp.1 j) (hl j).le) ⟨i, mem_univ i, mul_pos hi (hl i)⟩

theorem upd_lottery {p l : I → ℝ} (hp : IsLottery p) (hl : ∀ i, 0 < l i) : IsLottery (upd p l) := by
  have h := total_pos hp hl
  refine ⟨fun i => div_nonneg (mul_nonneg (hp.1 i) (hl i).le) h.le, ?_⟩
  unfold upd
  rw [← sum_div, div_self h.ne']

theorem upd_same {p l : I → ℝ} (hp : IsLottery p) (hl : ∀ i, 0 < l i) : SamePossible p (upd p l) := by
  intro i
  unfold upd
  rw [div_pos_iff_of_pos_right (total_pos hp hl), mul_pos_iff_of_pos_right (hl i)]

/-- **Proposition 1.** Evidence leads from `p` to `q` exactly when the same answers are possible. -/
theorem reach_iff {p q : I → ℝ} (hp : IsLottery p) (hq : IsLottery q) :
    (∃ l : I → ℝ, (∀ i, 0 < l i) ∧ upd p l = q) ↔ SamePossible p q := by
  classical
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact upd_same hp hl
  · intro h
    let l : I → ℝ := fun i => if 0 < p i then q i / p i else 1
    have hm : ∀ i, p i * l i = q i := fun i => by
      by_cases hi : 0 < p i
      · simp only [l, hi, ite_true]; field_simp
      · have h1 : p i = 0 := le_antisymm (not_lt.1 hi) (hp.1 i)
        have h2 : q i = 0 := le_antisymm (not_lt.1 fun c => hi ((h i).2 c)) (hq.1 i)
        rw [h1, h2, zero_mul]
    refine ⟨l, fun i => ?_, ?_⟩
    · by_cases hi : 0 < p i
      · simp only [l, hi, ite_true]; exact div_pos ((h i).1 hi) hi
      · simp only [l, hi, ite_false]; exact one_pos
    · funext i
      unfold upd
      simp_rw [hm]
      rw [hq.2, div_one]

/-- A commitment `K` is kept if no evidence leads out of it. -/
def Kept (K : Set (I → ℝ)) : Prop :=
  ∀ p ∈ K, IsLottery p → ∀ l : I → ℝ, (∀ i, 0 < l i) → upd p l ∈ K

/-- **Proposition 1.** A commitment is kept under all evidence exactly when it only says which
answers may be possible together. -/
theorem kept_iff (K : Set (I → ℝ)) :
    Kept K ↔ ∀ p q, IsLottery p → IsLottery q → SamePossible p q → p ∈ K → q ∈ K := by
  constructor
  · intro h p q hp hq hs hpK
    obtain ⟨l, hl, rfl⟩ := (reach_iff hp hq).2 hs
    exact h p hpK hp l hl
  · intro h p hpK hp l hl
    exact h p _ hp (upd_lottery hp hl) (upd_same hp hl) hpK

/-- The answers held possible. -/
noncomputable def possible (p : I → ℝ) : Finset I := by
  classical exact univ.filter fun i => 0 < p i

/-- **Proposition 2.** If a kept commitment treats all answers alike, it depends only on how many
answers are possible. -/
theorem alike_card (K : Set (I → ℝ)) (hK : Kept K)
    (ha : ∀ p ∈ K, ∀ s : Equiv.Perm I, p ∘ s ∈ K) {p q : I → ℝ} (hp : IsLottery p)
    (hq : IsLottery q) (hc : (possible p).card = (possible q).card) (hpK : p ∈ K) : q ∈ K := by
  classical
  -- a renaming that carries the possible answers of `q` to those of `p`
  let e : {i // i ∈ possible q} ≃ {i // i ∈ possible p} :=
    Fintype.equivOfCardEq (by simp [hc])
  let s : Equiv.Perm I := e.extendSubtype
  have h1 : ∀ i, i ∈ possible q ↔ s i ∈ possible p := fun i => by
    constructor
    · intro hi; exact e.extendSubtype_mem i hi
    · intro hi; by_contra hn; exact e.extendSubtype_not_mem i hn hi
  refine (kept_iff K).1 hK (p ∘ s) q ⟨fun i => hp.1 _, ?_⟩ hq (fun i => ?_) (ha p hpK s)
  · rw [← hp.2]; exact Equiv.sum_comp s p
  · have := h1 i
    simp only [possible, mem_filter, mem_univ, true_and] at this
    exact this.symm

/-- **Proposition 3.** Every answer can still become as likely as one wants, exactly when none is ruled
out. -/
theorem open_iff [Nonempty I] {p : I → ℝ} (hp : IsLottery p) :
    (∀ i, ∀ t < (1 : ℝ), ∃ l : I → ℝ, (∀ j, 0 < l j) ∧ t < upd p l i) ↔ ∀ i, 0 < p i := by
  classical
  constructor
  · intro h i
    obtain ⟨l, hl, h1⟩ := h i 0 one_pos
    exact (upd_same hp hl i).2 h1
  · intro h i t ht
    -- likelihood 1 for `i` and `d` for the others
    let u := max t 0
    have hu : 0 ≤ u := le_max_right _ _
    have hu1 : u < 1 := max_lt ht one_pos
    let d := p i * (1 - u) / 2
    have hd : 0 < d := by have := h i; simp only [d]; nlinarith
    refine ⟨fun j => if j = i then 1 else d, fun j => by dsimp only; split_ifs <;> positivity, ?_⟩
    refine lt_of_le_of_lt (le_max_left t 0) ?_
    have hS : ∑ j, p j * (if j = i then 1 else d) ≤ p i + d := by
      have : ∀ j, p j * (if j = i then 1 else d) ≤ (if j = i then p i else 0) + p j * d := fun j => by
        split_ifs with hj
        · subst hj; nlinarith [h j]
        · simp
      calc _ ≤ ∑ j, ((if j = i then p i else 0) + p j * d) := sum_le_sum fun j _ => this j
        _ = p i + d := by rw [sum_add_distrib, ← sum_mul, hp.2]; simp
    have hpos : 0 < ∑ j, p j * (if j = i then 1 else d) :=
      total_pos hp fun j => by split_ifs <;> positivity
    unfold upd
    rw [lt_div_iff₀ hpos]
    simp only [ite_true, mul_one]
    have : u * ∑ j, p j * (if j = i then 1 else d) ≤ u * (p i + d) :=
      mul_le_mul_of_nonneg_left hS hu
    have hi := h i
    have e : d = p i * (1 - u) / 2 := rfl
    have : u * (p i + d) < p i := by rw [e]; nlinarith [mul_pos hi (sub_pos.2 hu1)]
    linarith

/-- **Proposition 4.** `P a` and `Q a` are the values of act `a` under the present state and under another.
Whoever gives the other the weight `e` and then does what is best loses at most `e / (1 - e)` times the
stakes `R`, by the measure of the present state. -/
theorem room_costs {A : Type*} (P Q : A → ℝ) (e R : ℝ) (he : 0 ≤ e) (he1 : e < 1)
    (hR : ∀ a b, Q a - Q b ≤ R) (a : A)
    (ha : ∀ b, (1 - e) * P b + e * Q b ≤ (1 - e) * P a + e * Q a) (b : A) :
    P b - P a ≤ e / (1 - e) * R := by
  have h1 := ha b
  have h2 := mul_le_mul_of_nonneg_left (hR a b) he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

section value

variable {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y]

/-- **Proposition 5 (Savage, Good).** Deciding after free evidence is worth at least as much as
deciding now. `E y i` is the chance of seeing `y` under answer `i`. -/
theorem learning_gains (p : I → ℝ) (E : Y → I → ℝ) (hE : ∀ i, ∑ y, E y i = 1) (u : A → I → ℝ)
    (a : A) : ∑ i, p i * u a i ≤
      ∑ y, univ.sup' univ_nonempty fun b => ∑ i, p i * E y i * u b i := by
  calc ∑ i, p i * u a i = ∑ y, ∑ i, p i * E y i * u a i := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_mul, ← mul_sum, hE, mul_one]
    _ ≤ _ := sum_le_sum fun y _ =>
        le_sup' (fun b => ∑ i, p i * E y i * u b i) (mem_univ a)

/-- What knowing the answer would add to the act `a`. -/
noncomputable def gain (p : I → ℝ) (u : A → I → ℝ) (a : A) : ℝ :=
  ∑ i, p i * (univ.sup' univ_nonempty (fun b => u b i) - u a i)

omit [Fintype I] in
lemma short_nonneg (u : A → I → ℝ) (a : A) (i : I) :
    0 ≤ univ.sup' univ_nonempty (fun b => u b i) - u a i :=
  sub_nonneg.2 (le_sup' (fun b => u b i) (mem_univ a))

/-- It is positive exactly when some possible answer has a better act. -/
theorem gain_pos_iff (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (u : A → I → ℝ) (a : A) :
    0 < gain p u a ↔ ∃ i, 0 < p i ∧ ∃ b, u a i < u b i := by
  unfold gain
  rw [sum_pos_iff_of_nonneg fun i _ => mul_nonneg (hp i) (short_nonneg u a i)]
  constructor
  · rintro ⟨i, -, hi⟩
    have h1 : 0 < p i := lt_of_le_of_ne (hp i) fun h => by rw [← h, zero_mul] at hi; exact lt_irrefl _ hi
    have h2 := (mul_pos_iff_of_pos_left h1).1 hi
    obtain ⟨b, -, hb⟩ := (lt_sup'_iff _).1 (sub_pos.1 h2)
    exact ⟨i, h1, b, hb⟩
  · rintro ⟨i, h1, b, hb⟩
    exact ⟨i, mem_univ i, mul_pos h1 (sub_pos.2 ((lt_sup'_iff _).2 ⟨b, mem_univ b, hb⟩))⟩

/-- It is at most the weight of the answers `W` outside which `a` is best, times the stakes. -/
theorem gain_le (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (u : A → I → ℝ) (a : A) (W : Finset I) (R : ℝ)
    (hW : ∀ i ∉ W, ∀ b, u b i ≤ u a i) (hR : ∀ i b, u b i - u a i ≤ R) :
    gain p u a ≤ (∑ i ∈ W, p i) * R := by
  classical
  unfold gain
  rw [sum_mul, ← sum_subset (subset_univ W)]
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun b _ => by linarith [hR i b]
  · intro i _ hi
    have : univ.sup' univ_nonempty (fun b => u b i) ≤ u a i := sup'_le _ _ fun b _ => hW i hi b
    rw [le_antisymm (sub_nonpos.2 this) (short_nonneg u a i), mul_zero]

end value

/-- The chance of being right after `n` stages for one who stays open: a wrong state is repaired with
chance `r`, a right one lost with chance `f`. -/
noncomputable def right (r f p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 => right r f p n * (1 - f) + (1 - right r f p n) * r

theorem right_closed_form (r f p : ℝ) (h : r + f ≠ 0) (n : ℕ) :
    right r f p n - p = (r / (r + f) - p) * (1 - (1 - r - f) ^ n) := by
  induction n with
  | zero => simp [right]
  | succ n ih =>
    have e : right r f p n = p + (r / (r + f) - p) * (1 - (1 - r - f) ^ n) := by linarith
    simp only [right]
    rw [e, pow_succ]
    field_simp
    ring

/-- **Proposition 6.** At every later stage staying open is better than staying where one is exactly
when repairs outweigh failures at the present odds. -/
theorem open_better_iff (r f p : ℝ) (h : 0 < r + f) (h1 : r + f ≤ 1)
    (n : ℕ) (hn : n ≠ 0) : p < right r f p n ↔ f * p < r * (1 - p) := by
  have e := right_closed_form r f p h.ne' n
  have h2 : 0 < 1 - (1 - r - f) ^ n :=
    sub_pos.2 (pow_lt_one₀ (by linarith) (by linarith) hn)
  rw [← sub_pos, e, mul_pos_iff_of_pos_right h2, sub_pos, lt_div_iff₀ h]
  constructor <;> intro h <;> linarith

end VowAsFloor
