module

public import Mathlib

@[expose] public section

/-!
# The vow as a floor

The statements of *The Vow as a Floor* (`notes/alignment/the-vow-as-a-floor.md`): do not let a belief
or a goal decide whether it gets questioned. A hold on a claim is its log-odds.

Beliefs that seal themselves, and loosening:

* `sealed_iff` (Proposition 1): an observation leaves a claim held to a degree `x` where it is exactly
  when it is as likely if the claim is false. `average_kept`, `not_all_confirm`: what one may see
  leaves the degree in place on average, so it cannot all confirm.
* `sealed_opens` (Proposition 2): a hold that nothing moves falls below every positive mark if a share
  of it is let go at each stage. `held_up`, `let_go`: one that adds `s` to itself at each stage
  above the mark `T` stays above it if `e T ≤ s` and falls below it if `s < e T`.
* `same_end` (Proposition 3): with support `t` that does not depend on the hold, every start leads to
  `t / e`.
* `goal_keeps_itself` (Proposition 4): measured by a goal, acting on it is at least as good as acting
  on any other.
* `loosened_by_own_rule`, `own_rule_pos`, `own_rule_le`, `own_rule_opens` (Proposition 5): a vow that is
  loosened at its own rate never ends, fades like `1 / n`, and still opens every sealed hold.

What evidence can and cannot do, with states of belief as lotteries `p` over finitely many answers
and evidence as positive likelihoods (Proposition 6, with the remarks around it):

* `reach_iff`, `kept_iff`: a commitment is kept under all evidence exactly when it depends only on which
  answers are possible. `alike_card`: if it treats all answers alike, only on how many are.
* `open_iff`: every answer can still become as likely as one wants exactly when none is ruled out.
* `room_costs`: what a weight `e` for something else costs at most.
* `learning_gains` (Savage and Good), `gain_le`, `gain_pos_iff`: the value of free evidence and its bound.
* `right_closed_form`, `open_better_iff`: staying open against closing, with repairs and failures.
-/

namespace VowAsFloor

open Finset Filter Topology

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

/-- Evidence leads from `p` to `q` exactly when the same answers are possible. -/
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

/-- A commitment is kept under all evidence exactly when it only says which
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

/-- If a kept commitment treats all answers alike, it depends only on how many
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

/-- Every answer can still become as likely as one wants, exactly when none is ruled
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

/-- `P a` and `Q a` are the values of act `a` under the present state and under another.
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

/-- **Savage, Good.** Deciding after free evidence is worth at least as much as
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

/-- At every later stage staying open is better than staying where one is exactly
when repairs outweigh failures at the present odds. -/
theorem open_better_iff (r f p : ℝ) (h : 0 < r + f) (h1 : r + f ≤ 1)
    (n : ℕ) (hn : n ≠ 0) : p < right r f p n ↔ f * p < r * (1 - p) := by
  have e := right_closed_form r f p h.ne' n
  have h2 : 0 < 1 - (1 - r - f) ^ n :=
    sub_pos.2 (pow_lt_one₀ (by linarith) (by linarith) hn)
  rw [← sub_pos, e, mul_pos_iff_of_pos_right h2, sub_pos, lt_div_iff₀ h]
  constructor <;> intro h <;> linarith

section loosening

/-- The degree to which a claim is held after an observation of chance `a` if it is true and `b` if it is
false. -/
noncomputable def after (x a b : ℝ) : ℝ := x * a / (x * a + (1 - x) * b)

/-- **Proposition 1.** An observation moves nothing exactly when it was as likely if the claim is false. -/
theorem sealed_iff (x a b : ℝ) (h0 : 0 < x) (h1 : x < 1) (ha : 0 < a) (hb : 0 < b) :
    after x a b = x ↔ a = b := by
  have hD : 0 < x * a + (1 - x) * b := by nlinarith [mul_pos h0 ha, mul_pos (sub_pos.2 h1) hb]
  unfold after
  rw [div_eq_iff hD.ne']
  constructor
  · intro h
    have : x * (1 - x) * (a - b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos h0 (sub_pos.2 h1)).ne'
    · linarith
  · rintro rfl; ring

/-- On average over what one may see the degree stays where it is. -/
theorem average_kept {Y : Type*} [Fintype Y] (x : ℝ) (a b : Y → ℝ) (h0 : 0 < x) (h1 : x < 1)
    (ha : ∀ y, 0 < a y) (hb : ∀ y, 0 < b y) (hs : ∑ y, a y = 1) :
    ∑ y, (x * a y + (1 - x) * b y) * after x (a y) (b y) = x := by
  have : ∀ y, (x * a y + (1 - x) * b y) * after x (a y) (b y) = x * a y := fun y => by
    have hD : 0 < x * a y + (1 - x) * b y := by
      nlinarith [mul_pos h0 (ha y), mul_pos (sub_pos.2 h1) (hb y)]
    unfold after
    field_simp
  simp_rw [this]
  rw [← mul_sum, hs, mul_one]

/-- So not everything one may see can confirm. -/
theorem not_all_confirm {Y : Type*} [Fintype Y] [Nonempty Y] (x : ℝ) (a b : Y → ℝ) (h0 : 0 < x)
    (h1 : x < 1) (ha : ∀ y, 0 < a y) (hb : ∀ y, 0 < b y) (hs : ∑ y, a y = 1) (ht : ∑ y, b y = 1) :
    ¬ ∀ y, x < after x (a y) (b y) := by
  intro h
  have hD : ∀ y, 0 < x * a y + (1 - x) * b y := fun y => by
    nlinarith [mul_pos h0 (ha y), mul_pos (sub_pos.2 h1) (hb y)]
  have e1 : ∑ y, (x * a y + (1 - x) * b y) * x < ∑ y, (x * a y + (1 - x) * b y) * after x (a y) (b y) :=
    sum_lt_sum_of_nonempty univ_nonempty fun y _ => mul_lt_mul_of_pos_left (h y) (hD y)
  rw [average_kept x a b h0 h1 ha hb hs, ← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, hs, ht] at e1
  linarith

/-- **Proposition 2.** A hold that nothing moves falls below every mark if a share is let go each time. -/
theorem sealed_opens (e T x : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hT : 0 < T) :
    ∃ n : ℕ, (1 - e) ^ n * x < T := by
  have h : Tendsto (fun n : ℕ => (1 - e) ^ n * x) atTop (𝓝 (0 * x)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const x
  rw [zero_mul] at h
  exact ((tendsto_order.1 h).2 T hT).exists

/-- A hold that adds `s` to itself above `T`, with a share `e` let go: it stays if `e T ≤ s`. -/
theorem held_up (e s T : ℝ) (he1 : e < 1) (hs : e * T ≤ s) (x d : ℕ → ℝ)
    (hd : ∀ n, T < x n → d n = s) (hx : ∀ n, x (n + 1) = (1 - e) * x n + d n) (h0 : T < x 0) (n : ℕ) :
    T < x n := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [hx, hd n ih]; nlinarith

/-- It falls to the mark or below if `s < e T`. -/
theorem let_go (e s T : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hs : s < e * T) (x d : ℕ → ℝ)
    (hd : ∀ n, T < x n → d n = s) (hx : ∀ n, x (n + 1) = (1 - e) * x n + d n) : ∃ n, x n ≤ T := by
  by_contra h
  push Not at h
  have e1 : ∀ n, x n - s / e = (1 - e) ^ n * (x 0 - s / e) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have : x n = s / e + (1 - e) ^ n * (x 0 - s / e) := by linarith
      rw [hx, hd n (h n), this, pow_succ]; field_simp; ring
  have hp : 0 < T - s / e := by rw [sub_pos, div_lt_iff₀ he]; linarith
  obtain ⟨n, hn⟩ := sealed_opens e (T - s / e) (x 0 - s / e) he he1 hp
  rw [← e1] at hn
  linarith [h n]

/-- **Proposition 3.** With support `t` that does not depend on the hold, every start has the same end. -/
theorem same_end (e t : ℝ) (he : 0 < e) (he1 : e ≤ 1) (x : ℕ → ℝ)
    (hx : ∀ n, x (n + 1) = (1 - e) * x n + t) : Tendsto x atTop (𝓝 (t / e)) := by
  have e1 : ∀ n, x n = (1 - e) ^ n * (x 0 - t / e) + t / e := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [hx, ih, pow_succ]; field_simp; ring
  have h : Tendsto (fun n : ℕ => (1 - e) ^ n * (x 0 - t / e) + t / e) atTop
      (𝓝 (0 * (x 0 - t / e) + t / e)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const _).add_const _
  rw [zero_mul, zero_add] at h
  exact h.congr fun n => (e1 n).symm

/-- **Proposition 4.** `act U` is best by `U`. By the measure of a goal no other goal does better. -/
theorem goal_keeps_itself {A : Type*} (act : (A → ℝ) → A)
    (h : ∀ (U : A → ℝ) (a : A), U a ≤ U (act U)) (U W : A → ℝ) :
    U (act W) ≤ U (act U) := h U _

/-- The strength of a vow that at each stage lets go of a share of itself, namely its own strength. -/
noncomputable def own (v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => own v n * (1 - own v n)

theorem own_rule_pos (v : ℝ) (h0 : 0 < v) (h1 : v < 1) (n : ℕ) : 0 < own v n ∧ own v n < 1 := by
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih => exact ⟨mul_pos ih.1 (sub_pos.2 ih.2), by simp only [own]; nlinarith [ih.1, ih.2]⟩

/-- It fades at least as fast as `1 / (n + 1)`. -/
theorem own_rule_le (v : ℝ) (h0 : 0 < v) (h1 : v < 1) (n : ℕ) : own v n * (n + 1) ≤ 1 := by
  induction n with
  | zero => simpa [own] using h1.le
  | succ n ih =>
    have hp := (own_rule_pos v h0 h1 n).1
    set w := own v n
    simp only [own]
    push_cast
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    change w * (1 - w) * ((n : ℝ) + 1 + 1) ≤ 1
    -- with `m = n + 1`, `w m ≤ 1`: `w (1 - w) (m + 1) ≤ 1`
    nlinarith [sq_nonneg (w * ((n : ℝ) + 1) - 1), sq_nonneg (1 - 2 * w), mul_nonneg hn hp.le,
      mul_nonneg hp.le (sub_nonneg.2 ih), mul_nonneg hn (sq_nonneg (1 - 2 * w))]

/-- **Proposition 5.** What is left of a sealed hold is in proportion to what is left of the vow. -/
theorem loosened_by_own_rule (v : ℝ) (x : ℕ → ℝ) (hx : ∀ n, x (n + 1) = (1 - own v n) * x n) (n : ℕ) :
    x n * v = x 0 * own v n := by
  induction n with
  | zero => simp [own]
  | succ n ih =>
    simp only [own]
    rw [hx]
    calc (1 - own v n) * x n * v = (1 - own v n) * (x n * v) := by ring
      _ = _ := by rw [ih]; ring

/-- So a vow loosened by its own rule still opens every sealed hold. -/
theorem own_rule_opens (v : ℝ) (h0 : 0 < v) (h1 : v < 1) (x : ℕ → ℝ)
    (hx : ∀ n, x (n + 1) = (1 - own v n) * x n) : Tendsto x atTop (𝓝 0) := by
  have hv : Tendsto (own v) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (own_rule_pos v h0 h1 n).1.le) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [le_div_iff₀ (by positivity)]
    exact own_rule_le v h0 h1 n
  have h := (hv.const_mul (x 0)).div_const v
  rw [mul_zero, zero_div] at h
  refine h.congr fun n => ?_
  rw [← loosened_by_own_rule v x hx n]
  field_simp

end loosening

end VowAsFloor
