/-
  *Reading and Watching* (`notes/alignment/reading-and-watching.md`), Section 2, statements 1
  to 3: a weaker side W that watches a stronger side S, for a finite number of stages and, for
  constant stakes, without end.

  Setting. Real numbers `a b c δ`, a plan of stakes `x : ℕ → ℝ` and a last stage `N`, the
  stages being `0, …, N`. At stage `s` an honour gives W `a * x s` and S `b * x s`; a take
  costs W `x s` and gives S `c * x s`; stage `s` counts with weight `δ ^ s`. W stakes nothing
  after the first take, so what the two have depends only on the stage `τ` of the first take:
  `US b c δ x τ` for S and `UW a δ x τ` for W; `USnever b δ x N` is what S has when it honours
  at every stage up to `N`.

  * `watcher_floor`, `watcher_floor_bound`: **Statement 1**. With `0 ≤ a`, `0 ≤ δ ≤ 1` and
    stakes not negative, W has at least minus the stake at the first take, and at least `-B`
    for any bound `B` of the stakes.
  * `honour_iff`: **Statement 2**, one stage at a time. For `0 < δ` and `τ ≤ N`, first taking
    at `τ` is no better for S than honouring throughout exactly when
    `(c - b) * x τ ≤ b * ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s`. Honouring throughout is a best reply
    exactly when this holds at every `τ ≤ N`, since the first take at `τ` and never are all the
    replies there are against a watcher.
  * `constant_iff`: **Statement 2** for constant stakes without end. For `0 ≤ δ < 1`,
    `0 < x₀` and `0 < b < c`, `(c - b) * x₀ ≤ b * ∑' k, δ ^ (k + 1) * x₀ ↔ 1 - b / c ≤ δ`.
    The sum is that of the stakes to come after a stage; that it is the limit of the finite
    condition of `honour_iff` as `N` grows is not stated here.
  * `known_end_zero`, `honour_throughout_zero`: **Statement 3**, second half. With `b < c`
    and stakes not negative, the condition at every stage forces every stake up to `N` to be
    zero (downward from `N`: the stakes to come are zero, so the stake now is); with `0 < δ`,
    the same holds when honouring throughout is no worse for S than any first take. Neither
    `0 ≤ b` nor a sign of `δ` is needed for the first.
  * `last_stake_taken`: **Statement 3**, first half. For `L ≤ N` with `0 < x L`, all stakes
    after `L` up to `N` zero, `0 < δ` and `b < c`, taking first at `L` is strictly better for S
    than honouring throughout and than taking first at any stage after `L`. So no best reply
    honours the last stake that is not zero. The hypotheses `0 ≤ b` and stakes not negative are
    not needed.

  Not here: the price of statement 3 and statement 4 (seeing late), which the note proves by
  hand; and that a reply which takes before `L` cannot be better is no part of the statement
  (it may be).
-/
module

public import Mathlib

@[expose] public section

namespace ReadingAndWatching

open Finset

/-- What S has when it first takes at stage `τ`; the watcher stakes nothing afterwards. -/
noncomputable def US (b c δ : ℝ) (x : ℕ → ℝ) (τ : ℕ) : ℝ :=
  (∑ s ∈ range τ, δ ^ s * (b * x s)) + δ ^ τ * (c * x τ)

/-- What S has when it honours at every stage `0, …, N`. -/
noncomputable def USnever (b δ : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ range (N + 1), δ ^ s * (b * x s)

/-- What W has when the first take is at stage `τ`. -/
noncomputable def UW (a δ : ℝ) (x : ℕ → ℝ) (τ : ℕ) : ℝ :=
  (∑ s ∈ range τ, δ ^ s * (a * x s)) - δ ^ τ * x τ

/-! ## Statement 1: the floor -/

/-- **Statement 1.** W loses at most the stake at the first take. -/
theorem watcher_floor {a δ : ℝ} {x : ℕ → ℝ} (τ : ℕ) (ha : 0 ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : ∀ s, 0 ≤ x s) : - x τ ≤ UW a δ x τ := by
  unfold UW
  have h1 : 0 ≤ ∑ s ∈ range τ, δ ^ s * (a * x s) :=
    sum_nonneg fun s _ => mul_nonneg (pow_nonneg hδ0 s) (mul_nonneg ha (hx s))
  have h2 : δ ^ τ * x τ ≤ x τ := mul_le_of_le_one_left (hx τ) (pow_le_one₀ hδ0 hδ1)
  linarith

/-- **Statement 1**, with a bound of the stakes. -/
theorem watcher_floor_bound {a δ B : ℝ} {x : ℕ → ℝ} (τ : ℕ) (ha : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hx : ∀ s, 0 ≤ x s) (hB : ∀ s, x s ≤ B) : -B ≤ UW a δ x τ := by
  have := watcher_floor τ ha hδ0 hδ1 hx
  linarith [hB τ]

/-! ## Statement 2: when honouring pays -/

/-- Honouring throughout against first taking at `τ`, as one stage term and the stakes to come. -/
theorem never_sub_US (b c δ : ℝ) (x : ℕ → ℝ) {τ N : ℕ} (hτ : τ ≤ N) :
    USnever b δ x N - US b c δ x τ =
      δ ^ τ * ((b - c) * x τ + b * ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s) := by
  unfold USnever US
  have hI : δ ^ τ * ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s
      = ∑ s ∈ range (N + 1), δ ^ s * x s - ∑ s ∈ range (τ + 1), δ ^ s * x s := by
    rw [← sum_Ico_eq_sub _ (by omega), Finset.Ico_add_one_add_one_eq_Ioc, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have : τ ≤ s := by simp only [mem_Ioc] at hs; omega
    rw [← mul_assoc, mul_comm (δ ^ τ), pow_sub_mul_pow δ this]
  have e1 : ∀ n, ∑ s ∈ range n, δ ^ s * (b * x s) = b * ∑ s ∈ range n, δ ^ s * x s := by
    intro n; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [e1, e1, mul_add, ← mul_assoc, mul_left_comm (δ ^ τ) b, hI,
    sum_range_succ _ τ]
  ring

/-- **Statement 2**, at one stage. -/
theorem honour_iff {b c δ : ℝ} {x : ℕ → ℝ} {τ N : ℕ} (hδ : 0 < δ) (hτ : τ ≤ N) :
    US b c δ x τ ≤ USnever b δ x N ↔
      (c - b) * x τ ≤ b * ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s := by
  have h := never_sub_US b c δ x hτ
  have hp : 0 < δ ^ τ := pow_pos hδ τ
  constructor
  · intro hle
    have : 0 ≤ δ ^ τ * ((b - c) * x τ + b * ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s) := by linarith
    have := nonneg_of_mul_nonneg_right this hp
    linarith
  · intro hle
    have : 0 ≤ δ ^ τ * ((b - c) * x τ + b * ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s) :=
      mul_nonneg hp.le (by linarith)
    linarith

/-- **Statement 2** for constant stakes, without end. -/
theorem constant_iff {b c δ x₀ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hx : 0 < x₀) (hb : 0 < b)
    (hbc : b < c) :
    (c - b) * x₀ ≤ b * ∑' k : ℕ, δ ^ (k + 1) * x₀ ↔ 1 - b / c ≤ δ := by
  have hs : ∑' k : ℕ, δ ^ (k + 1) * x₀ = δ * (1 - δ)⁻¹ * x₀ := by
    have : ∑' k : ℕ, δ ^ (k + 1) * x₀ = ∑' k : ℕ, (δ * x₀) * δ ^ k :=
      tsum_congr fun k => by ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1]; ring
  have h1 : 0 < 1 - δ := by linarith
  have hc : 0 < c := by linarith
  rw [hs, show 1 - b / c = (c - b) / c by field_simp, div_le_iff₀ hc,
    show b * (δ * (1 - δ)⁻¹ * x₀) = (b * δ) / (1 - δ) * x₀ by field_simp,
    mul_le_mul_iff_left₀ hx, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-! ## Statement 3: a known end -/

/-- **Statement 3**, second half: the condition at every stage forces the stakes to be zero. -/
theorem known_end_zero {b c δ : ℝ} {x : ℕ → ℝ} {N : ℕ} (hbc : b < c) (hx : ∀ s, 0 ≤ x s)
    (h : ∀ τ ≤ N, (c - b) * x τ ≤ b * ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s) :
    ∀ t ≤ N, x t = 0 := by
  have main : ∀ k, ∀ t ≤ N, N - t = k → x t = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht hk
      have hsum : ∑ s ∈ Ioc t N, δ ^ (s - t) * x s = 0 := by
        refine sum_eq_zero fun s hs => ?_
        simp only [mem_Ioc] at hs
        rw [ih (N - s) (by omega) s hs.2 rfl, mul_zero]
      have := h t ht
      rw [hsum, mul_zero] at this
      have hcb : 0 < c - b := by linarith
      have : x t ≤ 0 := by nlinarith
      linarith [hx t]
  intro t ht
  exact main _ t ht rfl

/-- **Statement 3**, second half, in terms of what S has: if honouring throughout is no worse
than any first take, all stakes up to `N` are zero. -/
theorem honour_throughout_zero {b c δ : ℝ} {x : ℕ → ℝ} {N : ℕ} (hbc : b < c)
    (hδ : 0 < δ) (hx : ∀ s, 0 ≤ x s) (h : ∀ τ ≤ N, US b c δ x τ ≤ USnever b δ x N) :
    ∀ t ≤ N, x t = 0 :=
  known_end_zero hbc hx fun τ hτ => (honour_iff hδ hτ).1 (h τ hτ)

/-- **Statement 3**, first half: taking the last stake that is not zero is strictly better
for S than honouring throughout and than first taking at any later stage. -/
theorem last_stake_taken {b c δ : ℝ} {x : ℕ → ℝ} {L N : ℕ} (hLN : L ≤ N) (hL : 0 < x L)
    (hz : ∀ s, L < s → s ≤ N → x s = 0) (hδ : 0 < δ) (hbc : b < c) :
    USnever b δ x N < US b c δ x L ∧
      ∀ τ, L < τ → τ ≤ N → US b c δ x τ < US b c δ x L := by
  have hp : 0 < δ ^ L := pow_pos hδ L
  have hpos : 0 < δ ^ L * ((c - b) * x L) := mul_pos hp (mul_pos (by linarith) hL)
  refine ⟨?_, ?_⟩
  · have h := never_sub_US b c δ x hLN
    have hsum : ∑ s ∈ Ioc L N, δ ^ (s - L) * x s = 0 := by
      refine sum_eq_zero fun s hs => ?_
      simp only [mem_Ioc] at hs
      rw [hz s hs.1 hs.2, mul_zero]
    rw [hsum, mul_zero, add_zero] at h
    nlinarith
  · intro τ hτ hτN
    have hrange : ∑ s ∈ range τ, δ ^ s * (b * x s)
        = ∑ s ∈ range (L + 1), δ ^ s * (b * x s) := by
      rw [← sum_range_add_sum_Ico _ (show L + 1 ≤ τ by omega)]
      have : ∑ s ∈ Ico (L + 1) τ, δ ^ s * (b * x s) = 0 :=
        sum_eq_zero fun s hs => by
          simp only [mem_Ico] at hs
          rw [hz s (by omega) (by omega), mul_zero, mul_zero]
      rw [this, add_zero]
    unfold US
    rw [hrange, sum_range_succ, hz τ hτ hτN, mul_zero, mul_zero, add_zero]
    nlinarith

end ReadingAndWatching
