/-
  *Reading and Watching* (`notes/alignment/reading-and-watching.md`), Section 2, statements 1
  to 4: a weaker side W that watches a stronger side S, for a finite number of stages and, for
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

    That a reply which takes before `L` cannot be better is no part of the statement (it may be).
  * `price_iff`, `honour_up_to_last_iff`: **Statement 3**, the price. First taking at the last stage
    `N` is a best reply exactly when at every earlier stage `t`, `c * x t` is at most `b` times the
    stakes from `t` to `N - 1` plus `c` times the last, discounted.
  * `late_loss`, `late_iff`: **Statement 4**. `Staked d T s` says that W still stakes at stage `s`
    when it sees a take `d` stages after it happened, `T` being the set of stages at which S
    takes. W loses at most `d` stakes; and for `1 ≤ d` and constant stakes honouring throughout is a
    best reply among all conducts of S exactly when `1 - b / c ≤ δ ^ d`.
  * `never_seen`: if a take is never seen, taking everywhere is strictly better for S than any conduct
    that honours a stake that is not zero, up to every stage that comes after it.
  * `to_come_tendsto`: the stakes to come up to `N`, of `honour_iff`, tend to the sum without end as
    `N` grows, for all stakes whose discounted sum converges.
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

/-- **Statement 3**, the price, against one earlier stage. -/
theorem price_iff {b c δ : ℝ} {x : ℕ → ℝ} {t N : ℕ} (hδ : 0 < δ) (ht : t ≤ N) :
    US b c δ x t ≤ US b c δ x N ↔
      c * x t ≤ b * ∑ s ∈ Ico t N, δ ^ (s - t) * x s + c * (δ ^ (N - t) * x N) := by
  have hp : 0 < δ ^ t := pow_pos hδ t
  have hI : ∑ s ∈ range N, δ ^ s * (b * x s) =
      ∑ s ∈ range t, δ ^ s * (b * x s) + δ ^ t * (b * ∑ s ∈ Ico t N, δ ^ (s - t) * x s) := by
    rw [← sum_range_add_sum_Ico _ ht, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [← pow_sub_mul_pow δ (mem_Ico.1 hs).1]; ring
  have hN : δ ^ N * (c * x N) = δ ^ t * (c * (δ ^ (N - t) * x N)) := by
    rw [← pow_sub_mul_pow δ ht]; ring
  unfold US
  rw [hI, hN, add_assoc, add_le_add_iff_left, ← mul_add, mul_le_mul_iff_right₀ hp]

/-- **Statement 3**, the price: honouring up to the last stage and taking there is a best reply
exactly when the condition holds at every earlier stage. -/
theorem honour_up_to_last_iff {b c δ : ℝ} {x : ℕ → ℝ} {N : ℕ} (hδ : 0 < δ) (hbc : b < c)
    (hx : 0 ≤ x N) :
    ((∀ t ≤ N, US b c δ x t ≤ US b c δ x N) ∧ USnever b δ x N ≤ US b c δ x N) ↔
      ∀ t < N, c * x t ≤ b * ∑ s ∈ Ico t N, δ ^ (s - t) * x s + c * (δ ^ (N - t) * x N) := by
  constructor
  · exact fun h t ht => (price_iff hδ ht.le).1 (h.1 t ht.le)
  · refine fun h => ⟨fun t ht => ?_, ?_⟩
    · rcases ht.lt_or_eq with ht | rfl
      · exact (price_iff hδ ht.le).2 (h t ht)
      · exact le_rfl
    · unfold USnever US
      rw [sum_range_succ]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbc.le hx) (pow_pos hδ N).le
      linarith

/-! ## Statement 4: seeing late -/

/-- W still stakes at stage `s`: no take happened `d` stages ago or earlier. `T r` says that S
takes at stage `r` if there is a stake. -/
def Staked (d : ℕ) (T : ℕ → Prop) (s : ℕ) : Prop := ∀ r, r + d ≤ s → ¬T r

open Classical in
/-- What S has from stage `s`. -/
noncomputable def late (b c δ : ℝ) (x : ℕ → ℝ) (d : ℕ) (T : ℕ → Prop) (s : ℕ) : ℝ :=
  if Staked d T s then δ ^ s * ((if T s then c else b) * x s) else 0

open Classical in
/-- What W has from stage `s`. -/
noncomputable def lateW (a δ : ℝ) (x : ℕ → ℝ) (d : ℕ) (T : ℕ → Prop) (s : ℕ) : ℝ :=
  if Staked d T s then δ ^ s * ((if T s then -1 else a) * x s) else 0

/-- **Statement 4**, the loss: W loses at most `d` stakes. -/
theorem late_loss {a δ B : ℝ} {x : ℕ → ℝ} (ha : 0 ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : ∀ s, 0 ≤ x s) (hB : ∀ s, x s ≤ B) (d : ℕ) (T : ℕ → Prop) (n : ℕ) :
    -(d * B) ≤ ∑ s ∈ range n, lateW a δ x d T s := by
  classical
  have hB0 : 0 ≤ B := (hx 0).trans (hB 0)
  by_cases hT : ∃ r, T r
  · -- the loss falls on the d stages from the first take
    set τ := Nat.find hT
    have hterm : ∀ s, (if s ∈ Ico τ (τ + d) then -B else 0) ≤ lateW a δ x d T s := by
      intro s
      have hone : δ ^ s * x s ≤ B :=
        (mul_le_of_le_one_left (hx s) (pow_le_one₀ hδ0 hδ1)).trans (hB s)
      have hnn : 0 ≤ δ ^ s * (a * x s) :=
        mul_nonneg (pow_nonneg hδ0 s) (mul_nonneg ha (hx s))
      unfold lateW
      by_cases hs : Staked d T s
      · rw [ite_eq_left hs]
        by_cases hTs : T s
        · have h1 : τ ≤ s := Nat.find_min' hT hTs
          have h2 : s < τ + d := by
            by_contra hlt
            exact hs τ (by omega) (Nat.find_spec hT)
          rw [ite_eq_left (mem_Ico.2 ⟨h1, h2⟩), ite_eq_left hTs]
          linarith
        · rw [ite_eq_right hTs]
          split_ifs <;> linarith
      · rw [ite_eq_right hs]
        split_ifs <;> linarith
    refine le_trans ?_ (sum_le_sum fun s _ => hterm s)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (((range n).filter fun s => s ∈ Ico τ (τ + d)).card : ℝ) ≤ d := by
      have : ((range n).filter fun s => s ∈ Ico τ (τ + d)).card ≤ (Ico τ (τ + d)).card :=
        card_le_card fun s hs => (mem_filter.1 hs).2
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    nlinarith
  · push Not at hT
    have : 0 ≤ ∑ s ∈ range n, lateW a δ x d T s := by
      refine sum_nonneg fun s _ => ?_
      unfold lateW
      rw [ite_eq_right (hT s)]
      split_ifs
      · exact mul_nonneg (pow_nonneg hδ0 s) (mul_nonneg ha (hx s))
      · exact le_rfl
    have hd : (0 : ℝ) ≤ d * B := mul_nonneg (Nat.cast_nonneg d) hB0
    linarith

/-- **Statement 4**, for constant stakes without end: honouring throughout is a best reply, among all
conducts of S, exactly when `1 - b / c ≤ δ ^ d`. For `d = 1` this is `constant_iff`. -/
theorem late_iff {b c δ x₀ : ℝ} {d : ℕ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hx : 0 < x₀) (hb : 0 < b)
    (hbc : b < c) :
    (∀ T : ℕ → Prop, ∑' s, late b c δ (fun _ => x₀) d T s ≤
      ∑' s, late b c δ (fun _ => x₀) d (fun _ => False) s) ↔ 1 - b / c ≤ δ ^ d := by
  classical
  have h1 : 0 < 1 - δ := by linarith
  have hc : 0 < c := hb.trans hbc
  have hgeo : ∀ n, ∑ s ∈ range n, δ ^ s = (1 - δ ^ n) / (1 - δ) := fun n => by
    rw [eq_div_iff h1.ne']; exact geom_sum_mul_neg δ n
  have hnever : ∑' s, late b c δ (fun _ => x₀) d (fun _ => False) s = b * x₀ / (1 - δ) := by
    have : ∀ s, late b c δ (fun _ => x₀) d (fun _ => False) s = (b * x₀) * δ ^ s := fun s => by
      simp [late, Staked, mul_comm]
    rw [tsum_congr this, tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_mul_inv]
  have hcond : 1 - b / c ≤ δ ^ d ↔ c * (1 - δ ^ d) ≤ b := by
    rw [show 1 - b / c = (c - b) / c by field_simp, div_le_iff₀ hc]
    constructor <;> intro h <;> linarith
  rw [hnever, hcond]
  constructor
  · -- against the conduct that takes everywhere
    intro h
    have hall : ∑' s, late b c δ (fun _ => x₀) d (fun _ => True) s =
        ∑ s ∈ range d, δ ^ s * (c * x₀) := by
      rw [tsum_eq_sum (s := range d)]
      · refine sum_congr rfl fun s hs => ?_
        have : Staked d (fun _ => True) s := fun r hr => by
          have := mem_range.1 hs; omega
        simp [late, this]
      · intro s hs
        have : ¬Staked d (fun _ => True) s := fun hst =>
          hst 0 (by have := mem_range.not.1 hs; omega) trivial
        simp [late, this]
    have h2 := h fun _ => True
    rw [hall, ← sum_mul, hgeo, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1] at h2
    have : c * (1 - δ ^ d) * x₀ ≤ b * x₀ := by linarith
    exact le_of_mul_le_mul_right this hx
  · intro h T
    by_cases hT : ∃ r, T r
    · set τ := Nat.find hT
      -- before the first take S honours, and W stakes for d stages from it
      let g : ℕ → ℝ := fun s => if s < τ then δ ^ s * (b * x₀) else
        if s < τ + d then δ ^ s * (c * x₀) else 0
      have hg0 : ∀ s ∉ range (τ + d), g s = 0 := fun s hs => by
        have := mem_range.not.1 hs
        simp only [g]
        rw [ite_eq_right (by omega), ite_eq_right this]
      have hle : ∀ s, late b c δ (fun _ => x₀) d T s ≤ g s := by
        intro s
        have hpc : 0 ≤ δ ^ s * (c * x₀) := by positivity
        have hpb : 0 ≤ δ ^ s * (b * x₀) := by positivity
        have hbc' : δ ^ s * (b * x₀) ≤ δ ^ s * (c * x₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbc.le hx.le) (pow_nonneg hδ0 s)
        simp only [late, g]
        by_cases h3 : s < τ
        · rw [ite_eq_left h3, ite_eq_right (Nat.find_min hT h3)]
          split_ifs
          · exact le_rfl
          · exact hpb
        · rw [ite_eq_right h3]
          by_cases h4 : s < τ + d
          · rw [ite_eq_left h4]
            split_ifs
            · exact le_rfl
            · exact hbc'
            · exact hpc
          · have : ¬Staked d T s := fun hst => hst τ (by omega) (Nat.find_spec hT)
            rw [ite_eq_right h4, ite_eq_right this]
      have hlate0 : ∀ s ∉ range (τ + d), late b c δ (fun _ => x₀) d T s = 0 := fun s hs => by
        have h5 := mem_range.not.1 hs
        have : ¬Staked d T s := fun hst => hst τ (by omega) (Nat.find_spec hT)
        simp only [late]
        rw [ite_eq_right this]
      rw [tsum_eq_sum hlate0]
      refine (sum_le_sum fun s _ => hle s).trans ?_
      have hsum : ∑ s ∈ range (τ + d), g s =
          (1 - δ ^ τ) / (1 - δ) * (b * x₀) + δ ^ τ * ((1 - δ ^ d) / (1 - δ) * (c * x₀)) := by
        rw [sum_range_add, ← hgeo, ← hgeo, sum_mul, sum_mul, mul_sum]
        congr 1
        · refine sum_congr rfl fun s hs => ?_
          simp only [g]
          rw [ite_eq_left (mem_range.1 hs)]
        · refine sum_congr rfl fun s hs => ?_
          have := mem_range.1 hs
          simp only [g]
          rw [ite_eq_right (by omega), ite_eq_left (by omega), pow_add]
          ring
      rw [hsum, show (1 - δ ^ τ) / (1 - δ) * (b * x₀) + δ ^ τ * ((1 - δ ^ d) / (1 - δ) * (c * x₀)) =
        ((1 - δ ^ τ) * b * x₀ + δ ^ τ * (c * (1 - δ ^ d)) * x₀) / (1 - δ) by ring,
        div_le_div_iff_of_pos_right h1]
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (pow_nonneg hδ0 τ)) hx.le
      nlinarith
    · push Not at hT
      have : T = fun _ => False := by funext r; exact propext ⟨hT r, False.elim⟩
      rw [this, hnever]

open Classical in
/-- **Statement 4**, the last sentence. If a take is never seen, W stakes at every stage, and what S has
from taking everywhere exceeds what it has from any conduct that honours a stake at a stage
before `n` that is not zero. -/
theorem never_seen {b c δ : ℝ} {x : ℕ → ℝ} (hδ : 0 < δ) (hbc : b < c) (hx : ∀ s, 0 ≤ x s)
    (T : ℕ → Prop) {n t : ℕ} (ht : t < n) (hT : ¬T t) (hxt : 0 < x t) :
    ∑ s ∈ range n, δ ^ s * ((if T s then c else b) * x s) < ∑ s ∈ range n, δ ^ s * (c * x s) := by
  refine sum_lt_sum (fun s _ => ?_) ⟨t, mem_range.2 ht, ?_⟩
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hx s)) (pow_pos hδ s).le
    split_ifs
    · exact le_rfl
    · exact hbc.le
  · rw [ite_eq_right hT]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hbc hxt) (pow_pos hδ t)

/-! ## Finitely many stages and stages without end -/

/-- The stakes to come after `τ`, up to the stage `N`, tend to the sum without end. -/
theorem to_come_tendsto {δ : ℝ} {x : ℕ → ℝ} (τ : ℕ)
    (hs : Summable fun k => δ ^ (k + 1) * x (τ + 1 + k)) :
    Filter.Tendsto (fun N => ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s) Filter.atTop
      (nhds (∑' k, δ ^ (k + 1) * x (τ + 1 + k))) := by
  have e : ∀ N, ∑ s ∈ Ioc τ N, δ ^ (s - τ) * x s =
      ∑ k ∈ range (N - τ), δ ^ (k + 1) * x (τ + 1 + k) := fun N => by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
      show N + 1 - (τ + 1) = N - τ by omega]
    exact sum_congr rfl fun k _ => by rw [show τ + 1 + k - τ = k + 1 by omega]
  simp only [e]
  exact hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_sub_atTop_nat τ)

end ReadingAndWatching
