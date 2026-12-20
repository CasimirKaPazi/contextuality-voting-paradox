module

public import Mathlib
public import Alignment.LeaderThree
public import Alignment.LeaderVariants
public import Alignment.LeaderLayers

@[expose] public noncomputable section

/-!
# Bounds on the loss from rankings

*Bounds on the Loss from Rankings* (`notes/alignment/bounds-on-the-loss.md`), Lemma 1 (the upper
half), Proposition 2 with its family, Corollary 3 and Proposition 4.

The setting: voters `V` with utilities `u v x` between 0 and 1, `cnt u b x` the number who
strictly prefer `b` to `x`, a lottery `p`, and `lossAgainst u p b`, the total over voters of the
utility of `b` less the expected utility under `p`. The note's loss per voter is this divided by
the number of voters, for the `b` with the largest total.

* `lemma1`: **Lemma 1**, the loss against `b` is at most `Σ_x p_x · cnt b x`. The other half, that
  the bound is approached by some utilities that fit the rankings, is in `WindowMemory.lean`, with
  Proposition 5.
* `prop2`, `prop2_maximal`: **Proposition 2**, the loss against `b` is at most
  `(n (1 − p_b) + Σ_x p_x (cnt b x − cnt x b))/2`, and so at most `n/2` for a lottery against
  which no candidate has a positive margin. `sharp`: the family of `k + 1` and `k` voters, where
  the sure `c` is maximal and loses `k − (k + 1) ε` against `b`.
* `base_three`: **Corollary 3**, for the walk of `LeaderFictitious.lean` on the margins of the
  utilities, with three candidates in a cycle (`LeaderThree.Cycle`): the loss of the leaders'
  lottery after `t` rounds is at most `n/2 + K (√t + 1)/t`. From `prop2` and `LeaderThree.three`.
* `base_small`: **Corollary 3** for any number of candidates, with no margin zero and every
  strong component of the majority relation of at most three members (`LeaderLayers.comp`): the
  loss of the leaders' lottery (`LeaderLayers.freq`) after `t ≥ 1` rounds is at most
  `n/2 + K/√t`. From `prop2` and `LeaderLayers.small_components_rate`.
* `tally_S`, `tally_next`, `never_S`, `S_condorcet`, `uf_fits`, `total_x`, `loss_latest`:
  **Proposition 4**, for `k = n + 5` voters (so `k ≥ 5`): at every poll led by `x_j`, `S` has
  `k − 2` approvals under the leader rule (`LeaderVariants.tally`) and `x_{j+1}` has `k − 1`; a
  play in which each leader has the highest tally at the previous poll, with any rule for ties,
  never reaches `S` from a poll led by some `x_j`; `S` beats every `x_j` by `k − 4`; the utilities
  fit the rankings; and every lottery on the `x_j` loses `k (1 − η) − 2` in total against `S`.

Differences from the note. Corollary 3 is stated for the margins of utilities with strict
preferences counted, which is how the walk's margins arise; the continuous-time half of the
corollary is not here, since continuous time is not formalised. For any number of candidates
(`base_small`) the hypothesis that no margin is zero is added, as in Proposition 7 of *The Leader
Rule with Memory as Fictitious Play*, and the term is `K/√t`, which is of the same order as the
note's `C (√t + 1)/t` (equal up to the constant for t ≥ 1).

-/

open Finset

namespace LossBounds

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

/-- The number of voters who strictly prefer `b` to `x`. -/
def cnt (u : V → C → ℝ) (b x : C) : ℕ := (univ.filter fun v => u v x < u v b).card

/-- The total loss against `b` of the lottery `p`: the sum over voters of the utility of `b`
less the expected utility under `p`. Divided by the number of voters it is the note's loss when
`b` has the largest total. -/
def lossAgainst (u : V → C → ℝ) (p : C → ℝ) (b : C) : ℝ :=
  ∑ v, (u v b - ∑ x, p x * u v x)

omit [DecidableEq C] in
lemma lossAgainst_eq (u : V → C → ℝ) {p : C → ℝ} (hp1 : ∑ x, p x = 1) (b : C) :
    lossAgainst u p b = ∑ x, p x * ∑ v, (u v b - u v x) := by
  unfold lossAgainst
  have : ∀ v, u v b - ∑ x, p x * u v x = ∑ x, p x * (u v b - u v x) := fun v => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
  simp only [this, mul_sum]
  exact sum_comm

omit [DecidableEq C] in
/-- **Lemma 1**, the upper half: the loss against `b` is at most the expected number of voters
who prefer `b` to the drawn candidate. -/
theorem lemma1 {u : V → C → ℝ} (hu0 : ∀ v x, 0 ≤ u v x) (hu1 : ∀ v x, u v x ≤ 1) {p : C → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (b : C) :
    lossAgainst u p b ≤ ∑ x, p x * (cnt u b x : ℝ) := by
  rw [lossAgainst_eq u hp1]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp0 x)
  unfold cnt
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun v _ => ?_
  split_ifs with h
  · push_cast; linarith [hu0 v x, hu1 v b]
  · push Not at h; push_cast; linarith

omit [DecidableEq C] [Fintype C] in
lemma cnt_add_le (u : V → C → ℝ) (b x : C) : cnt u b x + cnt u x b ≤ Fintype.card V := by
  classical
  unfold cnt
  rw [← card_union_of_disjoint (disjoint_filter.2 fun v _ h1 h2 => lt_asymm h1 h2)]
  exact card_le_univ _

/-- **Proposition 2**: the loss against `b` is at most half of `n (1 − p_b)` plus the margin of
`b` against `p`. -/
theorem prop2 {u : V → C → ℝ} (hu0 : ∀ v x, 0 ≤ u v x) (hu1 : ∀ v x, u v x ≤ 1) {p : C → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (b : C) :
    lossAgainst u p b ≤ ((Fintype.card V : ℝ) * (1 - p b) +
      ∑ x, p x * ((cnt u b x : ℝ) - cnt u x b)) / 2 := by
  have h1 := lemma1 hu0 hu1 hp0 hp1 b
  have hbb : cnt u b b = 0 := by simp [cnt]
  have key : ∀ x, x ≠ b → p x * (cnt u b x : ℝ) ≤
      (p x * Fintype.card V + p x * ((cnt u b x : ℝ) - cnt u x b)) / 2 := by
    intro x _
    have := cnt_add_le u b x
    have h : ((cnt u b x : ℝ) + cnt u x b) ≤ Fintype.card V := by exact_mod_cast this
    nlinarith [hp0 x]
  have hsum : ∑ x, p x * (cnt u b x : ℝ) ≤
      ∑ x, (if x = b then 0 else (p x * Fintype.card V + p x * ((cnt u b x : ℝ) - cnt u x b)) / 2) := by
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · subst h; simp [hbb]
    · exact key x h
  have hR : ∑ x, (if x = b then 0 else (p x * Fintype.card V + p x * ((cnt u b x : ℝ) - cnt u x b)) / 2)
      = ((Fintype.card V : ℝ) * (1 - p b) + ∑ x, p x * ((cnt u b x : ℝ) - cnt u x b)) / 2 := by
    rw [sum_ite, sum_const_zero, zero_add, ← sum_div, sum_add_distrib, ← sum_mul]
    have e1 : ∑ x ∈ univ.filter (fun x => ¬ x = b), p x = 1 - p b := by
      rw [← hp1, ← sum_filter_add_sum_filter_not univ (fun x => x = b)]
      simp [filter_eq']
    have e2 : ∑ x ∈ univ.filter (fun x => ¬ x = b), p x * ((cnt u b x : ℝ) - cnt u x b)
        = ∑ x, p x * ((cnt u b x : ℝ) - cnt u x b) := by
      rw [← sum_filter_add_sum_filter_not univ (fun x => x = b)]
      simp [filter_eq', hbb]
    rw [e1, e2]; ring
  linarith

/-- **Proposition 2** for a maximal lottery: if no candidate has a positive margin against `p`,
the loss against every candidate is at most half the number of voters. -/
theorem prop2_maximal {u : V → C → ℝ} (hu0 : ∀ v x, 0 ≤ u v x) (hu1 : ∀ v x, u v x ≤ 1)
    {p : C → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmax : ∀ b, ∑ x, p x * ((cnt u b x : ℝ) - cnt u x b) ≤ 0) (b : C) :
    lossAgainst u p b ≤ (Fintype.card V : ℝ) / 2 := by
  have h := prop2 hu0 hu1 hp0 hp1 b
  have := hmax b
  have : 0 ≤ (Fintype.card V : ℝ) * p b := mul_nonneg (Nat.cast_nonneg _) (hp0 b)
  linarith

/-! ### The family of Proposition 2 -/

section Sharp

/-- `k + 1` voters (`inl`) value `c` (`true`) at 1 and `b` (`false`) at `1 − ε`; `k` voters
(`inr`) value `c` at 0 and `b` at 1. -/
def uSharp (ε : ℝ) : Fin (k + 1) ⊕ Fin k → Bool → ℝ
  | Sum.inl _, c => if c then 1 else 1 - ε
  | Sum.inr _, c => if c then 0 else 1

/-- The sure `c`. -/
def pc (x : Bool) : ℝ := if x then 1 else 0

lemma cnt_sharp_bc {k : ℕ} {ε : ℝ} (hε : 0 < ε) : cnt (uSharp (k := k) ε) false true = k := by
  unfold cnt
  rw [card_filter, Fintype.sum_sum_type]
  simp [uSharp, hε.le]

lemma cnt_sharp_cb {k : ℕ} {ε : ℝ} (hε : 0 < ε) : cnt (uSharp (k := k) ε) true false = k + 1 := by
  unfold cnt
  rw [card_filter, Fintype.sum_sum_type]
  simp [uSharp, hε]

/-- **Proposition 2 is sharp**: the sure `c` is a maximal lottery, and its loss against `b` is
`k − (k + 1) ε` in total over `2k + 1` voters, which divided by `2k + 1` tends to one half. -/
theorem sharp {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (∀ y, ∑ x, pc x * ((cnt (uSharp (k := k) ε) y x : ℝ) - cnt (uSharp (k := k) ε) x y) ≤ 0) ∧
    lossAgainst (uSharp (k := k) ε) pc false = k - (k + 1) * ε := by
  refine ⟨fun y => ?_, ?_⟩
  · cases y
    · simp [pc, cnt_sharp_bc hε, cnt_sharp_cb hε]
    · simp [pc]
  · unfold lossAgainst
    rw [Fintype.sum_sum_type]
    simp [uSharp, pc]
    ring

end Sharp

/-! ### Corollary 3: the base play with three candidates -/

section Base

open LeaderFictitious LeaderFictitious.Walk LeaderThree

/-- The lottery of the leaders of the first `t` rounds. -/
def freq (W : Walk (Fin 3)) (t : ℕ) (x : Fin 3) : ℝ :=
  ((range t).filter fun s => W.L s = x).card / t

/-- **Corollary 3.** Let the walk run on the margins of utilities between 0 and 1 for three
candidates that form a cycle. Then the loss of the leaders' lottery after `t ≥ 1` rounds,
against every candidate, is at most half the number of voters plus `K (√t + 1)/t`. -/
theorem base_three {V : Type*} [Fintype V] {u : V → Fin 3 → ℝ} (hu0 : ∀ v x, 0 ≤ u v x)
    (hu1 : ∀ v x, u v x ≤ 1) {W : Walk (Fin 3)}
    (hm : ∀ x y, W.m x y = (cnt u x y : ℝ) - cnt u y x) (ht : W.Top) (hc : Cycle W) :
    ∃ K : ℝ, ∀ t : ℕ, 1 ≤ t → ∀ b, lossAgainst u (freq W t) b ≤
      (Fintype.card V : ℝ) / 2 + K * (Real.sqrt t + 1) / t := by
  have hs : W.Skew := fun x y => by rw [hm, hm]; ring
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ x y, |W.m x y| ≤ μ :=
    ⟨∑ x, ∑ y, |W.m x y|, fun x y =>
      (single_le_sum (f := fun y => |W.m x y|) (fun _ _ => abs_nonneg _) (mem_univ y)).trans
        (single_le_sum (f := fun x => ∑ y, |W.m x y|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (mem_univ x))⟩
  obtain ⟨K, hK⟩ := three hs ht hc hμ
  refine ⟨K / 2, fun t ht1 b => ?_⟩
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hp0 : ∀ x, 0 ≤ freq W t x := fun x => by unfold freq; positivity
  have hp1 : ∑ x, freq W t x = 1 := by
    unfold freq
    rw [← sum_div, div_eq_one_iff_eq htpos.ne']
    have := card_eq_sum_card_fiberwise (s := range t) (t := univ) (f := W.L) (fun _ _ => mem_univ _)
    rw [card_range] at this
    exact_mod_cast this.symm
  have h2 := prop2 hu0 hu1 hp0 hp1 b
  have hU : ∑ x, freq W t x * ((cnt u b x : ℝ) - cnt u x b) = W.U t b / t := by
    rw [U_eq_freq, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [hm]; unfold freq; ring
  have h3 := hK t b
  have hpb := hp0 b
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  rw [hU] at h2
  have h4 : W.U t b / t ≤ K * (Real.sqrt t + 1) / t := div_le_div_of_nonneg_right h3 htpos.le
  have h5 : (Fintype.card V : ℝ) * (1 - freq W t b) ≤ Fintype.card V := by nlinarith
  have : K / 2 * (Real.sqrt t + 1) / t = (K * (Real.sqrt t + 1) / t) / 2 := by ring
  rw [this]
  linarith

/-- **Corollary 3** for any number of candidates. Let the walk run on the margins of utilities
between 0 and 1, with no margin zero and every strong component of the majority relation of at
most three members. Then the loss of the leaders' lottery after `t ≥ 1` rounds, against every
candidate, is at most half the number of voters plus `K/√t`. From `prop2` and
`LeaderLayers.small_components_rate`. -/
theorem base_small {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] {u : V → C → ℝ}
    (hu0 : ∀ v x, 0 ≤ u v x) (hu1 : ∀ v x, u v x ≤ 1) {W : Walk C}
    (hm : ∀ x y, W.m x y = (cnt u x y : ℝ) - cnt u y x) (ht : W.Top)
    (hnz : ∀ x y, x ≠ y → W.m x y ≠ 0) (hcomp : ∀ x, (LeaderLayers.comp W x).card ≤ 3) :
    ∃ K : ℝ, ∀ t : ℕ, 1 ≤ t → ∀ b, lossAgainst u (LeaderLayers.freq W t) b ≤
      (Fintype.card V : ℝ) / 2 + K / Real.sqrt t := by
  have hs : W.Skew := fun x y => by rw [hm, hm]; ring
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ x y, |W.m x y| ≤ μ :=
    ⟨∑ x, ∑ y, |W.m x y|, fun x y =>
      (single_le_sum (f := fun y => |W.m x y|) (fun _ _ => abs_nonneg _) (mem_univ y)).trans
        (single_le_sum (f := fun x => ∑ y, |W.m x y|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (mem_univ x))⟩
  obtain ⟨K, hK⟩ := LeaderLayers.small_components_rate hs ht hμ hnz hcomp
  refine ⟨K / 2, fun t ht1 b => ?_⟩
  obtain ⟨hp0, hp1⟩ := LeaderLayers.freq_lot (W := W) t ht1
  have h2 := prop2 hu0 hu1 hp0 hp1 b
  have hU : ∑ x, LeaderLayers.freq W t x * ((cnt u b x : ℝ) - cnt u x b) =
      ∑ y, LeaderLayers.freq W t y * W.m b y :=
    sum_congr rfl fun x _ => by rw [hm]
  rw [hU] at h2
  have h3 := hK t ht1 b
  have hpb := hp0 b
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h5 : (Fintype.card V : ℝ) * (1 - LeaderLayers.freq W t b) ≤ Fintype.card V := by nlinarith
  have : K / 2 / Real.sqrt t = (K / Real.sqrt t) / 2 := by ring
  rw [this]
  linarith

end Base

/-! ### Proposition 4: the play without memory -/

section Latest

open LeaderVariants StrategyLottery

variable {n : ℕ}

/-- The place of a candidate `d` steps below a voter's favourite, with `S` in third place. -/
def rk (d : ℕ) : ℕ := if d = 0 then 0 else if d = 1 then 1 else d + 1

/-- The family: `k = n + 5` voters `i` and candidates `some j` (`x_j`) and `none` (`S`); voter
`i` ranks `x_i, x_{i−1}, S, x_{i−2}, …, x_{i+1}`. -/
def rf (i : Fin (n + 5)) : Option (Fin (n + 5)) → ℕ
  | none => 2
  | some j => rk (i - j).val

/-- Utilities that fit the family: 1 for the first two, `1 − η` for `S`, 0 for the rest. -/
def uf (η : ℝ) (i : Fin (n + 5)) : Option (Fin (n + 5)) → ℝ
  | none => 1 - η
  | some j => if (i - j).val ≤ 1 then 1 else 0

lemma card_shift (j : Fin (n + 5)) (P : Fin (n + 5) → Prop) [DecidablePred P] :
    (univ.filter fun i => P (i - j)).card = (univ.filter P).card := by
  refine card_nbij' (fun i => i - j) (fun a => a + j) (fun i hi => by simpa using hi)
    (fun a ha => by simpa using ha) (fun i _ => by simp) (fun a _ => by simp)

lemma card_val_ge2 : (univ.filter fun a : Fin (n + 5) => 2 ≤ a.val).card = n + 3 := by
  have h : (univ.filter fun a : Fin (n + 5) => 2 ≤ a.val).map Fin.valEmbedding =
      Finset.Ico 2 (n + 5) := by
    ext d; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨d, h2⟩, h1, rfl⟩
  rw [← card_map, h]; simp

lemma card_val_le1 : (univ.filter fun a : Fin (n + 5) => a.val ≤ 1).card = 2 := by
  have h : (univ.filter fun a : Fin (n + 5) => a.val ≤ 1).map Fin.valEmbedding =
      Finset.range 2 := by
    ext d; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · intro h1; exact ⟨⟨d, by omega⟩, by simp; omega, rfl⟩
  rw [← card_map, h]; simp

lemma card_ne0 : (univ.filter fun a : Fin (n + 5) => a ≠ 0).card = n + 4 := by
  rw [filter_ne' univ (0 : Fin (n + 5)), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- At every poll led by `x_j`, `S` has `k − 2` approvals. -/
theorem tally_S (j : Fin (n + 5)) (R : Option (Fin (n + 5))) :
    tally rf (some j) R none = n + 3 := by
  rw [tally_other _ _ _ _ (by simp)]
  have : ∀ i : Fin (n + 5), (rf i none < rf i (some j)) ↔ 2 ≤ (i - j).val := by
    intro i; simp only [rf, rk]; split_ifs <;> omega
  simp only [this]
  rw [card_shift j (fun a => 2 ≤ a.val), card_val_ge2]

/-- At every poll led by `x_j`, `x_{j+1}` has `k − 1` approvals. -/
theorem tally_next (j : Fin (n + 5)) (R : Option (Fin (n + 5))) :
    tally rf (some j) R (some (j + 1)) = n + 4 := by
  rw [tally_other _ _ _ _ (by simp)]
  have : ∀ i : Fin (n + 5), (rf i (some (j + 1)) < rf i (some j)) ↔ (i - j) ≠ 0 := by
    intro i
    have e : i - (j + 1) = (i - j) - 1 := by abel
    simp only [rf, e]
    generalize i - j = a
    rw [Fin.coe_sub_one]
    by_cases ha : a = 0
    · subst ha; simp [rk]
    · simp only [ha, ite_false, ne_eq, not_false_eq_true, iff_true]
      have : a.val ≠ 0 := fun h => ha (Fin.ext h)
      unfold rk; split_ifs <;> omega
  simp only [this]
  rw [card_shift j (fun a => a ≠ 0), card_ne0]

/-- **Proposition 4**, the play: if every round's leader has the highest tally at the previous
poll (with any rule for ties) and the first leader is some `x_j`, `S` never leads. -/
theorem never_S (L R : ℕ → Option (Fin (n + 5)))
    (hnext : ∀ t x, tally rf (L t) (R t) x ≤ tally rf (L t) (R t) (L (t + 1)))
    (h0 : L 0 ≠ none) : ∀ t, L t ≠ none := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ih
    intro h
    have h1 := hnext t (some (j + 1))
    rw [h, hj, tally_S, tally_next] at h1
    omega

/-- `S` is the Condorcet winner: it beats every `x_j` by `k − 4`. -/
theorem S_condorcet (j : Fin (n + 5)) : mg rf none (some j) = (n + 1 : ℤ) := by
  unfold mg
  have h1 : ∀ i : Fin (n + 5), (rf i none < rf i (some j)) ↔ 2 ≤ (i - j).val := by
    intro i; simp only [rf, rk]; split_ifs <;> omega
  have h2 : ∀ i : Fin (n + 5), (rf i (some j) < rf i none) ↔ (i - j).val ≤ 1 := by
    intro i; simp only [rf, rk]; split_ifs <;> omega
  simp only [h1, h2]
  rw [card_shift j (fun a => 2 ≤ a.val), card_shift j (fun a => a.val ≤ 1), card_val_ge2,
    card_val_le1]
  push_cast; ring

/-- The utilities fit the rankings: a voter who ranks one candidate above another values it at
least as much. -/
theorem uf_fits {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (i : Fin (n + 5)) (x y : Option (Fin (n + 5)))
    (h : rf i x < rf i y) : uf η i y ≤ uf η i x := by
  cases x <;> cases y <;> simp only [rf, uf, rk] at h ⊢ <;> (try split_ifs at h ⊢) <;>
    linarith

/-- The totals: `k (1 − η)` for `S` and 2 for every `x_j`. -/
theorem total_x (η : ℝ) (j : Fin (n + 5)) : ∑ i, uf η i (some j) = 2 := by
  simp only [uf]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [card_shift j (fun a => a.val ≤ 1), card_val_le1]; norm_num

/-- **Proposition 4**, the loss: every lottery on the `x_j` loses `k (1 − η) − 2` in total
against `S`, that is `1 − η − 2/k` per voter, while `S` is the Condorcet winner. -/
theorem loss_latest (η : ℝ) {q : Option (Fin (n + 5)) → ℝ} (hq1 : ∑ x, q x = 1) (hqS : q none = 0) :
    lossAgainst (uf η) q none = (n + 5) * (1 - η) - 2 := by
  rw [lossAgainst_eq _ hq1]
  rw [Fintype.sum_option, hqS, zero_mul, zero_add]
  have : ∀ j, q (some j) * ∑ i, (uf η i none - uf η i (some j)) = q (some j) * ((n + 5) * (1 - η) - 2) := by
    intro j
    rw [sum_sub_distrib, total_x]
    simp [uf]
    left; ring
  simp only [this, ← sum_mul]
  have h1 : ∑ j, q (some j) = 1 := by rw [Fintype.sum_option, hqS, zero_add] at hq1; exact hq1
  rw [h1, one_mul]

end Latest

end LossBounds
