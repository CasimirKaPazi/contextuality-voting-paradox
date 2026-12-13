module

public import Mathlib
public import Alignment.LeaderFictitious
public import Alignment.LeaderThree

@[expose] public noncomputable section

/-!
# The leader rule with memory in rounds: components of at most three

*The Leader Rule with Memory as Fictitious Play* (`notes/alignment/leader-rule-fictitious-play.md`),
Proposition 7: when every strong component of the majority relation has at most three members,
the handicaps grow at most as `√t` in rounds, for any number of candidates, any starting scores and
any rule for ties.

The setting is the walk of `LeaderFictitious.lean`. The components are given as `Layers`: a level
for every candidate, such that a candidate of a lower level beats every candidate of a higher one
(level `0` is the top), and every level is either a single candidate or has at most three members
and a weighting with sum one, at least `π0` on each member and zero elsewhere, with margin zero
against each member (the maximal lottery of a cycle of three). No margin between two candidates is
zero.

* `lead_up`: **Proposition 7 (1)**, the lead never passes to a higher level number.
* `run_r`: **Proposition 7 (2)**, while one candidate leads, `r` rises by at most the change of the
  challenger's margin against it, so by at most `2μ`.
* `elig`: **Proposition 7 (3)**.
* `class_phi`, `seg_total`: the bound within a segment led inside one level.
* `total`: the handicaps together rise by at most `(N + 1) D + B t` with `D`, `B` depending on the
  length `k` of the pieces; `layers`: with `k = ⌈√t⌉ + 1`, `U_x(t) ≤ a_x(0) − Z_x(0) + K (√t + 1)`.

Not here: that strong components of at most three members give `Layers` (the maximal lottery of a
cycle of three is `LeaderThree.pc`), and the step from the margins to the maximal lottery.
-/

open Finset

namespace LeaderLayers

open LeaderFictitious LeaderFictitious.Walk LeaderThree

variable {C : Type*} [DecidableEq C] {W : Walk C}

variable [Fintype C]

/-- The components, as levels. -/
structure Layers (W : Walk C) (π0 : ℝ) where
  lvl : C → ℕ
  N : ℕ
  lvl_le : ∀ x, lvl x ≤ N
  up : ∀ x y, lvl x < lvl y → 0 < W.m x y
  cls : ∀ x, (∀ y, lvl y = lvl x → y = x) ∨
    ∃ p : C → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y, lvl y = lvl x → π0 ≤ p y) ∧
      (∀ y, lvl y ≠ lvl x → p y = 0) ∧ (∑ y, p y = 1) ∧
      (∀ z, lvl z = lvl x → ∑ y, p y * W.m y z = 0) ∧
      (∀ a b c d, lvl a = lvl x → lvl b = lvl x → lvl c = lvl x → lvl d = lvl x →
        a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) ∧
      (∀ y, lvl y = lvl x → ∃ y', lvl y' = lvl x ∧ y' ≠ y)

variable (hs : W.Skew) (ht : W.Top) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ)
  (hnz : ∀ x y, x ≠ y → W.m x y ≠ 0)

omit [Fintype C] in
include hs ht in
/-- If the lead changes, the new leader beats the old one. -/
lemma beats_prev (hnz : ∀ x y, x ≠ y → W.m x y ≠ 0) (t : ℕ) (h : W.L (t + 1) ≠ W.L t) :
    0 < W.m (W.L (t + 1)) (W.L t) := by
  rcases lt_trichotomy (W.m (W.L (t + 1)) (W.L t)) 0 with h1 | h1 | h1
  · exact absurd rfl (not_beaten hs ht t h1)
  · exact absurd h1 (hnz _ _ h)
  · exact h1

include hs ht hnz in
/-- **Proposition 7 (1)**: the lead never passes to a lower component. -/
lemma lead_up {π0 : ℝ} (Λ : Layers W π0) (t : ℕ) : Λ.lvl (W.L (t + 1)) ≤ Λ.lvl (W.L t) := by
  by_contra h
  push Not at h
  have hne : W.L (t + 1) ≠ W.L t := fun e => by rw [e] at h; exact lt_irrefl _ h
  have h1 := Λ.up _ _ h
  have h2 := beats_prev hs ht hnz t hne
  rw [hs] at h1; linarith

include hs ht hnz in
lemma lead_up' {π0 : ℝ} (Λ : Layers W π0) (s j : ℕ) : Λ.lvl (W.L (s + j)) ≤ Λ.lvl (W.L s) := by
  induction j with
  | zero => simp
  | succ j ih => exact (lead_up hs ht hnz Λ (s + j)).trans ih

omit [Fintype C] in
include hs ht in
/-- One round of a lead: `r` rises by at most the change of the challenger's margin. -/
lemma run_step (t : ℕ) (h : W.L (t + 1) = W.L t) :
    W.r (t + 1) - W.r t ≤ W.m (W.R (t + 1)) (W.L t) - W.m (W.R t) (W.L t) := by
  have hR1 : W.R (t + 1) ≠ W.L t := by rw [← h]; exact ((ht (t + 1)).1).symm
  have e1 := Z_succ_leader hs t
  have e2 := Z_succ_other t (W.R (t + 1)) hR1
  have h3 := (ht t).2.2 _ hR1
  have hsk := hs (W.L t) (W.R t)
  unfold r; rw [h, e1, e2]; linarith

omit [Fintype C] in
include hs ht in
/-- **Proposition 7 (2)**: while one candidate leads, `r` rises by at most the change of the
challenger's margin against it. -/
lemma run_r (s k : ℕ) {ℓ : C} (hl : ∀ i ≤ k, W.L (s + i) = ℓ) :
    W.r (s + k) - W.r s ≤ W.m (W.R (s + k)) ℓ - W.m (W.R s) ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi => hl i (by omega)
    have hk := hl k (by omega)
    have hk1 := hl (k + 1) (by omega)
    have h2 := run_step hs ht (s + k) (by rw [← add_assoc] at hk1; rw [hk1, hk])
    rw [hk] at h2
    rw [← add_assoc]; linarith

omit [Fintype C] in
/-- Over a lead the handicap of every other candidate rises by half the rise of `r`, and the
leader's does not move. -/
lemma run_h (s k : ℕ) {ℓ : C} (hl : ∀ i ≤ k, W.L (s + i) = ℓ) (x : C) :
    W.handicap (s + k) x = W.handicap s x + if x = ℓ then 0 else (W.r (s + k) - W.r s) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi => hl i (by omega)
    have hk := hl k (by omega)
    have hk1 := hl (k + 1) (by omega)
    rw [← add_assoc] at hk1 ⊢
    simp only [handicap, rise, entryLoss, exitLoss, hk, hk1, ne_eq, h1]
    split_ifs <;> ring

omit [Fintype C] in
include hs ht hμ in
lemma run_h_le (s k : ℕ) {ℓ : C} (hl : ∀ i ≤ k, W.L (s + i) = ℓ) (x : C) :
    W.handicap (s + k) x ≤ W.handicap s x + μ := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ ℓ ℓ)
  rw [run_h s k hl x]
  have h1 := run_r hs ht s k hl
  have h2 := abs_le.1 (hμ (W.R (s + k)) ℓ)
  have h3 := abs_le.1 (hμ (W.R s) ℓ)
  split_ifs <;> linarith

omit [Fintype C] in
include hs ht hμ in
lemma r_le (u j : ℕ) : W.r (u + j) ≤ W.r u + 2 * μ * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := r_rise_le hs ht hμ (u + j)
    rw [← add_assoc]; push_cast; linarith

omit [Fintype C] in
include hs hμ in
lemma Z_ge (u j : ℕ) (x : C) : W.Z u x - μ * j ≤ W.Z (u + j) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (abs_le.1 (inc_le hs hμ (u + j) x)).1
    rw [← add_assoc]; push_cast; linarith

omit [Fintype C] in
include hs ht hμ in
/-- **Proposition 7 (3)**: a candidate that leads at round `u` has deficit at most `2μj` at
round `u + j`. -/
lemma elig (u j : ℕ) : W.deficit (u + j) (W.L u) ≤ 2 * μ * j := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ (W.L u) (W.L u))
  unfold deficit
  split_ifs
  · positivity
  · have h1 := r_le hs ht hμ u j
    have h2 := Z_ge hs hμ u j (W.L u)
    have h3 := le_two_leader ht u
    linarith

/-! ### The weighted handicaps and deficits -/

/-- The handicaps weighted by `p`. -/
def phi (W : Walk C) (p : C → ℝ) (t : ℕ) : ℝ := ∑ x, p x * W.handicap t x

include hs ht in
lemma phi_mono {p : C → ℝ} (hp : ∀ x, 0 ≤ p x) (t : ℕ) : phi W p t ≤ phi W p (t + 1) :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (handicap_mono hs ht t x) (hp x)

include hs ht hμ in
lemma phi_rise {p : C → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (t : ℕ) :
    phi W p (t + 1) ≤ phi W p t + 2 * μ := by
  unfold phi
  have : ∑ x, p x * W.handicap (t + 1) x ≤ ∑ x, (p x * W.handicap t x + 2 * μ * p x) :=
    sum_le_sum fun x _ => by nlinarith [handicap_rise_le hs ht hμ t x, hp x]
  rw [sum_add_distrib, ← mul_sum, hp1] at this
  linarith

include hs ht hμ in
lemma phi_rise' {p : C → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (s j : ℕ) :
    phi W p (s + j) ≤ phi W p s + 2 * μ * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := phi_rise hs ht hμ hp hp1 (s + j)
    rw [← add_assoc]; push_cast; linarith

include hs ht hμ in
/-- Over a lead the weighted handicaps rise by at most `μ`. -/
lemma phi_run {p : C → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (s k : ℕ) {ℓ : C}
    (hl : ∀ i ≤ k, W.L (s + i) = ℓ) : phi W p (s + k) ≤ phi W p s + μ := by
  unfold phi
  have : ∑ x, p x * W.handicap (s + k) x ≤ ∑ x, (p x * W.handicap s x + μ * p x) :=
    sum_le_sum fun x _ => by nlinarith [run_h_le hs ht hμ s k hl x, hp x]
  rw [sum_add_distrib, ← mul_sum, hp1] at this
  linarith

/-- The deficits weighted by `p` (`LeaderThree.wdef`). -/
lemma psi_step (hs : W.Skew) {p : C → ℝ} (t : ℕ) (hk : ∑ y, p y * W.m y (W.L t) = 0) :
    wdef W p (t + 1) - wdef W p t = phi W p (t + 1) - phi W p t := by
  have hU : ∀ y, W.U (t + 1) y = W.U t y + W.m y (W.L t) := fun y => by
    simp [Walk.U, sum_range_succ]
  have e : ∀ u, wdef W p u = phi W p u - ∑ y, p y * W.U u y - ∑ y, p y * W.Z0 y := fun u => by
    unfold wdef phi
    simp only [fun y => identity hs u y, mul_sub, sum_sub_distrib]
    ring
  rw [e, e]
  simp only [hU, mul_add, sum_add_distrib, hk]
  ring

lemma psi_run (hs : W.Skew) {p : C → ℝ} (s j : ℕ)
    (hk : ∀ i < j, ∑ y, p y * W.m y (W.L (s + i)) = 0) :
    wdef W p (s + j) - wdef W p s = phi W p (s + j) - phi W p s := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih fun i hi => hk i (by omega)
    have h2 := psi_step hs (s + j) (hk j (by omega))
    rw [← add_assoc]; linarith

include hs ht hμ hnz in
/-- A piece in which the lead stays within two candidates: the weighted handicaps rise by at
most `4μ`, the lead changing at most once. -/
lemma pair_piece {p : C → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (Q : C → Prop)
    (hQ : ∀ a b c, Q a → Q b → Q c → a = b ∨ a = c ∨ b = c) (s k : ℕ)
    (hl : ∀ i ≤ k, Q (W.L (s + i))) : phi W p (s + k) ≤ phi W p s + 4 * μ := by
  classical
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ (W.L 0) (W.L 0))
  by_cases hc : ∀ i ≤ k, W.L (s + i) = W.L s
  · linarith [phi_run hs ht hμ hp hp1 s k hc]
  · push Not at hc
    have hex : ∃ i, i ≤ k ∧ W.L (s + i) ≠ W.L s := hc
    set i1 := Nat.find hex with hi1
    have hspec := Nat.find_spec hex
    have hmin : ∀ i < i1, W.L (s + i) = W.L s := fun i hi => by
      by_contra h; exact Nat.find_min hex hi ⟨by have := hspec.1; omega, h⟩
    have hpos : i1 ≠ 0 := by
      have h0 : W.L (s + i1) ≠ W.L s := hspec.2
      intro h; rw [h, add_zero] at h0; exact h0 rfl
    obtain ⟨j, hj⟩ : ∃ j, i1 = j + 1 := ⟨i1 - 1, by omega⟩
    set ℓ0 := W.L s
    set ℓ1 := W.L (s + i1)
    have hne : ℓ1 ≠ ℓ0 := hspec.2
    have hj0 : W.L (s + j) = ℓ0 := hmin j (by omega)
    have hbeat : 0 < W.m ℓ1 ℓ0 := by
      have e : s + j + 1 = s + i1 := by omega
      have hne' : W.L (s + j + 1) ≠ W.L (s + j) := by rw [e, hj0]; exact hne
      have := beats_prev hs ht hnz (s + j) hne'
      rwa [e, hj0] at this
    have hafter : ∀ i, i ≤ k - i1 → W.L (s + i1 + i) = ℓ1 := by
      intro i hi
      induction i with
      | zero => simp [ℓ1]
      | succ i ih =>
        have h1 := ih (by omega)
        have hq := hl (i1 + i + 1) (by have := hspec.1; omega)
        have hq0 := hl 0 (by omega)
        have hq1 := hl i1 hspec.1
        simp only [add_zero] at hq0
        rw [← add_assoc, ← add_assoc] at hq
        have hnb : W.L (s + i1 + i + 1) ≠ ℓ0 := by
          apply not_beaten hs ht (s + i1 + i)
          rw [h1, hs]; linarith
        rcases hQ _ _ _ hq hq0 hq1 with h | h | h
        · exact absurd h hnb
        · exact h
        · exact absurd h hne.symm
    have r1 := phi_run hs ht hμ hp hp1 s j (ℓ := ℓ0) fun i hi => hmin i (by omega)
    have r2 := phi_rise hs ht hμ hp hp1 (s + j)
    have r3 := phi_run hs ht hμ hp hp1 (s + i1) (k - i1) (ℓ := ℓ1) fun i hi => hafter i hi
    rw [show s + j + 1 = s + i1 by omega] at r2
    rw [show s + i1 + (k - i1) = s + k by have := hspec.1; omega] at r3
    linarith

variable {π0 : ℝ}

/-- The data of a level of three. -/
def ClassData (Λ : Layers W π0) (x0 : C) (p : C → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ (∀ y, Λ.lvl y = Λ.lvl x0 → π0 ≤ p y) ∧
      (∀ y, Λ.lvl y ≠ Λ.lvl x0 → p y = 0) ∧ (∑ y, p y = 1) ∧
      (∀ z, Λ.lvl z = Λ.lvl x0 → ∑ y, p y * W.m y z = 0) ∧
      (∀ a b c d, Λ.lvl a = Λ.lvl x0 → Λ.lvl b = Λ.lvl x0 → Λ.lvl c = Λ.lvl x0 →
        Λ.lvl d = Λ.lvl x0 → a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) ∧
      (∀ y, Λ.lvl y = Λ.lvl x0 → ∃ y', Λ.lvl y' = Λ.lvl x0 ∧ y' ≠ y)

include hs ht hμ hnz in
/-- Within a segment led inside a level of three, cut into pieces of `k` rounds: the weighted
handicaps rise by at most `4μk + 4μ ⌊τ/k⌋`. -/
lemma class_phi (Λ : Layers W π0) {x0 : C} {p : C → ℝ} (hd : ClassData Λ x0 p) (s τ k : ℕ)
    (hk : 0 < k) (hseg : ∀ i ≤ τ, Λ.lvl (W.L (s + i)) = Λ.lvl x0) :
    phi W p (s + τ) ≤ phi W p s + 4 * μ * k + 4 * μ * ((τ / k : ℕ) : ℝ) := by
  classical
  obtain ⟨hp, hpi, hp0, hp1, hker, h4, _⟩ := hd
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ x0 x0)
  have hkr : ∀ i ≤ τ, ∑ y, p y * W.m y (W.L (s + i)) = 0 := fun i hi => hker _ (hseg i hi)
  have pieces : ∀ j, j * k ≤ τ →
      wdef W p (s + j * k) ≤ max (wdef W p s) (2 * μ * k) + 4 * μ * j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by nlinarith)
      set s' := s + j * k
      have he : s + (j + 1) * k = s' + k := by simp [s']; ring
      rw [he]
      by_cases hel : ∀ y, Λ.lvl y = Λ.lvl x0 → ∃ i ≤ k, W.L (s' + i) = y
      · -- every member led in the piece
        have : wdef W p (s' + k) ≤ 2 * μ * k := by
          unfold wdef
          calc ∑ y, p y * W.deficit (s' + k) y ≤ ∑ y, p y * (2 * μ * k) := by
                refine sum_le_sum fun y _ => ?_
                by_cases hy : Λ.lvl y = Λ.lvl x0
                · obtain ⟨i, hi, hiy⟩ := hel y hy
                  have := elig hs ht hμ (s' + i) (k - i)
                  rw [hiy, show s' + i + (k - i) = s' + k by omega] at this
                  have hk' : (((k - i : ℕ)) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k i
                  exact mul_le_mul_of_nonneg_left (by nlinarith) (hp y)
                · simp [hp0 y hy]
            _ = 2 * μ * k := by rw [← sum_mul, hp1]; ring
        push_cast
        have := le_max_right (wdef W p s) (2 * μ * k)
        nlinarith
      · push Not at hel
        obtain ⟨z, hz, hzl⟩ := hel
        have hQl : ∀ i ≤ k, Λ.lvl (W.L (s' + i)) = Λ.lvl x0 := fun i hi => by
          rw [show s' + i = s + (j * k + i) by simp [s']; ring]
          exact hseg _ (by nlinarith)
        have hpp := pair_piece hs ht hμ hnz hp hp1 (fun y => Λ.lvl y = Λ.lvl x0 ∧ y ≠ z)
          (fun a b c ha hb hc => by
            rcases h4 a b c z ha.1 hb.1 hc.1 hz with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact absurd h ha.2
            · exact Or.inr (Or.inr h)
            · exact absurd h hb.2
            · exact absurd h hc.2) s' k
          (fun i hi => ⟨hQl i hi, hzl i hi⟩)
        have hpsi := psi_run hs (p := p) s' k fun i hi => by
          rw [show s' + i = s + (j * k + i) by simp [s']; ring]; exact hkr _ (by nlinarith)
        push_cast
        linarith
  set j := τ / k
  have hjk : j * k ≤ τ := Nat.div_mul_le_self τ k
  have hrem : τ - j * k ≤ k := by
    have := Nat.mod_lt τ hk
    have := Nat.div_add_mod τ k
    have : τ - j * k = τ % k := by simp [j]; rw [Nat.mul_comm]; omega
    omega
  have h1 := pieces j hjk
  have h2 := psi_run hs (p := p) s (j * k) fun i hi => hkr i (by omega)
  have h3 := phi_rise' hs ht hμ hp hp1 (s + j * k) (τ - j * k)
  rw [show s + j * k + (τ - j * k) = s + τ by omega] at h3
  have h4 : ((τ - j * k : ℕ) : ℝ) ≤ k := by exact_mod_cast hrem
  have h5 := wdef_nonneg ht hp s
  have h6 : max (wdef W p s) (2 * μ * k) ≤ wdef W p s + 2 * μ * k := by
    apply max_le <;> nlinarith [show (0 : ℝ) ≤ k by positivity]
  nlinarith

include hs ht in
/-- In a round led within a level of three, `π0` times the rise of any handicap is at most the
rise of the weighted handicaps. -/
lemma round_share (Λ : Layers W π0) (hπ : 0 < π0) {x0 : C} {p : C → ℝ} (hd : ClassData Λ x0 p) (t : ℕ)
    (h0 : Λ.lvl (W.L t) = Λ.lvl x0) (h1 : Λ.lvl (W.L (t + 1)) = Λ.lvl x0) (x : C) :
    π0 * (W.handicap (t + 1) x - W.handicap t x) ≤ phi W p (t + 1) - phi W p t := by
  classical
  obtain ⟨hp, hpi, hp0, hp1, hker, h4, h2⟩ := hd
  have hmono := fun y => handicap_mono hs ht t y
  have hin : ∀ y, Λ.lvl y = Λ.lvl x0 →
      π0 * (W.handicap (t + 1) y - W.handicap t y) ≤ phi W p (t + 1) - phi W p t := by
    intro y hy
    have e : phi W p (t + 1) - phi W p t = ∑ z, p z * (W.handicap (t + 1) z - W.handicap t z) := by
      unfold phi; rw [← sum_sub_distrib]; simp [mul_sub]
    rw [e]
    have h1 : p y * (W.handicap (t + 1) y - W.handicap t y) ≤
        ∑ z, p z * (W.handicap (t + 1) z - W.handicap t z) :=
      single_le_sum (f := fun z => p z * (W.handicap (t + 1) z - W.handicap t z))
        (fun z _ => mul_nonneg (hp z) (by linarith [hmono z])) (mem_univ y)
    have h3 := hmono y
    nlinarith [hpi y hy]
  by_cases hx : Λ.lvl x = Λ.lvl x0
  · exact hin x hx
  · have hx0 : x ≠ W.L t := fun e => hx (e ▸ h0)
    have hx1 : x ≠ W.L (t + 1) := fun e => hx (e ▸ h1)
    obtain ⟨y, hy, hyL⟩ := h2 (W.L t) h0
    have ex : W.handicap (t + 1) x - W.handicap t x = (W.r (t + 1) - W.r t) / 2 := by
      simp [handicap, rise, entryLoss, exitLoss, hx0, hx1]
    have ey : (W.r (t + 1) - W.r t) / 2 ≤ W.handicap (t + 1) y - W.handicap t y := by
      have := entryLoss_nonneg ht t y
      have := exitLoss_nonneg ht t y
      simp only [handicap, rise, hyL, ne_eq, not_false_eq_true, ite_true]
      linarith
    have := hin y hy
    rw [ex]; nlinarith

include hs ht hμ hnz in
/-- **Within a segment** led inside one level, all handicaps together rise by at most
`n (4μk + 4μ ⌊τ/k⌋)/π0 + nμ`. -/
lemma seg_total (Λ : Layers W π0) (hπ : 0 < π0) (s τ k : ℕ) (hk : 0 < k)
    (hseg : ∀ i ≤ τ, Λ.lvl (W.L (s + i)) = Λ.lvl (W.L s)) :
    ∑ x, (W.handicap (s + τ) x - W.handicap s x) ≤
      Fintype.card C * (4 * μ * k + 4 * μ * ((τ / k : ℕ) : ℝ)) / π0 + Fintype.card C * μ := by
  classical
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ (W.L s) (W.L s))
  have hA : 0 ≤ Fintype.card C * (4 * μ * k + 4 * μ * ((τ / k : ℕ) : ℝ)) / π0 := by positivity
  rcases Λ.cls (W.L s) with hone | ⟨p, hd⟩
  · have hl : ∀ i ≤ τ, W.L (s + i) = W.L s := fun i hi => hone _ (hseg i hi)
    have : ∑ x, (W.handicap (s + τ) x - W.handicap s x) ≤ ∑ _x : C, μ :=
      sum_le_sum fun x _ => by linarith [run_h_le hs ht hμ s τ hl x]
    simp at this; rw [sum_sub_distrib]; linarith
  · have hd' : ClassData Λ (W.L s) p := hd
    have hp := hd.1
    have hp1 := hd.2.2.2.1
    have hph := class_phi hs ht hμ hnz Λ hd' s τ k hk hseg
    have each : ∀ x, π0 * (W.handicap (s + τ) x - W.handicap s x) ≤ phi W p (s + τ) - phi W p s := by
      intro x
      have : ∀ j ≤ τ, π0 * (W.handicap (s + j) x - W.handicap s x) ≤ phi W p (s + j) - phi W p s := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have e : s + (j + 1) = s + j + 1 := by omega
          have h1 := ih (by omega)
          have h2 := round_share hs ht Λ hπ hd' (s + j) (hseg j (by omega))
            (by rw [← e]; exact hseg (j + 1) hj) x
          rw [e]; nlinarith
      exact this τ le_rfl
    have hx : ∀ x, W.handicap (s + τ) x - W.handicap s x ≤
        (4 * μ * k + 4 * μ * ((τ / k : ℕ) : ℝ)) / π0 := by
      intro x
      rw [le_div_iff₀ hπ]; nlinarith [each x]
    calc ∑ x, (W.handicap (s + τ) x - W.handicap s x)
        ≤ ∑ _x : C, (4 * μ * k + 4 * μ * ((τ / k : ℕ) : ℝ)) / π0 := sum_le_sum fun x _ => hx x
      _ = Fintype.card C * (4 * μ * k + 4 * μ * ((τ / k : ℕ) : ℝ)) / π0 := by
          simp [mul_div_assoc]
      _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ Fintype.card C by positivity]

/-- All handicaps together, from round `s` to round `T`. -/
def G (W : Walk C) (s T : ℕ) : ℝ := ∑ x, (W.handicap T x - W.handicap s x)

lemma G_add (a b c : ℕ) : G W a c = G W a b + G W b c := by
  unfold G; rw [← sum_add_distrib]; congr 1; ext x; ring

include hs ht hμ hnz in
/-- **Assembly**: over `m` rounds from `s` the handicaps together rise by at most the number of
levels passed plus one times `D`, plus `n·4μ⌊m/k⌋/π0`. -/
lemma total (Λ : Layers W π0) (hπ : 0 < π0) (k : ℕ) (hk : 0 < k) :
    ∀ m s, G W s (s + m) ≤
      ((Λ.lvl (W.L s) : ℝ) - Λ.lvl (W.L (s + m)) + 1) *
        (Fintype.card C * (4 * μ * k) / π0 + 3 * Fintype.card C * μ) +
      Fintype.card C * (4 * μ * ((m / k : ℕ) : ℝ)) / π0 := by
  classical
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ (W.L 0) (W.L 0))
  have hc : (0 : ℝ) ≤ Fintype.card C := by positivity
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s
    have hD : 0 ≤ Fintype.card C * (4 * μ * k) / π0 + 3 * Fintype.card C * μ := by positivity
    have hlv := lead_up' hs ht hnz Λ s m
    by_cases hall : ∀ i ≤ m, Λ.lvl (W.L (s + i)) = Λ.lvl (W.L s)
    · have h := seg_total hs ht hμ hnz Λ hπ s m k hk hall
      have e := hall m le_rfl
      unfold G; rw [e]
      have : Fintype.card C * (4 * μ * k + 4 * μ * ((m / k : ℕ) : ℝ)) / π0 =
          Fintype.card C * (4 * μ * k) / π0 + Fintype.card C * (4 * μ * ((m / k : ℕ) : ℝ)) / π0 := by
        ring
      nlinarith
    · push Not at hall
      have hex : ∃ i, i ≤ m ∧ Λ.lvl (W.L (s + i)) ≠ Λ.lvl (W.L s) := hall
      set i1 := Nat.find hex with hi1
      have hspec := Nat.find_spec hex
      have hmin : ∀ i < i1, Λ.lvl (W.L (s + i)) = Λ.lvl (W.L s) := fun i hi => by
        by_contra h; exact Nat.find_min hex hi ⟨by have := hspec.1; omega, h⟩
      have hpos : i1 ≠ 0 := by
        have h0 : Λ.lvl (W.L (s + i1)) ≠ Λ.lvl (W.L s) := hspec.2
        intro h; rw [h, add_zero] at h0; exact h0 rfl
      obtain ⟨j, hj⟩ : ∃ j, i1 = j + 1 := ⟨i1 - 1, by omega⟩
      -- the segment up to s + j
      have h1 := seg_total hs ht hμ hnz Λ hπ s j k hk fun i hi => hmin i (by omega)
      -- the round in which the level changes
      have h2 : G W (s + j) (s + i1) ≤ Fintype.card C * (2 * μ) := by
        unfold G
        rw [show s + i1 = s + j + 1 by omega]
        have : ∑ x, (W.handicap (s + j + 1) x - W.handicap (s + j) x) ≤ ∑ _x : C, 2 * μ :=
          sum_le_sum fun x _ => by linarith [handicap_rise_le hs ht hμ (s + j) x]
        simpa using this
      -- the rest, by induction
      have h3 := ih (m - i1) (by omega) (s + i1)
      rw [show s + i1 + (m - i1) = s + m by have := hspec.1; omega] at h3
      have hlv1 : Λ.lvl (W.L (s + i1)) + 1 ≤ Λ.lvl (W.L s) := by
        have h1 := lead_up' hs ht hnz Λ s i1
        have h2 : Λ.lvl (W.L (s + i1)) ≠ Λ.lvl (W.L s) := hspec.2
        omega
      have hlv1' : ((Λ.lvl (W.L (s + i1)) : ℕ) : ℝ) + 1 ≤ Λ.lvl (W.L s) := by exact_mod_cast hlv1
      have hdiv : ((j / k : ℕ) : ℝ) + ((m - i1) / k : ℕ) ≤ ((m / k : ℕ) : ℝ) := by
        have := Nat.div_add_div_le_add_div (x := j) (y := m - i1) (z := k)
        have h' : (j + (m - i1)) / k ≤ m / k := Nat.div_le_div_right (by have := hspec.1; omega)
        exact_mod_cast this.trans h'
      have hlvT : ((Λ.lvl (W.L (s + m)) : ℕ) : ℝ) ≤ Λ.lvl (W.L (s + i1)) := by
        have := lead_up' hs ht hnz Λ (s + i1) (m - i1)
        rw [show s + i1 + (m - i1) = s + m by have := hspec.1; omega] at this
        exact_mod_cast this
      rw [G_add s (s + j) (s + m), G_add (s + j) (s + i1) (s + m)]
      have h1' : G W s (s + j) ≤ Fintype.card C * (4 * μ * k + 4 * μ * ((j / k : ℕ) : ℝ)) / π0 +
          Fintype.card C * μ := h1
      have e1 : Fintype.card C * (4 * μ * k + 4 * μ * ((j / k : ℕ) : ℝ)) / π0 =
          Fintype.card C * (4 * μ * k) / π0 + Fintype.card C * (4 * μ * ((j / k : ℕ) : ℝ)) / π0 := by
        ring
      have e2 : Fintype.card C * (4 * μ * ((j / k : ℕ) : ℝ)) / π0 +
          Fintype.card C * (4 * μ * (((m - i1) / k : ℕ) : ℝ)) / π0 ≤
          Fintype.card C * (4 * μ * ((m / k : ℕ) : ℝ)) / π0 := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hπ.le
        have := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ Fintype.card C * (4 * μ))
        nlinarith
      have e3 : ((Λ.lvl (W.L (s + i1)) : ℝ) - Λ.lvl (W.L (s + m)) + 1) *
          (Fintype.card C * (4 * μ * k) / π0 + 3 * Fintype.card C * μ) +
          (Fintype.card C * (4 * μ * k) / π0 + 3 * Fintype.card C * μ) ≤
          ((Λ.lvl (W.L s) : ℝ) - Λ.lvl (W.L (s + m)) + 1) *
          (Fintype.card C * (4 * μ * k) / π0 + 3 * Fintype.card C * μ) := by
        have := mul_nonneg (sub_nonneg.2 hlv1') hD
        nlinarith
      linarith

omit [Fintype C] in
include hs ht in
lemma handicap_mono' (s j : ℕ) (x : C) : W.handicap s x ≤ W.handicap (s + j) x := by
  induction j with
  | zero => simp
  | succ j ih => exact ih.trans (handicap_mono hs ht (s + j) x)

include hs ht hμ hnz in
/-- **Proposition 7**: with components of at most three, `U_x(t) ≤ a_x(0) − Z_x(0) + K (√t + 1)`
for every candidate and every round, with `K` independent of the starting scores. -/
theorem layers (Λ : Layers W π0) (hπ : 0 < π0) :
    ∃ K, ∀ (T : ℕ) (x : C),
      W.U T x ≤ W.handicap 0 x - W.Z0 x + K * (Real.sqrt T + 1) := by
  classical
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ (W.L 0) (W.L 0))
  set c : ℝ := (Fintype.card C : ℝ) with hc_def
  have hc : 0 ≤ c := by positivity
  set N : ℝ := (Λ.N : ℝ) with hN_def
  have hN : 0 ≤ N := by positivity
  refine ⟨(N + 1) * (8 * c * μ / π0 + 3 * c * μ) + 4 * c * μ / π0, fun T x => ?_⟩
  set k : ℕ := ⌈Real.sqrt T⌉₊ + 1
  have hk : 0 < k := by omega
  have hsq : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hk1 : (k : ℝ) ≤ Real.sqrt T + 2 := by
    have := Nat.ceil_lt_add_one hsq
    simp only [k]; push_cast; linarith
  have hk2 : Real.sqrt T ≤ k := by
    have := Nat.le_ceil (Real.sqrt T)
    simp only [k]; push_cast; linarith
  have hq : ((T / k : ℕ) : ℝ) ≤ Real.sqrt T := by
    have h1 : ((T / k : ℕ) : ℝ) * k ≤ T := by exact_mod_cast Nat.div_mul_le_self T k
    have h2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by positivity)
    have h3 : (0 : ℝ) ≤ ((T / k : ℕ) : ℝ) := by positivity
    by_contra h
    push Not at h
    have h4 : 0 < ((T / k : ℕ) : ℝ) := lt_of_le_of_lt hsq h
    have h5 : ((T / k : ℕ) : ℝ) * Real.sqrt T ≤ ((T / k : ℕ) : ℝ) * k :=
      mul_le_mul_of_nonneg_left hk2 h3
    have h6 : ((T / k : ℕ) : ℝ) * Real.sqrt T ≤ Real.sqrt T * Real.sqrt T := by linarith
    rcases eq_or_lt_of_le hsq with h7 | h7
    · have hT : (T : ℝ) = 0 := by rw [← h2, ← h7]; ring
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    · have := (mul_lt_mul_iff_left₀ h7).2 h
      linarith
  have htot := total hs ht hμ hnz Λ hπ k hk T 0
  simp only [zero_add] at htot
  have hlv : ((Λ.lvl (W.L 0) : ℕ) : ℝ) - Λ.lvl (W.L T) + 1 ≤ N + 1 := by
    have := Λ.lvl_le (W.L 0)
    have : ((Λ.lvl (W.L 0) : ℕ) : ℝ) ≤ N := by rw [hN_def]; exact_mod_cast this
    have : (0 : ℝ) ≤ Λ.lvl (W.L T) := by positivity
    linarith
  have hD : 0 ≤ c * (4 * μ * k) / π0 + 3 * c * μ := by positivity
  have hG : G W 0 T ≤ (N + 1) * (c * (4 * μ * k) / π0 + 3 * c * μ) +
      c * (4 * μ * ((T / k : ℕ) : ℝ)) / π0 := by
    have := mul_le_mul_of_nonneg_right hlv hD
    linarith
  -- the handicap of x rises by at most the total
  have hx : W.handicap T x - W.handicap 0 x ≤ G W 0 T := by
    unfold G
    exact single_le_sum (f := fun y => W.handicap T y - W.handicap 0 y)
      (fun y _ => by have := handicap_mono' hs ht 0 T y; simp at this; linarith) (mem_univ x)
  have hU := identity hs T x
  have hd := deficit_nonneg ht T x
  -- the bound in terms of √T
  have b1 : c * (4 * μ * k) / π0 ≤ 8 * c * μ / π0 * (Real.sqrt T + 1) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hπ]
    have : 0 ≤ c * μ := mul_nonneg hc hμ0
    nlinarith
  have b2 : c * (4 * μ * ((T / k : ℕ) : ℝ)) / π0 ≤ 4 * c * μ / π0 * (Real.sqrt T + 1) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hπ]
    have : 0 ≤ c * μ := mul_nonneg hc hμ0
    nlinarith
  have b3 : 3 * c * μ ≤ 3 * c * μ * (Real.sqrt T + 1) := by
    have : 0 ≤ c * μ := mul_nonneg hc hμ0
    nlinarith
  have b4 : (N + 1) * (c * (4 * μ * k) / π0 + 3 * c * μ) ≤
      (N + 1) * ((8 * c * μ / π0 + 3 * c * μ) * (Real.sqrt T + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

end LeaderLayers
