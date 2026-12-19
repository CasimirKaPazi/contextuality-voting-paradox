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

Strong components, without `Layers` as a hypothesis. `Reach W x y`: `x` reaches `y` by a chain
of majority defeats; `Same`, `comp W x`: the strong component; `level W x`: the number of
candidates above the component of `x`.

* `level_eq_iff`, `level_up`: with no margin zero, two candidates have the same level exactly when
  they lie in one component, and a candidate of a lower level beats every candidate of a higher
  one.
* `beats_in`: a member of a component of two or more beats some member of it; so no component
  has exactly two members, and one of three is a cycle `a → b → c → a`, whose lottery
  `cyc W a b c` (weights `m b c`, `m c a`, `m a b`, normalised) has margin zero against each
  member (`cycle_data`).
* `layers_of_comp`: with no margin zero and every component of at most three members (`comp W x`
  of card at most three) there is `π0 > 0`, the least weight in these lotteries, with
  `Layers W π0`. `small_components`: **Proposition 7** with these hypotheses alone.
* `freq W t`: the lottery of the past leaders at round `t` (`freq_lot`); `margin_freq`: the
  margin of `x` against it is `U_x(t)/t`; `rate_of_bound`: a bound `U_x(t) ≤ b_x + K(√t + 1)`
  gives margins at most `K'/√t` from the first round on. `small_components_rate`,
  `three_rate`: **the closing clauses of Propositions 7 and 6**, in this form.

Not here: that the frequencies approach the maximal lottery in distance at the rate `1/√t`. What
is proved is that every margin against them is at most a constant times `1/√t`, so that every
limit point of the frequencies is a maximal lottery (all margins against it at most zero); a
rate in distance would need in addition a bound of the distance from the maximal lottery by the
largest margin (an error bound for the linear programme), which is not set up.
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

/-! ### Strong components of at most three give `Layers` -/

section Components

/-- `x` reaches `y` by a chain of majority defeats (`x` beats the next, and so on). -/
def Reach (W : Walk C) : C → C → Prop := Relation.ReflTransGen fun x y => 0 < W.m x y

/-- `x` and `y` lie in the same strong component. -/
def Same (W : Walk C) (x y : C) : Prop := Reach W x y ∧ Reach W y x

omit [DecidableEq C] [Fintype C] in
lemma reach_of_beats {x y : C} (h : 0 < W.m x y) : Reach W x y := Relation.ReflTransGen.single h

omit [DecidableEq C] [Fintype C] in
lemma Same.symm {x y : C} (h : Same W x y) : Same W y x := ⟨h.2, h.1⟩

omit [DecidableEq C] [Fintype C] in
lemma Same.trans {x y z : C} (h : Same W x y) (h' : Same W y z) : Same W x z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

omit [DecidableEq C] [Fintype C] in
include hs hnz in
lemma tourn {x y : C} (hxy : x ≠ y) : 0 < W.m x y ∨ 0 < W.m y x := by
  rcases lt_trichotomy (W.m x y) 0 with h | h | h
  · right; rw [hs]; linarith
  · exact absurd h (hnz x y hxy)
  · left; exact h

open Classical in
/-- The strong component of `x`, as a finite set. -/
noncomputable def comp (W : Walk C) (x : C) : Finset C := univ.filter fun y => Same W x y

open Classical in
/-- The level of a candidate: the number of candidates above its component. -/
noncomputable def level (W : Walk C) (x : C) : ℕ :=
  (univ.filter fun y => Reach W y x ∧ ¬ Reach W x y).card

omit [DecidableEq C] in
lemma level_same {x y : C} (h : Same W x y) : level W x = level W y := by
  classical
  unfold level
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h.1, fun h3 => h2 (h.1.trans h3)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h.2, fun h3 => h2 (h.2.trans h3)⟩

omit [DecidableEq C] in
lemma level_lt {x y : C} (hb : 0 < W.m y x) (hn : ¬ Same W x y) : level W y < level W x := by
  classical
  have hyx : Reach W y x := reach_of_beats hb
  have hxy : ¬ Reach W x y := fun h => hn ⟨h, hyx⟩
  unfold level
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨y, by simp [hyx, hxy], by simp⟩
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.trans hyx, fun h => hz.2 (hyx.trans h)⟩

omit [DecidableEq C] in
include hs hnz in
lemma level_eq_iff {x y : C} : level W y = level W x ↔ Same W x y := by
  constructor
  · intro h
    by_contra hn
    have hxy : x ≠ y := fun e => hn (e ▸ ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩)
    rcases tourn hs hnz hxy with h1 | h1
    · have := level_lt (W := W) h1 (fun h' => hn h'.symm); omega
    · have := level_lt (W := W) h1 hn; omega
  · intro h; exact (level_same h).symm

omit [DecidableEq C] in
include hs hnz in
lemma level_up {x y : C} (h : level W x < level W y) : 0 < W.m x y := by
  have hxy : x ≠ y := fun e => by rw [e] at h; exact lt_irrefl _ h
  rcases tourn hs hnz hxy with h1 | h1
  · exact h1
  · by_cases hsm : Same W y x
    · have := level_same hsm; omega
    · have := level_lt (W := W) h1 (fun h' => hsm h'.symm); omega

omit [DecidableEq C] [Fintype C] in
/-- A member of a component with another member beats some member of it. -/
lemma beats_in {x y w : C} (hy : Same W x y) (hw : Same W x w) (hyw : y ≠ w) :
    ∃ z, Same W x z ∧ 0 < W.m y z := by
  have hr : Reach W y w := hy.2.trans hw.1
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨z, hz, hzw⟩
  · exact absurd h hyw
  · exact ⟨z, ⟨hy.1.trans (reach_of_beats hz), hzw.trans hw.2⟩, hz⟩

/-- The lottery of a cycle `a → b → c → a` (each beats the next): weights `m b c`, `m c a`,
`m a b`, normalised (`LeaderThree.pc`). -/
noncomputable def cyc (W : Walk C) (a b c : C) (y : C) : ℝ :=
  ((if y = a then W.m b c else 0) + (if y = b then W.m c a else 0) +
    (if y = c then W.m a b else 0)) / (W.m a b + W.m b c + W.m c a)

/-- The least weight of the lottery of a cycle, and `1` for a triple that is not a cycle. -/
noncomputable def least (W : Walk C) (q : C × C × C) : ℝ :=
  if 0 < W.m q.1 q.2.1 ∧ 0 < W.m q.2.1 q.2.2 ∧ 0 < W.m q.2.2 q.1 then
    min (W.m q.2.1 q.2.2) (min (W.m q.2.2 q.1) (W.m q.1 q.2.1)) /
      (W.m q.1 q.2.1 + W.m q.2.1 q.2.2 + W.m q.2.2 q.1)
  else 1

omit [DecidableEq C] [Fintype C] in
lemma least_pos (q : C × C × C) : 0 < least W q := by
  unfold least
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    exact div_pos (lt_min h2 (lt_min h3 h1)) (by linarith)
  · exact one_pos

omit [DecidableEq C] in
lemma exists_floor : ∃ π0 : ℝ, 0 < π0 ∧ ∀ q, π0 ≤ least W q := by
  by_cases h : (univ : Finset (C × C × C)).Nonempty
  · obtain ⟨q, _, hq⟩ := Finset.exists_min_image univ (least W) h
    exact ⟨least W q, least_pos q, fun q' => hq q' (mem_univ _)⟩
  · exact ⟨1, one_pos, fun q => absurd ⟨q, mem_univ q⟩ h⟩

include hs in
/-- The data of a level of three from a cycle that is the whole component. -/
lemma cycle_data {π0 : ℝ} (hπ : ∀ q, π0 ≤ least W q) {a b c : C} (hab : 0 < W.m a b)
    (hbc : 0 < W.m b c) (hca : 0 < W.m c a) (L : C → Prop) (hL : ∀ y, L y ↔ y = a ∨ y = b ∨ y = c) :
    ∃ p : C → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y, L y → π0 ≤ p y) ∧
      (∀ y, ¬ L y → p y = 0) ∧ (∑ y, p y = 1) ∧
      (∀ z, L z → ∑ y, p y * W.m y z = 0) ∧
      (∀ a b c d, L a → L b → L c → L d →
        a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) ∧
      (∀ y, L y → ∃ y', L y' ∧ y' ≠ y) := by
  have m0 := m_self hs
  have hne_ab : a ≠ b := fun e => by rw [e, m0] at hab; exact lt_irrefl _ hab
  have hne_bc : b ≠ c := fun e => by rw [e, m0] at hbc; exact lt_irrefl _ hbc
  have hne_ca : c ≠ a := fun e => by rw [e, m0] at hca; exact lt_irrefl _ hca
  have hS : 0 < W.m a b + W.m b c + W.m c a := by linarith
  have hlq := hπ (a, b, c)
  simp only [least, hab, hbc, hca, and_self, ite_true] at hlq
  have hmin1 := min_le_left (W.m b c) (min (W.m c a) (W.m a b))
  have hmin2 := (min_le_left (W.m c a) (W.m a b)).trans' (min_le_right (W.m b c) _)
  have hmin3 := (min_le_right (W.m c a) (W.m a b)).trans' (min_le_right (W.m b c) _)
  have va : cyc W a b c a = W.m b c / (W.m a b + W.m b c + W.m c a) := by
    simp [cyc, hne_ab, hne_ca.symm]
  have vb : cyc W a b c b = W.m c a / (W.m a b + W.m b c + W.m c a) := by
    simp [cyc, hne_ab.symm, hne_bc]
  have vc : cyc W a b c c = W.m a b / (W.m a b + W.m b c + W.m c a) := by
    simp [cyc, hne_ca, hne_bc.symm]
  have v0 : ∀ y, ¬ (y = a ∨ y = b ∨ y = c) → cyc W a b c y = 0 := by
    intro y hy; push Not at hy; simp [cyc, hy.1, hy.2.1, hy.2.2]
  have hsum : ∀ f : C → ℝ, ∑ y, cyc W a b c y * f y =
      (W.m b c * f a + W.m c a * f b + W.m a b * f c) / (W.m a b + W.m b c + W.m c a) := by
    intro f
    simp only [cyc, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  refine ⟨cyc W a b c, fun y => ?_, fun y hy => ?_, fun y hy => v0 y ((hL y).not.1 hy), ?_,
    fun z hz => ?_, fun p q r t hp hq hr ht => ?_, fun y hy => ?_⟩
  · unfold cyc
    apply div_nonneg _ hS.le
    split_ifs <;> linarith
  · rcases (hL y).1 hy with rfl | rfl | rfl
    · rw [va]; exact hlq.trans (div_le_div_of_nonneg_right hmin1 hS.le)
    · rw [vb]; exact hlq.trans (div_le_div_of_nonneg_right hmin2 hS.le)
    · rw [vc]; exact hlq.trans (div_le_div_of_nonneg_right hmin3 hS.le)
  · have := hsum fun _ => 1
    simp only [mul_one] at this
    rw [this]; field_simp; ring
  · rw [hsum fun y => W.m y z]
    have hba := hs b a; have hcb := hs c b; have hac := hs a c
    rcases (hL z).1 hz with e | e | e <;> rw [e]
    · rw [m0, hba]; ring
    · rw [m0, hcb]; ring
    · rw [m0, hac]; ring
  · rcases (hL p).1 hp with rfl | rfl | rfl <;> rcases (hL q).1 hq with rfl | rfl | rfl <;>
      rcases (hL r).1 hr with rfl | rfl | rfl <;> rcases (hL t).1 ht with rfl | rfl | rfl <;>
      simp
  · rcases (hL y).1 hy with rfl | rfl | rfl
    · exact ⟨_, (hL _).2 (Or.inr (Or.inl rfl)), hne_ab.symm⟩
    · exact ⟨_, (hL _).2 (Or.inr (Or.inr rfl)), hne_bc.symm⟩
    · exact ⟨_, (hL _).2 (Or.inl rfl), hne_ca.symm⟩

include hs hnz in
/-- **Strong components of at most three give levels.** With no margin zero and every strong
component of at most three members, the components ordered by `level` form `Layers`: a component
is one candidate or a cycle of three, whose maximal lottery has margin zero against each member,
and `π0` is the least weight in these lotteries. -/
theorem layers_of_comp (hcomp : ∀ x, (comp W x).card ≤ 3) :
    ∃ π0 : ℝ, 0 < π0 ∧ Nonempty (Layers W π0) := by
  classical
  obtain ⟨π0, hπ0, hπ⟩ := exists_floor (W := W)
  refine ⟨π0, hπ0, ⟨⟨level W, Fintype.card C, fun x => Finset.card_le_univ _,
    fun x y h => level_up hs hnz h, fun x => ?_⟩⟩⟩
  have hmem : ∀ y, y ∈ comp W x ↔ Same W x y := fun y => by simp [comp]
  have hlv : ∀ y, level W y = level W x ↔ y ∈ comp W x := fun y => by
    rw [hmem, level_eq_iff hs hnz]
  have hx : x ∈ comp W x := (hmem x).2 ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have hc := hcomp x
  have hpos : 0 < (comp W x).card := Finset.card_pos.2 ⟨x, hx⟩
  -- every member of a component of two or more beats another member
  have hbeat : ∀ y ∈ comp W x, (∃ w ∈ comp W x, w ≠ y) → ∃ z ∈ comp W x, 0 < W.m y z := by
    intro y hy ⟨w, hw, hwy⟩
    obtain ⟨z, hz, hyz⟩ := beats_in ((hmem y).1 hy) ((hmem w).1 hw) (Ne.symm hwy)
    exact ⟨z, (hmem z).2 hz, hyz⟩
  have m0 := m_self hs
  interval_cases h : (comp W x).card
  · -- one candidate
    left
    intro y hy
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    have h1 := (hlv y).1 hy
    rw [ha] at h1 hx
    simp at h1 hx; rw [h1, hx]
  · -- two candidates: impossible
    exfalso
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
    have ha : a ∈ comp W x := by rw [he]; simp
    have hb : b ∈ comp W x := by rw [he]; simp
    obtain ⟨z, hz, hz'⟩ := hbeat a ha ⟨b, hb, hab.symm⟩
    obtain ⟨z', hz2, hz2'⟩ := hbeat b hb ⟨a, ha, hab⟩
    rw [he] at hz hz2
    simp at hz hz2
    rcases hz with rfl | rfl
    · rw [m0] at hz'; exact lt_irrefl _ hz'
    rcases hz2 with rfl | rfl
    · rw [hs] at hz2'; linarith
    · rw [m0] at hz2'; exact lt_irrefl _ hz2'
  · -- three candidates: a cycle
    right
    obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.1 h
    have mem3 : ∀ y, y ∈ comp W x ↔ y = a ∨ y = b ∨ y = c := fun y => by rw [he]; simp
    have ha := (mem3 a).2 (Or.inl rfl)
    have hb := (mem3 b).2 (Or.inr (Or.inl rfl))
    have hc' := (mem3 c).2 (Or.inr (Or.inr rfl))
    obtain ⟨za, hza, hza'⟩ := hbeat a ha ⟨b, hb, hab.symm⟩
    obtain ⟨zb, hzb, hzb'⟩ := hbeat b hb ⟨a, ha, hab⟩
    obtain ⟨zc, hzc, hzc'⟩ := hbeat c hc' ⟨a, ha, hac⟩
    have nb : ∀ u v, 0 < W.m u v → ¬ 0 < W.m v u := fun u v h h' => by rw [hs] at h'; linarith
    have hL : ∀ y, level W y = level W x ↔ y = a ∨ y = b ∨ y = c := fun y => by
      rw [hlv, mem3]
    rw [mem3] at hza hzb hzc
    -- orient the cycle
    have key : (0 < W.m a b ∧ 0 < W.m b c ∧ 0 < W.m c a) ∨
        (0 < W.m a c ∧ 0 < W.m c b ∧ 0 < W.m b a) := by
      rcases hza with rfl | rfl | rfl
      · rw [m0] at hza'; exact absurd hza' (lt_irrefl _)
      · rcases hzb with rfl | rfl | rfl
        · exact absurd hzb' (nb _ _ hza')
        · rw [m0] at hzb'; exact absurd hzb' (lt_irrefl _)
        · rcases hzc with rfl | rfl | rfl
          · exact Or.inl ⟨hza', hzb', hzc'⟩
          · exact absurd hzc' (nb _ _ hzb')
          · rw [m0] at hzc'; exact absurd hzc' (lt_irrefl _)
      · rcases hzc with rfl | rfl | rfl
        · exact absurd hzc' (nb _ _ hza')
        · rcases hzb with rfl | rfl | rfl
          · exact Or.inr ⟨hza', hzc', hzb'⟩
          · rw [m0] at hzb'; exact absurd hzb' (lt_irrefl _)
          · exact absurd hzb' (nb _ _ hzc')
        · rw [m0] at hzc'; exact absurd hzc' (lt_irrefl _)
    rcases key with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact cycle_data hs hπ h1 h2 h3 (fun y => level W y = level W x) hL
    · exact cycle_data hs hπ h1 h2 h3 (fun y => level W y = level W x)
        (fun y => by rw [hL]; tauto)

include hs ht hμ hnz in
/-- **Proposition 7**, without `Layers` as a hypothesis: with no margin zero and every strong
component of the majority relation of at most three members, `U_x(t) ≤ a_x(0) − Z_x(0) + K (√t + 1)`
for every candidate and every round, with `K` independent of the starting scores. -/
theorem small_components (hcomp : ∀ x, (comp W x).card ≤ 3) :
    ∃ K, ∀ (T : ℕ) (x : C), W.U T x ≤ W.handicap 0 x - W.Z0 x + K * (Real.sqrt T + 1) := by
  obtain ⟨π0, hπ0, ⟨Λ⟩⟩ := layers_of_comp hs hnz hcomp
  exact layers hs ht hμ hnz Λ hπ0

end Components

/-! ### The margins against the lottery of past leaders -/

/-- The lottery of the past leaders at round `t`: the share of the rounds before `t` that `y`
led. -/
noncomputable def freq (W : Walk C) (t : ℕ) (y : C) : ℝ :=
  (((range t).filter fun s => W.L s = y).card : ℝ) / t

lemma freq_lot (t : ℕ) (ht0 : 0 < t) : (∀ y, 0 ≤ freq W t y) ∧ ∑ y, freq W t y = 1 := by
  classical
  refine ⟨fun y => by unfold freq; positivity, ?_⟩
  unfold freq
  rw [← Finset.sum_div, div_eq_one_iff_eq (by exact_mod_cast ht0.ne')]
  have := Finset.card_eq_sum_card_fiberwise (s := range t) (t := univ) (f := W.L)
    (fun _ _ => mem_univ _)
  simp only [card_range] at this
  exact_mod_cast this.symm

/-- The margin of `x` against the lottery of past leaders is `U_x(t)/t`. -/
lemma margin_freq (t : ℕ) (x : C) : ∑ y, freq W t y * W.m x y = W.U t x / t := by
  classical
  rw [U_eq_freq, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold freq; ring

/-- From a bound `U_x(t) ≤ b_x + K (√t + 1)` to the rate: from the first round on, the margin of
every candidate against the lottery of past leaders is at most `K' / √t`. -/
theorem rate_of_bound {b : C → ℝ} {K : ℝ}
    (h : ∀ (T : ℕ) (x : C), W.U T x ≤ b x + K * (Real.sqrt T + 1)) :
    ∃ K', ∀ (t : ℕ), 1 ≤ t → ∀ x, ∑ y, freq W t y * W.m x y ≤ K' / Real.sqrt t := by
  classical
  refine ⟨∑ x, |b x| + 2 * |K|, fun t ht1 x => ?_⟩
  rw [margin_freq]
  have hT : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 hT
  have hsq0 : 0 < Real.sqrt t := by linarith
  have htt : (t : ℝ) = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt (by linarith)).symm
  have hb : b x ≤ ∑ y, |b y| :=
    (le_abs_self _).trans (single_le_sum (f := fun y => |b y|) (fun y _ => abs_nonneg _)
      (mem_univ x))
  have hB : 0 ≤ ∑ y, |b y| := sum_nonneg fun y _ => abs_nonneg _
  have h1 := h t x
  have h2 : W.U t x ≤ (∑ y, |b y| + 2 * |K|) * Real.sqrt t := by
    have : K * (Real.sqrt t + 1) ≤ 2 * |K| * Real.sqrt t := by
      have := le_abs_self K; have := abs_nonneg K
      nlinarith
    nlinarith
  rw [div_le_div_iff₀ (by linarith) hsq0]
  have h3 := mul_le_mul_of_nonneg_right h2 hsq0.le
  have e : (∑ y, |b y| + 2 * |K|) * Real.sqrt t * Real.sqrt t = (∑ y, |b y| + 2 * |K|) * t := by
    rw [mul_assoc, ← htt]
  linarith

include hs ht hμ hnz in
/-- **The closing clause of Proposition 7**: from the first round on, the margin of every
candidate against the lottery of past leaders is at most a constant times `1/√t`. -/
theorem small_components_rate (hcomp : ∀ x, (comp W x).card ≤ 3) :
    ∃ K', ∀ (t : ℕ), 1 ≤ t → ∀ x, ∑ y, freq W t y * W.m x y ≤ K' / Real.sqrt t := by
  obtain ⟨K, hK⟩ := small_components hs ht hμ hnz hcomp
  exact rate_of_bound hK

/-- **The closing clause of Proposition 6**: for three candidates in a cycle, the margin of every
candidate against the lottery of past leaders is at most a constant times `1/√t`. -/
theorem three_rate {W : Walk (Fin 3)} (hs : W.Skew) (ht : W.Top) (hc : Cycle W) {μ : ℝ}
    (hμ : ∀ x y, |W.m x y| ≤ μ) :
    ∃ K', ∀ (t : ℕ), 1 ≤ t → ∀ x, ∑ y, freq W t y * W.m x y ≤ K' / Real.sqrt t := by
  obtain ⟨K, hK⟩ := three hs ht hc hμ
  exact rate_of_bound (b := fun _ => 0) fun T x => by rw [zero_add]; exact hK T x

end LeaderLayers
