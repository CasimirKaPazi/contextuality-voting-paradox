module

public import Mathlib
public import Alignment.StrategyLottery

@[expose] public noncomputable section

/-!
# The leader rule with memory as fictitious play, in rounds

*The Leader Rule with Memory as Fictitious Play* (`notes/alignment/leader-rule-fictitious-play.md`),
Propositions 3 and 4: the walk of cumulative scores in rounds is fictitious play of the game of
margins up to a handicap for each candidate, which never falls and moves only when the poll
changes; and a play that repeats has a maximal lottery as the frequencies of its leaders.

The setting (`Walk`): margins `m` that are skew-symmetric (`Skew`; for a profile these are
`StrategyLottery.mg`, `skew_mg`), starting scores `Z0`, and a leader `L t` and challenger `R t`
for every round. The cumulative scores `Z` follow the rule of Section 1 of the note: the leader
receives `m L R`, every other candidate `m x L`. `Top` says that in every round the leader has the
highest and the challenger the second highest score, `L t ≠ R t`, with any rule for ties. Then
`r` is the sum of the two highest scores, `U` the sum of the margins against the past leaders,
`H` the leader's own amounts, `deficit`, `entryLoss`, `exitLoss` as in the note, and `handicap`
the note's `a_x = (r − ρ_x)/2 + λ_x`, booked round by round (`rise` is half the rise of `r` in a
round that `x` does not lead).

* `r_mono`, `r_rise_le`: **Proposition 3 (1)**.
* `identity`: **Proposition 3 (2)**, `U_x(t) = a_x(t) − d_x(t) − Z_x(0)`; `Z_eq` is
  `Z = Z0 + U + H`.
* `handicap_mono`, `handicap_rise_le`, `handicap_same`: **Proposition 3 (3)**.
* `U_eq_freq`, `margin_le`, `handicap_le_changes`: the consequence: `U_x(t)` is `t` times the
  margin of `x` against the leaders' lottery, and it is at most `a_x(0) − Z_x(0)` plus `2μ` for
  every change of poll.
* `period`: **Proposition 4**. If from round `t0` on the polls recur with period `P`, the
  scores of the candidates in the polls rise by `κ` over a period and two candidates lead in it,
  then `κ = 0`, every change of lead in the period is at an exact tie, and no candidate has a
  positive margin against the leaders of a period.

Differences from the note. A round raises a handicap by at most `2μ`, where the note has `3μ`:
an entry loss and an exit loss of the same candidate do not fall in the same round, and with an
entry the rise of `r` and the entry loss together are at most `μ`. The consequence is stated as
the bound on the margins, not as convergence of the frequencies to the maximal lottery. In
Proposition 4 the note's "a candidate outside the polls never rises to second place" is replaced
by an argument for every candidate that does not lead in the period: its score grows by its
margin each period and stays below half of `r`, which is constant.

Elsewhere: Propositions 1 and 2 (continuous time) in `ContinuousLeader.lean`, Proposition 5 in `PollExistence.lean`.
-/

open Finset

namespace LeaderFictitious

/-- A walk of polls: margins `m`, starting scores `Z0`, and the leader `L t` and challenger
`R t` of every round. -/
structure Walk (C : Type*) where
  m : C → C → ℝ
  Z0 : C → ℝ
  L : ℕ → C
  R : ℕ → C

namespace Walk

variable {C : Type*} [DecidableEq C] (W : Walk C)

/-- The cumulative scores: a round led by `L` against `R` adds `m L R` to the leader and `m x L`
to every other candidate. -/
def Z : ℕ → C → ℝ
  | 0 => W.Z0
  | t + 1 => fun x => Z t x + W.m x (W.L t) + if x = W.L t then W.m (W.L t) (W.R t) else 0

/-- The sum of the two highest cumulative scores. -/
def r (t : ℕ) : ℝ := W.Z t (W.L t) + W.Z t (W.R t)

/-- `U t x`: the sum of the margins of `x` against the past leaders. -/
def U (t : ℕ) (x : C) : ℝ := ∑ s ∈ range t, W.m x (W.L s)

/-- `H t x`: the sum of the margins of `x` against its challengers in the rounds it led. -/
def H (t : ℕ) (x : C) : ℝ := ∑ s ∈ range t, if W.L s = x then W.m x (W.R s) else 0

/-- The deficit of a candidate that does not lead: half of `r` less its score. -/
def deficit (t : ℕ) (x : C) : ℝ := if x = W.L t then 0 else W.r t / 2 - W.Z t x

/-- The entry loss of a lead of `x` that begins at round `t + 1`. -/
def entryLoss (t : ℕ) (x : C) : ℝ :=
  if x = W.L (t + 1) ∧ x ≠ W.L t then W.Z (t + 1) x - W.r (t + 1) / 2 else 0

/-- The exit loss of a lead of `x` that has ended by round `t + 1`. -/
def exitLoss (t : ℕ) (x : C) : ℝ :=
  if x = W.L t ∧ x ≠ W.L (t + 1) then W.r (t + 1) / 2 - W.Z (t + 1) x else 0

/-- Half the rise of `r` in round `t`, if `x` did not lead it. -/
def rise (t : ℕ) (x : C) : ℝ := if x ≠ W.L t then (W.r (t + 1) - W.r t) / 2 else 0

/-- The handicap `a_x(t) = (r(t) − ρ_x(t))/2 + λ_x(t)`, booked round by round: it starts at
`r(0)/2`, plus the entry loss of the first leader, and grows by half the rises of `r` in the
rounds that `x` does not lead and by the entry and exit losses of `x`. -/
def handicap : ℕ → C → ℝ
  | 0 => fun x => W.r 0 / 2 + if x = W.L 0 then W.Z 0 x - W.r 0 / 2 else 0
  | t + 1 => fun x => handicap t x + W.rise t x + W.entryLoss t x + W.exitLoss t x

/-- The margins are skew-symmetric. -/
def Skew : Prop := ∀ x y, W.m x y = - W.m y x

/-- In every round the leader has the highest and the challenger the second highest cumulative
score, with any rule for ties. -/
def Top : Prop :=
  ∀ t, W.L t ≠ W.R t ∧ (∀ x, W.Z t x ≤ W.Z t (W.L t)) ∧ ∀ x, x ≠ W.L t → W.Z t x ≤ W.Z t (W.R t)

omit [DecidableEq C] in
/-- The margins of a profile are skew-symmetric (`StrategyLottery.skew`). -/
lemma skew_mg {V : Type*} [Fintype V] (rk : V → C → ℕ) (Z0 : C → ℝ) (L R : ℕ → C) :
    Skew ⟨fun x y => (StrategyLottery.mg rk x y : ℝ), Z0, L, R⟩ :=
  StrategyLottery.skew rk

/-- The number of rounds before `t` after which the poll is another one. -/
def changes (t : ℕ) : ℕ :=
  ((range t).filter fun s => W.L (s + 1) ≠ W.L s ∨ W.R (s + 1) ≠ W.R s).card

lemma Z_succ (t : ℕ) (x : C) : W.Z (t + 1) x =
    W.Z t x + W.m x (W.L t) + if x = W.L t then W.m (W.L t) (W.R t) else 0 := rfl

variable {W}

omit [DecidableEq C] in
lemma m_self (hs : W.Skew) (x : C) : W.m x x = 0 := by
  have := hs x x; linarith

lemma Z_succ_leader (hs : W.Skew) (t : ℕ) :
    W.Z (t + 1) (W.L t) = W.Z t (W.L t) + W.m (W.L t) (W.R t) := by
  rw [Z_succ, m_self hs]; simp

lemma Z_succ_other (t : ℕ) (x : C) (h : x ≠ W.L t) :
    W.Z (t + 1) x = W.Z t x + W.m x (W.L t) := by
  rw [Z_succ]; simp [h]

lemma inc_le (hs : W.Skew) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) (t : ℕ) (x : C) :
    |W.Z (t + 1) x - W.Z t x| ≤ μ := by
  by_cases h : x = W.L t
  · subst h; rw [Z_succ_leader hs]; simpa using hμ _ _
  · rw [Z_succ_other t x h]; simpa using hμ _ _

lemma pair_le (ht : W.Top) (t : ℕ) {a b : C} (hab : a ≠ b) : W.Z t a + W.Z t b ≤ W.r t := by
  obtain ⟨-, hL, hR⟩ := ht t
  unfold r
  by_cases ha : a = W.L t
  · subst ha; linarith [hR b (Ne.symm hab)]
  by_cases hb : b = W.L t
  · subst hb; linarith [hR a hab, hL a]
  · linarith [hL a, hR b hb]

lemma two_le (ht : W.Top) (t : ℕ) {x : C} (hx : x ≠ W.L t) : 2 * W.Z t x ≤ W.r t := by
  obtain ⟨-, hL, hR⟩ := ht t
  unfold r; linarith [hL x, hR x hx]

lemma le_two_leader (ht : W.Top) (t : ℕ) : W.r t ≤ 2 * W.Z t (W.L t) := by
  obtain ⟨hne, hL, -⟩ := ht t
  unfold r; linarith [hL (W.R t)]

lemma r_pair (hs : W.Skew) (ht : W.Top) (t : ℕ) :
    W.Z (t + 1) (W.L t) + W.Z (t + 1) (W.R t) = W.r t := by
  rw [Z_succ_leader hs, Z_succ_other t _ (ht t).1.symm, hs (W.R t)]
  unfold r; ring

lemma deficit_nonneg (ht : W.Top) (t : ℕ) (x : C) : 0 ≤ W.deficit t x := by
  unfold deficit
  split_ifs with h
  · exact le_rfl
  · linarith [two_le ht t h]

/-- **Proposition 3 (1)**: `r` never falls, and rises by at most `2μ` in a round. -/
theorem r_mono (hs : W.Skew) (ht : W.Top) (t : ℕ) : W.r t ≤ W.r (t + 1) := by
  rw [← r_pair hs ht t]; exact pair_le ht (t + 1) (ht t).1

theorem r_rise_le (hs : W.Skew) (ht : W.Top) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) (t : ℕ) :
    W.r (t + 1) ≤ W.r t + 2 * μ := by
  have h1 := abs_le.1 (inc_le hs hμ t (W.L (t + 1)))
  have h2 := abs_le.1 (inc_le hs hμ t (W.R (t + 1)))
  have h3 := pair_le ht t (ht (t + 1)).1
  unfold r at *; linarith [h1.2, h2.2]

lemma Z_eq (t : ℕ) (x : C) : W.Z t x = W.Z0 x + W.U t x + W.H t x := by
  induction t with
  | zero => simp [Z, U, H]
  | succ t ih =>
    simp only [U, H, sum_range_succ] at ih ⊢
    rw [Z_succ, ih]
    split_ifs with h h' h'
    · rw [← h]; ring
    · exact absurd h.symm h'
    · exact absurd h'.symm h
    · ring

/-- **Proposition 3 (2)**: `U_x(t) = a_x(t) − d_x(t) − Z_x(0)`. -/
theorem identity (hs : W.Skew) (t : ℕ) (x : C) :
    W.U t x = W.handicap t x - W.deficit t x - W.Z0 x := by
  induction t with
  | zero =>
    simp only [U, range_zero, sum_empty, handicap, deficit]
    split_ifs <;> simp [Z]
  | succ t ih =>
    have hU : W.U (t + 1) x = W.U t x + W.m x (W.L t) := by simp [U, sum_range_succ]
    have hm : x = W.L t → W.m x (W.L t) = 0 := fun h => by rw [← h]; exact m_self hs x
    have hZ := W.Z_succ t x
    rw [hU, ih]
    simp only [handicap, rise, entryLoss, exitLoss, deficit]
    split_ifs at hZ ⊢ <;> first | (exfalso; tauto) | linarith [hm (by tauto)] | linarith

lemma rise_nonneg (hs : W.Skew) (ht : W.Top) (t : ℕ) (x : C) : 0 ≤ W.rise t x := by
  unfold rise; split_ifs
  · linarith [r_mono hs ht t]
  · exact le_rfl

lemma entryLoss_nonneg (ht : W.Top) (t : ℕ) (x : C) : 0 ≤ W.entryLoss t x := by
  unfold entryLoss; split_ifs with h
  · rw [h.1]; linarith [le_two_leader ht (t + 1)]
  · exact le_rfl

lemma exitLoss_nonneg (ht : W.Top) (t : ℕ) (x : C) : 0 ≤ W.exitLoss t x := by
  unfold exitLoss; split_ifs with h
  · linarith [two_le ht (t + 1) h.2]
  · exact le_rfl

/-- **Proposition 3 (3)**: the handicap never falls, rises by at most `2μ` in a round, and does
not move in a round after which the poll is the same. -/
theorem handicap_mono (hs : W.Skew) (ht : W.Top) (t : ℕ) (x : C) :
    W.handicap t x ≤ W.handicap (t + 1) x := by
  simp only [handicap]
  linarith [rise_nonneg hs ht t x, entryLoss_nonneg ht t x, exitLoss_nonneg ht t x]

theorem handicap_rise_le (hs : W.Skew) (ht : W.Top) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ)
    (t : ℕ) (x : C) : W.handicap (t + 1) x ≤ W.handicap t x + 2 * μ := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ x x)
  have hr := r_rise_le hs ht hμ t
  have hr' := r_mono hs ht t
  have hi := abs_le.1 (inc_le hs hμ t x)
  have hx : x = W.L t → W.r t ≤ 2 * W.Z t x := fun h => by rw [h]; exact le_two_leader ht t
  have hx' : x ≠ W.L t → 2 * W.Z t x ≤ W.r t := two_le ht t
  simp only [handicap, rise, entryLoss, exitLoss]
  split_ifs <;> first | (exfalso; tauto) | linarith [hx (by tauto)] | linarith [hx' (by tauto)]

theorem handicap_same (hs : W.Skew) (ht : W.Top) (t : ℕ) (x : C)
    (hL : W.L (t + 1) = W.L t) (hR : W.R (t + 1) = W.R t) :
    W.handicap (t + 1) x = W.handicap t x := by
  have hr : W.r (t + 1) = W.r t := by
    rw [← r_pair hs ht t]; unfold r; rw [hL, hR]
  simp [handicap, rise, entryLoss, exitLoss, hL, hr]

/-- The handicap after `t` rounds is at most its start plus `2μ` for every change of poll. -/
theorem handicap_le_changes (hs : W.Skew) (ht : W.Top) {μ : ℝ}
    (hμ : ∀ x y, |W.m x y| ≤ μ) (t : ℕ) (x : C) :
    W.handicap t x ≤ W.handicap 0 x + 2 * μ * W.changes t := by
  induction t with
  | zero => simp [changes]
  | succ t ih =>
    unfold changes at *
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), Nat.cast_succ]
      linarith [handicap_rise_le hs ht hμ t x]
    · push Not at h
      rw [handicap_same hs ht t x h.1 h.2]; exact ih

/-- `U` is the number of rounds times the margin against the lottery of past leaders. -/
theorem U_eq_freq [Fintype C] (t : ℕ) (x : C) :
    W.U t x = ∑ y, (((range t).filter fun s => W.L s = y).card : ℝ) * W.m x y := by
  unfold U
  rw [← sum_fiberwise (range t) W.L]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul]

/-- **Consequence of Proposition 3**: the margin of every candidate against the leaders' lottery,
times the number of rounds, is at most its handicap less its starting score, and so at most a
constant plus `2μ` for every change of poll. -/
theorem margin_le (hs : W.Skew) (ht : W.Top) {μ : ℝ}
    (hμ : ∀ x y, |W.m x y| ≤ μ) (t : ℕ) (x : C) :
    W.U t x ≤ W.handicap 0 x - W.Z0 x + 2 * μ * W.changes t := by
  rw [identity hs]
  linarith [deficit_nonneg ht t x, handicap_le_changes hs ht hμ t x]

/-! ### A play that repeats (Proposition 4) -/

section Period

variable {t0 P : ℕ}

omit [DecidableEq C] in
lemma per_k (hper : ∀ s, t0 ≤ s → W.L (s + P) = W.L s ∧ W.R (s + P) = W.R s) (k j : ℕ) :
    W.L (t0 + k * P + j) = W.L (t0 + j) ∧ W.R (t0 + k * P + j) = W.R (t0 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : t0 + (k + 1) * P + j = t0 + k * P + j + P := by ring
    rw [e, (hper _ (by omega)).1, (hper _ (by omega)).2]
    exact ih

lemma Z_period (hper : ∀ s, t0 ≤ s → W.L (s + P) = W.L s ∧ W.R (s + P) = W.R s) (y : C)
    (k : ℕ) : W.Z (t0 + k * P) y = W.Z t0 y + k * (W.Z (t0 + P) y - W.Z t0 y) := by
  have hf : ∀ n, W.Z (t0 + n + P) y - W.Z (t0 + n) y = W.Z (t0 + P) y - W.Z t0 y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : t0 + (n + 1) + P = t0 + n + P + 1 := by omega
      rw [e, show t0 + (n + 1) = t0 + n + 1 by omega, Z_succ, Z_succ,
        (hper _ (by omega)).1, (hper _ (by omega)).2]
      linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have e : t0 + (k + 1) * P = t0 + k * P + P := by ring
    have := hf (k * P)
    rw [e]; push_cast; linarith

lemma handicap_add (y : C) (n : ℕ) : W.handicap (t0 + n) y = W.handicap t0 y +
    ∑ i ∈ range n, (W.rise (t0 + i) y + W.entryLoss (t0 + i) y + W.exitLoss (t0 + i) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc t0 n 1]
    simp only [handicap]
    rw [ih]; ring

omit [DecidableEq C] in
lemma U_add (x : C) (n : ℕ) : W.U (t0 + n) x = W.U t0 x + ∑ i ∈ range n, W.m x (W.L (t0 + i)) := by
  unfold U; rw [sum_range_add]

lemma H_add (x : C) (n : ℕ) (hx : ∀ i < n, W.L (t0 + i) ≠ x) : W.H (t0 + n) x = W.H t0 x := by
  unfold H
  rw [sum_range_add, sum_eq_zero (s := range n) fun i hi => by simp [hx i (mem_range.1 hi)],
    add_zero]

/-- **Proposition 4 (a play that repeats).** Suppose that from round `t0` on the polls recur with
period `P`, and that over a period the cumulative scores of the candidates in the polls all rise by
`κ`. If more than one candidate leads in a period, then `κ = 0`, every change of lead in the
period happens at an exact tie, and the frequencies of the leaders over a period are a maximal
lottery: no candidate has a positive margin against them. -/
theorem period [Fintype C] (hs : W.Skew) (ht : W.Top) (hP : 0 < P)
    (hper : ∀ s, t0 ≤ s → W.L (s + P) = W.L s ∧ W.R (s + P) = W.R s) (κ : ℝ)
    (hκ : ∀ i < P, W.Z (t0 + P) (W.L (t0 + i)) = W.Z t0 (W.L (t0 + i)) + κ ∧
      W.Z (t0 + P) (W.R (t0 + i)) = W.Z t0 (W.R (t0 + i)) + κ)
    (htwo : ∃ i < P, ∃ j < P, W.L (t0 + i) ≠ W.L (t0 + j)) :
    κ = 0 ∧
    (∀ i < P, W.L (t0 + i + 1) ≠ W.L (t0 + i) →
      W.Z (t0 + i + 1) (W.L (t0 + i)) = W.Z (t0 + i + 1) (W.L (t0 + i + 1))) ∧
    ∀ x, ∑ i ∈ range P, W.m x (W.L (t0 + i)) ≤ 0 := by
  have hκ₀ := hκ 0 hP
  simp only [add_zero] at hκ₀
  have hLP : W.L (t0 + P) = W.L t0 := by simpa using (per_k hper 1 0).1
  have hRP : W.R (t0 + P) = W.R t0 := by simpa using (per_k hper 1 0).2
  -- `r` rises by `2κ` over a period
  have hr : W.r (t0 + P) = W.r t0 + 2 * κ := by
    unfold r; rw [hLP, hRP, hκ₀.1, hκ₀.2]; ring
  -- the candidates in the polls lose no deficit over a period
  have hdef : ∀ i < P, ∀ y, (y = W.L (t0 + i) ∨ y = W.R (t0 + i)) →
      W.deficit (t0 + P) y = W.deficit t0 y := by
    intro i hi y hy
    have hZy : W.Z (t0 + P) y = W.Z t0 y + κ := by
      rcases hy with rfl | rfl
      · exact (hκ i hi).1
      · exact (hκ i hi).2
    unfold deficit; rw [hLP, hZy, hr]
    split_ifs <;> ring
  -- the change of `U` over a period
  have hΔ : ∀ y, ∑ i ∈ range P, W.m y (W.L (t0 + i)) =
      W.handicap (t0 + P) y - W.handicap t0 y - (W.deficit (t0 + P) y - W.deficit t0 y) := by
    intro y
    have := U_add (W := W) (t0 := t0) y P
    rw [identity hs, identity hs] at this; linarith
  let inc : ℕ → C → ℝ := fun i y =>
    W.rise (t0 + i) y + W.entryLoss (t0 + i) y + W.exitLoss (t0 + i) y
  have hinc : ∀ i y, 0 ≤ inc i y := fun i y => by
    have := rise_nonneg hs ht (t0 + i) y
    have := entryLoss_nonneg ht (t0 + i) y
    have := exitLoss_nonneg ht (t0 + i) y
    simp only [inc]; linarith
  -- for a candidate in the polls, the change of `U` is the sum of the increments of its handicap
  have hpoll : ∀ i < P, ∀ y, (y = W.L (t0 + i) ∨ y = W.R (t0 + i)) →
      ∑ j ∈ range P, W.m y (W.L (t0 + j)) = ∑ j ∈ range P, inc j y := by
    intro i hi y hy
    rw [hΔ, hdef i hi y hy, handicap_add]; ring
  -- zero sum
  have hzero : ∑ i ∈ range P, ∑ j ∈ range P, W.m (W.L (t0 + i)) (W.L (t0 + j)) = 0 := by
    have h1 : ∑ i ∈ range P, ∑ j ∈ range P, W.m (W.L (t0 + i)) (W.L (t0 + j))
        = - ∑ i ∈ range P, ∑ j ∈ range P, W.m (W.L (t0 + j)) (W.L (t0 + i)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => hs _ _
    rw [sum_comm (s := range P) (t := range P)
      (f := fun i j => W.m (W.L (t0 + j)) (W.L (t0 + i)))] at h1
    linarith
  have hlead0 : ∀ i < P, ∑ j ∈ range P, inc j (W.L (t0 + i)) = 0 := by
    have hnn : ∀ i ∈ range P, 0 ≤ ∑ j ∈ range P, W.m (W.L (t0 + i)) (W.L (t0 + j)) :=
      fun i hi => by
        rw [hpoll i (mem_range.1 hi) _ (Or.inl rfl)]
        exact sum_nonneg fun j _ => hinc j _
    intro i hi
    rw [← hpoll i hi _ (Or.inl rfl)]
    exact (sum_eq_zero_iff_of_nonneg hnn).1 hzero i (mem_range.2 hi)
  have hinc0 : ∀ i < P, ∀ j < P, inc j (W.L (t0 + i)) = 0 := fun i hi j hj =>
    (sum_eq_zero_iff_of_nonneg fun j _ => hinc j _).1 (hlead0 i hi) j (mem_range.2 hj)
  have hparts : ∀ i < P, ∀ j < P, W.rise (t0 + j) (W.L (t0 + i)) = 0 ∧
      W.entryLoss (t0 + j) (W.L (t0 + i)) = 0 ∧ W.exitLoss (t0 + j) (W.L (t0 + i)) = 0 := by
    intro i hi j hj
    have h0 := hinc0 i hi j hj
    have := rise_nonneg hs ht (t0 + j) (W.L (t0 + i))
    have := entryLoss_nonneg ht (t0 + j) (W.L (t0 + i))
    have := exitLoss_nonneg ht (t0 + j) (W.L (t0 + i))
    simp only [inc] at h0
    exact ⟨by linarith, by linarith, by linarith⟩
  -- `r` does not rise within the period
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := htwo
  have hconst : ∀ j < P, W.r (t0 + j + 1) = W.r (t0 + j) := by
    intro j hj
    by_cases h : W.L (t0 + i₁) ≠ W.L (t0 + j)
    · have := (hparts i₁ hi₁ j hj).1
      simp only [rise, h, ne_eq, not_false_eq_true, ite_true] at this
      linarith
    · push Not at h
      have h' : W.L (t0 + i₂) ≠ W.L (t0 + j) := h ▸ Ne.symm hne
      have := (hparts i₂ hi₂ j hj).1
      simp only [rise, h', ne_eq, not_false_eq_true, ite_true] at this
      linarith
  have hrP : ∀ n ≤ P, W.r (t0 + n) = W.r t0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih => rw [← add_assoc, hconst n (by omega), ih (by omega)]
  have hκ0 : κ = 0 := by linarith [hrP P le_rfl]
  refine ⟨hκ0, ?_, ?_⟩
  · -- every change of lead is at an exact tie
    intro j hj hch
    have hold := (hparts j hj j hj).2.2
    simp only [exitLoss, Ne.symm hch, ne_eq, not_false_eq_true, and_true, ite_true] at hold
    -- the new leader leads somewhere in the period
    obtain ⟨i, hi, hiL⟩ : ∃ i < P, W.L (t0 + j + 1) = W.L (t0 + i) := by
      by_cases hjP : j + 1 < P
      · exact ⟨j + 1, hjP, by rw [add_assoc]⟩
      · refine ⟨0, hP, ?_⟩
        rw [show t0 + j + 1 = t0 + P by omega, hLP]; simp
    have hnew := (hparts i hi j hj).2.1
    rw [← hiL] at hnew
    simp only [entryLoss, hch, ne_eq, not_false_eq_true, and_self, ite_true] at hnew
    linarith
  · intro x
    by_cases hx : ∃ i < P, W.L (t0 + i) = x
    · obtain ⟨i, hi, rfl⟩ := hx
      rw [hpoll i hi _ (Or.inl rfl), sum_eq_zero fun j hj => hinc0 i hi j (mem_range.1 hj)]
    · push Not at hx
      -- a candidate that never leads: its score rises by the change of `U` every period,
      -- and stays at most half of `r`, which is constant
      have hD : W.Z (t0 + P) x - W.Z t0 x = ∑ i ∈ range P, W.m x (W.L (t0 + i)) := by
        rw [Z_eq, Z_eq, U_add, H_add x P hx]; ring
      have hrk : ∀ k : ℕ, W.r (t0 + k * P) = W.r t0 := by
        intro k
        have hL := (per_k hper k 0).1
        have hR := (per_k hper k 0).2
        simp only [add_zero] at hL hR
        unfold r; rw [hL, hR, Z_period hper, Z_period hper, hκ₀.1, hκ₀.2]
        simp [hκ0]
      by_contra hpos
      push Not at hpos
      obtain ⟨k, hk⟩ := exists_nat_gt ((W.r t0 / 2 - W.Z t0 x) / ∑ i ∈ range P, W.m x (W.L (t0 + i)))
      have hle := two_le ht (t0 + k * P) (x := x) (by
        rw [show t0 + k * P = t0 + k * P + 0 by rfl, (per_k hper k 0).1]; simpa using (hx 0 hP).symm)
      rw [hrk, Z_period hper, hD] at hle
      rw [div_lt_iff₀ hpos] at hk
      linarith

end Period

end Walk

end LeaderFictitious
