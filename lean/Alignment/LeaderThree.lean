module

public import Mathlib
public import Alignment.LeaderFictitious

@[expose] public noncomputable section

/-!
# The leader rule with memory in rounds: convergence for three candidates

*The Leader Rule with Memory as Fictitious Play* (`notes/alignment/leader-rule-fictitious-play.md`),
Proposition 6: for three candidates whose margins form a cycle, the frequencies of the leaders
in the play in rounds approach the maximal lottery at the rate `1/√t`, for any starting scores
and any rule for ties.

The setting is the walk of `LeaderFictitious.lean` (`Walk`, `Skew`, `Top`, the handicap and the
deficit). The candidates are `Fin 3`, named so that every `x` is beaten by `x + 2` (`Cycle`);
`pc` is the maximal lottery, unnormalised, `(m 1 2, m 2 0, m 0 1)`.

* `wdef_mono`, `wdef_same`, `wdef_rise`: **Proposition 6 (1)**, for any number of candidates and
  any non-negative weighting `p` with margin zero against every candidate (`Kernel`): the
  deficits weighted by `p` never fall, do not move in a round after which the poll is the same,
  and rise by at most `2μ` times the total weight in a round. `wdef_eq`: they are the weighted
  handicaps less a constant.
* `not_beaten`, `no_lead`: for any number of candidates, a candidate the leader beats does not
  lead in the next round, and a candidate with deficit `d` does not lead within `d/μ` rounds.
* `next_leader`, `challenger_stays`: **Proposition 6 (2)**.
* `window`, `window'`: **Proposition 6 (3)**, in the form that the weighted deficit rises by at
  most `6Sμ` within the window (the bound of three changes of poll is the order `phi`).
* `wdef_sqrt`: **Proposition 6 (4)**, `w(t) ≤ √(A + Bt) + 6Sμ`.
* `three`: the consequence, `U_x(t) ≤ K (√t + 1)` for every candidate and round; with
  `LeaderFictitious.Walk.U_eq_freq`, `U_x(t)` is `t` times the margin of `x` against the lottery
  of past leaders.

Differences from the note. The constants `A` and `B` of `wdef_sqrt` are those of the note but
are not exported; `three` states the rate with an unnamed constant. The bound on the margins
against the lottery of past leaders, `K'/√t`, is `LeaderLayers.three_rate`; the step from it to
the distance of the frequencies from the maximal lottery is not taken.

Not here: four or more candidates, where only statement (1) and `not_beaten`, `no_lead` hold as
they stand.
-/

open Finset

namespace LeaderThree

open LeaderFictitious LeaderFictitious.Walk

variable {C : Type*} [DecidableEq C] {W : Walk C}

/-! ### For any number of candidates -/

/-- The deficits weighted by `p`. -/
def wdef [Fintype C] (W : Walk C) (p : C → ℝ) (t : ℕ) : ℝ := ∑ x, p x * W.deficit t x

/-- `p` is a weighting against which every candidate has margin zero (for a maximal lottery
with full support). -/
def Kernel [Fintype C] (W : Walk C) (p : C → ℝ) : Prop := ∀ y, ∑ x, p x * W.m x y = 0

omit [DecidableEq C] in
lemma sum_pU [Fintype C] {p : C → ℝ} (hk : Kernel W p) (t : ℕ) : ∑ x, p x * W.U t x = 0 := by
  simp only [Walk.U, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun s _ => hk _

/-- The weighted deficit is the weighted handicap less a constant. -/
lemma wdef_eq [Fintype C] (hs : W.Skew) {p : C → ℝ} (hk : Kernel W p) (t : ℕ) :
    wdef W p t = ∑ x, p x * W.handicap t x - ∑ x, p x * W.Z0 x := by
  have h := sum_pU hk t
  simp only [identity hs, mul_sub, sum_sub_distrib] at h
  unfold wdef; linarith

/-- The weighted deficit never falls. -/
theorem wdef_mono [Fintype C] (hs : W.Skew) (ht : W.Top) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hk : Kernel W p) (t : ℕ) : wdef W p t ≤ wdef W p (t + 1) := by
  rw [wdef_eq hs hk, wdef_eq hs hk]
  have : ∑ x, p x * W.handicap t x ≤ ∑ x, p x * W.handicap (t + 1) x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (handicap_mono hs ht t x) (hp x)
  linarith

lemma wdef_nonneg [Fintype C] (ht : W.Top) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x) (t : ℕ) :
    0 ≤ wdef W p t :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (deficit_nonneg ht t x)

/-- In a round after which the poll is the same the weighted deficit does not move; in any
round it rises by at most `2μ` times the total weight. -/
lemma wdef_same [Fintype C] (hs : W.Skew) (ht : W.Top) {p : C → ℝ} (hk : Kernel W p) (t : ℕ)
    (hL : W.L (t + 1) = W.L t) (hR : W.R (t + 1) = W.R t) : wdef W p (t + 1) = wdef W p t := by
  rw [wdef_eq hs hk, wdef_eq hs hk]
  simp [handicap_same hs ht t _ hL hR]

lemma wdef_rise [Fintype C] (hs : W.Skew) (ht : W.Top) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hk : Kernel W p) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) (t : ℕ) :
    wdef W p (t + 1) ≤ wdef W p t + 2 * μ * ∑ x, p x := by
  rw [wdef_eq hs hk, wdef_eq hs hk, mul_sum]
  have : ∑ x, p x * W.handicap (t + 1) x ≤ ∑ x, (p x * W.handicap t x + 2 * μ * p x) := by
    refine sum_le_sum fun x _ => ?_
    nlinarith [handicap_rise_le hs ht hμ t x, hp x]
  rw [sum_add_distrib] at this
  linarith

/-- A candidate whose deficit at round `s` is `d` does not lead before `d/μ` rounds have
passed. -/
theorem no_lead (hs : W.Skew) (ht : W.Top) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) (s k : ℕ)
    {y : C} (hy : y ≠ W.L s) (hk : μ * k < W.deficit s y) : W.L (s + k) ≠ y := by
  have hD : ∀ j, W.r s / 2 - W.Z s y - μ * j ≤ W.r (s + j) / 2 - W.Z (s + j) y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := r_mono hs ht (s + j)
      have h2 := (abs_le.1 (inc_le hs hμ (s + j) y)).2
      rw [← add_assoc]; push_cast; linarith
  intro hL
  have h3 := le_two_leader ht (s + k)
  rw [hL] at h3
  have h4 := hD k
  simp only [deficit, hy, ite_false] at hk
  linarith

/-- A candidate that the leader of a round beats does not lead in the next round. -/
theorem not_beaten (hs : W.Skew) (ht : W.Top) (u : ℕ) {b : C} (hb : W.m b (W.L u) < 0) :
    W.L (u + 1) ≠ b := by
  have hbL : b ≠ W.L u := fun h => by rw [h, m_self hs] at hb; exact lt_irrefl _ hb
  intro h
  have h1 := Z_succ_other u b hbL
  have h2 := two_le ht u hbL
  have h3 := r_mono hs ht u
  have h4 := le_two_leader ht (u + 1)
  rw [h] at h4
  linarith

/-! ### Three candidates in a cycle -/

section Three

variable {W : Walk (Fin 3)}

lemma fin_add3 : ∀ x : Fin 3, x + 1 + 2 = x := by decide
lemma fin_ne1 : ∀ x : Fin 3, x + 1 ≠ x := by decide
lemma fin_ne2 : ∀ x : Fin 3, x + 2 ≠ x := by decide
lemma fin_add22 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
lemma fin_two_steps : ∀ a y : Fin 3, y ≠ a → a + 2 + 2 ≠ y → a + 2 ≠ y → False := by decide

/-- The margins form a cycle: every candidate `x` is beaten by `x + 2` (and so beats
`x + 1`). For three candidates this is the absence of a Condorcet winner with margins that are
not zero, up to the names of the candidates. -/
def Cycle (W : Walk (Fin 3)) : Prop := ∀ x : Fin 3, 0 < W.m (x + 2) x

lemma beats_next (hs : W.Skew) (hc : Cycle W) (x : Fin 3) : W.m (x + 1) x < 0 := by
  have h := hc (x + 1)
  rw [fin_add3, hs] at h
  linarith

/-- The lead passes only to the candidate that beats the leader. -/
lemma next_leader (hs : W.Skew) (ht : W.Top) (hc : Cycle W) (u : ℕ) :
    W.L (u + 1) = W.L u ∨ W.L (u + 1) = W.L u + 2 := by
  have h := not_beaten hs ht u (beats_next hs hc (W.L u))
  revert h; generalize W.L (u + 1) = a; generalize W.L u = b; revert a b; decide

lemma challenger_cases (ht : W.Top) (u : ℕ) : W.R u = W.L u + 1 ∨ W.R u = W.L u + 2 := by
  have h := (ht u).1
  revert h; generalize W.R u = a; generalize W.L u = b; revert a b; decide

/-- While the leader stays, the challenger can pass from the candidate the leader beats to the
one that beats it, and not back. -/
lemma challenger_stays (hs : W.Skew) (ht : W.Top) (hc : Cycle W) (u : ℕ)
    (hL : W.L (u + 1) = W.L u) (hR : W.R u = W.L u + 2) : W.R (u + 1) = W.L u + 2 := by
  set X := W.L u with hX
  have hne1 : X + 1 ≠ X := fin_ne1 X
  have hne2 : X + 2 ≠ X := fin_ne2 X
  have h1 := Z_succ_other u (X + 1) hne1
  have h2 := Z_succ_other u (X + 2) hne2
  have h3 := (ht u).2.2 (X + 1) hne1
  rw [hR] at h3
  have hb := beats_next hs hc X
  have hw := hc X
  rcases challenger_cases ht (u + 1) with h | h
  · rw [hL] at h
    have h4 := (ht (u + 1)).2.2 (X + 2) (by rw [hL]; exact hne2)
    rw [h] at h4
    linarith
  · rw [h, hL]

/-- The order of the polls in a window from round `s`: two for a change of leader, one for a
challenger that beats the leader. -/
def phi (W : Walk (Fin 3)) (s u : ℕ) : ℕ :=
  (if W.L u ≠ W.L s then 2 else 0) + if W.R u = W.L u + 2 then 1 else 0

lemma phi_le (s u : ℕ) : phi W s u ≤ 3 := by
  unfold phi; split_ifs <;> omega

/-- In a window in which a candidate `y` other than the first leader does not lead, the leader
changes at most once, and each change of poll raises `phi`. -/
lemma window_leaders (hs : W.Skew) (ht : W.Top) (hc : Cycle W) (s n : ℕ) {y : Fin 3}
    (hy : y ≠ W.L s) (hno : ∀ k ≤ n, W.L (s + k) ≠ y) :
    ∀ k ≤ n, W.L (s + k) = W.L s ∨ W.L (s + k) = W.L s + 2 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    have hn := hno (k + 1) hk
    have hn' := hno k (by omega)
    rcases next_leader hs ht hc (s + k) with h | h <;> rw [← add_assoc, h] <;>
      rcases ih with h' | h' <;> rw [h'] <;> simp
    -- the remaining case: from `L s + 2` the lead would pass to `y`
    rw [← add_assoc, h, h'] at hn
    rw [h'] at hn'
    exfalso
    exact fin_two_steps _ _ hy hn hn'

lemma window_step (hs : W.Skew) (ht : W.Top) (hc : Cycle W) (s k : ℕ)
    (hk : W.L (s + k) = W.L s ∨ W.L (s + k) = W.L s + 2)
    (hk1 : W.L (s + k + 1) = W.L s ∨ W.L (s + k + 1) = W.L s + 2) :
    (W.L (s + k + 1) = W.L (s + k) ∧ W.R (s + k + 1) = W.R (s + k) ∧
      phi W s (s + k + 1) = phi W s (s + k)) ∨ phi W s (s + k) + 1 ≤ phi W s (s + k + 1) := by
  by_cases hL : W.L (s + k + 1) = W.L (s + k)
  · by_cases hR : W.R (s + k + 1) = W.R (s + k)
    · left; exact ⟨hL, hR, by unfold phi; rw [hL, hR]⟩
    · right
      have hR0 : W.R (s + k) = W.L (s + k) + 1 := by
        rcases challenger_cases ht (s + k) with h | h
        · exact h
        · exact absurd (by rw [challenger_stays hs ht hc (s + k) hL h, h]) hR
      have hR1 : W.R (s + k + 1) = W.L (s + k) + 2 := by
        rcases challenger_cases ht (s + k + 1) with h | h
        · exact absurd (by rw [h, hL, hR0]) hR
        · rw [h, hL]
      have hne : W.L (s + k) + 1 ≠ W.L (s + k) + 2 := by generalize W.L (s + k) = a; revert a; decide
      unfold phi; rw [hL, hR0, hR1]; simp [hne]
  · right
    have h0 : W.L (s + k) = W.L s := by
      rcases hk with h | h
      · exact h
      · rcases hk1 with h' | h'
        · rcases next_leader hs ht hc (s + k) with h'' | h''
          · exact absurd h'' hL
          · exfalso; rw [h, h'] at h''; revert h''; generalize W.L s = a; revert a; decide
        · exact absurd (h'.trans h.symm) hL
    have h1 : W.L (s + k + 1) ≠ W.L s := by rw [← h0]; exact hL
    unfold phi; rw [h0]; simp [h1]; split_ifs <;> omega

/-- **The window.** If a candidate other than the leader at round `s` has a deficit above `μ n`,
the weighted deficit rises by at most `6μ` times the total weight over the next `n` rounds. -/
theorem window (hs : W.Skew) (ht : W.Top) (hc : Cycle W) {p : Fin 3 → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hk : Kernel W p) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) (s n : ℕ) {y : Fin 3}
    (hy : y ≠ W.L s) (hd : μ * n < W.deficit s y) :
    ∀ k ≤ n, wdef W p (s + k) ≤ wdef W p s + 6 * μ * ∑ x, p x := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ 0 0)
  have hS : 0 ≤ ∑ x, p x := sum_nonneg fun x _ => hp x
  have hno : ∀ k ≤ n, W.L (s + k) ≠ y := fun k hk' =>
    no_lead hs ht hμ s k hy (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') hμ0) hd)
  have hlead := window_leaders hs ht hc s n hy hno
  have key : ∀ k ≤ n, wdef W p (s + k) - wdef W p s ≤
      2 * μ * (∑ x, p x) * ((phi W s (s + k) : ℝ) - phi W s s) := by
    intro k hk'
    induction k with
    | zero => simp
    | succ k ih =>
      have ih := ih (by omega)
      rw [← add_assoc]
      rcases window_step hs ht hc s k (hlead k (by omega)) (by rw [add_assoc]; exact hlead (k + 1) hk')
        with ⟨hL, hR, hφ⟩ | hφ
      · rw [wdef_same hs ht hk _ hL hR, hφ]; exact ih
      · have h1 := wdef_rise hs ht hp hk hμ (s + k)
        have h2 : ((phi W s (s + k) : ℝ)) + 1 ≤ phi W s (s + k + 1) := by exact_mod_cast hφ
        have h3 : 0 ≤ 2 * μ * ∑ x, p x := by positivity
        nlinarith
  intro k hk'
  have h1 := key k hk'
  have h2 : (phi W s (s + k) : ℝ) ≤ 3 := by exact_mod_cast phi_le s (s + k)
  have h3 : (0 : ℝ) ≤ phi W s s := by positivity
  have h4 : 0 ≤ 2 * μ * ∑ x, p x := by positivity
  nlinarith

/-- A candidate with the largest deficit carries the weighted deficit, up to the total
weight. -/
lemma max_deficit {p : Fin 3 → ℝ} (hp : ∀ x, 0 ≤ p x) (s : ℕ) :
    ∃ y, wdef W p s ≤ (∑ x, p x) * W.deficit s y := by
  obtain ⟨y, -, hy⟩ := exists_max_image (univ : Finset (Fin 3)) (W.deficit s) univ_nonempty
  refine ⟨y, ?_⟩
  unfold wdef; rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hy x (mem_univ x)) (hp x)

/-- The length of the window from round `s`: `⌊w(s)/(2Sμ)⌋`, `S` the total weight. -/
def nwin (W : Walk (Fin 3)) (p : Fin 3 → ℝ) (μ : ℝ) (s : ℕ) : ℕ :=
  ⌊wdef W p s / (2 * (∑ x, p x) * μ)⌋₊

/-- The window in the form used: over the next `⌊w/(2Sμ)⌋` rounds the weighted deficit `w`
rises by at most `6Sμ`, `S` the total weight. -/
theorem window' (hs : W.Skew) (ht : W.Top) (hc : Cycle W) {p : Fin 3 → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hk : Kernel W p) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) (hμ0 : 0 < μ) (hS : 0 < ∑ x, p x)
    (s : ℕ) : ∀ k ≤ nwin W p μ s,
      wdef W p (s + k) ≤ wdef W p s + 6 * μ * ∑ x, p x := by
  set S := ∑ x, p x
  set n := nwin W p μ s with hn
  intro k hk'
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp only [add_zero]; nlinarith
  obtain ⟨y, hy⟩ := max_deficit hp s
  have hn1 : 1 ≤ n := le_trans hpos hk'
  have hq : 0 < 2 * S * μ := by positivity
  have hnle : (n : ℝ) ≤ wdef W p s / (2 * S * μ) := Nat.floor_le (div_nonneg
    (wdef_nonneg ht hp s) hq.le)
  have hw : 0 < wdef W p s := by
    have : (1 : ℝ) ≤ wdef W p s / (2 * S * μ) := le_trans (by exact_mod_cast hn1) hnle
    rw [le_div_iff₀ hq] at this; linarith
  have hdy : 0 < W.deficit s y := by
    by_contra h; push Not at h; nlinarith
  have hyL : y ≠ W.L s := fun h => by simp [deficit, h] at hdy
  have hd : μ * n < W.deficit s y := by
    have h1 : μ * n ≤ wdef W p s / (2 * S) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hq] at hnle; linarith
    have h2 : wdef W p s / (2 * S) < W.deficit s y := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  exact window hs ht hc hp hk hμ s n hyL hd k hk'

/-- The rounds at which the windows begin. -/
def starts (W : Walk (Fin 3)) (p : Fin 3 → ℝ) (μ : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => starts W p μ j + max 1 (nwin W p μ (starts W p μ j))

/-- **The growth of the weighted deficit.** Its square grows at most linearly in the number of
rounds: `w(t) ≤ √(A + Bt) + 6Sμ`. -/
theorem wdef_sqrt (hs : W.Skew) (ht : W.Top) (hc : Cycle W) {p : Fin 3 → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hk : Kernel W p) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) (hμ0 : 0 < μ) (hS : 0 < ∑ x, p x) :
    ∃ A B : ℝ, ∀ t : ℕ, wdef W p t ≤ Real.sqrt (A + B * t) + 6 * μ * ∑ x, p x := by
  set S := ∑ x, p x
  set c := 6 * μ * S
  have hc0 : 0 < c := by positivity
  set A := max (wdef W p 0 ^ 2) ((4 * S * μ + c) ^ 2)
  set B := 8 * S * μ * c + c ^ 2
  have hB : 0 ≤ B := by positivity
  set sj := starts W p μ
  -- one window
  have hstep : ∀ j, ∀ k < max 1 (nwin W p μ (sj j)) + 1,
      wdef W p (sj j + k) ≤ wdef W p (sj j) + c := by
    intro j k hk'
    rcases Nat.eq_zero_or_pos (nwin W p μ (sj j)) with h0 | hpos
    · rw [h0] at hk'
      have : k ≤ 1 := by omega
      interval_cases k
      · simp only [add_zero]; linarith
      · have := wdef_rise hs ht hp hk hμ (sj j); nlinarith
    · rw [max_eq_right hpos] at hk'
      exact window' hs ht hc hp hk hμ hμ0 hS (sj j) k (by omega)
  -- at the starts of the windows
  have hinv : ∀ j, wdef W p (sj j) ^ 2 ≤ A + B * sj j := by
    intro j
    induction j with
    | zero => simp [sj, starts, A]
    | succ j ih =>
      set w := wdef W p (sj j)
      set n := nwin W p μ (sj j) with hn_def
      have hsucc : sj (j + 1) = sj j + max 1 n := rfl
      have hw0 : 0 ≤ w := wdef_nonneg ht hp _
      have hw1 := hstep j (max 1 n) (by omega)
      rw [← hsucc] at hw1
      have hw1' : 0 ≤ wdef W p (sj (j + 1)) := wdef_nonneg ht hp _
      by_cases hsmall : w < 4 * S * μ
      · have : wdef W p (sj (j + 1)) ^ 2 ≤ (4 * S * μ + c) ^ 2 := by
          apply pow_le_pow_left₀ hw1'; linarith
        have hA : (4 * S * μ + c) ^ 2 ≤ A := le_max_right _ _
        have : (0 : ℝ) ≤ B * sj (j + 1) := by positivity
        linarith
      · push Not at hsmall
        have hq : 0 < 2 * S * μ := by positivity
        have hn : w / (4 * S * μ) ≤ n := by
          have h1 : w / (2 * S * μ) - 1 < n := by
            have := Nat.lt_floor_add_one (w / (2 * S * μ)); rw [hn_def, nwin]; linarith
          have h2 : w / (4 * S * μ) ≤ w / (2 * S * μ) - 1 := by
            rw [div_le_iff₀ (by positivity)]
            have : w / (2 * S * μ) * (4 * S * μ) = 2 * w := by field_simp; ring
            nlinarith
          linarith
        have hΔ : w / (4 * S * μ) ≤ ((max 1 n : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 n
          linarith
        have hcast : (sj (j + 1) : ℝ) = sj j + ((max 1 n : ℕ) : ℝ) := by rw [hsucc]; push_cast; ring
        have hsq : wdef W p (sj (j + 1)) ^ 2 ≤ (w + c) ^ 2 := pow_le_pow_left₀ hw1' hw1 2
        have h4 : w ≤ 4 * S * μ * ((max 1 n : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hΔ; linarith
        have h5 : c ^ 2 ≤ c ^ 2 * (w / (4 * S * μ)) := by
          have : 1 ≤ w / (4 * S * μ) := by rw [le_div_iff₀ (by positivity)]; linarith
          nlinarith
        have h6 : c ^ 2 * (w / (4 * S * μ)) ≤ c ^ 2 * ((max 1 n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hΔ (by positivity)
        rw [hcast]
        nlinarith
  -- any round lies in a window
  have hgrow : ∀ j, j ≤ sj j := by
    intro j; induction j with
    | zero => simp [sj, starts]
    | succ j ih =>
      show j + 1 ≤ sj j + max 1 (nwin W p μ (sj j))
      have := le_max_left 1 (nwin W p μ (sj j)); omega
  refine ⟨A, B, fun t => ?_⟩
  have hex : ∃ j, t < sj (j + 1) := ⟨t, by have := hgrow (t + 1); omega⟩
  classical
  set j := Nat.find hex
  have hj : t < sj (j + 1) := Nat.find_spec hex
  have hj' : sj j ≤ t := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; simp [sj, starts]
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this; omega
  have hsucc : sj (j + 1) = sj j + max 1 (nwin W p μ (sj j)) := rfl
  have h1 := hstep j (t - sj j) (by omega)
  rw [show sj j + (t - sj j) = t by omega] at h1
  have h2 : wdef W p (sj j) ≤ Real.sqrt (A + B * t) := by
    apply Real.le_sqrt_of_sq_le
    have := hinv j
    have : (sj j : ℝ) ≤ t := by exact_mod_cast hj'
    nlinarith
  linarith

/-- The maximal lottery of the cycle, unnormalised: `(m 1 2, m 2 0, m 0 1)`. -/
def pc (W : Walk (Fin 3)) (x : Fin 3) : ℝ := W.m (x + 1) (x + 2)

lemma pc_pos (hc : Cycle W) (x : Fin 3) : 0 < pc W x := by
  have h := hc (x + 2)
  unfold pc
  rwa [fin_add22] at h

lemma pc_kernel (hs : W.Skew) : Kernel W (pc W) := by
  have h10 := hs 1 0; have h21 := hs 2 1; have h02 := hs 0 2
  have h00 := m_self hs 0; have h11 := m_self hs 1; have h22 := m_self hs 2
  intro y
  fin_cases y <;> simp [Fin.sum_univ_three, pc] <;>
    simp only [h10, h21, h02, h00, h11, h22] <;> ring

/-- **Convergence in rounds for three candidates.** For margins that form a cycle, any starting
scores and any rule for ties, the margin of every candidate against the lottery of past leaders,
times the number of rounds `t`, is at most a constant times `√t + 1`. So the frequencies of the
leaders approach the maximal lottery at the rate `1/√t`. -/
theorem three (hs : W.Skew) (ht : W.Top) (hc : Cycle W) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ) :
    ∃ K : ℝ, ∀ (t : ℕ) (x : Fin 3), W.U t x ≤ K * (Real.sqrt t + 1) := by
  have hp : ∀ x, 0 ≤ pc W x := fun x => (pc_pos hc x).le
  have hk := pc_kernel hs
  have hμ0 : 0 < μ := lt_of_lt_of_le (hc 0) (le_trans (le_abs_self _) (hμ _ _))
  have hS : 0 < ∑ x, pc W x := sum_pos (fun x _ => pc_pos hc x) univ_nonempty
  obtain ⟨A, B, hAB⟩ := wdef_sqrt hs ht hc hp hk hμ hμ0 hS
  set S := ∑ x, pc W x
  -- the handicap of `x` grows by at most `w(t)/p_x`
  have ha : ∀ t x, W.handicap t x ≤ W.handicap 0 x + wdef W (pc W) t / pc W x := by
    intro t x
    have hmono : ∀ y, W.handicap 0 y ≤ W.handicap t y := by
      intro y; induction t with
      | zero => exact le_rfl
      | succ t ih => exact le_trans ih (handicap_mono hs ht t y)
    have e1 := wdef_eq hs hk t
    have e0 := wdef_eq hs hk 0
    have hsum : pc W x * (W.handicap t x - W.handicap 0 x) ≤
        ∑ y, pc W y * (W.handicap t y - W.handicap 0 y) :=
      single_le_sum (f := fun y => pc W y * (W.handicap t y - W.handicap 0 y))
        (fun y _ => mul_nonneg (hp y) (by linarith [hmono y])) (mem_univ x)
    simp only [mul_sub, sum_sub_distrib] at hsum
    have hw0 := wdef_nonneg ht hp 0
    have : W.handicap t x - W.handicap 0 x ≤ wdef W (pc W) t / pc W x := by
      rw [le_div_iff₀ (pc_pos hc x)]
      nlinarith
    linarith
  let K0 := ∑ x, |W.handicap 0 x - W.Z0 x|
  let pm := ∑ x, (pc W x)⁻¹
  refine ⟨K0 + pm * (Real.sqrt |A| + Real.sqrt |B| + 6 * μ * S), fun t x => ?_⟩
  have hU : W.U t x ≤ W.handicap t x - W.Z0 x := by
    rw [identity hs]; linarith [deficit_nonneg ht t x]
  have h1 := ha t x
  have h2 := hAB t
  have hsq : Real.sqrt (A + B * t) ≤ Real.sqrt |A| + Real.sqrt |B| * Real.sqrt t := by
    rw [← Real.sqrt_mul (abs_nonneg _)]
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (by positivity)]
    have : A + B * t ≤ |A| + |B| * t := by
      have : B * t ≤ |B| * t := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
      linarith [le_abs_self A]
    nlinarith [Real.sqrt_nonneg |A|, Real.sqrt_nonneg (|B| * t)]
  have hK0 : W.handicap 0 x - W.Z0 x ≤ K0 :=
    le_trans (le_abs_self _) (single_le_sum (f := fun y => |W.handicap 0 y - W.Z0 y|)
      (fun y _ => abs_nonneg _) (mem_univ x))
  have hpm : (pc W x)⁻¹ ≤ pm :=
    single_le_sum (f := fun y => (pc W y)⁻¹) (fun y _ => (inv_pos.2 (pc_pos hc y)).le)
      (mem_univ x)
  have hw0 := wdef_nonneg ht hp t
  have hst := Real.sqrt_nonneg (t : ℝ)
  have hwle : wdef W (pc W) t ≤ (Real.sqrt |A| + Real.sqrt |B| + 6 * μ * S) * (Real.sqrt t + 1) := by
    have : Real.sqrt |A| + Real.sqrt |B| * Real.sqrt t + 6 * μ * S ≤
        (Real.sqrt |A| + Real.sqrt |B| + 6 * μ * S) * (Real.sqrt t + 1) := by
      have := Real.sqrt_nonneg |A|; have := Real.sqrt_nonneg |B|
      have : 0 ≤ 6 * μ * S := by positivity
      nlinarith
    linarith
  have h3 : wdef W (pc W) t / pc W x ≤ pm * ((Real.sqrt |A| + Real.sqrt |B| + 6 * μ * S) *
      (Real.sqrt t + 1)) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul hpm hwle hw0 (le_trans (inv_pos.2 (pc_pos hc x)).le hpm)
  have hK0' : 0 ≤ K0 := sum_nonneg fun y _ => abs_nonneg _
  nlinarith

end Three

end LeaderThree
