/-
  *The Leader Rule with Memory as Fictitious Play* (`notes/alignment/leader-rule-fictitious-play.md`, Section 2): which
  starts have a play in continuous time, for three candidates in a cycle.

  * `play_of_phases`: a sequence of phases, in each of which one candidate leads, one is second and the scores move in
    straight lines, gives a play, if the order is right at both ends of every phase and the durations add up to
    infinity. Phases of length zero are allowed. For any number of candidates.
  * `stp`: for three candidates in a cycle, x beating x + 1, the phases follow one another by a fixed rule. A leader x has
    x + 1 as its second until x + 2 catches up with x + 1, and then x + 2 until this one takes the lead.
  * `inv_stp`: with c the sum of the two highest scores and u the distances of the two others below c/2, each weighted by
    the margin between the two candidates that are left, the sum V of the weighted distances is the same at all times.
  * `dur_ge`: so every lead after the first lasts at least V divided by the square of the sum of the margins, and the
    changes of lead cannot pile up.
  * `exists_play`, `play_iff`: **in a cycle of three a start has a play exactly if the scores are not all equal.**

  Not here: that the play is periodic and shares the leads of every turn as the maximal lottery does; three candidates
  with a Condorcet winner, where the lead changes finitely often; four and more candidates.
-/
module

public import Mathlib
public import Alignment.ContinuousLeader

@[expose] public section

open Finset Filter Topology MeasureTheory ClonesMaximal

namespace LeaderPlayExists

open ContinuousLeader (Play)

/-! ### Phases -/

section Phases

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The rate of x while a leads and b is second. -/
def rate (m : C → C → ℝ) (a b x : C) : ℝ := if x = a then m a b else m x a

lemma rate_le (m : C → C → ℝ) (a b x : C) : |rate m a b x| ≤ ∑ p : C × C, |m p.1 p.2| := by
  unfold rate
  split_ifs
  · exact single_le_sum (f := fun p : C × C => |m p.1 p.2|) (fun _ _ => abs_nonneg _) (mem_univ (a, b))
  · exact single_le_sum (f := fun p : C × C => |m p.1 p.2|) (fun _ _ => abs_nonneg _) (mem_univ (x, a))

/-- An inequality between two straight lines that holds at both ends holds between them. -/
lemma between {p q u v s d : ℝ} (h0 : p ≤ q) (h1 : p + d * u ≤ q + d * v) (hs : 0 ≤ s) (hd : s ≤ d) :
    p + s * u ≤ q + s * v := by
  rcases le_total u v with h | h
  · have := mul_le_mul_of_nonneg_left h hs
    linarith
  · have := mul_le_mul_of_nonneg_right hd (sub_nonneg.2 h)
    nlinarith

/-- A sequence of phases: scores at the beginnings, leaders, seconds and durations. -/
structure Phases (m : C → C → ℝ) (z : ℕ → C → ℝ) (l r : ℕ → C) (d : ℕ → ℝ) : Prop where
  dur : ∀ n, 0 ≤ d n
  next : ∀ n x, z (n + 1) x = z n x + d n * rate m (l n) (r n) x
  ne : ∀ n, l n ≠ r n
  first : ∀ n, z n (r n) ≤ z n (l n) ∧ z (n + 1) (r n) ≤ z (n + 1) (l n)
  second : ∀ n x, x ≠ l n → z n x ≤ z n (r n) ∧ z (n + 1) x ≤ z (n + 1) (r n)
  long : Tendsto (fun n => ∑ i ∈ range n, d i) atTop atTop

variable {m : C → C → ℝ} {z : ℕ → C → ℝ} {l r : ℕ → C} {d : ℕ → ℝ}

theorem play_of_phases (h : Phases m z l r d) :
    ∃ (Z : ℝ → C → ℝ) (L R : ℝ → C), (∃ N : ℝ → ℕ, Monotone N ∧ L = l ∘ N) ∧ Z 0 = z 0 ∧ Play m Z L R := by
  classical
  set τ : ℕ → ℝ := fun n => ∑ i ∈ range n, d i with hτ
  have τ0 : τ 0 = 0 := by simp [hτ]
  have τs : ∀ n, τ (n + 1) = τ n + d n := fun n => by simp [hτ, sum_range_succ]
  have mono : Monotone τ := monotone_nat_of_le_succ fun n => by rw [τs]; linarith [h.dur n]
  have ex : ∀ t, ∃ n, t < τ (n + 1) := fun t => by
    obtain ⟨n, hn⟩ := (h.long.eventually_gt_atTop t).exists
    exact ⟨n, hn.trans_le (mono n.le_succ)⟩
  set N : ℝ → ℕ := fun t => Nat.find (ex t) with hN
  have up : ∀ t, t < τ (N t + 1) := fun t => Nat.find_spec (ex t)
  have low : ∀ t, 0 ≤ t → τ (N t) ≤ t := fun t ht => by
    rcases Nat.eq_zero_or_pos (N t) with h0 | h0
    · rw [h0, τ0]; exact ht
    · obtain ⟨k, hk⟩ : ∃ k, N t = k + 1 := ⟨N t - 1, by omega⟩
      have := Nat.find_min (ex t) (m := k) (by change k < N t; omega)
      rw [hk]; exact not_lt.1 this
  have least : ∀ t n, t < τ (n + 1) → N t ≤ n := fun t n hn => Nat.find_min' (ex t) hn
  have Neq : ∀ t n, τ n ≤ t → t < τ (n + 1) → N t = n := fun t n h1 h2 => by
    refine le_antisymm (least t n h2) ?_
    by_contra hlt
    have := mono (show N t + 1 ≤ n by omega)
    linarith [up t]
  have Nmono : Monotone N := fun s t hst => least s _ (hst.trans_lt (up t))
  set v : ℕ → C → ℝ := fun n => rate m (l n) (r n) with hv
  set Z : ℝ → C → ℝ := fun t x => z (N t) x + (t - τ (N t)) * v (N t) x with hZ
  -- phases of length zero do not move the scores
  have still : ∀ k n, τ (n + k) = τ n → z (n + k) = z n := by
    intro k
    induction k with
    | zero => intro n _; rfl
    | succ k ih =>
      intro n hk
      have e := τs (n + k)
      have a := mono (show n ≤ n + k by omega)
      have b := h.dur (n + k)
      rw [← add_assoc] at hk ⊢
      have d0 : d (n + k) = 0 := by linarith
      rw [← ih n (by linarith)]
      funext x
      rw [h.next, d0, zero_mul, add_zero]
  have vertex : ∀ n, Z (τ n) = z n := fun n => by
    have pos : 0 ≤ τ n := τ0 ▸ mono (Nat.zero_le n)
    have a := low _ pos
    have b : n ≤ N (τ n) := by
      by_contra hlt
      have := mono (show N (τ n) + 1 ≤ n by omega)
      linarith [up (τ n)]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le b
    have c : τ (n + k) = τ n := le_antisymm (hk ▸ a) (mono (by omega))
    funext x
    change z (N (τ n)) x + (τ n - τ (N (τ n))) * v (N (τ n)) x = z n x
    rw [hk, c, still k n c, sub_self, zero_mul, add_zero]
  have line : ∀ n t x, τ n ≤ t → t ≤ τ (n + 1) → Z t x = z n x + (t - τ n) * v n x := fun n t x h1 h2 => by
    rcases h2.lt_or_eq with h2 | h2
    · change z (N t) x + (t - τ (N t)) * v (N t) x = _
      rw [Neq t n h1 h2]
    · rw [h2, vertex, h.next, τs]; ring
  have aff : ∀ n x t, HasDerivAt (fun s => z n x + (s - τ n) * v n x) (v n x) t := fun n x t => by
    simpa using (((hasDerivAt_id t).sub_const (τ n)).mul_const (v n x)).const_add (z n x)
  have cont : ∀ x n, ContinuousOn (fun t => Z t x) (Set.Icc 0 (τ n)) := by
    intro x n
    induction n with
    | zero => rw [τ0, Set.Icc_self]; exact continuousOn_singleton _ _
    | succ n ih =>
      rw [← Set.Icc_union_Icc_eq_Icc (τ0 ▸ mono (Nat.zero_le n)) (mono n.le_succ)]
      refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      exact ContinuousOn.congr (fun t _ => (aff n x t).continuousAt.continuousWithinAt) fun t ht => line n t x ht.1 ht.2
  have right : ∀ x t, 0 ≤ t → HasDerivWithinAt (fun s => Z s x) (v (N t) x) (Set.Ici t) t := fun x t ht => by
    refine (aff (N t) x t).hasDerivWithinAt.congr_of_eventuallyEq ?_ (line _ t x (low t ht) (up t).le)
    filter_upwards [Ico_mem_nhdsGE (up t)] with s hs
    exact line _ s x ((low t ht).trans hs.1) hs.2.le
  set K : ℝ := ∑ p : C × C, |m p.1 p.2| with hK
  have K0 : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  have lip : ∀ x s t, 0 ≤ s → s ≤ t → |Z t x - Z s x| ≤ K * (t - s) := fun x s t hs hst => by
    have ct := (cont x (N t + 1)).mono (Set.Icc_subset_Icc hs (up t).le)
    exact norm_image_sub_le_of_norm_deriv_right_le_segment ct (fun y hy => right x y (hs.trans hy.1))
      (fun y _ => rate_le m _ _ x) t ⟨hst, le_rfl⟩
  have inside : ∀ t, 0 ≤ t → 0 ≤ t - τ (N t) ∧ t - τ (N t) ≤ d (N t) := fun t ht => by
    have := up t
    rw [τs] at this
    exact ⟨sub_nonneg.2 (low t ht), by linarith⟩
  refine ⟨Z, l ∘ N, r ∘ N, ⟨N, Nmono, rfl⟩, by rw [← vertex 0, τ0], ⟨?_, fun t _ => h.ne _, ?_, ?_, ?_⟩⟩
  · intro x T hT
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨K, K0⟩) (LipschitzOnWith.of_dist_le_mul ?_)
    rw [Set.uIcc_of_le hT]
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ K * _
    rcases le_total s t with c | c
    · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 c)]
      exact lip x s t hs.1 c
    · rw [abs_of_nonneg (sub_nonneg.2 c)]
      exact lip x t s ht.1 c
  · intro t ht
    have e := h.first (N t)
    rw [h.next, h.next] at e
    exact between e.1 e.2 (inside t ht).1 (inside t ht).2
  · intro t ht x hx
    have e := h.second (N t) x hx
    rw [h.next, h.next] at e
    exact between e.1 e.2 (inside t ht).1 (inside t ht).2
  · filter_upwards [(Set.countable_range τ).ae_notMem volume] with t hr ht x
    have a : τ (N t) < t := lt_of_le_of_ne (low t ht) fun e => hr ⟨_, e⟩
    refine (aff (N t) x t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds a (up t)] with s hs
    exact line _ s x hs.1.le hs.2.le

end Phases

/-! ### Three candidates in a cycle -/

variable {m : Fin 3 → Fin 3 → ℝ}

/-- A state: the leader x, whether its second is x + 1, and the scores. -/
abbrev St := Fin 3 × Bool × (Fin 3 → ℝ)

/-- The second. -/
def sec (s : St) : Fin 3 := if s.2.1 then s.1 + 1 else s.1 + 2

/-- The time until the next change: until x + 2 catches up with x + 1, or until x + 2 catches up with x. -/
noncomputable def dur (m : Fin 3 → Fin 3 → ℝ) (s : St) : ℝ :=
  if s.2.1 then (s.2.2 (s.1 + 1) - s.2.2 (s.1 + 2)) / (m (s.1 + 2) s.1 + m s.1 (s.1 + 1))
  else (s.2.2 s.1 - s.2.2 (s.1 + 2)) / (2 * m (s.1 + 2) s.1)

/-- The next state. -/
noncomputable def stp (m : Fin 3 → Fin 3 → ℝ) (s : St) : St :=
  (if s.2.1 then s.1 else s.1 + 2, !s.2.1, fun y => s.2.2 y + dur m s * rate m s.1 (sec s) y)

/-- The order of the scores that belongs to a state. -/
def Good (s : St) : Prop :=
  s.2.2 (sec s) ≤ s.2.2 s.1 ∧ ∀ x, x ≠ s.1 → s.2.2 x ≤ s.2.2 (sec s)

/-- The weighted distances below half the sum of the two highest scores. -/
noncomputable def V (m : Fin 3 → Fin 3 → ℝ) (s : St) : ℝ :=
  ((s.2.2 s.1 + s.2.2 (sec s)) / 2 - s.2.2 (s.1 + 1)) * m (s.1 + 2) s.1 +
    ((s.2.2 s.1 + s.2.2 (sec s)) / 2 - s.2.2 (s.1 + 2)) * m s.1 (s.1 + 1)

lemma fin_facts : ∀ x : Fin 3, x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 ∧ x + 2 + 1 = x ∧ x + 2 + 2 = x + 1 ∧
    ∀ y, y = x ∨ y = x + 1 ∨ y = x + 2 := by decide

variable (hs : Skew m) (hp : ∀ x, 0 < m x (x + 1))

include hs hp in
/-- One step: the order is right at its beginning and its end and for the next state, and V does not change. -/
lemma step (s : St) (g : Good s) : 0 ≤ dur m s ∧ Good (stp m s) ∧
    ((stp m s).2.2 (sec s) ≤ (stp m s).2.2 s.1 ∧ ∀ x, x ≠ s.1 → (stp m s).2.2 x ≤ (stp m s).2.2 (sec s)) ∧
    V m (stp m s) = V m s ∧ (s.2.1 = true → dur m (stp m s) =
      V m s / ((m s.1 (s.1 + 1) + m (s.1 + 2) s.1) * m (s.1 + 2) s.1)) := by
  obtain ⟨x, k, z⟩ := s
  obtain ⟨n1, n2, n3, w1, w2, all⟩ := fin_facts x
  have A := hp x
  have B := hp (x + 2)
  rw [w1] at B
  have e1 : m (x + 1) x = -m x (x + 1) := hs _ _
  have e2 : m x (x + 2) = -m (x + 2) x := hs _ _
  have AB : m (x + 2) x + m x (x + 1) ≠ 0 := by positivity
  have BA : m x (x + 1) + m (x + 2) x ≠ 0 := by positivity
  cases k
  · obtain ⟨g1, g2⟩ := g
    have g3 := g2 (x + 1) n1
    simp only [sec, Bool.false_eq_true, ite_false] at g1 g3
    set D := (z x - z (x + 2)) / (2 * m (x + 2) x) with hD
    have D0 : 0 ≤ D := div_nonneg (by linarith) (by positivity)
    have eD : D * (2 * m (x + 2) x) = z x - z (x + 2) := div_mul_cancel₀ _ (by positivity)
    have q : stp m (x, false, z) = (x + 2, true, fun y => z y + D * rate m x (x + 2) y) := rfl
    have r0 : rate m x (x + 2) x = -m (x + 2) x := by rw [rate, ite_eq_left rfl, e2]
    have r1 : rate m x (x + 2) (x + 1) = -m x (x + 1) := by rw [rate, ite_eq_right n1, e1]
    have r2 : rate m x (x + 2) (x + 2) = m (x + 2) x := by rw [rate, ite_eq_right n2]
    have dA : 0 ≤ D * m x (x + 1) := by positivity
    have dB : 0 ≤ D * m (x + 2) x := by positivity
    refine ⟨D0, ?_, ?_, ?_, fun h => absurd h (by simp)⟩
    · rw [q]
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [sec, ite_true, w1, r0, r2]; linarith
      · simp only [sec, ite_true, w1, r0]
        rcases all y with rfl | rfl | rfl
        · rw [r0]
        · rw [r1]; linarith
        · exact absurd rfl hy
    · rw [q]
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [sec, Bool.false_eq_true, ite_false, r0, r2]; linarith
      · simp only [sec, Bool.false_eq_true, ite_false, r2]
        rcases all y with rfl | rfl | rfl
        · exact absurd rfl hy
        · rw [r1]; linarith
        · rw [r2]
    · rw [q]
      simp only [V, sec, ite_true, Bool.false_eq_true, ite_false, w1, w2, r0, r1, r2]
      have : z (x + 2) = z x - D * (2 * m (x + 2) x) := by linarith
      rw [this]; ring
  · obtain ⟨g1, g2⟩ := g
    have g3 := g2 (x + 2) n2
    simp only [sec, ite_true] at g1 g3
    set D := (z (x + 1) - z (x + 2)) / (m (x + 2) x + m x (x + 1)) with hD
    have D0 : 0 ≤ D := div_nonneg (by linarith) (by positivity)
    have eD : D * (m (x + 2) x + m x (x + 1)) = z (x + 1) - z (x + 2) := div_mul_cancel₀ _ AB
    have q : stp m (x, true, z) = (x, false, fun y => z y + D * rate m x (x + 1) y) := rfl
    have r0 : rate m x (x + 1) x = m x (x + 1) := by rw [rate, ite_eq_left rfl]
    have r1 : rate m x (x + 1) (x + 1) = -m x (x + 1) := by rw [rate, ite_eq_right n1, e1]
    have r2 : rate m x (x + 1) (x + 2) = m (x + 2) x := by rw [rate, ite_eq_right n2]
    have dA : 0 ≤ D * m x (x + 1) := by positivity
    have dB : 0 ≤ D * m (x + 2) x := by positivity
    have ez : z (x + 1) = z (x + 2) + D * (m (x + 2) x + m x (x + 1)) := by linarith
    refine ⟨D0, ?_, ?_, ?_, fun _ => ?_⟩
    · rw [q]
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [sec, Bool.false_eq_true, ite_false, r0, r2]; linarith
      · simp only [sec, Bool.false_eq_true, ite_false, r2]
        rcases all y with rfl | rfl | rfl
        · exact absurd rfl hy
        · rw [r1]; linarith
        · rw [r2]
    · rw [q]
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [sec, ite_true, r0, r1]; linarith
      · simp only [sec, ite_true, r1]
        rcases all y with rfl | rfl | rfl
        · exact absurd rfl hy
        · rw [r1]
        · rw [r2]; linarith
    · rw [q]
      simp only [V, sec, ite_true, Bool.false_eq_true, ite_false, r0, r1, r2]
      rw [ez]; ring
    · rw [q]
      simp only [dur, V, sec, ite_true, Bool.false_eq_true, ite_false, r0, r2]
      rw [ez]
      field_simp
      ring

include hs hp in
lemma inv_stp (s : St) (g : Good s) : V m (stp m s) = V m s := (step hs hp s g).2.2.2.1

include hp in
/-- V is positive unless all scores are equal. -/
lemma V_pos (s : St) (g : Good s) (h : ¬ ∀ x y, s.2.2 x = s.2.2 y) : 0 < V m s := by
  obtain ⟨x, k, z⟩ := s
  obtain ⟨n1, n2, n3, w1, w2, all⟩ := fin_facts x
  have A := hp x
  have B := hp (x + 2)
  rw [w1] at B
  obtain ⟨g1, g2⟩ := g
  have a1 := g2 (x + 1) n1
  have a2 := g2 (x + 2) n2
  have c : z (x + 1) < z x ∨ z (x + 2) < z x := by
    by_contra hc
    push Not at hc
    have t : ∀ y, z y = z x := fun y => by
      rcases all y with rfl | rfl | rfl
      · rfl
      · exact le_antisymm (a1.trans g1) hc.1
      · exact le_antisymm (a2.trans g1) hc.2
    exact h fun y y' => (t y).trans (t y').symm
  cases k <;> simp only [sec, V, ite_true, Bool.false_eq_true, ite_false] at g1 a1 a2 ⊢
  · have u1 : 0 ≤ (z x + z (x + 2)) / 2 - z (x + 1) := by linarith
    have u2 : 0 ≤ (z x + z (x + 2)) / 2 - z (x + 2) := by linarith
    rcases eq_or_lt_of_le u2 with e | e
    · have : 0 < (z x + z (x + 2)) / 2 - z (x + 1) := by rcases c with c | c <;> linarith
      positivity
    · positivity
  · have u1 : 0 ≤ (z x + z (x + 1)) / 2 - z (x + 1) := by linarith
    have u2 : 0 < (z x + z (x + 1)) / 2 - z (x + 2) := by rcases c with c | c <;> linarith
    positivity

include hs hp in
/-- The second part of a lead that has a first part lasts at least V over the square of the sum of the margins. -/
lemma dur_ge (s : St) (g : Good s) (hk : s.2.1 = true) (hV : 0 ≤ V m s) :
    V m s / (∑ x, m x (x + 1)) ^ 2 ≤ dur m (stp m s) := by
  rw [(step hs hp s g).2.2.2.2 hk]
  obtain ⟨n1, n2, n3, w1, w2, all⟩ := fin_facts s.1
  have A := hp s.1
  have B := hp (s.1 + 2)
  have e : ∑ x, m x (x + 1) = m s.1 (s.1 + 1) + m (s.1 + 1) (s.1 + 1 + 1) + m (s.1 + 2) (s.1 + 2 + 1) := by
    generalize s.1 = x
    fin_cases x <;> simp only [Fin.sum_univ_three] <;> first | rfl | (simp; ring)
  have Y := hp (s.1 + 1)
  rw [w1] at B e
  rw [e]
  refine div_le_div_of_nonneg_left hV (by positivity) ?_
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) B.le (by linarith)

include hs hp in
/-- **A cycle of three**: every start whose scores are not all equal has a play. -/
theorem exists_play (z0 : Fin 3 → ℝ) (h : ¬ ∀ x y, z0 x = z0 y) :
    ∃ (Z : ℝ → Fin 3 → ℝ) (L R : ℝ → Fin 3), Measurable L ∧ Z 0 = z0 ∧ Play m Z L R := by
  obtain ⟨s0, hz, g0⟩ : ∃ s0 : St, s0.2.2 = z0 ∧ Good s0 := by
    obtain ⟨x, hx⟩ := Finite.exists_max z0
    obtain ⟨n1, n2, n3, w1, w2, all⟩ := fin_facts x
    rcases le_total (z0 (x + 2)) (z0 (x + 1)) with c | c
    · refine ⟨(x, true, z0), rfl, hx _, fun y hy => ?_⟩
      rcases all y with rfl | rfl | rfl
      exacts [absurd rfl hy, le_rfl, c]
    · refine ⟨(x, false, z0), rfl, hx _, fun y hy => ?_⟩
      rcases all y with rfl | rfl | rfl
      exacts [absurd rfl hy, c, le_rfl]
  set st : ℕ → St := fun n => (stp m)^[n] s0 with hst
  have sS : ∀ n, st (n + 1) = stp m (st n) := fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ n, Good (st n) := fun n => by
    induction n with
    | zero => exact g0
    | succ n ih => rw [sS]; exact (step hs hp _ ih).2.1
  have hV : ∀ n, V m (st n) = V m s0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [sS, inv_stp hs hp _ (good n), ih]
  have V0 : 0 < V m s0 := V_pos hp s0 g0 (by rw [hz]; exact h)
  have d0 : ∀ n, 0 ≤ dur m (st n) := fun n => (step hs hp _ (good n)).1
  set δ := V m s0 / (∑ x, m x (x + 1)) ^ 2 with hδ
  have δ0 : 0 < δ := by
    have : 0 < ∑ x, m x (x + 1) := sum_pos (fun x _ => hp x) univ_nonempty
    positivity
  have two : ∀ n, δ ≤ dur m (st (n + 1)) + dur m (st (n + 2)) := fun n => by
    cases hk : (st n).2.1
    · have hk' : (st (n + 1)).2.1 = true := by rw [sS]; simp [stp, hk]
      have := dur_ge hs hp _ (good (n + 1)) hk' (by rw [hV]; exact V0.le)
      rw [hV, ← sS] at this
      linarith [d0 (n + 1)]
    · have := dur_ge hs hp _ (good n) hk (by rw [hV]; exact V0.le)
      rw [hV, ← sS] at this
      linarith [d0 (n + 2)]
  have sums : ∀ k : ℕ, k * δ ≤ ∑ i ∈ range (2 * k + 1), dur m (st i) := fun k => by
    induction k with
    | zero => simpa using d0 0
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ]
      have := two (2 * k)
      push_cast
      linarith
  have long : Tendsto (fun n => ∑ i ∈ range n, dur m (st i)) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun a b hab => ?_) fun b => ?_
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hab) fun i _ _ => d0 i
    · obtain ⟨k, hk⟩ := exists_nat_ge (b / δ)
      exact ⟨2 * k + 1, ((div_le_iff₀ δ0).1 hk).trans (sums k)⟩
  obtain ⟨Z, L, R, ⟨N, hN, hL⟩, hZ, hP⟩ := play_of_phases (m := m) (z := fun n => (st n).2.2) (l := fun n => (st n).1)
    (r := fun n => sec (st n)) (d := fun n => dur m (st n)) ⟨d0, fun n x => by rw [sS]; rfl, fun n => by
      obtain ⟨n1, n2, -⟩ := fin_facts (st n).1
      unfold sec; split_ifs
      exacts [n1.symm, n2.symm], fun n => ⟨(good n).1, by rw [sS]; exact (step hs hp _ (good n)).2.2.1.1⟩,
      fun n x hx => ⟨(good n).2 x hx, by rw [sS]; exact (step hs hp _ (good n)).2.2.1.2 x hx⟩, long⟩
  exact ⟨Z, L, R, hL ▸ (measurable_from_top.comp hN.measurable), hZ.trans hz, hP⟩

include hs hp in
/-- **Which starts have a play, in a cycle of three**: exactly those whose scores are not all equal. -/
theorem play_iff (z0 : Fin 3 → ℝ) :
    (∃ (Z : ℝ → Fin 3 → ℝ) (L R : ℝ → Fin 3), Measurable L ∧ Z 0 = z0 ∧ Play m Z L R) ↔ ¬ ∀ x y, z0 x = z0 y := by
  refine ⟨?_, exists_play hs hp z0⟩
  rintro ⟨Z, L, R, hL, rfl, hP⟩ htie
  refine ContinuousLeader.no_play (p := fun x => m (x + 1) (x + 1 + 1)) hs ?_ (fun x => hp (x + 1)) ?_ hL htie hP
  · intro a b hab
    obtain ⟨n1, n2, n3, w1, w2, all⟩ := fin_facts a
    rcases all b with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact (hp a).ne'
    · have B := hp (a + 2)
      rw [w1] at B
      rw [hs a (a + 2)]
      exact neg_ne_zero.2 B.ne'
  · intro y
    have k0 : m 0 0 = 0 := by linarith [hs 0 0]
    have k1 : m 1 1 = 0 := by linarith [hs 1 1]
    have k2 : m 2 2 = 0 := by linarith [hs 2 2]
    have k3 := hs 1 0
    have k4 := hs 2 1
    have k5 := hs 0 2
    have f : (∑ x : Fin 3, m (x + 1) (x + 1 + 1) * m x y) = m 1 2 * m 0 y + m 2 0 * m 1 y + m 0 1 * m 2 y := by
      rw [Fin.sum_univ_three]; rfl
    rw [f]
    have c : y = 0 ∨ y = 1 ∨ y = 2 := by clear f; revert y; decide
    rcases c with rfl | rfl | rfl
    · rw [k0, k3]; ring
    · rw [k1, k4]; ring
    · rw [k2, k5]; ring

end LeaderPlayExists
