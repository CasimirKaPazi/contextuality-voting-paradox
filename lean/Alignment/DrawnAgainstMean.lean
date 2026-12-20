/-
  What is drawn against the mean: *Who Can Compute Whom* (`notes/alignment/who-computes-whom.md`, the remark
  after Proposition 1).

  At every stage an action is drawn from a lottery that depends on the actions drawn before, and the payoffs of
  the stage may depend on them too. A history is the list of the actions drawn, the latest first, and
  `expect p n h F` is the expectation of F after n more stages from h on, by recursion.

  * `moment`: the exponential moment of the distance between the means under the lotteries and the payoffs
    drawn is at most exp(λ²T/8), by Hoeffding's lemma stage by stage.
  * `azuma`: so the payoffs drawn over T stages fall short of the means by s or more with chance at most
    exp(−2s²/T) (the inequality of Azuma and Hoeffding for this case).
  * `drawn_weights`: with the rule of weights of Proposition 1, the payoffs drawn fall short of the best constant
    action by √(T ln m/2) + s or more with chance at most exp(−2s²/T), against payoffs that see all
    earlier draws.
-/
module

public import Mathlib
public import Alignment.WhoComputesWhom

@[expose] public section

open Finset Real WhoComputesWhom

namespace DrawnAgainstMean

variable {A : Type*} [Fintype A]

/-- The expectation of F after n more stages, from the history h on. -/
def expect (p : List A → A → ℝ) : ℕ → List A → (List A → ℝ) → ℝ
  | 0, h, F => F h
  | n + 1, h, F => ∑ a, p h a * expect p n (a :: h) F

/-- The payoffs drawn along a history. -/
def got (u : List A → A → ℝ) : List A → ℝ
  | [] => 0
  | a :: h => got u h + u h a

/-- The means of the payoffs under the lotteries of the stages. -/
def mean (p u : List A → A → ℝ) : List A → ℝ
  | [] => 0
  | _ :: h => mean p u h + ∑ b, p h b * u h b

variable {p u : List A → A → ℝ}

/-- Only the histories of the length reached matter. -/
lemma expect_mono (hp : ∀ h a, 0 ≤ p h a) {F G : List A → ℝ} (n : ℕ) (h : List A)
    (hFG : ∀ g : List A, g.length = n + h.length → F g ≤ G g) : expect p n h F ≤ expect p n h G := by
  induction n generalizing h with
  | zero => exact hFG h (by simp)
  | succ n ih =>
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (ih (a :: h) fun g hg => hFG g (by rw [hg, List.length_cons]; omega)) (hp h a)

lemma expect_smul (c : ℝ) (F : List A → ℝ) (n : ℕ) (h : List A) :
    expect p n h (fun g => c * F g) = c * expect p n h F := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, mul_sum]
    exact sum_congr rfl fun a _ => by ring

/-- **The exponential moment.** -/
theorem moment (hp : ∀ h a, 0 ≤ p h a) (hp1 : ∀ h, ∑ a, p h a = 1)
    (hu : ∀ h a, 0 ≤ u h a ∧ u h a ≤ 1) (l : ℝ) (n : ℕ) (h : List A) :
    expect p n h (fun g => exp (l * (mean p u g - got u g))) ≤
      exp (l * (mean p u h - got u h) + n * (l ^ 2 / 8)) := by
  induction n generalizing h with
  | zero => simp [expect]
  | succ n ih =>
    set m := ∑ b, p h b * u h b with hm
    have hH := hoeffding_finite (p h) (hp h) (hp1 h) (u h) (hu h) (-l)
    rw [← hm] at hH
    calc expect p (n + 1) h (fun g => exp (l * (mean p u g - got u g)))
        ≤ ∑ a, p h a * exp (l * (mean p u (a :: h) - got u (a :: h)) + n * (l ^ 2 / 8)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (a :: h)) (hp h a)
      _ = exp (l * (mean p u h - got u h) + l * m + n * (l ^ 2 / 8)) *
            ∑ a, p h a * exp (-l * u h a) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_left_comm, ← exp_add]
          congr 2
          simp only [mean, got, ← hm]
          ring
      _ ≤ exp (l * (mean p u h - got u h) + l * m + n * (l ^ 2 / 8)) *
            exp (-l * m + (-l) ^ 2 / 8) := mul_le_mul_of_nonneg_left hH (exp_pos _).le
      _ = _ := by
          rw [← exp_add]
          congr 1
          push_cast
          ring

open Classical in
/-- **What is drawn against the mean.** Over T stages the payoffs drawn fall short of the means under the lotteries
by s or more with chance at most exp(−2s²/T). -/
theorem azuma (hp : ∀ h a, 0 ≤ p h a) (hp1 : ∀ h, ∑ a, p h a = 1)
    (hu : ∀ h a, 0 ≤ u h a ∧ u h a ≤ 1) {T : ℕ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    expect p T [] (fun g => if got u g + s ≤ mean p u g then 1 else 0) ≤ exp (-2 * s ^ 2 / T) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set l := 4 * s / T with hl
  have l0 : 0 ≤ l := by positivity
  calc expect p T [] (fun g => if got u g + s ≤ mean p u g then 1 else 0)
      ≤ expect p T [] (fun g => exp (-(l * s)) * exp (l * (mean p u g - got u g))) := by
        refine expect_mono hp T [] fun g _ => ?_
        rw [← exp_add]
        split_ifs with h
        · refine one_le_exp ?_
          have := mul_le_mul_of_nonneg_left (show s ≤ mean p u g - got u g by linarith) l0
          linarith
        · exact (exp_pos _).le
    _ = exp (-(l * s)) * expect p T [] (fun g => exp (l * (mean p u g - got u g))) :=
        expect_smul _ _ _ _
    _ ≤ exp (-(l * s)) * exp (l * (mean p u [] - got u []) + T * (l ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left (moment hp hp1 hu l T []) (exp_pos _).le
    _ = exp (-2 * s ^ 2 / T) := by
        rw [← exp_add]
        congr 1
        simp only [mean, got, hl]
        field_simp
        ring

/-! ### The rule of weights -/

section Weights

variable [Nonempty A]

/-- The payoff vectors along a history: stage s has the payoffs after the first s draws. -/
def along (u : List A → A → ℝ) (h : List A) (s : ℕ) : A → ℝ := u (h.drop (h.length - s))

/-- The rule of weights, computed from the payoff vectors of the stages before. -/
noncomputable def rule (η : ℝ) (u : List A → A → ℝ) (h : List A) : A → ℝ :=
  weights η (along u h) h.length

omit [Fintype A] [Nonempty A] in
lemma along_cons (u : List A → A → ℝ) (a : A) (h : List A) {s : ℕ} (hs : s ≤ h.length) :
    along u (a :: h) s = along u h s := by
  unfold along
  rw [List.length_cons, show h.length + 1 - s = (h.length - s) + 1 by omega, List.drop_succ_cons]

omit [Nonempty A] in
/-- The means along a history are those of Proposition 1 for its sequence of payoff vectors. -/
lemma mean_rule (η : ℝ) (u : List A → A → ℝ) (h : List A) :
    mean (rule η u) u h = ∑ t ∈ range h.length, gain η (along u h) t := by
  induction h with
  | nil => simp [mean]
  | cons a h ih =>
    have hg : ∀ t ≤ h.length, gain η (along u (a :: h)) t = gain η (along u h) t := fun t ht => by
      unfold gain
      rw [weights_past η (u := along u (a :: h)) (v := along u h) (t := t)
        fun s hs => along_cons u a h (hs.le.trans ht), along_cons u a h ht]
    rw [List.length_cons, sum_range_succ, hg _ le_rfl,
      sum_congr rfl fun t ht => hg t (mem_range.1 ht).le, ← ih]
    simp [mean, gain, rule, along]

open Classical in
/-- **The rule of weights, for what is drawn.** With the weights of Proposition 1, the payoffs drawn over T stages
fall short of the payoffs of the constant action a by √(T ln m/2) + s or more with chance at most
exp(−2s²/T); the payoffs may depend on all earlier draws, and a may be chosen afterwards. -/
theorem drawn_weights (hA : 1 < Fintype.card A) {T : ℕ} (hT : 0 < T)
    (hu : ∀ h a, 0 ≤ u h a ∧ u h a ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    expect (rule (√(8 * log (Fintype.card A) / T)) u) T []
      (fun g => if ∃ a, got u g + √(T * log (Fintype.card A) / 2) + s ≤ cum (along u g) T a
        then 1 else 0) ≤ exp (-2 * s ^ 2 / T) := by
  set η := √(8 * log (Fintype.card A) / T)
  have h0 : ∀ h a, 0 ≤ rule η u h a := fun h a => weights_nonneg _ _ _ _
  refine (expect_mono h0 T [] fun g hg => ?_).trans
    (azuma (u := u) h0 (fun h => weights_sum _ _ _) hu hT hs)
  have hlen : g.length = T := by simpa using hg
  by_cases h : ∃ a, got u g + √(T * log (Fintype.card A) / 2) + s ≤ cum (along u g) T a
  · obtain ⟨a, ha⟩ := h
    have h1 := prop1_tuned hA hT (along u g) (fun t b => hu _ b) a
    have h2 := mean_rule η u g
    rw [hlen] at h2
    have h3 : got u g + s ≤ mean (rule η u) u g := by rw [h2]; linarith
    rw [ite_eq_left ⟨a, ha⟩, ite_eq_left h3]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

end Weights

end DrawnAgainstMean
