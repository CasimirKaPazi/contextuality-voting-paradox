/-
  Propositions 1 and 2 of *Limits from Statistics and Coding*
  (`notes/strategic-information/limits.md`, Sections 1 and 2).

  Setting. A state ω of a finite set Ω is drawn from π (a probability on Ω),
  and A and B are functions of the state with values in finite sets α and
  β. P a b is the probability that A = a and B = b, and δ the probability
  that the best guess of A from B is wrong: δ = 1 − Σ_b max_a P a b
  (`delta`); `guess` is a best guess, a most likely value of A for each
  value of B.

  Proposition 1 (deficiency as error), the three numbers equal:
  * `prop1_garbling`: every garbling K of B (a lottery over values of A for
    each value of B) is wrong with probability at least δ, and the best
    guess is wrong with probability exactly δ (`prop1_guess`). So the
    weighted deficiency, the least expected distance between A and a
    garbling of B, is δ.
  * `prop1_targets`: for every target with unit range (payoffs between 0 and
    1 for each state and action, any set of actions) and every rule r that
    reads A, the rule r ∘ guess reads B and loses at most δ.
  * `prop1_name`: for the target "name the value of A", the rule that reads
    A gets 1 and no rule that reads B gets more than 1 − δ, and the best
    guess gets exactly 1 − δ. So the largest difference over all targets is
    δ.

  Proposition 2, the second inequality (`prop2_upper`): δ ≤ 1 − 2^(−H(A | B)),
  with H(A | B) the conditional entropy in bits (`condEnt`). The largest
  probability of a distribution is at least 2 to the minus its entropy
  (`max_ge`), and 2^(−x) is convex (Jensen).

  Not here: the first inequality of Proposition 2, which is Fano's
  inequality (cited in the note), and the readings for voters and counts.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace Limits

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Nonempty α]

/-- A probability on the states. -/
structure Prob (π : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ π ω
  sum_one : ∑ ω, π ω = 1

variable (π : Ω → ℝ) (A : Ω → α) (B : Ω → β)

/-- The probability that A = a and B = b. -/
def P (a : α) (b : β) : ℝ := ∑ ω ∈ univ.filter (fun ω => A ω = a ∧ B ω = b), π ω

/-- The probability that the best guess of A from B is wrong. -/
noncomputable def delta : ℝ := 1 - ∑ b, univ.sup' univ_nonempty (fun a => P π A B a b)

/-- A best guess: a most likely value of A for each value of B. -/
noncomputable def guess (b : β) : α :=
  Classical.choose (univ.exists_max_image (fun a => P π A B a b) univ_nonempty)

variable {π A B}

omit [Fintype β] in
lemma guess_max (b : β) : P π A B (guess π A B b) b = univ.sup' univ_nonempty (fun a => P π A B a b) := by
  have h := Classical.choose_spec (univ.exists_max_image (fun a => P π A B a b) univ_nonempty)
  exact le_antisymm (le_sup' (fun a => P π A B a b) (mem_univ _)) (sup'_le _ _ fun a _ => h.2 a (mem_univ a))

omit [Nonempty α] in
/-- An expectation over the states, split by the values of A and B. -/
lemma sum_split (f : α → β → ℝ) : ∑ ω, π ω * f (A ω) (B ω) = ∑ b, ∑ a, P π A B a b * f a b := by
  have h1 : ∀ b a, P π A B a b * f a b =
      ∑ ω, if A ω = a then (if B ω = b then π ω * f a b else 0) else 0 := by
    intro b a
    simp only [P, sum_mul, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases ha : A ω = a <;> by_cases hb : B ω = b <;> simp [ha, hb]
  simp_rw [h1]
  rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp [sum_ite_eq]

omit [Fintype α] [Fintype β] [Nonempty α] in
lemma P_nonneg (hπ : Prob π) (a : α) (b : β) : 0 ≤ P π A B a b :=
  sum_nonneg fun ω _ => hπ.nonneg ω

omit [Nonempty α] in
lemma sum_P (hπ : Prob π) : ∑ b, ∑ a, P π A B a b = 1 := by
  have := sum_split (π := π) (A := A) (B := B) (fun _ _ => 1)
  simp only [mul_one] at this
  rw [← this, hπ.sum_one]

/-- **Proposition 1, garblings.** Every garbling of B is wrong with
    probability at least δ. -/
theorem prop1_garbling (hπ : Prob π) (K : β → α → ℝ) (hK : ∀ b a, 0 ≤ K b a)
    (hK1 : ∀ b, ∑ a, K b a = 1) : delta π A B ≤ ∑ ω, π ω * (1 - K (B ω) (A ω)) := by
  rw [sum_split (fun a b => 1 - K b a)]
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_P hπ, delta]
  apply sub_le_sub_left
  refine sum_le_sum fun b _ => ?_
  calc ∑ a, P π A B a b * K b a ≤ ∑ a, univ.sup' univ_nonempty (fun a => P π A B a b) * K b a :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (le_sup' (fun a => P π A B a b) (mem_univ a)) (hK b a)
    _ = _ := by rw [← mul_sum, hK1, mul_one]

/-- The best guess is wrong with probability exactly δ. -/
theorem prop1_guess (hπ : Prob π) :
    ∑ ω, π ω * (if guess π A B (B ω) = A ω then 0 else 1) = delta π A B := by
  rw [sum_split (fun a b => if guess π A B b = a then 0 else 1)]
  have : ∀ b, ∑ a, P π A B a b * (if guess π A B b = a then (0 : ℝ) else 1) =
      ∑ a, P π A B a b - P π A B (guess π A B b) b := by
    intro b
    rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ (guess π A B b))]
    simp only [↓reduceIte, mul_zero, add_zero]
    rw [← sum_erase_add _ _ (mem_univ (guess π A B b))]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    simp [Ne.symm (ne_of_mem_erase ha)]
  simp only [this, sum_sub_distrib, sum_P hπ, guess_max, delta]

/-- **Proposition 1, targets.** For every target with unit range and every
    rule that reads A, the rule that applies it to the best guess reads B
    and loses at most δ. -/
theorem prop1_targets (hπ : Prob π) {Act : Type*} (u : Ω → Act → ℝ) (hu0 : ∀ ω x, 0 ≤ u ω x)
    (hu1 : ∀ ω x, u ω x ≤ 1) (r : α → Act) :
    ∑ ω, π ω * u ω (r (A ω)) ≤ ∑ ω, π ω * u ω (r (guess π A B (B ω))) + delta π A B := by
  rw [← prop1_guess hπ, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hπ.nonneg ω)
  split_ifs with h
  · rw [h, add_zero]
  · linarith [hu0 ω (r (guess π A B (B ω))), hu1 ω (r (A ω))]

/-- **Proposition 1, the target "name the value of A".** The rule that reads
    A gets 1; no rule that reads B gets more than 1 − δ, and the best guess
    gets that. -/
theorem prop1_name (hπ : Prob π) :
    ∑ ω, π ω * (if A ω = A ω then (1 : ℝ) else 0) = 1 ∧
    (∀ s : β → α, ∑ ω, π ω * (if s (B ω) = A ω then (1 : ℝ) else 0) ≤ 1 - delta π A B) ∧
    ∑ ω, π ω * (if guess π A B (B ω) = A ω then (1 : ℝ) else 0) = 1 - delta π A B := by
  refine ⟨by simp [hπ.sum_one], fun s => ?_, ?_⟩
  · rw [sum_split (fun a b => if s b = a then (1 : ℝ) else 0)]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, delta, sub_sub_cancel]
    exact sum_le_sum fun b _ => le_sup' (fun a => P π A B a b) (mem_univ (s b))
  · rw [sum_split (fun a b => if guess π A B b = a then (1 : ℝ) else 0)]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, delta, sub_sub_cancel,
      guess_max]

/-! ### Proposition 2 -/

variable (π A B) in
/-- The probability that B = b. -/
def PB (b : β) : ℝ := ∑ a, P π A B a b

variable (π A B) in
/-- The conditional entropy of A given B, in bits. -/
noncomputable def condEnt : ℝ := ∑ b, ∑ a, -P π A B a b * Real.logb 2 (P π A B a b / PB π A B b)

omit [Fintype β] in
/-- For one value of B: the largest probability is at least 2 to the minus
    the entropy, both conditional on that value. -/
lemma max_ge (hπ : Prob π) (b : β) (hb : 0 < PB π A B b) :
    (2 : ℝ) ^ (-(∑ a, -P π A B a b * Real.logb 2 (P π A B a b / PB π A B b)) / PB π A B b) ≤
      univ.sup' univ_nonempty (fun a => P π A B a b) / PB π A B b := by
  set M := univ.sup' univ_nonempty (fun a => P π A B a b)
  set S := PB π A B b
  have hM : 0 < M := by
    by_contra h
    push Not at h
    have : S ≤ 0 := by
      unfold S PB
      exact sum_nonpos fun a _ => (le_sup' (fun a => P π A B a b) (mem_univ a)).trans h
    linarith
  -- the entropy is at least −log of the largest probability
  have hH : -Real.logb 2 (M / S) * S ≤ ∑ a, -P π A B a b * Real.logb 2 (P π A B a b / S) := by
    have : -Real.logb 2 (M / S) * S = ∑ a, -P π A B a b * Real.logb 2 (M / S) := by
      rw [← sum_mul, sum_neg_distrib]; unfold S PB; ring
    rw [this]
    refine sum_le_sum fun a _ => ?_
    rcases eq_or_lt_of_le (P_nonneg hπ (A := A) (B := B) a b) with h0 | hpos
    · rw [← h0]; simp
    · have hle : P π A B a b / S ≤ M / S :=
        div_le_div_of_nonneg_right (le_sup' (fun a => P π A B a b) (mem_univ a)) hb.le
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hpos hb) hle
      nlinarith
  have hdiv : -(∑ a, -P π A B a b * Real.logb 2 (P π A B a b / S)) / S ≤ Real.logb 2 (M / S) := by
    rw [div_le_iff₀ hb]; linarith
  calc (2 : ℝ) ^ (-(∑ a, -P π A B a b * Real.logb 2 (P π A B a b / S)) / S)
      ≤ (2 : ℝ) ^ Real.logb 2 (M / S) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    _ = M / S := Real.rpow_logb (by norm_num) (by norm_num) (div_pos hM hb)

/-- **Proposition 2, the second inequality.** δ ≤ 1 − 2^(−H(A | B)). -/
theorem prop2_upper (hπ : Prob π) : delta π A B ≤ 1 - (2 : ℝ) ^ (-condEnt π A B) := by
  unfold delta
  suffices h : (2 : ℝ) ^ (-condEnt π A B) ≤ ∑ b, univ.sup' univ_nonempty (fun a => P π A B a b) by
    linarith
  set T := univ.filter fun b => 0 < PB π A B b
  have hPB0 : ∀ b, b ∉ T → ∀ a, P π A B a b = 0 := by
    intro b hb a
    have hle : PB π A B b ≤ 0 := not_lt.1 fun h => hb (mem_filter.2 ⟨mem_univ b, h⟩)
    have := sum_eq_zero_iff_of_nonneg (fun a _ => P_nonneg hπ (A := A) (B := B) a b) |>.1
      (le_antisymm hle (sum_nonneg fun a _ => P_nonneg hπ a b))
    exact this a (mem_univ a)
  -- the conditional entropy as a weighted average over T
  let H : β → ℝ := fun b => (∑ a, -P π A B a b * Real.logb 2 (P π A B a b / PB π A B b)) /
    PB π A B b
  have hcond : condEnt π A B = ∑ b ∈ T, PB π A B b * H b := by
    unfold condEnt
    rw [← sum_subset (subset_univ T) (fun b _ hb => by simp [hPB0 b hb])]
    refine sum_congr rfl fun b hb => ?_
    have := (mem_filter.1 hb).2
    simp only [H]; field_simp
  have hw : ∑ b ∈ T, PB π A B b = 1 := by
    rw [sum_subset (subset_univ T) (fun b _ hb => by simp [PB, hPB0 b hb])]
    exact sum_P hπ
  -- Jensen for the convex function x ↦ 2^(−x)
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ (-x)) := by
    have := convexOn_rpow_left (b := (1 / 2 : ℝ)) (by norm_num)
    refine this.congr fun x _ => ?_
    simp [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.inv_rpow]
  have hJ := hconv.map_sum_le (t := T) (w := fun b => PB π A B b) (p := H)
    (fun b hb => (mem_filter.1 hb).2.le) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  rw [hcond]
  calc (2 : ℝ) ^ (-∑ b ∈ T, PB π A B b * H b)
      ≤ ∑ b ∈ T, PB π A B b * (2 : ℝ) ^ (-H b) := hJ
    _ ≤ ∑ b ∈ T, univ.sup' univ_nonempty (fun a => P π A B a b) := by
        refine sum_le_sum fun b hb => ?_
        have hpos := (mem_filter.1 hb).2
        have := max_ge hπ b hpos
        rw [neg_div] at this
        simp only [H]
        rw [le_div_iff₀ hpos] at this
        linarith
    _ ≤ ∑ b, univ.sup' univ_nonempty (fun a => P π A B a b) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) fun b _ _ =>
          (P_nonneg hπ _ b).trans (le_sup' (fun a => P π A B a b) (mem_univ (Classical.arbitrary α)))

end Limits
