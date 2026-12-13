/-
  Propositions 3 and 4 of *Cooperation and Regard*
  (`notes/alignment/cooperation-and-regard.md`, Section 3.2): goals that give weight to each
  other.

  Setting. `IsRegard W`: W has entries that are not negative and rows summing to 1. With
  utilities u, participant i acts on `goal W u i` = Σ_j W_ij u_j. For Proposition 4 one outcome
  is fixed, utilities are a vector, and `rounds W u k` = Wᵏ u is the goal after k rounds.
  `W2 a₁ a₂` is the matrix of two participants. `Reach W i j`: a chain of positive weights
  leads from i to j.

  Proposition 3:
  * `same_goal_iff` (1): the goals are equal for all utilities exactly when the rows of W are
    equal. Needs one outcome at least, and nothing of W.
  * `two_rows_equal_iff`, `two_goal` (2); `equal_weight`, `deference` (3); `one_sided` and
    `pure_conflict` (the remarks).

  Proposition 4:
  * `tendsto_common`: if some power of W has a column bounded below by a positive number, all
    goals converge to one number. The proof is elementary: the largest goal does not rise, the
    smallest does not fall, and their distance shrinks by a fixed factor every m rounds
    (`spread_step`). No theorem on Markov chains is used.
  * `tendsto_stationary`, `stationary_unique`: the limit is Σ_j π_j u_j for a distribution π
    with π W = π, and π is the only such distribution.
  * `prop4_1` (1): with a positive diagonal and everyone reaching everyone.
  * `prop4_2` (2): if W is symmetric as well, the limit is the plain average.
  * `prop4_3` (3): for two participants the limit is (a₂ u₁ + a₁ u₂) / (a₁ + a₂) whenever
    0 < a₁ + a₂ < 2.
  * `prop4_4` (4): if W_jj = 1 and everyone reaches j, all goals converge to u_j.
  * `prop4_5_column`, `prop4_5_others`, `prop4_5_rounds`, `prop4_5` (5): if W is symmetric and
    W_jj = 1, nobody gives weight to j, the restriction of W to the others is a symmetric
    regard matrix, the goals of the others are those of the restriction, and they converge to
    the average of the others' utilities if the others reach each other.

  Differences to the note as first written. (1) and (4) are one statement: it is enough that
  one participant is reached by everyone. (4) does not need the positive diagonal. (3) needs
  0 < a₁ + a₂ < 2 and nothing else. (5) needs that the others reach each other among
  themselves, which the note did not say.

  Not here: the remark on holding on to one's own goal (the model of Friedkin and Johnsen).
-/

module

public import Mathlib

@[expose] public section

namespace Regard

open Matrix Finset Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A regard matrix: weights that are not negative, every row summing to 1. -/
structure IsRegard (W : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ W i j
  row_sum : ∀ i, ∑ j, W i j = 1

/-! ### Proposition 3: one round of regard -/

section OneRound

variable {X : Type}

/-- The goal participant i acts on. -/
def goal (W : Matrix ι ι ℝ) (u : ι → X → ℝ) (i : ι) : X → ℝ := fun x => ∑ j, W i j * u j x

/-- **Proposition 3 (1).** All participants have the same goal for every choice of utilities
exactly when all rows of W are equal. No condition on W is used. -/
theorem same_goal_iff [Nonempty X] (W : Matrix ι ι ℝ) :
    (∀ u : ι → X → ℝ, ∀ i k, goal W u i = goal W u k) ↔ ∀ i k, W i = W k := by
  constructor
  · intro h i k
    funext j
    obtain ⟨x⟩ := ‹Nonempty X›
    have := congrFun (h (fun l _ => if l = j then 1 else 0) i k) x
    simpa [goal] using this
  · intro h u i k
    funext x
    simp [goal, h i k]

/-- Two participants: the first gives the second weight a₁, the second the first a₂. -/
def W2 (a₁ a₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - a₁, a₁; a₂, 1 - a₂]

/-- **Proposition 3 (2).** -/
theorem two_rows_equal_iff (a₁ a₂ : ℝ) : (∀ i k, W2 a₁ a₂ i = W2 a₁ a₂ k) ↔ a₁ + a₂ = 1 := by
  constructor
  · intro h
    have := congrFun (h 0 1) 1
    simp [W2] at this
    linarith
  · intro h i k
    have h2 : a₂ = 1 - a₁ := by linarith
    subst h2
    funext j
    fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [W2]

theorem two_goal (a₁ a₂ : ℝ) (u : Fin 2 → X → ℝ) (x : X) :
    goal (W2 a₁ a₂) u 0 x = (1 - a₁) * u 0 x + a₁ * u 1 x ∧
    goal (W2 a₁ a₂) u 1 x = a₂ * u 0 x + (1 - a₂) * u 1 x := by
  simp [goal, W2, Fin.sum_univ_two]

/-- **Proposition 3 (3).** With a common goal and equal weights the weight is 1/2. -/
theorem equal_weight {a₁ a₂ : ℝ} (h : a₁ + a₂ = 1) (he : a₁ = a₂) : a₁ = 1 / 2 := by linarith

/-- Each giving the other weight 1 exchanges the goals. -/
theorem deference (u : Fin 2 → X → ℝ) : goal (W2 1 1) u 0 = u 1 ∧ goal (W2 1 1) u 1 = u 0 := by
  constructor <;> funext x <;> simp [goal, W2, Fin.sum_univ_two]

/-- One-sided regard: both pursue the goal of the one who gives nothing. -/
theorem one_sided (u : Fin 2 → X → ℝ) : goal (W2 1 0) u 0 = u 1 ∧ goal (W2 1 0) u 1 = u 1 := by
  constructor <;> funext x <;> simp [goal, W2, Fin.sum_univ_two]

/-- Pure conflict: opposed utilities and equal weight leave both indifferent. -/
theorem pure_conflict (u : Fin 2 → X → ℝ) (h : ∀ x, u 1 x = -u 0 x) (i : Fin 2) (x : X) :
    goal (W2 (1 / 2) (1 / 2)) u i x = 0 := by
  fin_cases i <;> simp [goal, W2, Fin.sum_univ_two, h] <;> ring

end OneRound

/-! ### Proposition 4: regard for what the others regard -/

/-- The goals after k rounds, for one outcome: v⁽⁰⁾ = u and v⁽ᵏ⁺¹⁾ = W v⁽ᵏ⁾. -/
def rounds (W : Matrix ι ι ℝ) (u : ι → ℝ) (k : ℕ) : ι → ℝ := (W ^ k) *ᵥ u

lemma rounds_zero (W : Matrix ι ι ℝ) (u : ι → ℝ) : rounds W u 0 = u := by simp [rounds]

lemma rounds_succ (W : Matrix ι ι ℝ) (u : ι → ℝ) (k : ℕ) :
    rounds W u (k + 1) = W *ᵥ rounds W u k := by
  simp [rounds, pow_succ', mulVec_mulVec]

lemma rounds_add (W : Matrix ι ι ℝ) (u : ι → ℝ) (k m : ℕ) :
    rounds W u (k + m) = (W ^ m) *ᵥ rounds W u k := by
  simp [rounds, mulVec_mulVec, ← pow_add, add_comm]

lemma IsRegard.one : IsRegard (1 : Matrix ι ι ℝ) :=
  ⟨fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h], fun i => by simp [Matrix.one_apply]⟩

omit [DecidableEq ι] in
lemma IsRegard.mul {W V : Matrix ι ι ℝ} (hW : IsRegard W) (hV : IsRegard V) : IsRegard (W * V) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (hW.nonneg i l) (hV.nonneg l j)
  · simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hV.row_sum, mul_one, hW.row_sum]

lemma IsRegard.pow {W : Matrix ι ι ℝ} (hW : IsRegard W) (k : ℕ) : IsRegard (W ^ k) := by
  induction k with
  | zero => simpa using IsRegard.one
  | succ k ih => rw [pow_succ]; exact ih.mul hW

section Convergence

variable [Nonempty ι]

/-- The largest and the smallest entry. -/
noncomputable def hi (v : ι → ℝ) : ℝ := univ.sup' univ_nonempty v
noncomputable def lo (v : ι → ℝ) : ℝ := univ.inf' univ_nonempty v

omit [DecidableEq ι] in
lemma le_hi (v : ι → ℝ) (i : ι) : v i ≤ hi v := le_sup' v (mem_univ i)
omit [DecidableEq ι] in
lemma lo_le (v : ι → ℝ) (i : ι) : lo v ≤ v i := inf'_le v (mem_univ i)

omit [DecidableEq ι] in
/-- One step with a matrix that has a column bounded below by δ. -/
lemma step_bounds {P : Matrix ι ι ℝ} (hP : IsRegard P) {δ : ℝ} {j : ι} (hδ : ∀ i, δ ≤ P i j)
    (v : ι → ℝ) (i : ι) :
    (P *ᵥ v) i ≤ hi v - δ * (hi v - v j) ∧ lo v + δ * (v j - lo v) ≤ (P *ᵥ v) i := by
  have e1 : hi v - (P *ᵥ v) i = ∑ l, P i l * (hi v - v l) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hP.row_sum, one_mul]; rfl
  have e2 : (P *ᵥ v) i - lo v = ∑ l, P i l * (v l - lo v) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hP.row_sum, one_mul]; rfl
  have s1 : P i j * (hi v - v j) ≤ ∑ l, P i l * (hi v - v l) :=
    single_le_sum (f := fun l => P i l * (hi v - v l))
      (fun l _ => mul_nonneg (hP.nonneg i l) (sub_nonneg.2 (le_hi v l))) (mem_univ j)
  have s2 : P i j * (v j - lo v) ≤ ∑ l, P i l * (v l - lo v) :=
    single_le_sum (f := fun l => P i l * (v l - lo v))
      (fun l _ => mul_nonneg (hP.nonneg i l) (sub_nonneg.2 (lo_le v l))) (mem_univ j)
  have t1 : δ * (hi v - v j) ≤ P i j * (hi v - v j) :=
    mul_le_mul_of_nonneg_right (hδ i) (sub_nonneg.2 (le_hi v j))
  have t2 : δ * (v j - lo v) ≤ P i j * (v j - lo v) :=
    mul_le_mul_of_nonneg_right (hδ i) (sub_nonneg.2 (lo_le v j))
  constructor <;> linarith

omit [DecidableEq ι] in
lemma hi_step_le {P : Matrix ι ι ℝ} (hP : IsRegard P) (v : ι → ℝ) : hi (P *ᵥ v) ≤ hi v := by
  refine sup'_le _ _ fun i _ => ?_
  have := (step_bounds hP (δ := 0) (j := i) (fun l => hP.nonneg l i) v i).1
  simpa using this

omit [DecidableEq ι] in
lemma lo_step_ge {P : Matrix ι ι ℝ} (hP : IsRegard P) (v : ι → ℝ) : lo v ≤ lo (P *ᵥ v) := by
  refine le_inf' _ _ fun i _ => ?_
  have := (step_bounds hP (δ := 0) (j := i) (fun l => hP.nonneg l i) v i).2
  simpa using this

omit [DecidableEq ι] in
/-- The spread shrinks by the factor 1 − δ. -/
lemma spread_step {P : Matrix ι ι ℝ} (hP : IsRegard P) {δ : ℝ} {j : ι} (hδ : ∀ i, δ ≤ P i j)
    (v : ι → ℝ) : hi (P *ᵥ v) - lo (P *ᵥ v) ≤ (1 - δ) * (hi v - lo v) := by
  obtain ⟨i, -, hi'⟩ := exists_mem_eq_sup' univ_nonempty (P *ᵥ v)
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' univ_nonempty (P *ᵥ v)
  have h1 := (step_bounds hP hδ v i).1
  have h2 := (step_bounds hP hδ v k).2
  unfold hi lo at *
  rw [hi', hk]
  nlinarith

/-- **Convergence.** If some power of W has a column bounded below by a positive number, all
goals converge to one number. -/
theorem tendsto_common {W : Matrix ι ι ℝ} (hW : IsRegard W) {m : ℕ} {δ : ℝ} {j : ι}
    (hδ0 : 0 < δ) (hδ : ∀ i, δ ≤ (W ^ m) i j) (u : ι → ℝ) :
    ∃ c, ∀ i, Tendsto (fun k => rounds W u k i) atTop (𝓝 c) := by
  set a : ℕ → ℝ := fun k => hi (rounds W u k) with ha
  set b : ℕ → ℝ := fun k => lo (rounds W u k) with hb
  have a_anti : Antitone a := antitone_nat_of_succ_le fun k => by
    simp only [ha, rounds_succ]; exact hi_step_le hW _
  have b_mono : Monotone b := monotone_nat_of_le_succ fun k => by
    simp only [hb, rounds_succ]; exact lo_step_ge hW _
  have hba : ∀ k, b k ≤ a k := fun k => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (lo_le _ i).trans (le_hi _ i)
  have d_anti : Antitone (fun k => a k - b k) := fun k l h => by
    have := a_anti h; have := b_mono h; simp only; linarith
  have d_bdd : BddBelow (Set.range fun k => a k - b k) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; simpa using hba k⟩
  have d_lim := tendsto_atTop_ciInf d_anti d_bdd
  set L := ⨅ k, (a k - b k) with hL
  have L0 : 0 ≤ L := le_ciInf fun k => by simpa using hba k
  have hstep : ∀ k, a (k + m) - b (k + m) ≤ (1 - δ) * (a k - b k) := fun k => by
    simp only [ha, hb, rounds_add]
    exact spread_step (hW.pow m) hδ _
  have L1 : L ≤ (1 - δ) * L :=
    le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat m).2 d_lim) (d_lim.const_mul (1 - δ)) hstep
  have Lz : L = 0 := by nlinarith
  rw [Lz] at d_lim
  have b_bdd : BddAbove (Set.range b) :=
    ⟨a 0, by rintro _ ⟨k, rfl⟩; exact (hba k).trans (a_anti (Nat.zero_le k))⟩
  have b_lim := tendsto_atTop_ciSup b_mono b_bdd
  refine ⟨⨆ k, b k, fun i => ?_⟩
  have a_lim : Tendsto a atTop (𝓝 (⨆ k, b k)) := by
    have := d_lim.add b_lim
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le b_lim a_lim (fun k => lo_le _ i) (fun k => le_hi _ i)

/-- **Proposition 4 (1), in the form used for (1) and (4).** Under the same condition there is
a distribution π, stationary for W, such that all goals converge to Σ_j π_j u_j. -/
theorem tendsto_stationary {W : Matrix ι ι ℝ} (hW : IsRegard W) {m : ℕ} {δ : ℝ} {j : ι}
    (hδ0 : 0 < δ) (hδ : ∀ i, δ ≤ (W ^ m) i j) :
    ∃ π : ι → ℝ, (∀ l, 0 ≤ π l) ∧ ∑ l, π l = 1 ∧ π ᵥ* W = π ∧
      ∀ (u : ι → ℝ) (i : ι), Tendsto (fun k => rounds W u k i) atTop (𝓝 (π ⬝ᵥ u)) := by
  choose π hπ using fun l : ι => tendsto_common hW hδ0 hδ (Pi.single l 1)
  have hpow : ∀ i l, Tendsto (fun k => (W ^ k) i l) atTop (𝓝 (π l)) := fun i l => by
    simpa [rounds] using hπ l i
  have hconv : ∀ (u : ι → ℝ) (i : ι), Tendsto (fun k => rounds W u k i) atTop (𝓝 (π ⬝ᵥ u)) := by
    intro u i
    simp only [rounds, mulVec, dotProduct]
    exact tendsto_finsetSum _ fun l _ => (hpow i l).mul_const (u l)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨π, fun l => ge_of_tendsto' (hpow i₀ l) fun k => (hW.pow k).nonneg i₀ l, ?_, ?_, hconv⟩
  · have h1 : Tendsto (fun k => ∑ l, (W ^ k) i₀ l) atTop (𝓝 (∑ l, π l)) :=
      tendsto_finsetSum _ fun l _ => hpow i₀ l
    simp_rw [(hW.pow _).row_sum] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  · funext l
    have h1 : Tendsto (fun k => (W ^ (k + 1)) i₀ l) atTop (𝓝 (π l)) :=
      (tendsto_add_atTop_iff_nat 1).2 (hpow i₀ l)
    have h2 : Tendsto (fun k => (W ^ (k + 1)) i₀ l) atTop (𝓝 ((π ᵥ* W) l)) := by
      simp only [pow_succ, Matrix.mul_apply, vecMul, dotProduct]
      exact tendsto_finsetSum _ fun r _ => (hpow i₀ r).mul_const (W r l)
    exact tendsto_nhds_unique h2 h1

omit [Nonempty ι] in
/-- The stationary distribution is the only one. -/
theorem stationary_unique {W : Matrix ι ι ℝ} {π σ : ι → ℝ} (hσ : σ ᵥ* W = σ)
    (hσ1 : ∑ l, σ l = 1)
    (hconv : ∀ (u : ι → ℝ) (i : ι), Tendsto (fun k => rounds W u k i) atTop (𝓝 (π ⬝ᵥ u))) :
    σ = π := by
  have inv : ∀ u k, σ ⬝ᵥ rounds W u k = σ ⬝ᵥ u := by
    intro u k
    induction k with
    | zero => rw [rounds_zero]
    | succ k ih => rw [rounds_succ, dotProduct_mulVec, hσ, ih]
  funext l
  have h1 : Tendsto (fun k => σ ⬝ᵥ rounds W (Pi.single l 1) k) atTop
      (𝓝 (∑ i, σ i * (π ⬝ᵥ Pi.single l 1))) := by
    simp only [dotProduct]
    exact tendsto_finsetSum _ fun i _ => (hconv (Pi.single l 1) i).const_mul (σ i)
  simp_rw [inv] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [← sum_mul, hσ1] at this
  simpa using this.symm

/-! #### From chains of positive weights -/

/-- i reaches j along a chain of positive weights. -/
def Reach (W : Matrix ι ι ℝ) (i j : ι) : Prop := Relation.ReflTransGen (fun a b => 0 < W a b) i j

omit [Nonempty ι] in
lemma pow_pos_of_reach {W : Matrix ι ι ℝ} (hW : IsRegard W) {i j : ι} (h : Reach W i j) :
    ∃ k, 0 < (W ^ k) i j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp⟩
  | head hab _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hab hk) (single_le_sum (f := fun l => W _ l * (W ^ k) l j)
      (fun l _ => mul_nonneg (hW.nonneg _ l) ((hW.pow k).nonneg l j)) (mem_univ _))

omit [Nonempty ι] in
lemma pow_pos_mono {W : Matrix ι ι ℝ} (hW : IsRegard W) (hd : ∀ i, 0 < W i i) {i j : ι} {k n : ℕ}
    (hkn : k ≤ n) (h : 0 < (W ^ k) i j) : 0 < (W ^ n) i j := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (hd i) ih) (single_le_sum (f := fun l => W i l * (W ^ n) l j)
      (fun l _ => mul_nonneg (hW.nonneg i l) ((hW.pow n).nonneg l j)) (mem_univ i))

/-- With a positive diagonal, a participant reached by everyone gives a power of W a column
bounded below by a positive number. -/
lemma exists_column {W : Matrix ι ι ℝ} (hW : IsRegard W) (hd : ∀ i, 0 < W i i) {j : ι}
    (hr : ∀ i, Reach W i j) : ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ i, δ ≤ (W ^ m) i j := by
  choose k hk using fun i => pow_pos_of_reach hW (hr i)
  refine ⟨univ.sup k, univ.inf' univ_nonempty fun i => (W ^ univ.sup k) i j, ?_, fun i => ?_⟩
  · rw [lt_inf'_iff]
    exact fun i _ => pow_pos_mono hW hd (le_sup (mem_univ i)) (hk i)
  · exact inf'_le _ (mem_univ i)

/-- **Proposition 4 (1).** -/
theorem prop4_1 {W : Matrix ι ι ℝ} (hW : IsRegard W) (hd : ∀ i, 0 < W i i)
    (hr : ∀ i j, Reach W i j) :
    ∃ π : ι → ℝ, (∀ l, 0 ≤ π l) ∧ ∑ l, π l = 1 ∧ π ᵥ* W = π ∧
      ∀ (u : ι → ℝ) (i : ι), Tendsto (fun k => rounds W u k i) atTop (𝓝 (π ⬝ᵥ u)) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨m, δ, hδ0, hδ⟩ := exists_column hW hd (fun i => hr i j)
  exact tendsto_stationary hW hδ0 hδ

omit [Nonempty ι] in
lemma sum_rounds_of_symm {W : Matrix ι ι ℝ} (hW : IsRegard W) (hs : W.IsSymm) (u : ι → ℝ) (k : ℕ) :
    ∑ i, rounds W u k i = ∑ i, u i := by
  induction k with
  | zero => rw [rounds_zero]
  | succ k ih =>
    rw [rounds_succ, ← ih]
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_mul]
    have : ∑ i, W i l = 1 := by
      rw [← hW.row_sum l]; exact sum_congr rfl fun i _ => hs.apply l i
    rw [this, one_mul]

/-- **Proposition 4 (2).** If W is symmetric the common goal is the plain average. -/
theorem prop4_2 {W : Matrix ι ι ℝ} (hW : IsRegard W) (hd : ∀ i, 0 < W i i)
    (hr : ∀ i j, Reach W i j) (hs : W.IsSymm) (u : ι → ℝ) (i : ι) :
    Tendsto (fun k => rounds W u k i) atTop (𝓝 ((∑ l, u l) / Fintype.card ι)) := by
  obtain ⟨π, -, -, -, hconv⟩ := prop4_1 hW hd hr
  have h1 : Tendsto (fun k => ∑ l, rounds W u k l) atTop (𝓝 (∑ _l : ι, π ⬝ᵥ u)) :=
    tendsto_finsetSum _ fun l _ => hconv u l
  simp_rw [sum_rounds_of_symm hW hs] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : π ⬝ᵥ u = (∑ l, u l) / Fintype.card ι := by field_simp; linarith
  rw [← e]
  exact hconv u i

omit [Nonempty ι] in
/-- A participant who keeps all weight gives none to anyone else. -/
lemma off_zero {W : Matrix ι ι ℝ} (hW : IsRegard W) {j : ι} (hj : W j j = 1) {l : ι} (hl : l ≠ j) :
    W j l = 0 := by
  have h := hW.row_sum j
  rw [← add_sum_erase _ _ (mem_univ j), hj] at h
  have hz : ∑ x ∈ univ.erase j, W j x = 0 := by linarith
  exact (sum_eq_zero_iff_of_nonneg fun x _ => hW.nonneg j x).1 hz l (by simp [hl])

omit [Nonempty ι] in
/-- It keeps its utility in every round. -/
lemma rounds_fixed {W : Matrix ι ι ℝ} (hW : IsRegard W) {j : ι} (hj : W j j = 1) (u : ι → ℝ)
    (k : ℕ) : rounds W u k j = u j := by
  induction k with
  | zero => rw [rounds_zero]
  | succ k ih =>
    rw [rounds_succ]
    simp only [mulVec, dotProduct]
    rw [sum_eq_single j (fun l _ hl => by rw [off_zero hW hj hl, zero_mul]) (by simp), hj, one_mul, ih]

omit [Nonempty ι] in
lemma pow_pos_mono_absorbing {W : Matrix ι ι ℝ} (hW : IsRegard W) {i j : ι} (hj : W j j = 1)
    {k n : ℕ} (hkn : k ≤ n) (h : 0 < (W ^ k) i j) : 0 < (W ^ n) i j := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (by rw [hj, mul_one]; exact ih)
      (single_le_sum (f := fun l => (W ^ n) i l * W l j)
        (fun l _ => mul_nonneg ((hW.pow n).nonneg i l) (hW.nonneg l j)) (mem_univ j))

/-- **Proposition 4 (4).** If one participant gives weight to nobody and everyone reaches it,
all goals converge to its utility. The positive diagonal is not needed. -/
theorem prop4_4 {W : Matrix ι ι ℝ} (hW : IsRegard W) {j : ι}
    (hj : W j j = 1) (hr : ∀ i, Reach W i j) (u : ι → ℝ) (i : ι) :
    Tendsto (fun k => rounds W u k i) atTop (𝓝 (u j)) := by
  choose k hk using fun i => pow_pos_of_reach hW (hr i)
  obtain ⟨m, δ, hδ0, hδ⟩ : ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ i, δ ≤ (W ^ m) i j :=
    ⟨univ.sup k, univ.inf' univ_nonempty fun i => (W ^ univ.sup k) i j,
      (lt_inf'_iff _).2 fun i _ => pow_pos_mono_absorbing hW hj (le_sup (mem_univ i)) (hk i),
      fun i => inf'_le _ (mem_univ i)⟩
  obtain ⟨c, hc⟩ := tendsto_common hW hδ0 hδ u
  have h1 := hc j
  simp_rw [rounds_fixed hW hj] at h1
  rw [tendsto_nhds_unique tendsto_const_nhds h1]
  exact hc i

end Convergence

/-! #### Proposition 4 (5): symmetric regard and a participant who regards no one -/

/-- If W is symmetric, nobody gives weight to a participant who gives weight to nobody. -/
theorem prop4_5_column {W : Matrix ι ι ℝ} (hW : IsRegard W) (hs : W.IsSymm) {j : ι}
    (hj : W j j = 1) {i : ι} (hi : i ≠ j) : W i j = 0 := by
  rw [← hs.apply]; exact off_zero hW hj hi

/-- W restricted to the others. -/
def others (W : Matrix ι ι ℝ) (j : ι) : Matrix {i // i ≠ j} {i // i ≠ j} ℝ :=
  W.submatrix Subtype.val Subtype.val

lemma sum_others {W : Matrix ι ι ℝ} {j i : ι} (h0 : W i j = 0) (v : ι → ℝ) :
    ∑ l, W i l * v l = ∑ l : {l // l ≠ j}, W i l * v l := by
  rw [← sum_subtype (univ.erase j) (by simp) (fun l => W i l * v l),
    ← add_sum_erase _ _ (mem_univ j), h0, zero_mul, zero_add]

/-- W restricted to the others is again a symmetric regard matrix. -/
theorem prop4_5_others {W : Matrix ι ι ℝ} (hW : IsRegard W) (hs : W.IsSymm) {j : ι}
    (hj : W j j = 1) : IsRegard (others W j) ∧ (others W j).IsSymm := by
  refine ⟨⟨fun i l => hW.nonneg _ _, fun i => ?_⟩, hs.submatrix _⟩
  have := sum_others (prop4_5_column hW hs hj i.2) (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [← hW.row_sum i, this]
  rfl

/-- The goals of the others are those of the restricted matrix. -/
theorem prop4_5_rounds {W : Matrix ι ι ℝ} (hW : IsRegard W) (hs : W.IsSymm) {j : ι}
    (hj : W j j = 1) (u : ι → ℝ) (k : ℕ) (i : {i // i ≠ j}) :
    rounds W u k i = rounds (others W j) (fun l => u l) k i := by
  induction k generalizing i with
  | zero => simp [rounds_zero]
  | succ k ih =>
    rw [rounds_succ, rounds_succ]
    simp only [mulVec, dotProduct]
    rw [sum_others (prop4_5_column hW hs hj i.2)]
    exact sum_congr rfl fun l _ => by rw [ih l]; rfl

/-- **Proposition 4 (5).** If the others reach each other among themselves, their goals
converge to the plain average of their utilities. -/
theorem prop4_5 {W : Matrix ι ι ℝ} (hW : IsRegard W) (hd : ∀ i, 0 < W i i) (hs : W.IsSymm) {j : ι}
    (hj : W j j = 1) [Nonempty {i // i ≠ j}] (hr : ∀ a b, Reach (others W j) a b) (u : ι → ℝ)
    (i : {i // i ≠ j}) :
    Tendsto (fun k => rounds W u k i) atTop
      (𝓝 ((∑ l : {l // l ≠ j}, u l) / Fintype.card {l // l ≠ j})) := by
  simp_rw [prop4_5_rounds hW hs hj]
  exact prop4_2 (prop4_5_others hW hs hj).1 (fun a => hd a) hr (prop4_5_others hW hs hj).2 _ i

/-! #### Proposition 4 (3): two participants -/

/-- **Proposition 4 (3).** For two participants the goals converge to
(a₂ u₁ + a₁ u₂) / (a₁ + a₂) whenever 0 < a₁ + a₂ < 2. -/
theorem prop4_3 {a₁ a₂ : ℝ} (h0 : 0 < a₁ + a₂) (h2 : a₁ + a₂ < 2) (u : Fin 2 → ℝ) (i : Fin 2) :
    Tendsto (fun k => rounds (W2 a₁ a₂) u k i) atTop (𝓝 ((a₂ * u 0 + a₁ * u 1) / (a₁ + a₂))) := by
  have hne : a₁ + a₂ ≠ 0 := h0.ne'
  have closed : ∀ k,
      rounds (W2 a₁ a₂) u k 0 =
        (a₂ * u 0 + a₁ * u 1) / (a₁ + a₂) + a₁ / (a₁ + a₂) * (u 0 - u 1) * (1 - a₁ - a₂) ^ k ∧
      rounds (W2 a₁ a₂) u k 1 =
        (a₂ * u 0 + a₁ * u 1) / (a₁ + a₂) + -(a₂ / (a₁ + a₂)) * (u 0 - u 1) * (1 - a₁ - a₂) ^ k := by
    intro k
    induction k with
    | zero => rw [rounds_zero]; constructor <;> field_simp <;> ring
    | succ k ih =>
      have s0 : rounds (W2 a₁ a₂) u (k + 1) 0 =
          (1 - a₁) * rounds (W2 a₁ a₂) u k 0 + a₁ * rounds (W2 a₁ a₂) u k 1 := by
        rw [rounds_succ]; simp [mulVec, dotProduct, Fin.sum_univ_two, W2]
      have s1 : rounds (W2 a₁ a₂) u (k + 1) 1 =
          a₂ * rounds (W2 a₁ a₂) u k 0 + (1 - a₂) * rounds (W2 a₁ a₂) u k 1 := by
        rw [rounds_succ]; simp [mulVec, dotProduct, Fin.sum_univ_two, W2]
      rw [s0, s1, ih.1, ih.2]
      constructor <;> field_simp <;> ring
  have hr : Tendsto (fun k : ℕ => (1 - a₁ - a₂) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> linarith)
  fin_cases i
  · simp only [Fin.zero_eta, (closed _).1]
    simpa using (hr.const_mul (a₁ / (a₁ + a₂) * (u 0 - u 1))).const_add _
  · simp only [Fin.mk_one, (closed _).2]
    simpa using (hr.const_mul (-(a₂ / (a₁ + a₂)) * (u 0 - u 1))).const_add _

end Regard
