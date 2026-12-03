/-
  The passage on blocs of *When the Refusal of Takeover Is Forced*
  (`notes/alignment/refusing-takeover.md`, Section 2).

  Setting. Voters form a finite set V, and c gives each a bloc. On an issue each
  of the two blocs has a side, each equally likely, and every voter takes the
  side of the bloc with probability (1 + r)/2, independently. `T r c f` is the
  expectation of f over the sides of the blocs and the votes. The chance of
  being on the winning side is `majority r c i` under majority rule,
  `ruler r c i j` under the rule of j, and `ballot r c i` when each issue is
  decided by a voter drawn at random.

  * `agree_same`, `agree_other`: two voters of one bloc agree with probability
    1/2 + r²/2, two of different blocs with probability 1/2.
  * `ballot_eq`: the value of the random ballot for a member of a bloc of size a,
    with b voters in the other bloc, is (1 + (a − 1)(1/2 + r²/2) + b/2)/(a + b).
  * `majority_sum`: for i and j in different blocs the chances under majority
    rule add up to at least 1 + r²/2 + (1 − r²)/(2n). So majority rule, averaged
    over the two blocs, beats a ruler from a bloc chosen by a fair coin by at
    least (1 − r²)/(4n). The note computed this for 17 pairs of sizes and left
    it open in general.
  * `majority_half`: for an odd number of voters majority rule gives each voter
    at least 1/2.
  * `refuse`: so for −1 < r < 1, an odd number of voters and a chance q of being
    in the larger bloc with 0 < q ≤ 1/2, refusing takeovers is strictly better
    than allowing them: the threshold of the note exceeds one half. Which of the
    two blocs is the larger is not used. At q = 0 `majority_half` gives "at least as
    good".

  The proof of `majority_sum`. Let S be the sum of the votes as ±1. When both
  blocs are on one side, all voters are alike, and the expected product of a
  vote and the outcome is E|S|/n ≥ E S²/n² = r² + (1 − r²)/n. When the blocs are
  on different sides, changing the votes of i and j together keeps the
  probability if they agree, and majority rule is monotone, so the two products
  add up to at least 0.

  A tie counts for the side `false`; with an odd number of voters there is none.

  Not here: the tables, and the ranges of r read off from them.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace Blocs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A side as a sign. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sg_true : sg true = 1 := rfl
@[simp] lemma sg_false : sg false = -1 := rfl
lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp
lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp

/-- The probability of the votes σ when voter v has mean m v. -/
noncomputable def w (m : V → ℝ) (σ : V → Bool) : ℝ := ∏ v, (1 + sg (σ v) * m v) / 2

/-- The expectation for given means. -/
noncomputable def E (m : V → ℝ) (f : (V → Bool) → ℝ) : ℝ := ∑ σ, w m σ * f σ

/-- The expectation over the sides of the blocs and the votes. -/
noncomputable def T (r : ℝ) (c : V → Bool) (f : (V → Bool) → ℝ) : ℝ :=
  (1 / 4) * ∑ s : Bool → Bool, E (fun v => r * sg (s (c v))) f

/-- The sum of the votes. -/
noncomputable def S (σ : V → Bool) : ℝ := ∑ v, sg (σ v)

/-- The outcome of majority rule. -/
noncomputable def maj (σ : V → Bool) : Bool := decide (0 < S σ)

noncomputable def majority (r : ℝ) (c : V → Bool) (i : V) : ℝ :=
  T r c fun σ => if σ i = maj σ then 1 else 0

noncomputable def ruler (r : ℝ) (c : V → Bool) (i j : V) : ℝ :=
  T r c fun σ => if σ i = σ j then 1 else 0

noncomputable def ballot (r : ℝ) (c : V → Bool) (i : V) : ℝ :=
  T r c fun σ => (Fintype.card V : ℝ)⁻¹ * ∑ j, if σ i = σ j then 1 else 0

/-! ### Expectations -/

lemma ite_sg (a b : Bool) : (if a = b then (1 : ℝ) else 0) = 1 / 2 + 1 / 2 * (sg a * sg b) := by
  cases a <;> cases b <;> norm_num [sg]

lemma E_prod (m : V → ℝ) (A : Finset V) : E m (fun σ => ∏ v ∈ A, sg (σ v)) = ∏ v ∈ A, m v := by
  have h1 : ∀ σ : V → Bool, w m σ * ∏ v ∈ A, sg (σ v) =
      ∏ v, ((1 + sg (σ v) * m v) / 2 * if v ∈ A then sg (σ v) else 1) := fun σ => by
    rw [w, Finset.prod_mul_distrib]; simp
  have h2 := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool))
    (fun v b => (1 + sg b * m v) / 2 * if v ∈ A then sg b else 1)
  rw [Fintype.piFinset_univ] at h2
  simp only [E, h1]
  rw [← h2, ← Finset.prod_subset (Finset.subset_univ A) (f := fun v =>
    ∑ b, (1 + sg b * m v) / 2 * if v ∈ A then sg b else 1) fun v _ hv => by
      simp [hv]; ring]
  refine Finset.prod_congr rfl fun v hv => ?_
  simp [hv]; ring

lemma E_one (m : V → ℝ) : E m (fun _ => 1) = 1 := by simpa using E_prod m ∅

lemma E_pair (m : V → ℝ) {i j : V} (h : i ≠ j) :
    E m (fun σ => sg (σ i) * sg (σ j)) = m i * m j := by
  simpa [Finset.prod_pair h] using E_prod m {i, j}

lemma E_add (m : V → ℝ) (f g : (V → Bool) → ℝ) : E m (fun σ => f σ + g σ) = E m f + E m g := by
  simp only [E, mul_add, Finset.sum_add_distrib]

lemma E_mul (m : V → ℝ) (a : ℝ) (f : (V → Bool) → ℝ) : E m (fun σ => a * f σ) = a * E m f := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma E_sum {ι : Type*} (m : V → ℝ) (A : Finset ι) (f : ι → (V → Bool) → ℝ) :
    E m (fun σ => ∑ k ∈ A, f k σ) = ∑ k ∈ A, E m (f k) := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq V] in
lemma w_nonneg {m : V → ℝ} (hm : ∀ v, |m v| ≤ 1) (σ : V → Bool) : 0 ≤ w m σ := by
  refine Finset.prod_nonneg fun v _ => ?_
  have := abs_le.mp (hm v)
  cases σ v <;> simp <;> linarith

lemma E_mono {m : V → ℝ} (hm : ∀ v, |m v| ≤ 1) {f g : (V → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    E m f ≤ E m g :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (w_nonneg hm σ)

lemma T_affine (r : ℝ) (c : V → Bool) (a b : ℝ) (f : (V → Bool) → ℝ) :
    T r c (fun σ => a + b * f σ) = a + b * T r c f := by
  have h : ∀ m : V → ℝ, E m (fun σ => a + b * f σ) = a + b * E m f := fun m => by
    rw [E_add, E_mul]
    have := E_mul m a fun _ => 1
    rw [E_one] at this; simp only [mul_one] at this
    rw [this]
  simp only [T, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

/-- The four pairs of sides. -/
lemma sum_sides (g : (Bool → Bool) → ℝ) : ∑ s, g s =
    ∑ x : Bool, ∑ y : Bool, g (fun b : Bool => if b then x else y) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ⟨fun (z : Bool × Bool) (b : Bool) => if b then z.1 else z.2, fun s => (s true, s false),
    fun z => by simp, fun s => by ext b; cases b <;> simp⟩ _ _ fun z => rfl).symm

/-! ### Two voters, and the random ballot -/

lemma T_pair_same (r : ℝ) (c : V → Bool) {i j : V} (h : i ≠ j) (hc : c i = c j) :
    T r c (fun σ => sg (σ i) * sg (σ j)) = r ^ 2 := by
  have : ∀ s : Bool → Bool, r * sg (s (c j)) * (r * sg (s (c j))) = r ^ 2 := fun s => by
    linear_combination r ^ 2 * sg_sq (s (c j))
  simp only [T, E_pair _ h, hc, this]
  simp

lemma T_pair_other (r : ℝ) (c : V → Bool) {i j : V} (hc : c i ≠ c j) :
    T r c (fun σ => sg (σ i) * sg (σ j)) = 0 := by
  have h : i ≠ j := fun e => hc (by rw [e])
  simp only [T, E_pair _ h, sum_sides]
  cases hi : c i <;> cases hj : c j <;> simp_all

/-- Two voters of one bloc. -/
theorem agree_same (r : ℝ) (c : V → Bool) {i j : V} (h : i ≠ j) (hc : c i = c j) :
    ruler r c i j = 1 / 2 + r ^ 2 / 2 := by
  simp only [ruler, ite_sg, T_affine, T_pair_same r c h hc]; ring

/-- Two voters of different blocs. -/
theorem agree_other (r : ℝ) (c : V → Bool) {i j : V} (hc : c i ≠ c j) :
    ruler r c i j = 1 / 2 := by
  simp only [ruler, ite_sg, T_affine, T_pair_other r c hc]; ring

lemma ruler_self (r : ℝ) (c : V → Bool) (i : V) : ruler r c i i = 1 := by
  simp only [ruler, ite_true]
  simp [T, E_one]

lemma ballot_avg (r : ℝ) (c : V → Bool) (i : V) :
    ballot r c i = (Fintype.card V : ℝ)⁻¹ * ∑ j, ruler r c i j := by
  simp only [ballot, ruler, T, E_mul, E_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm]; ring

/-- **The value of the random ballot** for a member of a bloc. -/
theorem ballot_eq (r : ℝ) (c : V → Bool) (i : V) {a b : ℕ}
    (ha : (univ.filter fun j => c j = c i).card = a)
    (hb : (univ.filter fun j => c j ≠ c i).card = b) :
    ballot r c i = (1 + ((a : ℝ) - 1) * (1 / 2 + r ^ 2 / 2) + b / 2) / (a + b) := by
  have hn : (Fintype.card V : ℝ) = a + b := by
    rw [← ha, ← hb, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]; rfl
  have hmem : i ∈ univ.filter fun j => c j = c i := by simp
  have h1 : ∑ j ∈ univ.filter (fun j => c j = c i), ruler r c i j =
      1 + ((a : ℝ) - 1) * (1 / 2 + r ^ 2 / 2) := by
    rw [← Finset.add_sum_erase _ _ hmem, ruler_self, Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact agree_same r c hj.1.symm hj.2.symm]
    rw [Finset.sum_const, Finset.card_erase_of_mem hmem, ha, nsmul_eq_mul,
      Nat.cast_sub (by rw [← ha]; exact Finset.card_pos.mpr ⟨i, hmem⟩), Nat.cast_one]
  have h2 : ∑ j ∈ univ.filter (fun j => c j ≠ c i), ruler r c i j = b / 2 := by
    rw [Finset.sum_congr rfl fun j hj => agree_other r c
      (by simpa using (Finset.mem_filter.mp hj).2.symm)]
    rw [Finset.sum_const, hb, nsmul_eq_mul]; ring
  rw [ballot_avg, ← Finset.sum_filter_add_sum_filter_not univ (fun j => c j = c i), h1, h2, hn]
  ring

/-! ### Majority rule -/

lemma majority_sg (r : ℝ) (c : V → Bool) (i : V) :
    majority r c i = 1 / 2 + 1 / 2 * T r c fun σ => sg (σ i) * sg (maj σ) := by
  simp only [majority, ite_sg, T_affine]

omit [DecidableEq V] in
lemma S_maj (σ : V → Bool) : S σ * sg (maj σ) = |S σ| := by
  by_cases h : 0 < S σ
  · simp [maj, h, abs_of_pos h]
  · simp [maj, h, abs_of_nonpos (not_lt.mp h)]

omit [DecidableEq V] in
lemma abs_S_le (σ : V → Bool) : |S σ| ≤ Fintype.card V := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  have : ∀ b, |sg b| = 1 := fun b => by cases b <;> simp
  simp [this]

omit [DecidableEq V] in
lemma S_comp (σ : V → Bool) (e : Equiv.Perm V) : S (σ ∘ e) = S σ :=
  Equiv.sum_comp e fun v => sg (σ v)

omit [DecidableEq V] in
lemma maj_comp (σ : V → Bool) (e : Equiv.Perm V) : maj (σ ∘ e) = maj σ := by simp [maj, S_comp]

/-- Voters whose exchange keeps the means have the same expectation. -/
lemma E_swap {m : V → ℝ} {i j : V} (h : m i = m j) :
    E m (fun σ => sg (σ i) * sg (maj σ)) = E m (fun σ => sg (σ j) * sg (maj σ)) := by
  have hm : ∀ v, m (Equiv.swap i j v) = m v := fun v => by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  refine Fintype.sum_equiv ((Equiv.swap i j).arrowCongr (Equiv.refl Bool)) _ _ fun σ => ?_
  have e : (Equiv.swap i j).arrowCongr (Equiv.refl Bool) σ = σ ∘ Equiv.swap i j := by
    ext v; simp
  rw [e]
  beta_reduce
  rw [maj_comp, Function.comp_apply, Equiv.swap_apply_right]
  congr 1
  rw [w, w, ← Equiv.prod_comp (Equiv.swap i j)]
  simp [hm]

/-- All voters alike: the second moment. -/
lemma E_alike {t : ℝ} (ht : |t| ≤ 1) (i : V) :
    t ^ 2 + (1 - t ^ 2) / Fintype.card V ≤ E (fun _ => t) fun σ : V → Bool =>
      sg (σ i) * sg (maj σ) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  set x := E (fun _ => t) fun σ : V → Bool => sg (σ i) * sg (maj σ)
  have h1 : n * x = E (fun _ => t) fun σ : V → Bool => |S σ| := by
    have : ∀ σ : V → Bool, |S σ| = ∑ j, sg (σ j) * sg (maj σ) := fun σ => by
      rw [← S_maj, S, Finset.sum_mul]
    simp only [this]
    rw [E_sum, Finset.sum_congr rfl fun j _ => E_swap (m := fun _ : V => t) (i := j) (j := i) rfl]
    simp [n, x]
  have h2 : E (fun _ => t) (fun σ : V → Bool => S σ * S σ) = n + n * (n - 1) * t ^ 2 := by
    have : ∀ σ : V → Bool, S σ * S σ = ∑ j, ∑ k, sg (σ j) * sg (σ k) := fun σ => by
      rw [S, Finset.sum_mul_sum]
    simp only [this, E_sum]
    have hj : ∀ j : V, ∑ k, E (fun _ => t) (fun σ : V → Bool => sg (σ j) * sg (σ k)) =
        1 + (n - 1) * t ^ 2 := fun j => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl fun k hk =>
        E_pair (fun _ => t) (Finset.ne_of_mem_erase hk).symm]
      simp only [sg_sq, E_one]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
      ring
    simp only [hj]
    simp [n]; ring
  have h3 : E (fun _ => t) (fun σ : V → Bool => S σ * S σ) ≤ n * (n * x) := by
    rw [h1, ← E_mul]
    refine E_mono (fun _ => ht) fun σ => ?_
    rw [← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (abs_S_le σ) (abs_nonneg _)
  rw [h2] at h3
  have h4 : 1 + (n - 1) * t ^ 2 ≤ n * x := by
    refine le_of_mul_le_mul_left ?_ hn
    linarith
  have h5 : n * (t ^ 2 + (1 - t ^ 2) / n) = 1 + (n - 1) * t ^ 2 := by field_simp; ring
  exact le_of_mul_le_mul_left (by rw [h5]; exact h4) hn

/-- Change the votes of i and j. -/
def flip2 (i j : V) (σ : V → Bool) : V → Bool := fun v => if v = i ∨ v = j then !σ v else σ v

omit [Fintype V] in
lemma flip2_flip2 (i j : V) (σ : V → Bool) : flip2 i j (flip2 i j σ) = σ := by
  ext v; by_cases h : v = i ∨ v = j <;> simp [flip2, h]

omit [DecidableEq V] in
lemma maj_mono {σ τ : V → Bool} (h : ∀ v, sg (σ v) ≤ sg (τ v)) : sg (maj σ) ≤ sg (maj τ) := by
  have hS : S σ ≤ S τ := Finset.sum_le_sum fun v _ => h v
  by_cases h1 : 0 < S σ
  · simp [maj, h1, h1.trans_le hS]
  · by_cases h2 : 0 < S τ <;> simp [maj, h1, h2]

/-- Opposite means: the two products add up to at least 0. -/
lemma E_opposite {m : V → ℝ} (hm : ∀ v, |m v| ≤ 1) {i j : V} (hij : i ≠ j) (h : m j = -m i) :
    0 ≤ E m fun σ => (sg (σ i) + sg (σ j)) * sg (maj σ) := by
  set f : (V → Bool) → ℝ := fun σ => (sg (σ i) + sg (σ j)) * sg (maj σ) with hf
  have hi : ∀ σ, flip2 i j σ i = !σ i := fun σ => by simp [flip2]
  have hj : ∀ σ, flip2 i j σ j = !σ j := fun σ => by simp [flip2]
  have hre : E m f = ∑ σ, w m (flip2 i j σ) * f (flip2 i j σ) :=
    (Fintype.sum_equiv ⟨flip2 i j, flip2 i j, flip2_flip2 i j, flip2_flip2 i j⟩ _ _
      fun σ => rfl).symm
  have hsum : 0 ≤ E m f + E m f := by
    nth_rewrite 2 [hre]
    rw [E, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun σ _ => ?_
    by_cases hs : σ i = σ j
    · have hw : w m (flip2 i j σ) = w m σ := by
        have hi' : i ∈ (univ : Finset V) := mem_univ i
        have hj' : j ∈ univ.erase i := by simp [hij.symm]
        rw [w, w, ← Finset.mul_prod_erase _ _ hi', ← Finset.mul_prod_erase _ _ hj',
          ← Finset.mul_prod_erase _ (fun v => (1 + sg (σ v) * m v) / 2) hi',
          ← Finset.mul_prod_erase _ (fun v => (1 + sg (σ v) * m v) / 2) hj']
        have hrest : ∏ v ∈ (univ.erase i).erase j, (1 + sg (flip2 i j σ v) * m v) / 2 =
            ∏ v ∈ (univ.erase i).erase j, (1 + sg (σ v) * m v) / 2 :=
          Finset.prod_congr rfl fun v hv => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
            simp [flip2, hv.1, hv.2]
        rw [hrest, hi, hj, sg_not, sg_not, h, hs]
        ring
      rw [hw, ← mul_add]
      refine mul_nonneg (w_nonneg hm σ) ?_
      simp only [hf, hi, hj, sg_not, ← hs]
      cases hb : σ i
      · have := maj_mono (σ := σ) (τ := flip2 i j σ) fun v => by
          by_cases hv : v = i ∨ v = j
          · have : σ v = false := by rcases hv with e | e <;> rw [e] <;> [exact hb; rw [← hs, hb]]
            simp [flip2, hv, this]
          · simp [flip2, hv]
        simp only [sg_false]; linarith
      · have := maj_mono (σ := flip2 i j σ) (τ := σ) fun v => by
          by_cases hv : v = i ∨ v = j
          · have : σ v = true := by rcases hv with e | e <;> rw [e] <;> [exact hb; rw [← hs, hb]]
            simp [flip2, hv, this]
          · simp [flip2, hv]
        simp only [sg_true]; linarith
    · have hs' : σ j = !σ i := by cases h1 : σ i <;> cases h2 : σ j <;> simp_all
      simp only [hf, hi, hj, hs', sg_not]
      simp
  linarith

lemma abs_mean {r : ℝ} (hr : |r| ≤ 1) (b : Bool) : |r * sg b| ≤ 1 := by cases b <;> simpa using hr

/-- **Majority rule, averaged over the two blocs**, beats a ruler from a bloc
    chosen by a fair coin. -/
theorem majority_sum {r : ℝ} (hr : |r| ≤ 1) (c : V → Bool) {i j : V} (hc : c i ≠ c j) :
    1 + r ^ 2 / 2 + (1 - r ^ 2) / (2 * Fintype.card V) ≤ majority r c i + majority r c j := by
  have hij : i ≠ j := fun e => hc (by rw [e])
  set g : (Bool → Bool) → ℝ := fun s => E (fun v => r * sg (s (c v))) fun σ =>
    (sg (σ i) + sg (σ j)) * sg (maj σ)
  have hT : majority r c i + majority r c j = 1 + 1 / 8 * ∑ s, g s := by
    have : ∀ s, g s = E (fun v => r * sg (s (c v))) (fun σ => sg (σ i) * sg (maj σ)) +
        E (fun v => r * sg (s (c v))) (fun σ => sg (σ j) * sg (maj σ)) := fun s => by
      simp only [g, add_mul, E_add]
    simp only [this, Finset.sum_add_distrib, majority_sg, T]
    ring
  -- both blocs on the side x
  have hsame : ∀ x : Bool, 2 * (r ^ 2 + (1 - r ^ 2) / Fintype.card V) ≤
      g (fun b : Bool => if b then x else x) := fun x => by
    have e : (fun v : V => r * sg ((fun b : Bool => if b then x else x) (c v))) =
        fun _ => r * sg x := by ext v; simp
    have h2 : (r * sg x) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * sg_sq x
    have hi := E_alike (abs_mean hr x) i
    have hj := E_alike (abs_mean hr x) j
    rw [h2] at hi hj
    simp only [g, e, add_mul, E_add]
    linarith
  -- the blocs on different sides
  have hdiff : ∀ x : Bool, 0 ≤ g (fun b : Bool => if b then x else !x) := fun x => by
    refine E_opposite (fun v => abs_mean hr _) hij ?_
    cases hi : c i <;> cases hj : c j <;> simp_all [sg_not]
  have h1 := hsame true
  have h2 := hsame false
  have h3 := hdiff true
  have h4 := hdiff false
  simp only [Bool.not_true, Bool.not_false] at h3 h4
  rw [hT, sum_sides]
  simp only [Fintype.sum_bool]
  have e : (1 - r ^ 2) / (2 * (Fintype.card V : ℝ)) = (1 - r ^ 2) / Fintype.card V / 2 := by
    rw [mul_comm, div_div]
  rw [e]
  linarith

/-! ### Majority rule gives at least one half -/

/-- Change the votes of the bloc b. -/
def flipB (c : V → Bool) (b : Bool) (σ : V → Bool) : V → Bool :=
  fun v => if c v = b then !σ v else σ v

/-- Change the side of the bloc b. -/
def flipS (b : Bool) (s : Bool → Bool) : Bool → Bool := fun x => if x = b then !s x else s x

omit [Fintype V] [DecidableEq V] in
lemma flipB_flipB (c : V → Bool) (b : Bool) (σ : V → Bool) : flipB c b (flipB c b σ) = σ := by
  ext v; by_cases h : c v = b <;> simp [flipB, h]

lemma flipS_flipS (b : Bool) (s : Bool → Bool) : flipS b (flipS b s) = s := by
  ext v; by_cases h : v = b <;> simp [flipS, h]

/-- Changing the side and the votes of a bloc together keeps the expectation. -/
lemma T_flip (r : ℝ) (c : V → Bool) (b : Bool) (f : (V → Bool) → ℝ) :
    T r c (fun σ => f (flipB c b σ)) = T r c f := by
  rw [T, T]
  congr 1
  refine Fintype.sum_equiv ⟨flipS b, flipS b, flipS_flipS b, flipS_flipS b⟩ _ _ fun s => ?_
  refine Fintype.sum_equiv ⟨flipB c b, flipB c b, flipB_flipB c b, flipB_flipB c b⟩ _ _ fun σ => ?_
  simp only [Equiv.coe_fn_mk]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h : c v = b
  · simp only [flipB, flipS, h, ite_true, sg_not]; ring
  · simp only [flipB, flipS, h, ite_false]

omit [DecidableEq V] in
lemma S_ne_zero (hodd : Odd (Fintype.card V)) (σ : V → Bool) : S σ ≠ 0 := by
  have h : S σ = ((2 * (univ.filter fun v => σ v = true).card - Fintype.card V : ℤ) : ℝ) := by
    have : ∀ b : Bool, sg b = 2 * (if b = true then 1 else 0) - 1 := fun b => by
      cases b <;> norm_num [sg]
    simp only [S, this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [h]
  intro h0
  have h0 := Int.cast_eq_zero.mp h0
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **Majority rule gives every voter at least one half.** -/
theorem majority_half (hodd : Odd (Fintype.card V)) {r : ℝ} (hr : |r| ≤ 1) (c : V → Bool) (i : V) :
    1 / 2 ≤ majority r c i := by
  set A := univ.filter fun v => c v = c i
  have hA : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, by simp [A]⟩
  set f : (V → Bool) → ℝ := fun σ => (∑ v ∈ A, sg (σ v)) * sg (maj σ) with hf
  have hsum : T r c f = A.card * T r c fun σ => sg (σ i) * sg (maj σ) := by
    have : ∀ s : Bool → Bool, E (fun v => r * sg (s (c v))) f =
        A.card * E (fun v => r * sg (s (c v))) fun σ => sg (σ i) * sg (maj σ) := fun s => by
      simp only [hf, Finset.sum_mul]
      rw [E_sum, Finset.sum_congr rfl fun v hv => E_swap (i := v) (j := i) (by
        rw [(Finset.mem_filter.mp hv).2])]
      simp
    simp only [T, this, ← Finset.mul_sum]; ring
  -- the other bloc changes sides
  have hpt : ∀ σ, 0 ≤ f σ + f (flipB c (!c i) σ) := fun σ => by
    set Y := ∑ v ∈ A, sg (σ v) with hY
    set X := ∑ v ∈ univ.filter (fun v => ¬ c v = c i), sg (σ v) with hX
    have e1 : S σ = Y + X := (Finset.sum_filter_add_sum_filter_not univ _ _).symm
    have hY' : ∑ v ∈ A, sg (flipB c (!c i) σ v) = Y := Finset.sum_congr rfl fun v hv => by
      simp [flipB, (Finset.mem_filter.mp hv).2]
    have hX' : ∑ v ∈ univ.filter (fun v => ¬ c v = c i), sg (flipB c (!c i) σ v) = -X := by
      rw [hX, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have : c v = !c i := by
        have := (Finset.mem_filter.mp hv).2
        cases h1 : c v <;> cases h2 : c i <;> simp_all
      simp [flipB, this, sg_not]
    have e2 : S (flipB c (!c i) σ) = Y - X := by
      rw [S, ← Finset.sum_filter_add_sum_filter_not univ (fun v => c v = c i), hX']
      change ∑ v ∈ A, _ + _ = _
      rw [hY']; ring
    have n1 := S_ne_zero hodd σ
    have n2 := S_ne_zero hodd (flipB c (!c i) σ)
    simp only [hf, hY', ← hY, maj, e1, e2] at *
    rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2
    · simp only [not_lt.mpr h1.le, not_lt.mpr h2.le, decide_false, sg_false]; linarith
    · simp only [not_lt.mpr h1.le, h2, decide_false, decide_true, sg_false, sg_true]; linarith
    · simp only [h1, not_lt.mpr h2.le, decide_false, decide_true, sg_false, sg_true]; linarith
    · simp only [h1, h2, decide_true, sg_true]; linarith
  have h0 : 0 ≤ T r c f + T r c f := by
    nth_rewrite 2 [← T_flip r c (!c i) f]
    rw [T, T, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => ?_)
    rw [← E_add]
    exact Finset.sum_nonneg fun σ _ => mul_nonneg (w_nonneg (fun v => abs_mean hr _) σ) (hpt σ)
  have h1 : 0 ≤ T r c fun σ => sg (σ i) * sg (maj σ) := by
    refine nonneg_of_mul_nonneg_right ?_ hA
    rw [← hsum]; linarith
  rw [majority_sg]; linarith

/-- **The threshold exceeds one half.** A voter who has the chance q of
    being in the bloc of i (which would install a ruler i' of its own) and
    1 − q of being in the bloc of j does better when takeovers are refused, for
    0 < q ≤ 1/2. -/
theorem refuse (hodd : Odd (Fintype.card V)) {r : ℝ} (hr : |r| < 1) (c : V → Bool) {i i' j : V}
    (hi : i ≠ i') (hi' : c i = c i') (hc : c i ≠ c j) {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) :
    q * ruler r c i i' + (1 - q) * ruler r c j i' < q * majority r c i + (1 - q) * majority r c j := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hs := majority_sum hr.le c hc
  have hj := majority_half hodd hr.le c j
  have hr2 : r ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  have hpos : 0 < (1 - r ^ 2) / (2 * (Fintype.card V : ℝ)) := div_pos (by linarith) (by positivity)
  rw [agree_same r c hi hi', agree_other r c (by rw [← hi']; exact hc.symm)]
  have e : (1 - r ^ 2) / (2 * (Fintype.card V : ℝ)) ≤
      majority r c i + majority r c j - 1 - r ^ 2 / 2 := by linarith
  have k1 := mul_pos h0 (hpos.trans_le e)
  have k2 := mul_nonneg (by linarith : 0 ≤ 1 - 2 * q) (sub_nonneg.mpr hj)
  linarith

end Blocs
