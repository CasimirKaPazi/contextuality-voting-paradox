/-
  The median behind a veil, *CORE and the Formal Results* (`notes/consent/core-connection.md`,
  Section 3h, "Before the others' ideals are known"): the step that carries the proposition.

  Setting. n members, ideals in [0, 1], a member of type p, losses proportional to distance. A
  rank rule puts weight on the ranks 1, …, n; the random ballot puts 1/n on each and the median
  everything on the middle rank m = (n + 1)/2. The note computes the expected distance d_j from p
  to the j-th smallest ideal by conditioning on the number b of the others below p: given b, it
  is p(b + 1 − j)/(b + 1) for j ≤ b + 1 and (1 − p)(j − b − 1)/(n − b) for j ≥ b + 1, and b is
  binomial with parameters n − 1 and p. Here that closed form is the definition: `g n p b x` is
  the larger of the two affine functions (on integer ranks it is the case distinction above),
  and `dist n p x` their average with the binomial weights `wt n p b`.

  * `g_support`, `dist_support`: at every point x₀ each `g n p b`, and hence `dist n p`, lies
    above an affine function that touches it at x₀ (the active one of the two pieces): the
    convexity in the rank.
  * `pooling`: **of two rank rules with the same mean rank, the less spread-out is weakly
    preferred**: if w arises from w′ by spreading each rank i over ranks j with weights K i j of
    mean i (pooling is the reverse), then the expected distance under w′ is at most that under
    w. Jensen's inequality, by the supporting lines.
  * `median_le`: the median gives an expected loss at most that of the random ballot, for every
    type and every n.
  * `median_lt`: strictly, for 0 < p < 1 and odd n ≥ 3: the term b = (n − 1)/2 has positive
    weight and its bend at the middle rank, and the kink there gives the strict inequality.
  * `median_eq_ends`: equality for p = 0 and p = 1, where `dist` is affine on the ranks.
  * `median_veil`: **the proposition**: for odd n ≥ 3 and 0 ≤ p ≤ 1 the median is at most the
    random ballot, with equality exactly for p = 0 and p = 1.

  Not here: that `dist n p j` is the expected distance, that is, the expected order statistics of
  independent uniform ideals (the note's "given that b of the others lie below p, they are
  uniform on [0, p] …"), which needs integrals. The proposition is checked for the closed form.
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace CoreVeil

/-- The binomial weight of b of the other n − 1 members below p. -/
noncomputable def wt (n : ℕ) (p : ℝ) (b : ℕ) : ℝ := ((n - 1).choose b : ℝ) * p ^ b * (1 - p) ^ (n - 1 - b)

/-- The expected distance to the rank-x ideal given b others below p: the larger of the two
affine pieces, which on the ranks 1, …, n is the note's case distinction. -/
noncomputable def g (n : ℕ) (p : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  max (p * ((b : ℝ) + 1 - x) / ((b : ℝ) + 1)) ((1 - p) * (x - (b : ℝ) - 1) / ((n : ℝ) - b))

/-- The expected distance to the rank-x ideal. -/
noncomputable def dist (n : ℕ) (p : ℝ) (x : ℝ) : ℝ := ∑ b ∈ range n, wt n p b * g n p b x

lemma wt_nn {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ℕ) : 0 ≤ wt n p b := by
  unfold wt
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- **A supporting line of each piece** at every point. -/
lemma g_support (n : ℕ) (p : ℝ) (b : ℕ) (x₀ : ℝ) :
    ∃ s, ∀ x, g n p b x₀ + s * (x - x₀) ≤ g n p b x := by
  unfold g
  set A := p / ((b : ℝ) + 1)
  set B := (1 - p) / ((n : ℝ) - b)
  have e1 : ∀ x, p * ((b : ℝ) + 1 - x) / ((b : ℝ) + 1) = A * ((b : ℝ) + 1 - x) := fun x => by
    simp only [A]; ring
  have e2 : ∀ x, (1 - p) * (x - (b : ℝ) - 1) / ((n : ℝ) - b) = B * (x - (b : ℝ) - 1) :=
    fun x => by simp only [B]; ring
  simp only [e1, e2]
  by_cases h : B * (x₀ - b - 1) ≤ A * (b + 1 - x₀)
  · refine ⟨-A, fun x => ?_⟩
    rw [max_eq_left h]
    exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
  · refine ⟨B, fun x => ?_⟩
    rw [max_eq_right (le_of_lt (not_le.mp h))]
    exact le_trans (le_of_eq (by ring)) (le_max_right _ _)

/-- **A supporting line of the expected distance** at every point: it is convex in the rank. -/
lemma dist_support {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x₀ : ℝ) :
    ∃ s, ∀ x, dist n p x₀ + s * (x - x₀) ≤ dist n p x := by
  choose s hs using fun b => g_support n p b x₀
  refine ⟨∑ b ∈ range n, wt n p b * s b, fun x => ?_⟩
  unfold dist
  rw [sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun b _ => by
    have := mul_le_mul_of_nonneg_left (hs b x) (wt_nn (n := n) h0 h1 b)
    linarith

/-- **Pooling ranks**: if the rank rule w arises from w′ by spreading each rank i over the ranks
with weights K i j of mean i, every type weakly prefers w′. -/
theorem pooling {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (R : Finset ℕ) (w' : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) (hw' : ∀ i ∈ R, 0 ≤ w' i) (hK1 : ∀ i ∈ R, ∑ j ∈ R, K i j = 1)
    (hKm : ∀ i ∈ R, ∑ j ∈ R, K i j * (j : ℝ) = i) (hK0 : ∀ i ∈ R, ∀ j ∈ R, 0 ≤ K i j) :
    ∑ i ∈ R, w' i * dist n p i ≤ ∑ j ∈ R, (∑ i ∈ R, w' i * K i j) * dist n p j := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨s, hs⟩ := dist_support (n := n) h0 h1 (i : ℝ)
  have key : dist n p i ≤ ∑ j ∈ R, K i j * dist n p j := by
    calc dist n p i = ∑ j ∈ R, K i j * (dist n p i + s * ((j : ℝ) - i)) := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hK1 i hi, one_mul]
          have : ∑ j ∈ R, K i j * (s * ((j : ℝ) - i)) = s * (∑ j ∈ R, K i j * (j : ℝ) -
              (∑ j ∈ R, K i j) * i) := by
            rw [sum_mul, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun j _ => by ring
          rw [this, hKm i hi, hK1 i hi]; ring
      _ ≤ ∑ j ∈ R, K i j * dist n p j :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hs j) (hK0 i hi j hj)
  calc w' i * dist n p i ≤ w' i * ∑ j ∈ R, K i j * dist n p j :=
        mul_le_mul_of_nonneg_left key (hw' i hi)
    _ = ∑ j ∈ R, w' i * K i j * dist n p j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

/-- The sum of the ranks 1, …, n. -/
lemma sum_ranks (n : ℕ) : ∑ j ∈ Icc 1 n, (j : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- The middle rank. -/
noncomputable def mid (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

lemma sum_dev (n : ℕ) : ∑ j ∈ Icc 1 n, ((j : ℝ) - mid n) = 0 := by
  rw [sum_sub_distrib, sum_ranks, sum_const, Nat.card_Icc, nsmul_eq_mul, mid]
  push_cast
  ring

/-- **The median is at most the random ballot**, for every type. -/
theorem median_le {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (n : ℝ) * dist n p (mid n) ≤ ∑ j ∈ Icc 1 n, dist n p j := by
  obtain ⟨s, hs⟩ := dist_support (n := n) h0 h1 (mid n)
  calc (n : ℝ) * dist n p (mid n) = ∑ j ∈ Icc 1 n, (dist n p (mid n) + s * ((j : ℝ) - mid n)) := by
        rw [sum_add_distrib, ← mul_sum, sum_dev, sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ∑ j ∈ Icc 1 n, dist n p j := sum_le_sum fun j _ => hs j

/-- The bend of the middle piece: for b = k and n = 2k + 1 the piece has its bend at the middle
rank, with a kink of size 1/(k + 1). -/
lemma g_kink (k : ℕ) (p : ℝ) (x : ℝ) :
    ((1 - 2 * p) / (2 * ((k : ℝ) + 1))) * (x - mid (2 * k + 1)) +
      (1 / (2 * ((k : ℝ) + 1))) * |x - mid (2 * k + 1)| ≤ g (2 * k + 1) p k x := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hm : mid (2 * k + 1) = (k : ℝ) + 1 := by simp only [mid]; push_cast; ring
  have hn : ((2 * k + 1 : ℕ) : ℝ) - k = (k : ℝ) + 1 := by push_cast; ring
  rw [hm]
  unfold g
  rw [hn]
  rcases le_total 0 (x - ((k : ℝ) + 1)) with h | h
  · rw [abs_of_nonneg h]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    field_simp
    ring
  · rw [abs_of_nonpos h]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    field_simp
    ring

/-- **Strictly, for every type inside the interval** and odd n ≥ 3. -/
theorem median_lt {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ((2 * k + 1 : ℕ) : ℝ) * dist (2 * k + 1) p (mid (2 * k + 1)) <
      ∑ j ∈ Icc 1 (2 * k + 1), dist (2 * k + 1) p j := by
  set n := 2 * k + 1 with hn
  set m := mid n
  choose s hs using fun b => g_support n p b m
  have hkn : k ∈ range n := mem_range.mpr (by omega)
  have hwk : 0 < wt n p k := by
    unfold wt
    have : 0 < 1 - p := by linarith
    have : (0 : ℝ) < ((n - 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    positivity
  set c := wt n p k * (1 / (2 * ((k : ℝ) + 1)))
  have hc : 0 < c := by positivity
  set S := wt n p k * ((1 - 2 * p) / (2 * ((k : ℝ) + 1))) +
    ∑ b ∈ (range n).erase k, wt n p b * s b
  -- the gm of the middle piece is zero
  have hgk : g n p k m = 0 := by
    have hm : m = (k : ℝ) + 1 := by simp only [m, mid, hn]; push_cast; ring
    have hn' : (n : ℝ) - k = (k : ℝ) + 1 := by simp only [hn]; push_cast; ring
    simp only [g, hm, hn']
    simp
  have hlow : ∀ x, dist n p m + S * (x - m) + c * |x - m| ≤ dist n p x := by
    intro x
    unfold dist
    rw [← add_sum_erase _ _ hkn, ← add_sum_erase _ _ hkn]
    have hk' := g_kink k p x
    have hrest : ∑ b ∈ (range n).erase k, wt n p b * g n p b m +
        (∑ b ∈ (range n).erase k, wt n p b * s b) * (x - m) ≤
        ∑ b ∈ (range n).erase k, wt n p b * g n p b x := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun b _ => by
        have := mul_le_mul_of_nonneg_left (hs b x) (wt_nn (n := n) h0.le h1.le b)
        linarith
    have hmid := mul_le_mul_of_nonneg_left hk' hwk.le
    rw [hgk]
    simp only [S, c]
    nlinarith
  have hdev : 0 < ∑ j ∈ Icc 1 n, |(j : ℝ) - m| := by
    have h1mem : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have : 0 < |((1 : ℕ) : ℝ) - m| := by
      have hm : m = (k : ℝ) + 1 := by simp only [m, mid, hn]; push_cast; ring
      rw [hm]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_pos]
      push_cast
      linarith
    exact lt_of_lt_of_le this (single_le_sum (f := fun j : ℕ => |(j : ℝ) - m|)
      (fun _ _ => abs_nonneg _) h1mem)
  calc (n : ℝ) * dist n p m
      < ∑ j ∈ Icc 1 n, (dist n p m + S * ((j : ℝ) - m) + c * |(j : ℝ) - m|) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_dev, sum_const,
          Nat.card_Icc, nsmul_eq_mul]
        push_cast
        nlinarith
    _ ≤ ∑ j ∈ Icc 1 n, dist n p j := sum_le_sum fun j _ => hlow j

/-- Where the expected distance is affine on the ranks, the median and the random ballot agree. -/
lemma eq_of_affine {n : ℕ} {f : ℝ → ℝ} (a s : ℝ) (hm : f (mid n) = a + s * mid n)
    (hf : ∀ j ∈ Icc 1 n, f j = a + s * j) :
    (n : ℝ) * f (mid n) = ∑ j ∈ Icc 1 n, f j := by
  rw [sum_congr rfl fun j hj => hf j hj, sum_add_distrib, ← mul_sum, sum_ranks, sum_const,
    Nat.card_Icc, nsmul_eq_mul, hm, mid]
  push_cast
  ring

/-- **Equality at the ends of the interval**: for p = 0 and p = 1 the expected distance is
affine on the ranks. -/
theorem median_eq_ends {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p = 0 ∨ p = 1) :
    (n : ℝ) * dist n p (mid n) = ∑ j ∈ Icc 1 n, dist n p j := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmid1 : 1 ≤ mid n := by simp only [mid]; linarith
  have hmidn : mid n ≤ n := by simp only [mid]; linarith
  rcases hp with rfl | rfl
  · -- p = 0: only b = 0, and the distance is (x − 1)/n
    have hd : ∀ x : ℝ, 1 ≤ x → dist n 0 x = -1 / n + (1 / n) * x := by
      intro x hx
      unfold dist
      rw [sum_eq_single 0 (fun b _ hb => by simp [wt, zero_pow hb]) (by simp; omega)]
      simp only [wt, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, sub_zero, one_pow,
        g, CharP.cast_eq_zero, zero_add, zero_mul, zero_div, mul_one, sub_zero]
      rw [max_eq_right (div_nonneg (by linarith) (by linarith))]
      ring
    exact eq_of_affine _ _ (hd _ hmid1) fun j hj => hd _ (by
      have := (mem_Icc.mp hj).1; exact_mod_cast this)
  · -- p = 1: only b = n − 1, and the distance is (n − x)/n
    have hd : ∀ x : ℝ, x ≤ n → dist n 1 x = 1 + (-1 / n) * x := by
      intro x hx
      unfold dist
      rw [sum_eq_single (n - 1) (fun b hb hb' => by
          have : 0 < n - 1 - b := by have := mem_range.mp hb; omega
          simp [wt, zero_pow this.ne']) (by simp; omega)]
      have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
      simp only [wt, Nat.choose_self, Nat.cast_one, one_pow, mul_one, sub_self, Nat.sub_self,
        pow_zero, g, hc, one_mul, zero_mul, zero_div]
      rw [show (n : ℝ) - 1 + 1 = n by ring, max_eq_left (div_nonneg (by linarith) (by linarith))]
      field_simp
      ring
    exact eq_of_affine _ _ (hd _ hmidn) fun j hj => hd _ (by
      have := (mem_Icc.mp hj).2; exact_mod_cast this)

/-- **The median behind a veil**: for odd n ≥ 3 and every type 0 ≤ p ≤ 1, the median gives an
expected loss at most that of the random ballot, with equality exactly at the two ends. -/
theorem median_veil {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    dist (2 * k + 1) p (mid (2 * k + 1)) ≤
      (∑ j ∈ Icc 1 (2 * k + 1), dist (2 * k + 1) p j) / ((2 * k + 1 : ℕ) : ℝ) ∧
    (dist (2 * k + 1) p (mid (2 * k + 1)) =
      (∑ j ∈ Icc 1 (2 * k + 1), dist (2 * k + 1) p j) / ((2 * k + 1 : ℕ) : ℝ) ↔
      p = 0 ∨ p = 1) := by
  have hn : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  refine ⟨by rw [le_div_iff₀ hn, mul_comm]; exact median_le h0 h1, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hp
    push Not at hp
    have := median_lt hk (lt_of_le_of_ne h0 (Ne.symm hp.1)) (lt_of_le_of_ne h1 hp.2)
    rw [eq_div_iff hn.ne'] at h
    linarith
  · rw [eq_div_iff hn.ne', mul_comm]
    exact median_eq_ends (by omega) h

end CoreVeil
