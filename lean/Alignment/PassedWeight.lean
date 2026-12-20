/-
  Propositions 5 and 6 of *When the Refusal of Takeover Is Forced*
  (`notes/alignment/refusing-takeover.md`, Section 6).

  Setting. A walk on a finite set V stops at i with probability k i > 0 and
  otherwise moves to j with probability T i j (`Walk`); `M` is the matrix of
  moving on. A member who names no one has k i = 1, and T i is then without
  effect. The weight of x from o is the sum over t of the probability of
  stopping at x in step t (`weight`), and `enter R o` is the sum over t of the
  probability of entering R for the first time in step t. Both series converge,
  since every k i is positive (`decay`).

  * `prop5` (Proposition 5): if the members of R name only members of R, the
    total weight of R from o is the probability that the walk enters R.
    `weight_total`: the walk stops with probability one.
  * `prop5_zero`: it is 0 when no chain of namings leads from o into R, stated
    with a set S that contains o, is disjoint from R and names no one outside.
  * `prop5_inside`: it does not change when namings or stopping probabilities
    inside R change.
  * `prop5_added`: it does not change when members are added who are named only
    from within the ring.
  * `prop6` (Proposition 6): if every holder serves with the same probability a,
    the distribution of the final holder solves the PageRank equation with
    damping 1 − a and restart v, for any v, the uniform one included.
    `pageRank_unique`: for 0 < a ≤ 1 that equation has one solution.

  Not here: the rules of the CORE paper without return, and the cited theorem on
  symmetric reputation functions.

  Drift of the body under passing (*Consent across Levels of Delegation*, Proposition 9):
  `shift_le`, a change of a lottery changes an expectation by at most the range times the total
  variation distance; `drift_le`, final holders distributed as `a` times the first holders plus
  `1 − a` times any lottery differ from them by at most `1 − a`; `drift_le_passed`, the views of first
  and final holders differ by at most the probability that a seat is passed across views, hence by at
  most the probability that it is passed. `shift_attained`: some utility with
  values 0 and 1 changes by exactly the total variation distance. `no_drift_iff`: for 0 < a < 1 the
  final holders are distributed as the members exactly when the columns of the rule add up to one.
-/

module

public import Mathlib

@[expose] public section

open Finset Matrix

namespace PassedWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A walk that stops at i with probability k i > 0 and otherwise moves to j with
    probability T i j. -/
structure Walk (V : Type*) [Fintype V] where
  k : V → ℝ
  T : V → V → ℝ
  k_pos : ∀ i, 0 < k i
  k_le : ∀ i, k i ≤ 1
  T_nonneg : ∀ i j, 0 ≤ T i j
  T_sum : ∀ i, ∑ j, T i j = 1

namespace Walk

variable (w : Walk V)

/-- The probability of moving on from i to j. -/
def M : Matrix V V ℝ := fun i j => (1 - w.k i) * w.T i j

omit [DecidableEq V] in
lemma M_nonneg (i j : V) : 0 ≤ w.M i j := mul_nonneg (by linarith [w.k_le i]) (w.T_nonneg i j)

omit [DecidableEq V] in
lemma M_sum (i : V) : ∑ j, w.M i j = 1 - w.k i := by
  simp only [M, ← Finset.mul_sum, w.T_sum, mul_one]

/-- The probability of stopping at x in step t, from o. -/
def stopAt (t : ℕ) (o x : V) : ℝ := (w.M ^ t) o x * w.k x

/-- The weight of x from o: the probability that the walk stops at x. -/
noncomputable def weight (o x : V) : ℝ := ∑' t, w.stopAt t o x

/-- The probability that the walk from o enters R for the first time in step t. -/
def enterAt (R : Finset V) : ℕ → V → ℝ
  | 0, i => if i ∈ R then 1 else 0
  | t + 1, i => if i ∈ R then 0 else ∑ j, w.M i j * enterAt R t j

/-- The probability that the walk from o ever enters R. -/
noncomputable def enter (R : Finset V) (o : V) : ℝ := ∑' t, w.enterAt R t o

/-- The members of R name only members of R. -/
def Closed (R : Finset V) : Prop := ∀ i ∈ R, ∀ j, j ∉ R → w.M i j = 0

/-! ### Convergence -/

omit [DecidableEq V] in
lemma exists_rate : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i, 1 - w.k i ≤ q := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨0, le_rfl, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨i₀, h0⟩ := Finite.exists_min w.k
    exact ⟨1 - w.k i₀, by linarith [w.k_le i₀], by linarith [w.k_pos i₀],
      fun i => by linarith [h0 i]⟩

omit [DecidableEq V] in
/-- A sequence of functions that is propagated by M decays geometrically. -/
lemma decay {f : ℕ → V → ℝ} (h0 : ∀ i, 0 ≤ f 0 i ∧ f 0 i ≤ 1)
    (hs : ∀ t i, 0 ≤ f (t + 1) i ∧ f (t + 1) i ≤ ∑ j, w.M i j * f t j) (i : V) :
    Summable fun t => f t i := by
  obtain ⟨q, hq0, hq1, hq⟩ := w.exists_rate
  have hb : ∀ t i, 0 ≤ f t i ∧ f t i ≤ q ^ t := by
    intro t
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      intro i
      refine ⟨(hs t i).1, (hs t i).2.trans ?_⟩
      calc ∑ j, w.M i j * f t j ≤ ∑ j, w.M i j * q ^ t :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (w.M_nonneg i j)
        _ = (1 - w.k i) * q ^ t := by rw [← Finset.sum_mul, w.M_sum]
        _ ≤ q * q ^ t := mul_le_mul_of_nonneg_right (hq i) (pow_nonneg hq0 t)
        _ = q ^ (t + 1) := by rw [pow_succ]; ring
  exact Summable.of_nonneg_of_le (fun t => (hb t i).1) (fun t => (hb t i).2)
    (summable_geometric_of_lt_one hq0 hq1)

lemma stop_succ (t : ℕ) (o x : V) : w.stopAt (t + 1) o x = ∑ j, w.M o j * w.stopAt t j x := by
  simp only [stopAt, pow_succ', Matrix.mul_apply, Finset.sum_mul, mul_assoc]

lemma stop_nonneg (t : ℕ) (o x : V) : 0 ≤ w.stopAt t o x := by
  induction t generalizing o with
  | zero =>
    simp only [stopAt, pow_zero, Matrix.one_apply]
    split_ifs
    · linarith [w.k_pos x]
    · simp
  | succ t ih =>
    rw [stop_succ]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (w.M_nonneg o j) (ih j)

lemma stop_summable (o x : V) : Summable fun t => w.stopAt t o x := by
  refine w.decay (f := fun t o => w.stopAt t o x) (fun i => ⟨w.stop_nonneg 0 i x, ?_⟩)
    (fun t i => ⟨w.stop_nonneg _ i x, (w.stop_succ t i x).le⟩) o
  simp only [stopAt, pow_zero, Matrix.one_apply]
  split_ifs
  · linarith [w.k_le x]
  · simp

lemma enter_nonneg (R : Finset V) (t : ℕ) (i : V) : 0 ≤ w.enterAt R t i := by
  induction t generalizing i with
  | zero => simp only [enterAt]; split_ifs <;> norm_num
  | succ t ih =>
    simp only [enterAt]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (w.M_nonneg i j) (ih j)

lemma enter_summable (R : Finset V) (o : V) : Summable fun t => w.enterAt R t o := by
  refine w.decay (f := w.enterAt R) (fun i => ⟨w.enter_nonneg R 0 i, ?_⟩)
    (fun t i => ⟨w.enter_nonneg R _ i, ?_⟩) o
  · simp only [enterAt]; split_ifs <;> norm_num
  · have : 0 ≤ ∑ j, w.M i j * w.enterAt R t j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (w.M_nonneg i j) (w.enter_nonneg R t j)
    simp only [enterAt]
    split_ifs
    · exact this
    · exact le_rfl

/-! ### One-step equations and uniqueness -/

lemma weight_step (o x : V) :
    w.weight o x = (if o = x then w.k x else 0) + ∑ j, w.M o j * w.weight j x := by
  unfold weight
  rw [(w.stop_summable o x).tsum_eq_zero_add]
  congr 1
  · simp [stopAt, Matrix.one_apply]
  · simp only [stop_succ]
    rw [Summable.tsum_finsetSum fun j _ => (w.stop_summable j x).mul_left _]
    exact sum_congr rfl fun j _ => tsum_mul_left

lemma enter_step (R : Finset V) (o : V) :
    w.enter R o = if o ∈ R then 1 else ∑ j, w.M o j * w.enter R j := by
  unfold enter
  rw [(w.enter_summable R o).tsum_eq_zero_add]
  by_cases h : o ∈ R
  · simp [enterAt, h]
  · simp only [enterAt, h, ite_false, zero_add]
    rw [Summable.tsum_finsetSum fun j _ => (w.enter_summable R j).mul_left _]
    exact sum_congr rfl fun j _ => tsum_mul_left

omit [DecidableEq V] in
/-- A function with |f i| ≤ Σ_j M i j |f j| everywhere is 0. -/
lemma eq_zero {f : V → ℝ} (hf : ∀ i, |f i| ≤ ∑ j, w.M i j * |f j|) (i : V) : f i = 0 := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => |f i|
  have h1 : |f m| ≤ (1 - w.k m) * |f m| := by
    refine (hf m).trans ?_
    rw [← w.M_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (w.M_nonneg m j)
  have h2 : |f m| ≤ 0 := by nlinarith [w.k_pos m, abs_nonneg (f m)]
  exact abs_nonpos_iff.mp ((hm i).trans h2)

/-! ### Proposition 5 -/

/-- The total weight of R from o. -/
noncomputable def weightOf (R : Finset V) (o : V) : ℝ := ∑ x ∈ R, w.weight o x

lemma weightOf_step (R : Finset V) (o : V) :
    w.weightOf R o = (if o ∈ R then w.k o else 0) + ∑ j, w.M o j * w.weightOf R j := by
  unfold weightOf
  rw [Finset.sum_congr rfl fun x _ => w.weight_step o x, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite_eq]
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => by rw [Finset.mul_sum]

/-- **Proposition 5.** The total weight of a closed set is the probability that
    the walk ever enters it. -/
theorem prop5 {R : Finset V} (hR : w.Closed R) (o : V) : w.weightOf R o = w.enter R o := by
  refine sub_eq_zero.mp (w.eq_zero (f := fun i => w.weightOf R i - w.enter R i) (fun i => ?_) o)
  have e : w.weightOf R i - w.enter R i = ∑ j, w.M i j * (w.weightOf R j - w.enter R j) := by
    have e1 : ∑ j, w.M i j * (w.weightOf R j - w.enter R j) =
        ∑ j, w.M i j * w.weightOf R j - ∑ j, w.M i j * w.enter R j := by
      rw [← Finset.sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e1, w.weightOf_step R i, w.enter_step R i]
    by_cases h : i ∈ R
    · have e2 : ∑ j, w.M i j * w.enter R j = 1 - w.k i := by
        rw [← w.M_sum]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ R
        · rw [w.enter_step R j, ite_eq_left hj, mul_one]
        · rw [hR i h j hj, zero_mul]
      rw [e2, ite_eq_left h, ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_right h]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (w.M_nonneg i j)]

/-- The total weight of all members is 1: the walk stops with probability one. -/
theorem weight_total (o : V) : ∑ x, w.weight o x = 1 := by
  have h := w.prop5 (R := univ) (fun i _ j hj => absurd (mem_univ j) hj) o
  rw [w.enter_step] at h
  simpa [weightOf] using h

/-- **Proposition 5, no chain.** If a set S contains o, is disjoint from R and no
    one in S names anyone outside S, then R has weight zero from o. -/
theorem prop5_zero {R S : Finset V} (hR : w.Closed R) (hS : w.Closed S) (hd : Disjoint S R)
    {o : V} (ho : o ∈ S) : w.weightOf R o = 0 := by
  have h0 : ∀ t, ∀ i ∈ S, w.enterAt R t i = 0 := by
    intro t
    induction t with
    | zero => intro i hi; simp [enterAt, Finset.disjoint_left.mp hd hi]
    | succ t ih =>
      intro i hi
      simp only [enterAt, Finset.disjoint_left.mp hd hi, ite_false]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ S
      · rw [ih j hj, mul_zero]
      · rw [hS i hi j hj, zero_mul]
  rw [w.prop5 hR, enter]
  simp [h0 _ o ho]

/-- **Proposition 5, namings inside R.** Two walks that agree outside R give R
    the same weight. -/
theorem prop5_inside (w' : Walk V) {R : Finset V} (hR : w.Closed R) (hR' : w'.Closed R)
    (h : ∀ i, i ∉ R → ∀ j, w.M i j = w'.M i j) (o : V) : w.weightOf R o = w'.weightOf R o := by
  rw [w.prop5 hR, w'.prop5 hR']
  have e : ∀ t i, w.enterAt R t i = w'.enterAt R t i := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      simp only [enterAt]
      split_ifs with hi
      · rfl
      · exact sum_congr rfl fun j _ => by rw [h i hi j, ih j]
  simp only [enter, e]

/-- **Proposition 5, new members.** Adding members N who are named only from
    within the ring does not change the weight of the ring from a member who was
    there before; the ring now includes N. -/
theorem prop5_added {N : Type*} [Fintype N] [DecidableEq N] (w' : Walk (V ⊕ N)) {R : Finset V}
    (hR : w.Closed R) (hR' : w'.Closed (R.disjSum univ))
    (h : ∀ i, i ∉ R → ∀ j, w'.M (Sum.inl i) (Sum.inl j) = w.M i j)
    (hN : ∀ i, i ∉ R → ∀ n, w'.M (Sum.inl i) (Sum.inr n) = 0) (o : V) :
    w'.weightOf (R.disjSum univ) (Sum.inl o) = w.weightOf R o := by
  rw [w.prop5 hR, w'.prop5 hR']
  have e : ∀ t i, w'.enterAt (R.disjSum univ) t (Sum.inl i) = w.enterAt R t i := by
    intro t
    induction t with
    | zero => intro i; simp [enterAt]
    | succ t ih =>
      intro i
      simp only [enterAt, Finset.inl_mem_disjSum]
      split_ifs with hi
      · rfl
      · rw [Fintype.sum_sum_type]
        simp only [h i hi, hN i hi, ih, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [enter, e]

/-! ### Proposition 6 -/

/-- The distribution of the final holder when the first is drawn from v. -/
noncomputable def final (v : V → ℝ) (x : V) : ℝ := ∑ o, v o * w.weight o x

/-- π is a PageRank vector for T with damping 1 − a and restart v. -/
def IsPageRank (T : V → V → ℝ) (a : ℝ) (v π : V → ℝ) : Prop :=
  ∀ x, π x = a * v x + (1 - a) * ∑ i, π i * T i x

/-- The equation for the weight by the last step. -/
lemma weight_last {a : ℝ} (ha : ∀ i, w.k i = a) (o x : V) :
    w.weight o x = (if o = x then a else 0) + (1 - a) * ∑ i, w.weight o i * w.T i x := by
  have hs : ∀ t, w.stopAt (t + 1) o x = (1 - a) * ∑ i, w.stopAt t o i * w.T i x := fun t => by
    simp only [stopAt, pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, M, ha]
    exact sum_congr rfl fun i _ => by ring
  unfold weight
  rw [(w.stop_summable o x).tsum_eq_zero_add]
  congr 1
  · simp [stopAt, Matrix.one_apply, ha]
  · simp only [hs]
    rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ => (w.stop_summable o i).mul_right _]
    congr 1
    exact sum_congr rfl fun i _ => tsum_mul_right

/-- **Proposition 6.** If every holder serves with the same probability a, the
    distribution of the final holder is the PageRank vector. -/
theorem prop6 {a : ℝ} (ha : ∀ i, w.k i = a) (v : V → ℝ) : IsPageRank w.T a v (w.final v) := by
  intro x
  unfold final
  rw [Finset.sum_congr rfl fun o _ => by rw [w.weight_last ha o x]]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun o _ => by ring

omit [DecidableEq V] in
/-- The PageRank vector is unique. -/
theorem pageRank_unique {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) {T : V → V → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hs : ∀ i, ∑ j, T i j = 1) {v π π' : V → ℝ}
    (hπ : IsPageRank T a v π) (hπ' : IsPageRank T a v π') : π = π' := by
  have e : ∀ x, π x - π' x = (1 - a) * ∑ i, (π i - π' i) * T i x := fun x => by
    rw [hπ x, hπ' x]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hb : ∑ x, |π x - π' x| ≤ (1 - a) * ∑ x, |π x - π' x| := by
    calc ∑ x, |π x - π' x| ≤ ∑ x, (1 - a) * ∑ i, |π i - π' i| * T i x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [e x, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => ?_)) (by linarith)
          rw [abs_mul, abs_of_nonneg (hT i x)]
      _ = (1 - a) * ∑ x, |π x - π' x| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [← Finset.mul_sum, hs, mul_one]
  have hnn : 0 ≤ ∑ x, |π x - π' x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hz : ∑ x, |π x - π' x| = 0 := by nlinarith
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg _).mp hz x (mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp this)

end Walk

/-! ### Drift of the body under passing -/

section Drift

variable {X : Type*} [Fintype X]

/-- A change `d` of a lottery (adding up to zero) changes the expectation of a utility with
values between `m` and `M` by at most half the range times the sum of the absolute changes,
that is by the range times the total variation distance. -/
theorem shift_le (d f : X → ℝ) (m M : ℝ) (hd : ∑ x, d x = 0) (hf : ∀ x, m ≤ f x ∧ f x ≤ M) :
    |∑ x, d x * f x| ≤ (M - m) / 2 * ∑ x, |d x| := by
  have h1 : ∑ x, d x * f x = ∑ x, d x * (f x - (M + m) / 2) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd]; ring
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith [(hf x).1, (hf x).2]

/-- If the final holders are distributed as `a` times the first holders plus `1 − a` times
some other lottery, as when every holder serves with probability `a`, they differ from the
first holders by at most `1 − a` in total variation. -/
theorem drift_le {a : ℝ} (ha : a ≤ 1) (π u q : X → ℝ) (h : ∀ x, π x = a * u x + (1 - a) * q x)
    (hu : ∀ x, 0 ≤ u x) (hq : ∀ x, 0 ≤ q x) (su : ∑ x, u x = 1) (sq : ∑ x, q x = 1) :
    ∑ x, |π x - u x| ≤ 2 * (1 - a) := by
  have h1 : ∀ x, |π x - u x| ≤ (1 - a) * (q x + u x) := fun x => by
    have : π x - u x = (1 - a) * (q x - u x) := by rw [h x]; ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - a)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [abs_le]; constructor <;> linarith [hu x, hq x]
  calc ∑ x, |π x - u x| ≤ ∑ x, (1 - a) * (q x + u x) := Finset.sum_le_sum fun x _ => h1 x
    _ = 2 * (1 - a) := by rw [← Finset.mul_sum, Finset.sum_add_distrib, su, sq]; ring

/-- **The drift is bounded by how often seats are passed.** Let J be the joint law of the first and the final
holder of a uniformly drawn seat, or of any seat, and `view` the view of a holder. The views of first
and final holders differ in total variation by at most the probability that the two have different
views, hence by at most the probability that the seat is passed at all. -/
theorem drift_le_passed {H B : Type*} [Fintype H] [DecidableEq H] [Fintype B] [DecidableEq B]
    (view : H → B) {J : H → H → ℝ} (hJ : ∀ i j, 0 ≤ J i j) :
    (∑ b, |∑ i, ∑ j, J i j * (if view j = b then 1 else 0)
        - ∑ i, ∑ j, J i j * (if view i = b then 1 else 0)|) / 2
      ≤ ∑ i, ∑ j, J i j * (if view i = view j then 0 else 1) ∧
    ∑ i, ∑ j, J i j * (if view i = view j then 0 else 1)
      ≤ ∑ i, ∑ j, J i j * (if i = j then 0 else 1) := by
  constructor
  · rw [div_le_iff₀ two_pos]
    have h1 : ∀ b, |∑ i, ∑ j, J i j * (if view j = b then 1 else 0)
        - ∑ i, ∑ j, J i j * (if view i = b then 1 else 0)| ≤
        ∑ i, ∑ j, J i j * |(if view j = b then (1 : ℝ) else 0) - if view i = b then 1 else 0| := by
      intro b
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hJ i j)]
    refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hJ i j)
    by_cases h : view i = view j
    · simp [h]
    · rw [ite_eq_right h, one_mul]
      calc ∑ b, |(if view j = b then (1 : ℝ) else 0) - if view i = b then 1 else 0|
          ≤ ∑ b, ((if view j = b then (1 : ℝ) else 0) + if view i = b then 1 else 0) :=
            Finset.sum_le_sum fun b _ => by split_ifs <;> norm_num
        _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (hJ i j)
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h]; split_ifs <;> norm_num

end Drift

/-- The bound of `shift_le` is attained, by the utility that is 1 where the second lottery gives more:
    its expectation changes by half the sum of the differences. -/
theorem shift_attained {X : Type*} [Fintype X] {ν ν' : X → ℝ} (h : ∑ x, ν x = ∑ x, ν' x) :
    ∑ x, (ν' x - ν x) * (if ν x < ν' x then 1 else 0) = (∑ x, |ν' x - ν x|) / 2 := by
  have h0 : ∑ x, (ν' x - ν x) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have e : ∀ x, (ν' x - ν x) * (if ν x < ν' x then 1 else 0) =
      (|ν' x - ν x| + (ν' x - ν x)) / 2 := fun x => by
    split_ifs with hx
    · rw [abs_of_pos (sub_pos.2 hx)]; ring
    · rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 hx))]; ring
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_div, Finset.sum_add_distrib, h0, add_zero]

/-- **No drift.** Seats first go to every member with the same chance, every holder serves with the
    probability a, 0 < a < 1, and otherwise passes by the rule P. The final holders are distributed
    as the members exactly when every member is passed, in total, as much as one member passes. -/
theorem no_drift_iff {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) {P : X → X → ℝ} (hP : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1) {π : X → ℝ}
    (hπ : Walk.IsPageRank P a (fun _ => (Fintype.card X : ℝ)⁻¹) π) :
    (∀ x, π x = (Fintype.card X : ℝ)⁻¹) ↔ ∀ x, ∑ i, P i x = 1 := by
  have hn : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  set u := (Fintype.card X : ℝ)⁻¹
  constructor
  · intro h x
    have e := hπ x
    simp only [h, ← Finset.mul_sum] at e
    have h2 : (1 - a) * u * (∑ i, P i x - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (mul_pos (by linarith) hn).ne'
    · linarith
  · intro h
    have hu : Walk.IsPageRank P a (fun _ => u) fun _ => u := fun x => by
      rw [← Finset.mul_sum, h x]; ring
    exact fun x => congrFun (Walk.pageRank_unique h0 h1.le hP hs hπ hu) x

end PassedWeight
