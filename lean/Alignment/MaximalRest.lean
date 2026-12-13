/-
  *Where Strategic Reports Can Rest* (`notes/alignment/where-strategy-rests.md`), Section 5:
  Proposition 8 and Theorem 9, for three candidates, an odd number of voters and the maximal
  lottery of the reports.

  Setting as in `ReportsRest.lean`: reports are strict rankings (`Rk (Fin 3)`), and the margins
  of the reports are `marg R a b`, the number ranking a above b minus the number ranking b above
  a. The rule is any `F` that gives a maximal lottery of the margins in the sense of
  `ClonesMaximal.IsMaxL`; with an odd number of voters it is unique (`MaximalLotteries.prop7c`),
  so `F` is the maximal lottery.

  * `condCons`: the maximal lottery is Condorcet-consistent.
  * A cycle in one of the two orientations o = ±1 of the candidates 0, 1, 2. The weight of y is
    w(y) = o · marg(y + 1, y + 2), the margin between the other two taken along the cycle
    (`wt`); a report adds to it or takes from it (`contrib`, ±1), and the weight is the sum of
    the voters' contributions (`wt_eq`). The six rankings give exactly the six sign vectors that
    are not constant (`contrib_nonconst`, `exists_report`).
  * `cycle_of_noCW`: without a Condorcet winner of the reports, all three weights are positive in
    one orientation; `F_cycle`: then the maximal lottery gives each candidate its weight divided
    by the sum (the statement the note cites from *Consistency as an Extension Problem*, here
    proved from the definition).
  * `lower`: **the step of the proof**: let all weights be positive, w(x) ≥ 3, and let voter i's
    report add to w(x). If the voter prefers the maximal lottery p to x, the voter has a report
    whose outcome the voter strictly prefers: with the sign at x reversed when that is a ranking,
    which lowers w(x) by 2, otherwise the report that adds to the voter's favourite alone, which
    moves 2 from w(x) to the favourite.
  * `prop8`: **Proposition 8**: if the voter ranks x last, the voter has such a report, the same
    for every utility with the order of the voter's.
  * `theorem9`: **Theorem 9**: if no voter is indifferent between a candidate and the outcome,
    a profile at rest against single voters and against majorities elects the sincere Condorcet
    winner for certain or gives the uniform lottery.

  The proof follows the note's, with one simplification: the note splits the voters who add to
  w(x) into those ranking x last (Proposition 8) and those ranking it in the middle who prefer p
  to x. Both are covered by the one condition that the voter prefers p to x, since a voter
  ranking x last does so. The indifference hypothesis is used only at the outcome of the
  profile, between it and each candidate.

  Proposition 6 is in `RankingsDecide.lean`. Not here: that the uniform lottery rests whenever it is majority-stable, which
  the note leaves open.
-/

module

public import Alignment.ReportsRest
public import Symmetry.MaximalLotteries

@[expose] public section

open Finset ReportsRest ClonesMaximal

namespace MaximalRest

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Margins and the maximal lottery -/

/-- The margin of a over b in the reports. -/
def marg (R : V → Rk (Fin 3)) (a b : Fin 3) : ℤ := (count R a b : ℤ) - count R b a

/-- The margins as a real matrix. -/
noncomputable def G (R : V → Rk (Fin 3)) (a b : Fin 3) : ℝ := (marg R a b : ℝ)

omit [DecidableEq V] in
lemma marg_skew (R : V → Rk (Fin 3)) (a b : Fin 3) : marg R a b = -marg R b a := by
  unfold marg; ring

lemma marg_eq (R : V → Rk (Fin 3)) {a b : Fin 3} (h : a ≠ b) :
    marg R a b = 2 * (count R a b : ℤ) - Fintype.card V := by
  have := count_add R h
  unfold marg
  omega

lemma marg_odd (hodd : Odd (Fintype.card V)) (R : V → Rk (Fin 3)) {a b : Fin 3} (h : a ≠ b) :
    Odd (marg R a b) := by
  rw [marg_eq R h]
  obtain ⟨k, hk⟩ := hodd
  exact ⟨count R a b - k - 1, by rw [hk]; push_cast; ring⟩

lemma cw_iff (R : V → Rk (Fin 3)) (x : Fin 3) : CW R x ↔ ∀ y, y ≠ x → 0 < marg R x y := by
  unfold CW
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  rw [marg_eq R (Ne.symm hy)]
  omega

/-- A maximal lottery of the reports is unique. -/
lemma maxL_unique (hodd : Odd (Fintype.card V)) (R : V → Rk (Fin 3)) {p q : Fin 3 → ℝ}
    (hp : IsMaxL (G R) p) (hq : IsMaxL (G R) q) : p = q :=
  MaximalLotteries.prop7c (G := marg R) (marg_skew R) (fun _ _ h => marg_odd hodd R h) hp hq

variable {F : (V → Rk (Fin 3)) → Fin 3 → ℝ}

/-- The maximal lottery is Condorcet-consistent. -/
theorem condCons (hodd : Odd (Fintype.card V)) (hF : ∀ R, IsMaxL (G R) (F R)) :
    CondCons sure F := by
  intro R x hx
  refine maxL_unique hodd R (hF R) ⟨fun a => by unfold sure; split_ifs <;> norm_num,
    by simp [sure], fun b => ?_⟩
  simp only [sure, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, G]
  by_cases hb : b = x
  · subst hb; simp [marg]
  · exact_mod_cast ((cw_iff R x).mp hx b hb).le

/-! ### Cycles and their weights -/

/-- The contribution of a report to the weight of y in orientation o: whether it ranks y + 1
above y + 2, signed by o. -/
def contrib (o : ℤ) (r : Rk (Fin 3)) (y : Fin 3) : ℤ :=
  o * (if r.1 (y + 1) < r.1 (y + 2) then 1 else -1)

/-- The weight of y in orientation o: the margin between the other two along the cycle. -/
def wt (o : ℤ) (R : V → Rk (Fin 3)) (y : Fin 3) : ℤ := o * marg R (y + 1) (y + 2)

lemma ne12 (y : Fin 3) : y + 1 ≠ y + 2 := by fin_cases y <;> decide

omit [DecidableEq V] in
lemma sum_sign (R : V → Rk (Fin 3)) {a b : Fin 3} (h : a ≠ b) :
    ∑ i, (if (R i).1 a < (R i).1 b then (1 : ℤ) else -1) = marg R a b := by
  have hsplit : ∀ i, (if (R i).1 a < (R i).1 b then (1 : ℤ) else -1) =
      (if (R i).1 a < (R i).1 b then 1 else 0) - (if (R i).1 b < (R i).1 a then 1 else 0) := by
    intro i
    by_cases h1 : (R i).1 a < (R i).1 b
    · simp [h1, not_lt.mpr h1.le]
    · have h2 : (R i).1 b < (R i).1 a := lt_of_le_of_ne (not_lt.mp h1)
        (fun e => h ((R i).2 e.symm))
      simp [h1, h2]
  simp only [hsplit, sum_sub_distrib, marg, count]
  simp [sum_boole]

omit [DecidableEq V] in
/-- The weight is the sum of the voters' contributions. -/
lemma wt_eq (o : ℤ) (R : V → Rk (Fin 3)) (y : Fin 3) : wt o R y = ∑ i, contrib o (R i) y := by
  unfold wt contrib
  rw [← mul_sum, sum_sign R (ne12 y)]

lemma contrib_pm {o : ℤ} (ho : o = 1 ∨ o = -1) (r : Rk (Fin 3)) (y : Fin 3) :
    contrib o r y = 1 ∨ contrib o r y = -1 := by
  unfold contrib
  rcases ho with rfl | rfl <;> split_ifs <;> simp

/-- A report gives no constant sign vector: the three comparisons would form a cycle. -/
lemma contrib_nonconst {o : ℤ} (ho : o = 1 ∨ o = -1) (r : Rk (Fin 3)) (s : ℤ) :
    ¬ ∀ y, contrib o r y = s := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have i01 : r.1 0 ≠ r.1 1 := fun e => absurd (r.2 e) (by decide)
  have i02 : r.1 0 ≠ r.1 2 := fun e => absurd (r.2 e) (by decide)
  have i12 : r.1 1 ≠ r.1 2 := fun e => absurd (r.2 e) (by decide)
  simp only [contrib, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
  rcases ho with rfl | rfl <;> split_ifs at h0 h1 h2 <;> omega

/-- The six rankings, as positions. -/
def six : List (Fin 3 → ℕ) := [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

lemma six_spec : ∀ t : Fin 3 → Bool, (∃ a b, t a ≠ t b) →
    ∃ p ∈ six, Function.Injective p ∧ ∀ y, (p (y + 1) < p (y + 2) ↔ t y = true) := by
  decide

/-- Every sign vector that is not constant is the contribution of some report. -/
lemma exists_report {o : ℤ} (ho : o = 1 ∨ o = -1) (s : Fin 3 → ℤ)
    (hs : ∀ y, s y = 1 ∨ s y = -1) (hnc : ∃ a b, s a ≠ s b) :
    ∃ r : Rk (Fin 3), ∀ y, contrib o r y = s y := by
  let t : Fin 3 → Bool := fun y => decide (o * s y = 1)
  have hnt : ∃ a b, t a ≠ t b := by
    obtain ⟨a, b, hab⟩ := hnc
    refine ⟨a, b, fun h => hab ?_⟩
    simp only [t, decide_eq_decide] at h
    rcases ho with rfl | rfl <;> rcases hs a with ha | ha <;> rcases hs b with hb | hb <;>
      simp_all
  obtain ⟨p, -, hinj, hp⟩ := six_spec t hnt
  refine ⟨⟨p, hinj⟩, fun y => ?_⟩
  simp only [contrib]
  have := hp y
  by_cases hy : p (y + 1) < p (y + 2)
  · have ht := this.mp hy
    simp only [t, decide_eq_true_eq] at ht
    simp only [hy, ↓reduceIte]
    rcases ho with rfl | rfl <;> rcases hs y with h | h <;> simp_all
  · have ht : ¬ t y = true := fun h => hy (this.mpr h)
    simp only [t, decide_eq_true_eq] at ht
    simp only [hy, ↓reduceIte]
    rcases ho with rfl | rfl <;> rcases hs y with h | h <;> simp_all

/-- Without a Condorcet winner of the reports, the weights are all positive in one
orientation. -/
theorem cycle_of_noCW (hodd : Odd (Fintype.card V)) (R : V → Rk (Fin 3))
    (h : ∀ x, ¬ CW R x) : ∃ o : ℤ, (o = 1 ∨ o = -1) ∧ ∀ y, 0 < wt o R y := by
  have o01 := marg_odd hodd R (show (0 : Fin 3) ≠ 1 by decide)
  have o12 := marg_odd hodd R (show (1 : Fin 3) ≠ 2 by decide)
  have o20 := marg_odd hodd R (show (2 : Fin 3) ≠ 0 by decide)
  have s01 := marg_skew R 0 1
  have s12 := marg_skew R 1 2
  have s20 := marg_skew R 2 0
  have n01 : marg R 0 1 ≠ 0 := fun e => by rw [e] at o01; exact absurd o01 (by decide)
  have n12 : marg R 1 2 ≠ 0 := fun e => by rw [e] at o12; exact absurd o12 (by decide)
  have n20 : marg R 2 0 ≠ 0 := fun e => by rw [e] at o20; exact absurd o20 (by decide)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [cw_iff] at h0 h1 h2
  have hw : ∀ o y, wt o R y = o * marg R (y + 1) (y + 2) := fun _ _ => rfl
  rcases lt_or_gt_of_ne n01 with a | a <;> rcases lt_or_gt_of_ne n12 with b | b <;>
    rcases lt_or_gt_of_ne n20 with c | c
  · refine ⟨-1, Or.inr rfl, fun y => ?_⟩
    fin_cases y <;> simp [wt] <;> [exact b; exact c; exact a]
  · exact absurd (fun y hy => by fin_cases y <;> simp_all) h2
  · exact absurd (fun y hy => by fin_cases y <;> simp_all) h1
  · exact absurd (fun y hy => by fin_cases y <;> simp_all) h1
  · exact absurd (fun y hy => by fin_cases y <;> simp_all) h0
  · exact absurd (fun y hy => by fin_cases y <;> simp_all) h2
  · exact absurd (fun y hy => by fin_cases y <;> simp_all) h0
  · refine ⟨1, Or.inl rfl, fun y => ?_⟩
    fin_cases y <;> simp [wt] <;> [exact b; exact c; exact a]

/-- The lottery of positive weights. -/
noncomputable def wlot (w : Fin 3 → ℤ) (y : Fin 3) : ℝ := (w y : ℝ) / ∑ z, (w z : ℝ)

/-- **The maximal lottery of a cycle** gives each candidate its weight over the sum. -/
theorem F_cycle (hodd : Odd (Fintype.card V)) (hF : ∀ R, IsMaxL (G R) (F R))
    {o : ℤ} {R : V → Rk (Fin 3)} (hw : ∀ y, 0 < wt o R y) :
    F R = wlot (wt o R) := by
  have hW : 0 < ∑ z, (wt o R z : ℝ) :=
    sum_pos (fun z _ => by exact_mod_cast hw z) univ_nonempty
  refine maxL_unique hodd R (hF R) ⟨fun a => div_nonneg (by exact_mod_cast (hw a).le) hW.le,
    by simp only [wlot, ← sum_div]; exact div_self hW.ne', fun b => le_of_eq ?_⟩
  -- each column of πᵀG vanishes
  have m00 : ∀ a, marg R a a = 0 := fun a => by simp [marg]
  have s := marg_skew R
  simp only [Fin.sum_univ_three, wlot, G, ← add_div, ← mul_div_right_comm] at *
  symm
  rw [div_eq_zero_iff]
  left
  have e1 : wt o R 0 = o * marg R 1 2 := rfl
  have e2 : wt o R 1 = o * marg R 2 0 := rfl
  have e3 : wt o R 2 = o * marg R 0 1 := rfl
  rw [e1, e2, e3]
  have s10 := s 1 0
  have s21 := s 2 1
  have s02 := s 0 2
  fin_cases b <;> push_cast <;> simp only [s10, s21, s02, m00] <;> push_cast <;> ring

/-! ### A voter lowers a weight -/

omit [DecidableEq V] in
lemma wlot_pos {w : Fin 3 → ℤ} (hw : ∀ y, 0 < w y) (y : Fin 3) : 0 < wlot w y :=
  div_pos (by exact_mod_cast hw y) (sum_pos (fun z _ => by exact_mod_cast hw z) univ_nonempty)

omit [DecidableEq V] in
lemma wlot_sum {w : Fin 3 → ℤ} (hw : ∀ y, 0 < w y) : ∑ y, wlot w y = 1 := by
  simp only [wlot, ← sum_div]
  exact div_self (sum_pos (fun z _ => by exact_mod_cast hw z) univ_nonempty).ne'

omit [DecidableEq V] in
lemma eu_wlot (w : Fin 3 → ℤ) (u : Fin 3 → ℝ) :
    eu (wlot w) u = (∑ y, (w y : ℝ) * u y) / ∑ y, (w y : ℝ) := by
  simp only [eu, wlot, div_mul_eq_mul_div, ← sum_div]

/-- The weight after one voter changes the report. -/
lemma wt_update (o : ℤ) (R : V → Rk (Fin 3)) (i : V) (r' : Rk (Fin 3)) (y : Fin 3) :
    wt o (Function.update R i r') y = wt o R y - contrib o (R i) y + contrib o r' y := by
  rw [wt_eq, wt_eq, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  have : ∑ j ∈ univ.erase i, contrib o (Function.update R i r' j) y =
      ∑ j ∈ univ.erase i, contrib o (R j) y :=
    sum_congr rfl (fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)])
  rw [this]
  ring

omit [DecidableEq V] in
/-- A lottery is worth at most the best candidate. -/
lemma eu_le {p : Fin 3 → ℝ} (h0 : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) {u : Fin 3 → ℝ} {x : Fin 3}
    (hx : ∀ y, u y ≤ u x) : eu p u ≤ u x := by
  calc eu p u ≤ ∑ y, p y * u x := sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hx y) (h0 y))
    _ = u x := by rw [← sum_mul, h1, one_mul]

omit [DecidableEq V] in
/-- A lottery with full support is worth more than the worst candidate. -/
lemma lt_eu {p : Fin 3 → ℝ} (h0 : ∀ y, 0 < p y) (h1 : ∑ y, p y = 1) {u : Fin 3 → ℝ} {x : Fin 3}
    (hx : ∀ y, y ≠ x → u x < u y) : u x < eu p u := by
  have key : eu p u - u x = ∑ y, p y * (u y - u x) := by
    simp only [eu, mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  have hpos : 0 < ∑ y, p y * (u y - u x) := by
    obtain ⟨y, hy⟩ : ∃ y, y ≠ x := ⟨x + 1, by fin_cases x <;> decide⟩
    refine sum_pos' (fun z _ => ?_) ⟨y, mem_univ y, mul_pos (h0 y) (by linarith [hx y hy])⟩
    by_cases hz : z = x
    · subst hz; simp
    · exact (mul_pos (h0 z) (by linarith [hx z hz])).le
  linarith

/-- **The step of the proof.** Let all weights be positive, w(x) ≥ 3, and let voter i's report
add to w(x). For a candidate f other than x, there is a report r′ such that every utility for
which the voter prefers the outcome to x and f to x strictly gains by r′. -/
theorem lower (hodd : Odd (Fintype.card V)) (hF : ∀ R, IsMaxL (G R) (F R)) {o : ℤ}
    (ho : o = 1 ∨ o = -1) {R : V → Rk (Fin 3)} (hw : ∀ y, 0 < wt o R y) {x : Fin 3}
    (hx : 3 ≤ wt o R x) {i : V} (hi : contrib o (R i) x = 1) {f : Fin 3} (hfx : f ≠ x) :
    ∃ r' : Rk (Fin 3), ∀ u : Fin 3 → ℝ, u x < eu (F R) u → u x < u f →
      eu (F R) u < eu (F (Function.update R i r')) u := by
  have hp : F R = wlot (wt o R) := F_cycle hodd hF hw
  have hW : (2 : ℝ) < ∑ y, (wt o R y : ℝ) := by
    have h3 : (3 : ℝ) ≤ wt o R x := by exact_mod_cast hx
    have := sum_le_sum_of_subset_of_nonneg (f := fun y => (wt o R y : ℝ))
      (subset_univ {x}) (fun y _ _ => by exact_mod_cast (hw y).le)
    simp only [sum_singleton] at this
    linarith
  set c := contrib o (R i) with hc
  let s : Fin 3 → ℤ := Function.update c x (-1)
  have hs : ∀ y, s y = 1 ∨ s y = -1 := fun y => by
    by_cases hy : y = x
    · subst hy; simp [s]
    · simp only [s, Function.update_of_ne hy]; exact contrib_pm ho _ y
  by_cases hnc : ∃ a b, s a ≠ s b
  · -- reverse the sign at x: the weight of x falls by 2
    obtain ⟨r', hr'⟩ := exists_report ho s hs hnc
    refine ⟨r', fun u hux _ => ?_⟩
    have hw' : ∀ y, wt o (Function.update R i r') y = wt o R y - if y = x then 2 else 0 := by
      intro y
      rw [wt_update, hr']
      by_cases hy : y = x
      · subst hy; simp [s, ← hc, hi]; ring
      · simp [s, hy, ← hc]
    have hpos : ∀ y, 0 < wt o (Function.update R i r') y := fun y => by
      rw [hw']; split_ifs with h
      · subst h; omega
      · simpa using hw y
    rw [F_cycle hodd hF hpos, hp, eu_wlot, eu_wlot]
    rw [hp, eu_wlot] at hux
    have hsum : ∀ g : Fin 3 → ℝ, ∑ y, ((wt o (Function.update R i r') y : ℤ) : ℝ) * g y =
        ∑ y, (wt o R y : ℝ) * g y - 2 * g x := fun g => by
      simp only [hw', Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero, sub_mul,
        ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    have h1 := hsum (fun _ => 1)
    simp only [mul_one] at h1
    rw [hsum u, h1]
    set W := ∑ y, (wt o R y : ℝ)
    set N := ∑ y, (wt o R y : ℝ) * u y
    rw [lt_div_iff₀ (by linarith)] at hux
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · -- the report adds to x alone: move 2 from x to f
    push Not at hnc
    have hcy : ∀ y, y ≠ x → c y = -1 := fun y hy => by
      have := hnc y x
      simp only [s, Function.update_of_ne hy, Function.update_self] at this
      exact this
    let s2 : Fin 3 → ℤ := fun y => if y = f then 1 else -1
    obtain ⟨r', hr'⟩ := exists_report ho s2 (fun y => by simp only [s2]; split_ifs <;> simp)
      ⟨f, x, by simp [s2, Ne.symm hfx]⟩
    refine ⟨r', fun u _ hf => ?_⟩
    have hw' : ∀ y, wt o (Function.update R i r') y =
        wt o R y - (if y = x then 2 else 0) + (if y = f then 2 else 0) := by
      intro y
      rw [wt_update, hr']
      by_cases hy : y = x
      · subst hy; simp [s2, ← hc, hi, Ne.symm hfx]; ring
      · rw [← hc, hcy y hy]
        by_cases hyf : y = f
        · subst hyf; simp [s2, hy]; ring
        · simp [s2, hy, hyf]
    have hpos : ∀ y, 0 < wt o (Function.update R i r') y := fun y => by
      rw [hw']
      have := hw y
      by_cases h1 : y = x
      · subst h1
        have : y ≠ f := fun e => hfx e.symm
        simp only [↓reduceIte, this]
        omega
      · by_cases h2 : y = f
        · subst h2; simp only [h1, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]; omega
    rw [F_cycle hodd hF hpos, hp, eu_wlot, eu_wlot]
    have hsum : ∀ g : Fin 3 → ℝ, ∑ y, ((wt o (Function.update R i r') y : ℤ) : ℝ) * g y =
        ∑ y, (wt o R y : ℝ) * g y - 2 * g x + 2 * g f := fun g => by
      simp only [hw', Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
        add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
        mem_univ, ↓reduceIte]
    have h1 := hsum (fun _ => 1)
    simp only [mul_one, sub_add_cancel] at h1
    rw [hsum u, h1]
    have hWpos : (0 : ℝ) < ∑ y, (wt o R y : ℝ) := by linarith
    exact div_lt_div_of_pos_right (by linarith) hWpos

/-- The favourite of a utility. -/
lemma exists_fav (u : Fin 3 → ℝ) : ∃ f, ∀ y, u y ≤ u f := by
  obtain ⟨f, -, hf⟩ := exists_max_image univ u univ_nonempty
  exact ⟨f, fun y => hf y (mem_univ y)⟩

/-- **Proposition 8**: let the reports form a cycle, let voter i's report add to the weight of x,
w(x) ≥ 3, and let the voter's utility rank x last. Then the voter has a report that is better for
every utility with the same order. -/
theorem prop8 (hodd : Odd (Fintype.card V)) (hF : ∀ R, IsMaxL (G R) (F R)) {o : ℤ}
    (ho : o = 1 ∨ o = -1) {R : V → Rk (Fin 3)} (hw : ∀ y, 0 < wt o R y) {x : Fin 3}
    (hx : 3 ≤ wt o R x) {i : V} (hi : contrib o (R i) x = 1) (u : Fin 3 → ℝ)
    (hlast : ∀ y, y ≠ x → u x < u y) :
    ∃ r' : Rk (Fin 3), ∀ u' : Fin 3 → ℝ, (∀ a b, u a < u b ↔ u' a < u' b) →
      eu (F R) u' < eu (F (Function.update R i r')) u' := by
  obtain ⟨f, hf⟩ := exists_fav u
  have hfx : f ≠ x := by
    intro h
    obtain ⟨y, hy⟩ : ∃ y, y ≠ x := ⟨x + 1, by fin_cases x <;> decide⟩
    have := hlast y hy
    have := hf y
    rw [h] at this
    linarith
  obtain ⟨r', hr'⟩ := lower hodd hF ho hw hx hi hfx
  refine ⟨r', fun u' hu' => hr' u' ?_ ((hu' x f).mp (hlast f hfx))⟩
  rw [F_cycle hodd hF hw]
  exact lt_eu (wlot_pos hw) (wlot_sum hw) (fun y hy => (hu' x y).mp (hlast y hy))

/-! ### Theorem 9 -/

omit [DecidableEq V] in
/-- The weight in terms of the voters who add to it. -/
lemma wt_count {o : ℤ} (ho : o = 1 ∨ o = -1) (R : V → Rk (Fin 3)) (y : Fin 3) :
    wt o R y = 2 * ((univ.filter fun i => contrib o (R i) y = 1).card : ℤ) - Fintype.card V := by
  rw [wt_eq]
  have : ∀ i, contrib o (R i) y = 2 * (if contrib o (R i) y = 1 then 1 else 0) - 1 := fun i => by
    rcases contrib_pm ho (R i) y with h | h <;> simp [h]
  rw [sum_congr rfl (fun i _ => this i), sum_sub_distrib, ← mul_sum]
  simp [sum_boole]

/-- **Theorem 9**: for three candidates and the maximal lottery, if no voter is indifferent
between a candidate and the outcome, a profile of reports at rest against single voters and
against majorities elects the sincere Condorcet winner for certain or gives the uniform
lottery. -/
theorem theorem9 (hodd : Odd (Fintype.card V)) (hF : ∀ R, IsMaxL (G R) (F R))
    (u : V → Fin 3 → ℝ) (hu : ∀ i, Function.Injective (u i)) (R : V → Rk (Fin 3))
    (hind : ∀ i x, eu (F R) (u i) ≠ u i x) (h1 : AtRest (lotBetter u) F 1 R)
    (hmaj : AtRestMaj (lotBetter u) F R) :
    (∃ x, F R = sure x ∧ ∀ y, y ≠ x →
        Fintype.card V < 2 * (univ.filter fun i => u i y < u i x).card) ∨
      F R = fun _ => 1 / 3 := by
  have hC := condCons hodd hF
  have hst := stable_of_maj hC u hmaj
  by_cases hcw : ∃ x, CW R x
  · obtain ⟨x, hx⟩ := hcw
    have hp := hC R x hx
    refine Or.inl ⟨x, hp, fun y hy => ?_⟩
    have h := hst y
    rw [hp] at h
    simp only [above, eu_sure] at h
    have hsplit : (univ.filter fun i => u i x < u i y).card +
        (univ.filter fun i => u i y < u i x).card = Fintype.card V := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext i
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        rcases lt_trichotomy (u i x) (u i y) with h1 | h1 | h1
        · exact Or.inl h1
        · exact absurd ((hu i) h1) (Ne.symm hy)
        · exact Or.inr h1
      · rw [disjoint_filter]; intro i _ h1 h2; linarith
    obtain ⟨k, hk⟩ := hodd
    omega
  · push Not at hcw
    obtain ⟨o, ho, hw⟩ := cycle_of_noCW hodd R hcw
    have hp := F_cycle hodd hF hw
    -- every weight is 1
    have hone : ∀ x, wt o R x = 1 := by
      intro x
      by_contra hne
      have hodd' : Odd (wt o R x) := by
        unfold wt
        rcases ho with rfl | rfl
        · simpa using marg_odd hodd R (ne12 x)
        · simpa using (marg_odd hodd R (ne12 x)).neg
      have h3 : 3 ≤ wt o R x := by
        obtain ⟨k, hk⟩ := hodd'
        have := hw x
        omega
      -- the voters who add to w(x) all prefer x to the outcome
      have hS : Fintype.card V < 2 * (univ.filter fun i => contrib o (R i) x = 1).card := by
        have := wt_count ho R x
        omega
      refine hst x (lt_of_lt_of_le hS (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_)))
      have hi : contrib o (R i) x = 1 := (mem_filter.mp hi).2
      simp only [above, mem_filter, mem_univ, true_and]
      by_contra hle
      have hlt : u i x < eu (F R) (u i) :=
        lt_of_le_of_ne (not_lt.mp hle) (fun e => hind i x e.symm)
      obtain ⟨f, hf⟩ := exists_fav (u i)
      have hfx : f ≠ x := by
        intro h
        rw [h] at hf
        have := eu_le (fun y => (wlot_pos hw y).le) (wlot_sum hw) hf
        rw [← hp] at this
        linarith
      have huf : u i x < u i f :=
        lt_of_le_of_ne (hf x) (fun e => hfx ((hu i) e).symm)
      obtain ⟨r', hr'⟩ := lower hodd hF ho hw h3 hi hfx
      refine h1 {i} (singleton_nonempty i) (by simp) (Function.update R i r')
        (fun j hj => Function.update_of_ne (by simpa using hj) _ _) (fun j hj => ?_)
      rw [mem_singleton] at hj
      subst hj
      exact hr' (u j) hlt huf
    right
    rw [hp]
    funext y
    simp [wlot, hone]

end MaximalRest
