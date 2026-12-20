/-
  Proposition 6 of the working note *Where Strategic Reports Can Rest*
  (`notes/alignment/where-strategy-rests.md`, Section 6): what the rankings decide about
  majority stability, in the setting of `ReportsRest.lean`, for any finite set of candidates.

  Utilities `u` agree with the sincere rankings `R` when each voter's utility orders the
  candidates exactly as the voter's ranking (`Agrees`). A lottery `p` has support S
  (`supp p`). A voter ranks x *above the rest of S* when S has a member other than x and x is
  ranked above every such member (`AboveRest`).

  * `pref_of_aboveRest`: a voter who ranks x above the rest of S prefers x to p for every
    utility that agrees with the ranking.
  * `util`: a utility of a voter, near 1 down to a threshold candidate and near 0 below it; it
    agrees with the ranking (`util_agrees`).
  * `prop6_2`: **part 2**: p is majority-stable for some agreeing utilities exactly when no
    candidate is ranked above the rest of S by more than half of the voters. The utilities are
    `util` with each voter's best candidate in S as threshold, and every candidate below it is
    valued at less than half the chance of that best one under p (`prop6_2_low`).
  * `prop6_1`: **part 1**: with an odd number of voters, p is majority-stable for all agreeing
    utilities exactly when p is the sure election of the sincere Condorcet winner.
  * `prop6_3`: **part 3**: the support of a maximal lottery of the sincere margins satisfies the
    condition of part 2.

  Remark. The condition of part 2 needs S to have a member other than x, which the note leaves
  implicit: for S = {x} no voter prefers x to the sure election of x. The proof of part 1 uses
  two members x, y of S directly: under utilities with threshold x, every voter who ranks x above
  y prefers x to p, so at most half of the voters do, and likewise for y; with an odd number of
  voters the two halves cannot cover everyone.
-/

module

public import Alignment.ReportsRest
public import Symmetry.ClonesMaximal

@[expose] public section

open Finset ReportsRest

namespace RankingsDecide

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Utilities that order the candidates exactly as the rankings do. -/
def Agrees (R : V → Rk A) (u : V → A → ℝ) : Prop :=
  ∀ i x y, u i x < u i y ↔ (R i).1 y < (R i).1 x

/-- A lottery. -/
def Lottery (p : A → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The support of p. -/
noncomputable def supp (p : A → ℝ) : Finset A := by
  classical
  exact univ.filter fun x => 0 < p x

omit [DecidableEq A] in
lemma mem_supp {p : A → ℝ} {x : A} : x ∈ supp p ↔ 0 < p x := by
  classical
  simp [supp]

/-- x is ranked above every other member of S, and S has another member. -/
def AboveRest (r : Rk A) (S : Finset A) (x : A) : Prop :=
  (∃ y ∈ S, y ≠ x) ∧ ∀ y ∈ S, y ≠ x → r.1 x < r.1 y

/-- The voters who rank x above the rest of S. -/
noncomputable def votersAbove (R : V → Rk A) (S : Finset A) (x : A) : Finset V := by
  classical
  exact univ.filter fun i => AboveRest (R i) S x

omit [DecidableEq V] [DecidableEq A] in
lemma lottery_supp_nonempty {p : A → ℝ} (hp : Lottery p) : ∃ y, y ∈ supp p := by
  by_contra h
  push Not at h
  have : ∑ x, p x = 0 := sum_eq_zero (fun x _ => by
    have := h x
    rw [mem_supp] at this
    linarith [hp.1 x])
  linarith [hp.2]

/-! ### Preferences that every agreeing utility shares -/

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
/-- A voter who ranks x above the rest of the support prefers x to p, whatever the utility. -/
lemma pref_of_aboveRest {R : V → Rk A} {u : V → A → ℝ} (hu : Agrees R u) {p : A → ℝ}
    (hp : Lottery p) {i : V} {x : A} (h : AboveRest (R i) (supp p) x) : eu p (u i) < u i x := by
  have key : u i x - eu p (u i) = ∑ y, p y * (u i x - u i y) := by
    simp only [eu, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul]
  have hpos : 0 < ∑ y, p y * (u i x - u i y) := by
    obtain ⟨y0, hy0, hy0x⟩ := h.1
    refine sum_pos' (fun y _ => ?_) ⟨y0, mem_univ _, ?_⟩
    · by_cases hy : y ∈ supp p
      · by_cases hyx : y = x
        · simp [hyx]
        · have := (hu i y x).mpr (h.2 y hy hyx)
          exact mul_nonneg (hp.1 y) (by linarith)
      · have : p y = 0 := le_antisymm (not_lt.mp (fun h' => hy (mem_supp.mpr h'))) (hp.1 y)
        simp [this]
    · have := (hu i y0 x).mpr (h.2 y0 hy0 hy0x)
      exact mul_pos (mem_supp.mp hy0) (by linarith)
  linarith

/-! ### Utilities with a threshold -/

/-- A utility for the ranking r: 1 − η·k/(k+1) for candidates at position k at or above the
threshold c, and η'/(k+2) below it. -/
noncomputable def util (r : Rk A) (c : A) (η η' : ℝ) (y : A) : ℝ :=
  if r.1 y ≤ r.1 c then 1 - η * ((r.1 y : ℝ) / (r.1 y + 1)) else η' / (r.1 y + 2)

omit [Fintype A] [DecidableEq A] in
lemma frac_lt {k m : ℕ} (h : k < m) : (k : ℝ) / (k + 1) < m / (m + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [div_lt_div_iff₀ hk hm]
  have : (k : ℝ) < m := by exact_mod_cast h
  nlinarith

omit [Fintype A] [DecidableEq A] in
lemma frac_le_one (k : ℕ) : (k : ℝ) / (k + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith

omit [Fintype A] [DecidableEq A] in
lemma util_le_one (r : Rk A) (c : A) {η η' : ℝ} (hη : 0 < η) (hη' : η' ≤ 1) (y : A) :
    util r c η η' y ≤ 1 := by
  unfold util
  split_ifs
  · have : 0 ≤ (r.1 y : ℝ) / (r.1 y + 1) := by positivity
    nlinarith
  · rw [div_le_one (by positivity)]
    linarith

omit [Fintype A] [DecidableEq A] in
lemma util_upper (r : Rk A) (c : A) {η η' : ℝ} (hη : 0 < η) {y : A} (h : r.1 y ≤ r.1 c) :
    1 - η ≤ util r c η η' y := by
  unfold util
  simp only [h, ↓reduceIte]
  nlinarith [frac_le_one (r.1 y)]

omit [Fintype A] [DecidableEq A] in
lemma util_lower (r : Rk A) (c : A) {η η' : ℝ} (hη' : 0 < η') {y : A} (h : r.1 c < r.1 y) :
    0 < util r c η η' y ∧ util r c η η' y ≤ η' / (r.1 y + 2) := by
  unfold util
  simp only [not_le.mpr h, ↓reduceIte]
  exact ⟨by positivity, le_rfl⟩

omit [Fintype A] [DecidableEq A] in
lemma util_anti (r : Rk A) (c : A) {η η' : ℝ} (hη : 0 < η) (hη2 : η ≤ 1/2) (hη' : 0 < η')
    (hη'1 : η' ≤ 1) {y z : A} (h : r.1 y < r.1 z) : util r c η η' z < util r c η η' y := by
  unfold util
  split_ifs with hz hy hy
  · have := frac_lt h
    nlinarith
  · omega
  · have h1 : η' / (r.1 z + 2) ≤ η' / 2 :=
      div_le_div_of_nonneg_left hη'.le (by norm_num) (by linarith [(Nat.cast_nonneg (r.1 z) : (0:ℝ) ≤ _)])
    have h2 := frac_le_one (r.1 y)
    have h3 : (r.1 y : ℝ) / (r.1 y + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  · have hy0 : (0 : ℝ) < r.1 y + 2 := by positivity
    rw [div_lt_div_iff_of_pos_left hη' (by positivity) hy0]
    have : (r.1 y : ℝ) < r.1 z := by exact_mod_cast h
    linarith

omit [Fintype A] [DecidableEq A] in
lemma util_iff (r : Rk A) (c : A) {η η' : ℝ} (hη : 0 < η) (hη2 : η ≤ 1/2) (hη' : 0 < η')
    (hη'1 : η' ≤ 1) (y z : A) : util r c η η' y < util r c η η' z ↔ r.1 z < r.1 y := by
  constructor
  · intro h
    rcases lt_trichotomy (r.1 z) (r.1 y) with h1 | h1 | h1
    · exact h1
    · rw [r.2 h1] at h; exact absurd h (lt_irrefl _)
    · exact absurd h (not_lt.mpr (util_anti r c hη hη2 hη' hη'1 h1).le)
  · exact util_anti r c hη hη2 hη' hη'1

/-! ### Part 2 -/

omit [DecidableEq V] in
/-- **Proposition 6, part 2, the utilities**: if no candidate is ranked above the rest of the support by
more than half of the voters, utilities that agree with the rankings and make p majority-stable can be
taken so that each voter values every candidate below their best one in the support at less than the
chance, under p, of that best one. -/
theorem prop6_2_low (R : V → Rk A) {p : A → ℝ} (hp : Lottery p)
    (hno : ∀ x, ¬ Fintype.card V < 2 * (votersAbove R (supp p) x).card) :
    ∃ u, Agrees R u ∧ Stable u p ∧ ∀ i, ∃ b ∈ supp p, (∀ y ∈ supp p, (R i).1 b ≤ (R i).1 y) ∧
      ∀ x, (R i).1 b < (R i).1 x → u i x < p b := by
  classical
  -- each voter's best candidate in the support
  have hne : (supp p).Nonempty := by
    obtain ⟨y, hy⟩ := lottery_supp_nonempty hp
    exact ⟨y, hy⟩
  have hb : ∀ i, ∃ b ∈ supp p, ∀ y ∈ supp p, (R i).1 b ≤ (R i).1 y := fun i =>
    (supp p).exists_min_image (R i).1 hne
  choose b hbS hbmin using hb
  let u : V → A → ℝ := fun i => util (R i) (b i) (1/2) (p (b i))
  have hpb : ∀ i, 0 < p (b i) := fun i => mem_supp.mp (hbS i)
  have hpb1 : ∀ i, p (b i) ≤ 1 := fun i => by
    have := single_le_sum (fun y _ => hp.1 y) (mem_univ (b i))
    rw [hp.2] at this
    exact this
  have hu : Agrees R u := fun i x y =>
    util_iff (R i) (b i) (by norm_num) le_rfl (hpb i) (hpb1 i) x y
  have hlow : ∀ i, ∃ b ∈ supp p, (∀ y ∈ supp p, (R i).1 b ≤ (R i).1 y) ∧
      ∀ x, (R i).1 b < (R i).1 x → u i x < p b := fun i => by
    refine ⟨b i, hbS i, hbmin i, fun x hx => ?_⟩
    refine lt_of_le_of_lt (util_lower (R i) (b i) (η := 1/2) (hpb i) hx).2 ?_
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (R i).1 x := Nat.cast_nonneg _
    nlinarith [hpb i]
  refine ⟨u, hu, fun x hx => hno x (lt_of_lt_of_le hx
    (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_))), hlow⟩
  simp only [above, mem_filter, mem_univ, true_and] at hi
  simp only [votersAbove, mem_filter, mem_univ, true_and]
  -- the voter prefers x to p only if x is at or above the best member of the support
  have hxb : (R i).1 x ≤ (R i).1 (b i) := by
    by_contra hlt
    push Not at hlt
    have hu0 : ∀ y, 0 ≤ u i y := fun y => by
      by_cases hy : (R i).1 y ≤ (R i).1 (b i)
      · have := util_upper (R i) (b i) (η' := p (b i)) (by norm_num : (0:ℝ) < 1/2) hy
        show 0 ≤ util _ _ _ _ _
        linarith
      · exact (util_lower (R i) (b i) (η := 1/2) (hpb i) (not_le.mp hy)).1.le
    have hge : p (b i) * u i (b i) ≤ eu p (u i) :=
      single_le_sum (f := fun y => p y * u i y) (fun y _ => mul_nonneg (hp.1 y) (hu0 y))
        (mem_univ (b i))
    have hub : 1/2 ≤ u i (b i) := by
      have := util_upper (R i) (b i) (η' := p (b i)) (by norm_num : (0:ℝ) < 1/2) le_rfl
      show 1/2 ≤ util _ _ _ _ _
      linarith
    have hux := (util_lower (R i) (b i) (η := 1/2) (hpb i) hlt).2
    have h3 : p (b i) / ((R i).1 x + 2) ≤ p (b i) / 3 := by
      apply div_le_div_of_nonneg_left (hpb i).le (by norm_num)
      have : (1 : ℝ) ≤ (R i).1 x := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
      linarith
    have := hpb i
    have : u i x ≤ p (b i) / 3 := le_trans hux h3
    nlinarith
  refine ⟨?_, fun y hy hyx => ?_⟩
  · -- the support is not x alone, since otherwise p is the sure election of x
    by_contra hall
    push Not at hall
    have hpx : ∀ y, y ≠ x → p y = 0 := fun y hyx => by
      by_contra h
      exact hyx (hall y (mem_supp.mpr (lt_of_le_of_ne (hp.1 y) (Ne.symm h))))
    have hpx1 : p x = 1 := by
      rw [← hp.2, sum_eq_single x (fun y _ hy => hpx y hy) (by simp)]
    have : eu p (u i) = u i x := by
      unfold eu
      rw [sum_eq_single x (fun y _ hy => by rw [hpx y hy, zero_mul]) (by simp), hpx1, one_mul]
    linarith
  · have := hbmin i y hy
    rcases lt_or_eq_of_le (le_trans hxb this) with h | h
    · exact h
    · exact absurd ((R i).2 h).symm hyx

omit [DecidableEq V] in
/-- **Proposition 6, part 2**: p is majority-stable for some utilities that agree with the
rankings exactly when no candidate x is ranked above the rest of the support by more than half
of the voters. -/
theorem prop6_2 (R : V → Rk A) {p : A → ℝ} (hp : Lottery p) :
    (∃ u, Agrees R u ∧ Stable u p) ↔
      ∀ x, ¬ Fintype.card V < 2 * (votersAbove R (supp p) x).card := by
  classical
  constructor
  · rintro ⟨u, hu, hst⟩ x hx
    apply hst x
    refine lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_))
    simp only [votersAbove, mem_filter, mem_univ, true_and] at hi
    simp only [above, mem_filter, mem_univ, true_and]
    exact pref_of_aboveRest hu hp hi
  · intro hno
    obtain ⟨u, hu, hst, -⟩ := prop6_2_low R hp hno
    exact ⟨u, hu, hst⟩

/-! ### Part 1 -/

/-- **Proposition 6, part 1**: with an odd number of voters, p is majority-stable for all
utilities that agree with the rankings exactly when p is the sure election of the sincere
Condorcet winner. -/
theorem prop6_1 (hodd : Odd (Fintype.card V)) (R : V → Rk A) {p : A → ℝ} (hp : Lottery p) :
    (∀ u, Agrees R u → Stable u p) ↔ ∃ w, CW R w ∧ p = sure w := by
  classical
  constructor
  · intro hall
    -- the support is a single candidate
    have hsingle : ∀ x ∈ supp p, ∀ y ∈ supp p, x = y := by
      intro x hx y hy
      by_contra hxy
      -- utilities with threshold x: the voters ranking x above y prefer x
      have half : ∀ x y, x ∈ supp p → y ∈ supp p → x ≠ y →
          2 * count R x y ≤ Fintype.card V := by
        intro x y hx hy hxy
        have hpy := mem_supp.mp hy
        have hpy1 : p y ≤ 1 := by
          have := single_le_sum (fun z _ => hp.1 z) (mem_univ y)
          rw [hp.2] at this
          exact this
        let u : V → A → ℝ := fun i => util (R i) x (p y / 3) (1/3)
        have hu : Agrees R u := fun i a b =>
          util_iff (R i) x (by positivity) (by linarith) (by norm_num) (by norm_num) a b
        have hst := hall u hu x
        push Not at hst
        refine le_trans (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_)) hst
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [above, mem_filter, mem_univ, true_and]
        -- the expected utility is at most 1 − (5/6) p(y), the utility of x at least 1 − p(y)/3
        have hbound : ∀ z, p z * u i z ≤ p z * (if z = y then 1/6 else 1) := by
          intro z
          apply mul_le_mul_of_nonneg_left _ (hp.1 z)
          split_ifs with hz
          · subst hz
            have h2 := (util_lower (R i) x (η := p z / 3) (by norm_num : (0:ℝ) < 1/3) hi).2
            refine le_trans h2 ?_
            rw [div_le_iff₀ (by positivity)]
            have : (0 : ℝ) ≤ (R i).1 z := Nat.cast_nonneg _
            linarith
          · exact util_le_one (R i) x (by positivity) (by norm_num) z
        have heu : eu p (u i) ≤ 1 - 5/6 * p y := by
          unfold eu
          refine le_trans (sum_le_sum fun z _ => hbound z) (le_of_eq ?_)
          have : ∀ z, p z * (if z = y then (1:ℝ)/6 else 1) = p z - 5/6 * (if z = y then p z else 0) :=
            fun z => by split_ifs <;> ring
          simp only [this, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte, hp.2]
        have hux := util_upper (R i) x (η' := 1/3) (by positivity : 0 < p y / 3) le_rfl
        show eu p (u i) < util _ _ _ _ _
        linarith
      have h1 := half x y hx hy hxy
      have h2 := half y x hy hx (Ne.symm hxy)
      have := count_add R hxy
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain ⟨w, hw⟩ := lottery_supp_nonempty hp
    have hpw : ∀ y, y ≠ w → p y = 0 := fun y hyw => by
      by_contra h
      exact hyw (hsingle y (mem_supp.mpr (lt_of_le_of_ne (hp.1 y) (Ne.symm h))) w hw)
    have hpeq : p = sure w := by
      funext y
      by_cases hy : y = w
      · subst hy
        simp only [sure, ↓reduceIte]
        rw [← hp.2, sum_eq_single y (fun z _ hz => hpw z hz) (by simp)]
      · simp [sure, hy, hpw y hy]
    refine ⟨w, fun x hxw => ?_, hpeq⟩
    -- with the utilities given by the positions, no majority prefers x to w
    let u : V → A → ℝ := fun i a => -((R i).1 a : ℝ)
    have hu : Agrees R u := fun i a b => by
      simp only [u, neg_lt_neg_iff, Nat.cast_lt]
    have hst := hall u hu x
    have hsub : above u p x = univ.filter fun i => (R i).1 x < (R i).1 w := by
      ext i
      simp only [above, mem_filter, mem_univ, true_and, hpeq, eu_sure, u, neg_lt_neg_iff,
        Nat.cast_lt]
    rw [hsub] at hst
    have h := count_add R hxw
    unfold count at h
    obtain ⟨k, hk⟩ := hodd
    unfold count
    omega
  · rintro ⟨w, hw, rfl⟩ u hu x hx
    by_cases hxw : x = w
    · subst hxw
      have : above u (sure x) x = ∅ := by
        ext i
        simp [above, eu_sure]
      rw [this] at hx
      simp at hx
    · have hsub : above u (sure w) x = univ.filter fun i => (R i).1 x < (R i).1 w := by
        ext i
        simp only [above, mem_filter, mem_univ, true_and, eu_sure]
        exact hu i w x
      rw [hsub] at hx
      have h1 := hw x hxw
      have h := count_add R hxw
      unfold count at h h1
      omega

/-! ### Part 3 -/

/-- The sincere margins. -/
noncomputable def G (R : V → Rk A) (a b : A) : ℝ := (count R a b : ℝ) - count R b a

/-- **Proposition 6, part 3**: the support of a maximal lottery of the sincere margins
satisfies the condition of part 2. -/
theorem prop6_3 (R : V → Rk A) {p : A → ℝ} (hp : ClonesMaximal.IsMaxL (G R) p) (x : A) :
    ¬ Fintype.card V < 2 * (votersAbove R (supp p) x).card := by
  classical
  intro hmaj
  have hneg : ∀ y ∈ supp p, y ≠ x → G R y x < 0 := by
    intro y hy hyx
    have hsub : votersAbove R (supp p) x ⊆ univ.filter fun i => (R i).1 x < (R i).1 y := by
      intro i hi
      simp only [votersAbove, mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.2 y hy hyx
    have hc := card_le_card hsub
    have h := count_add R (Ne.symm hyx)
    unfold count at h
    unfold G count
    have : 2 * (univ.filter fun i => (R i).1 x < (R i).1 y).card > Fintype.card V := by omega
    have h' : ((univ.filter fun i => (R i).1 x < (R i).1 y).card : ℝ) +
        (univ.filter fun i => (R i).1 y < (R i).1 x).card = Fintype.card V := by exact_mod_cast h
    have h'' : (Fintype.card V : ℝ) < 2 * (univ.filter fun i => (R i).1 x < (R i).1 y).card := by
      exact_mod_cast this
    linarith
  -- some member of the support other than x exists
  have hex : ∃ y ∈ supp p, y ≠ x := by
    by_contra hno
    push Not at hno
    have : votersAbove R (supp p) x = ∅ := by
      ext i
      simp only [votersAbove, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨⟨y, hy, hyx⟩, -⟩
      exact hyx (hno y hy)
    rw [this] at hmaj
    simp at hmaj
  obtain ⟨y0, hy0, hy0x⟩ := hex
  have hsum : ∑ a, p a * G R a x < 0 := by
    refine sum_neg' (fun a _ => ?_) ⟨y0, mem_univ _, ?_⟩
    · by_cases ha : a ∈ supp p
      · by_cases hax : a = x
        · subst hax; simp [G]
        · exact mul_nonpos_of_nonneg_of_nonpos (hp.1 a) (hneg a ha hax).le
      · have : p a = 0 := le_antisymm (not_lt.mp (fun h' => ha (mem_supp.mpr h'))) (hp.1 a)
        simp [this]
    · exact mul_neg_of_pos_of_neg (mem_supp.mp hy0) (hneg y0 hy0 hy0x)
  linarith [hp.2.2 x]

end RankingsDecide
