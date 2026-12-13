/-
  The coin rule of *Four Levels of Obstruction in Social Choice*, Section 5 ("Weak
  compatibility"), for three alternatives and any finite set of voters.

  Setting as in `ProbabilisticArrow.lean` and `WeakArrow.lean`: issues 1, 2, 3 are the pairs
  ab, bc, ca, a profile is given by its three columns `A B C` (the voters with bit 1), and a rule
  is a lottery `e A B C x y z` over social triples at every admissible profile. The coin rule
  follows the voters on a pair where they are unanimous and otherwise gives either side
  probability ½ (`coin`).

  * `coinE`, `coin_weak`: lotteries with these pair probabilities exist at every admissible
    profile, so the coin rule is a weakly compatible rule (`WeakArrow.WeakModel`). The lottery is
    explicit: two social triples with probability ½ each (`t1`, `t2`), which agree on the
    unanimous pairs and are opposite on the others.
  * `coin_not_model`: with at least three voters no choice of lotteries is fully compatible
    (`ArrowProb.Model`). By Theorem 5 (`ArrowProb.mixture_of_dictatorships`) a fully compatible
    choice would be a mixture of dictatorships, in which the power of a single voter is their
    weight (`power_single`); the coin rule gives every single voter power ½, and three halves
    exceed 1.
  * `coin_gap`: its gap in the additivity of power is ½ at every partition into three non-empty
    parts, the bound of `WeakArrow.gap_bounds`.
  * `gap_zero_of_model`: more generally, a fully compatible rule has additive power (gap 0), so
    every weakly compatible rule with a non-zero gap is not fully compatible.

  The draft states the failure of full compatibility for three and four voters (computed by
  linear programming); here it holds for every number of voters from three on, and needs no
  computation. With two voters the coin rule is the random dictatorship with equal weights. Not
  here: that the coin rule has no degree (its expected winding along one voter's loop depends on
  the rankings of the other two), and its description as the descent of a deterministic rule on a
  double cover of the factor graph.
-/

module

public import Consistency.WeakArrow

@[expose] public section

open Finset ArrowProb

namespace CoinRule

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The probability of social bit 1 on a pair with column `S`: unanimity, otherwise a coin. -/
noncomputable def coin (S : Finset I) : ℝ := if S = univ then 1 else if S = ∅ then 0 else 1 / 2

/-- The social bit fixed by unanimity on a column, if any. -/
def fix (S : Finset I) : Option Bool := if S = univ then some true else if S = ∅ then some false
  else none

/-- The fixed bit, or the default `d` where the column is not unanimous. -/
def u (o : Option Bool) (d : Bool) : Bool := o.getD d

/-- The first triple of the lottery: on the pairs that are not unanimous, bit 1 on the first of
them and bit 0 on the others. -/
def t1 (A B C : Finset I) : Bool × Bool × Bool :=
  (u (fix A) true, u (fix B) (fix A).isSome, u (fix C) ((fix A).isSome && (fix B).isSome))

/-- The second triple: the same on the unanimous pairs, opposite on the others. -/
def t2 (A B C : Finset I) : Bool × Bool × Bool :=
  (u (fix A) false, u (fix B) !(fix A).isSome, u (fix C) !((fix A).isSome && (fix B).isSome))

/-- Probability ½ on the triple `t`. -/
noncomputable def pt (t : Bool × Bool × Bool) (x y z : Bool) : ℝ := if (x, y, z) = t then 1 / 2 else 0

/-- **The coin rule**: ½ on each of the two triples. -/
noncomputable def coinE (A B C : Finset I) (x y z : Bool) : ℝ := pt (t1 A B C) x y z + pt (t2 A B C) x y z

/-! ### Two-point lotteries -/

lemma sum_pt (t : Bool × Bool × Bool) : ∑ x, ∑ y, ∑ z, pt t x y z = 1 / 2 := by
  obtain ⟨a, b, c⟩ := t
  cases a <;> cases b <;> cases c <;> simp [pt]

lemma marg1_pt (t : Bool × Bool × Bool) :
    ∑ y, ∑ z, pt t true y z = if t.1 then 1 / 2 else 0 := by
  obtain ⟨a, b, c⟩ := t
  cases a <;> cases b <;> cases c <;> simp [pt]

lemma marg2_pt (t : Bool × Bool × Bool) :
    ∑ x, ∑ z, pt t x true z = if t.2.1 then 1 / 2 else 0 := by
  obtain ⟨a, b, c⟩ := t
  cases a <;> cases b <;> cases c <;> simp [pt]

lemma marg3_pt (t : Bool × Bool × Bool) :
    ∑ x, ∑ y, pt t x y true = if t.2.2 then 1 / 2 else 0 := by
  obtain ⟨a, b, c⟩ := t
  cases a <;> cases b <;> cases c <;> simp [pt]

lemma pt_ne {t : Bool × Bool × Bool} {x y z : Bool} (h : t ≠ (x, y, z)) : pt t x y z = 0 :=
  ite_eq_right_iff.mpr (fun h' => absurd h'.symm h)

/-- The two defaults are opposite, so a column that is not unanimous gets ½. -/
lemma coin_eq (S : Finset I) (d : Bool) :
    coin S = (if u (fix S) d then 1 / 2 else 0) + (if u (fix S) (!d) then 1 / 2 else 0) := by
  unfold coin fix u
  split_ifs <;> cases d <;> norm_num at *

/-! ### Admissibility -/

lemma fix_true {S : Finset I} : fix S = some true ↔ S = univ := by
  unfold fix; split_ifs with h1 h2 <;> simp [h1]

lemma fix_false [Nonempty I] {S : Finset I} : fix S = some false ↔ S = ∅ := by
  unfold fix
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
    rw [h1]; exact univ_nonempty.ne_empty
  · simp [h2]
  · simp [h2]

/-- Two columns empty force the third to be all voters. -/
lemma adm_ff [Nonempty I] {A B C : Finset I} (h : Adm A B C) (hA : fix A = some false)
    (hB : fix B = some false) : fix C = some true := by
  rw [fix_false] at hA hB
  rw [fix_true, eq_univ_iff_forall]
  intro k
  by_contra hk
  exact (h k).2 ⟨by simp [hA], by simp [hB], hk⟩

/-- Two columns of all voters force the third to be empty. -/
lemma adm_tt [Nonempty I] {A B C : Finset I} (h : Adm A B C) (hA : fix A = some true)
    (hB : fix B = some true) : fix C = some false := by
  rw [fix_true] at hA hB
  rw [fix_false, eq_empty_iff_forall_notMem]
  intro k hk
  exact (h k).1 ⟨by simp [hA], by simp [hB], hk⟩

/-- Neither triple is 000 or 111. -/
lemma triples_adm [Nonempty I] {A B C : Finset I} (h : Adm A B C) :
    t1 A B C ≠ (false, false, false) ∧ t2 A B C ≠ (false, false, false) ∧
      t1 A B C ≠ (true, true, true) ∧ t2 A B C ≠ (true, true, true) := by
  have f1 := adm_ff h; have f2 := adm_ff h.rot; have f3 := adm_ff h.rot.rot
  have g1 := adm_tt h; have g2 := adm_tt h.rot; have g3 := adm_tt h.rot.rot
  unfold t1 t2 u
  rcases hA : fix A with _ | _ | _ <;> rcases hB : fix B with _ | _ | _ <;>
    rcases hC : fix C with _ | _ | _ <;> simp_all

/-! ### The coin rule is weakly compatible -/

/-- **The coin rule is a weakly compatible rule.** -/
theorem coin_weak [Nonempty I] : WeakArrow.WeakModel (coinE (I := I)) coin coin coin := by
  intro A B C h
  obtain ⟨n1, n2, n3, n4⟩ := triples_adm h
  refine ⟨fun x y z => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coinE pt; split_ifs <;> norm_num
  · rw [coinE, pt_ne n1, pt_ne n2, add_zero]
  · rw [coinE, pt_ne n3, pt_ne n4, add_zero]
  · simp only [coinE, sum_add_distrib, sum_pt]; norm_num
  · simp only [coinE, sum_add_distrib, marg1_pt, t1, t2]
    exact coin_eq A true
  · simp only [coinE, sum_add_distrib, marg2_pt, t1, t2]
    exact coin_eq B _
  · simp only [coinE, sum_add_distrib, marg3_pt, t1, t2]
    exact coin_eq C _

/-! ### No fully compatible choice -/

/-- In a mixture of dictatorships, the probability of bit 1 on issue 1 is the weight of its
column. -/
lemma power_mix (w : I → ℝ) (A B C : Finset I) :
    ∑ y, ∑ z, ∑ k, (if (decide (k ∈ A) = true ∧ decide (k ∈ B) = y ∧ decide (k ∈ C) = z)
      then w k else 0) = ∑ k ∈ A, w k := by
  rw [show ∑ k ∈ A, w k = ∑ k, if k ∈ A then w k else 0 by rw [sum_ite_mem, univ_inter]]
  simp only [Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> by_cases hc : k ∈ C <;> simp [ha, hb, hc]

/-- In a fully compatible rule that respects unanimity, the power of a single voter is their
weight in the mixture of dictatorships of Theorem 5. -/
lemma power_single {e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ}
    {p1 p2 p3 : Finset I → ℝ} {q12 q23 q31 : Finset I → Finset I → ℝ}
    (hM : Model e p1 p2 p3 q12 q23 q31) (w : I → ℝ)
    (hw : ∀ A B C, Adm A B C → ∀ x y z, e A B C x y z =
        ∑ k, if (decide (k ∈ A) = x ∧ decide (k ∈ B) = y ∧ decide (k ∈ C) = z) then w k else 0)
    (k : I) : p1 {k} = w k := by
  have hadm := adm_W0 ({k} : Finset I) ∅
  rw [(hM _ _ _ hadm).2.2.2.2.1]
  simp_rw [hw _ _ _ hadm]
  rw [power_mix, sum_singleton]

/-- In a fully compatible rule that respects unanimity, the power of every group is the total
weight of its members in the mixture of dictatorships of Theorem 5. -/
lemma power_set {e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ}
    {p1 p2 p3 : Finset I → ℝ} {q12 q23 q31 : Finset I → Finset I → ℝ}
    (hM : Model e p1 p2 p3 q12 q23 q31) (w : I → ℝ)
    (hw : ∀ A B C, Adm A B C → ∀ x y z, e A B C x y z =
        ∑ k, if (decide (k ∈ A) = x ∧ decide (k ∈ B) = y ∧ decide (k ∈ C) = z) then w k else 0)
    (S : Finset I) : p1 S = ∑ k ∈ S, w k := by
  have hadm := adm_W0 S ∅
  rw [(hM _ _ _ hadm).2.2.2.2.1]
  simp_rw [hw _ _ _ hadm]
  rw [power_mix]

/-- **A fully compatible rule has no gap**: power is additive. So a weakly compatible rule with a
non-zero gap is not fully compatible, and by `WeakArrow.gap_signalling` the gap measures how much
it signals. -/
theorem gap_zero_of_model {e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ}
    {p1 p2 p3 : Finset I → ℝ} {q12 q23 q31 : Finset I → Finset I → ℝ}
    (hM : Model e p1 p2 p3 q12 q23 q31)
    (u1 : p1 univ = 1) (u2 : p2 univ = 1) (u3 : p3 univ = 1)
    (z1 : p1 ∅ = 0) (z2 : p2 ∅ = 0) (z3 : p3 ∅ = 0) {A B : Finset I} (hd : Disjoint A B) :
    p1 A + p1 B - p1 (A ∪ B) = 0 := by
  obtain ⟨w, -, -, hw⟩ := mixture_of_dictatorships e p1 p2 p3 q12 q23 q31 hM u1 u2 u3 z1 z2 z3
  rw [power_set hM w hw, power_set hM w hw, power_set hM w hw, sum_union hd]
  ring

/-- **No fully compatible choice of lotteries for the coin rule**, from three voters on. -/
theorem coin_not_model (h3 : 3 ≤ Fintype.card I) :
    ¬ ∃ (e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ)
        (q12 q23 q31 : Finset I → Finset I → ℝ), Model e coin coin coin q12 q23 q31 := by
  rintro ⟨e, q12, q23, q31, hM⟩
  have u1 : coin (univ : Finset I) = 1 := by simp [coin]
  have hne : (univ : Finset I) ≠ ∅ := univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp (by omega)) |>.ne_empty
  have z1 : coin (∅ : Finset I) = 0 := by simp [coin, hne.symm]
  obtain ⟨w, -, hsum, hw⟩ := mixture_of_dictatorships e coin coin coin q12 q23 q31 hM
    u1 u1 u1 z1 z1 z1
  have hk : ∀ k, w k = 1 / 2 := by
    intro k
    rw [← power_single hM w hw k]
    have h1 : ({k} : Finset I) ≠ univ := by
      intro h
      have := congrArg Finset.card h
      rw [card_singleton, card_univ] at this
      omega
    simp [coin, h1]
  simp only [hk, sum_const, card_univ, nsmul_eq_mul] at hsum
  have : (3 : ℝ) ≤ Fintype.card I := by exact_mod_cast h3
  linarith

/-! ### The gap -/

/-- **The gap of the coin rule** is ½ at every partition into three non-empty parts. -/
theorem coin_gap {A B C : Finset I} (hP : WeakArrow.Partition A B C) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    coin A + coin B - coin (A ∪ B) = 1 / 2 := by
  have nu : ∀ {S T : Finset I}, T.Nonempty → Disjoint S T → S ≠ univ := by
    rintro S T ⟨k, hk⟩ hd rfl
    exact disjoint_left.mp hd (mem_univ k) hk
  have hA' := nu hB hP.ab
  have hB' := nu hC hP.bc
  have hAB : A ∪ B ≠ univ := nu hC (disjoint_union_left.mpr ⟨hP.ca.symm, hP.bc⟩)
  simp [coin, hA', hB', hAB, hA.ne_empty, hB.ne_empty, (hA.mono subset_union_left).ne_empty]

end CoinRule
