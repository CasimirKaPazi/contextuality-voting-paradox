module

public import Mathlib
public import Alignment.ApprovalLoss

@[expose] public section

/-!
# Electorates that reach the bound for ordered ties

*What a Leader Can Lose under Approval* (`notes/strategy/strategic-information/loss-under-approval.md`),
Section 2, "The bound is reached for given ties", as a statement about electorates in the encoding of
`ApprovalLoss.loss_ordered` (Proposition 4). `ApprovalLoss.ordered_sharp` has the arithmetic only.

The candidates are `some 0`, the leader, `some 1`, …, `some (n + 1)`, and `none`, the candidate `b` of
the note; so there are `m = n + 3` of them, and `q = m - 1 = n + 2` besides `b`. The voters are the `q`
camps of the note (`Sum.inl`) and `q` small groups (`Sum.inr`), the group `g` valuing the candidates up
to the place `g` at one and the others at zero.

* `family_reply`: every ballot is the only best reply to the ties `ties d`, which are `1` among the
  candidates other than `b` and `d` with `b`.
* `family_tally`: the tallies fall strictly in the order of the list, with `b` last.
* `ordered_reached`: for every number of candidates from three on and every `k > 0` there are ties and
  an electorate that satisfy the conditions of Proposition 4, with ties ordered as the tallies, no two
  tallies equal and no voter indifferent about a mark, in which the leader loses more than
  `1 - 1 / (m - 1) ^ 2 - k` against `b`.

As the note says, these ties do not confirm themselves; that is not a statement here.
-/

namespace OrderedTies

open Finset ApprovalLoss

variable {n : ℕ}

/-- The weights of the ties: `d` with `b = none`, one between any two others. -/
def ties (d : ℝ) : Option (Fin (n + 2)) → Option (Fin (n + 2)) → ℝ
  | none, none => 0
  | none, some _ => d
  | some _, none => d
  | some x, some y => if x = y then 0 else 1

/-- The utilities: `h` is the value `ε` of the note, `c` the value of `b` for the last camp. -/
def util (h c : ℝ) : Fin (n + 2) ⊕ Fin (n + 2) → Option (Fin (n + 2)) → ℝ
  | .inl s, none => if s = 0 then c else 1
  | .inl s, some x => if x = s then 0 else if s = 0 then 1 else h
  | .inr _, none => 0
  | .inr g, some x => if x ≤ g then 1 else 0

/-- The ballots. -/
def ballot : Fin (n + 2) ⊕ Fin (n + 2) → Option (Fin (n + 2)) → Bool
  | .inl s, none => decide (s ≠ 0)
  | .inl s, some x => decide (s ≠ x)
  | .inr _, none => false
  | .inr g, some x => decide (x ≤ g)

/-- The sizes: the small groups have the share `e` together. -/
noncomputable def size (e : ℝ) : Fin (n + 2) ⊕ Fin (n + 2) → ℝ
  | .inl _ => (1 - e) / (n + 2)
  | .inr _ => e / (n + 2)

/-- An only best reply: each mark given pays, and each mark withheld would cost. -/
def StrictReply {X : Type*} [Fintype X] (P : X → X → ℝ) (u : X → ℝ) (s : X → Bool) : Prop :=
  ∀ y, (s y = true → 0 < ∑ z, P y z * (u y - u z)) ∧ (s y = false → ∑ z, P y z * (u y - u z) < 0)

theorem StrictReply.reply {X : Type*} [Fintype X] {P : X → X → ℝ} {u : X → ℝ} {s : X → Bool}
    (h : StrictReply P u s) : Reply P u s :=
  fun y => ⟨fun hy => ((h y).1 hy).le, fun hy => ((h y).2 hy).le⟩

/-- The replies of the camps and the groups. -/
theorem family_reply {d h t : ℝ} (hd : 0 < d) (hdh : d < h) (h1 : h < 1) (ht : 0 < t)
    (htc : 0 ≤ 1 - 1 / ((n : ℝ) + 2) - t) (v : Fin (n + 2) ⊕ Fin (n + 2)) :
    StrictReply (ties d) (util h (1 - 1 / ((n : ℝ) + 2) - t) v) (ballot v) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv : 0 < 1 / ((n : ℝ) + 2) := by positivity
  set c := 1 - 1 / ((n : ℝ) + 2) - t with hc
  have hqc : ((n : ℝ) + 2) * c = n + 1 - (n + 2) * t := by rw [hc]; field_simp; ring
  have hh : 0 < h := hd.trans hdh
  rcases v with s | g
  · by_cases hs : s = 0
    · -- the camp that values the leader at zero
      subst hs
      intro y
      rcases y with _ | x
      · refine ⟨fun hy => by simp [ballot] at hy, fun _ => ?_⟩
        have e : ∑ z, ties d none z * (util h c (.inl (0 : Fin (n + 2))) none
            - util h c (.inl (0 : Fin (n + 2))) z) = d * (((n : ℝ) + 2) * c - (n + 1)) := by
          rw [Fintype.sum_option, Fin.sum_univ_succ]
          simp [ties, util, Fin.succ_ne_zero]
          ring
        rw [e, hqc]
        have := mul_pos hd (mul_pos hn ht)
        linarith
      · by_cases hx : x = 0
        · subst hx
          refine ⟨fun hy => by simp [ballot] at hy, fun _ => ?_⟩
          rw [Fintype.sum_option, Fin.sum_univ_succ]
          simp [ties, util, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
          have := mul_nonneg hd.le htc
          have : (0 : ℝ) ≤ n := by positivity
          linarith
        · refine ⟨fun _ => ?_, fun hy => by simp [ballot, Ne.symm hx] at hy⟩
          rw [Fintype.sum_option, sum_eq_single (0 : Fin (n + 2))]
          · simp only [ties, util, hx, ite_true, ite_false]
            have := mul_pos hd (show 0 < 1 - c by linarith)
            linarith
          · intro z _ hz; simp [ties, util, hx, hz]
          · simp
    · -- a camp that values `b` at one
      intro y
      rcases y with _ | x
      · refine ⟨fun _ => ?_, fun hy => by simp [ballot, hs] at hy⟩
        rw [Fintype.sum_option]
        have : 0 < ∑ x : Fin (n + 2), ties d none (some x) *
            (util h c (.inl s) none - util h c (.inl s) (some x)) :=
          sum_pos (fun x _ => by
            simp only [ties, util, hs, ite_false]
            split_ifs
            · linarith
            · exact mul_pos hd (by linarith)) univ_nonempty
        simpa [ties] using this
      · by_cases hx : x = s
        · subst hx
          refine ⟨fun hy => by simp [ballot] at hy, fun _ => ?_⟩
          rw [Fintype.sum_option]
          have : ∑ z : Fin (n + 2), ties d (some x) (some z) *
              (util h c (.inl x) (some x) - util h c (.inl x) (some z)) ≤ 0 :=
            sum_nonpos fun z _ => by
              simp only [ties, util, hs, ite_true, ite_false]
              split_ifs <;> linarith
          simp only [ties, util, hs, ite_true, ite_false] at this ⊢
          linarith
        · refine ⟨fun _ => ?_, fun hy => by simp [ballot, Ne.symm hx] at hy⟩
          rw [Fintype.sum_option, sum_eq_single s]
          · simp only [ties, util, hs, hx, ite_true, ite_false]
            have := mul_pos hd hh
            linarith
          · intro z _ hz; simp [ties, util, hs, hx, hz]
          · simp
  · -- a small group
    intro y
    rcases y with _ | x
    · refine ⟨fun hy => by simp [ballot] at hy, fun _ => ?_⟩
      rw [Fintype.sum_option]
      have : ∑ x : Fin (n + 2), ties d none (some x) *
          (util h c (.inr g) none - util h c (.inr g) (some x)) < 0 :=
        sum_neg' (fun x _ => by simp only [ties, util]; split_ifs <;> linarith)
          ⟨g, mem_univ g, by simp [ties, util, hd]⟩
      simpa [ties] using this
    · by_cases hx : x ≤ g
      · refine ⟨fun _ => ?_, fun hy => by simp [ballot, hx] at hy⟩
        rw [Fintype.sum_option]
        have : 0 ≤ ∑ z : Fin (n + 2), ties d (some x) (some z) *
            (util h c (.inr g) (some x) - util h c (.inr g) (some z)) :=
          sum_nonneg fun z _ => by
            simp only [ties, util, hx, ite_true]
            split_ifs <;> norm_num
        simp only [ties, util, hx, ite_true] at this ⊢
        linarith
      · refine ⟨fun hy => by simp [ballot, hx] at hy, fun _ => ?_⟩
        rw [Fintype.sum_option]
        have : ∑ z : Fin (n + 2), ties d (some x) (some z) *
            (util h c (.inr g) (some x) - util h c (.inr g) (some z)) < 0 :=
          sum_neg' (fun z _ => by
            simp only [ties, util, hx, ite_false]
            split_ifs <;> norm_num)
            ⟨g, mem_univ g, by
              have : x ≠ g := fun e => hx e.le
              simp [ties, util, hx, this]⟩
        simp only [ties, util, hx, ite_false] at this ⊢
        linarith

/-- Every candidate is approved by all camps but one. -/
lemma camps_tally (e : ℝ) (x : Option (Fin (n + 2))) :
    ∑ s : Fin (n + 2), size e (.inl s) * ind (ballot (.inl s) x) = (1 - e) / (n + 2) * (n + 1) := by
  have key : ∀ y : Fin (n + 2), ∑ s : Fin (n + 2), ind (decide (s ≠ y)) = (n : ℝ) + 1 := fun y => by
    have : ∀ s : Fin (n + 2), ind (decide (s ≠ y)) = 1 - if s = y then (1 : ℝ) else 0 := fun s => by
      by_cases h : s = y <;> simp [ind, h]
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp only [size, ← mul_sum]
  rcases x with _ | x
  · simp only [ballot, key]
  · simp only [ballot, key]

/-- The tallies fall strictly in the order of the list, with `b` last. -/
theorem family_tally {e : ℝ} (he : 0 < e) :
    (∀ x y : Fin (n + 2), x < y → tally (size e) ballot (some y) < tally (size e) ballot (some x)) ∧
      ∀ x : Fin (n + 2), tally (size (n := n) e) ballot none < tally (size e) ballot (some x) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hw : 0 < e / ((n : ℝ) + 2) := div_pos he hn
  constructor
  · intro x y hxy
    simp only [tally, Fintype.sum_sum_type, camps_tally]
    refine add_lt_add_right (sum_lt_sum (fun g _ => ?_) ⟨x, mem_univ x, ?_⟩) _
    · simp only [size, ballot]
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      by_cases h1 : y ≤ g
      · simp [ind, h1, hxy.le.trans h1]
      · by_cases h2 : x ≤ g <;> simp [ind, h1, h2]
    · simp [size, ballot, ind, not_le.2 hxy, hw]
  · intro x
    simp only [tally, Fintype.sum_sum_type, camps_tally]
    refine add_lt_add_right (sum_lt_sum (fun g _ => ?_) ⟨x, mem_univ x, ?_⟩) _
    · simp only [size, ballot]
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      by_cases h2 : x ≤ g <;> simp [ind, h2]
    · simp [size, ballot, ind, hw]

/-- The loss of the leader against `b`. -/
lemma family_loss (e h c : ℝ) :
    ∑ v, size e v * (util h c v none - util h c v (some (0 : Fin (n + 2))))
      = (1 - e) / (n + 2) * ((n + 1) * (1 - h) + c) - e := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp [size, util, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  field_simp
  ring

/-- **The bound of Proposition 4 is reached.** With `n + 3` candidates, `b = none` and the leader
`some 0`. -/
theorem ordered_reached (n : ℕ) {k : ℝ} (hk : 0 < k) :
    ∃ (P : Option (Fin (n + 2)) → Option (Fin (n + 2)) → ℝ)
      (w : Fin (n + 2) ⊕ Fin (n + 2) → ℝ)
      (u : Fin (n + 2) ⊕ Fin (n + 2) → Option (Fin (n + 2)) → ℝ)
      (app : Fin (n + 2) ⊕ Fin (n + 2) → Option (Fin (n + 2)) → Bool),
      (∀ x, P x x = 0) ∧ (∀ x y, x ≠ y → 0 < P x y) ∧ (∀ x y, P x y = P y x) ∧
      (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧ (∀ v x, 0 ≤ u v x ∧ u v x ≤ 1) ∧
      (∀ v, StrictReply P (u v) (app v)) ∧
      (∀ x y : Fin (n + 2), x < y → tally w app (some y) < tally w app (some x)) ∧
      (∀ x : Fin (n + 2), tally w app none < tally w app (some x)) ∧
      (∀ x y z, x ≠ z → y ≠ z → tally w app y ≤ tally w app x → P y z ≤ P x z) ∧
      1 - 1 / ((Fintype.card (Option (Fin (n + 2))) : ℝ) - 1) ^ 2 - k
        < ∑ v, w v * (u v none - u v (some 0)) := by
  set t := min (k / 4) (1 / 4) with ht
  have t0 : 0 < t := lt_min (by linarith) (by norm_num)
  have t1 : t ≤ 1 / 4 := min_le_right _ _
  have t2 : t ≤ k / 4 := min_le_left _ _
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hinv2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set c := 1 - 1 / ((n : ℝ) + 2) - t with hc
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  obtain ⟨f1, f2⟩ := family_tally (n := n) t0
  refine ⟨ties (t / 2), size t, util t c, ballot, ?_, ?_, ?_, ?_, ?_, ?_,
    family_reply (by linarith) (by linarith) (by linarith) t0 hc0, f1, f2, ?_, ?_⟩
  · rintro (_ | x) <;> simp [ties]
  · rintro (_ | x) (_ | y) hxy
    · exact absurd rfl hxy
    · simp only [ties]; linarith
    · simp only [ties]; linarith
    · have : x ≠ y := fun e => hxy (by rw [e])
      simp [ties, this]
  · rintro (_ | x) (_ | y) <;> simp [ties, eq_comm]
  · rintro (s | g)
    · exact div_pos (by linarith) hn
    · exact div_pos t0 hn
  · simp only [Fintype.sum_sum_type, size, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · rintro (s | g) (_ | x) <;> simp only [util] <;> (try split_ifs) <;> constructor <;> linarith
  · rintro (_ | x) (_ | y) (_ | z) hxz hyz hT
    · exact absurd rfl hxz
    · exact le_rfl
    · exact absurd rfl hxz
    · exact absurd hT (not_le.2 (f2 y))
    · exact absurd rfl hyz
    · have : x ≠ z := fun e => hxz (by rw [e])
      simp only [ties, this, ite_false]; linarith
    · simp [ties]
    · have h1 : x ≠ z := fun e => hxz (by rw [e])
      have h2 : y ≠ z := fun e => hyz (by rw [e])
      simp [ties, h1, h2]
  · rw [family_loss]
    have hcard : (Fintype.card (Option (Fin (n + 2))) : ℝ) - 1 = n + 2 := by
      simp [Fintype.card_option]
    rw [hcard]
    set i := 1 / ((n : ℝ) + 2) with hi
    have e1 : (1 : ℝ) / ((n : ℝ) + 2) ^ 2 = i ^ 2 := by rw [hi]; field_simp
    have e2 : (1 - t) / ((n : ℝ) + 2) * ((n + 1) * (1 - t) + c)
        = (1 - t) * ((1 - i) * (1 - t) + i * c) := by
      rw [hi]; field_simp; ring
    rw [e1, e2, hc]
    nlinarith [mul_nonneg t0.le hinv.le, mul_nonneg t0.le t0.le, mul_nonneg t0.le (sq_nonneg i),
      mul_nonneg (mul_nonneg t0.le t0.le) hinv.le]

end OrderedTies
