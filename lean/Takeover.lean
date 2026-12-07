/-
  *When the Refusal of Takeover Is Forced*
  (`notes/alignment/refusing-takeover.md`): Propositions 1 and 2, Lemma 3 and
  Corollary 4 (Sections 2, 3 and 5). Propositions 5 and 6 are in
  `PassedWeight.lean`.

  Setting. Voters form a finite set V with 2k + 1 elements. Sides are Booleans,
  and a profile gives every voter a side on every issue.

  * `card_winM`, `prob_winM` (Proposition 1): of the profiles of one issue a
    voter is on the winning side under majority rule at 2^(2k) + C(2k, k), a
    share of 1/2 + C(2k, k)/2^(2k+1). `card_winD`: a voter other than j has the
    side of j at half of them. `prop1`: so every voter other than j does
    better under majority rule. Positions that are independent and equally
    likely are counted as profiles.
  * `card_winR`, `prop7` (Proposition 7): under the random ballot a voter is on
    the winning side with probability 1/2 + 1/(2n), counted over pairs of a
    drawn voter and a profile, and for n ≥ 3 this is strictly less than under
    majority, since 4^k < (2k + 1) C(2k, k)
    (`Nat.four_pow_le_two_mul_self_mul_centralBinom`).
  * `others_le` (Proposition 2, the counting argument): if voters other than j
    score strictly higher under the rule of j, they are at most n − 4.
    `better_le`: with j at most max(1, n − 3). `prop2`: for n ≤ 5 they are no
    strict majority, for any number of issues.
  * `ex7_better`: the example with seven voters and five issues.
  * `lemma3` (Lemma 3 and Corollary 4): an observation at most L times as
    likely from a sound agent as from a drifted one raises the log-odds of
    soundness by at most log L. `lemma3_one`: if 1 is a bound for every
    observation, the log-odds do not change.

  A difference to the note. The proof of Proposition 2 says that with j at most
  n − 3 voters score higher. For n = 3 this fails: the ruler alone can score
  higher (`ex3`). The argument gives n − 4 only when some other voter scores
  higher. The bound with j is max(1, n − 3), and the proposition holds as stated.

  Not here: the cited theorems, the tables, and the profiles for n = 9.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace Takeover

/-! ### Proposition 1: before the positions are known -/

section Before

/-- Subsets of a set of size 2k with at least k elements. -/
lemma card_half {α : Type*} [DecidableEq α] (U : Finset α) {k : ℕ} (hU : U.card = 2 * k) :
    2 * (U.powerset.filter fun S => k ≤ S.card).card = 2 ^ (2 * k) + (2 * k).choose k := by
  have h1 : (U.powerset.filter fun S => k ≤ S.card).card =
      (U.powerset.filter fun S => S.card ≤ k).card := by
    refine Finset.card_nbij' (fun S => U \ S) (fun S => U \ S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hS ⊢
      have := Finset.card_sdiff_of_subset hS.1
      exact ⟨Finset.sdiff_subset, by omega⟩
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hS ⊢
      have := Finset.card_sdiff_of_subset hS.1
      exact ⟨Finset.sdiff_subset, by omega⟩
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hS
      exact Finset.sdiff_sdiff_eq_self hS.1
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hS
      exact Finset.sdiff_sdiff_eq_self hS.1
  have h2 := Finset.card_union_add_card_inter (U.powerset.filter fun S => k ≤ S.card)
    (U.powerset.filter fun S => S.card ≤ k)
  have h3 : (U.powerset.filter fun S => k ≤ S.card) ∪ (U.powerset.filter fun S => S.card ≤ k) =
      U.powerset := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter]
    have := le_total k S.card
    tauto
  have h4 : (U.powerset.filter fun S => k ≤ S.card) ∩ (U.powerset.filter fun S => S.card ≤ k) =
      U.powersetCard k := by
    ext S
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨a, b⟩, _, c⟩; exact ⟨a, le_antisymm c b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b.ge⟩, a, b.le⟩
  rw [h3, h4, Finset.card_powerset, Finset.card_powersetCard, hU] at h2
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The profiles of one issue at which voter i is on the winning side under
    majority rule. -/
def winM (i : V) : Finset (V → Bool) :=
  univ.filter fun s => Fintype.card V < 2 * (univ.filter fun v => s v = s i).card

/-- The profiles at which voter i has the side of voter j. -/
def winD (j i : V) : Finset (V → Bool) := univ.filter fun s => s i = s j

/-- **Proposition 1, majority.** With n = 2k + 1 voters a voter is on the
    winning side at 2^(2k) + C(2k, k) of the 2^(2k+1) profiles. -/
theorem card_winM {k : ℕ} (hV : Fintype.card V = 2 * k + 1) (i : V) :
    (winM i).card = 2 ^ (2 * k) + (2 * k).choose k := by
  have hU : (univ.erase i).card = 2 * k := by
    rw [Finset.card_erase_of_mem (mem_univ i), card_univ, hV]; omega
  rw [← card_half (univ.erase i) hU]
  have hb : (winM i).card =
      ((univ : Finset Bool) ×ˢ ((univ.erase i).powerset.filter fun S => k ≤ S.card)).card := by
    have hcard : ∀ s : V → Bool, (univ.filter fun v => s v = s i).card =
        ((univ.erase i).filter fun v => s v = s i).card + 1 := fun s => by
      rw [← Finset.card_insert_of_notMem (a := i) (by simp)]
      congr 1
      ext v
      by_cases h : v = i
      · subst h; simp
      · simp [h]
    refine Finset.card_nbij' (fun s => (s i, (univ.erase i).filter fun v => s v = s i))
      (fun p v => if v = i ∨ v ∈ p.2 then p.1 else !p.1) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [winM, Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hV, hcard] at hs
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_univ, true_and,
        Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, by omega⟩
    · rintro ⟨b, S⟩ hS
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_univ, true_and,
        Finset.mem_filter, Finset.mem_powerset] at hS
      have e : (univ.filter fun v => (if v = i ∨ v ∈ S then b else !b) =
          if True ∨ i ∈ S then b else !b) = insert i S := by
        ext v
        simp only [true_or, ite_true, Finset.mem_filter, mem_univ, true_and, Finset.mem_insert]
        by_cases h : v = i ∨ v ∈ S
        · simp only [h, ite_true]
        · simp only [h, ite_false, iff_false]
          cases b <;> simp
      have hi : i ∉ S := fun h => by simpa using hS.1 h
      simp only [winM, Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hV]
      rw [e, Finset.card_insert_of_notMem hi]
      omega
    · intro s _
      funext v
      by_cases h : v = i
      · subst h; simp
      · by_cases h' : s v = s i
        · simp [h, h']
        · simp only [h, false_or, Finset.mem_filter, Finset.mem_erase, ne_eq, not_false_eq_true,
            mem_univ, and_self, true_and, h', ite_false]
          revert h'; cases s v <;> cases s i <;> simp
    · rintro ⟨b, S⟩ hS
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_univ, true_and,
        Finset.mem_filter, Finset.mem_powerset] at hS
      have hi : i ∉ S := fun h => by simpa using hS.1 h
      refine Prod.ext (by simp) ?_
      ext v
      by_cases h : v = i
      · subst h; simp [hi]
      · by_cases h' : v ∈ S <;> simp [h, h']
  rw [hb, Finset.card_product]
  simp

/-- **Proposition 1, a ruler.** Every voter other than j has the side of j at
    half of the profiles. -/
theorem card_winD {i j : V} (hij : i ≠ j) : 2 * (winD j i).card = 2 ^ Fintype.card V := by
  have h1 : (winD j i).card = (univ.filter fun s : V → Bool => ¬ s i = s j).card := by
    refine Finset.card_nbij' (fun s => Function.update s i (!s i))
      (fun s => Function.update s i (!s i)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [winD, Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      simp [Function.update_of_ne hij.symm, hs]
    · intro s hs
      simp only [winD, Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      simp only [Function.update_self, Function.update_of_ne hij.symm]
      revert hs; cases s i <;> cases s j <;> simp
    · intro s _; simp
    · intro s _; simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (V → Bool)))
    (fun s => s i = s j)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h2
  rw [← h2, ← h1]
  unfold winD
  omega

/-- **Proposition 1.** Every voter other than j is more often on the winning
    side under majority rule than under the rule of j. -/
theorem prop1 {k : ℕ} (hV : Fintype.card V = 2 * k + 1) {i j : V} (hij : i ≠ j) :
    (winD j i).card < (winM i).card := by
  have h1 := card_winM hV i
  have h2 := card_winD hij
  rw [hV, pow_succ] at h2
  have := Nat.choose_pos (show k ≤ 2 * k by omega)
  omega

/-- The probability of Proposition 1. -/
theorem prob_winM {k : ℕ} (hV : Fintype.card V = 2 * k + 1) (i : V) :
    ((winM i).card : ℚ) / 2 ^ Fintype.card V =
      1 / 2 + ((2 * k).choose k : ℚ) / 2 ^ Fintype.card V := by
  rw [card_winM hV i, hV]
  push_cast
  rw [pow_succ]
  field_simp

/-- Voter i on the winning side under the random ballot: pairs of a drawn voter and a profile in
which i has the side of the drawn voter. -/
def winR (i : V) : Finset (V × (V → Bool)) := univ.filter fun p => p.2 i = p.2 p.1

/-- Under the random ballot voter i is on the winning side at 2^n + (n − 1) 2^(n−1) of the n 2^n
pairs of a drawn voter and a profile. -/
theorem card_winR (i : V) :
    2 * (winR i).card = 2 * 2 ^ Fintype.card V + (Fintype.card V - 1) * 2 ^ Fintype.card V := by
  have hsplit : (winR i).card = ∑ d, (winD d i).card := by
    rw [winR, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun d _ => by rw [winD, card_filter]
  rw [hsplit, ← add_sum_erase _ _ (mem_univ i), mul_add, mul_sum]
  have hi : (winD i i).card = 2 ^ Fintype.card V := by
    simp [winD, card_univ]
  rw [hi, sum_congr rfl fun d hd => card_winD (Ne.symm (ne_of_mem_erase hd)), sum_const,
    card_erase_of_mem (mem_univ i), card_univ, smul_eq_mul]

/-- **Proposition 7 (majority as an agreement).** With n = 2k + 1 ≥ 3 voters and positions
independent and equally likely, every voter is on the winning side with a strictly higher
probability under majority than under the random ballot: 1/2 + C(2k, k)/2^n against
1/2 + 1/(2n). -/
theorem prop7 {k : ℕ} (hk : 1 ≤ k) (hV : Fintype.card V = 2 * k + 1) (i : V) :
    ((winR i).card : ℚ) / (Fintype.card V * 2 ^ Fintype.card V) = 1 / 2 + 1 / (2 * Fintype.card V)
    ∧ 1 / 2 + 1 / (2 * (Fintype.card V : ℚ)) < ((winM i).card : ℚ) / 2 ^ Fintype.card V := by
  have hR := card_winR i
  rw [hV, show 2 * k + 1 - 1 = 2 * k by omega] at hR
  have hRq : (2 : ℚ) * (winR i).card = 2 * 2 ^ (2 * k + 1) + 2 * k * 2 ^ (2 * k + 1) := by
    exact_mod_cast hR
  have hpos : (0 : ℚ) < 2 ^ (2 * k + 1) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hV]; push_cast
    rw [div_eq_iff (by positivity)]
    field_simp
    linarith
  · rw [prob_winM hV i, hV, add_lt_add_iff_left]; push_cast
    rw [div_lt_div_iff₀ (by positivity) hpos]
    -- 4^k < (2k + 1) C(2k, k), from 4^k ≤ 2k C(2k, k)
    have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom k (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose] at h4
    have hc := Nat.choose_pos (show k ≤ 2 * k by omega)
    have hlt : 4 ^ k < (2 * k + 1) * (2 * k).choose k := by nlinarith
    have : (2 : ℚ) ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [this]
    have hq : ((4 : ℕ) : ℚ) ^ k < (2 * k + 1) * ((2 * k).choose k : ℚ) := by exact_mod_cast hlt
    push_cast at hq ⊢
    nlinarith

end Before

/-! ### Proposition 2: once the positions are known -/

section Known

variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- The side of the majority on issue t. -/
def maj (s : V → T → Bool) (t : T) : Bool :=
  decide (Fintype.card V < 2 * (univ.filter fun v => s v t = true).card)

/-- The number of issues decided the way of v under majority rule. -/
def scoreM (s : V → T → Bool) (v : V) : ℕ := (univ.filter fun t => s v t = maj s t).card

/-- The same under the rule of j. -/
def scoreD (s : V → T → Bool) (j v : V) : ℕ := (univ.filter fun t => s v t = s j t).card

/-- The voters who score strictly higher under the rule of j. -/
def better (s : V → T → Bool) (j : V) : Finset V :=
  univ.filter fun v => scoreM s v < scoreD s j v

omit [DecidableEq V] [Fintype T] [DecidableEq T] in
/-- Those on the minority side of an issue are less than half. -/
lemma minority {s : V → T → Bool} {k : ℕ} (hV : Fintype.card V = 2 * k + 1) {t : T} {b : Bool}
    (hb : b ≠ maj s t) : (univ.filter fun v => s v t = b).card ≤ k := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => s v t = true)
  simp only [Bool.not_eq_true] at h
  rw [card_univ, hV] at h
  unfold maj at hb
  rw [hV] at hb
  cases b
  · have h1 : 2 * k + 1 < 2 * (univ.filter fun v => s v t = true).card := by
      by_contra h'
      exact hb (by simp [h'])
    omega
  · have h1 : ¬ 2 * k + 1 < 2 * (univ.filter fun v => s v t = true).card := fun h' =>
      hb (by simp [h'])
    omega

omit [DecidableEq V] [DecidableEq T] in
/-- A voter who scores higher under j shares the side of j on more than half of
    the issues on which j is in the minority. -/
lemma better_half {s : V → T → Bool} {j v : V} (h : scoreM s v < scoreD s j v) :
    (univ.filter fun t => s j t ≠ maj s t).card <
      2 * ((univ.filter fun t => s j t ≠ maj s t).filter fun t => s v t = s j t).card := by
  set B := univ.filter fun t => s j t ≠ maj s t
  have a1 := Finset.card_filter_add_card_filter_not (s := univ.filter fun t => s v t = maj s t)
    (fun t => s j t ≠ maj s t)
  have a2 := Finset.card_filter_add_card_filter_not (s := univ.filter fun t => s v t = s j t)
    (fun t => s j t ≠ maj s t)
  have a3 := Finset.card_filter_add_card_filter_not (s := B) (fun t => s v t = s j t)
  have e1 : (univ.filter fun t => s v t = maj s t).filter (fun t => s j t ≠ maj s t) =
      B.filter fun t => ¬ s v t = s j t := by
    ext t
    simp only [B, Finset.mem_filter, mem_univ, true_and]
    cases s v t <;> cases s j t <;> cases maj s t <;> simp
  have e2 : (univ.filter fun t => s v t = s j t).filter (fun t => s j t ≠ maj s t) =
      B.filter fun t => s v t = s j t := by
    ext t
    simp only [B, Finset.mem_filter, mem_univ, true_and]
    tauto
  have e3 : (univ.filter fun t => s v t = maj s t).filter (fun t => ¬ s j t ≠ maj s t) =
      (univ.filter fun t => s v t = s j t).filter (fun t => ¬ s j t ≠ maj s t) := by
    ext t
    simp only [Finset.mem_filter, mem_univ, true_and]
    cases s v t <;> cases s j t <;> cases maj s t <;> simp
  rw [e1, e3] at a1
  rw [e2] at a2
  unfold scoreM scoreD at h
  omega

omit [DecidableEq T] in
/-- **The counting argument.** If voters other than j score higher under the rule
    of j, they are at most n − 4. -/
theorem others_le {s : V → T → Bool} {k : ℕ} (hV : Fintype.card V = 2 * k + 1) (j : V)
    (hne : ((better s j).erase j).Nonempty) :
    ((better s j).erase j).card + 4 ≤ Fintype.card V := by
  set K := (better s j).erase j
  set B := univ.filter fun t => s j t ≠ maj s t
  have h1 : K.card * (B.card + 1) ≤ 2 * ∑ v ∈ K, (B.filter fun t => s v t = s j t).card := by
    rw [Finset.mul_sum, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum K _ _ fun v hv => ?_
    exact better_half (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
  have h2 : ∑ v ∈ K, (B.filter fun t => s v t = s j t).card =
      ∑ t ∈ B, (K.filter fun v => s v t = s j t).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∀ t ∈ B, (K.filter fun v => s v t = s j t).card + 1 ≤ k := fun t ht => by
    refine le_trans ?_ (minority hV (Finset.mem_filter.mp ht).2)
    rw [← Finset.card_insert_of_notMem (a := j) (s := K.filter fun v => s v t = s j t)
      (by simp [K])]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · simp [(Finset.mem_filter.mp hv).2]
  have hK : 0 < K.card := Finset.card_pos.mpr hne
  have h4 : ∑ t ∈ B, ((K.filter fun v => s v t = s j t).card + 1) ≤ B.card * k := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul B _ _ h3
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h4
  rw [h2] at h1
  rw [hV]
  by_contra hcon
  have h5 : 2 * k ≤ K.card + 2 := by omega
  have h6 : B.card * (2 * k) ≤ B.card * (K.card + 2) := Nat.mul_le_mul_left _ h5
  nlinarith

omit [DecidableEq T] in
/-- With the ruler: at most max(1, n − 3) voters score higher under j. -/
theorem better_le {s : V → T → Bool} {k : ℕ} (hV : Fintype.card V = 2 * k + 1) (j : V) :
    (better s j).card ≤ max 1 (Fintype.card V - 3) := by
  have h1 : (better s j).card ≤ ((better s j).erase j).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := better s j) (a := j)
    omega
  rcases ((better s j).erase j).eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty] at h1
    exact h1.trans (le_max_left _ _)
  · have := others_le hV j h
    exact le_trans (by omega) (le_max_right _ _)

omit [DecidableEq T] in
/-- **Proposition 2, first part.** With at most five voters no strict majority
    scores higher under a ruler than under majority rule. -/
theorem prop2 {s : V → T → Bool} {k : ℕ} (hV : Fintype.card V = 2 * k + 1) (h5 : k ≤ 2) (j : V) :
    2 * (better s j).card ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- a single voter is never in the minority
    have h0 : better s j = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun v _ h => ?_
      have hv : v = j := Fintype.card_le_one_iff.mp (by omega) v j
      subst hv
      have h1 := better_half h
      have h2 : (univ.filter fun t => s v t ≠ maj s t) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun t _ ht => ?_
        have h3 := minority hV ht
        have : 0 < (univ.filter fun w => s w t = s v t).card :=
          Finset.card_pos.mpr ⟨v, by simp⟩
        omega
      rw [h2] at h1
      simp at h1
    rw [h0]; simp
  · have := better_le (s := s) hV j
    rw [hV] at this ⊢
    have h6 : max 1 (2 * k + 1 - 3) ≤ k := by
      refine max_le (by omega) (by omega)
    omega

/-- The example with seven voters and five issues. -/
def ex7 : Fin 7 → Fin 5 → Bool :=
  ![![false, true, false, false, false], ![true, true, true, true, true],
    ![false, false, false, false, true], ![true, false, true, true, false],
    ![false, false, true, false, true], ![false, true, false, true, false],
    ![false, true, false, false, false]]

/-- **Proposition 2, the example.** Voters 2 to 5 score 1, 3, 1, 2 under majority
    rule and 2, 4, 2, 5 under the rule of voter 5. -/
theorem ex7_better : better ex7 4 = {1, 2, 3, 4} ∧
    (fun v => scoreM ex7 v) ∘ ![1, 2, 3, 4] = ![1, 3, 1, 2] ∧
    (fun v => scoreD ex7 4 v) ∘ ![1, 2, 3, 4] = ![2, 4, 2, 5] := by
  decide +kernel

/-- With three voters the ruler alone can score higher, so n − 3 is not a bound. -/
theorem ex3 : ∃ s : Fin 3 → Fin 1 → Bool, (better s 0).card = 1 :=
  ⟨![fun _ => true, fun _ => false, fun _ => false], by decide +kernel⟩

end Known

/-! ### Lemma 3 and Corollary 4: self-evidence is bounded -/

section Bayes

variable {X : Type*}

/-- The posterior probability that the agent is sound, after x. -/
noncomputable def post (π : ℝ) (ps pd : X → ℝ) (x : X) : ℝ :=
  π * ps x / (π * ps x + (1 - π) * pd x)

/-- The log-odds. -/
noncomputable def lo (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- Bayes' rule in odds form. -/
lemma odds_post {π : ℝ} (h0 : 0 < π) (h1 : π < 1) {ps pd : X → ℝ} {x : X} (hs : 0 < ps x)
    (hd : 0 < pd x) : post π ps pd x / (1 - post π ps pd x) = π / (1 - π) * (ps x / pd x) := by
  have h2 : 0 < 1 - π := by linarith
  have h3 : 0 < π * ps x + (1 - π) * pd x := by positivity
  have e : 1 - post π ps pd x = (1 - π) * pd x / (π * ps x + (1 - π) * pd x) := by
    unfold post; field_simp; ring
  rw [e]
  unfold post
  field_simp

/-- **Lemma 3 and Corollary 4.** An observation that is at most L times as likely
    from a sound agent as from a drifted one raises the log-odds by at most
    log L. -/
theorem lemma3 {π L : ℝ} (h0 : 0 < π) (h1 : π < 1) {ps pd : X → ℝ} {x : X} (hs : 0 < ps x)
    (hd : 0 < pd x) (hL : ps x ≤ L * pd x) : lo (post π ps pd x) ≤ lo π + Real.log L := by
  have h2 : 0 < 1 - π := by linarith
  have hL0 : 0 < L := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hd.le
    linarith
  unfold lo
  rw [odds_post h0 h1 hs hd, ← Real.log_mul (by positivity) hL0.ne']
  refine Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rwa [div_le_iff₀ hd]

/-- **Lemma 3, undetectable drift.** If L = 1 bounds the ratio for every x, the
    two distributions are the same and nothing changes the log-odds. -/
theorem lemma3_one [Fintype X] {π : ℝ} (h0 : 0 < π) (h1 : π < 1) {ps pd : X → ℝ}
    (hs1 : ∑ x, ps x = 1) (hd1 : ∑ x, pd x = 1) (hL : ∀ x, ps x ≤ 1 * pd x) {x : X}
    (hs : 0 < ps x) : lo (post π ps pd x) = lo π := by
  simp only [one_mul] at hL
  have e : ps x = pd x := (Finset.sum_eq_sum_iff_of_le fun y _ => hL y).mp
    (hs1.trans hd1.symm) x (mem_univ x)
  have hd : 0 < pd x := e ▸ hs
  unfold lo
  rw [odds_post h0 h1 hs hd, e, div_self hd.ne', mul_one]

end Bayes

end Takeover
