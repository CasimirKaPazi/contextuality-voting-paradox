/-
  *Consent across Levels of Delegation* (`notes/consent/consent-across-levels.md`), Section 5b,
  Proposition 8, items 1 and 2: the second stage as the sequential variant among seats, with the states
  given by the numbers of seats left to each group.

  * `card_sets`: the sets of seats with k_G seats of each group G are Π_G C(n_G, k_G) in number.
  * `weight`: P(k) = Π_G C(n_G, k_G) / C(n, |k|), the probability that the removals pass through k.
  * `holdings_states` (**item 1**): if the value at a set of seats depends only on the numbers k, and is the
    group's result where one group is left, the value at the start is the fallback of the second
    stage plus the sum of P(k) s(k) over the states with two or more groups present, s(k) the surplus
    of k over its call. From `ConsentLevels.seats_decomposition`.
  * `absent`, `absent_lt` (**item 2**): with m seats left a group of n_G is without a seat with probability
    C(n − n_G, m) / C(n, m); for 0 < m < n and a group of two or more this is less than (n − m) / n.
-/
module

public import Mathlib
public import Consent.ConsentLevels

@[expose] public section

open Finset

namespace SeatCount

open ConsentLevels (members share seats_decomposition)
open CoreDraw (avg callValue surplus surplusSum)

variable {V G : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]

/-- The numbers of seats left to the groups. -/
def cnt (g : V → G) (S : Finset V) (c : G) : ℕ := (S.filter fun v => g v = c).card

/-- **The count.** -/
theorem card_sets (g : V → G) (k : G → ℕ) :
    (univ.filter fun S : Finset V => cnt g S = k).card = ∏ c, (members g c).card.choose (k c) := by
  have e : ∏ c, (members g c).card.choose (k c) =
      (Fintype.piFinset fun c => (members g c).powersetCard (k c)).card := by
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun c _ => (card_powersetCard _ _).symm
  rw [e]
  refine card_nbij' (fun S c => S.filter fun v => g v = c)
    (fun t => univ.filter fun v => v ∈ t (g v)) ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := (mem_filter.1 hS).2
    refine Fintype.mem_piFinset.2 fun c => mem_powersetCard.2 ⟨fun v hv => ?_, congrFun hS' c⟩
    exact mem_filter.2 ⟨mem_univ v, (mem_filter.1 hv).2⟩
  · intro t ht
    have ht' := Fintype.mem_piFinset.1 ht
    refine mem_filter.2 ⟨mem_univ _, funext fun c => ?_⟩
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (ht' c)
    rw [← h2]
    unfold cnt
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact h
    · intro h
      have : g v = c := (mem_filter.1 (h1 h)).2
      exact ⟨by rw [this]; exact h, this⟩
  · intro S _
    ext v
    simp
  · intro t ht
    have ht' := Fintype.mem_piFinset.1 ht
    funext c
    obtain ⟨h1, -⟩ := mem_powersetCard.1 (ht' c)
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact h
    · intro h
      have : g v = c := (mem_filter.1 (h1 h)).2
      exact ⟨by rw [this]; exact h, this⟩

omit [Fintype V] [DecidableEq V] in
lemma sum_cnt (g : V → G) (S : Finset V) : ∑ c, cnt g S c = S.card :=
  (card_eq_sum_card_fiberwise (f := g) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)).symm

omit [Fintype V] [Fintype G] in
lemma cnt_erase (g : V → G) {S : Finset V} {j : V} (hj : j ∈ S) :
    cnt g (S.erase j) = Function.update (cnt g S) (g j) (cnt g S (g j) - 1) := by
  funext c
  unfold cnt
  rw [filter_erase]
  by_cases h : c = g j
  · subst h
    rw [Function.update_self]
    exact card_erase_of_mem (mem_filter.2 ⟨hj, rfl⟩)
  · rw [Function.update_of_ne h, erase_eq_of_notMem]
    exact fun h' => h (mem_filter.1 h').2.symm

/-! ### The states -/

/-- The value of a call at the state k: a uniformly drawn seat is removed. -/
noncomputable def call (H : (G → ℕ) → ℝ) (k : G → ℕ) : ℝ :=
  ∑ c, (k c : ℝ) / (∑ d, k d : ℕ) * H (Function.update k c (k c - 1))

/-- The probability that the removals pass through the state k. -/
noncomputable def weight (g : V → G) (k : G → ℕ) : ℝ :=
  (∏ c, ((members g c).card.choose (k c) : ℝ)) / ((Fintype.card V).choose (∑ c, k c) : ℝ)

/-- The groups that have a seat. -/
def present (k : G → ℕ) : Finset G := univ.filter fun c => k c ≠ 0

/-- The states with two or more groups present. -/
def states (g : V → G) : Finset (G → ℕ) :=
  (Fintype.piFinset fun c => range ((members g c).card + 1)).filter fun k => 2 ≤ (present k).card

omit [Fintype V] in
lemma callValue_eq (g : V → G) {h : Finset V → ℝ} {H : (G → ℕ) → ℝ} (hH : ∀ S, h S = H (cnt g S))
    (S : Finset V) : callValue h S = call H (cnt g S) := by
  unfold callValue avg call
  rw [sum_cnt, ← sum_fiberwise S g, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have : ∀ j ∈ S.filter (fun v => g v = c), h (S.erase j) =
      H (Function.update (cnt g S) c (cnt g S c - 1)) := fun j hj => by
    obtain ⟨h1, rfl⟩ := mem_filter.1 hj
    rw [hH, cnt_erase g h1]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  unfold cnt
  ring

/-- **Proposition 8 (1).** The value at the start is the fallback of the second stage plus the surpluses of the
states with two or more groups present, each weighted by the probability of passing through. -/
theorem holdings_states [Nonempty V] (g : V → G) (hG : G → ℝ) {h : Finset V → ℝ}
    {H : (G → ℕ) → ℝ} (hH : ∀ S, h S = H (cnt g S))
    (h1 : ∀ S : Finset V, S.Nonempty → ∀ c, (∀ j ∈ S, g j = c) → h S = hG c) :
    h univ = ∑ c, share g c * hG c + ∑ k ∈ states g, weight g k * (H k - call H k) := by
  rw [seats_decomposition g hG h fun j => h1 {j} (singleton_nonempty j) _ (by simp)]
  congr 1
  -- the term of a set of seats, as a function of the state
  let F : (G → ℕ) → ℝ := fun k => (H k - call H k) / ((Fintype.card V).choose (∑ c, k c) : ℝ)
  have hterm : ∀ T : Finset V, (if 2 ≤ T.card then surplus h T / ((univ : Finset V).card.choose
      T.card : ℝ) else 0) = if 2 ≤ (present (cnt g T)).card then F (cnt g T) else 0 := by
    intro T
    have hs : surplus h T = H (cnt g T) - call H (cnt g T) := by
      unfold surplus; rw [hH, callValue_eq g hH]
    have himg : present (cnt g T) = T.image g := by
      ext c
      simp [present, cnt, filter_eq_empty_iff]
    by_cases hp : 2 ≤ (present (cnt g T)).card
    · have h2 : 2 ≤ T.card := by rw [himg] at hp; exact hp.trans card_image_le
      rw [ite_eq_left h2, ite_eq_left hp, hs]
      simp only [F, sum_cnt, card_univ]
    · rw [ite_eq_right hp]
      split_ifs with h2
      · -- one group present: no surplus
        have hne : T.Nonempty := card_pos.1 (by omega)
        obtain ⟨j, hj⟩ := hne
        have hall : ∀ v ∈ T, g v = g j := fun v hv => by
          rw [himg] at hp
          exact card_le_one.1 (by omega : (T.image g).card ≤ 1) _ (mem_image_of_mem g hv) _
            (mem_image_of_mem g hj)
        have hz : surplus h T = 0 := by
          unfold surplus callValue avg
          have : ∀ v ∈ T, h (T.erase v) = hG (g j) := fun v hv =>
            h1 _ (card_pos.1 (by rw [card_erase_of_mem hv]; omega)) _
              fun w hw => hall w (mem_of_mem_erase hw)
          rw [h1 T ⟨j, hj⟩ _ hall, sum_congr rfl this, sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul, sub_self]
        rw [hz, zero_div]
      · rfl
  unfold surplusSum
  rw [powerset_univ, sum_congr rfl fun T _ => hterm T, ← sum_filter]
  have hmaps : ∀ T ∈ univ.filter (fun T : Finset V => 2 ≤ (present (cnt g T)).card),
      cnt g T ∈ states g := fun T hT => by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun c => mem_range.2 (Nat.lt_succ_of_le ?_),
      (mem_filter.1 hT).2⟩
    exact card_le_card (filter_subset_filter _ (subset_univ T))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  have hk2 := (mem_filter.1 hk).2
  have hfib : (univ.filter fun T : Finset V => 2 ≤ (present (cnt g T)).card).filter
      (fun T => cnt g T = k) = univ.filter fun T : Finset V => cnt g T = k := by
    ext T
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hk2
  rw [hfib, sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2], sum_const, card_sets,
    nsmul_eq_mul]
  simp only [F, weight]
  push_cast
  ring

/-! ### Being represented -/

omit [Fintype G] in
/-- **Proposition 8 (2).** The sets of m seats that leave the group c without one are C(n − n_c, m) among the
C(n, m) sets of m seats. -/
theorem absent (g : V → G) (c : G) (m : ℕ) :
    ((univ.powersetCard m).filter fun S : Finset V => cnt g S c = 0).card =
        (Fintype.card V - (members g c).card).choose m ∧
      ((univ : Finset V).powersetCard m).card = (Fintype.card V).choose m := by
  refine ⟨?_, by rw [card_powersetCard, card_univ]⟩
  rw [← card_compl, ← card_powersetCard]
  congr 1
  ext S
  simp only [mem_filter, mem_powersetCard, true_and, cnt, card_eq_zero,
    filter_eq_empty_iff, subset_iff, mem_compl, members, mem_univ]
  tauto

/-- A group of two or more is absent less often than a single participant is removed in the sequential
variant of the whole. -/
theorem absent_lt {n a m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hmn : m < n) :
    ((n - a).choose m : ℝ) / (n.choose m : ℝ) < ((n : ℝ) - m) / n := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have h1 : (p + 2 - a).choose (q + 1) ≤ p.choose (q + 1) := Nat.choose_le_choose _ (by omega)
  have h2 : (p + 1).choose (q + 1) = p.choose q + p.choose (q + 1) := Nat.choose_succ_succ _ _
  have h3 : 0 < p.choose q := Nat.choose_pos (by omega)
  have h4 : (p + 1).choose (q + 1) * (p + 2) = (p + 2).choose (q + 1) * (p + 2 - (q + 1)) :=
    Nat.choose_mul_succ_eq (p + 1) (q + 1)
  have h5 : 0 < (p + 2).choose (q + 1) := Nat.choose_pos (by omega)
  have h6 : ((p + 1).choose (q + 1) : ℝ) * (p + 2) =
      (p + 2).choose (q + 1) * (((p + 2 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast h4
  rw [div_lt_div_iff₀ (by exact_mod_cast h5) (by positivity)]
  have h7 : ((p + 2 - a).choose (q + 1) : ℝ) < (p + 1).choose (q + 1) := by
    exact_mod_cast (by omega : (p + 2 - a).choose (q + 1) < (p + 1).choose (q + 1))
  have h8 : (0 : ℝ) < p + 2 := by positivity
  push_cast at h6 ⊢
  nlinarith [mul_lt_mul_of_pos_right h7 h8]

end SeatCount
