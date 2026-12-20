/-
  Removing one voter at a tie: *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9, "Removing voters instead"),
  Proposition 21 (c), for profiles of strict rankings.

  * `Removal p q`: the maximal lottery of every profile that arises from p by removing one voter is
    unique, and q is the mean of these lotteries over the voters.
  * `after_removal`: an even number of voters leaves an odd one, so a maximal lottery found after
    the removal is the only one (`MaximalLotteries.prop7c_profile`).
  * `full_tie`: at a full tie, removing a voter elects the last candidate of that voter's ballot.
  * `leaves_maximal`: at bac, acb, abc, cba the removal gives (7/12, 1/3, 1/12), although no maximal
    lottery gives c anything.
  * `clones_fail`: at bac, cba, bac, acb, acb, bac, cab, cba the maximal lottery is (1/3, 1/3, 1/3)
    and the only one. With a replaced by the tied clones a and d the profile is a tie, and the
    removal gives a and d together 12/35, and b and c 23/70 each.
-/
module

public import Mathlib
public import Symmetry.MaximalLotteries

@[expose] public section

open Finset

namespace RemovalExamples

open EqualityVA MaximalLotteries ClonesMaximal

variable {m : ℕ}

/-- The profile p of n voters without the voter i. -/
def others {n : ℕ} (p : List (List (Fin m))) (i : Fin n) : Multiset (List (Fin m)) :=
  ↑(p.eraseIdx i.val)

/-- For a profile of n voters: the mean, over the voters, of the maximal lottery of the others. -/
def Removal (n : ℕ) (p : List (List (Fin m))) (q : Fin m → ℝ) : Prop :=
  p.length = n ∧ ∃ π : Fin n → Fin m → ℝ,
    (∀ (i : Fin n) (σ : Fin m → ℝ), IsMaxLot (others p i) σ ↔ σ = π i) ∧
      ∀ a, q a = (∑ i, π i a) / n

/-- Whole-number weights that give a maximal lottery. -/
lemma maxLot_of {p : Multiset (List (Fin m))} {w : Fin m → ℤ} {D : ℤ} (hD : 0 < D)
    (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = D) (h2 : ∀ b, 0 ≤ ∑ a, w a * margZ p a b) :
    IsMaxLot p fun a => (w a : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨fun a => div_nonneg (by exact_mod_cast h0 a) hD'.le, ?_, fun b => ?_⟩
  · rw [← sum_div, div_eq_one_iff_eq hD'.ne']
    exact_mod_cast h1
  · have e : ∑ a, (w a : ℝ) / D * (margZ p a b : ℝ) = ((∑ a, w a * margZ p a b : ℤ) : ℝ) / D := by
      push_cast
      rw [sum_div]
      exact sum_congr rfl fun a _ => by ring
    exact e ▸ div_nonneg (by exact_mod_cast h2 b) hD'.le

/-- With an even number of voters, a maximal lottery found after a removal is the only one. -/
theorem after_removal {n : ℕ} {p : List (List (Fin m))} (hn : p.length = n)
    (hp : ∀ b ∈ p, ValidB b) (he : Even n) (i : Fin n) {π : Fin m → ℝ}
    (hπ : IsMaxLot (others p i) π) (σ : Fin m → ℝ) : IsMaxLot (others p i) σ ↔ σ = π := by
  refine ⟨fun h => prop7c_profile (fun b hb => hp b ?_) ?_ h hπ, fun h => h ▸ hπ⟩
  · exact List.mem_of_mem_eraseIdx (Multiset.mem_coe.1 hb)
  · have hi := i.2
    rw [others, Multiset.coe_card, List.length_eraseIdx_of_lt (hn ▸ hi), hn]
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩

/-- The removal from tables of whole-number weights, one for each voter. -/
theorem removal_of {n : ℕ} {p : List (List (Fin m))} (hn : p.length = n)
    (hp : ∀ b ∈ p, ValidB b) (he : Even n) (w : Fin n → Fin m → ℤ) (D : Fin n → ℤ)
    (hD : ∀ i, 0 < D i) (h0 : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = D i)
    (h2 : ∀ i b, 0 ≤ ∑ a, w i a * margZ (others p i) a b) :
    Removal n p fun a => (∑ i, (w i a : ℝ) / D i) / n :=
  ⟨hn, fun i a => (w i a : ℝ) / D i,
    fun i σ => after_removal hn hp he i (maxLot_of (hD i) (h0 i) (h1 i) (h2 i)) σ, fun _ => rfl⟩

/-- **At a full tie** the removal of a voter elects the last candidate of the ballot removed. -/
theorem full_tie {p : Multiset (List (Fin m))} (hp : ValidP p) (h0 : ∀ x y, margZ p x y = 0)
    {b : List (Fin m)} (hb : b ∈ p) {l : Fin m} (hl : ∀ y, y ≠ l → above b y l)
    (σ : Fin m → ℝ) : IsMaxLot (p.erase b) σ ↔ σ = Pi.single l 1 := by
  have hm : ∀ x y, margZ (p.erase b) x y = -term b x y := fun x y => by
    have h := h0 x y
    rw [← Multiset.cons_erase hb, MaximalLotteries.margZ_eq, Multiset.map_cons, Multiset.sum_cons,
      ← MaximalLotteries.margZ_eq] at h
    linarith
  have ht : ∀ y, y ≠ l → term b y l = 1 := fun y hy => by simp [term, hl y hy]
  have htl : term b l l = 0 := by have := term_skew (hp b hb) l l; omega
  constructor
  · rintro ⟨n0, n1, n2⟩
    have h := n2 l
    have e : ∑ a, σ a * (margZ (p.erase b) a l : ℝ) = -∑ a ∈ univ.erase l, σ a := by
      rw [← add_sum_erase _ _ (mem_univ l), hm, htl, ← sum_neg_distrib]
      simp only [neg_zero, Int.cast_zero, mul_zero, zero_add]
      refine sum_congr rfl fun a ha => ?_
      rw [hm, ht a (ne_of_mem_erase ha)]; push_cast; ring
    have hs : ∑ a ∈ univ.erase l, σ a = 0 :=
      le_antisymm (by have h' := e ▸ h; linarith) (sum_nonneg fun a _ => n0 a)
    have hz := (sum_eq_zero_iff_of_nonneg fun a _ => n0 a).1 hs
    funext a
    by_cases ha : a = l
    · subst ha
      rw [← add_sum_erase _ _ (mem_univ a), hs, add_zero] at n1
      simpa using n1
    · rw [hz a (mem_erase.2 ⟨ha, mem_univ a⟩)]; simp [ha]
  · rintro rfl
    refine ⟨fun a => ?_, by simp, fun y => ?_⟩
    · by_cases ha : a = l
      · subst ha; simp
      · simp [ha]
    · simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      rw [hm, term_skew (hp b hb)]
      by_cases hy : y = l
      · subst hy; simp [htl]
      · simp [ht y hy]

/-! ### The removal leaves the maximal lotteries -/

/-- bac, acb, abc, cba, with a = 0, b = 1, c = 2. -/
def P₁ : List (List (Fin 3)) := [[1, 0, 2], [0, 2, 1], [0, 1, 2], [2, 1, 0]]

theorem leaves_maximal : Removal 4 P₁ ![7 / 12, 1 / 3, 1 / 12] ∧
    (∀ σ, IsMaxLot (P₁ : Multiset (List (Fin 3))) σ → σ 2 = 0) ∧
      ¬IsMaxLot (P₁ : Multiset (List (Fin 3))) ![7 / 12, 1 / 3, 1 / 12] := by
  have hc : ∀ σ, IsMaxLot (P₁ : Multiset (List (Fin 3))) σ → σ 2 = 0 := by
    rintro σ ⟨h0, -, h2⟩
    have h := h2 0
    have e : ∀ a, margZ (P₁ : Multiset (List (Fin 3))) a 0 = ![0, 0, -2] a := by decide +kernel
    rw [Fin.sum_univ_three] at h
    simp only [e] at h
    simp at h
    linarith [h0 2]
  refine ⟨?_, hc, fun h => by have := hc _ h; norm_num at this⟩
  have h := removal_of (p := P₁) (n := 4) rfl (by decide +kernel) (by decide)
    ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1], ![1, 0, 0]] ![1, 1, 3, 1] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  convert h using 1
  funext a
  fin_cases a <;> simp [Fin.sum_univ_succ] <;> norm_num

/-! ### The removal is not independent of clones -/

/-- bac, cba, bac, acb, acb, bac, cab, cba. -/
def P₂ : List (List (Fin 3)) :=
  [[1, 0, 2], [2, 1, 0], [1, 0, 2], [0, 2, 1], [0, 2, 1], [1, 0, 2], [2, 0, 1], [2, 1, 0]]

/-- The same with a replaced by a and d = 3: badc, cbad, bdac, adcb, dacb, badc, cdab, cbda. -/
def P₃ : List (List (Fin 4)) :=
  [[1, 0, 3, 2], [2, 1, 0, 3], [1, 3, 0, 2], [0, 3, 2, 1], [3, 0, 2, 1], [1, 0, 3, 2],
    [2, 3, 0, 1], [2, 1, 3, 0]]

/-- In every ballot of P₃ the clones a and d stand together in the place of a in P₂, and they tie. -/
theorem P₃_clones :
    (∀ i : Fin 8, ∀ x y : Fin 3, above (P₃.getD i []) x.castSucc y.castSucc = above (P₂.getD i []) x y) ∧
      (∀ i : Fin 8, ∀ x : Fin 3, x ≠ 0 →
        above (P₃.getD i []) 3 x.castSucc = above (P₂.getD i []) 0 x ∧
          above (P₃.getD i []) x.castSucc 3 = above (P₂.getD i []) x 0) ∧
      margZ (P₃ : Multiset (List (Fin 4))) 0 3 = 0 := by
  decide +kernel

theorem clones_fail :
    (∀ σ, IsMaxLot (P₂ : Multiset (List (Fin 3))) σ ↔ σ = fun _ => 1 / 3) ∧
      IsMaxLot (P₃ : Multiset (List (Fin 4))) ![1 / 3, 1 / 3, 1 / 3, 0] ∧
      IsMaxLot (P₃ : Multiset (List (Fin 4))) ![0, 1 / 3, 1 / 3, 1 / 3] ∧
      Removal 8 P₃ ![1 / 7, 23 / 70, 23 / 70, 1 / 5] ∧ (1 / 7 + 1 / 5 : ℝ) = 12 / 35 := by
  refine ⟨fun σ => ⟨?_, ?_⟩, ?_, ?_, ?_, by norm_num⟩
  · rintro ⟨-, h1, h2⟩
    have e : ∀ a b, margZ (P₂ : Multiset (List (Fin 3))) a b =
        ![![0, -2, 2], ![2, 0, -2], ![-2, 2, 0]] a b := by decide +kernel
    have a0 := h2 0
    have a1 := h2 1
    have a2 := h2 2
    rw [Fin.sum_univ_three] at h1 a0 a1 a2
    simp only [e] at a0 a1 a2
    simp at a0 a1 a2
    funext a
    fin_cases a <;> simp <;> linarith
  · rintro rfl
    have h := maxLot_of (p := (P₂ : Multiset (List (Fin 3)))) (w := fun _ => 1) (D := 3) (by decide)
      (by decide) (by decide) (by decide +kernel)
    convert h using 1
    funext a; simp
  · have h := maxLot_of (p := (P₃ : Multiset (List (Fin 4)))) (w := ![1, 1, 1, 0]) (D := 3)
      (by decide) (by decide) (by decide) (by decide +kernel)
    convert h using 1
    funext a; fin_cases a <;> simp
  · have h := maxLot_of (p := (P₃ : Multiset (List (Fin 4)))) (w := ![0, 1, 1, 1]) (D := 3)
      (by decide) (by decide) (by decide) (by decide +kernel)
    convert h using 1
    funext a; fin_cases a <;> simp
  · have h := removal_of (p := P₃) (n := 8) rfl (by decide +kernel) (by decide)
      ![![0, 1, 1, 3], ![0, 3, 1, 1], ![3, 1, 1, 0], ![0, 1, 3, 1], ![1, 1, 3, 0], ![0, 1, 1, 3],
        ![1, 3, 3, 0], ![1, 3, 1, 0]] ![5, 5, 5, 5, 5, 5, 7, 5] (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    convert h using 1
    funext a
    fin_cases a <;> simp [Fin.sum_univ_succ] <;> norm_num

end RemovalExamples
