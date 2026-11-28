/-
  The chain conjecture of *The rational diagonal on totally tight game forms*
  (`notes/rational-diagonal-totally-tight.md`, Section 7), stated for any
  number of outcomes, and the step from it to the theorem of Section 1.

  Setting as in `NonTight.lean` and `TwoPlayer.lean`: rows are player 1's
  strategies, columns player 2's, and strict preferences are injective
  utilities in ℕ. An order of the outcomes is a list P, best first, without
  repetition and holding every outcome (`IsOrder`); its utility is `ut P`.
  The order P* keeps the top and reverses the rest (`star`).

  * `Works1 g u v`: player 1, with utility u against player 2's v, works:
    every row is refuted by some best reply of player 2. `Works2` is the same
    for player 2. They are the bodies of `RationalDiagonal1` and
    `RationalDiagonal2` (`rd1_of_works1`, `rd2_of_works2`).
  * `ChainFor g`, the chain conjecture for g with player 1 as i: if player 1
    does not force a and player 2 does not force c ≠ a, then for every order
    P with top a and bottom c one of
      (1, P, rev P), (2, rev P, P), (1, P*, rev P), (2, (rev P)*, P)
    works, each written as (tested player, its order, the opponent's order).
  * `theorem_of_chain`: the theorem of Section 1 from the chain, for any
    finite set of at least three outcomes: if the chain holds for g and for
    its transpose (player 2 as i), every non-dictatorial form admits a
    rational diagonal for some player, under a configuration of the chain.
    The proof is the note's, as for three outcomes (`TotallyTight.three_outcomes`).

  * `two_outcomes`: the hypothesis of three outcomes is needed. The stopping
    game `stop2` (player 1 stops with y or passes, player 2 then chooses x
    or y) is totally tight and non-dictatorial, and neither player has a
    rational diagonal.

  Not here: the chain itself for more than three outcomes. The note proves
  it by a reduction to at most seven outcomes and two exact searches; with
  three outcomes it is `TotallyTight.chain`, whose configurations are those
  listed here for P = (a, e, c).
-/

module

public import Mathlib
public import TwoPlayer
public import TotallyTight

@[expose] public section

namespace Chain

open NonTight TwoPlayer

variable {A B X : Type} [DecidableEq X]

/-! ### Orders and configurations -/

/-- An order of the outcomes, best first. -/
def IsOrder (P : List X) : Prop := P.Nodup ∧ ∀ x, x ∈ P

/-- The utility of an order: the best outcome has the largest value. -/
def ut (P : List X) (x : X) : ℕ := P.length - idx P x

/-- P*: the top kept, the rest reversed. -/
def star : List X → List X
  | [] => []
  | a :: t => a :: t.reverse

/-- Player 1 works under (u, v): every row is refuted. -/
def Works1 (g : A → B → X) (u v : X → ℕ) : Prop := ∀ r, ∃ s, BR2 g v r s ∧ ¬ BR1 g u r s

/-- Player 2 works under (u, v): every column is refuted. -/
def Works2 (g : A → B → X) (u v : X → ℕ) : Prop := ∀ s, ∃ r, BR1 g u r s ∧ ¬ BR2 g v r s

lemma ut_injective {P : List X} (hP : ∀ x, x ∈ P) : Injective (ut P) := by
  intro x y h
  have hx := idx_lt P x (hP x)
  have hy := idx_lt P y (hP y)
  unfold ut at h
  exact idx_inj P x y (hP x) (hP y) (by omega)

omit [DecidableEq X] in
lemma mem_reverse_all {P : List X} (hP : ∀ x, x ∈ P) : ∀ x, x ∈ P.reverse :=
  fun x => List.mem_reverse.mpr (hP x)

omit [DecidableEq X] in
lemma mem_star_all {P : List X} (hP : ∀ x, x ∈ P) : ∀ x, x ∈ star P := by
  intro x
  cases P with
  | nil => exact absurd (hP x) (List.not_mem_nil)
  | cons a t =>
    rcases List.mem_cons.mp (hP x) with h | h
    · simp [star, h]
    · simp [star, h]

omit [DecidableEq X] in
lemma rd1_of_works1 {g : A → B → X} {u v : X → ℕ} (hu : Injective u) (hv : Injective v)
    (h : Works1 g u v) : RationalDiagonal1 g := ⟨u, v, hu, hv, h⟩

omit [DecidableEq X] in
lemma rd2_of_works2 {g : A → B → X} {u v : X → ℕ} (hu : Injective u) (hv : Injective v)
    (h : Works2 g u v) : RationalDiagonal2 g := ⟨u, v, hu, hv, h⟩

/-- The four configurations of the chain for an order P. -/
def ChainWorks (g : A → B → X) (P : List X) : Prop :=
  Works1 g (ut P) (ut P.reverse) ∨ Works2 g (ut P) (ut P.reverse) ∨
    Works1 g (ut (star P)) (ut P.reverse) ∨ Works2 g (ut P) (ut (star P.reverse))

/-- **The chain conjecture** for g, with player 1 as i. -/
def ChainFor (g : A → B → X) : Prop :=
  ∀ (P : List X) (a c : X), IsOrder P → P.head? = some a → P.getLast? = some c → a ≠ c →
    (¬ ∃ r, ∀ s, g r s = a) → (¬ ∃ s, ∀ r, g r s = c) → ChainWorks g P

/-- Some configuration of the chain gives a rational diagonal. -/
lemma rd_of_chainWorks {g : A → B → X} {P : List X} (hP : IsOrder P) (h : ChainWorks g P) :
    RationalDiagonal1 g ∨ RationalDiagonal2 g := by
  have i1 := ut_injective hP.2
  have i2 := ut_injective (mem_reverse_all hP.2)
  have i3 := ut_injective (mem_star_all hP.2)
  have i4 := ut_injective (mem_star_all (mem_reverse_all hP.2))
  rcases h with h | h | h | h
  · exact Or.inl (rd1_of_works1 i1 i2 h)
  · exact Or.inr (rd2_of_works2 i1 i2 h)
  · exact Or.inl (rd1_of_works1 i3 i2 h)
  · exact Or.inr (rd2_of_works2 i1 i4 h)

/-! ### Orders with a given top and bottom -/

/-- An order with top a and bottom c, built from a list of all outcomes. -/
def orderTB (allX : List X) (a c : X) : List X :=
  a :: ((allX.dedup.filter fun x => x ≠ a ∧ x ≠ c) ++ [c])

lemma orderTB_spec (allX : List X) (hall : ∀ x, x ∈ allX) {a c : X} (hac : a ≠ c) :
    IsOrder (orderTB allX a c) ∧ (orderTB allX a c).head? = some a ∧
      (orderTB allX a c).getLast? = some c := by
  refine ⟨⟨?_, fun x => ?_⟩, by simp [orderTB], by rw [orderTB, ← List.cons_append, List.getLast?_concat]⟩
  · have hM : (allX.dedup.filter fun x => x ≠ a ∧ x ≠ c).Nodup := (List.nodup_dedup allX).filter _
    rw [orderTB, List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, hM, List.nodup_singleton c, fun x hx y hy => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · simp at h
      · exact hac (List.mem_singleton.mp h)
    · rw [List.mem_singleton.mp hy]
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2.2
  · by_cases hxa : x = a
    · simp [orderTB, hxa]
    by_cases hxc : x = c
    · simp [orderTB, hxc]
    simp [orderTB, hxa, hxc, List.mem_dedup, hall x]

/-! ### The theorem from the chain -/

lemma chainFor_transpose_iff {g : A → B → X} {P : List X} :
    ChainWorks (transpose g) P ↔
      Works2 g (ut P.reverse) (ut P) ∨ Works1 g (ut P.reverse) (ut P) ∨
        Works2 g (ut P.reverse) (ut (star P)) ∨ Works1 g (ut (star P.reverse)) (ut P) :=
  Iff.rfl

/-- **The theorem of Section 1, from the chain.** With finitely many outcomes,
    at least three, if the chain holds for g with either player as i, a
    non-dictatorial form admits a rational diagonal for some player. -/
theorem theorem_of_chain (allX : List X) (hall : ∀ x, x ∈ allX) {g : A → B → X}
    (h1 : ChainFor g) (h2 : ChainFor (transpose g))
    (three : ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hnd1 : ¬ ∀ x, ∃ r, ∀ s, g r s = x) (hnd2 : ¬ ∀ x, ∃ s, ∀ r, g r s = x) :
    RationalDiagonal1 g ∨ RationalDiagonal2 g := by
  push Not at hnd1 hnd2
  obtain ⟨a, ha⟩ := hnd1
  have h1a : ¬ ∃ r, ∀ s, g r s = a := by push Not; exact ha
  by_cases hc : ∃ c, c ≠ a ∧ ¬ ∃ s, ∀ r, g r s = c
  · -- player 1 as i, with top a and bottom c
    obtain ⟨c, hca, h2c⟩ := hc
    obtain ⟨hP, hhead, hlast⟩ := orderTB_spec allX hall hca.symm
    exact rd_of_chainWorks hP (h1 _ a c hP hhead hlast hca.symm h1a h2c)
  · -- player 2 forces every outcome but a; then player 1 forces nothing
    push Not at hc
    obtain ⟨a', ha'⟩ := hnd2
    have h2a : ¬ ∃ s, ∀ r, g r s = a' := by push Not; exact ha'
    have ha'a : a' = a := by
      by_contra hne
      exact h2a (hc a' hne)
    subst ha'a
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := three
    -- two outcomes other than a
    obtain ⟨u, w, hua, hwa, huw⟩ : ∃ u w, u ≠ a' ∧ w ≠ a' ∧ u ≠ w := by
      by_cases hx : x = a'
      · exact ⟨y, z, fun h => hxy (hx.trans h.symm), fun h => hxz (hx.trans h.symm), hyz⟩
      by_cases hy : y = a'
      · exact ⟨x, z, hx, fun h => hyz (hy.trans h.symm), hxz⟩
      · exact ⟨x, y, hx, hy, hxy⟩
    obtain ⟨su, hsu⟩ := hc u hua
    obtain ⟨sw, hsw⟩ := hc w hwa
    have h1none : ∀ t, ¬ ∃ r, ∀ s, g r s = t := by
      rintro t ⟨r, hr⟩
      exact huw ((hsu r).symm.trans ((hr su).trans ((hr sw).symm.trans (hsw r))))
    -- player 2 as i, with top a and bottom u
    obtain ⟨hP, hhead, hlast⟩ := orderTB_spec allX hall hua.symm
    have hw := h2 _ a' u hP hhead hlast hua.symm h2a (h1none u)
    have i1 := ut_injective hP.2
    have i2 := ut_injective (mem_reverse_all hP.2)
    have i3 := ut_injective (mem_star_all hP.2)
    have i4 := ut_injective (mem_star_all (mem_reverse_all hP.2))
    rcases chainFor_transpose_iff.mp hw with h | h | h | h
    · exact Or.inr (rd2_of_works2 i2 i1 h)
    · exact Or.inl (rd1_of_works1 i2 i1 h)
    · exact Or.inr (rd2_of_works2 i2 i3 h)
    · exact Or.inl (rd1_of_works1 i4 i1 h)

/-! ### Two outcomes are not enough -/

/-- The stopping game in which player 1 stops with y or passes, and player 2
    then chooses x or y; x = `true`, y = `false`. -/
def stop2 : Bool → Bool → Bool := fun r s => r && s

lemma stop2_transpose : transpose stop2 = stop2 := by
  funext s r
  simp [transpose, stop2, Bool.and_comm]

lemma not_rd1_stop2 : ¬ RationalDiagonal1 stop2 := by
  rintro ⟨u, v, hu, -, h⟩
  have hne : u true ≠ u false := fun e => absurd (hu _ _ e) (by decide)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- y is better for player 1: the row that stops is always a best reply
    obtain ⟨b, -, hb⟩ := h false
    apply hb
    intro a'
    cases a' <;> cases b <;> simp [stop2]
    omega
  · -- x is better: the row that passes is always a best reply
    obtain ⟨b, -, hb⟩ := h true
    apply hb
    intro a'
    cases a' <;> cases b <;> simp [stop2]
    omega

/-- **With two outcomes the theorem fails.** The stopping game `stop2` is
    totally tight and non-dictatorial, and neither player has a rational
    diagonal. -/
theorem two_outcomes :
    TotallyTight.IsTotallyTight stop2 ∧ (¬ ∀ x, ∃ r, ∀ s, stop2 r s = x) ∧
      (¬ ∀ x, ∃ s, ∀ r, stop2 r s = x) ∧
      ¬ RationalDiagonal1 stop2 ∧ ¬ RationalDiagonal2 stop2 := by
  refine ⟨by unfold TotallyTight.IsTotallyTight stop2; decide, fun h => ?_, fun h => ?_,
    not_rd1_stop2, ?_⟩
  · obtain ⟨r, hr⟩ := h true
    have := hr false
    cases r <;> simp [stop2] at this
  · obtain ⟨s, hs⟩ := h true
    have := hs false
    cases s <;> simp [stop2] at this
  · rw [rd2_iff, stop2_transpose]
    exact not_rd1_stop2

end Chain
