/-
  *Consistency as an Extension Problem* (`notes/consistency/consistency-as-extension.md`), Section 3f: the certificate
  at seven voters for every number of alternatives from four on.

  Setting. Alternatives `α`, a finite set. A ranking is an injective function `α → ℕ`, smaller is better
  (`GibbardMany.Rank`), and an electorate is a multiset of rankings, so that rules are anonymous and the union of two
  electorates is their sum. The conditions are those of `FourAlternatives.lean`: lotteries (`Lot`), the Condorcet winner
  with probability 1 (`CondLot`), and the join inequality (J) (`ConsLot`), for electorates of at most N voters.

  * `lift`: a ranking of four alternatives a, b, c, d is extended by the other alternatives in a fixed order below them,
    and, if wanted, with one of these, z, moved to the top.
  * `star_old`: the electorates p_x and the cycle q of four voters, extended in this way, form the star of
    `FourAlternatives.lean`: p_x has the Condorcet winner x, and its union with q another one.
  * `star_new`: an added alternative z has such an electorate as well: the three voters of p_a with z on top. In the
    union with q the four voters of q rank d above z, so d is the Condorcet winner, as in the union of p_a and q.
  * `lot7_many`: **for every finite set of at least four alternatives no lottery rule on electorates of up to seven voters
    elects the Condorcet winner with probability 1 and satisfies (J)**: it would give every alternative probability 0
    at q.

  Not here: up to how many voters such a rule exists for five and more alternatives; for four it is six
  (`FourAlternativesRules.lean`).
-/
module

public import Mathlib
public import Consistency.FourAlternatives
public import Symmetry.GibbardMany

@[expose] public section

open Finset

namespace ManyAlternatives

open GibbardMany (Rank)

variable {α : Type*}

/-- The number of voters who rank x above y. -/
def pref (p : Multiset (Rank α)) (x y : α) : ℕ := p.countP fun r => r.1 x < r.1 y

/-- x is the Condorcet winner. -/
def CW (p : Multiset (Rank α)) (x : α) : Prop := ∀ y, y ≠ x → pref p y x < pref p x y

/-- A lottery at every electorate of up to N voters. -/
def Lot [Fintype α] (N : ℕ) (L : Multiset (Rank α) → α → ℝ) : Prop :=
  ∀ p, Multiset.card p ≤ N → (∀ x, 0 ≤ L p x) ∧ ∑ x, L p x = 1

/-- The Condorcet winner has probability 1. -/
def CondLot (N : ℕ) (L : Multiset (Rank α) → α → ℝ) : Prop := ∀ p x, Multiset.card p ≤ N → CW p x → L p x = 1

/-- The join inequality (J). -/
def ConsLot (N : ℕ) (L : Multiset (Rank α) → α → ℝ) : Prop :=
  ∀ p q, 0 < Multiset.card p → 0 < Multiset.card q → Multiset.card (p + q) ≤ N → ∀ a, L p a + L q a - 1 ≤ L (p + q) a

lemma pref_add (p q : Multiset (Rank α)) (x y : α) : pref (p + q) x y = pref p x y + pref q x y :=
  Multiset.countP_add _ _ _

/-! ### Four alternatives among many -/

open FourAlternatives (rk)

/-- The cycle of four voters: abcd, bcda, cdab, dabc. -/
def qs : List (Fin 24) := [0, 9, 16, 18]

/-- The three voters of p_a, p_b, p_c, p_d. -/
def ps (x : Fin 4) : List (Fin 24) := (List.finRange 24).filter fun i => 0 < FourAlternatives.p x i

/-- The number of voters of a list who rank k above l. -/
def cnt (s : List (Fin 24)) (k l : Fin 4) : ℕ := s.countP fun i => rk i k < rk i l

lemma ps_length : ∀ x, (ps x).length = 3 := by decide

lemma win_p : ∀ x y, y ≠ x → cnt (ps x) y x < cnt (ps x) x y := by decide

lemma win_pq : ∀ x y, y ≠ x - 1 → cnt (ps x) y (x - 1) + cnt qs y (x - 1) < cnt (ps x) (x - 1) y + cnt qs (x - 1) y := by
  decide

lemma rk_lt : ∀ i k, rk i k < 4 := by decide

lemma rk_inj : ∀ i, Function.Injective (rk i) := by unfold Function.Injective; decide

variable (e : Fin 4 ↪ α) (n : α → ℕ) (hn : Function.Injective n)

open Classical in
/-- The ranks: t first, if there is one, then the four alternatives as in the ranking i, then the rest by n. -/
noncomputable def lev (t : Option α) (i : Fin 24) (x : α) : ℕ :=
  if t = some x then 0 else if h : ∃ k, e k = x then rk i h.choose + 1 else n x + 5

lemma lev_old {t : Option α} (ht : ∀ k, t ≠ some (e k)) (i : Fin 24) (k : Fin 4) : lev e n t i (e k) = rk i k + 1 := by
  have h : ∃ l, e l = e k := ⟨k, rfl⟩
  rw [lev, ite_eq_right (ht k), dite_eq_left h, e.injective h.choose_spec]

lemma lev_new {t : Option α} {x : α} (ht : t ≠ some x) (hx : ∀ k, e k ≠ x) (i : Fin 24) : lev e n t i x = n x + 5 := by
  rw [lev, ite_eq_right ht, dite_eq_right (by simpa using hx)]

lemma lev_top (x : α) (i : Fin 24) : lev e n (some x) i x = 0 := by simp [lev]

include hn in
lemma lev_inj {t : Option α} (ht : ∀ k, t ≠ some (e k)) (i : Fin 24) : Function.Injective (lev e n t i) := by
  have key : ∀ x, (t = some x ∧ lev e n t i x = 0) ∨ (∃ k, e k = x ∧ lev e n t i x = rk i k + 1) ∨
      lev e n t i x = n x + 5 := fun x => by
    by_cases h1 : t = some x
    · left; exact ⟨h1, by rw [lev, ite_eq_left h1]⟩
    by_cases h2 : ∃ k, e k = x
    · obtain ⟨k, rfl⟩ := h2
      right; left; exact ⟨k, rfl, lev_old e n ht i k⟩
    · right; right; exact lev_new e n h1 (by simpa using h2) i
  intro x y h
  rcases key x with ⟨a, b⟩ | ⟨k, rfl, b⟩ | b <;> rcases key y with ⟨a', b'⟩ | ⟨l, rfl, b'⟩ | b'
  · exact Option.some.inj (a.symm.trans a')
  · omega
  · omega
  · omega
  · rw [rk_inj i (by omega : rk i k = rk i l)]
  · have := rk_lt i k; omega
  · omega
  · have := rk_lt i l; omega
  · exact hn (by omega)

/-- The extended ranking. -/
noncomputable def lift {t : Option α} (ht : ∀ k, t ≠ some (e k)) (i : Fin 24) : Rank α :=
  ⟨lev e n t i, lev_inj e n hn ht i⟩

/-- The extended electorate. -/
noncomputable def el {t : Option α} (ht : ∀ k, t ≠ some (e k)) (s : List (Fin 24)) : Multiset (Rank α) :=
  ((s.map (lift e n hn ht) : List (Rank α)) : Multiset (Rank α))

variable {e n}

lemma card_el {t : Option α} (ht : ∀ k, t ≠ some (e k)) (s : List (Fin 24)) :
    Multiset.card (el e n hn ht s) = s.length := by simp [el]

lemma pref_el {t : Option α} (ht : ∀ k, t ≠ some (e k)) (s : List (Fin 24)) (x y : α) :
    pref (el e n hn ht s) x y = s.countP fun i => lev e n t i x < lev e n t i y := by
  simp only [pref, el, Multiset.coe_countP, List.countP_map]
  rfl

lemma pref_old {t : Option α} (ht : ∀ k, t ≠ some (e k)) (s : List (Fin 24)) (k l : Fin 4) :
    pref (el e n hn ht s) (e k) (e l) = cnt s k l := by
  rw [pref_el, cnt]
  refine List.countP_congr fun i _ => ?_
  simp [lev_old e n ht]

/-- All rank x above y. -/
lemma pref_all {t : Option α} (ht : ∀ k, t ≠ some (e k)) (s : List (Fin 24)) {x y : α}
    (h : ∀ i, lev e n t i x < lev e n t i y) :
    pref (el e n hn ht s) x y = s.length ∧ pref (el e n hn ht s) y x = 0 := by
  rw [pref_el, pref_el]
  exact ⟨List.countP_eq_length.2 fun i _ => by simpa using h i,
    List.countP_eq_zero.2 fun i _ => by simpa using (h i).le⟩

lemma old_new {t : Option α} (ht : ∀ k, t ≠ some (e k)) {y : α} (hy : ∀ k, e k ≠ y) (hty : t ≠ some y) (k : Fin 4)
    (i : Fin 24) : lev e n t i (e k) < lev e n t i y := by
  rw [lev_old e n ht, lev_new e n hty hy]
  have := rk_lt i k
  omega

lemma none_ne : ∀ k, (none : Option α) ≠ some (e k) := fun _ => by simp

/-- The star at the four alternatives. -/
lemma star_old (x : Fin 4) : CW (el e n hn none_ne (ps x)) (e x) ∧
    CW (el e n hn none_ne (ps x) + el e n hn none_ne qs) (e (x - 1)) := by
  constructor <;> intro y hy <;> by_cases h : ∃ l, e l = y
  · obtain ⟨l, rfl⟩ := h
    rw [pref_old, pref_old]
    exact win_p x l fun h => hy (by rw [h])
  · obtain ⟨a, b⟩ := pref_all hn none_ne (ps x) (old_new (n := n) none_ne (by simpa using h) (by simp) x)
    rw [a, b, ps_length]
    omega
  · obtain ⟨l, rfl⟩ := h
    simp only [pref_add, pref_old]
    exact win_pq x l fun h => hy (by rw [h])
  · obtain ⟨a, b⟩ := pref_all hn none_ne (ps x) (old_new (n := n) none_ne (by simpa using h) (by simp) (x - 1))
    obtain ⟨a', b'⟩ := pref_all hn none_ne qs (old_new (n := n) none_ne (by simpa using h) (by simp) (x - 1))
    rw [pref_add, pref_add, a, b, a', b', ps_length]
    omega

/-- The star at an added alternative. -/
lemma star_new {z : α} (hz : ∀ k, (some z : Option α) ≠ some (e k)) : CW (el e n hn hz (ps 0)) z ∧
    CW (el e n hn hz (ps 0) + el e n hn none_ne qs) (e 3) := by
  have hz' : ∀ k, e k ≠ z := fun k h => hz k (by rw [h])
  have top : ∀ y, y ≠ z → ∀ i, lev e n (some z) i z < lev e n (some z) i y := fun y hy i => by
    have := (lev_inj e n hn hz i).ne hy
    rw [lev_top] at this ⊢
    omega
  constructor <;> intro y hy
  · obtain ⟨a, b⟩ := pref_all hn hz (ps 0) (top y hy)
    rw [a, b, ps_length]
    omega
  by_cases h : ∃ l, e l = y
  · obtain ⟨l, rfl⟩ := h
    simp only [pref_add, pref_old]
    exact win_pq 0 l fun h => hy (by rw [h]; rfl)
  obtain ⟨a', b'⟩ := pref_all hn none_ne qs (old_new (n := n) none_ne (by simpa using h) (by simp) 3)
  have hq : qs.length = 4 := rfl
  by_cases hyz : y = z
  · subst hyz
    obtain ⟨a, b⟩ := pref_all hn hz (ps 0) (top (e 3) (hz' 3))
    rw [pref_add, pref_add, a, b, a', b', ps_length]
    omega
  · obtain ⟨a, b⟩ := pref_all hn hz (ps 0) (old_new (n := n) hz (by simpa using h) (by simpa using Ne.symm hyz) 3)
    rw [pref_add, pref_add, a, b, a', b', ps_length]
    omega

/-- **Seven voters, every number of alternatives from four on**: no lottery rule elects the Condorcet winner with
probability 1 and satisfies the join inequality. -/
theorem lot7_many [Fintype α] (h4 : 4 ≤ Fintype.card α) :
    ¬ ∃ L : Multiset (Rank α) → α → ℝ, Lot 7 L ∧ CondLot 7 L ∧ ConsLot 7 L := by
  rintro ⟨L, hL, hC, hJ⟩
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using h4)
  obtain ⟨n, hn⟩ : ∃ n : α → ℕ, Function.Injective n :=
    ⟨fun x => (Fintype.equivFin α x).val, Fin.val_injective.comp (Fintype.equivFin α).injective⟩
  set q := el e n hn none_ne qs with hq
  have cq : Multiset.card q = 4 := card_el hn none_ne qs
  -- a witness with the winner x, whose union with q has another winner, forces probability 0 at x
  have zero : ∀ (p : Multiset (Rank α)) (x w : α), Multiset.card p = 3 → CW p x → CW (p + q) w → x ≠ w → L q x ≤ 0 := by
    intro p x w cp h1 h2 hne
    have c7 : Multiset.card (p + q) = 7 := by rw [Multiset.card_add, cp, cq]
    have a := hJ p q (by omega) (by omega) c7.le x
    rw [hC p x (by omega) h1] at a
    obtain ⟨b, s⟩ := hL (p + q) c7.le
    have c := hC (p + q) w c7.le h2
    classical
    have d : L (p + q) x + L (p + q) w ≤ ∑ y, L (p + q) y := by
      rw [← sum_pair hne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => b y
    linarith
  have all : ∀ x, L q x ≤ 0 := fun x => by
    by_cases h : ∃ k, e k = x
    · obtain ⟨k, rfl⟩ := h
      exact zero _ _ _ ((card_el hn none_ne _).trans (ps_length k)) (star_old hn k).1 (star_old hn k).2
        fun h => FourAlternatives.sub_one_ne k (e.injective h)
    · have hz : ∀ k, (some x : Option α) ≠ some (e k) := fun k h' => h ⟨k, (Option.some.inj h').symm⟩
      exact zero _ _ _ ((card_el hn hz _).trans (ps_length 0)) (star_new hn hz).1 (star_new hn hz).2
        fun h' => h ⟨3, h'.symm⟩
  have := (hL q (by omega)).2
  have := sum_nonpos fun x (_ : x ∈ (univ : Finset α)) => all x
  linarith

end ManyAlternatives
