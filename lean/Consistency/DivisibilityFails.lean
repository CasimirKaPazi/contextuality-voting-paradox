/-
  The observer who follows one member and then the next fails divisibility: *A Table of Conflicts by Level and
  Exit* (`notes/consistency/table-of-conflicts.md`, Section 3.5, "What follows for the conflict").

  Savage's P6 asks that, if f is better than g and x is any consequence, the states can be divided into finitely
  many events such that f stays better than g when it is changed to x on any one of them. Let the first member
  find an event A as likely as its complement and the second find it more likely, and let both prefer a to b.
  The observer prefers "a on A, b otherwise" to "a on Aᶜ, b otherwise", by the second member alone. In every
  finite division some event takes from A a part to which the first member gives positive probability, and
  changing the act to b there reverses the preference.

  * `p6_fails`: on any set of states, with finitely additive probabilities (`Charge`), for every strict preference
    that follows the first member, and the second where the first is indifferent. Only acts with the two
    consequences a and b are involved, so the observer is needed as a relation between events only.
  * `lex_p6_fails`: the lexicographic observer of `Consistency/ParetoAlike.lean` on finitely many states, for any
    list of members that starts with these two.

  Not here: that an event like A exists whenever the beliefs differ, which needs Savage's setting.
-/
module

public import Mathlib
public import Consistency.ParetoAlike

@[expose] public section

namespace DivisibilityFails

variable {S : Type*}

/-- A finitely additive measure on all sets of states. -/
structure Charge (P : Set S → ℝ) : Prop where
  nonneg : ∀ E, 0 ≤ P E
  add : ∀ E F, Disjoint E F → P (E ∪ F) = P E + P F

/-- The expected utility of the act with u on E and v otherwise. -/
def bet (P : Set S → ℝ) (u v : ℝ) (E : Set S) : ℝ := P E * u + P Eᶜ * v

namespace Charge

variable {P : Set S → ℝ}

lemma diff (hP : Charge P) (A E : Set S) : P A = P (A \ E) + P (A ∩ E) := by
  rw [← hP.add _ _ (Set.disjoint_sdiff_inter), Set.sdiff_union_inter]

lemma compl (hP : Charge P) (E : Set S) : P E + P Eᶜ = P Set.univ := by
  rw [← hP.add _ _ disjoint_compl_right, Set.union_compl_self]

lemma bet_sub (hP : Charge P) (u v : ℝ) (E F : Set S) :
    bet P u v E - bet P u v F = (P E - P F) * (u - v) := by
  unfold bet
  linear_combination v * hP.compl E - v * hP.compl F

/-- The probability of a part is at most the sum over a finite cover. -/
lemma le_sum (hP : Charge P) {J : Type*} (E : J → Set S) (A : Set S) (s : Finset J) :
    P (A ∩ ⋃ j ∈ s, E j) ≤ ∑ j ∈ s, P (A ∩ E j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hP.add ∅ ∅ (Set.disjoint_empty ∅)
    rw [Set.union_empty] at h
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.inter_empty,
      Finset.sum_empty]
    linarith
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    have h1 := hP.diff (A ∩ (E i ∪ ⋃ j ∈ s, E j)) (E i)
    have h2 : A ∩ (E i ∪ ⋃ j ∈ s, E j) ∩ E i = A ∩ E i := by ext x; simp; tauto
    have h3 := hP.diff (A ∩ ⋃ j ∈ s, E j) (E i)
    have h4 : (A ∩ (E i ∪ ⋃ j ∈ s, E j)) \ E i = (A ∩ ⋃ j ∈ s, E j) \ E i := by
      ext x; simp; tauto
    rw [h2, h4] at h1
    linarith [hP.nonneg ((A ∩ ⋃ j ∈ s, E j) ∩ E i)]

end Charge

/-- **Divisibility fails.** `T E F` says that "a on E, b otherwise" is strictly better than "a on F, b otherwise". -/
theorem p6_fails {P Q : Set S → ℝ} (hP : Charge P) (hQ : Charge Q) {a b a' b' : ℝ} (hab : b < a)
    (hab' : b' < a') {T : Set S → Set S → Prop} (h1 : ∀ E F, bet P a b F < bet P a b E → T E F)
    (h2 : ∀ E F, bet P a b F = bet P a b E → bet Q a' b' F < bet Q a' b' E → T E F)
    (has : ∀ E F, T E F → ¬ T F E) {A : Set S} (hu : 0 < P Set.univ) (hA : P A = P Aᶜ)
    (hA' : Q Aᶜ < Q A) :
    T A Aᶜ ∧ ∀ (J : Type) [Fintype J] (E : J → Set S), (⋃ j, E j) = Set.univ →
      ∃ j, T Aᶜ (A \ E j) ∧ ¬ T (A \ E j) Aᶜ := by
  have hlt : ∀ {R : Set S → ℝ}, Charge R → ∀ {u v : ℝ}, v < u → ∀ {E F : Set S}, R F < R E →
      bet R u v F < bet R u v E := fun hR u v huv E F h => by
    have := hR.bet_sub u v E F
    have := mul_pos (sub_pos.2 h) (sub_pos.2 huv)
    linarith
  refine ⟨h2 _ _ ?_ (hlt hQ hab' hA'), fun J _ E hE => ?_⟩
  · have := hP.bet_sub a b A Aᶜ
    rw [hA, sub_self, zero_mul] at this
    linarith
  have hpos : 0 < P A := by linarith [hP.compl A]
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < P (A ∩ E j) := by
    by_contra hn
    push Not at hn
    have h := hP.le_sum E A Finset.univ
    simp only [Finset.mem_univ, Set.iUnion_true, hE, Set.inter_univ] at h
    linarith [Finset.sum_nonpos hn]
  have h := h1 Aᶜ (A \ E j) (hlt hP hab (by linarith [hP.diff A (E j)]))
  exact ⟨j, h, has _ _ h⟩

/-! ### The lexicographic observer on finitely many states -/

section Finite

open ParetoAlike

variable [Fintype S] [DecidableEq S] {X ι : Type*}

open Classical in
/-- The act with the consequence a on E and b otherwise. -/
noncomputable def act (a b : X) (E : Set S) : S → X := fun s => if s ∈ E then a else b

open Classical in
/-- The weights of a member as a measure. -/
noncomputable def weight (m : Member S X) (E : Set S) : ℝ := ∑ s, if s ∈ E then m.p s else 0

omit [DecidableEq S] in
lemma weight_charge {m : Member S X} (hp : ∀ s, 0 ≤ m.p s) : Charge (weight m) where
  nonneg E := Finset.sum_nonneg fun s _ => by split_ifs; exacts [hp s, le_rfl]
  add E F h := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : s ∈ E
    · have h2 : s ∉ F := fun h2 => Set.disjoint_left.1 h h1 h2
      simp [h1, h2]
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : s ∈ F
      · rw [ite_eq_left h2, ite_eq_left (Set.mem_union_right E h2)]
      · rw [ite_eq_right h2, ite_eq_right fun h3 => h3.elim h1 h2]

omit [DecidableEq S] in
lemma EU_act (m : Member S X) (a b : X) (E : Set S) :
    EU m (act a b E) = bet (weight m) (m.u a) (m.u b) E := by
  unfold EU bet weight act
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ∈ E <;> simp [h]

omit [DecidableEq S] in
/-- **The lexicographic observer fails P6** where the first member finds A as likely as its complement and the
second finds it more likely. -/
theorem lex_p6_fails {m : ι → Member S X} {i j : ι} (L : List ι) (hp : ∀ k s, 0 ≤ (m k).p s) {a b : X}
    (hi : (m i).u b < (m i).u a) (hj : (m j).u b < (m j).u a) {A : Set S}
    (hu : 0 < weight (m i) Set.univ) (hA : weight (m i) A = weight (m i) Aᶜ)
    (hA' : weight (m j) Aᶜ < weight (m j) A) :
    let T := fun E F => LexR (i :: j :: L) m (act a b E) (act a b F) ∧
      ¬ LexR (i :: j :: L) m (act a b F) (act a b E)
    T A Aᶜ ∧ ∀ (J : Type) [Fintype J] (E : J → Set S), (⋃ k, E k) = Set.univ →
      ∃ k, T Aᶜ (A \ E k) ∧ ¬ T (A \ E k) Aᶜ := by
  intro T
  refine p6_fails (T := T) (weight_charge (hp i)) (weight_charge (hp j)) hi hj (fun E F h => ?_)
    (fun E F h h' => ?_) (fun E F h h' => h.2 h'.1) hu hA hA'
  · rw [← EU_act, ← EU_act] at h
    simp only [T, LexR, LexNonneg]
    constructor
    · left; linarith
    · rintro (h3 | ⟨h3, -⟩) <;> linarith
  · rw [← EU_act, ← EU_act] at h h'
    simp only [T, LexR, LexNonneg]
    constructor
    · right; exact ⟨by linarith, Or.inl (by linarith)⟩
    · rintro (h3 | ⟨-, h3 | ⟨h3, -⟩⟩) <;> linarith

end Finite

end DivisibilityFails
