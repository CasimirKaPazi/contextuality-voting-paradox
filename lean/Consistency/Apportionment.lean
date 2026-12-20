/-
  Quota and the population paradox in apportionment: the combinatorial statements behind the
  placement of Balinski and Young's conflict at level 1 in *A Table of Conflicts by Level and
  Exit* (`notes/consistency/table-of-conflicts.md`, Section 3.3).

  Setting. States `ι`, populations `p : ι → ℕ`, a house of `h` seats, an apportionment
  `a : ι → ℕ`. With T the total population, state i has the quota h · p i / T.
  * `Quota h p a`: the seats add up to h and every a i lies strictly between the quota less one
    and the quota plus one, which says that a i is the quota rounded down or up.
  * `OrderPres p a`: a state with a larger population has no fewer seats.
  * `Paradox p a p' a' i j`: between a at p and a' at p', the population of i has not fallen,
    that of j has not risen, one of the two has changed, and yet i has lost seats and j has
    gained. This is the narrowest of the definitions in use: it is a population paradox in the
    sense of Balinski and Young (1982), where the ratio of the two populations is compared, and
    in the sense of Gölz, Peters and Procaccia (2024). The theorems below find paradoxes, so
    they are stated in their strongest form.

  Results.
  * `orderPres_of_symmetric`: a rule that commutes with the permutations of the states and
    shows no paradox between a population and the same population with two states exchanged
    gives a larger state no fewer seats. This is where the order condition comes from in
    Balinski and Young's setting.
  * `two_populations`: for 4 + k states and h = k + c + 4 seats with c ≥ 3 there are two
    populations `pop c` and `pop' c` such that every two apportionments within quota that
    respect the order of the populations show a paradox, between the first and the fourth
    state. So the context of these two populations has no admissible joint value. The first
    four states have, in units of 31 and of 39, the populations 120 (c + 2) + 1, 81, 80, 78
    and 120 (c + 1) − 1, 239, 60, 62; the others have 120 in both.
  * `star`: five states and ten seats, without the order condition (after Gölz, Peters and
    Procaccia 2024, Theorem 1, whose populations are changed by one unit so that the paradoxes
    are of the narrow kind). For every apportionment a within quota at `popA` there is one of
    the ten populations `popB m`, `popC j k` at which every apportionment within quota shows a
    paradox with a. So in every family of distributions with the same marginal at `popA`, each
    value at `popA` has probability zero: there is no empirical model.

  The star is written out in the frame of `Scenarios.lean`, with `Level1` as the conclusion, in
  `StarScenario.lean`. Not here: the same for the two populations, where the theorem is the
  content, since the one context has no admissible value. Nor the computations of the note for four
  states without the order condition (`scripts/contextuality/apportionment_levels.py`).
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace Apportionment

variable {ι : Type*} [Fintype ι]

/-- The apportionment a of h seats is within quota at the populations p. -/
def Quota (h : ℕ) (p a : ι → ℕ) : Prop :=
  ∑ i, a i = h ∧ ∀ i, a i * ∑ j, p j < h * p i + ∑ j, p j ∧ h * p i < (a i + 1) * ∑ j, p j

/-- A state with a larger population has no fewer seats. -/
def OrderPres (p a : ι → ℕ) : Prop := ∀ i j, p j < p i → a j ≤ a i

/-- A population paradox in the narrow sense: i has not shrunk, j has not grown, one of them has
changed, i has lost seats and j has gained. -/
def Paradox (p a p' a' : ι → ℕ) (i j : ι) : Prop :=
  p i ≤ p' i ∧ p' j ≤ p j ∧ (p i < p' i ∨ p' j < p j) ∧ a' i < a i ∧ a j < a' j

/-- With a total of D · h, the quota condition reads in units of D. -/
lemma Quota.units {h D : ℕ} {p a : ι → ℕ} (hT : ∑ j, p j = D * h)
    (hq : Quota h p a) (i : ι) : a i * D < p i + D ∧ p i < (a i + 1) * D := by
  obtain ⟨h1, h2⟩ := hq.2 i
  rw [hT] at h1 h2
  constructor
  · have : h * (a i * D) < h * (p i + D) := by
      calc h * (a i * D) = a i * (D * h) := by ring
        _ < h * p i + D * h := h1
        _ = h * (p i + D) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  · have : h * p i < h * ((a i + 1) * D) := by
      calc h * p i < (a i + 1) * (D * h) := h2
        _ = h * ((a i + 1) * D) := by ring
    exact Nat.lt_of_mul_lt_mul_left this

/-! ### The order condition from symmetry -/

omit [Fintype ι] in
/-- A rule that commutes with the permutations of the states and shows no paradox gives a larger
state no fewer seats. Only the pairs of a population and one of its transpositions are used. -/
theorem orderPres_of_symmetric [DecidableEq ι] (f : (ι → ℕ) → ι → ℕ)
    (hsym : ∀ p (σ : Equiv.Perm ι), f (p ∘ σ) = f p ∘ σ)
    (hmono : ∀ p (σ : Equiv.Perm ι) i j, ¬ Paradox p (f p) (p ∘ σ) (f (p ∘ σ)) i j) (p : ι → ℕ) :
    OrderPres p (f p) := by
  intro i j hlt
  by_contra hc
  push Not at hc
  refine hmono p (Equiv.swap i j) j i ?_
  rw [hsym]
  simp only [Paradox, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact ⟨hlt.le, hlt.le, Or.inl hlt, hc, hc⟩

/-! ### Two populations with the order condition -/

section two

variable {κ : Type*} [Fintype κ]

/-- The first population: 31 times (120 (c + 2) + 1, 81, 80, 78) and 120 for every further
state. -/
def pop (c : ℕ) : Fin 4 ⊕ κ → ℕ :=
  Sum.elim ![31 * (120 * (c + 2) + 1), 31 * 81, 31 * 80, 31 * 78] (fun _ => 31 * 120)

/-- The second population: 39 times (120 (c + 1) − 1, 239, 60, 62) and 120 for every further
state. -/
def pop' (c : ℕ) : Fin 4 ⊕ κ → ℕ :=
  Sum.elim ![39 * (120 * c + 119), 39 * 239, 39 * 60, 39 * 62] (fun _ => 39 * 120)

lemma sum_pop (c : ℕ) : ∑ i, pop (κ := κ) c i = 3720 * (Fintype.card κ + c + 4) := by
  simp [pop, Fintype.sum_sum_type, Fin.sum_univ_four]
  ring

lemma sum_pop' (c : ℕ) : ∑ i, pop' (κ := κ) c i = 4680 * (Fintype.card κ + c + 4) := by
  simp [pop', Fintype.sum_sum_type, Fin.sum_univ_four]
  ring

/-- The seats of the first four states when every further state has exactly one. -/
lemma sum_four {a : Fin 4 ⊕ κ → ℕ} {h : ℕ} (hs : ∑ i, a i = h) (h1 : ∀ k, a (Sum.inr k) = 1) :
    a (Sum.inl 0) + a (Sum.inl 1) + a (Sum.inl 2) + a (Sum.inl 3) + Fintype.card κ = h := by
  rw [← hs, Fintype.sum_sum_type, Fin.sum_univ_four, Finset.sum_congr rfl (fun k _ => h1 k)]
  simp

/-- **Two populations.** With 4 + k states and k + c + 4 seats, c ≥ 3, every apportionment
within quota at `pop c` that respects the order of the populations and every such apportionment
at `pop' c` show a paradox: the first state has grown and loses, the fourth has not grown and
gains. -/
theorem two_populations {c : ℕ} (hc : 3 ≤ c) {a b : Fin 4 ⊕ κ → ℕ}
    (ha : Quota (Fintype.card κ + c + 4) (pop c) a) (hao : OrderPres (pop c) a)
    (hb : Quota (Fintype.card κ + c + 4) (pop' c) b) (hbo : OrderPres (pop' c) b) :
    Paradox (pop c) a (pop' c) b (Sum.inl 0) (Sum.inl 3) := by
  have ua := ha.units (sum_pop c)
  have ub := hb.units (sum_pop' c)
  have a0 := ua (Sum.inl 0)
  have a1 := ua (Sum.inl 1)
  have a2 := ua (Sum.inl 2)
  have a3 := ua (Sum.inl 3)
  have b0 := ub (Sum.inl 0)
  have b1 := ub (Sum.inl 1)
  have ak : ∀ k, a (Sum.inr k) = 1 := by
    intro k
    have := ua (Sum.inr k)
    simp only [pop, Sum.elim_inr] at this
    omega
  have bk : ∀ k, b (Sum.inr k) = 1 := by
    intro k
    have := ub (Sum.inr k)
    simp only [pop', Sum.elim_inr] at this
    omega
  have sa := sum_four ha.1 ak
  have sb := sum_four hb.1 bk
  have o31 : a (Sum.inl 3) ≤ a (Sum.inl 1) := hao _ _ (by simp [pop])
  have o32 : a (Sum.inl 3) ≤ a (Sum.inl 2) := hao _ _ (by simp [pop])
  have o23 : b (Sum.inl 2) ≤ b (Sum.inl 3) := hbo _ _ (by simp [pop'])
  simp [pop] at a0 a1 a2 a3
  simp [pop'] at b0 b1
  simp only [Paradox, pop, pop', Sum.elim_inl]
  simp
  omega

end two

/-! ### Five states and ten seats without the order condition -/

/-- The population at the centre: one large state and four equal small ones. -/
def popA : Fin 5 → ℕ := ![824, 44, 44, 44, 44]

/-- The large state has grown by one and the small state m has grown to 222. -/
def popB (m : Fin 5) : Fin 5 → ℕ := fun i => if i = 0 then 825 else if i = m then 222 else 44

/-- The large state has shrunk by one and the small states other than j and k have shrunk
to 1. -/
def popC (j k : Fin 5) : Fin 5 → ℕ :=
  fun i => if i = 0 then 823 else if i = j ∨ i = k then 44 else 1

/-- The large state with nine seats and the tenth at m: excluded by `popB m`. -/
lemma blockB (m : Fin 5) (hm : m ≠ 0) {a : Fin 5 → ℕ} (ha0 : a 0 = 9)
    (hz : ∀ i, i ≠ 0 → i ≠ m → a i = 0) {b : Fin 5 → ℕ} (hb : Quota 10 (popB m) b) :
    ∃ i j, Paradox popA a (popB m) b i j := by
  obtain ⟨hs, hq⟩ := hb
  have q0 := hq 0
  have qm := hq m
  rw [Fin.sum_univ_five] at hs
  have z1 := hz 1
  have z2 := hz 2
  have z3 := hz 3
  have z4 := hz 4
  fin_cases m <;> simp [popB, Fin.sum_univ_five] at q0 qm hm z1 z2 z3 z4
  · have : 1 ≤ b 2 ∨ 1 ≤ b 3 ∨ 1 ≤ b 4 := by omega
    rcases this with h | h | h
    · exact ⟨0, 2, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 3, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 4, by simp [Paradox, popA, popB]; omega⟩
  · have : 1 ≤ b 1 ∨ 1 ≤ b 3 ∨ 1 ≤ b 4 := by omega
    rcases this with h | h | h
    · exact ⟨0, 1, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 3, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 4, by simp [Paradox, popA, popB]; omega⟩
  · have : 1 ≤ b 1 ∨ 1 ≤ b 2 ∨ 1 ≤ b 4 := by omega
    rcases this with h | h | h
    · exact ⟨0, 1, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 2, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 4, by simp [Paradox, popA, popB]; omega⟩
  · have : 1 ≤ b 1 ∨ 1 ≤ b 2 ∨ 1 ≤ b 3 := by omega
    rcases this with h | h | h
    · exact ⟨0, 1, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 2, by simp [Paradox, popA, popB]; omega⟩
    · exact ⟨0, 3, by simp [Paradox, popA, popB]; omega⟩

/-- The large state with eight seats and the other two at j and k: excluded by `popC j k`. -/
lemma blockC (j k : Fin 5) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) {a : Fin 5 → ℕ}
    (ha0 : a 0 = 8) (haj : a j = 1) (hak : a k = 1) {b : Fin 5 → ℕ}
    (hb : Quota 10 (popC j k) b) : ∃ i i', Paradox popA a (popC j k) b i i' := by
  obtain ⟨hs, hq⟩ := hb
  have q0 := hq 0
  rw [Fin.sum_univ_five] at hs
  have key : b j = 0 ∨ b k = 0 := by
    fin_cases j <;> fin_cases k <;> simp [popC, Fin.sum_univ_five] at q0 hj hk hjk ⊢ <;> omega
  have hb0 : 9 ≤ b 0 := by
    fin_cases j <;> fin_cases k <;> simp [popC, Fin.sum_univ_five] at q0 hj hk hjk ⊢ <;> omega
  have pj : popA j = 44 := by fin_cases j <;> simp [popA] at hj ⊢
  have pk : popA k = 44 := by fin_cases k <;> simp [popA] at hk ⊢
  rcases key with h | h
  · refine ⟨j, 0, ?_⟩
    simp [Paradox, popA, popC, hj]
    rw [show (![824, 44, 44, 44, 44] : Fin 5 → ℕ) j = 44 from pj]
    omega
  · refine ⟨k, 0, ?_⟩
    simp [Paradox, popA, popC, hk]
    rw [show (![824, 44, 44, 44, 44] : Fin 5 → ℕ) k = 44 from pk]
    omega

/-- **The star.** For every apportionment a of ten seats within quota at `popA` there is one of
the populations `popB m` and `popC j k` at which every apportionment within quota shows a
paradox with a. -/
theorem star {a : Fin 5 → ℕ} (ha : Quota 10 popA a) :
    (∃ m, m ≠ 0 ∧ ∀ b, Quota 10 (popB m) b → ∃ i j, Paradox popA a (popB m) b i j) ∨
    (∃ j k, j ≠ 0 ∧ k ≠ 0 ∧ j ≠ k ∧
      ∀ b, Quota 10 (popC j k) b → ∃ i i', Paradox popA a (popC j k) b i i') := by
  obtain ⟨hs, hq⟩ := ha
  have q0 := hq 0
  have q1 := hq 1
  have q2 := hq 2
  have q3 := hq 3
  have q4 := hq 4
  rw [Fin.sum_univ_five] at hs
  simp [popA, Fin.sum_univ_five] at q0 q1 q2 q3 q4
  have h1 : a 1 = 0 ∨ a 1 = 1 := by omega
  have h2 : a 2 = 0 ∨ a 2 = 1 := by omega
  have h3 : a 3 = 0 ∨ a 3 = 1 := by omega
  have h4 : a 4 = 0 ∨ a 4 = 1 := by omega
  have zero : ∀ m : Fin 5, a 0 = 9 → a m = 1 → ∀ i, i ≠ 0 → i ≠ m → a i = 0 := by
    intro m h9 hm i hi him
    fin_cases m <;> fin_cases i <;> simp at hi him hm ⊢ <;> omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4
  all_goals first
    | omega
    | exact Or.inl ⟨1, by decide, fun b hb => blockB 1 (by decide) (by omega) (zero 1 (by omega) h1) hb⟩
    | exact Or.inl ⟨2, by decide, fun b hb => blockB 2 (by decide) (by omega) (zero 2 (by omega) h2) hb⟩
    | exact Or.inl ⟨3, by decide, fun b hb => blockB 3 (by decide) (by omega) (zero 3 (by omega) h3) hb⟩
    | exact Or.inl ⟨4, by decide, fun b hb => blockB 4 (by decide) (by omega) (zero 4 (by omega) h4) hb⟩
    | exact Or.inr ⟨1, 2, by decide, by decide, by decide,
        fun b hb => blockC 1 2 (by decide) (by decide) (by decide) (by omega) h1 h2 hb⟩
    | exact Or.inr ⟨1, 3, by decide, by decide, by decide,
        fun b hb => blockC 1 3 (by decide) (by decide) (by decide) (by omega) h1 h3 hb⟩
    | exact Or.inr ⟨1, 4, by decide, by decide, by decide,
        fun b hb => blockC 1 4 (by decide) (by decide) (by decide) (by omega) h1 h4 hb⟩
    | exact Or.inr ⟨2, 3, by decide, by decide, by decide,
        fun b hb => blockC 2 3 (by decide) (by decide) (by decide) (by omega) h2 h3 hb⟩
    | exact Or.inr ⟨2, 4, by decide, by decide, by decide,
        fun b hb => blockC 2 4 (by decide) (by decide) (by decide) (by omega) h2 h4 hb⟩
    | exact Or.inr ⟨3, 4, by decide, by decide, by decide,
        fun b hb => blockC 3 4 (by decide) (by decide) (by decide) (by omega) h3 h4 hb⟩

end Apportionment
