/-
  Regrouping with voters who are told apart: the two families of rules behind the placement of
  Chambers' representative consistency in *A Table of Conflicts by Level and Exit*
  (`notes/consistency/table-of-conflicts.md`, Section 3.4).

  Setting. Voters `ι`, alternatives `α`, districts `κ`. A rule gives, for a finite set G of
  voters and their votes `v : ι → α`, an alternative. A division into districts is a map
  `k : ι → κ`; the district of voter i within G is the set of members of G with the same value
  of k. `regroup f G k v` is the profile in which every member of G votes for the result of the
  rule in its district, and a rule is `Consistent` if it gives the same result on that profile
  as on the votes themselves, for every non-empty G and every division. This is Chambers'
  condition (2008) with the districts counted by their size, for rules that need not treat the
  voters alike.

  * `first_consistent`: with the voters in a fixed order, the rule that follows the first
    member of G is consistent.
  * `prio_consistent`: with the alternatives in a fixed order, the rule that elects the first
    alternative voted for in G is consistent (for votes as counts this is the priority rule of
    `RepConsistency.lean`).

  Not here: that the random ballot is the average of the rules of the first kind over the
  orders of the voters, and the uniform lottery over the alternatives voted for the average of
  those of the second kind (both immediate).

  Profiles as counts, two alternatives (the proposition of Section 3.4).
  * `Chain`: a family of joint draws on the contexts in which the profile with t votes for a
    is divided into one mixed pair and single voters, with the marginals that neighbouring
    contexts share; `Chain.winner`: in every such family the winner at every profile with
    both alternatives voted for is the winner at one vote each, with probability one;
    `Chain.law`: so the probability of a at the profile is the probability of a at one vote
    each, whatever the counts. The frame of `Scenarios.lean` is not used: the chain is the part
    of an empirical model that the proof needs.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace Regrouping

variable {ι α κ : Type*} [DecidableEq κ]

/-- The members of G in the district of voter i. -/
def district (G : Finset ι) (k : ι → κ) (i : ι) : Finset ι := G.filter (fun j => k j = k i)

/-- Every member of G votes for the result of the rule in its district. -/
def regroup (f : Finset ι → (ι → α) → α) (G : Finset ι) (k : ι → κ) (v : ι → α) : ι → α :=
  fun i => f (district G k i) v

/-- The rule gives the same result directly and through every division into districts. -/
def Consistent (f : Finset ι → (ι → α) → α) : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (G : Finset ι) (k : ι → κ) (v : ι → α), G.Nonempty →
    f G (regroup f G k v) = f G v

lemma mem_district_self {G : Finset ι} {k : ι → κ} {i : ι} (hi : i ∈ G) :
    i ∈ district G k i := by
  simp [district, hi]

/-- Follow the first member of G in the order of the voters. -/
def first [LinearOrder ι] [Inhabited α] (G : Finset ι) (v : ι → α) : α :=
  if h : G.Nonempty then v (G.min' h) else default

/-- **The first voter.** Following the first member of the electorate in a fixed order of the
voters is consistent: the first member of the whole is the first member of its district. -/
theorem first_consistent [LinearOrder ι] [Inhabited α] : Consistent (first (ι := ι) (α := α)) := by
  intro κ _ G k v hG
  have hm := G.min'_mem hG
  have hd : (district G k (G.min' hG)).Nonempty := ⟨_, mem_district_self hm⟩
  have heq : (district G k (G.min' hG)).min' hd = G.min' hG := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (mem_district_self hm)
    · exact Finset.min'_le _ _ (Finset.mem_of_mem_filter _ (Finset.min'_mem _ hd))
  simp only [first, hG, ↓reduceDIte, regroup, hd, heq]

/-- Elect the first alternative, in the order of the alternatives, that a member of G voted
for. -/
def prio [LinearOrder α] [Inhabited α] (G : Finset ι) (v : ι → α) : α :=
  if h : G.Nonempty then (G.image v).min' (h.image v) else default

/-- **The first alternative.** Electing the first alternative voted for, in a fixed order of the
alternatives, is consistent. -/
theorem prio_consistent [LinearOrder α] [Inhabited α] : Consistent (prio (ι := ι) (α := α)) := by
  intro κ _ G k v hG
  have key : ∀ i ∈ G, ∃ j ∈ G, regroup prio G k v i = v j ∧ ∀ l ∈ district G k i, v j ≤ v l := by
    intro i hi
    have hd : (district G k i).Nonempty := ⟨i, mem_district_self hi⟩
    have hmem := Finset.min'_mem _ (hd.image v)
    obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp hmem
    refine ⟨j, Finset.mem_of_mem_filter _ hj, ?_, ?_⟩
    · simp only [regroup, prio, hd, ↓reduceDIte]
      exact hjv.symm
    · intro l hl
      rw [hjv]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem v hl)
  simp only [prio, hG, ↓reduceDIte]
  apply le_antisymm
  · -- the least vote in G is cast by some i, whose district returns at most that
    obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hG.image v))
    obtain ⟨j, hj, hjr, hjl⟩ := key i hi
    calc (G.image (regroup prio G k v)).min' _ ≤ regroup prio G k v i :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
      _ = v j := hjr
      _ ≤ v i := hjl i (mem_district_self hi)
      _ = (G.image v).min' _ := hiv
  · -- every district returns a vote cast in G
    obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hG.image (regroup prio G k v)))
    obtain ⟨j, hj, hjr, -⟩ := key i hi
    rw [← hiv, hjr]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem v hj)

/-! ### Profiles as counts: the winner does not depend on the counts

The proposition of Section 3.4 for two alternatives, without the frame of `Scenarios.lean`.
`true` stands for the alternative a and `false` for b. For 0 < t < n the context of the profile
with t votes for a and n − t for b, divided into one mixed pair and single voters, has the
variables e (one vote each), t − 1, t and t + 1; `μ t e lo mid hi` is the probability that they
take the values e, lo, mid and hi. -/

/-- A family of joint draws on the contexts of one mixed pair and single voters. -/
structure Chain (n : ℕ) (μ : ℕ → Bool → Bool → Bool → Bool → ℝ) : Prop where
  nonneg : ∀ t e lo mid hi, 0 ≤ μ t e lo mid hi
  /-- admissibility: the winner at t is the winner at t + 1 if e elects a, at t − 1 if b -/
  adm : ∀ t e lo mid hi, μ t e lo mid hi ≠ 0 → mid = if e then hi else lo
  /-- the profile with n votes for a elects a -/
  top : ∀ t e lo mid hi, t + 1 = n → μ t e lo mid hi ≠ 0 → hi = true
  /-- the profile with n votes for b elects b -/
  bot : ∀ e lo mid hi, μ 1 e lo mid hi ≠ 0 → lo = false
  /-- the contexts of t and t + 1 give e and t + 1 the same joint law -/
  compat_hi : ∀ t e x, 1 ≤ t → t + 1 < n →
    μ t e false false x + μ t e false true x + μ t e true false x + μ t e true true x =
    μ (t + 1) e false x false + μ (t + 1) e false x true + μ (t + 1) e true x false +
      μ (t + 1) e true x true
  /-- and e and t the same joint law -/
  compat_lo : ∀ t e x, 1 ≤ t → t + 1 < n →
    μ t e false x false + μ t e false x true + μ t e true x false + μ t e true x true =
    μ (t + 1) e x false false + μ (t + 1) e x false true + μ (t + 1) e x true false +
      μ (t + 1) e x true true

variable {n : ℕ} {μ : ℕ → Bool → Bool → Bool → Bool → ℝ}

/-- Where e elects a, so does t: downwards from the unanimous profile. -/
lemma Chain.up (h : Chain n μ) : ∀ d t, t + d + 1 = n → 1 ≤ t → ∀ lo hi, μ t true lo false hi = 0 := by
  intro d
  induction d with
  | zero =>
    intro t ht _ lo hi
    by_contra hne
    have h1 := h.adm t true lo false hi hne
    have h2 := h.top t true lo false hi (by omega) hne
    simp at h1
    rw [h2] at h1
    exact absurd h1 (by decide)
  | succ d ih =>
    intro t ht h1t lo hi
    have z := ih (t + 1) (by omega) (by omega)
    have c := h.compat_hi t true false h1t (by omega)
    rw [z false false, z false true, z true false, z true true] at c
    have n1 := h.nonneg t true false false false
    have n2 := h.nonneg t true false true false
    have n3 := h.nonneg t true true false false
    have n4 := h.nonneg t true true true false
    cases hi with
    | false => cases lo <;> linarith
    | true =>
      by_contra hne
      have := h.adm t true lo false true hne
      simp at this

/-- Where e elects b, so does t: upwards from the other unanimous profile. -/
lemma Chain.down (h : Chain n μ) : ∀ t, 1 ≤ t → t < n → ∀ lo hi, μ t false lo true hi = 0 := by
  intro t
  induction t with
  | zero => intro h0; omega
  | succ t ih =>
    intro _ htn lo hi
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      by_contra hne
      have h1 := h.adm 1 false lo true hi hne
      have h2 := h.bot false lo true hi hne
      simp at h1
      rw [h2] at h1
      exact absurd h1 (by decide)
    · have z := ih hpos (by omega)
      have c := h.compat_lo t false true hpos (by omega)
      rw [z false false, z false true, z true false, z true true] at c
      have n1 := h.nonneg (t + 1) false true false false
      have n2 := h.nonneg (t + 1) false true false true
      have n3 := h.nonneg (t + 1) false true true false
      have n4 := h.nonneg (t + 1) false true true true
      cases lo with
      | true => cases hi <;> linarith
      | false =>
        by_contra hne
        have := h.adm (t + 1) false false true hi hne
        simp at this

/-- **The winner does not depend on the counts.** In every family of joint draws, at every
profile with both alternatives voted for, the winner is the winner at one vote each with
probability one. -/
theorem Chain.winner (h : Chain n μ) {t : ℕ} (h1 : 1 ≤ t) (ht : t < n) {e lo mid hi : Bool}
    (hne : μ t e lo mid hi ≠ 0) : mid = e := by
  cases e <;> cases mid <;> first
    | rfl
    | exact absurd (h.up (n - 1 - t) t (by omega) h1 lo hi) hne
    | exact absurd (h.down t h1 ht lo hi) hne

/-- The random ballot gives a the share t/n, so for a profile with 0 < t < n other than the one
with as many votes for a as for b it is not the marginal of a family of joint draws: the winner
at t is a exactly when the winner at one vote each is, which has probability 1/2. Stated as:
the probability of a at t equals the probability that e elects a. -/
theorem Chain.law (h : Chain n μ) {t : ℕ} (h1 : 1 ≤ t) (ht : t < n) :
    (∑ e, ∑ lo, ∑ hi, μ t e lo true hi) = ∑ lo, ∑ mid, ∑ hi, μ t true lo mid hi := by
  have u := h.up (n - 1 - t) t (by omega) h1
  have d := h.down t h1 ht
  simp [u, d]

end Regrouping
