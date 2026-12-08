/-
  Regrouping with voters who are told apart: the two families of rules behind the placement of
  Chambers' representative consistency in *A Table of Conflicts by Level and Exit*
  (`notes/table-of-conflicts.md`, Section 3.4).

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
  those of the second kind (both immediate); the statement for profiles as counts that in every
  family of joint draws the winner at a profile with two alternatives is the winner at one vote
  each (Section 3.4 of the note, proved there by hand).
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

end Regrouping
