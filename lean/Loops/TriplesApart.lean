module

public import Mathlib

@[expose] public section

/-!
# Two satisfiable sets of claims on triples differ on at least m − 2 of them

*More than Loops* (`notes/loops/more-than-loops.md`, Section 8b). There are `m` alternatives, a variable with values mod 2
for every two of them, and a claim for every three, on the sum of their three variables. A set of claims is satisfiable if
it is `total f` for some values `f` of the variables.

* `total_triple`: the total of a triple as a sum of three values.
* `four`: the totals of the four triples among four alternatives add up to zero.
* `apart`: **if two satisfiable sets of claims differ at all, they differ on at least `m - 2` triples.** If they differ on a
  triple, then by `four` every further alternative `d` is in another triple on which they differ, with two members of the
  first, and these triples are different for different `d`.
* `apart_reached`: changing one variable changes exactly `m - 2` claims.
-/

namespace TriplesApart

open Finset

variable {α : Type*} [DecidableEq α]

/-- The claim on a triple: the sum of the values on its three pairs. -/
def total (f : Finset α → ZMod 2) (t : Finset α) : ZMod 2 := ∑ e ∈ t.powersetCard 2, f e

lemma total_triple (f : Finset α → ZMod 2) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    total f {a, b, c} = f {a, b} + f {a, c} + f {b, c} := by
  have h : ({a, b, c} : Finset α).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
    ext e
    simp only [mem_powersetCard, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hc
      have hx := hs (mem_insert_self x {y})
      have hy := hs (mem_insert_of_mem (mem_singleton_self y))
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [pair_comm]
    · rintro (rfl | rfl | rfl)
      · exact ⟨by intro x; simp; tauto, card_pair hab⟩
      · exact ⟨by intro x; simp; tauto, card_pair hac⟩
      · exact ⟨by intro x; simp; tauto, card_pair hbc⟩
  have n1 : ({a, b} : Finset α) ∉ ({{a, c}, {b, c}} : Finset (Finset α)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : b ∈ ({a, c} : Finset α) := h ▸ (by simp)
      simp [hab.symm, hbc] at this
    · have : a ∈ ({b, c} : Finset α) := h ▸ (by simp)
      simp [hab, hac] at this
  have n2 : ({a, c} : Finset α) ∉ ({{b, c}} : Finset (Finset α)) := by
    simp only [mem_singleton]
    intro h
    have : a ∈ ({b, c} : Finset α) := h ▸ (by simp)
    simp [hab, hac] at this
  rw [total, h, sum_insert n1, sum_insert n2, sum_singleton, add_assoc]

/-- The four triples among four alternatives. -/
lemma four (f : Finset α → ZMod 2) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hcd : c ≠ d) : total f {a, b, c} + total f {a, b, d} + total f {a, c, d} + total f {b, c, d} = 0 := by
  rw [total_triple f hab hac hbc, total_triple f hab had hbd, total_triple f hac had hcd, total_triple f hbc hbd hcd]
  have two : ∀ x y z u v w : ZMod 2, x + y + z + (x + u + v) + (y + u + w) + (z + v + w) = 0 := by decide
  exact two _ _ _ _ _ _

omit [DecidableEq α] in
lemma total_sub (f g : Finset α → ZMod 2) (t : Finset α) : total (f - g) t = total f t - total g t := by
  simp [total, sum_sub_distrib]

variable [Fintype α]

/-- The triples on which two sets of claims differ. -/
def differ (f g : Finset α → ZMod 2) : Finset (Finset α) := {t ∈ powersetCard 3 univ | total f t ≠ total g t}

/-- **Two satisfiable sets of claims that differ do so on at least `m - 2` triples.** -/
theorem apart {f g : Finset α → ZMod 2} (h : (differ f g).Nonempty) : Fintype.card α - 2 ≤ #(differ f g) := by
  obtain ⟨t, ht⟩ := h
  have mem : ∀ s, s ∈ differ f g ↔ #s = 3 ∧ total (f - g) s ≠ 0 := fun s => by
    simp [differ, total_sub, sub_eq_zero]
  obtain ⟨h3, hne⟩ := (mem t).1 ht
  -- every further alternative lies in a triple of its own
  have key : ∀ d ∉ t, ∃ s ∈ differ f g, s \ t = {d} := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    intro d hd
    simp only [mem_insert, mem_singleton, not_or] at hd
    obtain ⟨da, db, dc⟩ := hd
    have e := four (f - g) hab hac hbc (Ne.symm da) (Ne.symm db) (Ne.symm dc)
    have diff : ∀ x y : α, x ∈ ({a, b, c} : Finset α) → y ∈ ({a, b, c} : Finset α) →
        ({x, y, d} : Finset α) \ {a, b, c} = {d} := fun x y hx hy => by
      ext z
      simp only [mem_sdiff, mem_insert, mem_singleton] at hx hy ⊢
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact absurd hx hz
        · exact absurd hy hz
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), by simp [da, db, dc]⟩
    by_cases h1 : total (f - g) {a, b, d} = 0
    · by_cases h2 : total (f - g) {a, c, d} = 0
      · have h4 : total (f - g) {b, c, d} ≠ 0 := fun h4 => hne (by simpa [h1, h2, h4] using e)
        exact ⟨_, (mem _).2 ⟨card_eq_three.2 ⟨b, c, d, hbc, Ne.symm db, Ne.symm dc, rfl⟩, h4⟩, diff b c (by simp) (by simp)⟩
      · exact ⟨_, (mem _).2 ⟨card_eq_three.2 ⟨a, c, d, hac, Ne.symm da, Ne.symm dc, rfl⟩, h2⟩, diff a c (by simp) (by simp)⟩
    · exact ⟨_, (mem _).2 ⟨card_eq_three.2 ⟨a, b, d, hab, Ne.symm da, Ne.symm db, rfl⟩, h1⟩, diff a b (by simp) (by simp)⟩
  have le : #(tᶜ) ≤ #((differ f g).erase t) := by
    classical
    choose! s hs hd using key
    refine card_le_card_of_injOn s (fun d hdt => ?_) fun d hdt d' hdt' e => ?_
    · have hdt : d ∉ t := by simpa using hdt
      refine mem_coe.2 (mem_erase.2 ⟨fun e => ?_, hs d hdt⟩)
      have := hd d hdt
      rw [e, sdiff_self] at this
      exact absurd this.symm (singleton_ne_empty d)
    · have a := hd d (by simpa using hdt)
      rw [e, hd d' (by simpa using hdt')] at a
      exact (singleton_injective a).symm
  rw [card_compl, h3, card_erase_of_mem ht] at le
  have := card_pos.2 ⟨t, ht⟩
  omega

/-- Changing one variable changes exactly `m - 2` claims. -/
theorem apart_reached (f : Finset α → ZMod 2) {a b : α} (hab : a ≠ b) :
    #(differ (fun e => if e = {a, b} then f e + 1 else f e) f) = Fintype.card α - 2 := by
  have e : differ (fun e => if e = {a, b} then f e + 1 else f e) f = (({a, b} : Finset α)ᶜ).image fun d => {a, b, d} := by
    ext t
    have tot : total (fun e => if e = {a, b} then f e + 1 else f e) t = total f t +
        if ({a, b} : Finset α) ∈ t.powersetCard 2 then 1 else 0 := by
      have : ∀ e : Finset α, (if e = {a, b} then f e + 1 else f e) = f e + if e = {a, b} then 1 else 0 := fun e => by
        split_ifs <;> simp
      simp only [total, this, sum_add_distrib, sum_ite_eq']
    simp only [differ, mem_filter, mem_powersetCard, subset_univ, true_and, tot, ne_eq, add_eq_left, mem_image, mem_compl,
      mem_insert, mem_singleton, not_or, card_pair hab, and_true]
    constructor
    · rintro ⟨h3, h⟩
      have hs : ({a, b} : Finset α) ⊆ t := by by_contra hn; simp [hn] at h
      obtain ⟨d, hd⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset hs, h3, card_pair hab] : #(t \ {a, b}) = 1)
      have hm : d ∈ t \ {a, b} := hd ▸ mem_singleton_self d
      have hn := (mem_sdiff.1 hm).2
      simp only [mem_insert, mem_singleton, not_or] at hn
      refine ⟨d, hn, ?_⟩
      rw [← union_sdiff_of_subset hs, hd]
      ext z; simp
    · rintro ⟨d, ⟨da, db⟩, rfl⟩
      refine ⟨card_eq_three.2 ⟨a, b, d, hab, Ne.symm da, Ne.symm db, rfl⟩, ?_⟩
      have : ({a, b} : Finset α) ⊆ {a, b, d} := by intro z; simp; tauto
      simp [this]
  rw [e, card_image_of_injOn, card_compl, card_pair hab]
  intro d hd d' hd' h
  have hd : d ∉ ({a, b} : Finset α) := mem_compl.1 (mem_coe.1 hd)
  have h1 : d ∈ ({a, b, d'} : Finset α) := by rw [← show ({a, b, d} : Finset α) = {a, b, d'} from h]; simp
  simp only [mem_insert, mem_singleton, not_or] at hd h1
  tauto

end TriplesApart
