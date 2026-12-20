/-
  Section 6.5a of *Equivariant Obstructions* (`notes/symmetry/equivariant-obstructions.md`):
  the faces of the permutohedron and the retractions onto them, for any number
  of alternatives, with the distance, its steps and the maps that respect them.

  Setting. The alternatives are `Fin n`; a ranking (`Rk n`) is a permutation
  giving the position of each alternative, smaller is better. The distance of
  two rankings is the number of pairs they order differently (`dist`), so a
  step is distance 1, and a map is local when a step of an argument moves the
  image by at most one step (`Local1`, `Local2`). Rankings are built from keys
  into any linear order (`rankOf`), and the distance of two such rankings is
  the number of pairs the keys order differently (`dist_rankOf`).

  * Lemma 11 (retractions onto faces). A face is given by the block `β x` of
    each alternative (`InFace`); the retraction lists the blocks in turn, each
    in the order of the ranking (`retract`). It lands in the face
    (`retract_mem`), fixes it pointwise (`retract_fix`) and does not increase
    distances (`retract_dist`), so it is local (`retract_local`). The note
    checks the lemma for m ≤ 6; here it holds for every m.
  * The permutohedron is connected: two rankings that differ have two
    alternatives in adjacent positions of the first that the second orders
    the other way (`exists_adjacent`), and swapping them is a step towards
    the second (`step_towards`), so any two rankings are joined by steps
    (`connected`). Distance 0 means equal rankings (`eq_of_dist_zero`).

  The renaming of the alternatives (`rename`, `dist_rename`), automorphisms (`IsAuto`) and exchanges of neighbouring
  places (`near`, `step_one`) are here too. Corollary 12, Lemma 15 and Theorem 16 are in `NearIdentity.lean`, the case
  of four alternatives in `StepsFour.lean` and `DictatorFour.lean`, and Proposition 14 is in `TwoVoters.lean`.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace Permutohedron

variable {n : ℕ}

/-- A ranking of the alternatives `Fin n`: the position of each alternative. -/
abbrev Rk (n : ℕ) := Equiv.Perm (Fin n)

/-- The number of pairs that two key functions order differently. -/
def disagree {K K' : Type*} [LT K] [LT K'] {α : Type*} [Fintype α] (k : α → K) (k' : α → K')
    [DecidableRel (fun x y : α => k x < k y)] [DecidableRel (fun x y : α => k' x < k' y)] : ℕ :=
  (univ.filter fun p : α × α => k p.1 < k p.2 ∧ k' p.2 < k' p.1).card

/-- The distance of two rankings: the number of pairs they order differently. -/
def dist (r s : Rk n) : ℕ := disagree (fun x => r x) (fun x => s x)

/-- The ranking whose order is that of an injective key. -/
noncomputable def rankOf {K : Type*} [LinearOrder K] (k : Fin n → K) (hk : Function.Injective k) : Rk n :=
  Equiv.ofBijective (fun x => ⟨(univ.filter fun y => k y < k x).card, by
      calc (univ.filter fun y => k y < k x).card < (univ : Finset (Fin n)).card :=
            card_lt_card ⟨filter_subset _ _, fun h => by
              have := h (mem_univ x); simp at this⟩
        _ = n := by simp⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy => by
      by_contra hne
      have hv := congrArg Fin.val hxy
      simp only at hv
      rcases lt_or_gt_of_ne (hk.ne hne) with h | h
      · have : (univ.filter fun z => k z < k x).card < (univ.filter fun z => k z < k y).card :=
          card_lt_card ⟨fun z hz => by simp at hz ⊢; exact hz.trans h,
            fun hs => by have := hs (by simp [h] : x ∈ _); simp at this⟩
        omega
      · have : (univ.filter fun z => k z < k y).card < (univ.filter fun z => k z < k x).card :=
          card_lt_card ⟨fun z hz => by simp at hz ⊢; exact hz.trans h,
            fun hs => by have := hs (by simp [h] : y ∈ _); simp at this⟩
        omega, rfl⟩)

theorem rankOf_lt_iff {K : Type*} [LinearOrder K] (k : Fin n → K) (hk : Function.Injective k)
    (x y : Fin n) : rankOf k hk x < rankOf k hk y ↔ k x < k y := by
  simp only [rankOf, Equiv.ofBijective_apply, Fin.mk_lt_mk]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : (univ.filter fun z => k z < k y).card ≤ (univ.filter fun z => k z < k x).card :=
      card_le_card fun z hz => by simp at hz ⊢; exact lt_of_lt_of_le hz h'
    omega
  · intro h
    exact card_lt_card ⟨fun z hz => by simp at hz ⊢; exact hz.trans h,
      fun hs => by have := hs (by simp [h] : x ∈ _); simp at this⟩

/-- A key with the order of a ranking gives that ranking. -/
theorem rankOf_eq {K : Type*} [LinearOrder K] (k : Fin n → K) (hk : Function.Injective k)
    (r : Rk n) (h : ∀ x y, k x < k y ↔ r x < r y) : rankOf k hk = r := by
  ext x
  simp only [rankOf, Equiv.ofBijective_apply]
  have : (univ.filter fun y => k y < k x) = (univ.filter fun j => j < r x).map r.symm.toEmbedding := by
    ext y
    simp [h]
  rw [this, card_map]
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The distance of rankings given by keys is the number of pairs the keys order differently. -/
theorem dist_rankOf {K K' : Type*} [LinearOrder K] [LinearOrder K'] (k : Fin n → K)
    (hk : Function.Injective k) (k' : Fin n → K') (hk' : Function.Injective k') :
    dist (rankOf k hk) (rankOf k' hk') = disagree k k' := by
  unfold dist disagree
  congr 1
  ext p
  simp [rankOf_lt_iff]

/-- The distance is at most that of two other keys when every pair ordered differently by the
    first keys is ordered differently by the second. -/
theorem disagree_le {α : Type*} [Fintype α] {K₁ K₂ K₃ K₄ : Type*} [LT K₁] [LT K₂] [LT K₃] [LT K₄]
    (k₁ : α → K₁) (k₂ : α → K₂) (k₃ : α → K₃) (k₄ : α → K₄)
    [DecidableRel (fun x y : α => k₁ x < k₁ y)] [DecidableRel (fun x y : α => k₂ x < k₂ y)]
    [DecidableRel (fun x y : α => k₃ x < k₃ y)] [DecidableRel (fun x y : α => k₄ x < k₄ y)]
    (h : ∀ x y, k₁ x < k₁ y → k₂ y < k₂ x → k₃ x < k₃ y ∧ k₄ y < k₄ x) :
    disagree k₁ k₂ ≤ disagree k₃ k₄ :=
  card_le_card fun p hp => by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact h _ _ hp.1 hp.2

/-! ### Lemma 11: retractions onto faces -/

/-- The face given by an ordered split into blocks, `β x` the block of `x`: the rankings that put
    every block before the later ones. -/
def InFace (β : Fin n → ℕ) (r : Rk n) : Prop := ∀ x y, β x < β y → r x < r y

/-- The key of the retraction: the block first, then the position in `r`. -/
def retKey (β : Fin n → ℕ) (r : Rk n) (x : Fin n) : ℕ ×ₗ Fin n := toLex (β x, r x)

theorem retKey_inj (β : Fin n → ℕ) (r : Rk n) : Function.Injective (retKey β r) := by
  intro x y h
  simp only [retKey, toLex_inj, Prod.mk.injEq] at h
  exact r.injective h.2

/-- The retraction ρ onto the face: the members of each block in the order `r` gives them. -/
noncomputable def retract (β : Fin n → ℕ) (r : Rk n) : Rk n :=
  rankOf (retKey β r) (retKey_inj β r)

theorem retKey_lt (β : Fin n → ℕ) (r : Rk n) (x y : Fin n) :
    retKey β r x < retKey β r y ↔ β x < β y ∨ (β x = β y ∧ r x < r y) := by
  simp [retKey, Prod.Lex.toLex_lt_toLex]

/-- Lemma 11, first part: the retraction lands in the face. -/
theorem retract_mem (β : Fin n → ℕ) (r : Rk n) : InFace β (retract β r) := by
  intro x y h
  rw [retract, rankOf_lt_iff, retKey_lt]
  exact Or.inl h

/-- Lemma 11, second part: the retraction fixes the face pointwise. -/
theorem retract_fix (β : Fin n → ℕ) {r : Rk n} (hr : InFace β r) : retract β r = r := by
  apply rankOf_eq
  intro x y
  rw [retKey_lt]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact hr x y h
    · exact h
  · intro h
    rcases lt_trichotomy (β x) (β y) with hb | hb | hb
    · exact Or.inl hb
    · exact Or.inr ⟨hb, h⟩
    · exact absurd (hr y x hb) (not_lt.mpr h.le)

/-- Lemma 11, locality, in the stronger form: the retraction does not increase distances. -/
theorem retract_dist (β : Fin n → ℕ) (r s : Rk n) :
    dist (retract β r) (retract β s) ≤ dist r s := by
  rw [retract, retract, dist_rankOf]
  unfold dist
  apply disagree_le
  intro x y h1 h2
  rw [retKey_lt] at h1 h2
  rcases h1 with h1 | ⟨hb, h1⟩
  · rcases h2 with h2 | ⟨hb2, -⟩
    · omega
    · omega
  · rcases h2 with h2 | ⟨-, h2⟩
    · omega
    · exact ⟨h1, h2⟩

/-- A map of rankings is local if a step moves the image by at most one step. -/
def Local1 (f : Rk n → Rk n) : Prop := ∀ r s, dist r s ≤ 1 → dist (f r) (f s) ≤ 1

theorem retract_local (β : Fin n → ℕ) : Local1 (retract β) :=
  fun r s h => (retract_dist β r s).trans h

/-! ### Corollary 12: no local multiplication with a unit -/

/-- A map of two rankings is local if a step of either argument moves the image by at most one
    step. -/
def Local2 (G : Rk n → Rk n → Rk n) : Prop :=
  (∀ s s' t, dist s s' ≤ 1 → dist (G s t) (G s' t) ≤ 1) ∧
    ∀ s t t', dist t t' ≤ 1 → dist (G s t) (G s t') ≤ 1

/-- `u` is a unit of `G`: G(s, u) = s and G(u, t) = t. -/
def IsUnit2 (G : Rk n → Rk n → Rk n) (u : Rk n) : Prop := (∀ s, G s u = s) ∧ ∀ t, G u t = t

/-- Renaming the alternatives by σ: the alternative σ x takes the position of x. -/
def rename (σ : Rk n) (r : Rk n) : Rk n := r * σ⁻¹

theorem dist_rename (σ r s : Rk n) : dist (rename σ r) (rename σ s) = dist r s := by
  unfold dist disagree rename
  refine card_bij (fun p _ => (σ⁻¹ p.1, σ⁻¹ p.2)) (fun p hp => ?_) (fun a _ b _ h => ?_)
    (fun p hp => ⟨(σ p.1, σ p.2), ?_, by simp⟩)
  · rw [Finset.mem_filter] at hp ⊢
    simpa using hp
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · rw [Finset.mem_filter] at hp ⊢
    simpa using hp

/-! ### Automorphisms and steps -/

/-- An automorphism of the permutohedron: a bijection of the rankings that keeps steps. -/
def IsAuto (φ : Rk n → Rk n) : Prop :=
  Function.Bijective φ ∧ ∀ r s, dist (φ r) (φ s) = 1 ↔ dist r s = 1

theorem two_le_of_pairs {s : Finset (Fin n × Fin n)} {p q : Fin n × Fin n} (hp : p ∈ s)
    (hq : q ∈ s) (hpq : p ≠ q) : 2 ≤ s.card :=
  Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩

/-! ### Connectedness -/

theorem dist_symm (r s : Rk n) : dist r s = dist s r := by
  unfold dist disagree
  refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun a _ b _ h => ?_) (fun p hp => ⟨(p.2, p.1), ?_, rfl⟩)
  · rw [Finset.mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2.2, hp.2.1⟩
  · simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · rw [Finset.mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2.2, hp.2.1⟩

/-- If every two alternatives in adjacent positions of `r` are ordered alike by `s`, then
    `r = s`; otherwise some adjacent pair of `r` is ordered differently by `s`. -/
theorem exists_adjacent {r s : Rk n} (hrs : r ≠ s) :
    ∃ x y, (r y : ℕ) = r x + 1 ∧ s y < s x := by
  by_contra hc
  push Not at hc
  apply hrs
  have hstep : ∀ x y, (r y : ℕ) = r x + 1 → s x < s y := fun x y h =>
    lt_of_le_of_ne (hc x y h) (fun e => by
      have := s.injective e; subst this; omega)
  let f : Fin n → Fin n := fun a => s (r.symm a)
  have hk : ∀ k : ℕ, ∀ a b : Fin n, (b : ℕ) = a + k + 1 → f a < f b := by
    intro k
    induction k with
    | zero =>
      intro a b h
      exact hstep _ _ (by simpa [f] using h)
    | succ k ih =>
      intro a b h
      have hb : (a : ℕ) + k + 1 < n := by omega
      exact (ih a ⟨a + k + 1, hb⟩ rfl).trans (hstep _ _ (by simp; omega))
  have hf : StrictMono f := fun a b hab => hk (b - a - 1) a b (by
    rw [Fin.lt_def] at hab; omega)
  have hid := hf.eq_id
  ext x
  have := congrFun hid (r x)
  simp [f] at this
  rw [this]

theorem eq_of_dist_zero {r s : Rk n} (h : dist r s = 0) : r = s := by
  by_contra hrs
  obtain ⟨x, y, hxy, hs⟩ := exists_adjacent hrs
  unfold dist disagree at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact h (mem_univ (x, y)) ⟨by simp only; rw [Fin.lt_def]; omega, hs⟩

/-- Swapping two alternatives in adjacent positions of `r` that `s` orders the other way is a
    step towards `s`. -/
theorem step_towards {r s : Rk n} {x y : Fin n} (hxy : (r y : ℕ) = r x + 1) (hs : s y < s x) :
    dist r (Equiv.swap (r x) (r y) * r) = 1 ∧
      dist (Equiv.swap (r x) (r y) * r) s + 1 = dist r s := by
  set r' := Equiv.swap (r x) (r y) * r with hr'
  have hne : x ≠ y := fun h => by subst h; omega
  have hx' : r' x = r y := by simp [r']
  have hy' : r' y = r x := by simp [r']
  have ho : ∀ u, u ≠ x → u ≠ y → r' u = r u := fun u hux huy => by
    simp only [r', Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hux (r.injective h)) (fun h => huy (r.injective h))
  have hvx : ∀ u, u ≠ x → r u ≠ r x := fun u h e => h (r.injective e)
  have hvy : ∀ u, u ≠ y → r u ≠ r y := fun u h e => h (r.injective e)
  -- for pairs other than {x, y}, r and r' agree
  have hagree : ∀ u v, ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → (r' u < r' v ↔ r u < r v) := by
    intro u v h1 h2
    rw [Fin.lt_def, Fin.lt_def]
    by_cases hux : u = x
    · subst hux
      have hvy' : v ≠ y := fun h => h1 ⟨rfl, h⟩
      by_cases hvu : v = u
      · subst hvu; simp
      rw [hx', ho v hvu hvy']
      have := Fin.val_ne_of_ne (hvx v hvu); have := Fin.val_ne_of_ne (hvy v hvy'); omega
    by_cases huy : u = y
    · subst huy
      have hvx' : v ≠ x := fun h => h2 ⟨rfl, h⟩
      by_cases hvy2 : v = u
      · subst hvy2; simp
      rw [hy', ho v hvx' hvy2]
      have := Fin.val_ne_of_ne (hvx v hvx'); have := Fin.val_ne_of_ne (hvy v hvy2); omega
    rw [ho u hux huy]
    by_cases hvx2 : v = x
    · subst hvx2; rw [hx']
      have := Fin.val_ne_of_ne (hvx u hux); have := Fin.val_ne_of_ne (hvy u huy); omega
    by_cases hvy2 : v = y
    · subst hvy2; rw [hy']
      have := Fin.val_ne_of_ne (hvx u hux); have := Fin.val_ne_of_ne (hvy u huy); omega
    rw [ho v hvx2 hvy2]
  constructor
  · unfold dist disagree
    rw [card_eq_one]
    refine ⟨(x, y), ?_⟩
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hc
      by_cases hyx : u = y ∧ v = x
      · obtain ⟨rfl, rfl⟩ := hyx
        rw [Fin.lt_def] at h1; omega
      · exact absurd ((hagree v u (fun h => hyx ⟨h.2, h.1⟩) (fun h => hc ⟨h.2, h.1⟩)).mp h2)
          (not_lt.mpr h1.le)
    · rintro ⟨rfl, rfl⟩
      refine ⟨by rw [Fin.lt_def]; omega, ?_⟩
      rw [hx', hy', Fin.lt_def]; omega
  · unfold dist disagree
    have : (univ.filter fun p : Fin n × Fin n => r p.1 < r p.2 ∧ s p.2 < s p.1)
        = insert (x, y) (univ.filter fun p : Fin n × Fin n => r' p.1 < r' p.2 ∧ s p.2 < s p.1) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq]
      by_cases hxy2 : u = x ∧ v = y
      · obtain ⟨rfl, rfl⟩ := hxy2
        simp only [true_and, true_or, iff_true]
        exact ⟨by rw [Fin.lt_def]; omega, hs⟩
      by_cases hyx : u = y ∧ v = x
      · obtain ⟨rfl, rfl⟩ := hyx
        simp only [hne.symm, false_and, false_or]
        constructor
        · rintro ⟨h1, -⟩; rw [Fin.lt_def] at h1; omega
        · rintro ⟨-, h2⟩; exact absurd hs (not_lt.mpr h2.le)
      simp only [hxy2, false_or]
      rw [hagree u v hxy2 hyx]
    rw [this, card_insert_of_notMem]
    simp only [Finset.mem_filter, mem_univ, true_and, not_and]
    intro h
    rw [hx', hy', Fin.lt_def] at h; omega

/-- The permutohedron is connected: any two rankings are joined by steps. -/
theorem connected (r s : Rk n) : Relation.ReflTransGen (fun a b : Rk n => dist a b = 1) r s := by
  induction h : dist r s using Nat.strong_induction_on generalizing r with
  | _ k ih =>
    by_cases hrs : r = s
    · subst hrs; exact Relation.ReflTransGen.refl
    obtain ⟨x, y, hxy, hs⟩ := exists_adjacent hrs
    obtain ⟨h1, h2⟩ := step_towards hxy hs
    exact Relation.ReflTransGen.head h1 (ih _ (by omega) _ rfl)

/-! ### Lemma 15 -/

lemma dist_self (r : Rk n) : dist r r = 0 := by
  unfold dist disagree
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro p - ⟨h1, h2⟩
  exact lt_asymm h1 h2

/-- A ranking one step away is the ranking with two neighbours exchanged. -/
lemma near {r s : Rk n} (hne : s ≠ r) (h : dist r s ≤ 1) :
    ∃ p q, (s q : ℕ) = s p + 1 ∧ r = Equiv.swap (s p) (s q) * s := by
  obtain ⟨p, q, hpq, hr⟩ := exists_adjacent hne
  have h1 := (step_towards hpq hr).2
  rw [dist_symm s r] at h1
  exact ⟨p, q, hpq, (eq_of_dist_zero (by omega)).symm⟩

/-- Exchanging two neighbouring places is a step. -/
lemma step_one {p q : Fin n} (h : (q : ℕ) = p + 1) (r : Rk n) : dist r (Equiv.swap p q * r) = 1 := by
  have := (step_towards (r := r) (s := Equiv.swap p q * r) (x := r.symm p) (y := r.symm q) (by simpa using h)
    (by simpa using Fin.lt_def.2 (by omega : (p : ℕ) < q))).1
  simpa using this

/-- An exchange of neighbouring places moves every place by at most one. -/
lemma swap_near {k k' : Fin n} (h : (k' : ℕ) = k + 1) (z : Fin n) :
    (Equiv.swap k k' z : ℕ) ≤ z + 1 ∧ (z : ℕ) ≤ Equiv.swap k k' z + 1 := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; omega
  · subst h2; omega
  · omega

end Permutohedron
