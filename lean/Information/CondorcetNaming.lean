/-
  Corollary 8 of *Bounds from Criteria* (`notes/strategy/strategic-information/bounds.md`,
  Section 5), in the frame of `Certification.lean`: types T with rankings
  ρ t (positions, smaller is better), a strategic count M, and the size of the
  electorate counted with it. The Condorcet winner of a histogram h is a
  candidate c whose margin over every other candidate is positive (`IsCW`).

  * `cor8_of_tops`: if M does not certify the comparison of a and b, and some
    type ranks a first and b second and some type b first and a second, there
    are two histograms with the same strategic count and the same size in one
    of which a is the Condorcet winner and in the other b. The proof: take two
    histograms h, h′ that certification would tell apart (the margin of a over
    b positive in h, not in h′), double both, and add the same voters to both,
    with a and b on top: K + n with b first and K with a first, where the n
    extra voters put a just ahead in 2h and behind in 2h′, and K is large
    enough for a and b to beat every other candidate.
  * `cor8`: the same if every ranking occurs among the types (`top_two`).
  * `cor8_names`: so a count that names the Condorcet winner (two histograms
    with the same count and size never have different Condorcet winners,
    `NamesCW`) certifies the comparison of every pair, the whole majority
    relation.

  The note's proof uses the profiles h ± v of Lemma 1, which need every
  ranking among the types; the doubled histograms need only the two types
  with a and b on top.
-/

module

public import Mathlib
public import Information.Ladder

@[expose] public section

open Finset StrategicCount Certification

namespace CondorcetNaming

variable {m : ℕ}

/-! ### Two rankings with a and b on top -/

/-- A ranking along an injective key: smaller keys come first. -/
lemma perm_of_key (k : Fin m → ℕ) (hk : Function.Injective k) :
    ∃ σ : Equiv.Perm (Fin m), ∀ u v, k u < k v → σ u < σ v := by
  let s : Fin m → Fin m → Prop := fun u v => k u ≤ k v
  have hs : IsLinearOrder (Fin m) s :=
    { refl := fun u => le_refl (k u)
      trans := fun _ _ _ h1 h2 => le_trans h1 h2
      antisymm := fun u v h1 h2 => hk (le_antisymm h1 h2)
      total := fun u v => le_total (k u) (k v) }
  obtain ⟨σ, hσ⟩ := Ladder.exists_perm_of_linear s
  exact ⟨σ, fun u v h => hσ u v h.le fun e => by subst e; exact lt_irrefl _ h⟩

/-- A ranking with a first and b second. -/
lemma top_two {a b : Fin m} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin m), σ a < σ b ∧ ∀ z, z ≠ a → z ≠ b → σ a < σ z ∧ σ b < σ z := by
  classical
  let k : Fin m → ℕ := fun u => if u = a then 0 else if u = b then 1 else u.val + 2
  have hk : Function.Injective k := by
    intro u v h
    simp only [k] at h
    split_ifs at h <;> omega
  obtain ⟨σ, hσ⟩ := perm_of_key k hk
  refine ⟨σ, hσ a b (by simp [k, hab.symm]), fun z hza hzb => ⟨hσ a z (by simp [k, hza, hzb]),
    hσ b z (by simp [k, hza, hzb, hab.symm])⟩⟩

/-! ### Condorcet winners -/

variable {T ι : Type*} [Fintype T] (ρ : T → Equiv.Perm (Fin m))

/-- c is the Condorcet winner of the histogram h. -/
def IsCW (h : T → ℕ) (c : Fin m) : Prop :=
  ∀ z, z ≠ c → 0 < marg (fun t => sgn (ρ t) c z) h

/-- The strategic count, with the size, names the Condorcet winner: two
    histograms with the same count and size never have different ones. -/
def NamesCW (M : Matrix ι T ℤ) : Prop :=
  ∀ h h' : T → ℕ, cnt M h = cnt M h' → size h = size h' → ∀ c c',
    IsCW ρ h c → IsCW ρ h' c' → c = c'

omit [Fintype T] in
lemma sgn_swap (σ : Equiv.Perm (Fin m)) {a b : Fin m} (hab : a ≠ b) : sgn σ b a = -sgn σ a b := by
  have hne : σ a ≠ σ b := σ.injective.ne hab
  unfold sgn
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

lemma marg_ge (σ : T → Equiv.Perm (Fin m)) (u v : Fin m) (h : T → ℕ) :
    -(size h : ℤ) ≤ marg (fun t => sgn (σ t) u v) h := by
  unfold marg size
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  unfold sgn
  split_ifs <;> simp

/-- The doubled histogram with K₁ voters added at t₁ and K₂ at t₂. -/
def dbl [DecidableEq T] (h : T → ℕ) (t₁ t₂ : T) (K₁ K₂ : ℕ) : T → ℕ := fun t =>
  2 * h t + (if t = t₁ then K₁ else 0) + (if t = t₂ then K₂ else 0)

lemma marg_dbl [DecidableEq T] (μ : T → ℤ) (h : T → ℕ) (t₁ t₂ : T) (K₁ K₂ : ℕ) :
    marg μ (dbl h t₁ t₂ K₁ K₂) = 2 * marg μ h + K₁ * μ t₁ + K₂ * μ t₂ := by
  unfold marg dbl
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  ring_nf

lemma size_dbl [DecidableEq T] (h : T → ℕ) (t₁ t₂ : T) (K₁ K₂ : ℕ) :
    size (dbl h t₁ t₂ K₁ K₂) = 2 * size h + K₁ + K₂ := by
  unfold size dbl
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum]

lemma cnt_dbl [DecidableEq T] (M : Matrix ι T ℤ) {h h' : T → ℕ} (hc : cnt M h = cnt M h')
    (t₁ t₂ : T) (K₁ K₂ : ℕ) :
    cnt M (dbl h t₁ t₂ K₁ K₂) = cnt M (dbl h' t₁ t₂ K₁ K₂) := by
  funext i
  have := congr_fun hc i
  simp only [cnt, Matrix.mulVec, dotProduct, dbl] at this ⊢
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 : ℤ), ← Finset.mul_sum, this]

/-- **Corollary 8**, with two types that have a and b on top. -/
theorem cor8_of_tops [DecidableEq T] (M : Matrix ι T ℤ) {a b : Fin m} (hab : a ≠ b)
    {tA tB : T} (hA : ρ tA a < ρ tA b ∧ ∀ z, z ≠ a → z ≠ b → ρ tA a < ρ tA z ∧ ρ tA b < ρ tA z)
    (hB : ρ tB b < ρ tB a ∧ ∀ z, z ≠ b → z ≠ a → ρ tB b < ρ tB z ∧ ρ tB a < ρ tB z)
    (hnc : ¬ Certifies M (fun (_ : Unit) t => sgn (ρ t) a b)) :
    ∃ h h' : T → ℕ, cnt M h = cnt M h' ∧ size h = size h' ∧ IsCW ρ h a ∧ IsCW ρ h' b := by
  simp only [Certifies, not_forall, exists_prop] at hnc
  obtain ⟨h, h', hc, hs, -, hpos, hnpos⟩ := hnc
  rw [not_lt] at hnpos
  set μ := marg (fun t => sgn (ρ t) a b) h with hμ
  set μ' := marg (fun t => sgn (ρ t) a b) h' with hμ'
  -- n extra voters with b first: a stays just ahead in 2h, falls behind in 2h′
  let n : ℕ := (2 * μ - 1).toNat
  have hn : (n : ℤ) = 2 * μ - 1 := Int.toNat_of_nonneg (by omega)
  let K : ℕ := size h + 1
  refine ⟨dbl h tA tB K (K + n), dbl h' tA tB K (K + n), cnt_dbl M hc _ _ _ _, ?_, ?_, ?_⟩
  · rw [size_dbl, size_dbl, hs]
  · -- a wins in the doubled h
    intro z hza
    rw [marg_dbl]
    by_cases hzb : z = b
    · subst hzb
      have e1 : sgn (ρ tA) a z = 1 := by simp [sgn, hA.1]
      have e2 : sgn (ρ tB) a z = -1 := by simp [sgn, not_lt.mpr hB.1.le]
      rw [e1, e2, ← hμ]
      push_cast
      omega
    · have e1 : sgn (ρ tA) a z = 1 := by simp [sgn, (hA.2 z hza hzb).1]
      have e2 : sgn (ρ tB) a z = 1 := by simp [sgn, (hB.2 z hzb hza).2]
      rw [e1, e2]
      have := marg_ge ρ a z h
      push_cast
      omega
  · -- b wins in the doubled h′
    intro z hzb
    rw [marg_dbl]
    by_cases hza : z = a
    · subst hza
      have hsw : marg (fun t => sgn (ρ t) b z) h' = -μ' := by
        rw [hμ']
        unfold marg
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by
          show sgn (ρ t) b z * _ = -(sgn (ρ t) z b * _)
          rw [sgn_swap (ρ t) hzb]; ring
      have e1 : sgn (ρ tA) b z = -1 := by simp [sgn, not_lt.mpr hA.1.le]
      have e2 : sgn (ρ tB) b z = 1 := by simp [sgn, hB.1]
      rw [e1, e2, hsw]
      push_cast
      omega
    · have e1 : sgn (ρ tA) b z = 1 := by simp [sgn, (hA.2 z hza hzb).2]
      have e2 : sgn (ρ tB) b z = 1 := by simp [sgn, (hB.2 z hzb hza).1]
      rw [e1, e2]
      have := marg_ge ρ b z h'
      push_cast
      omega

/-- **Corollary 8.** If every ranking occurs among the types and M does not
    certify the comparison of a and b, two histograms with the same strategic
    count and size have the Condorcet winners a and b. -/
theorem cor8 [DecidableEq T] (hρ : Function.Surjective ρ) (M : Matrix ι T ℤ) {a b : Fin m}
    (hab : a ≠ b) (hnc : ¬ Certifies M (fun (_ : Unit) t => sgn (ρ t) a b)) :
    ∃ h h' : T → ℕ, cnt M h = cnt M h' ∧ size h = size h' ∧ IsCW ρ h a ∧ IsCW ρ h' b := by
  obtain ⟨σA, hA⟩ := top_two hab
  obtain ⟨σB, hB⟩ := top_two (Ne.symm hab)
  obtain ⟨tA, rfl⟩ := hρ σA
  obtain ⟨tB, rfl⟩ := hρ σB
  exact cor8_of_tops ρ M hab hA hB hnc

/-- **Corollary 8, second part.** A count that names the Condorcet winner
    certifies the comparison of every pair. -/
theorem cor8_names [DecidableEq T] (hρ : Function.Surjective ρ) (M : Matrix ι T ℤ)
    (hN : NamesCW ρ M) :
    Certifies M (fun (p : {p : Fin m × Fin m // p.1 ≠ p.2}) t => sgn (ρ t) p.1.1 p.1.2) := by
  intro h h' hc hs p hpos
  by_contra hneg
  have hnc : ¬ Certifies M (fun (_ : Unit) t => sgn (ρ t) p.1.1 p.1.2) := fun hC =>
    hneg (hC h h' hc hs () hpos)
  obtain ⟨g, g', hgc, hgs, hga, hgb⟩ := cor8 ρ hρ M p.2 hnc
  exact p.2 (hN g g' hgc hgs _ _ hga hgb)

end CondorcetNaming
