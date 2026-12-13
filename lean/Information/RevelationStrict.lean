/-
  Proposition 4 of *What a Ballot Reveals*
  (`notes/strategy/strategic-information/revelation.md`, Section 4) for strict
  rankings: if filling in the ballot from the voter's strict ranking is always
  a dominant ballot, and filled ballots can make three different winners, then
  on filled ballots the method is a dictatorship (`prop4_strict`). The version
  with Gibbard's orderings, ties allowed, is `Revelation.prop4`. Finitely many
  voters and candidates; the ballots may be of any kind.

  The proof is the revelation principle, with Gibbard's random dictatorship
  theorem (`RandomDictatorship.random_dictatorship`) in place of the theorem of
  Gibbard and Satterthwaite for strict preferences.
  * `fill_sp`: the method composed with the filling (`fill`) is strategy-proof
    on strict rankings.
  * `res_eq`: its winner depends on each voter's ranking only through the order
    of the winners it can reach (the set A), since two rankings that agree on A
    give the same winner, by strategy-proofness both ways.
  * On rankings of A, extended with A on top (`ArrowGeneral.extR`), the
    composite is a strategy-proof rule onto A that is unanimous. Read as a
    lottery rule with probabilities 0 and 1, it is SD-strategy-proof, so the
    random dictatorship theorem makes it a mixture of dictatorships, and the
    probabilities 0 and 1 leave a single dictator.
-/

module

public import Strategy.RandomDictatorship
public import Consistency.ArrowGeneral

@[expose] public section

open Finset GSScenario GSCorollary

namespace RevelationStrict

local notation "Rk" => PathPinning.Rk

variable {I X Bal : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- The filled ballot `φ ρ` is dominant for every voter at every strict
    ranking ρ: whatever the others' ballots, it never gives a winner that ρ
    ranks strictly below the winner of another ballot. -/
def DominantS (g : (I → Bal) → X) (φ : Rk X → Bal) : Prop :=
  ∀ (ρ : Rk X) (k : I) (b : I → Bal), ρ.1 (g b) (g (Function.update b k (φ ρ))) = false

/-- The method composed with the filling of ballots. -/
def fill (g : (I → Bal) → X) (φ : Rk X → Bal) : (I → Rk X) → X := fun π => g fun i => φ (π i)

omit [Fintype I] in
/-- The composite is strategy-proof: reporting the true ranking is never worse. -/
lemma fill_sp {g : (I → Bal) → X} {φ : Rk X → Bal} (hφ : DominantS g φ) (π : I → Rk X) (k : I)
    (ρ ρ' : Rk X) :
    ρ.1 (fill g φ (Function.update π k ρ')) (fill g φ (Function.update π k ρ)) = false := by
  have h := hφ ρ k (fun i => φ (Function.update π k ρ' i))
  have e : Function.update (fun i => φ (Function.update π k ρ' i)) k (φ ρ) =
      fun i => φ (Function.update π k ρ i) := by
    funext i; by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [e] at h
  exact h

omit [Fintype I] in
/-- Profiles that agree, voter by voter, after restriction to a set of
    alternatives that contains all outcomes have the same outcome. -/
lemma res_eq {h : (I → Rk X) → X}
    (hsp : ∀ π k (ρ ρ' : Rk X), ρ.1 (h (Function.update π k ρ')) (h (Function.update π k ρ)) = false)
    (A : Finset X) (hA : ∀ π, h π ∈ A) [Finite I] (π π' : I → Rk X)
    (he : ∀ i, ArrowGeneral.res A (π i) = ArrowGeneral.res A (π' i)) : h π = h π' := by
  have : Fintype I := Fintype.ofFinite I
  have one : ∀ (Q : I → Rk X) k (ρ : Rk X), ArrowGeneral.res A (Q k) = ArrowGeneral.res A ρ →
      h (Function.update Q k ρ) = h Q := by
    intro Q k ρ hr
    set x := h (Function.update Q k ρ)
    set y := h Q
    have h1 := hsp Q k ρ (Q k)
    have h2 := hsp Q k (Q k) ρ
    rw [Function.update_eq_self] at h1 h2
    by_contra hxy
    have hx : x ∈ A := hA _
    have hy : y ∈ A := hA _
    have e : (Q k).1 x y = ρ.1 x y := by
      have := congrArg (fun σ : Rk A => σ.1 ⟨x, hx⟩ ⟨y, hy⟩) hr
      simpa [ArrowGeneral.res] using this
    rcases PathPinning.total ρ hxy with h3 | h3
    · rw [← e, h2] at h3; exact absurd h3 (by simp)
    · rw [h1] at h3; exact absurd h3 (by simp)
  have hS : ∀ S : Finset I, h (fun i => if i ∈ S then π' i else π i) = h π := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (fun i => if i ∈ insert a S then π' i else π i) =
          Function.update (fun i => if i ∈ S then π' i else π i) a (π' a) := by
        funext i; by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rw [e, one _ _ _ (by simp [ha, he a]), ih]
  have := hS univ
  simp only [mem_univ, ↓reduceIte] at this
  exact this.symm

omit [Fintype I] [DecidableEq I] in
lemma isTop_extR (A : Finset X) {ρ : Rk A} {a : A} (h : IsTop ρ a) :
    IsTop (ArrowGeneral.extR A ρ) a.1 := by
  intro y hy
  by_cases hyA : y ∈ A
  · rw [ArrowGeneral.extR_val A ρ a.2 hyA]
    exact h ⟨y, hyA⟩ (fun e => hy (by rw [← e]))
  · simp [ArrowGeneral.extR, a.2, hyA]

/-- **Proposition 4 of *What a Ballot Reveals*, for strict rankings.** If
    filling in the ballot from the ranking is always a dominant ballot, and
    filled ballots can make three different winners, then on filled ballots the
    method is a dictatorship: some voter can force every winner that filled
    ballots can reach. -/
theorem prop4_strict (g : (I → Bal) → X) (φ : Rk X → Bal) (hφ : DominantS g φ)
    (Q₁ Q₂ Q₃ : I → Rk X) (h₁₂ : fill g φ Q₁ ≠ fill g φ Q₂) (h₁₃ : fill g φ Q₁ ≠ fill g φ Q₃)
    (h₂₃ : fill g φ Q₂ ≠ fill g φ Q₃) :
    ∃ k, ∀ Q₀ : I → Rk X, ∃ t : Rk X, ∀ Q, Q k = t → fill g φ Q = fill g φ Q₀ := by
  classical
  set h := fill g φ
  have hsp := fill_sp hφ
  let A : Finset X := univ.image h
  have hA : ∀ π, h π ∈ A := fun π => mem_image_of_mem h (mem_univ π)
  have hA3 : 3 ≤ Fintype.card A := by
    rw [Fintype.card_coe]
    have hsub : ({h Q₁, h Q₂, h Q₃} : Finset X) ⊆ A := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hA _
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [h₁₂, h₁₃]), card_pair h₂₃] at this
    omega
  have hI : Nonempty I := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h₁₂ (congrArg h (Subsingleton.elim Q₁ Q₂))
  -- the rule on rankings of the attainable winners
  let h' : (I → Rk A) → A := fun π' => ⟨h fun i => ArrowGeneral.extR A (π' i), hA _⟩
  have hres : ∀ π, h π = (h' fun i => ArrowGeneral.res A (π i)).1 := fun π =>
    res_eq hsp A hA π _ fun i => by rw [ArrowGeneral.res_extR]
  have hext : ∀ (π' : I → Rk A) k (ρ : Rk A),
      (fun i => ArrowGeneral.extR A (Function.update π' k ρ i)) =
        Function.update (fun i => ArrowGeneral.extR A (π' i)) k (ArrowGeneral.extR A ρ) := by
    intro π' k ρ; funext i; by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  have hsp' : ∀ π' k (ρ ρ' : Rk A),
      ρ.1 (h' (Function.update π' k ρ')) (h' (Function.update π' k ρ)) = false := by
    intro π' k ρ ρ'
    have := hsp (fun i => ArrowGeneral.extR A (π' i)) k (ArrowGeneral.extR A ρ)
      (ArrowGeneral.extR A ρ')
    rw [← hext, ← hext, ArrowGeneral.extR_val A ρ (hA _) (hA _)] at this
    exact this
  -- unanimity on the attainable winners
  have hun : ∀ (π' : I → Rk A) (a : A), (∀ i, IsTop (π' i) a) → h' π' = a := by
    intro π' a ha
    obtain ⟨π₀, -, hπ₀⟩ := mem_image.mp a.2
    apply Subtype.ext
    show h (fun i => ArrowGeneral.extR A (π' i)) = a.1
    have step : ∀ S : Finset I,
        h (fun i => if i ∈ S then ArrowGeneral.extR A (π' i) else π₀ i) = a.1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using hπ₀
      | insert b S hb ih =>
        set Q := fun i => if i ∈ S then ArrowGeneral.extR A (π' i) else π₀ i
        have e : (fun i => if i ∈ insert b S then ArrowGeneral.extR A (π' i) else π₀ i) =
            Function.update Q b (ArrowGeneral.extR A (π' b)) := by
          funext i; by_cases hi : i = b
          · subst hi; simp
          · simp [Q, hi]
        rw [e]
        have h1 := hsp Q b (ArrowGeneral.extR A (π' b)) (Q b)
        rw [Function.update_eq_self] at h1
        change (ArrowGeneral.extR A (π' b)).1 (h Q)
          (h (Function.update Q b (ArrowGeneral.extR A (π' b)))) = false at h1
        rw [ih] at h1
        by_contra hne
        rw [isTop_extR A (ha b) _ hne] at h1
        exact absurd h1 (by simp)
    simpa using step univ
  -- as a lottery rule with probabilities 0 and 1
  let L : (I → Rk A) → A → ℝ := fun π' x => if h' π' = x then 1 else 0
  have hL0 : ∀ π' x, 0 ≤ L π' x := fun π' x => by simp only [L]; split_ifs <;> norm_num
  have hL1 : ∀ π', ∑ x, L π' x = 1 := fun π' => by simp [L]
  have hLsp : SDSPRule L := by
    intro π' k ρ τ U hU
    simp only [L, Finset.sum_ite_eq]
    split_ifs with hy hx hx
    · exact le_rfl
    · exfalso
      have h1 := hsp' π' k ρ τ
      have hne : h' (Function.update π' k ρ) ≠ h' (Function.update π' k τ) :=
        fun e => hx (e ▸ hy)
      rcases PathPinning.total ρ hne with h2 | h2
      · exact hx (hU _ _ hy h2)
      · rw [h1] at h2; exact absurd h2 (by simp)
    · norm_num
    · exact le_rfl
  have hLU : Unanimous L := fun π' a ha => by simp [L, hun π' a ha]
  obtain ⟨lam, hl0, hl1, hLD⟩ := RandomDictatorship.random_dictatorship hA3 hL0 hL1 hLsp hLU
  -- a single dictator
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
  have : Nonempty A := ⟨a⟩
  have hlam01 : ∀ k, lam k = 0 ∨ lam k = 1 := by
    intro k
    let P : I → Rk A := fun i => if i = k then GSTopTwo.ballot a a else GSTopTwo.ballot b b
    have hv : LD lam P a = lam k := by
      unfold LD
      rw [Fintype.sum_eq_single k]
      · simp [P, isTop_ballot]
      · intro i hi
        have hnt : ¬ IsTop (P i) a := fun ht =>
          hab (isTop_unique ht (by simpa [P, hi] using isTop_ballot b))
        simp [hnt]
    have := hLD P a
    rw [hv] at this
    simp only [L] at this
    split_ifs at this
    · right; linarith
    · left; linarith
  obtain ⟨k, hk⟩ : ∃ k, lam k = 1 := by
    by_contra hno
    push Not at hno
    have : ∑ i, lam i = 0 := sum_eq_zero fun i _ => (hlam01 i).resolve_right (hno i)
    linarith
  have hdict : ∀ π', h' π' = topOf (π' k) := by
    intro π'
    have hv := hLD π' (topOf (π' k))
    have hge : lam k ≤ LD lam π' (topOf (π' k)) := by
      unfold LD
      have := single_le_sum (f := fun i => if IsTop (π' i) (topOf (π' k)) then lam i else 0)
        (fun i _ => by split_ifs <;> simp [hl0 i]) (mem_univ k)
      simpa [topOf_spec (π' k)] using this
    simp only [L] at hv
    by_contra hne
    simp only [hne, ↓reduceIte] at hv
    linarith
  refine ⟨k, fun Q₀ => ?_⟩
  let a₀ : A := ⟨h Q₀, hA Q₀⟩
  refine ⟨ArrowGeneral.extR A (GSTopTwo.ballot a₀ a₀), fun Q hQ => ?_⟩
  rw [hres Q, hdict, hQ, ArrowGeneral.res_extR]
  exact congrArg Subtype.val (isTop_unique (topOf_spec _) (isTop_ballot a₀))

end RevelationStrict
