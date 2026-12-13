/-
  The first row of the table of *Four Levels of Obstruction in Social Choice*, Section 4 (and of
  *Consistency as an Extension Problem*, Section 3d): for three alternatives and electorates of
  at most two voters, there is a neutral, anonymous, consistent Condorcet extension.

  Encoding as in `ConsistencyCertificates.lean` and `ConsistencyExistence.lean`: a profile counts
  the voters holding each of the six rankings abc, acb, bac, bca, cab, cba, so every rule is
  anonymous. A renaming f of the alternatives acts on rankings (`renV`, with `renV_spec`: the
  renamed ranking puts f x where the old one put x) and on profiles (`ren`). A rule is neutral up
  to N voters if renaming the profile renames the winner (`Neutral`).

  * `W2`: the rule. It elects the Condorcet winner where there is one, and otherwise a candidate
    whom no voter ranks first (`noTop`). On at most two voters without a Condorcet winner the two
    voters rank different candidates first, so exactly one candidate is ranked first by neither.
    The rule is ours; the draft claims only that such a rule exists.
  * `W2_cond`: it elects the Condorcet winner, on every electorate.
  * `W2_cons`: it is consistent on joins of non-empty electorates of at most two voters together.
  * `W2_neutral`: it is neutral on non-empty electorates of up to two voters, for every
    permutation of the alternatives. The empty electorate is left out: every renaming fixes it,
    so no rule is neutral there. Consistency concerns non-empty electorates only.
  * `neutral_two`: the three together.

  Neutrality forces this choice at some profiles: at abc + bac the renaming that exchanges a and b
  fixes the profile, so a neutral rule must elect c. From three voters on no neutral rule exists
  (`ProfileFacts.no_anonymous_neutral_rule`, the Condorcet profile). The row as a level of one
  scenario in the frame of `Scenarios.lean` is not stated here.
-/

module

public import Consistency.ConsistencyExistence

@[expose] public section

namespace NeutralTwo

open ConsistencyCertificates ConsistencyExistence

/-! ### Renamings -/

/-- The ranking with each alternative x renamed to f x (for f a permutation). -/
def renV (f : Fin 3 → Fin 3) (v : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? (fun u => decide (∀ x, rk u (f x) = rk v x))).getD 0

/-- The renamed ranking puts f x where the old one put x. -/
lemma renV_spec : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    ∀ v x, rk (renV ![a, b, c] v) (![a, b, c] x) = rk v x := by decide

/-- A renaming of the alternatives acting on a profile: the count of ranking u is the count of
the rankings renamed to u. -/
def ren (f : Fin 3 → Fin 3) (p : Prof) : Prof :=
  fun u => (((List.finRange 6).filter (fun v => renV f v == u)).map p).sum

/-- Neutral on non-empty electorates of up to N voters: renaming the profile renames the
winner. (At the empty profile, which every renaming fixes, no rule is neutral.) -/
def Neutral (N : ℕ) (W : Prof → Fin 3) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3), ∀ p, 0 < size p → size p ≤ N → W (ren σ p) = σ (W p)

/-! ### The rule -/

/-- The candidate ranked first in each ranking. -/
def topOf : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- A candidate whom no voter ranks first (a, if there is none). -/
def noTop (p : Prof) : Fin 3 :=
  ((List.finRange 3).find? (fun x => (List.finRange 6).all (fun v => p v == 0 || topOf v != x))).getD 0

/-- The Condorcet winner, if any. -/
def cw? (p : Prof) : Option (Fin 3) := (List.finRange 3).find? (fun x => decide (CW p x))

/-- **The rule.** -/
def W2 (p : Prof) : Fin 3 :=
  match cw? p with
  | some x => x
  | none => noTop p

lemma cw_unique {p : Prof} {x y : Fin 3} (hx : CW p x) (hy : CW p y) : x = y := by
  by_contra h
  have h1 := hx y (Ne.symm h)
  have h2 := hy x h
  omega

/-- **The rule elects the Condorcet winner**, on every electorate. -/
theorem W2_cond : ∀ N, CondDet N W2 := by
  intro N p x _ hx
  unfold W2
  cases h : cw? p with
  | none =>
    exfalso
    unfold cw? at h
    rw [List.find?_eq_none] at h
    exact h x (List.mem_finRange x) (decide_eq_true hx)
  | some y =>
    unfold cw? at h
    have hy := List.find?_some h
    exact cw_unique (of_decide_eq_true hy) hx

/-! ### Profiles of at most two voters -/

/-- A non-empty profile is one voter more than a profile one smaller. -/
lemma peel {p : Prof} (hp : 0 < size p) : ∃ u q, p = one u + q ∧ size q + 1 = size p := by
  obtain ⟨u, hu⟩ : ∃ u, 0 < p u := by
    by_contra h
    push Not at h
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    unfold size at hp
    omega
  refine ⟨u, Function.update p u (p u - 1), ?_, ?_⟩
  · funext w
    by_cases hw : w = u
    · subst hw
      simp only [one, Pi.add_apply, Pi.single_eq_same, Function.update_self]
      omega
    · simp only [one, Pi.add_apply, Pi.single_eq_of_ne hw, Function.update_of_ne hw, zero_add]
  · fin_cases u <;> simp [size] at hu ⊢ <;> omega

lemma size_zero {p : Prof} (h : size p = 0) : p = 0 := by
  funext w
  unfold size at h
  fin_cases w <;> simp <;> omega

/-- The profiles of at most two voters: none, one, or two voters. -/
lemma le_two {p : Prof} (h : size p ≤ 2) :
    p = 0 ∨ (∃ u, p = one u) ∨ ∃ u v, p = one u + one v := by
  by_cases h0 : size p = 0
  · exact Or.inl (size_zero h0)
  obtain ⟨u, q, rfl, hq⟩ := peel (by omega : 0 < size p)
  by_cases h1 : size q = 0
  · rw [size_zero h1, add_zero]
    exact Or.inr (Or.inl ⟨u, rfl⟩)
  obtain ⟨v, r, rfl, hr⟩ := peel (by omega : 0 < size q)
  have : size r = 0 := by omega
  rw [size_zero this, add_zero]
  exact Or.inr (Or.inr ⟨u, v, rfl⟩)

lemma size_one (u : Fin 6) : size (one u) = 1 := by
  fin_cases u <;> rfl

lemma size_add (p q : Prof) : size (p + q) = size p + size q := by
  simp only [size, Pi.add_apply]
  ring

/-! ### Consistency -/

lemma cons_check : ∀ u v : Fin 6, W2 (one u) = W2 (one v) → W2 (one u + one v) = W2 (one u) := by
  decide

/-- **Consistency on joins of at most two voters.** -/
theorem W2_cons : ConsDet 2 W2 := by
  intro p q hp hq hs hpq
  rw [size_add] at hs
  obtain ⟨u, p', rfl, hp'⟩ := peel hp
  obtain ⟨v, q', rfl, hq'⟩ := peel hq
  have e1 : size p' = 0 := by omega
  have e2 : size q' = 0 := by omega
  rw [size_zero e1, size_zero e2, add_zero, add_zero] at hpq ⊢
  exact cons_check u v hpq

/-! ### Neutrality -/

lemma neutral_check : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    (∀ u, W2 (ren ![a, b, c] (one u)) = ![a, b, c] (W2 (one u))) ∧
    ∀ u v, W2 (ren ![a, b, c] (one u + one v)) = ![a, b, c] (W2 (one u + one v)) := by
  decide

lemma perm_eq (σ : Equiv.Perm (Fin 3)) : (σ : Fin 3 → Fin 3) = ![σ 0, σ 1, σ 2] := by
  funext x
  fin_cases x <;> rfl

/-- **Neutrality up to two voters.** -/
theorem W2_neutral : Neutral 2 W2 := by
  intro σ p hp0 hp
  have hn := neutral_check (σ 0) (σ 1) (σ 2) (fun h => by simpa using σ.injective h)
    (fun h => by simpa using σ.injective h) (fun h => by simpa using σ.injective h)
  rw [perm_eq σ]
  rcases le_two hp with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
  · simp [size] at hp0
  · exact hn.1 u
  · exact hn.2 u v

/-- **The first row of the table.** For three alternatives and at most two voters there is an
anonymous, neutral, consistent Condorcet extension. -/
theorem neutral_two : ∃ W : Prof → Fin 3, CondDet 2 W ∧ ConsDet 2 W ∧ Neutral 2 W :=
  ⟨W2, W2_cond 2, W2_cons, W2_neutral⟩

end NeutralTwo
