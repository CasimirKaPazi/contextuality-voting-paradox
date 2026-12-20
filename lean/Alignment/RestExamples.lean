/-
  The three examples of Section 4 of the working note *Where Strategic Reports Can Rest*
  (`notes/alignment/where-strategy-rests.md`), three voters each, in the setting of
  `ReportsRest.lean`. Lotteries as outcomes are the subtype `Lot`; `better u i q p` says that
  voter i strictly prefers q to p.

  * *A Condorcet winner exchanged by two of three.* Rankings bac, cab, abc: a is the sincere
    Condorcet winner (`ex1_cw`), the reports bca, cab, abc have none (`ex1_cycle`), and the first
    two voters gain from the uniform lottery, worth (1 + v)/3, exactly when v < 1/2
    (`ex1_gain`). For 1/2 < v ≤ 1 no majority has a lottery all its members prefer to a
    (`ex1_noMajority`), so by Proposition 4 the profile in which everyone reports a first is at
    rest against all coalitions under every Condorcet-consistent lottery rule (`ex1_rest`).
  * *A Condorcet winner exchanged by everyone.* Rankings axbc, bxca, cxab with utilities 1, 0.3,
    0.2, 0: x is the sincere Condorcet winner (`ex2_cw`), the reported cycle with x last has
    none (`ex2_cycle`), and every voter values x at 0.3 and the uniform lottery on a, b, c at
    0.4 (`ex2_all`).
  * *A cycle.* Rankings abc, bca, cab with the middle candidate worth v, 0 < v < 1: a
    majority-stable lottery exists exactly when v ≤ 1/2, and then the uniform lottery is one
    (`ex3`), by the note's argument: against a lottery that is not sure, each voter's expected
    utility is at least v, and the three add up to 1 + v.

    For v ≤ 1/2 the sincere reports are at rest against all coalitions, with the uniform lottery
    as outcome, under every Condorcet-consistent rule that gives the uniform lottery when the
    reports have no Condorcet winner (`ex3_rest`).
-/

module

public import Alignment.ReportsRest

@[expose] public section

open Finset ReportsRest

namespace RestExamples

/-- Lotteries over the candidates, as outcomes. -/
abbrev Lot (A : Type) [Fintype A] := {p : A → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

/-- The sure election of a, as a lottery. -/
noncomputable def sureL {A : Type} [Fintype A] [DecidableEq A] (a : A) : Lot A :=
  ⟨sure a, fun x => by unfold sure; split_ifs <;> norm_num, by simp [sure]⟩

/-- Voter i strictly prefers the lottery q to p. -/
def better {V A : Type} [Fintype A] (u : V → A → ℝ) (i : V) (q p : Lot A) : Prop :=
  eu p.1 (u i) < eu q.1 (u i)

/-- A ranking given by the positions of the candidates. -/
def rk {A : Type} (f : A → ℕ) (h : Function.Injective f) : Rk A := ⟨f, h⟩

/-! ### A Condorcet winner exchanged by two of three -/

section Ex1

/-- Candidates a, b, c are 0, 1, 2. The sincere rankings bac, cab, abc. -/
def R1 : Fin 3 → Rk (Fin 3) :=
  ![rk ![1, 0, 2] (by decide), rk ![1, 2, 0] (by decide), rk ![0, 1, 2] (by decide)]

/-- a is the sincere Condorcet winner. -/
lemma ex1_cw : CW R1 0 := by
  unfold CW count R1 rk
  decide

/-- The reports bca, cab, abc have no Condorcet winner. -/
def S1 : Fin 3 → Rk (Fin 3) :=
  ![rk ![2, 0, 1] (by decide), rk ![1, 2, 0] (by decide), rk ![0, 1, 2] (by decide)]

lemma ex1_cycle : ∀ x, ¬ CW S1 x := by
  unfold CW count S1 rk
  decide

/-- Utilities 1, v, 0 along each voter's ranking. -/
def u1 (v : ℝ) : Fin 3 → Fin 3 → ℝ := ![![v, 1, 0], ![v, 0, 1], ![1, v, 0]]

/-- The uniform lottery. -/
noncomputable def unif : Fin 3 → ℝ := fun _ => 1/3

/-- The first two voters gain from the cycle exactly when v < 1/2. -/
lemma ex1_gain (v : ℝ) (i : Fin 3) (hi : i ≠ 2) :
    eu (sure 0) (u1 v i) = v ∧ eu unif (u1 v i) = (1 + v) / 3 ∧
      (eu (sure 0) (u1 v i) < eu unif (u1 v i) ↔ v < 1/2) := by
  fin_cases i
  all_goals simp_all [eu, sure, unif, u1, Fin.sum_univ_three]
  all_goals constructor <;> [ring; constructor <;> intro h <;> linarith]

/-- For v > 1/2 no majority has a lottery that all its members prefer to a. -/
lemma ex1_noMajority {v : ℝ} (hv : 1/2 < v) (hv1 : v ≤ 1) (S : Finset (Fin 3))
    (hS : Fintype.card (Fin 3) < 2 * S.card) (ω : Lot (Fin 3)) :
    ¬ ∀ i ∈ S, better (u1 v) i ω (sureL 0) := by
  intro h
  obtain ⟨p, hp0, hp1⟩ := ω
  simp only [Fintype.card_fin] at hS
  simp only [better, sureL, eu, sure, Fin.sum_univ_three, u1] at h
  rw [Fin.sum_univ_three] at hp1
  by_cases h2 : (2 : Fin 3) ∈ S
  · have := h 2 h2
    simp at this
    nlinarith [hp0 0, hp0 1, hp0 2]
  · have h01 : (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S := by
      by_contra hno
      have : S ⊆ {0} ∨ S ⊆ {1} := by
        rcases not_and_or.mp hno with h0 | h1
        · right
          intro j hj
          fin_cases j <;> simp_all
        · left
          intro j hj
          fin_cases j <;> simp_all
      rcases this with hs | hs <;> have := card_le_card hs <;> simp at this <;> omega
    have a := h 0 h01.1
    have b := h 1 h01.2
    simp at a b
    nlinarith [hp0 0, hp0 1, hp0 2]

/-- The profile in which everyone reports a first. -/
def A1 : Fin 3 → Rk (Fin 3) := fun _ => rk ![0, 1, 2] (by decide)

/-- **The first example**: for v > 1/2 the profile in which everyone reports a first is at rest
against all coalitions, under every Condorcet-consistent lottery rule. -/
theorem ex1_rest {v : ℝ} (hv : 1/2 < v) (hv1 : v ≤ 1) {F : (Fin 3 → Rk (Fin 3)) → Lot (Fin 3)}
    (hF : CondCons sureL F) : AtRest (better (u1 v)) F (Fintype.card (Fin 3)) A1 :=
  prop4 (better := better (u1 v)) (by decide) hF (fun _ _ => lt_irrefl _)
    (ex1_noMajority hv hv1) (fun _ y hy => by fin_cases y <;> simp_all [A1, rk])

end Ex1

/-! ### A Condorcet winner exchanged by everyone -/

section Ex2

/-- Candidates a, x, b, c are 0, 1, 2, 3. The sincere rankings axbc, bxca, cxab. -/
def R2 : Fin 3 → Rk (Fin 4) :=
  ![rk ![0, 1, 2, 3] (by decide), rk ![3, 1, 0, 2] (by decide), rk ![2, 1, 3, 0] (by decide)]

/-- x is the sincere Condorcet winner. -/
lemma ex2_cw : CW R2 1 := by
  unfold CW count R2 rk
  decide

/-- The cycle with x last, abcx, bcax, cabx, has no Condorcet winner. -/
def S2 : Fin 3 → Rk (Fin 4) :=
  ![rk ![0, 3, 1, 2] (by decide), rk ![2, 3, 0, 1] (by decide), rk ![1, 3, 2, 0] (by decide)]

lemma ex2_cycle : ∀ y, ¬ CW S2 y := by
  unfold CW count S2 rk
  decide

/-- The value of a position. -/
noncomputable def val (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 3/10 else if k = 2 then 2/10 else 0

/-- Utilities 1, 0.3, 0.2, 0 along each voter's ranking. -/
noncomputable def u2 (i : Fin 3) (y : Fin 4) : ℝ := val ((R2 i).1 y)

/-- The uniform lottery on a, b, c. -/
noncomputable def unif3 : Fin 4 → ℝ := ![1/3, 0, 1/3, 1/3]

/-- **The second example**: x is worth 0.3 to everyone and the uniform lottery on a, b, c 0.4;
so every voter strictly prefers it to the sincere Condorcet winner. -/
theorem ex2_all (i : Fin 3) : eu (sure 1) (u2 i) = 3/10 ∧ eu unif3 (u2 i) = 2/5 := by
  fin_cases i <;>
    simp [eu, sure, unif3, u2, R2, rk, Fin.sum_univ_four, val] <;> norm_num

end Ex2

/-! ### A cycle -/

section Ex3

/-- The rankings abc, bca, cab: voter i ranks i first, i + 1 second, i + 2 last, with utilities
1, v, 0. -/
def u3 (v : ℝ) (i : Fin 3) (y : Fin 3) : ℝ := if y = i then 1 else if y = i + 1 then v else 0

lemma eu3 (v : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) : eu p (u3 v i) = p i + v * p (i + 1) := by
  fin_cases i <;> simp [eu, u3, Fin.sum_univ_three] <;> ring

/-- The voters' expected utilities add up to 1 + v. -/
lemma eu3_sum (v : ℝ) (p : Fin 3 → ℝ) (hp : ∑ x, p x = 1) :
    eu p (u3 v 0) + eu p (u3 v 1) + eu p (u3 v 2) = 1 + v := by
  rw [Fin.sum_univ_three] at hp
  simp only [eu3]
  have : (1 : Fin 3) + 1 = 2 := rfl
  have : (2 : Fin 3) + 1 = 0 := rfl
  simp_all
  linear_combination (1 + v) * hp

/-- **The third example**: for 0 < v < 1, a majority-stable lottery exists exactly when
v ≤ 1/2, and then the uniform lottery is one. -/
theorem ex3 {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (∃ p : Fin 3 → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ Stable (u3 v) p) ↔ v ≤ 1/2 := by
  constructor
  · rintro ⟨p, hp0, hp1, hst⟩
    -- two voters in `above` for the same candidate are one
    have one : ∀ x i j, i ∈ above (u3 v) p x → j ∈ above (u3 v) p x → i = j := by
      intro x i j hi hj
      have := hst x
      simp only [Fintype.card_fin, not_lt] at this
      exact card_le_one.mp (by omega) i hi j hj
    have mem : ∀ x i, i ∈ above (u3 v) p x ↔ eu p (u3 v i) < u3 v i x := by
      intro x i; simp [above]
    simp only [mem, eu3] at one
    rw [Fin.sum_univ_three] at hp1
    have h0 := hp0 0
    have h1 := hp0 1
    have h2 := hp0 2
    by_contra hv
    push Not at hv
    -- c0: the voter whose favourite is 0 and the voter for whom 0 is second do not both prefer 0
    have c0 := one 0 0 2
    have c1 := one 1 1 0
    have c2 := one 2 2 1
    have e10 : (1 : Fin 3) + 1 = 2 := rfl
    have e20 : (2 : Fin 3) + 1 = 0 := rfl
    simp only [u3, e10, e20, zero_add, ↓reduceIte] at c0 c1 c2
    norm_num at c0 c1 c2
    have hsum : v * p 0 + v * p 1 + v * p 2 = v := by linear_combination v * hp1
    by_cases f0 : p 0 = 1
    · have := c2 (by nlinarith)
      nlinarith
    by_cases f1 : p 1 = 1
    · have := c0 (by nlinarith)
      nlinarith
    by_cases f2 : p 2 = 1
    · have := c1 (by nlinarith)
      nlinarith
    have a0 : p 0 + v * p 1 < 1 := by
      rcases h1.lt_or_eq with h | h
      · nlinarith
      · rw [← h]; have := lt_of_le_of_ne (show p 0 ≤ 1 by linarith) f0; linarith
    have a1 : p 1 + v * p 2 < 1 := by
      rcases h2.lt_or_eq with h | h
      · nlinarith
      · rw [← h]; have := lt_of_le_of_ne (show p 1 ≤ 1 by linarith) f1; linarith
    have a2 : p 2 + v * p 0 < 1 := by
      rcases h0.lt_or_eq with h | h
      · nlinarith
      · rw [← h]; have := lt_of_le_of_ne (show p 2 ≤ 1 by linarith) f2; linarith
    have b0 := c0 a0
    have b1 := c1 a1
    have b2 := c2 a2
    linarith
  · intro hv
    refine ⟨unif, fun _ => by norm_num [unif], by norm_num [unif, Fin.sum_univ_three], ?_⟩
    intro x hx
    -- only the voter whose favourite is x prefers x to the uniform lottery
    have hsub : above (u3 v) unif x ⊆ {x} := by
      intro i hi
      simp only [above, mem_filter, mem_univ, true_and, eu3, unif] at hi
      simp only [mem_singleton]
      by_contra hix
      unfold u3 at hi
      split_ifs at hi with k1 k2
      · exact hix k1.symm
      · linarith
      · linarith
    have hc := card_le_card hsub
    rw [card_singleton] at hc
    simp only [Fintype.card_fin] at hx
    omega

/-- The sincere reports abc, bca, cab. -/
def R3 : Fin 3 → Rk (Fin 3) :=
  ![rk ![0, 1, 2] (by decide), rk ![2, 0, 1] (by decide), rk ![1, 2, 0] (by decide)]

lemma ex3_cycle : ∀ x, ¬ CW R3 x := by
  unfold CW count R3 rk
  decide

/-- A voter ranks the candidate before their favourite in the cycle above the next one. -/
lemma R3_above : ∀ i x : Fin 3, i ≠ x → ¬ (R3 i).1 x < (R3 i).1 (x + 2) := by
  unfold R3 rk
  decide

/-- The uniform lottery, as an outcome. -/
noncomputable def unifL : Lot (Fin 3) :=
  ⟨unif, fun _ => by norm_num [unif], by norm_num [unif, Fin.sum_univ_three]⟩

/-- **The third example, the uniform lottery rests**: for v ≤ 1/2 the sincere reports are at rest
against all coalitions, under every Condorcet-consistent rule that gives the uniform lottery when
the reports of the three voters have no Condorcet winner. Only the voter whose favourite is x
prefers x to the uniform lottery, and alone that voter cannot make x the Condorcet winner. -/
theorem ex3_rest {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1/2) {F : (Fin 3 → Rk (Fin 3)) → Lot (Fin 3)}
    (hF : CondCons sureL F) (hU : ∀ R, (∀ x, ¬ CW R x) → F R = unifL) :
    F R3 = unifL ∧ AtRest (better (u3 v)) F (Fintype.card (Fin 3)) R3 := by
  refine ⟨hU R3 ex3_cycle, fun C hC _ R' hR' h => ?_⟩
  rw [hU R3 ex3_cycle] at h
  by_cases hx : ∃ x, CW R' x
  · obtain ⟨x, hx⟩ := hx
    rw [hF R' x hx] at h
    have only : ∀ i ∈ C, i = x := fun i hi => by
      have h1 : eu unif (u3 v i) < eu (sure x) (u3 v i) := h i hi
      rw [eu3] at h1
      have h2 : eu (sure x) (u3 v i) = u3 v i x := by simp [eu, sure]
      rw [h2] at h1
      by_contra hne
      unfold u3 unif at h1
      rw [ite_eq_right (Ne.symm hne)] at h1
      split_ifs at h1 <;> linarith
    have h3 := hx (x + 2) ((by decide : ∀ y : Fin 3, y + 2 ≠ y) x)
    have h4 : count R' x (x + 2) ≤ 1 := by
      refine (card_le_card (t := {x}) fun i hi => ?_).trans (card_singleton x).le
      rw [mem_singleton]
      by_contra hne
      have hlt := (mem_filter.1 hi).2
      rw [hR' i fun hiC => hne (only i hiC)] at hlt
      exact R3_above i x hne hlt
    rw [Fintype.card_fin] at h3
    omega
  · obtain ⟨i, hi⟩ := hC
    have h1 := h i hi
    rw [hU R' fun x hx' => hx ⟨x, hx'⟩] at h1
    exact lt_irrefl _ h1

end Ex3

end RestExamples
