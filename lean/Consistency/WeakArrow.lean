/-
  Weak compatibility in Arrow's scenario for three alternatives: the gap in the additivity of
  power is the signalling (*Four Levels of Obstruction in Social Choice*, Section 5, "The gap is
  the signalling").

  Setting as in `ProbabilisticArrow.lean`: issues 1, 2, 3 are the pairs ab, bc, ca, a profile is
  given by its three columns `A B C` (the voters with bit 1), admissible when no voter has all
  three bits equal (`ArrowProb.Adm`), and the model is a lottery `e A B C x y z` over social
  triples at every admissible profile, with probability zero on 000 and 111. Weak compatibility:
  the probability `p_j` of social bit 1 on issue `j` is a function of that issue's column alone
  (`WeakModel`). The joint probabilities `jq12`, `jq23`, `jq31` are read off the lottery at each
  profile, so they may depend on all three columns. Unanimity: `p_j univ = 1`, `p_j ∅ = 0`.

  * `same_beta`: all three issues have the same function β = `p1`, and
    β(S) + β(Sᶜ) = 1 (`beta_compl`), from the two profiles with columns S and Sᶜ on two issues
    and all voters or no voter on the third.
  * `gap_identity`: at a partition A, B, C of the voters,
    β(A) + β(B) − β(A ∪ B) = β(A) + β(B) + β(C) − 1 = q₁₂ + q₂₃ + q₃₁.
  * `q12_vanish`, `q23_vanish`, `q31_vanish`: each joint probability vanishes at the profile
    with the same two columns and all voters in the third.
  * `gap_signalling`: hence the gap is the sum of three differences, each of one joint
    probability between two profiles that agree on its two columns.
  * `gap_bounds`: the gap lies between 0 and ½.

  Not here: that the coin rule attains ½, and the case of four and five alternatives (Dridi's
  description of the polytope of rankings).
-/

module

public import Consistency.ProbabilisticArrow

@[expose] public section

open Finset ArrowProb

namespace WeakArrow

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A weakly compatible model: at every admissible profile a lottery over social triples without
000 and 111, whose single marginals are functions of their own column. -/
def WeakModel (e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ)
    (p1 p2 p3 : Finset I → ℝ) : Prop :=
  ∀ A B C, Adm A B C →
    (∀ x y z, 0 ≤ e A B C x y z) ∧ e A B C false false false = 0 ∧ e A B C true true true = 0 ∧
    (∑ x, ∑ y, ∑ z, e A B C x y z) = 1 ∧
    p1 A = ∑ y, ∑ z, e A B C true y z ∧ p2 B = ∑ x, ∑ z, e A B C x true z ∧
    p3 C = ∑ x, ∑ y, e A B C x y true

/-- The joint probability of bit 1 on issues 1 and 2, at a profile. -/
def jq12 (e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ) (A B C : Finset I) : ℝ :=
  ∑ z, e A B C true true z

/-- The joint probability of bit 1 on issues 2 and 3, at a profile. -/
def jq23 (e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ) (A B C : Finset I) : ℝ :=
  ∑ x, e A B C x true true

/-- The joint probability of bit 1 on issues 3 and 1, at a profile. -/
def jq31 (e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ) (A B C : Finset I) : ℝ :=
  ∑ y, e A B C true y true

/-- The model with the issues rotated 1 → 2 → 3 → 1. -/
def rotE (e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ) :
    Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ :=
  fun B C A y z x => e A B C x y z

variable {e : Finset I → Finset I → Finset I → Bool → Bool → Bool → ℝ} {p1 p2 p3 : Finset I → ℝ}

omit [Fintype I] [DecidableEq I] in
lemma WeakModel.rot (h : WeakModel e p1 p2 p3) : WeakModel (rotE e) p2 p3 p1 := by
  intro B C A hadm
  obtain ⟨hn, h0, h1, hs, e1, e2, e3⟩ := h A B C hadm.rot.rot
  simp only [Fintype.sum_bool] at hs e1 e2 e3
  refine ⟨fun y z x => hn x y z, h0, h1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rotE, Fintype.sum_bool] <;> linarith

omit [Fintype I] [DecidableEq I] in
/-- The relations at one profile: inclusion and exclusion (∗), the bounds on the joint
probabilities, and at most two bits 1. -/
lemma key (h : WeakModel e p1 p2 p3) {A B C : Finset I} (hadm : Adm A B C) :
    jq12 e A B C + jq23 e A B C + jq31 e A B C = p1 A + p2 B + p3 C - 1 ∧
    0 ≤ jq12 e A B C ∧ 0 ≤ jq23 e A B C ∧ 0 ≤ jq31 e A B C ∧
    jq12 e A B C ≤ 1 - p3 C ∧ jq23 e A B C ≤ 1 - p1 A ∧ jq31 e A B C ≤ 1 - p2 B ∧
    p1 A + p2 B + p3 C ≤ 2 ∧ 1 ≤ p1 A + p2 B + p3 C := by
  obtain ⟨hn, h0, h1, hs, e1, e2, e3⟩ := h A B C hadm
  simp only [jq12, jq23, jq31, Fintype.sum_bool] at hs e1 e2 e3 ⊢
  have := hn true true true; have := hn true true false; have := hn true false true
  have := hn true false false; have := hn false true true; have := hn false true false
  have := hn false false true; have := hn false false false
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma adm_mid_univ (S : Finset I) : Adm S univ Sᶜ := by
  intro k; refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp at h

lemma adm_mid_empty (S : Finset I) : Adm S ∅ Sᶜ := by
  intro k; refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp at h

/-- Issues 1 and 3 with columns S and Sᶜ: p₁(S) + p₃(Sᶜ) = 1, by unanimity on issue 2. -/
lemma p1_p3 (h : WeakModel e p1 p2 p3) (u2 : p2 univ = 1) (z2 : p2 ∅ = 0) (S : Finset I) :
    p1 S + p3 Sᶜ = 1 := by
  -- at (S, univ, Sᶜ) the bit on issue 2 is 1 surely, so issues 1 and 3 are not both 1
  have hu := adm_mid_univ S
  obtain ⟨hn, -, h1, hs, e1, e2, e3⟩ := h S univ Sᶜ hu
  -- at (S, ∅, Sᶜ) the bit on issue 2 is 0 surely, so issues 1 and 3 are not both 0
  have he := adm_mid_empty S
  obtain ⟨hn', h0', -, hs', e1', e2', e3'⟩ := h S ∅ Sᶜ he
  simp only [Fintype.sum_bool] at hs e1 e2 e3 hs' e1' e2' e3'
  rw [u2] at e2
  rw [z2] at e2'
  have := hn true true true; have := hn true true false; have := hn true false true
  have := hn true false false; have := hn false true true; have := hn false true false
  have := hn false false true; have := hn false false false
  have := hn' true true true; have := hn' true true false; have := hn' true false true
  have := hn' true false false; have := hn' false true true; have := hn' false true false
  have := hn' false false true; have := hn' false false false
  linarith

/-- All issues have the same function β = p₁. -/
theorem same_beta (h : WeakModel e p1 p2 p3) (u1 : p1 univ = 1) (u2 : p2 univ = 1)
    (u3 : p3 univ = 1) (z1 : p1 ∅ = 0) (z2 : p2 ∅ = 0) (z3 : p3 ∅ = 0) :
    (∀ S, p2 S = p1 S) ∧ ∀ S, p3 S = p1 S := by
  have h13 := p1_p3 h u2 z2
  have h21 := p1_p3 h.rot u3 z3
  have h32 := p1_p3 h.rot.rot u1 z1
  refine ⟨fun S => ?_, fun S => ?_⟩
  · have := h13 S; have := h21 S; have := h32 Sᶜ
    rw [compl_compl] at *; linarith
  · have := h13 S; have := h32 S; have := h21 Sᶜ
    rw [compl_compl] at *; linarith

/-- β(S) + β(Sᶜ) = 1. -/
theorem beta_compl (h : WeakModel e p1 p2 p3) (u1 : p1 univ = 1) (u2 : p2 univ = 1)
    (u3 : p3 univ = 1) (z1 : p1 ∅ = 0) (z2 : p2 ∅ = 0) (z3 : p3 ∅ = 0) (S : Finset I) :
    p1 S + p1 Sᶜ = 1 := by
  have := p1_p3 h u2 z2 S
  rw [(same_beta h u1 u2 u3 z1 z2 z3).2] at this
  exact this

/-- A partition of the voters into three columns. -/
structure Partition (A B C : Finset I) : Prop where
  ab : Disjoint A B
  bc : Disjoint B C
  ca : Disjoint C A
  cover : A ∪ B ∪ C = univ

lemma Partition.compl {A B C : Finset I} (hP : Partition A B C) :
    C = (A ∪ B)ᶜ := by
  ext k
  have hk : k ∈ A ∪ B ∪ C := hP.cover ▸ mem_univ k
  simp only [mem_union] at hk
  simp only [mem_compl, mem_union]
  constructor
  · intro hc
    exact fun hab => hab.elim (fun ha => disjoint_left.mp hP.ca hc ha)
      (fun hb => disjoint_left.mp hP.bc hb hc)
  · intro hab; tauto

lemma Partition.adm {A B C : Finset I} (hP : Partition A B C) :
    Adm A B C := by
  intro k
  have hk : k ∈ A ∪ B ∪ C := hP.cover ▸ mem_univ k
  simp only [mem_union] at hk
  refine ⟨fun ⟨ha, hb, _⟩ => disjoint_left.mp hP.ab ha hb, fun ⟨ha, hb, hc⟩ => ?_⟩
  tauto

/-- The identity at a partition: the gap in additivity is the sum of the joint probabilities. -/
theorem gap_identity (h : WeakModel e p1 p2 p3) (u1 : p1 univ = 1) (u2 : p2 univ = 1)
    (u3 : p3 univ = 1) (z1 : p1 ∅ = 0) (z2 : p2 ∅ = 0) (z3 : p3 ∅ = 0) {A B C : Finset I}
    (hP : Partition A B C) :
    p1 A + p1 B - p1 (A ∪ B) = p1 A + p1 B + p1 C - 1 ∧
      p1 A + p1 B + p1 C - 1 = jq12 e A B C + jq23 e A B C + jq31 e A B C := by
  obtain ⟨h2, h3⟩ := same_beta h u1 u2 u3 z1 z2 z3
  have hk := (key h hP.adm).1
  rw [h2, h3] at hk
  have hc := beta_compl h u1 u2 u3 z1 z2 z3 (A ∪ B)
  rw [← hP.compl] at hc
  exact ⟨by linarith, hk.symm⟩

omit [DecidableEq I] in
lemma adm_third_univ {A B : Finset I} (hd : Disjoint A B) :
    Adm A B univ := by
  intro k
  refine ⟨fun ⟨ha, hb, _⟩ => disjoint_left.mp hd ha hb, fun ⟨_, _, hc⟩ => hc (mem_univ k)⟩

omit [DecidableEq I] in
/-- q₁₂ vanishes at the profile with the same columns on issues 1 and 2 and all voters on 3. -/
theorem q12_vanish (h : WeakModel e p1 p2 p3) (u3 : p3 univ = 1) {A B : Finset I}
    (hd : Disjoint A B) : jq12 e A B univ = 0 := by
  have := key h (adm_third_univ hd)
  rw [u3] at this
  linarith [this.2.1, this.2.2.2.2.1]

omit [DecidableEq I] in
/-- q₂₃ vanishes at the profile with the same columns on issues 2 and 3 and all voters on 1. -/
theorem q23_vanish (h : WeakModel e p1 p2 p3) (u1 : p1 univ = 1) {B C : Finset I}
    (hd : Disjoint B C) : jq23 e univ B C = 0 := by
  have := key h (adm_third_univ hd).rot.rot
  rw [u1] at this
  linarith [this.2.2.1, this.2.2.2.2.2.1]

omit [DecidableEq I] in
/-- q₃₁ vanishes at the profile with the same columns on issues 3 and 1 and all voters on 2. -/
theorem q31_vanish (h : WeakModel e p1 p2 p3) (u2 : p2 univ = 1) {A C : Finset I}
    (hd : Disjoint C A) : jq31 e A univ C = 0 := by
  have := key h (adm_third_univ hd).rot
  rw [u2] at this
  linarith [this.2.2.2.1, this.2.2.2.2.2.2.1]

/-- **The gap is the signalling.** At a partition, the gap in additivity is the sum of three
differences, each of one joint probability between two profiles that agree on its two columns. -/
theorem gap_signalling (h : WeakModel e p1 p2 p3) (u1 : p1 univ = 1) (u2 : p2 univ = 1)
    (u3 : p3 univ = 1) (z1 : p1 ∅ = 0) (z2 : p2 ∅ = 0) (z3 : p3 ∅ = 0) {A B C : Finset I}
    (hP : Partition A B C) :
    p1 A + p1 B - p1 (A ∪ B) =
      (jq12 e A B C - jq12 e A B univ) + (jq23 e A B C - jq23 e univ B C) +
        (jq31 e A B C - jq31 e A univ C) := by
  obtain ⟨g1, g2⟩ := gap_identity h u1 u2 u3 z1 z2 z3 hP
  rw [q12_vanish h u3 hP.ab, q23_vanish h u1 hP.bc, q31_vanish h u2 hP.ca]
  linarith

/-- The gap lies between 0 and ½. -/
theorem gap_bounds (h : WeakModel e p1 p2 p3) (u1 : p1 univ = 1) (u2 : p2 univ = 1)
    (u3 : p3 univ = 1) (z1 : p1 ∅ = 0) (z2 : p2 ∅ = 0) (z3 : p3 ∅ = 0) {A B C : Finset I}
    (hP : Partition A B C) :
    0 ≤ p1 A + p1 B - p1 (A ∪ B) ∧ p1 A + p1 B - p1 (A ∪ B) ≤ 1 / 2 := by
  obtain ⟨h2, h3⟩ := same_beta h u1 u2 u3 z1 z2 z3
  obtain ⟨g1, g2⟩ := gap_identity h u1 u2 u3 z1 z2 z3 hP
  have k0 := key h hP.adm
  -- for disjoint columns, the profile with all voters in the third gives β + β ≤ 1
  have kab := (key h (adm_third_univ hP.ab)).2.2.2.2.2.2.2.1
  have kbc := (key h (adm_third_univ hP.bc).rot.rot).2.2.2.2.2.2.2.1
  have kca := (key h (adm_third_univ hP.ca).rot).2.2.2.2.2.2.2.1
  rw [h2, h3, u1] at kab
  rw [h2, h3, u1] at kbc
  rw [h2, h3, u1] at kca
  constructor <;> linarith [k0.2.1, k0.2.2.1, k0.2.2.2.1]

end WeakArrow
