/-
  The Lemma on clones and maximal lotteries of *Equality of Voters and
  Alternatives* (`notes/equality-of-voters-and-alternatives.md`, Section 4),
  for a set X of clones of any size, in terms of the margin matrices.

  Setting. The candidates of p are `Option O`: the outsiders `some u` and the
  candidate x = `none`. The candidates of p′ are `O ⊕ X`: x is replaced by
  the clones X, a nonempty finite set. The margins G of p and G′ of p′ are
  skew-symmetric, and the clones have the margins of x against every
  outsider (`CloneMargins`); among themselves they have the margins H of the
  profile restricted to X. A lottery π is maximal for a margin matrix
  (`IsMaxL`) if πᵀG ≥ 0.

  * `inner_zero`: for skew-symmetric G, πᵀGπ = 0; so a maximal lottery has
    (πᵀG)_a = 0 wherever π_a > 0 (`zero_of_pos`).
  * `lemma_clones`: a lottery π′ on the candidates of p′ is maximal for G′
    exactly when its merge (`merge`, the probabilities of X added up into x)
    is maximal for G and, if the merge gives x positive probability s, its
    division among X (`division`, π′ on X divided by s) is maximal for H.

  The step from profiles to margins, that clones in the sense of Tideman
  have the margins of x against every outsider, is the definition of clones
  and is not repeated here. The hypothesis that π′ is a lottery is needed:
  with s = 0, entries of π′ on X that cancel would leave the merge
  unchanged.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace ClonesMaximal

/-! ### Maximal lotteries for a margin matrix -/

variable {α : Type*} [Fintype α]

/-- π is a maximal lottery for the margins G. -/
def IsMaxL (G : α → α → ℝ) (π : α → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧ ∀ b, 0 ≤ ∑ a, π a * G a b

/-- Skew-symmetric margins. -/
def Skew (G : α → α → ℝ) : Prop := ∀ a b, G a b = -G b a

/-- πᵀGπ = 0 for skew-symmetric G. -/
lemma inner_zero {G : α → α → ℝ} (hG : Skew G) (π : α → ℝ) :
    ∑ b, π b * ∑ a, π a * G a b = 0 := by
  have h : ∑ b, π b * ∑ a, π a * G a b = -∑ b, π b * ∑ a, π a * G a b := by
    calc ∑ b, π b * ∑ a, π a * G a b = ∑ b, ∑ a, π b * π a * G a b := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ a, ∑ b, π b * π a * G a b := Finset.sum_comm
      _ = ∑ a, ∑ b, -(π a * π b * G b a) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [hG a b]; ring
      _ = -∑ b, π b * ∑ a, π a * G a b := by
          simp only [Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
  linarith

/-- A maximal lottery leaves no margin where it puts weight. -/
lemma zero_of_pos {G : α → α → ℝ} (hG : Skew G) {π : α → ℝ} (h : IsMaxL G π) {a : α}
    (ha : 0 < π a) : ∑ c, π c * G c a = 0 := by
  have hz := inner_zero hG π
  have hnn : ∀ b ∈ (univ : Finset α), 0 ≤ π b * ∑ c, π c * G c b :=
    fun b _ => mul_nonneg (h.1 b) (h.2.2 b)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a (mem_univ a)
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 ha.ne'
  · exact h0

/-! ### Clones -/

variable {O X : Type*} [Fintype O] [Fintype X]

/-- The margins of p′ come from those of p, with the clones X having the
    margins of x against every outsider, and the margins H among
    themselves. -/
structure CloneMargins (G : Option O → Option O → ℝ) (G' : O ⊕ X → O ⊕ X → ℝ)
    (H : X → X → ℝ) : Prop where
  out_out : ∀ u v, G' (.inl u) (.inl v) = G (some u) (some v)
  out_cl : ∀ u k, G' (.inl u) (.inr k) = G (some u) none
  cl_out : ∀ k u, G' (.inr k) (.inl u) = G none (some u)
  cl_cl : ∀ k l, G' (.inr k) (.inr l) = H k l

/-- The merge: the probabilities of the clones added up into x. -/
def merge (π' : O ⊕ X → ℝ) : Option O → ℝ
  | none => ∑ k, π' (.inr k)
  | some u => π' (.inl u)

/-- The division of the share of the clones among them. -/
noncomputable def division (π' : O ⊕ X → ℝ) : X → ℝ :=
  fun k => π' (.inr k) / ∑ l, π' (.inr l)

lemma sum_merge (π' : O ⊕ X → ℝ) : ∑ a, merge π' a = ∑ a, π' a := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [merge]
  ring

/-- The condition at an outsider is the same for π′ and its merge. -/
lemma cond_out {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ}
    (hc : CloneMargins G G' H) (π' : O ⊕ X → ℝ) (u : O) :
    ∑ a, π' a * G' a (.inl u) = ∑ a, merge π' a * G a (some u) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [merge, hc.out_out, hc.cl_out, Finset.sum_mul]
  ring

/-- The condition at a clone: the margin of x in the merge plus the
    clones' own part. -/
lemma cond_cl {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ}
    (hG : Skew G) (hc : CloneMargins G G' H) (π' : O ⊕ X → ℝ) (k : X) :
    ∑ a, π' a * G' a (.inr k) =
      ∑ a, merge π' a * G a none + ∑ l, π' (.inr l) * H l k := by
  have h00 : G none none = 0 := by have := hG none none; linarith
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [merge, hc.out_cl, hc.cl_cl, h00, mul_zero, zero_add]

/-- **The Lemma (clones and maximal lotteries).** A lottery on the candidates
    of p′ is maximal exactly when its merge is maximal for p and, if the merge
    gives x positive probability, its division among the clones is maximal
    for the profile restricted to them. -/
theorem lemma_clones [Nonempty X] {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ}
    {H : X → X → ℝ} (hG : Skew G) (hH : Skew H) (hc : CloneMargins G G' H)
    {π' : O ⊕ X → ℝ} (hnn : ∀ a, 0 ≤ π' a) :
    IsMaxL G' π' ↔
      IsMaxL G (merge π') ∧ (0 < ∑ k, π' (.inr k) → IsMaxL H (division π')) := by
  set s := ∑ k, π' (.inr k) with hs
  have hs0 : 0 ≤ s := sum_nonneg fun k _ => hnn _
  have hmnn : ∀ a, 0 ≤ merge π' a := fun a => by cases a <;> simp only [merge] <;> first | exact hs0 | exact hnn _
  have hdiv : ∀ k, π' (.inr k) = s * division π' k := fun k => by
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn (.inr l))).mp h0.symm k
        (mem_univ k)
      rw [hz, ← h0, zero_mul]
    · simp only [division, ← hs]
      field_simp
  have hdivH : ∀ k, ∑ l, π' (.inr l) * H l k = s * ∑ l, division π' l * H l k := fun k => by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l _ => by rw [hdiv l]; ring
  have hdsum : 0 < s → ∑ k, division π' k = 1 := fun hpos => by
    simp only [division, ← hs, ← Finset.sum_div]
    exact div_self hpos.ne'
  have hdnn : ∀ k, 0 ≤ division π' k := fun k => div_nonneg (hnn _) hs0
  constructor
  · intro h
    -- the merge is maximal
    have hA : 0 ≤ ∑ a, merge π' a * G a none := by
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · obtain ⟨k⟩ := ‹Nonempty X›
        have := h.2.2 (.inr k)
        rw [cond_cl hG hc, hdivH, ← h0, zero_mul, add_zero] at this
        exact this
      · -- weight the conditions at the clones by π′
        have hw : ∀ k ∈ (univ : Finset X), 0 ≤ π' (.inr k) *
            (∑ a, merge π' a * G a none + ∑ l, π' (.inr l) * H l k) := fun k _ => by
          rw [← cond_cl hG hc]
          exact mul_nonneg (hnn _) (h.2.2 _)
        have hsum := Finset.sum_nonneg hw
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
        rw [inner_zero hH (fun k => π' (.inr k)), add_zero, ← hs] at hsum
        exact nonneg_of_mul_nonneg_right (by linarith) hpos
    have hmax : IsMaxL G (merge π') := ⟨hmnn, by rw [sum_merge]; exact h.2.1, fun b => by
      cases b with
      | none => exact hA
      | some u => rw [← cond_out hc]; exact h.2.2 _⟩
    refine ⟨hmax, fun hpos => ⟨hdnn, hdsum hpos, fun k => ?_⟩⟩
    -- x carries weight, so its margin vanishes, and the clones' part is ≥ 0
    have hx0 : ∑ a, merge π' a * G a none = 0 := zero_of_pos hG hmax (a := none) hpos
    have := h.2.2 (.inr k)
    rw [cond_cl hG hc, hx0, zero_add, hdivH] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hpos
  · rintro ⟨hmax, hd⟩
    refine ⟨hnn, by rw [← sum_merge]; exact hmax.2.1, fun b => ?_⟩
    cases b with
    | inl u => rw [cond_out hc]; exact hmax.2.2 _
    | inr k =>
      rw [cond_cl hG hc]
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · rw [hdivH, ← h0, zero_mul, add_zero]
        exact hmax.2.2 none
      · rw [zero_of_pos hG hmax (a := none) hpos, zero_add, hdivH]
        exact mul_nonneg hs0 ((hd hpos).2.2 k)

end ClonesMaximal
