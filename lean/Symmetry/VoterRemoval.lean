/-
  Ties broken by removing a voter: *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9, "Removing
  voters instead"), Proposition 21 (a) and (b) for strict rankings.

  Setting. As in `VoteAgain.lean`: margins G, ballots as ranks, and `again G R`
  the limit of the maximal lottery of G + εR as ε → 0 from the right. The
  reverse of a ballot r with ranks up to N is `rev N r`.
  * `ballotR_rev`: the reversed ballot has the opposite margins, so lowering
    the weight of a voter is raising that of the voter's opposite.
  * `lower_spec`: for a strict ballot r, every choice of maximal lotteries of
    G − εR tends to the lottery of the voter voting again with the reversed
    ballot, which is maximal for G.
  * `others_lowered`: for a profile of weighted ballots, lowering the weight of
    every voter but v by the share ε is, up to a positive factor, raising the
    weight of v: the two have the same maximal lotteries.
  * `lowerRule`: the weight of a random voter is lowered a little.
    `lowerRule_max`, `lowerRule_unique`: it is a maximal lottery, the unique
    one where there is one. `lowerRule_clones`: condition 1′.
    `lowerRule_full_tie`: at a full tie each candidate gets the share of the
    voters who rank it last.

  Not here: the removal of whole voters, which is not independent of clones
  (`scripts/symmetry/equality_removal.py`), and that a rule which no removal
  changes on average is random ballot, which is `CoreDraw.eq_of_step`.
-/
module

public import Mathlib
public import Symmetry.VoteAgain

@[expose] public section

open Finset Filter Topology MaximalLotteries ClonesMaximal

namespace VoterRemoval

open VoteAgain

/-- The reversed ballot, for ranks up to N. -/
def rev {α : Type*} (N : ℕ) (r : α → ℕ) : α → ℕ := fun a => N - r a

lemma rev_injective {α : Type*} {N : ℕ} {r : α → ℕ} (hN : ∀ a, r a ≤ N)
    (hr : Function.Injective r) : Function.Injective (rev N r) := fun a b h => by
  have ha := hN a
  have hb := hN b
  simp only [rev] at h
  exact hr (by omega)

/-- The reversed ballot has the opposite margins. -/
lemma ballotR_rev {α : Type*} {N : ℕ} {r : α → ℕ} (hN : ∀ a, r a ≤ N) (x y : α) :
    ballotR (rev N r) x y = -ballotR r x y := by
  have hx := hN x
  have hy := hN y
  unfold ballotR Schulze.ballot rev
  split_ifs <;> first | omega | norm_num

section Rule

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lowering one voter's weight.** The maximal lotteries of G − εR tend to
    the lottery of the voter voting again with the reversed ballot. -/
theorem lower_spec [Nonempty α] {G : α → α → ℝ} (hG : Skew G) {N : ℕ} {r : α → ℕ}
    (hN : ∀ a, r a ≤ N) (hr : Function.Injective r) :
    IsMaxL G (again G (ballotR (rev N r))) ∧
      ∀ {π : ℝ → α → ℝ},
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMaxL (fun x y => G x y - ε * ballotR r x y) (π ε)) →
          Tendsto π (𝓝[>] 0) (𝓝 (again G (ballotR (rev N r)))) := by
  have hs := again_spec hG (skew_ballotR (rev N r)) (evenInv_ballotR (rev_injective hN hr))
  refine ⟨hs.1, fun h => hs.2 tendsto_id ?_⟩
  filter_upwards [h] with ε hε
  convert hε using 1
  funext x y
  simp only [M, id, ballotR_rev hN]
  ring

omit [DecidableEq α] in
/-- **Lowering all voters but one.** With the weights of all voters but v
    lowered by the share ε, the maximal lotteries are those of the profile in
    which the weight of v is raised by the share ε / (1 − ε). -/
theorem others_lowered {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (r : ι → α → ℕ)
    (v : ι) {ε : ℝ} (hε : ε < 1) (π : α → ℝ) :
    IsMaxL (marg (fun u => if u = v then w u else (1 - ε) * w u) r) π ↔
      IsMaxL (marg (bump w v (ε / (1 - ε) * w v)) r) π := by
  have h1 : 0 < 1 - ε := by linarith
  rw [← isMaxL_smul (G := marg (bump w v (ε / (1 - ε) * w v)) r) h1]
  have : marg (fun u => if u = v then w u else (1 - ε) * w u) r =
      fun x y => (1 - ε) * marg (bump w v (ε / (1 - ε) * w v)) r x y := by
    funext x y
    simp only [marg, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u = v
    · subst hu
      simp only [bump, Pi.add_apply, Pi.single_eq_same, ite_true]
      field_simp
      ring
    · simp only [bump, Pi.add_apply, Pi.single_eq_of_ne hu, ite_eq_right hu]
      ring
  rw [this]

/-- Maximal lotteries with the weight of a random voter lowered a little. -/
noncomputable def lowerRule {ι : Type*} [Fintype ι] (N : ℕ) (G : α → α → ℝ)
    (r : ι → α → ℕ) : α → ℝ := rule G fun v => rev N (r v)

theorem lowerRule_max {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty α] {G : α → α → ℝ}
    (hG : Skew G) {N : ℕ} {r : ι → α → ℕ} (hN : ∀ v a, r v a ≤ N)
    (hr : ∀ v, Function.Injective (r v)) : IsMaxL G (lowerRule N G r) :=
  rule_max hG fun v => rev_injective (hN v) (hr v)

theorem lowerRule_unique {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty α] {G : α → α → ℝ}
    (hG : Skew G) {N : ℕ} {r : ι → α → ℕ} (hN : ∀ v a, r v a ≤ N)
    (hr : ∀ v, Function.Injective (r v)) {π : α → ℝ} (hu : ∀ σ, IsMaxL G σ ↔ σ = π) :
    lowerRule N G r = π :=
  (hu _).1 (lowerRule_max hG hN hr)

/-- At a full tie each candidate gets the share of the voters who rank it last. -/
theorem lowerRule_full_tie [Nonempty α] {ι : Type*} [Fintype ι] {N : ℕ} {r : ι → α → ℕ}
    (hN : ∀ v a, r v a ≤ N) (hr : ∀ v, Function.Injective (r v)) {l : ι → α}
    (hl : ∀ v b, r v b ≤ r v (l v)) (a : α) :
    lowerRule N (fun _ _ => 0) r a =
      ((univ.filter fun v => l v = a).card : ℝ) / Fintype.card ι :=
  rule_full_tie (fun v => rev_injective (hN v) (hr v))
    (fun v b => Nat.sub_le_sub_left (hl v b) N) a

end Rule

section Clones

variable {O X : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X]

omit [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X] in
/-- Clones stay together when the ballot is reversed. -/
lemma cloneRanks_rev {N N' : ℕ} {r : Option O → ℕ} {r' : O ⊕ X → ℕ} (hN : ∀ a, r a ≤ N)
    (hN' : ∀ a, r' a ≤ N') (h : CloneRanks r r') : CloneRanks (rev N r) (rev N' r') where
  out_out u v := by
    have := h.out_out v u
    have := hN (some u); have := hN (some v)
    have := hN' (.inl u); have := hN' (.inl v)
    simp only [rev]; omega
  out_cl u k := by
    have := h.cl_out k u
    have := hN (some u); have := hN none
    have := hN' (.inl u); have := hN' (.inr k)
    simp only [rev]; omega
  cl_out k u := by
    have := h.out_cl u k
    have := hN (some u); have := hN none
    have := hN' (.inl u); have := hN' (.inr k)
    simp only [rev]; omega

/-- **Condition 1′** for the rule that lowers the weight of a random voter. -/
theorem lowerRule_clones [Nonempty X] {ι : Type*} [Fintype ι] {G : Option O → Option O → ℝ}
    {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ} (hG : Skew G) (hG' : Skew G') (hH : Skew H)
    (hc : CloneMargins G G' H) {N N' : ℕ} {r : ι → Option O → ℕ} {r' : ι → O ⊕ X → ℕ}
    (hN : ∀ v a, r v a ≤ N) (hN' : ∀ v a, r' v a ≤ N')
    (hr : ∀ v, Function.Injective (r v)) (hr' : ∀ v, Function.Injective (r' v))
    (hcr : ∀ v, CloneRanks (r v) (r' v)) :
    merge (lowerRule N' G' r') = lowerRule N G r :=
  rule_clones hG hG' hH hc (fun v => rev_injective (hN v) (hr v))
    (fun v => rev_injective (hN' v) (hr' v)) fun v => cloneRanks_rev (hN v) (hN' v) (hcr v)

end Clones

end VoterRemoval
