/-
  Voters drawn in turn, for the tie-breakers of *Equality of Voters and
  Alternatives* (`notes/symmetry/equality-of-voters-and-alternatives.md`, Sections 6
  to 9 and Appendix A, Step 2): voters are drawn independently until every
  ballot has come up, and the outcome depends on the order in which the
  ballots first come up.

  Setting. Ballots form a type β with positive weights w (the numbers of
  their voters) on the finite set D of ballots of the profile. Drawing with
  replacement until a new ballot comes up makes the next new ballot b with
  probability the weight of b among the ballots not yet seen. `E w D g` is
  the expectation of an outcome g (in any real vector space, such as the
  lotteries) of the order in which the ballots come up.
  * `E_const`, `E_map`: E is an average, and it is linear in the outcome.
  * `E_lump`: lumping. Let m merge the ballots (for clones: a ballot of p′
    becomes the ballot of p with x in place of the clones), and record only
    the merged ballots that have not come up yet (`newImgs`). Their order is
    distributed as the order of the merged ballots drawn with the merged
    weights, each the total weight of the ballots that merge to it. Ballots
    whose merge has already come up are drawn as well, but change nothing.
  * `E_clones`: condition 1′ in probability. If along every order of the
    ballots of p′ the merged outcome of p′ is the outcome of p along the
    new merged ballots, then the merged lottery of p′ is the lottery of p.
    This is the step "with S distributed as the set that the voters leave
    open for p" of Appendix A, Step 2, and the same step for ranked pairs,
    the Schulze method and BTR-score; for them the outcome along each order
    is in `ProfileStrengths.lean` (with `strength_dup_mid` for merged
    ballots that come up again) and `BTRScore.lean` (`prop13_score`).

  Elsewhere: the outcome along each order for maximal lotteries with equal
  ranks (Appendix A, Step 1, `Narrowing.lean`), and the last ballot drawn
  along the tree of clone sets (`CloneOrder.lean`).
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace DrawnVoters

variable {β γ M : Type*} [DecidableEq β] [DecidableEq γ] [AddCommGroup M] [Module ℝ M]

/-- **Voters drawn in turn.** The expectation of g over the order in which
    the ballots of D first come up, when the next new ballot is b with
    probability the weight of b among the ballots not yet seen. -/
noncomputable def E (w : β → ℝ) (D : Finset β) (g : List β → M) : M :=
  if D = ∅ then g [] else
    ∑ b ∈ D.attach, (w b / ∑ e ∈ D, w e) • E w (D.erase b) (fun s => g (b :: s))
termination_by D.card
decreasing_by exact Finset.card_erase_lt_of_mem b.2

lemma E_empty (w : β → ℝ) (g : List β → M) : E w ∅ g = g [] := by
  rw [E]; simp

lemma E_ne (w : β → ℝ) {D : Finset β} (hD : D ≠ ∅) (g : List β → M) :
    E w D g = ∑ b ∈ D, (w b / ∑ e ∈ D, w e) • E w (D.erase b) (fun s => g (b :: s)) := by
  rw [E]
  simp only [hD, ↓reduceIte]
  exact sum_attach D (fun b => (w b / ∑ e ∈ D, w e) • E w (D.erase b) (fun s => g (b :: s)))

/-- E is linear in the outcome. -/
lemma E_map {N : Type*} [AddCommGroup N] [Module ℝ N] (f : M →ₗ[ℝ] N) (w : β → ℝ)
    (D : Finset β) (g : List β → M) : f (E w D g) = E w D (fun s => f (g s)) := by
  induction h : D.card generalizing D g with
  | zero =>
    rw [card_eq_zero] at h; subst h; simp [E_empty]
  | succ n ih =>
    have hD : D ≠ ∅ := fun h' => by simp [h'] at h
    rw [E_ne w hD, E_ne w hD, map_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [map_smul, ih (D.erase b) _ (by rw [card_erase_of_mem hb, h]; rfl)]

/-- The weights of the next ballot add up to one, so a constant outcome is
    its own expectation (and E of lotteries is a lottery, by `E_map`). -/
lemma E_const (w : β → ℝ) (x : M) :
    ∀ D : Finset β, (∀ b ∈ D, 0 < w b) → E w D (fun _ => x) = x := by
  intro D
  induction h : D.card generalizing D with
  | zero => intro _; rw [card_eq_zero] at h; subst h; simp [E_empty]
  | succ n ih =>
    intro hpos
    have hD : D ≠ ∅ := fun h' => by simp [h'] at h
    rw [E_ne w hD]
    have hW : 0 < ∑ e ∈ D, w e := by
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hD
      exact lt_of_lt_of_le (hpos b hb) (single_le_sum (fun e he => (hpos e he).le) hb)
    rw [sum_congr rfl fun b hb => by
      rw [ih (D.erase b) (by rw [card_erase_of_mem hb, h]; rfl)
        fun e he => hpos e (mem_of_mem_erase he)], ← sum_smul, ← sum_div, div_self hW.ne',
      one_smul]

/-- The new images of a sequence: the images under m not in S, each at its
    first appearance. -/
def newImgs (m : β → γ) : Finset γ → List β → List γ
  | _, [] => []
  | S, b :: s => if m b ∈ S then newImgs m S s else m b :: newImgs m (insert (m b) S) s

/-- **Lumping.** Draw the ballots of D in turn and record only the images
    under m that have not come up. Their order is distributed as the order in
    which the images come up when each image c is drawn with the total weight
    ŵ c of its ballots. -/
theorem E_lump (m : β → γ) (w : β → ℝ) (ŵ : γ → ℝ) (g : List γ → M) :
    ∀ (D : Finset β) (S : Finset γ), (∀ b ∈ D, 0 < w b) →
      (∀ c ∉ S, ŵ c = ∑ b ∈ D.filter (fun b => m b = c), w b) →
      E w D (fun s => g (newImgs m S s)) = E ŵ ((D.image m).filter (· ∉ S)) g := by
  intro D
  induction h : D.card generalizing D g with
  | zero =>
    intro S _ _
    rw [card_eq_zero] at h; subst h
    simp [E_empty, newImgs]
  | succ n ih =>
    intro S hpos hŵ
    have hD : D ≠ ∅ := fun h' => by simp [h'] at h
    set C := (D.image m).filter (· ∉ S)
    set W := ∑ e ∈ D, w e
    have hW : 0 < W := by
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hD
      exact lt_of_lt_of_le (hpos b hb) (single_le_sum (fun e he => (hpos e he).le) hb)
    have hcard : ∀ b ∈ D, (D.erase b).card = n := fun b hb => by
      rw [card_erase_of_mem hb, h]; rfl
    have hpos' : ∀ b ∈ D, ∀ e ∈ D.erase b, 0 < w e := fun b _ e he => hpos e (mem_of_mem_erase he)
    -- a ballot whose image is already seen
    have tS : ∀ b ∈ D, m b ∈ S →
        E w (D.erase b) (fun s => g (newImgs m S (b :: s))) = E ŵ C g := by
      intro b hb hbS
      simp only [newImgs, hbS, ↓reduceIte]
      rw [ih g (D.erase b) (hcard b hb) S (hpos' b hb) fun c hc => by
        rw [hŵ c hc]
        refine (sum_subset (fun e he => ?_) fun e he hne => ?_).symm
        · simp only [mem_filter] at he ⊢; exact ⟨mem_of_mem_erase he.1, he.2⟩
        · simp only [mem_filter, mem_erase] at he hne
          have heb : e = b := by
            by_contra hne'; exact hne ⟨⟨hne', he.1⟩, he.2⟩
          subst heb
          exact absurd (he.2 ▸ hbS) hc]
      congr 1
      ext c
      simp only [C, mem_filter, mem_image, mem_erase]
      constructor
      · rintro ⟨⟨e, ⟨_, he⟩, rfl⟩, hc⟩; exact ⟨⟨e, he, rfl⟩, hc⟩
      · rintro ⟨⟨e, he, rfl⟩, hc⟩
        exact ⟨⟨e, ⟨fun hbe => hc (hbe ▸ hbS), he⟩, rfl⟩, hc⟩
    -- a ballot with a new image
    have tN : ∀ b ∈ D, m b ∉ S →
        E w (D.erase b) (fun s => g (newImgs m S (b :: s))) =
          E ŵ (C.erase (m b)) (fun t => g (m b :: t)) := by
      intro b hb hbS
      simp only [newImgs, hbS, ↓reduceIte]
      rw [ih (fun t => g (m b :: t)) (D.erase b) (hcard b hb) (insert (m b) S) (hpos' b hb)
        fun c hc => by
          rw [mem_insert, not_or] at hc
          rw [hŵ c hc.2, filter_erase, erase_eq_of_notMem]
          simp only [mem_filter, not_and]
          exact fun _ h' => hc.1 h'.symm]
      congr 1
      ext c
      simp only [C, mem_filter, mem_image, mem_erase, mem_insert, not_or]
      constructor
      · rintro ⟨⟨e, ⟨_, he⟩, rfl⟩, h1, h2⟩; exact ⟨h1, ⟨e, he, rfl⟩, h2⟩
      · rintro ⟨h1, ⟨e, he, rfl⟩, h2⟩
        exact ⟨⟨e, ⟨fun hbe => h1 (hbe ▸ rfl), he⟩, rfl⟩, h1, h2⟩
    set V := E ŵ C g
    -- the weights
    have hfib : ∀ c ∈ C, (D.filter fun b => m b ∉ S).filter (fun b => m b = c) =
        D.filter (fun b => m b = c) := by
      intro c hc
      ext b
      simp only [C, mem_filter] at hc ⊢
      constructor
      · rintro ⟨⟨hb, _⟩, hbc⟩; exact ⟨hb, hbc⟩
      · rintro ⟨hb, hbc⟩; exact ⟨⟨hb, hbc ▸ hc.2⟩, hbc⟩
    have hmaps : ∀ b ∈ D.filter (fun b => m b ∉ S), m b ∈ C := by
      intro b hb
      simp only [mem_filter] at hb
      simp only [C, mem_filter, mem_image]
      exact ⟨⟨b, hb.1, rfl⟩, hb.2⟩
    have hWN : ∑ b ∈ D.filter (fun b => m b ∉ S), w b = ∑ c ∈ C, ŵ c := by
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun c hc => ?_
      rw [hfib c hc, hŵ c (by simp only [C, mem_filter] at hc; exact hc.2)]
    rw [E_ne w hD, ← sum_filter_add_sum_filter_not D (fun b => m b ∈ S)]
    have partS : ∑ b ∈ D.filter (fun b => m b ∈ S),
        (w b / W) • E w (D.erase b) (fun s => g (newImgs m S (b :: s))) =
          ((∑ b ∈ D.filter (fun b => m b ∈ S), w b) / W) • V := by
      rw [sum_div, sum_smul]
      refine sum_congr rfl fun b hb => ?_
      simp only [mem_filter] at hb
      rw [tS b hb.1 hb.2]
    rw [partS]
    by_cases hC : C = ∅
    · -- no new image is left
      have hN : D.filter (fun b => m b ∉ S) = ∅ := by
        refine filter_eq_empty_iff.2 fun b hb hbS => ?_
        have : m b ∈ C := hmaps b (mem_filter.2 ⟨hb, hbS⟩)
        rw [hC] at this; simp at this
      have hS : D.filter (fun b => m b ∈ S) = D := by
        refine filter_true_of_mem fun b hb => ?_
        by_contra hbS
        have : b ∈ D.filter (fun b => m b ∉ S) := mem_filter.2 ⟨hb, hbS⟩
        rw [hN] at this; simp at this
      rw [hN, sum_empty, add_zero, hS, div_self hW.ne', one_smul]
    · have hŴ : 0 < ∑ c ∈ C, ŵ c := by
        obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 hC
        have hcpos : ∀ c ∈ C, 0 < ŵ c := by
          intro c hc
          have hc' := hc
          simp only [C, mem_filter, mem_image] at hc'
          obtain ⟨⟨b, hb, rfl⟩, hbS⟩ := hc'
          rw [hŵ _ hbS]
          exact lt_of_lt_of_le (hpos b hb)
            (single_le_sum (fun e he => (hpos e (mem_filter.1 he).1).le) (by simp [hb]))
        exact lt_of_lt_of_le (hcpos c hc) (single_le_sum (fun e he => (hcpos e he).le) hc)
      have hV : V = ∑ c ∈ C, (ŵ c / ∑ e ∈ C, ŵ e) • E ŵ (C.erase c) (fun t => g (c :: t)) :=
        E_ne ŵ hC g
      have partN : ∑ b ∈ D.filter (fun b => m b ∉ S),
          (w b / W) • E w (D.erase b) (fun s => g (newImgs m S (b :: s))) =
            ((∑ c ∈ C, ŵ c) / W) • V := by
        rw [hV, smul_sum]
        rw [← sum_fiberwise_of_maps_to hmaps]
        refine sum_congr rfl fun c hc => ?_
        rw [hfib c hc]
        have : ∀ b ∈ D.filter (fun b => m b = c), (w b / W) •
            E w (D.erase b) (fun s => g (newImgs m S (b :: s))) =
              (w b / W) • E ŵ (C.erase c) (fun t => g (c :: t)) := by
          intro b hb
          simp only [mem_filter] at hb
          have hbS : m b ∉ S := by
            simp only [C, mem_filter] at hc; exact hb.2 ▸ hc.2
          rw [tN b hb.1 hbS, hb.2]
        rw [sum_congr rfl this, ← sum_smul, smul_smul, ← sum_div,
          ← hŵ c (by simp only [C, mem_filter] at hc; exact hc.2)]
        congr 1
        field_simp
      rw [partN, ← add_smul, ← add_div, ← hWN, sum_filter_add_sum_filter_not,
        div_self hW.ne', one_smul]

/-- **Condition 1′ in probability.** Let the ballots of p′ (with weights w,
    the numbers of their voters) merge to those of p by m, so that a ballot
    of p has the total weight of the ballots that merge to it. If along every
    sequence of ballots of p′ the outcome of p′, merged by the linear map f,
    is the outcome of p along the new merged ballots, then the lottery of p′,
    merged, is the lottery of p. -/
theorem E_clones {N : Type*} [AddCommGroup N] [Module ℝ N] (m : β → γ) (w : β → ℝ)
    {D : Finset β} (hpos : ∀ b ∈ D, 0 < w b) (f : M →ₗ[ℝ] N) (g' : List β → M)
    (g : List γ → N) (hg : ∀ s, f (g' s) = g (newImgs m ∅ s)) :
    f (E w D g') = E (fun c => ∑ b ∈ D.filter (fun b => m b = c), w b) (D.image m) g := by
  rw [E_map, show (fun s => f (g' s)) = fun s => g (newImgs m ∅ s) from funext hg,
    E_lump m w _ g D ∅ hpos fun c _ => rfl]
  congr 1
  ext c; simp

end DrawnVoters
