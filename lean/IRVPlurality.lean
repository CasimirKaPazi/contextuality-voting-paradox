/-
  *Instant Runoff and Plurality under a Common Rationale*
  (`notes/strategy/strategic-information/irv-plurality.md`), Propositions 1 to 3, in the
  corner *F before E*.

  Setting. Three candidates (`Fin 3`); a voter has utilities u without ties. A
  ballot is a ranking, given by the position of each candidate (`Fin 3 → Fin 3`,
  injective; position 0 is the first preference). A poll names the expected
  eliminee e, the finalists L and R, the finalist r closer to e (the other is o)
  and W ∈ {o, e}. The value of a ballot at the event F is `dF` (half the
  difference of the finalists, in the order the ballot ranks them), at E it is
  `dE` (half of u_L − u_W for r first, of u_W − u_L for e first, 0 for o
  first), and `inv` counts the pairs it ranks against the voter's preference. A
  best reply (`Best`) maximises (dF, dE, −inv) lexicographically; one exists
  (`exists_best`).

  * Proposition 1. `final_sincere`: a best reply ranks the preferred of L and R
    above the other. `first_e`, `first_r`, `first_o`: its first preference is
    e if the voter prefers W to L, and if she prefers L to W it is the preferred
    of r and o. `sincere_of_WL`: when W = L, E decides nothing and the best
    reply is the sincere ranking, so its first preference is the voter's
    favourite. The note says "o" in this case; that holds only when o is the
    favourite.
  * Proposition 2. `final_count`: the final count of the strategic ballots is
    N(L > R) against N(R > L).
  * Proposition 3. `condorcet`: the winner L of a self-confirming poll beats
    both other candidates by majority. The proof shows more: a poll with
    W = o ≠ L is never self-confirming (`not_selfConfirming_WR`).

  Not here: the profiles computed in Sections 4, 6 and 7, and the weights
  other than the corner.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace IRVPlurality

/-- A poll. `o` is the finalist other than `r`. -/
structure Poll where
  L : Fin 3
  R : Fin 3
  e : Fin 3
  r : Fin 3
  o : Fin 3
  W : Fin 3
  hLR : L ≠ R
  heL : e ≠ L
  heR : e ≠ R
  hro : (r = L ∧ o = R) ∨ (r = R ∧ o = L)
  hW : W = o ∨ W = e

variable (u : Fin 3 → ℝ) (P : Poll)

/-- The value at F. -/
noncomputable def dF (π : Fin 3 → Fin 3) : ℝ :=
  if π P.L < π P.R then (u P.L - u P.R) / 2 else (u P.R - u P.L) / 2

/-- The value at E. -/
noncomputable def dE (π : Fin 3 → Fin 3) : ℝ :=
  if π P.r = 0 then (u P.L - u P.W) / 2 else if π P.e = 0 then (u P.W - u P.L) / 2 else 0

/-- The pairs ranked against the voter's preference. -/
noncomputable def inv (π : Fin 3 → Fin 3) : ℕ :=
  #{q : Fin 3 × Fin 3 | u q.2 < u q.1 ∧ π q.2 < π q.1}

/-- A best reply in the corner F before E: lexicographically best in
    (dF, dE, −inv) among all rankings. -/
def Best (π : Fin 3 → Fin 3) : Prop :=
  Function.Injective π ∧ ∀ τ : Fin 3 → Fin 3, Function.Injective τ →
    dF u P τ ≤ dF u P π ∧
      (dF u P τ = dF u P π → dE u P τ ≤ dE u P π ∧ (dE u P τ = dE u P π → inv u π ≤ inv u τ))

/-! ### Rankings -/

/-- The ranking a, b, c. -/
def mk (a b _c : Fin 3) (x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2

lemma mk_inj : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → Function.Injective (mk a b c) := by
  decide

lemma mk_spec : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    mk a b c a = 0 ∧ mk a b c b = 1 ∧ mk a b c c = 2 := by decide

lemma mk_eq_zero (a b c x : Fin 3) : mk a b c x = 0 ↔ x = a := by
  unfold mk; split_ifs <;> simp_all

lemma three : ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by decide

variable {u}

/-- The sincere ranking: the number of better candidates. -/
noncomputable def srank (u : Fin 3 → ℝ) (x : Fin 3) : Fin 3 :=
  ⟨#{y | u x < u y}, by
    have : #{y | u x < u y} < #(univ : Finset (Fin 3)) :=
      Finset.card_lt_card ⟨filter_subset _ _, fun h => by
        have := h (mem_univ x); simp at this⟩
    simpa using this⟩

lemma srank_lt {x y : Fin 3} (h : u y < u x) : srank u x < srank u y := by
  show #{z | u x < u z} < #{z | u y < u z}
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact h.trans hz
  · have := hs (by simp [h] : x ∈ _); simp at this

lemma srank_inj (hu : Function.Injective u) : Function.Injective (srank u) := by
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne (hu.ne hne) with h | h
  · exact absurd hxy (srank_lt h).ne'
  · exact absurd hxy (srank_lt h).ne

lemma inv_srank : inv u (srank u) = 0 := by
  rw [inv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ - ⟨h1, h2⟩
  exact lt_asymm h2 (srank_lt h1)

variable (u)

lemma inj_surj {π : Fin 3 → Fin 3} (h : Function.Injective π) : ∃ x, π x = 0 :=
  Finite.injective_iff_surjective.1 h 0

/-! ### Proposition 1 -/

variable {u P}

lemma P_r : P.r = P.L ∨ P.r = P.R := by rcases P.hro with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
lemma P_ro : P.r ≠ P.o := by rcases P.hro with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
  [exact P.hLR; exact P.hLR.symm]
lemma P_er : P.e ≠ P.r := by rcases P.hro with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> [exact P.heL; exact P.heR]
lemma P_eo : P.e ≠ P.o := by rcases P.hro with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> [exact P.heR; exact P.heL]

/-- Ranking the finalists sincerely. -/
lemma iff_LR (hu : Function.Injective u) {τ : Fin 3 → Fin 3}
    (h1 : u P.R < u P.L → τ P.L < τ P.R) (h2 : u P.L < u P.R → τ P.R < τ P.L) :
    τ P.L < τ P.R ↔ u P.R < u P.L := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne (hu.ne P.hLR) with h' | h'
    · exact absurd (h2 h') (lt_asymm h)
    · exact h'
  · exact h1

/-- **A best reply ranks the preferred finalist higher.** -/
theorem final_sincere (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π) :
    π P.L < π P.R ↔ u P.R < u P.L := by
  have hτ : Function.Injective (π ∘ Equiv.swap P.L P.R) := hb.1.comp (Equiv.injective _)
  have h := (hb.2 _ hτ).1
  have hne : π P.L ≠ π P.R := hb.1.ne P.hLR
  simp only [dF, Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  refine iff_LR hu (fun hu' => ?_) (fun hu' => ?_)
  · by_contra hn
    have hl' : π P.R < π P.L := lt_of_le_of_ne (not_lt.1 hn) hne.symm
    rw [ite_eq_right hn, ite_eq_left hl'] at h
    linarith
  · by_contra hn
    have hl' : π P.L < π P.R := lt_of_le_of_ne (not_lt.1 hn) hne
    rw [ite_eq_left hl', ite_eq_right (lt_asymm hl')] at h
    linarith

/-- A pair of the finalists, the first preferred. -/
def FP (P : Poll) (hi lo : Fin 3) : Prop := hi = P.L ∧ lo = P.R ∨ hi = P.R ∧ lo = P.L

lemma FP_r (h : u P.o < u P.r) : FP P P.r P.o ∧ u P.o < u P.r := ⟨by
  rcases P.hro with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> [left; right] <;> exact ⟨e1, e2⟩, h⟩

lemma FP_o (h : u P.r < u P.o) : FP P P.o P.r ∧ u P.r < u P.o := ⟨by
  rcases P.hro with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> [right; left] <;> exact ⟨e2, e1⟩, h⟩

/-- A best reply ranks hi above lo. -/
lemma best_hi (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π)
    {hi lo : Fin 3} (hp : FP P hi lo) (hlt : u lo < u hi) : π hi < π lo := by
  have hf := final_sincere hu hb
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf.2 hlt
  · exact lt_of_le_of_ne (not_lt.1 fun h => lt_asymm hlt (hf.1 h)) (hb.1.ne P.hLR.symm)

/-- Rankings that order the finalists sincerely have the same value at F. -/
lemma dF_eq (hu : Function.Injective u) {π τ : Fin 3 → Fin 3} (hb : Best u P π)
    (hτ : τ P.L < τ P.R ↔ u P.R < u P.L) : dF u P τ = dF u P π := by
  unfold dF
  have := final_sincere hu hb
  by_cases h : u P.R < u P.L
  · rw [ite_eq_left (hτ.2 h), ite_eq_left (this.2 h)]
  · rw [ite_eq_right (fun h' => h (hτ.1 h')), ite_eq_right (fun h' => h (this.1 h'))]

lemma pos_lt (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk a b c a < mk a b c b ∧ mk a b c a < mk a b c c ∧ mk a b c b < mk a b c c := by
  obtain ⟨h1, h2, h3⟩ := mk_spec a b c hab hac hbc
  rw [h1, h2, h3]; decide

/-- A ranking that puts hi above lo is no better at E than a best reply. -/
lemma dE_le (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π)
    {τ : Fin 3 → Fin 3} (hτ : Function.Injective τ) {hi lo : Fin 3} (hp : FP P hi lo)
    (hlt : u lo < u hi) (ht : τ hi < τ lo) : dE u P τ ≤ dE u P π := by
  refine ((hb.2 _ hτ).2 (dF_eq hu hb ?_)).1
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact iff_of_true ht hlt
  · exact iff_of_false (fun h => lt_asymm h ht) (fun h => lt_asymm h hlt)

lemma dE_cases (π : Fin 3 → Fin 3) :
    (π P.r = 0 ∧ dE u P π = (u P.L - u P.W) / 2) ∨
      (π P.r ≠ 0 ∧ π P.e = 0 ∧ dE u P π = (u P.W - u P.L) / 2) ∨
      (π P.r ≠ 0 ∧ π P.e ≠ 0 ∧ dE u P π = 0) := by
  unfold dE; split_ifs with h1 h2 <;> simp_all

/-- **First preference e** if the voter prefers W to L. -/
theorem first_e (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π)
    (h : u P.L < u P.W) : π P.e = 0 := by
  have her := P_er (P := P)
  obtain ⟨hi, lo, hp, hlt⟩ : ∃ hi lo, FP P hi lo ∧ u lo < u hi := by
    rcases lt_or_gt_of_ne (hu.ne P.hLR) with h' | h'
    · exact ⟨P.R, P.L, Or.inr ⟨rfl, rfl⟩, h'⟩
    · exact ⟨P.L, P.R, Or.inl ⟨rfl, rfl⟩, h'⟩
  have hei : P.e ≠ hi := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact P.heL; exact P.heR]
  have hel : P.e ≠ lo := by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> [exact P.heR; exact P.heL]
  have hil : hi ≠ lo := fun e => (ne_of_lt hlt) (congrArg u e).symm
  have hτ := dE_le hu hb (mk_inj _ _ _ hei hel hil) hp hlt (pos_lt _ _ _ hei hel hil).2.2
  have hv : dE u P (mk P.e hi lo) = (u P.W - u P.L) / 2 := by
    simp [dE, mk_eq_zero, her.symm]
  rw [hv] at hτ
  rcases dE_cases (u := u) (P := P) π with ⟨-, h2⟩ | ⟨-, h2, -⟩ | ⟨-, -, h2⟩
  · rw [h2] at hτ; linarith
  · exact h2
  · rw [h2] at hτ; linarith

/-- **First preference r** if the voter prefers L to W and r to o. -/
theorem first_r (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π)
    (h : u P.W < u P.L) (hr : u P.o < u P.r) : π P.r = 0 := by
  have hro := P_ro (P := P); have her := P_er (P := P); have heo := P_eo (P := P)
  obtain ⟨hp, hlt⟩ := FP_r hr
  have hτ := dE_le hu hb (mk_inj _ _ _ hro her.symm heo.symm) hp hlt
    (pos_lt _ _ _ hro her.symm heo.symm).1
  have hv : dE u P (mk P.r P.o P.e) = (u P.L - u P.W) / 2 := by simp [dE, mk_eq_zero]
  rw [hv] at hτ
  rcases dE_cases (u := u) (P := P) π with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩
  · exact h1
  · rw [h2] at hτ; linarith
  · rw [h2] at hτ; linarith

/-- **First preference o** if the voter prefers L to W and o to r. -/
theorem first_o (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π)
    (h : u P.W < u P.L) (ho : u P.r < u P.o) : π P.o = 0 := by
  have hro := P_ro (P := P); have her := P_er (P := P); have heo := P_eo (P := P)
  obtain ⟨hp, hlt⟩ := FP_o ho
  -- r is not first: the finalists are ranked sincerely
  have hr : π P.r ≠ 0 := by
    intro h0
    have := best_hi hu hb hp hlt
    rw [h0] at this
    exact absurd this (Fin.not_lt_zero _)
  -- e is not first: o first is better at E
  have hτ := dE_le hu hb (mk_inj _ _ _ hro.symm heo.symm her.symm) hp hlt
    (pos_lt _ _ _ hro.symm heo.symm her.symm).1
  have hv : dE u P (mk P.o P.r P.e) = 0 := by simp [dE, mk_eq_zero, hro, heo]
  have he : π P.e ≠ 0 := by
    intro h0
    rcases dE_cases (u := u) (P := P) π with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, h2, -⟩
    · exact hr h1
    · rw [hv, h2] at hτ; linarith
    · exact h2 h0
  obtain ⟨x, hx⟩ := inj_surj hb.1
  rcases three P.r P.o P.e x hro her.symm heo.symm with rfl | rfl | rfl
  · exact absurd hx hr
  · exact hx
  · exact absurd hx he

/-- **When W = L the best reply is sincere.** -/
theorem sincere_of_WL (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π)
    (hW : P.W = P.L) {x y : Fin 3} (hxy : u y < u x) : π x < π y := by
  have hτ := hb.2 _ (srank_inj hu)
  have hF : dF u P (srank u) = dF u P π := dF_eq hu hb (iff_LR hu srank_lt srank_lt)
  have hE : dE u P (srank u) = dE u P π := by simp [dE, hW]
  have h0 := (hτ.2 hF).2 hE
  rw [inv_srank, Nat.le_zero, inv, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have := h0 (mem_univ (x, y))
  simp only [not_and, not_lt] at this
  have hx : x ≠ y := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
  exact lt_of_le_of_ne (this hxy) (hb.1.ne hx)

/-- A best reply exists. -/
theorem exists_best (u : Fin 3 → ℝ) (P : Poll) : ∃ π, Best u P π := by
  classical
  let S : Finset (Fin 3 → Fin 3) := univ.filter Function.Injective
  have hS : S.Nonempty := ⟨id, by simp [S, Function.injective_id]⟩
  obtain ⟨π, hπ, hmax⟩ := S.exists_max_image
    (fun τ => toLex (dF u P τ, toLex (dE u P τ, -(inv u τ : ℤ)))) hS
  refine ⟨π, (mem_filter.1 hπ).2, fun τ hτ => ?_⟩
  have h := hmax τ (by simp [S, hτ])
  simp only [Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h1, h | ⟨h2, h3⟩⟩
  · exact ⟨h.le, fun e => absurd e h.ne⟩
  · exact ⟨h1.le, fun _ => ⟨h.le, fun e => absurd e h.ne⟩⟩
  · exact ⟨h1.le, fun _ => ⟨h2.le, fun _ => by omega⟩⟩

/-! ### Propositions 2 and 3 -/

variable {V : Type*} [Fintype V] (U : V → Fin 3 → ℝ) (B : V → Fin 3 → Fin 3)

/-- The voters who prefer x to y. -/
noncomputable def N (x y : Fin 3) : ℕ := #{i | U i y < U i x}

/-- The ballots that rank x above y. -/
def cnt (x y : Fin 3) : ℕ := #{i | B i x < B i y}

/-- The first preferences of x. -/
def nf (x : Fin 3) : ℕ := #{i | B i x = 0}

/-- A self-confirming poll: e last and r below o in first preferences, L
    beating R in the final, and W the strict winner of o against e. -/
def SelfConfirming (P : Poll) : Prop :=
  nf B P.e < nf B P.r ∧ nf B P.r < nf B P.o ∧ cnt B P.R P.L < cnt B P.L P.R ∧
    cnt B P.o P.e ≠ cnt B P.e P.o ∧ (if cnt B P.e P.o < cnt B P.o P.e then P.o else P.e) = P.W

variable {U B}

/-- **Proposition 2**: the final count is sincere. -/
theorem final_count (hu : ∀ i, Function.Injective (U i)) (hb : ∀ i, Best (U i) P (B i)) :
    cnt B P.L P.R = N U P.L P.R ∧ cnt B P.R P.L = N U P.R P.L := by
  have h := fun i => final_sincere (hu i) (hb i)
  constructor
  · exact congrArg Finset.card (Finset.filter_congr fun i _ => h i)
  · refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    have h1 := (hb i).1.ne P.hLR
    have h2 := (hu i).ne P.hLR
    constructor
    · intro h'
      exact lt_of_le_of_ne (not_lt.1 fun h'' => lt_asymm h' ((h i).2 h'')) h2
    · intro h'
      exact lt_of_le_of_ne (not_lt.1 fun h'' => lt_asymm h' ((h i).1 h'')) h1.symm

lemma nf_three {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : ∀ i, Function.Injective (B i)) : nf B a + nf B b + nf B c ≤ Fintype.card V := by
  simp only [nf, Finset.card_filter, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ _i : V, 1 := Finset.sum_le_sum fun i _ => by
          have := (hb i).ne hab; have := (hb i).ne hac; have := (hb i).ne hbc
          split_ifs <;> simp_all
    _ = Fintype.card V := by simp

lemma N_add (hu : ∀ i, Function.Injective (U i)) {x y : Fin 3} (hxy : x ≠ y) :
    N U x y + N U y x = Fintype.card V := by
  classical
  rw [N, N, ← Finset.card_union_of_disjoint]
  · rw [← Finset.card_univ]; congr 1; ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne ((hu i).ne hxy.symm)
  · rw [Finset.disjoint_filter]; intro i _ h h'; exact lt_asymm h h'

/-- A poll with W = o ≠ L is never self-confirming: R gets no first
    preference. -/
theorem not_selfConfirming_WR (hu : ∀ i, Function.Injective (U i)) (hb : ∀ i, Best (U i) P (B i))
    (hr : P.r = P.L) (hW : P.W = P.o) : ¬ SelfConfirming B P := by
  rintro ⟨-, h, -⟩
  have ho : P.o = P.R := by rcases P.hro with ⟨-, h⟩ | ⟨h1, -⟩ <;> [exact h; exact absurd (hr.symm.trans h1) P.hLR]
  have : nf B P.o = 0 := by
    rw [nf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h0
    rcases lt_or_gt_of_ne ((hu i).ne P.hLR) with h' | h'
    · have := first_e (hu i) (hb i) (by rw [hW, ho]; exact h')
      rw [ho] at h0
      exact P.heR ((hb i).1 (this.trans h0.symm))
    · have := first_r (hu i) (hb i) (by rw [hW, ho]; exact h') (by rw [hr, ho]; exact h')
      exact (P_ro (P := P)) ((hb i).1 (this.trans h0.symm))
  omega

/-- **Proposition 3**: the winner of a self-confirming poll is the Condorcet
    winner. -/
theorem condorcet (hu : ∀ i, Function.Injective (U i)) (hb : ∀ i, Best (U i) P (B i))
    (hs : SelfConfirming B P) : N U P.R P.L < N U P.L P.R ∧ N U P.e P.L < N U P.L P.e := by
  have hf := final_count (P := P) hu hb
  refine ⟨hf.1 ▸ hf.2 ▸ hs.2.2.1, ?_⟩
  rcases P.hW with hW | hW
  · rcases P.hro with ⟨hr, ho⟩ | ⟨hr, ho⟩
    · exact absurd hs (not_selfConfirming_WR hu hb hr hW)
    · -- W = L: every ballot is sincere
      have hWL : P.W = P.L := hW.trans ho
      have e1 : cnt B P.L P.e = N U P.L P.e := congrArg Finset.card (Finset.filter_congr fun i _ =>
        ⟨fun h => by
          by_contra h'
          rcases lt_or_gt_of_ne ((hu i).ne P.heL) with h'' | h''
          · exact h' h''
          · exact lt_asymm h (sincere_of_WL (hu i) (hb i) hWL h''),
         fun h => sincere_of_WL (hu i) (hb i) hWL h⟩)
      have e2 : cnt B P.e P.L = N U P.e P.L := congrArg Finset.card (Finset.filter_congr fun i _ =>
        ⟨fun h => by
          by_contra h'
          rcases lt_or_gt_of_ne ((hu i).ne P.heL) with h'' | h''
          · exact lt_asymm h (sincere_of_WL (hu i) (hb i) hWL h'')
          · exact h' h'',
         fun h => sincere_of_WL (hu i) (hb i) hWL h⟩)
      have h5 := hs.2.2.2.2
      rw [ho, e1, e2, hWL] at h5
      by_contra hn
      rw [ite_eq_right hn] at h5
      exact P.heL h5
  · -- W = e: the voters who prefer e to L all put e first
    by_contra hn
    have hle : N U P.e P.L ≤ nf B P.e := Finset.card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact first_e (hu i) (hb i) (by rw [hW]; exact hi)
    have h3 := nf_three (B := B) (P_er (P := P)) (P_eo (P := P)) (P_ro (P := P)) fun i => (hb i).1
    have hN := N_add (U := U) hu P.heL
    obtain ⟨h1, h2, -⟩ := hs
    omega

end IRVPlurality
