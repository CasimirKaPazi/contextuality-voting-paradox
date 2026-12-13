/-
  The propositions of the working note *Consent across Levels of Delegation*
  (`notes/consent/consent-across-levels.md`): unanimity with a default, a lottery as default, mandates
  against decisions, and holdings and floors when groups under CORE's one-shot variant decide
  first.

  Votes (Section 2). Profiles are vectors of counts `k : X → ℕ`, with `size`, the single vote
  `e x`, and the second stage `second` (groups counted by size) and `once` (counted once) of
  `RepConsistency.lean`. A deterministic rule is a map `f : (X → ℕ) → X`.

  * `DetCons`, `DetOnceCons`: representative consistency of a deterministic rule, for every
    grouping into non-empty groups. `Unan k x`: all votes are for x, and there is one. `unan d`:
    unanimity with default d.
  * `unan_cons`, `unan_onceCons`: **Proposition 1 (1)**, unanimity with a default is consistent
    with groups counted by size and counted once (`unan_step` is the common argument).
  * `cons2`: consistency for two groups, the only groupings the proofs below use.
  * `pairY`, `pairD`, `twoAlt`, `onTwo`: the four steps of the proof of Proposition 1 (2).
  * `prop1`: **Proposition 1 (2)**, with three or more alternatives a rule that is unanimous
    (`DetUnan`), consistent and unchanged by the renamings that fix d (`NeutralFix`) is
    unanimity with default d, on every non-empty profile.
  * `prop1_two`: **Proposition 1 (3)**, with two alternatives it is one of the two unanimity
    rules.
  * `lotDefault`, `lotDefault_point`: **Proposition 2 (2)**, unanimity with a fixed lottery as
    default is consistent, in the sense of `RepConsistency.RepCons` with independent draws, only
    if every alternative has probability zero or one.

  Acceptance sets (Section 3). Participants `V`, groups given by a map `g : V → G`, acceptance
  sets `A : V → Finset Y`.

  * `mandates`: **Proposition 3 (1)**, the intersection of the groups' mandates is the
    intersection of all acceptance sets.
  * `decisions_sound`: **Proposition 3 (2)**. `decisions_lose`: **Proposition 3 (3)**, for
    every choice function two participants who can agree and decide differently.

  Utilities (Sections 4 and 5). Statements are about values under one utility: `t j` is the
  value of participant j's ideal, the random ballot of a set is worth the average `avg` of
  `CoreDraw.lean`, `hG c` is the value of group c's result, and the fallback of the second stage
  is worth the sum of the `hG c` weighted by the shares `share g c`. A probability is the value
  under an indicator.

  * `avg_groups`: the random ballot of the whole is the mixture of the groups' random ballots
    by their shares.
  * `holdings_two`: **Proposition 4**. `fallback_unsettled`: if no group settles, the fallback
    is the random ballot of the whole.
  * `coalition_floor`: **Proposition 5 (1)**, the chance m/n for m participants who share an
    ideal, however they are spread over the groups.
  * `floor_ge`, `floor_eq`: **Proposition 5 (2)**, the bound and that it is attained, with the
    losses δ of the groups as given numbers.
  * `endowment_kept`, `harm_below`: **Proposition 5 (3)**, both directions.
  * `Tree`, `Tree.holdings`: **Proposition 6**, for a tree of groups with the participants at
    its leaves and any values on its nodes.

  Differences to the note. Every step of the proof of Proposition 1 (2) uses a grouping into two
  groups (the note takes a pair and every other voter alone in one step), and of the renamings
  only the exchanges of two alternatives other than d; three alternatives are needed in `pairD`
  only. Proposition 2 (2) needs the lottery to add up to one and not that it is non-negative.
  Proposition 3 (1) also holds with empty groups. In Proposition 6 the sum is over all inner
  nodes; a node with a single child can have a surplus as well.

  Proposition 8 (1), the second stage as the sequential variant among seats:
  `seats_decomposition`, from `CoreDraw.holdings_decomposition`, with sets of seats as stages.

  Proposition 7 (groups that settle before the wider agreement): `settle_raises`,
  `all_settle_no_harm`, and the four holdings of the example as `settling_dilemma`.

  Not here: Proposition 2 (1), which is Theorem 1 of the draft (`RepConsistency.lean`);
  Proposition 5 with lotteries, the losses δ as minima, the division into one group and single
  participants and the average over divisions (item 4), which are in `ConsentFloors.lean`; the
  remarks of Section 5 after Proposition 6.
-/
module

public import Mathlib
public import Consistency.RepConsistency
public import Consent.CoreDraw

@[expose] public section

open Finset

namespace ConsentLevels

open RepConsistency (size e second once)

section Plain

variable {X : Type}

/-- All votes of the profile are for x, and there is one. -/
def Unan (k : X → ℕ) (x : X) : Prop := 0 < k x ∧ ∀ z, z ≠ x → k z = 0

lemma Unan.unique {k : X → ℕ} {x y : X} (hx : Unan k x) (hy : Unan k y) : x = y := by
  by_contra h
  have := hy.2 x h
  have := hx.1
  omega

/-- Unanimity with default d. -/
noncomputable def unan (d : X) (k : X → ℕ) : X := by
  classical exact if h : ∃ x, Unan k x then h.choose else d

lemma unan_of {d : X} {k : X → ℕ} {x : X} (h : Unan k x) : unan d k = x := by
  have hex : ∃ x, Unan k x := ⟨x, h⟩
  unfold unan
  split_ifs
  exact hex.choose_spec.unique h

lemma unan_not {d : X} {k : X → ℕ} (h : ¬ ∃ x, Unan k x) : unan d k = d := by
  unfold unan
  split_ifs
  rfl

/-- If the result is not the default, the profile is unanimous for it. -/
lemma unan_ne {d : X} {k : X → ℕ} (h : unan d k ≠ d) : Unan k (unan d k) := by
  by_cases hex : ∃ x, Unan k x
  · obtain ⟨x, hx⟩ := hex
    rw [unan_of hx]; exact hx
  · exact absurd (unan_not hex) h

end Plain

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Deterministic rules on votes (Section 2, Proposition 1) -/

/-- Representative consistency of a deterministic rule, groups counted by size. -/
def DetCons (f : (X → ℕ) → X) : Prop :=
  ∀ (D : ℕ) (kd : Fin D → X → ℕ), (∀ d, 0 < size (kd d)) →
    f (second kd fun d => f (kd d)) = f (∑ d, kd d)

/-- Representative consistency of a deterministic rule, groups counted once each. -/
def DetOnceCons (f : (X → ℕ) → X) : Prop :=
  ∀ (D : ℕ) (kd : Fin D → X → ℕ), 0 < D → (∀ d, 0 < size (kd d)) →
    f (once fun d => f (kd d)) = f (∑ d, kd d)

omit [DecidableEq X] in
lemma size_pos_of_pos {k : X → ℕ} {x : X} (h : 0 < k x) : 0 < size k :=
  lt_of_lt_of_le h (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ x))

omit [DecidableEq X] in
lemma exists_pos_of_size {k : X → ℕ} (h : 0 < size k) : ∃ x, 0 < k x := by
  by_contra hc
  push Not at hc
  have : size k = 0 := sum_eq_zero fun x _ => Nat.le_zero.mp (hc x)
  omega

/-- A part of a profile unanimous for x, if not empty, is unanimous for x. -/
lemma Unan.part {D : ℕ} {kd : Fin D → X → ℕ} {x : X} (h : Unan (∑ d, kd d) x) (d : Fin D)
    (hd : 0 < size (kd d)) : Unan (kd d) x := by
  have hz : ∀ z, z ≠ x → kd d z = 0 := by
    intro z hzx
    have h0 := h.2 z hzx
    rw [Finset.sum_apply] at h0
    exact (sum_eq_zero_iff.mp h0) d (mem_univ d)
  refine ⟨?_, hz⟩
  obtain ⟨w, hw⟩ := exists_pos_of_size hd
  by_cases hwx : w = x
  · rwa [hwx] at hw
  · rw [hz w hwx] at hw; omega

omit [Fintype X] [DecidableEq X] in
/-- If every group is unanimous for x, so is the whole. -/
lemma Unan.whole {D : ℕ} {kd : Fin D → X → ℕ} {x : X} (hD : 0 < D) (h : ∀ d, Unan (kd d) x) :
    Unan (∑ d, kd d) x := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Finset.sum_apply]
    exact lt_of_lt_of_le (h ⟨0, hD⟩).1
      (single_le_sum (f := fun d => kd d x) (fun _ _ => Nat.zero_le _) (mem_univ _))
  · rw [Finset.sum_apply]
    exact sum_eq_zero fun d _ => (h d).2 z hz

/-- The second stage is unanimous for w exactly when every group returned w (by size). -/
lemma unan_second {D : ℕ} {kd : Fin D → X → ℕ} (hkd : ∀ d, 0 < size (kd d)) {y : Fin D → X}
    {w : X} (h : Unan (second kd y) w) : ∀ d, y d = w := by
  intro d
  by_contra hne
  have h0 := h.2 (y d) hne
  unfold second at h0
  have := (sum_eq_zero_iff.mp h0) d (mem_univ d)
  simp only [ite_true] at this
  have := hkd d
  omega

lemma second_unan {D : ℕ} {kd : Fin D → X → ℕ} (hD : 0 < D) (hkd : ∀ d, 0 < size (kd d))
    {y : Fin D → X} {w : X} (h : ∀ d, y d = w) : Unan (second kd y) w := by
  refine ⟨?_, fun z hz => ?_⟩
  · unfold second
    refine lt_of_lt_of_le (hkd ⟨0, hD⟩) ?_
    have := single_le_sum (f := fun d => if y d = w then size (kd d) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ (⟨0, hD⟩ : Fin D))
    simpa [h] using this
  · unfold second
    exact sum_eq_zero fun d _ => by simp [h d, Ne.symm hz]

omit [Fintype X] in
lemma unan_once {D : ℕ} {y : Fin D → X} {w : X} (h : Unan (once y) w) : ∀ d, y d = w := by
  intro d
  by_contra hne
  have h0 := h.2 (y d) hne
  unfold once at h0
  have := (sum_eq_zero_iff.mp h0) d (mem_univ d)
  simp at this

omit [Fintype X] in
lemma once_unan {D : ℕ} (hD : 0 < D) {y : Fin D → X} {w : X} (h : ∀ d, y d = w) :
    Unan (once y) w := by
  refine ⟨?_, fun z hz => ?_⟩
  · unfold once
    have := single_le_sum (f := fun d => if y d = w then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ (⟨0, hD⟩ : Fin D))
    simp only [h, ite_true] at this ⊢
    omega
  · unfold once
    exact sum_eq_zero fun d _ => by simp [h d, Ne.symm hz]

/-- The common step: the results of the groups and the result of the whole. -/
lemma unan_step (d : X) {D : ℕ} (hD : 0 < D) (kd : Fin D → X → ℕ)
    (hkd : ∀ i, 0 < size (kd i)) (K : X → ℕ)
    (h1 : ∀ w, Unan K w → ∀ i, unan d (kd i) = w)
    (h2 : ∀ w, (∀ i, unan d (kd i) = w) → Unan K w) :
    unan d K = unan d (∑ i, kd i) := by
  by_cases hex : ∃ x, Unan (∑ i, kd i) x
  · obtain ⟨x, hx⟩ := hex
    rw [unan_of hx]
    exact unan_of (h2 x fun i => unan_of (hx.part i (hkd i)))
  · rw [unan_not hex]
    by_contra hne
    have hK := unan_ne hne
    have hall := h1 _ hK
    exact hex ⟨_, Unan.whole hD fun i => by
      have := unan_ne (d := d) (k := kd i) (by rw [hall i]; exact hne)
      rwa [hall i] at this⟩

/-- **Proposition 1 (1)**, groups counted by size. -/
theorem unan_cons (d : X) : DetCons (unan d) := by
  intro D kd hkd
  rcases Nat.eq_zero_or_pos D with h0 | hD
  · subst h0
    have : second kd (fun i => unan d (kd i)) = ∑ i, kd i := by
      funext z; simp [second]
    rw [this]
  · exact unan_step d hD kd hkd _ (fun w h => unan_second hkd h)
      (fun w h => second_unan hD hkd h)

/-- **Proposition 1 (1)**, groups counted once each. -/
theorem unan_onceCons (d : X) : DetOnceCons (unan d) := by
  intro D kd hD hkd
  exact unan_step d hD kd hkd _ (fun w h => unan_once h) (fun w h => once_unan hD h)

/-! ### Uniqueness (Proposition 1 (2) and (3)) -/

lemma size_smul_e (n : ℕ) (x : X) : size (n • e x) = n := by
  simp [size, e]

lemma size_e_add (x y : X) : size (e x + e y) = 2 := by
  rw [RepConsistency.size_add, RepConsistency.size_e, RepConsistency.size_e]

/-- Unanimity of a deterministic rule. -/
def DetUnan (f : (X → ℕ) → X) : Prop := ∀ x n, 0 < n → f (n • e x) = x

omit [Fintype X] in
lemma DetUnan.one {f : (X → ℕ) → X} (hU : DetUnan f) (x : X) : f (e x) = x := by
  have := hU x 1 Nat.one_pos
  rwa [one_smul] at this

/-- Consistency for two groups. -/
lemma cons2 {f : (X → ℕ) → X} (hC : DetCons f) (p r : X → ℕ) (hp : 0 < size p)
    (hr : 0 < size r) : f (size p • e (f p) + size r • e (f r)) = f (p + r) := by
  have h := hC 2 ![p, r] (by intro d; fin_cases d <;> simpa)
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h]
  congr 1
  funext z
  simp only [second, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one, mul_zero]
  congr 1 <;> (split_ifs <;> simp_all)

omit [Fintype X] in
lemma e_comp (x : X) (σ : Equiv.Perm X) : e x ∘ σ = e (σ.symm x) := by
  funext z
  simp [e, Equiv.eq_symm_apply]

/-- A rule unchanged by the renamings of the alternatives that fix d. -/
def NeutralFix (f : (X → ℕ) → X) (d : X) : Prop :=
  ∀ σ : Equiv.Perm X, σ d = d → ∀ k, f (k ∘ σ) = σ.symm (f k)

section Unique

variable {f : (X → ℕ) → X} {d : X}

/-- Two voters for different alternatives other than d: the result is d. -/
lemma pairY (hU : DetUnan f) (hC : DetCons f) (hN : NeutralFix f d) {x y : X} (hxy : x ≠ y)
    (hxd : x ≠ d) (hyd : y ≠ d) : f (e x + e y) = d := by
  by_contra hzd
  set z := f (e x + e y) with hz
  have hs : Equiv.swap x y z = z := by
    have h := hN (Equiv.swap x y) (Equiv.swap_apply_of_ne_of_ne hxd.symm hyd.symm) (e x + e y)
    have hp : (e x + e y) ∘ (Equiv.swap x y) = e x + e y := by
      show e x ∘ _ + e y ∘ _ = _
      rw [e_comp, e_comp]
      simp [add_comm]
    rw [hp] at h
    simpa using h.symm
  have hzx : z ≠ x := fun h => hxy (by rw [h] at hs; simpa using hs.symm)
  have hzy : z ≠ y := fun h => hxy (by rw [h] at hs; simpa using hs)
  have hxz : f (e x + e z) = y := by
    have h := hN (Equiv.swap y z) (Equiv.swap_apply_of_ne_of_ne hyd.symm (Ne.symm hzd)) (e x + e y)
    have hp : (e x + e y) ∘ (Equiv.swap y z) = e x + e z := by
      show e x ∘ _ + e y ∘ _ = _
      rw [e_comp, e_comp]
      simp [Equiv.swap_apply_of_ne_of_ne hxy hzx.symm]
    rw [hp, ← hz] at h
    simpa using h
  have c1 := cons2 hC (e x + e y) (e z) (by rw [size_e_add]; omega)
    (by rw [RepConsistency.size_e]; omega)
  have c2 := cons2 hC (e x + e z) (e y) (by rw [size_e_add]; omega)
    (by rw [RepConsistency.size_e]; omega)
  rw [size_e_add, RepConsistency.size_e, hU.one, ← hz, ← add_smul, hU z _ (by omega)] at c1
  rw [size_e_add, RepConsistency.size_e, hU.one, hxz, ← add_smul, hU y _ (by omega),
    add_right_comm] at c2
  exact hzy (c1.trans c2.symm)

/-- One voter for an alternative x other than d and one for d: the result is d. -/
lemma pairD (hX : 3 ≤ Fintype.card X) (hU : DetUnan f) (hC : DetCons f) (hN : NeutralFix f d)
    {x : X} (hxd : x ≠ d) : f (e x + e d) = d := by
  by_contra hvd
  set v := f (e x + e d) with hv
  obtain ⟨y, hyx, hyd, hvy⟩ : ∃ y, y ≠ x ∧ y ≠ d ∧ (v = y ∨ v = x) := by
    by_cases hvx : v = x
    · have : ∃ y, y ∉ ({x, d} : Finset X) := by
        by_contra hc
        push Not at hc
        have h1 : (univ : Finset X).card ≤ ({x, d} : Finset X).card :=
          card_le_card fun y _ => hc y
        have h2 := card_le_two (a := x) (b := d)
        rw [card_univ] at h1
        omega
      obtain ⟨y, hy⟩ := this
      simp only [mem_insert, mem_singleton, not_or] at hy
      exact ⟨y, hy.1, hy.2, Or.inr hvx⟩
    · exact ⟨v, hvx, hvd, Or.inl rfl⟩
  have hxy := pairY hU hC hN (Ne.symm hyx) hxd hyd
  have c2 := cons2 hC (e x + e d) (e y) (by rw [size_e_add]; omega)
    (by rw [RepConsistency.size_e]; omega)
  have c1 := cons2 hC (e x + e y) (e d) (by rw [size_e_add]; omega)
    (by rw [RepConsistency.size_e]; omega)
  rw [size_e_add, RepConsistency.size_e, hU.one, hxy, ← add_smul, hU d _ (by omega)] at c1
  rw [size_e_add, RepConsistency.size_e, hU.one, ← hv, add_right_comm, ← c1] at c2
  rcases hvy with h | h
  · rw [h, ← add_smul, hU y _ (by omega)] at c2
    exact hyd c2
  · rw [h] at c2
    have c3 := cons2 hC (e x) (e x + e y) (by rw [RepConsistency.size_e]; omega)
      (by rw [size_e_add]; omega)
    have c4 := cons2 hC (e x + e d) (e d) (by rw [size_e_add]; omega)
      (by rw [RepConsistency.size_e]; omega)
    have c5 := cons2 hC (e x + e d) (e x) (by rw [size_e_add]; omega)
      (by rw [RepConsistency.size_e]; omega)
    rw [size_e_add, RepConsistency.size_e, hU.one, hxy] at c3
    rw [size_e_add, RepConsistency.size_e, hU.one, ← hv, h] at c4
    rw [size_e_add, RepConsistency.size_e, hU.one, ← hv, h, ← add_smul, hU x _ (by omega)] at c5
    have e1 : (2 • e x + 1 • e y : X → ℕ) = e x + (e x + e y) := by
      funext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (1 • e x + 2 • e d : X → ℕ) = e x + e d + e d := by
      funext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e3 : (2 • e x + 1 • e d : X → ℕ) = e x + e d + e x := by
      funext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, ← c3, e2, ← c4, e3, ← c5] at c2
    exact hxd c2

/-- Votes for x and for d only, both present: the result is d, once it is d for one of each. -/
lemma twoAlt (hU : DetUnan f) (hC : DetCons f) {x : X} (hxd : f (e x + e d) = d) :
    ∀ i j : ℕ, f ((i + 1) • e x + (j + 1) • e d) = d := by
  have sz : ∀ a b : ℕ, size (a • e x + b • e d) = a + b := fun a b => by
    rw [RepConsistency.size_add, size_smul_e, size_smul_e]
  intro i
  induction i with
  | zero =>
    intro j
    rcases j with _ | j
    · simpa using hxd
    · have c := cons2 hC (e x + e d) ((j + 1) • e d) (by rw [size_e_add]; omega)
        (by rw [size_smul_e]; omega)
      rw [size_e_add, size_smul_e, hxd, hU d _ (by omega), ← add_smul, hU d _ (by omega)] at c
      refine (congrArg f ?_).trans c.symm
      funext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  | succ i ih =>
    intro j
    rcases j with _ | j
    · have c := cons2 hC (e x + e d) ((i + 1) • e x) (by rw [size_e_add]; omega)
        (by rw [size_smul_e]; omega)
      rw [size_e_add, size_smul_e, hxd, hU x _ (by omega), add_comm (2 • e d), ih 1] at c
      refine (congrArg f ?_).trans c.symm
      funext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have c := cons2 hC (e x + e d) ((i + 1) • e x + (j + 1) • e d) (by rw [size_e_add]; omega)
        (by rw [sz]; omega)
      rw [size_e_add, sz, hxd, ih j, ← add_smul, hU d _ (by omega)] at c
      refine (congrArg f ?_).trans c.symm
      funext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The same for a profile given by its counts. -/
lemma onTwo (hU : DetUnan f) (hC : DetCons f) {x : X} (hne : x ≠ d) (hxd : f (e x + e d) = d)
    {k : X → ℕ} (hx : 0 < k x) (hd : 0 < k d) (h0 : ∀ z, z ≠ x → z ≠ d → k z = 0) : f k = d := by
  have hk : k = ((k x - 1) + 1) • e x + ((k d - 1) + 1) • e d := by
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    by_cases hwx : w = x
    · subst hwx; simp [hne]; omega
    · by_cases hwd : w = d
      · subst hwd; simp [hwx]; omega
      · simp [hwx, hwd, h0 w hwx hwd]
  rw [hk]
  exact twoAlt hU hC hxd _ _

/-- **Proposition 1 (2)**: with three or more alternatives, a deterministic rule that is
unanimous, representatively consistent and unchanged by the renamings that fix d is unanimity
with default d. -/
theorem prop1 (hX : 3 ≤ Fintype.card X) (hU : DetUnan f) (hC : DetCons f) (hN : NeutralFix f d)
    (k : X → ℕ) (hk : 0 < size k) : f k = unan d k := by
  by_cases hex : ∃ x, Unan k x
  · obtain ⟨x, hx⟩ := hex
    rw [unan_of hx]
    have : k = k x • e x := by
      funext w
      by_cases hw : w = x
      · subst hw; simp [e]
      · simp [e, hw, hx.2 w hw]
    rw [this]
    exact hU x _ hx.1
  · rw [unan_not hex]
    by_cases h2 : ∃ x y, x ≠ y ∧ x ≠ d ∧ y ≠ d ∧ 0 < k x ∧ 0 < k y
    · obtain ⟨x, y, hxy, hxd, hyd, hx, hy⟩ := h2
      set r : X → ℕ := fun w => k w - e x w - e y w with hr
      have hkr : k = e x + e y + r := by
        funext w
        simp only [Pi.add_apply, hr, e]
        by_cases hwx : w = x
        · subst hwx; simp [hxy]; omega
        · by_cases hwy : w = y
          · subst hwy; simp [hwx]; omega
          · simp [hwx, hwy]
      have hp := pairY hU hC hN hxy hxd hyd
      rw [hkr]
      rcases Nat.eq_zero_or_pos (size r) with h0 | hpos
      · have : r = 0 := by
          funext w
          exact (sum_eq_zero_iff.mp h0) w (mem_univ w)
        rw [this, add_zero]; exact hp
      · have c := cons2 hC (e x + e y) r (by rw [size_e_add]; omega) hpos
        rw [size_e_add, hp] at c
        rw [← c]
        by_cases hfr : f r = d
        · rw [hfr, ← add_smul]; exact hU d _ (by omega)
        · refine onTwo hU hC hfr (pairD hX hU hC hN hfr) ?_ ?_ ?_
          · simp [e, hfr, hpos]
          · simp [e]
          · intro w h1 h2; simp [e, h1, h2]
    · push Not at h2
      have hY : ∃ x, x ≠ d ∧ 0 < k x := by
        by_contra hc
        push Not at hc
        refine hex ⟨d, ?_, fun z hz => Nat.le_zero.mp (hc z hz)⟩
        obtain ⟨w, hw⟩ := exists_pos_of_size hk
        by_cases hwd : w = d
        · rwa [hwd] at hw
        · have := hc w hwd; omega
      obtain ⟨x, hxd, hx⟩ := hY
      have hoth : ∀ z, z ≠ x → z ≠ d → k z = 0 := by
        intro z hzx hzd
        by_contra hz
        exact hz (Nat.le_zero.mp (h2 x z (Ne.symm hzx) hxd hzd hx))
      have hd : 0 < k d := by
        by_contra hd0
        refine hex ⟨x, hx, fun z hz => ?_⟩
        by_cases hzd : z = d
        · rw [hzd]; omega
        · exact hoth z hz hzd
      exact onTwo hU hC hxd (pairD hX hU hC hN hxd) hx hd hoth

/-- **Proposition 1 (3)**: with two alternatives a and b, a deterministic rule that is unanimous
and representatively consistent is unanimity with default a or with default b. -/
theorem prop1_two {a b : X} (hab : a ≠ b) (hX : ∀ z, z = a ∨ z = b) (hU : DetUnan f)
    (hC : DetCons f) :
    (∀ k, 0 < size k → f k = unan a k) ∨ (∀ k, 0 < size k → f k = unan b k) := by
  have key : ∀ x y : X, x ≠ y → (∀ z, z = x ∨ z = y) → f (e x + e y) = y →
      ∀ k, 0 < size k → f k = unan y k := by
    intro x y hxy hX' hy k hk
    by_cases hex : ∃ w, Unan k w
    · obtain ⟨w, hw⟩ := hex
      rw [unan_of hw]
      have : k = k w • e w := by
        funext z
        by_cases hz : z = w
        · subst hz; simp [e]
        · simp [e, hz, hw.2 z hz]
      rw [this]
      exact hU w _ hw.1
    · rw [unan_not hex]
      have hpos : ∀ u v : X, u ≠ v → (∀ z, z = u ∨ z = v) → 0 < k u := by
        intro u v huv huv'
        by_contra h0
        refine hex ⟨v, ?_, fun z hz => ?_⟩
        · obtain ⟨w, hw⟩ := exists_pos_of_size hk
          rcases huv' w with h | h
          · rw [h] at hw; omega
          · rwa [h] at hw
        · rcases huv' z with h | h
          · rw [h]; omega
          · exact absurd h hz
      exact onTwo (d := y) hU hC hxy hy (hpos x y hxy hX')
        (hpos y x (Ne.symm hxy) fun z => (hX' z).symm)
        (fun z h1 h2 => by rcases hX' z with h | h <;> contradiction)
  rcases hX (f (e a + e b)) with h | h
  · left
    refine key b a (Ne.symm hab) (fun z => (hX z).symm) ?_
    rwa [add_comm]
  · right
    exact key a b hab hX h

end Unique

/-! ### A fixed lottery as default (Proposition 2 (2)) -/

/-- Unanimity with the lottery `lam` as default: the unanimous vote for certain, and `lam` on
every profile that is not unanimous. -/
noncomputable def lotDefault (lam : X → ℝ) (k : X → ℕ) (x : X) : ℝ := by
  classical exact if ∃ w, Unan k w then (if Unan k x then 1 else 0) else lam x

lemma lotDefault_unan (lam : X → ℝ) {k : X → ℕ} {w : X} (h : Unan k w) (x : X) :
    lotDefault lam k x = if x = w then 1 else 0 := by
  classical
  have hex : ∃ w, Unan k w := ⟨w, h⟩
  unfold lotDefault
  by_cases hx : x = w
  · subst hx; simp [hex, h]
  · have : ¬ Unan k x := fun h' => hx (h'.unique h)
    simp [hex, this, hx]

omit [DecidableEq X] in
lemma lotDefault_not (lam : X → ℝ) {k : X → ℕ} (h : ¬ ∃ w, Unan k w) (x : X) :
    lotDefault lam k x = lam x := by
  classical
  unfold lotDefault
  simp [h]

/-- **Proposition 2 (2)**: if unanimity with a fixed lottery as default, drawn anew in every
group that is not unanimous, is representatively consistent, the lottery is a point mass: every
alternative has probability zero or one. The profile is two votes for x and one for y, with one
voter for x alone. -/
theorem lotDefault_point (lam : X → ℝ) (hsum : ∑ x, lam x = 1)
    (hC : RepConsistency.RepCons (lotDefault lam)) {x y : X} (hxy : x ≠ y) :
    lam x = 0 ∨ lam x = 1 := by
  have hpair : ¬ ∃ w, Unan (e x + e y) w := by
    rintro ⟨w, hw⟩
    by_cases h : w = x
    · have := hw.2 y (by rw [h]; exact Ne.symm hxy); simp [e] at this
    · have := hw.2 x (Ne.symm h); simp [e] at this
  have hwhole : ¬ ∃ w, Unan (e x + (e x + e y)) w := by
    rintro ⟨w, hw⟩
    by_cases h : w = x
    · have := hw.2 y (by rw [h]; exact Ne.symm hxy); simp [e] at this
    · have := hw.2 x (Ne.symm h); simp [e] at this
  have h := hC 2 ![e x, e x + e y] (by
    intro d; fin_cases d
    · simp [RepConsistency.size_e]
    · simp [size_e_add]) x
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [lotDefault_not lam hwhole] at h
  unfold RepConsistency.twoStage at h
  rw [RepConsistency.sum_sure_others (fun d => lotDefault lam (![e x, e x + e y] d)) 1
    (fun _ => x) (fun d hd z => by
      have hd0 : d = 0 := by fin_cases d <;> simp_all
      subst hd0
      simp only [Matrix.cons_val_zero]
      exact lotDefault_unan lam (k := e x) (w := x) ⟨by simp [e], fun z hz => by simp [e, hz]⟩ z)]
    at h
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  have hval : ∀ a, lotDefault lam (second ![e x, e x + e y] (Function.update (fun _ => x) 1 a)) x
      = lam x + if a = x then 1 - lam x else 0 := by
    intro a
    have hsec : second ![e x, e x + e y] (Function.update (fun _ => x) 1 a) = e x + 2 • e a := by
      funext z
      simp only [second, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        RepConsistency.size_e, size_e_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
      have h0 : Function.update (fun _ : Fin 2 => x) 1 a 0 = x := by
        rw [Function.update_of_ne (by decide)]
      have h1 : Function.update (fun _ : Fin 2 => x) 1 a 1 = a := by simp
      rw [h0, h1]
      simp only [@eq_comm _ z, mul_ite, mul_one, mul_zero]
    rw [hsec]
    by_cases ha : a = x
    · subst ha
      rw [lotDefault_unan lam (w := a) ⟨by simp [e], fun z hz => by simp [e, hz]⟩]
      simp
    · rw [lotDefault_not lam]
      · simp [ha]
      · rintro ⟨w, hw⟩
        by_cases h' : w = x
        · have := hw.2 a (by rw [h']; exact ha); simp [e] at this
        · have := hw.2 x (Ne.symm h'); simp [e] at this
  simp_rw [lotDefault_not lam hpair, hval, mul_add, mul_ite, mul_zero] at h
  rw [sum_add_distrib, ← sum_mul, hsum, one_mul, sum_ite_eq' univ x] at h
  simp only [mem_univ, ite_true] at h
  have h0 : lam x * (1 - lam x) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact Or.inl h1
  · right; linarith

/-! ### Acceptance sets (Section 3, Proposition 3) -/

section Acceptance

variable {V G Y : Type} [Fintype V] [Fintype G] [Fintype Y] [DecidableEq G] [DecidableEq Y]

/-- The members of group c under the division g. -/
def members (g : V → G) (c : G) : Finset V := univ.filter fun i => g i = c

/-- The mandate of a group: what all its members accept. -/
def mandate (A : V → Finset Y) (g : V → G) (c : G) : Finset Y := (members g c).inf A

/-- **Proposition 3 (1)**: what the groups can agree on, each with its mandate, is what the
whole can agree on. -/
theorem mandates (A : V → Finset Y) (g : V → G) :
    (univ : Finset G).inf (mandate A g) = (univ : Finset V).inf A := by
  ext y
  simp only [Finset.mem_inf, mem_univ, true_implies, mandate, members, mem_filter, true_and]
  exact ⟨fun h i => h (g i) i rfl, fun h c i _ => h i⟩

/-- The decision of a group by the choice function `ch`: an alternative that all members accept,
or none. -/
def decision (ch : Finset Y → Y) (A : V → Finset Y) (g : V → G) (c : G) : Option Y :=
  if (mandate A g c).Nonempty then some (ch (mandate A g c)) else none

omit [Fintype G] in
/-- **Proposition 3 (2)**: if every group decides for y, every participant accepts y. -/
theorem decisions_sound (ch : Finset Y → Y) (hch : ∀ S : Finset Y, S.Nonempty → ch S ∈ S)
    (A : V → Finset Y) (g : V → G) (y : Y) (h : ∀ c, decision ch A g c = some y) (i : V) :
    y ∈ A i := by
  have hc := h (g i)
  unfold decision at hc
  split_ifs at hc with hne
  have hy : y ∈ mandate A g (g i) := by
    have := hch _ hne
    rwa [Option.some.inj hc] at this
  simp only [mandate, Finset.mem_inf, members, mem_filter, mem_univ, true_and] at hy
  exact hy i rfl

omit [Fintype Y] in
/-- **Proposition 3 (3)**: for every choice function and two alternatives there are two
participants, one accepting both and one accepting one of them, whose decisions differ although
they could agree. Each is a group alone. -/
theorem decisions_lose (ch : Finset Y → Y) (hch : ∀ S : Finset Y, S.Nonempty → ch S ∈ S)
    {y₁ y₂ : Y} (hne : y₁ ≠ y₂) :
    ∃ A : Bool → Finset Y, (A true ∩ A false).Nonempty ∧ ch (A true) ≠ ch (A false) := by
  have hmem := hch {y₁, y₂} ⟨y₁, by simp⟩
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h
  · refine ⟨fun b => if b then {y₁, y₂} else {y₂}, ⟨y₂, by simp⟩, ?_⟩
    have h2 := hch {y₂} ⟨y₂, by simp⟩
    simp only [mem_singleton] at h2
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [h, h2]; exact hne
  · refine ⟨fun b => if b then {y₁, y₂} else {y₁}, ⟨y₁, by simp⟩, ?_⟩
    have h2 := hch {y₁} ⟨y₁, by simp⟩
    simp only [mem_singleton] at h2
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [h, h2]; exact Ne.symm hne

end Acceptance

/-! ### Utilities, with the random ballot as default (Sections 4 and 5) -/

section Values

open CoreDraw (avg)

variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq G]

/-- The share of group c: its size over the number of participants. -/
noncomputable def share (g : V → G) (c : G) : ℝ := ((members g c).card : ℝ) / Fintype.card V

omit [Fintype G] in
lemma share_nonneg (g : V → G) (c : G) : 0 ≤ share g c := by
  unfold share; positivity

omit [Fintype G] in
lemma share_mul_avg (g : V → G) (c : G) (t : V → ℝ) :
    share g c * avg (members g c) t = (Fintype.card V : ℝ)⁻¹ * ∑ j ∈ members g c, t j := by
  unfold share avg
  by_cases h : (members g c).card = 0
  · rw [Finset.card_eq_zero.mp h]; simp
  · have : ((members g c).card : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

/-- **The random ballot composes**: the random ballot of the whole is the mixture of the groups'
random ballots by their shares. Here for the value under any utility, `t j` being the value of
participant j's ideal. -/
theorem avg_groups (g : V → G) (t : V → ℝ) :
    avg univ t = ∑ c, share g c * avg (members g c) t := by
  simp_rw [share_mul_avg, ← mul_sum]
  unfold avg members
  rw [card_univ, sum_fiberwise]

/-- **Proposition 4 (holdings)**: with `hG c` the value of group c's result, `M` the value of
what the whole adopts and the fallback of the second stage the mixture of the groups' results by
their shares, the holding is the endowment, plus the groups' surpluses over their random ballots
weighted by their shares, plus the surplus at the top. -/
theorem holdings_two (g : V → G) (t : V → ℝ) (hG : G → ℝ) (M : ℝ) :
    M = avg univ t + ∑ c, share g c * (hG c - avg (members g c) t)
      + (M - ∑ c, share g c * hG c) := by
  rw [avg_groups g t]
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  ring

/-- If no group settles, the fallback of the second stage is the random ballot of the whole. -/
theorem fallback_unsettled (g : V → G) (t : V → ℝ) (hG : G → ℝ)
    (h : ∀ c, (members g c).Nonempty → hG c = avg (members g c) t) :
    ∑ c, share g c * hG c = avg univ t := by
  rw [avg_groups g t]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : (members g c).Nonempty
  · rw [h c hc]
  · rw [not_nonempty_iff_eq_empty] at hc
    simp [share, hc]

/-- **Proposition 5 (2), the bound**: if the result of every group is worth at least its random
ballot less δ, the fallback of the second stage is worth at least the endowment less the δ of
the groups weighted by their shares. For the floor, δ is zero for the participant's own group,
which falls back, and the harm at one step for the others. -/
theorem floor_ge (g : V → G) (t : V → ℝ) (hG δ : G → ℝ)
    (h : ∀ c, (members g c).Nonempty → avg (members g c) t - δ c ≤ hG c) :
    avg univ t - ∑ c, share g c * δ c ≤ ∑ c, share g c * hG c := by
  rw [avg_groups g t, ← sum_sub_distrib]
  refine sum_le_sum fun c _ => ?_
  by_cases hc : (members g c).Nonempty
  · have := mul_le_mul_of_nonneg_left (h c hc) (share_nonneg g c)
    linarith [mul_sub (share g c) (avg (members g c) t) (δ c)]
  · rw [not_nonempty_iff_eq_empty] at hc
    simp [share, hc]

/-- **Proposition 5 (2), attained**: if every group's result is worth exactly its random ballot
less δ, the bound is an equality. -/
theorem floor_eq (g : V → G) (t : V → ℝ) (hG δ : G → ℝ)
    (h : ∀ c, (members g c).Nonempty → hG c = avg (members g c) t - δ c) :
    ∑ c, share g c * hG c = avg univ t - ∑ c, share g c * δ c := by
  rw [avg_groups g t, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : (members g c).Nonempty
  · rw [h c hc]; ring
  · rw [not_nonempty_iff_eq_empty] at hc
    simp [share, hc]

/-- **Proposition 5 (3), one direction**: if no group's result is worth less than its random
ballot, the fallback of the second stage is worth at least the endowment. -/
theorem endowment_kept (g : V → G) (t : V → ℝ) (hG : G → ℝ)
    (h : ∀ c, (members g c).Nonempty → avg (members g c) t ≤ hG c) :
    avg univ t ≤ ∑ c, share g c * hG c := by
  have := floor_ge g t hG (fun _ => 0) (fun c hc => by simpa using h c hc)
  simpa using this

/-- **Proposition 5 (3), the other direction**: if one group's result is worth less than its
random ballot and every other group falls back, the fallback of the second stage is worth less
than the endowment. -/
theorem harm_below [Nonempty V] (g : V → G) (t : V → ℝ) (hG : G → ℝ) (c₀ : G)
    (h0 : (members g c₀).Nonempty) (hlt : hG c₀ < avg (members g c₀) t)
    (h : ∀ c, c ≠ c₀ → (members g c).Nonempty → hG c = avg (members g c) t) :
    ∑ c, share g c * hG c < avg univ t := by
  rw [avg_groups g t]
  refine sum_lt_sum (fun c _ => ?_) ⟨c₀, mem_univ _, ?_⟩
  · by_cases hc : c = c₀
    · subst hc
      exact mul_le_mul_of_nonneg_left hlt.le (share_nonneg g c)
    · by_cases hne : (members g c).Nonempty
      · rw [h c hc hne]
      · rw [not_nonempty_iff_eq_empty] at hne
        simp [share, hne]
  · refine mul_lt_mul_of_pos_left hlt ?_
    unfold share
    have : 0 < (members g c₀).card := Finset.card_pos.mpr h0
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    positivity

/-- **Proposition 5 (1), the floor of a coalition**: let the participants of C share the ideal
x, and let `P c` be the probability of x in group c's result, which is that of the group's
random ballot for every group with a member of C. Then the fallback of the second stage gives x
at least the probability |C| / n, however C is spread over the groups. -/
theorem coalition_floor {X : Type} [DecidableEq X] [DecidableEq V] (g : V → G) (ideal : V → X)
    (x : X) (C : Finset V) (hC : ∀ i ∈ C, ideal i = x) (P : G → ℝ) (hP : ∀ c, 0 ≤ P c)
    (hfall : ∀ i ∈ C, P (g i) = avg (members g (g i)) (fun j => if ideal j = x then 1 else 0)) :
    (C.card : ℝ) / Fintype.card V ≤ ∑ c, share g c * P c := by
  have hterm : ∀ c, ((C.filter fun i => g i = c).card : ℝ) / Fintype.card V ≤ share g c * P c := by
    intro c
    by_cases hc : ∃ i ∈ C, g i = c
    · obtain ⟨i, hi, rfl⟩ := hc
      rw [hfall i hi, share_mul_avg, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_boole]
      exact_mod_cast card_le_card fun j hj => by
        simp only [mem_filter, members, mem_univ, true_and] at hj ⊢
        exact ⟨hj.2, hC j hj.1⟩
    · have : C.filter (fun i => g i = c) = ∅ := by
        ext i; simp only [mem_filter, notMem_empty, iff_false, not_and]
        exact fun hi hg => hc ⟨i, hi, hg⟩
      rw [this]
      simpa using mul_nonneg (share_nonneg g c) (hP c)
  calc (C.card : ℝ) / Fintype.card V
      = ∑ c, ((C.filter fun i => g i = c).card : ℝ) / Fintype.card V := by
        rw [← sum_div]
        congr 1
        exact_mod_cast (card_eq_sum_card_fiberwise (f := g) (t := univ) fun _ _ => mem_univ _)
    _ ≤ ∑ c, share g c * P c := sum_le_sum fun c _ => hterm c

end Values

/-! ### Any tree of groups (Proposition 6) -/

/-- A tree of groups with the participants at its leaves. -/
inductive Tree (V : Type) where
  | leaf : V → Tree V
  | node : (n : ℕ) → (Fin n → Tree V) → Tree V

namespace Tree

variable {V : Type}

/-- The number of participants below a node. -/
def size : Tree V → ℕ
  | leaf _ => 1
  | node _ cs => ∑ i, (cs i).size

/-- The sum over the participants below a node of the values of their ideals. -/
def tot (u : V → ℝ) : Tree V → ℝ
  | leaf j => u j
  | node _ cs => ∑ i, (cs i).tot u

/-- The fallback of a node: the mixture of its children's values by their sizes. -/
noncomputable def fallback (h : Tree V → ℝ) : Tree V → ℝ
  | leaf j => h (leaf j)
  | node n cs => ∑ i, ((cs i).size : ℝ) / ((node n cs).size : ℝ) * h (cs i)

/-- The surpluses of the nodes below and at a node, each multiplied by the node's size. -/
noncomputable def wsum (h : Tree V → ℝ) : Tree V → ℝ
  | leaf _ => 0
  | node n cs => ((node n cs).size : ℝ) * (h (node n cs) - fallback h (node n cs))
      + ∑ i, (cs i).wsum h

/-- **Proposition 6**: for any values `h` on the nodes that give a single participant the value
of the own ideal, the value at a node times its size is the sum of the values of the ideals
below it, plus the surpluses of the nodes below and at it, each times the node's size. Divided
by the size: the value is the endowment plus the surpluses weighted by |N| / n. -/
theorem holdings (u : V → ℝ) (h : Tree V → ℝ) (h1 : ∀ j, h (leaf j) = u j) :
    ∀ t : Tree V, (t.size : ℝ) * h t = t.tot u + t.wsum h := by
  intro t
  induction t with
  | leaf j => simp [size, tot, wsum, h1]
  | node n cs ih =>
    have hfb : ((node n cs).size : ℝ) * fallback h (node n cs)
        = ∑ i, ((cs i).size : ℝ) * h (cs i) := by
      simp only [fallback]
      rw [mul_sum]
      by_cases h0 : (node n cs).size = 0
      · have hz : ∀ i, (cs i).size = 0 := by
          intro i
          have : ∑ i, (cs i).size = 0 := h0
          exact (sum_eq_zero_iff.mp this) i (mem_univ i)
        simp [hz]
      · have : ((node n cs).size : ℝ) ≠ 0 := by exact_mod_cast h0
        refine sum_congr rfl fun i _ => ?_
        field_simp
    simp only [tot, wsum]
    rw [mul_sub, hfb, sum_congr rfl fun i _ => ih i, sum_add_distrib]
    ring

end Tree

/-! ### Proposition 8: the second stage as the sequential variant among seats -/

section Seats

open CoreDraw (avg surplusSum holdings_decomposition)

variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq G] [DecidableEq V]

/-- **Proposition 8 (1).** Let every participant hold a seat, let `h S` be the value of the
process when the seats in `S` are left, and let a single seat `j` be worth the result `hG (g j)`
of its group. Then the value at the start is the fallback of the second stage, the groups'
results mixed by their shares, plus the surpluses of the sets of seats of two or more over
their calls, each divided by the number of sets of its size. -/
theorem seats_decomposition [Nonempty V] (g : V → G) (hG : G → ℝ) (h : Finset V → ℝ)
    (h1 : ∀ j, h {j} = hG (g j)) :
    h univ = ∑ c, share g c * hG c + surplusSum h univ := by
  rw [holdings_decomposition (fun j => hG (g j)) h h1 univ univ_nonempty, avg_groups g]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [share_mul_avg]
  have : ∑ j ∈ members g c, hG (g j) = ((members g c).card : ℝ) * hG c := by
    rw [sum_congr rfl (fun j hj => by
      have : g j = c := by simpa [members] using hj
      rw [this]), sum_const, nsmul_eq_mul]
  rw [this]; unfold share; ring

end Seats

/-! ### Proposition 7: groups that settle before the wider agreement -/

section Settling

/-- What a participant holds at the fallback of the whole is the endowment plus the groups'
surpluses weighted by their shares (`holdings_two`). A group whose agreement gives a member a
surplus `s ≥ 0` raises what the member holds, whatever the rest is. -/
theorem settle_raises {e w s rest : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) :
    e + rest ≤ e + w * s + rest := by
  nlinarith [mul_nonneg hw hs]

/-- If no group's agreement harms anybody, all groups settling leaves everyone at least the
endowment. -/
theorem all_settle_no_harm {G : Type} [Fintype G] (w s : G → ℝ) (hw : ∀ g, 0 ≤ w g)
    (hs : ∀ g, 0 ≤ s g) (e : ℝ) : e ≤ e + ∑ g, w g * s g := by
  have := Finset.sum_nonneg (s := Finset.univ) fun g _ => mul_nonneg (hw g) (hs g)
  linarith

/-- The example: two groups of two, own ideal worth 1 and the others' 0, each group with a
compromise worth 4/5 to its members and −1/2 to the others. Holdings of a member when both
groups wait (R), when the own group alone settles (T), when the other alone settles (S) and
when both settle (P) form a prisoner's dilemma. -/
theorem settling_dilemma :
    let R : ℝ := 1 / 2 * (1 / 2) + 1 / 2 * 0
    let T : ℝ := 1 / 2 * (4 / 5) + 1 / 2 * 0
    let S : ℝ := 1 / 2 * (1 / 2) + 1 / 2 * (-1 / 2)
    let P : ℝ := 1 / 2 * (4 / 5) + 1 / 2 * (-1 / 2)
    S < P ∧ P < R ∧ R < T := by
  norm_num

end Settling

end ConsentLevels
