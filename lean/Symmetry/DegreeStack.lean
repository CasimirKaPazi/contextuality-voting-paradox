/-
  The stack of degrees for one voter: *The Global Form* (`notes/symmetry/global-form.md`, Section 8).

  A rule gives a lottery for every ranking of n alternatives. It is strategy-proof (`SP`) if the true ranking
  gives every top segment of the ranking at least the chance that any other ranking gives it. The rule "best
  of S" takes the voter's best alternative in S.

  * `stack_exists`, `stack_unique`: for every number of alternatives a strategy-proof lottery rule is a
    combination of the rules "best of S" with unique coefficients, which add up to 1 (`stack_sum`).
  * `mixture_iff`: it is a mixture of these rules exactly when no coefficient is negative.
  * `neutral_coeff`, `neutral_mixture_iff`: for a neutral rule, where the chance of an alternative depends on the
    number b of alternatives below it, v b, the coefficient of S is the difference of order |S| − 1 of v at 0,
    by Newton's formula, and the rule is a mixture exactly when these differences are not negative.
  * `kth_top`: for the rule "the k-th choice" (k from 0) the top coefficient is (−1)^k C(n − 1, k).

  The proof of `stack_exists`. The chance of x depends only on the set U of the alternatives from x downwards,
  since the segments above x and up to x are top segments of every ranking with this U. Möbius inversion over
  the sets below x gives coefficients c_x(S). If x and y lie next to each other, exchanging them changes no
  other chance, so what x gains is what y loses, and this makes c_x(S) = c_y(S) for x and y in S.

  Not here: that the coefficients are degrees on the faces of the permutohedron.
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace DegreeStack

/-! ### Inversion over subsets -/

section Moebius

variable {α : Type*} [DecidableEq α]

/-- The alternating sum over the subsets. -/
def mob (g : Finset α → ℝ) (S : Finset α) : ℝ := ∑ T ∈ S.powerset, (-1) ^ (S.card + T.card) * g T

lemma mob_insert (g : Finset α → ℝ) {a : α} {S : Finset α} (ha : a ∉ S) :
    mob g (insert a S) = mob (fun T => g (insert a T) - g T) S := by
  unfold mob
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have haT : a ∉ T := fun h => ha (mem_powerset.1 hT h)
  rw [card_insert_of_notMem ha, card_insert_of_notMem haT]
  ring

omit [DecidableEq α] in
lemma mob_sub (g h : Finset α → ℝ) (S : Finset α) :
    mob (fun T => g T - h T) S = mob g S - mob h S := by
  unfold mob
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun T _ => by ring

/-- **Inversion**: a function of sets is the sum of its alternating sums over the subsets. -/
theorem sum_mob (g : Finset α → ℝ) (U : Finset α) : ∑ S ∈ U.powerset, mob g S = g U := by
  induction U using Finset.induction_on generalizing g with
  | empty => simp [mob]
  | insert a V ha ih =>
    rw [sum_powerset_insert ha, ih]
    have : ∑ T ∈ V.powerset, mob g (insert a T) = g (insert a V) - g V := by
      rw [← ih fun T => g (insert a T), ← ih g, ← sum_sub_distrib]
      exact sum_congr rfl fun T hT => by
        rw [mob_insert g fun h => ha (mem_powerset.1 hT h), mob_sub]
    rw [this]; ring

end Moebius

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- The alternatives from x downwards in the ranking R; R x is the place of x. -/
def lower (R : A ≃ Fin n) (x : A) : Finset A := univ.filter fun y => R x ≤ R y

/-- x is the best alternative of S. -/
def Best (R : A ≃ Fin n) (S : Finset A) (x : A) : Prop := x ∈ S ∧ S ⊆ lower R x

instance (R : A ≃ Fin n) (S : Finset A) (x : A) : Decidable (Best R S x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The combination of the rules "best of S" with the coefficients c. -/
def comb (c : Finset A → ℝ) (R : A ≃ Fin n) (x : A) : ℝ := ∑ S, c S * if Best R S x then 1 else 0

/-- Strategy-proof: no ranking gives a top segment of the true one a larger chance. -/
def SP (L : (A ≃ Fin n) → A → ℝ) : Prop := ∀ (R R' : A ≃ Fin n) (k : ℕ),
  ∑ x ∈ univ.filter (fun x => (R x : ℕ) < k), L R' x ≤ ∑ x ∈ univ.filter (fun x => (R x : ℕ) < k), L R x

omit [DecidableEq A] in
lemma mem_lower {R : A ≃ Fin n} {x y : A} : y ∈ lower R x ↔ R x ≤ R y := by simp [lower]

/-- The combination as a sum over the sets below x. -/
lemma comb_eq (c : Finset A → ℝ) (R : A ≃ Fin n) (x : A) :
    comb c R x = ∑ T ∈ ((lower R x).erase x).powerset, c (insert x T) := by
  have hx : x ∈ lower R x := mem_lower.2 le_rfl
  have e : univ.filter (fun S => Best R S x) = ((lower R x).erase x).powerset.image (insert x) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨S.erase x, erase_subset_erase x h2, insert_erase h1⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨mem_insert_self x T, insert_subset hx (hT.trans (erase_subset _ _))⟩
  unfold comb
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, e, sum_image]
  intro T hT T' hT' h
  have h1 : x ∉ T := fun h => notMem_erase x _ (mem_powerset.1 hT h)
  have h2 : x ∉ T' := fun h => notMem_erase x _ (mem_powerset.1 hT' h)
  rw [← erase_insert h1, h, erase_insert h2]

/-! ### Rankings with given lower sets -/

omit [DecidableEq A] in
/-- A ranking that follows given levels. -/
lemma exists_levels (R₀ : A ≃ Fin n) (k : A → ℕ) :
    ∃ R : A ≃ Fin n, ∀ a b, k a < k b → R a < R b := by
  let key : A → ℕ ×ₗ Fin n := fun a => toLex (k a, R₀ a)
  have hkey : Function.Injective key := fun a b h => by
    have : (k a, R₀ a) = (k b, R₀ b) := toLex.injective h
    exact R₀.injective (Prod.ext_iff.1 this).2
  let _ : LinearOrder A := LinearOrder.lift' key hkey
  have hcard : Fintype.card A = n := by rw [Fintype.card_congr R₀, Fintype.card_fin]
  let e := Fintype.orderIsoFinOfCardEq A hcard
  refine ⟨e.symm.toEquiv, fun a b h => e.symm.lt_iff_lt.2 ?_⟩
  change key a < key b
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- A ranking with x, then y, then W at the bottom. -/
lemma exists_bottom (R₀ : A ≃ Fin n) {x y : A} {W : Finset A} (hxy : x ≠ y) (hx : x ∉ W) (hy : y ∉ W) :
    ∃ R : A ≃ Fin n, lower R x = insert x (insert y W) ∧ lower R y = insert y W := by
  obtain ⟨R, hR⟩ := exists_levels R₀ fun a => if a = x then 1 else if a = y then 2 else
    if a ∈ W then 3 else 0
  have kx : (if x = x then 1 else if x = y then 2 else if x ∈ W then 3 else 0) = 1 := by simp
  have ky : (if y = x then 1 else if y = y then 2 else if y ∈ W then 3 else 0) = 2 := by
    simp [hxy.symm]
  refine ⟨R, ?_, ?_⟩ <;> ext z <;> rw [mem_lower] <;> simp only [mem_insert]
  · constructor
    · intro h
      by_contra hn
      simp only [not_or] at hn
      exact absurd (hR z x (by simp [hn])) (not_lt.2 h)
    · rintro (rfl | rfl | hz)
      · exact le_rfl
      · exact (hR x z (by simp [hxy.symm])).le
      · have h1 : z ≠ x := fun e => hx (e ▸ hz)
        have h2 : z ≠ y := fun e => hy (e ▸ hz)
        exact (hR x z (by simp [h1, h2, hz])).le
  · constructor
    · intro h
      by_contra hn
      simp only [not_or] at hn
      refine absurd (hR z y ?_) (not_lt.2 h)
      by_cases hzx : z = x
      · simp [hzx, hxy.symm]
      · simp [hzx, hn, hxy.symm]
    · rintro (rfl | hz)
      · exact le_rfl
      · have h1 : z ≠ x := fun e => hx (e ▸ hz)
        have h2 : z ≠ y := fun e => hy (e ▸ hz)
        exact (hR y z (by simp [h1, h2, hz, hxy.symm])).le

/-- Any set that contains x is the lower set of x in some ranking. -/
lemma exists_lower (R₀ : A ≃ Fin n) {x : A} {U : Finset A} (hx : x ∈ U) :
    ∃ R : A ≃ Fin n, lower R x = U := by
  obtain ⟨R, hR⟩ := exists_levels R₀ fun a => if a = x then 1 else if a ∈ U then 2 else 0
  refine ⟨R, ?_⟩
  ext z
  rw [mem_lower]
  constructor
  · intro h
    by_contra hz
    have hzx : z ≠ x := fun e => hz (e ▸ hx)
    exact absurd (hR z x (by simp [hzx, hz])) (not_lt.2 h)
  · intro hz
    by_cases hzx : z = x
    · rw [hzx]
    · exact (hR x z (by simp [hzx, hz])).le

/-! ### Existence -/

section Exist

variable {L : (A ≃ Fin n) → A → ℝ}

/-- **The chance of x depends only on the alternatives below it.** -/
theorem depends (hL : SP L) {R R' : A ≃ Fin n} {x : A} (h : lower R x = lower R' x) :
    L R x = L R' x := by
  have up : ∀ P : A ≃ Fin n, univ.filter (fun y => (P y : ℕ) < P x) = (lower P x)ᶜ := fun P => by
    ext y; simp [lower]
  have up' : ∀ P : A ≃ Fin n, univ.filter (fun y => (P y : ℕ) < P x + 1) = insert x (lower P x)ᶜ :=
    fun P => by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_compl, mem_lower, not_le,
        Nat.lt_succ_iff]
      rw [← Fin.le_def, le_iff_lt_or_eq, P.injective.eq_iff, or_comm]
  have hx : ∀ P : A ≃ Fin n, x ∉ (lower P x)ᶜ := fun P => by simp [lower]
  have a1 := hL R R' (R x)
  have a2 := hL R' R (R' x)
  have b1 := hL R R' (R x + 1)
  have b2 := hL R' R (R' x + 1)
  rw [up] at a1 a2
  rw [up', sum_insert (hx _), sum_insert (hx _)] at b1 b2
  rw [← h] at a2 b2
  linarith

open Classical in
/-- The chance of x as a function of the set from x downwards. -/
noncomputable def chance (L : (A ≃ Fin n) → A → ℝ) (x : A) (U : Finset A) : ℝ :=
  if h : ∃ R : A ≃ Fin n, lower R x = U then L h.choose x else 0

lemma chance_eq (hL : SP L) (R : A ≃ Fin n) (x : A) : L R x = chance L x (lower R x) := by
  have h : ∃ R' : A ≃ Fin n, lower R' x = lower R x := ⟨R, rfl⟩
  unfold chance
  rw [dite_eq_left h]
  exact depends hL h.choose_spec.symm

/-- **One swap**: what x gains by passing y is what y loses. -/
lemma swap_flow (hL : SP L) (h1 : ∀ R, ∑ x, L R x = 1) (R₀ : A ≃ Fin n) {x y : A} {W : Finset A}
    (hxy : x ≠ y) (hx : x ∉ W) (hy : y ∉ W) :
    chance L x (insert x (insert y W)) - chance L x (insert x W) =
      chance L y (insert y (insert x W)) - chance L y (insert y W) := by
  obtain ⟨R, hRx, hRy⟩ := exists_bottom R₀ hxy hx hy
  let R' : A ≃ Fin n := (Equiv.swap x y).trans R
  have ha : ∀ a, R' a = R (Equiv.swap x y a) := fun _ => rfl
  have low : ∀ a b, b ∈ lower R' a ↔ Equiv.swap x y b ∈ lower R (Equiv.swap x y a) := fun a b => by
    rw [mem_lower, mem_lower, ha, ha]
  have sw : ∀ (T : Finset A) b, (Equiv.swap x y b ∈ insert x (insert y T) ↔
      b ∈ insert x (insert y T)) ∨ (x ∈ T ∨ y ∈ T) := fun T b => by
    by_cases hbx : b = x
    · left; subst hbx; simp
    by_cases hby : b = y
    · left; subst hby; simp
    · left; rw [Equiv.swap_apply_of_ne_of_ne hbx hby]
  have hR'y : lower R' y = insert y (insert x W) := by
    ext b
    rw [low, Equiv.swap_apply_right, hRx, insert_comm y x]
    exact (sw W b).resolve_right (by simp [hx, hy])
  have hR'x : lower R' x = insert x W := by
    ext b
    rw [low, Equiv.swap_apply_left, hRy]
    by_cases hbx : b = x
    · subst hbx; simp
    by_cases hby : b = y
    · subst hby; simp [hxy, hx, hy, hxy.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]; simp [hbx, hby]
  have others : ∀ z, z ≠ x → z ≠ y → L R' z = L R z := fun z hzx hzy => by
    refine depends hL ?_
    ext b
    rw [low, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    -- x and y lie on the same side of z
    have side : x ∈ lower R z ↔ y ∈ lower R z := by
      rw [mem_lower, mem_lower]
      have e1 : R x < R y := by
        refine lt_of_le_of_ne (mem_lower.1 (by rw [hRx]; simp)) (R.injective.ne hxy)
      refine ⟨fun h => h.trans e1.le, fun h => ?_⟩
      by_contra hn
      rw [not_le] at hn
      have hz : z ∈ lower R x := mem_lower.2 hn.le
      rw [hRx] at hz
      simp only [mem_insert, hzx, hzy, false_or] at hz
      have hz' : z ∈ lower R y := by rw [hRy]; exact mem_insert_of_mem hz
      exact hzy (R.injective (le_antisymm h (mem_lower.1 hz')))
    by_cases hbx : b = x
    · subst hbx; rw [Equiv.swap_apply_left]; exact side.symm
    by_cases hby : b = y
    · subst hby; rw [Equiv.swap_apply_right]; exact side
    · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]
  have hs := (h1 R).trans (h1 R').symm
  have hy' : y ∈ (univ : Finset A).erase x := mem_erase.2 ⟨hxy.symm, mem_univ y⟩
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ hy', ← add_sum_erase _ _ (mem_univ x),
    ← add_sum_erase _ (L R') hy', sum_congr rfl fun z hz => (others z
      (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz))] at hs
  rw [chance_eq hL R x, chance_eq hL R y, chance_eq hL R' x, chance_eq hL R' y, hRx, hRy, hR'x,
    hR'y] at hs
  linarith

/-- The coefficient of S, seen from x. -/
noncomputable def coeff (L : (A ≃ Fin n) → A → ℝ) (x : A) (S : Finset A) : ℝ :=
  mob (fun T => chance L x (insert x T)) (S.erase x)

lemma coeff_same (hL : SP L) (h1 : ∀ R, ∑ x, L R x = 1) (R₀ : A ≃ Fin n) {x y : A} {S : Finset A}
    (hx : x ∈ S) (hy : y ∈ S) : coeff L x S = coeff L y S := by
  by_cases hxy : x = y
  · rw [hxy]
  have ex : S.erase x = insert y ((S.erase x).erase y) :=
    (insert_erase (mem_erase.2 ⟨Ne.symm hxy, hy⟩)).symm
  have ey : S.erase y = insert x ((S.erase x).erase y) := by
    rw [erase_right_comm]; exact (insert_erase (mem_erase.2 ⟨hxy, hx⟩)).symm
  unfold coeff
  rw [ex, ey, mob_insert _ (notMem_erase y _), mob_insert _ (by simp)]
  unfold mob
  refine sum_congr rfl fun T hT => ?_
  have hxT : x ∉ T := fun h => by have := mem_powerset.1 hT h; simp at this
  have hyT : y ∉ T := fun h => by have := mem_powerset.1 hT h; simp at this
  dsimp only
  rw [swap_flow hL h1 R₀ hxy hxT hyT]

/-- **Every strategy-proof lottery rule of one voter is a combination of the rules "best of S".** -/
theorem stack_exists (hL : SP L) (h1 : ∀ R, ∑ x, L R x = 1) (R₀ : A ≃ Fin n) :
    ∃ c : Finset A → ℝ, c ∅ = 0 ∧ ∀ R x, L R x = comb c R x := by
  classical
  let c : Finset A → ℝ := fun S => if h : S.Nonempty then coeff L h.choose S else 0
  have hc : ∀ (S : Finset A) x, x ∈ S → c S = coeff L x S := fun S x hx => by
    have h : S.Nonempty := ⟨x, hx⟩
    change (if h : S.Nonempty then coeff L h.choose S else 0) = _
    rw [dite_eq_left h]
    exact coeff_same hL h1 R₀ h.choose_spec hx
  refine ⟨c, by simp [c], fun R x => ?_⟩
  rw [comb_eq, chance_eq hL]
  have hx : x ∈ lower R x := mem_lower.2 le_rfl
  have h := sum_mob (fun T => chance L x (insert x T)) ((lower R x).erase x)
  rw [insert_erase hx] at h
  rw [← h]
  refine sum_congr rfl fun T hT => ?_
  have hxT : x ∉ T := fun h => notMem_erase x _ (mem_powerset.1 hT h)
  rw [hc _ x (mem_insert_self x T), coeff, erase_insert hxT]

end Exist

/-! ### Uniqueness, and mixtures -/

/-- **The coefficients are unique.** -/
theorem stack_unique (R₀ : A ≃ Fin n) {c c' : Finset A → ℝ} (h0 : c ∅ = c' ∅)
    (h : ∀ (R : A ≃ Fin n) x, comb c R x = comb c' R x) : c = c' := by
  funext S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact h0
    obtain ⟨R, hR⟩ := exists_lower R₀ hx
    have h1 := h R x
    rw [comb_eq, comb_eq, hR] at h1
    have hm : S.erase x ∈ (S.erase x).powerset := mem_powerset.2 Subset.rfl
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (fun T => c' (insert x T)) hm, insert_erase hx,
      sum_congr rfl fun T hT => ih (insert x T) ?_] at h1
    · linarith
    · obtain ⟨hne, hT'⟩ := mem_erase.1 hT
      have hT'' := mem_powerset.1 hT'
      refine Finset.ssubset_iff_subset_ne.2 ⟨insert_subset hx (hT''.trans (erase_subset _ _)), fun e => hne ?_⟩
      rw [← e, erase_insert fun h => notMem_erase x _ (hT'' h)]

lemma sum_best (R : A ≃ Fin n) {S : Finset A} (hS : S.Nonempty) :
    ∑ x, (if Best R S x then (1 : ℝ) else 0) = 1 := by
  obtain ⟨x, hx, hmin⟩ := exists_min_image S R hS
  have hb : Best R S x := ⟨hx, fun y hy => mem_lower.2 (hmin y hy)⟩
  rw [sum_eq_single x (fun y _ hy => ite_eq_right fun h => hy (R.injective (le_antisymm
    (mem_lower.1 (h.2 hx)) (hmin y h.1)))) (fun h => absurd (mem_univ x) h), ite_eq_left hb]

/-- The coefficients add up to the sum of the chances. -/
theorem stack_sum (R : A ≃ Fin n) {c : Finset A → ℝ} (h0 : c ∅ = 0) : ∑ x, comb c R x = ∑ S, c S := by
  unfold comb
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [h0, zero_mul]
  · rw [sum_best R hS, mul_one]

/-- **Mixtures**: a combination is a mixture of the rules "best of S" exactly when no coefficient is negative. -/
theorem mixture_iff (R₀ : A ≃ Fin n) {c : Finset A → ℝ} (h0 : c ∅ = 0) (h1 : ∑ S, c S = 1) :
    (∃ q : Finset A → ℝ, q ∅ = 0 ∧ (∀ S, 0 ≤ q S) ∧ ∑ S, q S = 1 ∧
      ∀ (R : A ≃ Fin n) x, comb c R x = comb q R x) ↔ ∀ S, 0 ≤ c S := by
  constructor
  · rintro ⟨q, q0, hq, -, h⟩ S
    rw [stack_unique R₀ (h0.trans q0.symm) h]; exact hq S
  · exact fun h => ⟨c, h0, h, h1, fun _ _ => rfl⟩

/-! ### Neutral rules -/

/-- The coefficients of the neutral rule with chance v b for an alternative that has b others below it: the
differences of v at 0. -/
noncomputable def diffs (v : ℕ → ℝ) (S : Finset A) : ℝ :=
  if S = ∅ then 0 else (fwdDiff 1)^[S.card - 1] v 0

/-- **The stack of a neutral rule is the table of differences** (Newton's formula). -/
theorem neutral_coeff (v : ℕ → ℝ) (R : A ≃ Fin n) (x : A) :
    v ((lower R x).card - 1) = comb (diffs v) R x := by
  have hx : x ∈ lower R x := mem_lower.2 le_rfl
  rw [comb_eq]
  have e : ∀ T ∈ ((lower R x).erase x).powerset,
      diffs v (insert x T) = (fwdDiff 1)^[T.card] v 0 := fun T hT => by
    have hxT : x ∉ T := fun h => notMem_erase x _ (mem_powerset.1 hT h)
    unfold diffs
    rw [ite_eq_right (insert_ne_empty x T), card_insert_of_notMem hxT, Nat.add_sub_cancel]
  rw [sum_congr rfl e, sum_powerset_apply_card (fun k => (fwdDiff 1)^[k] v 0), card_erase_of_mem hx]
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) v ((lower R x).card - 1) 0
  simpa using h

/-- **A neutral rule is a mixture of the rules "best of S" exactly when the differences at the bottom end are not
negative.** The chances add up to 1. -/
theorem neutral_mixture_iff (R₀ : A ≃ Fin n) (hn : 0 < n) (v : ℕ → ℝ)
    (h1 : ∑ x, v ((lower R₀ x).card - 1) = 1) :
    (∃ q : Finset A → ℝ, q ∅ = 0 ∧ (∀ S, 0 ≤ q S) ∧ ∑ S, q S = 1 ∧
      ∀ (R : A ≃ Fin n) x, v ((lower R x).card - 1) = comb q R x) ↔
      ∀ j < n, 0 ≤ (fwdDiff 1)^[j] v 0 := by
  have h0 : diffs v (∅ : Finset A) = 0 := by simp [diffs]
  have hs : ∑ S : Finset A, diffs v S = 1 := by
    rw [← stack_sum R₀ h0, ← h1]
    exact sum_congr rfl fun x _ => (neutral_coeff v R₀ x).symm
  have hcard : Fintype.card A = n := by rw [Fintype.card_congr R₀, Fintype.card_fin]
  simp only [neutral_coeff v]
  rw [mixture_iff R₀ h0 hs]
  constructor
  · intro h j hj
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset A)) (n := j + 1)
      (by rw [card_univ, hcard]; omega)
    have h2 := h S
    have hne : S ≠ ∅ := fun e => by rw [e, card_empty] at hS; omega
    rwa [diffs, ite_eq_right hne, hS, Nat.add_sub_cancel] at h2
  · intro h S
    unfold diffs
    split_ifs with hS
    · exact le_rfl
    · have : S.card ≤ n := by rw [← hcard]; exact card_le_univ S
      exact h _ (by omega)

/-- **The top degree of a positional rule**: for the rule "the k-th choice", counted from 0, with n = N + 1
alternatives, where N − k alternatives are below the choice, it is (−1)^k C(N, k). -/
theorem kth_top (N k : ℕ) (hk : k ≤ N) :
    (fwdDiff 1)^[N] (fun b : ℕ => if b = N - k then (1 : ℝ) else 0) 0 = (-1) ^ k * N.choose k := by
  rw [fwdDiff_iter_eq_sum_shift, sum_eq_single (N - k)]
  · simp [Nat.sub_sub_self hk, Nat.choose_symm hk]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

end DegreeStack
