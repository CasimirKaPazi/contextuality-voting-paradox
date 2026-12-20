/-
  Rules that give lotteries, across electorates and agendas: *Electorates and Agendas*
  (`notes/consistency/two-directions.md`, Section 4a), Propositions 6 and 7 with the lotteries themselves.

  * `two_voters`: Proposition 6. For two voters and three or more alternatives let the lottery lie between the
    first alternatives of the two on every agenda, and come at every profile from one lottery over rankings.
    Then one number is the chance of the first voter's alternative at every profile on every agenda.
    `two_voters_conv`: every number between 0 and 1 occurs.
  * `between_iff`: Proposition 7. If a voter is drawn at every electorate, the lottery of a union lies between
    those of its parts exactly when the chances inside a part are in proportion to those in the whole.
    `drawn_agendas`: the condition on agendas holds for every such rule. `anonymous`: the only anonymous
    such rule draws every voter with the same chance.
  * `ceva_iff`: three voters with three different first alternatives. A lottery that lies between each voter
    and the other two exists exactly when the product of the three ratios is 1, and then the chances in the
    pairs come from it as one weight for each voter (`ceva_weights`).
-/
module

public import Mathlib
public import Consistency.TwoDirectionsLotteries

@[expose] public section

open Finset

namespace WeightsAcrossElectorates

/-! ### Two voters (Proposition 6) -/

section Two

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- x is the first alternative of the ranking R in the agenda B; R x is the place of x. -/
def First (R : A ≃ Fin (m + 3)) (B : Finset A) (x : A) : Prop := x ∈ B ∧ ∀ y ∈ B, R x ≤ R y

/-- Two rankings agree on an agenda. -/
def Agree (R R' : A ≃ Fin (m + 3)) (B : Finset A) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (R x < R y ↔ R' x < R' y)

/-- The sure alternative x. -/
def sure (x a : A) : ℝ := if a = x then 1 else 0

open Classical in
/-- The rule of two voters depends on the rankings of the agenda, lies between the first alternatives of the
two, and comes at every profile from one lottery over rankings. -/
structure Both (f : (A ≃ Fin (m + 3)) → (A ≃ Fin (m + 3)) → Finset A → A → ℝ) : Prop where
  agenda : ∀ P P' Q Q' B, Agree P P' B → Agree Q Q' B → f P Q B = f P' Q' B
  between : ∀ P Q B x y, First P B x → First Q B y →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ a, f P Q B a = t * sure x a + (1 - t) * sure y a
  rankings : ∀ P Q, ∃ μ : (A ≃ Fin (m + 3)) → ℝ, (∀ R, 0 ≤ μ R) ∧ ∑ R, μ R = 1 ∧
    ∀ B : Finset A, B.Nonempty → ∀ x, f P Q B x = ∑ R, μ R * if First R B x then 1 else 0

omit [Fintype A] [DecidableEq A] in
lemma move (R : A ≃ Fin (m + 3)) (y : A) (k : Fin (m + 3)) :
    ∃ R' : A ≃ Fin (m + 3), R' y = k ∧ ∀ a, a ≠ y → R a ≠ k → R' a = R a :=
  ⟨R.trans (Equiv.swap (R y) k), by simp, fun a ha hk => by
    simp [Equiv.swap_apply_of_ne_of_ne (R.injective.ne ha) hk]⟩

omit [Fintype A] [DecidableEq A] in
/-- A ranking with three given alternatives in a given order. -/
lemma exists_rank (R₀ : A ≃ Fin (m + 3)) {x y z : A} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ R : A ≃ Fin (m + 3), R x < R y ∧ R y < R z := by
  have h01 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := by simp
  have h02 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩ := by simp
  obtain ⟨R1, h1, -⟩ := move R₀ x ⟨0, by omega⟩
  obtain ⟨R2, h2, k2⟩ := move R1 y ⟨1, by omega⟩
  obtain ⟨R3, h3, k3⟩ := move R2 z ⟨2, by omega⟩
  have e2 : R2 x = ⟨0, by omega⟩ := by rw [k2 x hxy (by rw [h1]; exact h01), h1]
  have e3 : R3 x = ⟨0, by omega⟩ := by rw [k3 x hxz (by rw [e2]; exact h02), e2]
  have e4 : R3 y = ⟨1, by omega⟩ := by rw [k3 y hyz (by rw [h2]; exact h12), h2]
  exact ⟨R3, by rw [e3, e4, Fin.lt_def]; norm_num, by rw [e4, h3, Fin.lt_def]; norm_num⟩

omit [Fintype A] in
lemma first_pair (R : A ≃ Fin (m + 3)) (x y : A) : First R {x, y} x ↔ R x ≤ R y := by
  simp [First]

omit [Fintype A] in
lemma agree_pair {R R' : A ≃ Fin (m + 3)} {x y : A} (h : R x < R y) (h' : R' x < R' y) :
    Agree R R' {x, y} := by
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_true h h'
  · exact iff_of_false h.not_gt h'.not_gt
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)

variable {f : (A ≃ Fin (m + 3)) → (A ≃ Fin (m + 3)) → Finset A → A → ℝ}

/-- The two voters exchanged. -/
lemma Both.swap (hf : Both f) : Both fun P Q => f Q P where
  agenda P P' Q Q' B h h' := hf.agenda Q Q' P P' B h' h
  between P Q B x y hx hy := by
    obtain ⟨t, h0, h1, h⟩ := hf.between Q P B y x hy hx
    exact ⟨1 - t, by linarith, by linarith, fun a => by rw [h a]; ring⟩
  rankings P Q := hf.rankings Q P

/-- On a pair on which the voters differ, the two chances add up to 1. -/
lemma Both.pair (hf : Both f) {P Q : A ≃ Fin (m + 3)} {x y : A} (hP : P x < P y) (hQ : Q y < Q x) :
    0 ≤ f P Q {x, y} x ∧ f P Q {x, y} x ≤ 1 ∧ f P Q {x, y} y = 1 - f P Q {x, y} x := by
  have hne : x ≠ y := fun h => by rw [h] at hP; exact lt_irrefl _ hP
  obtain ⟨t, h0, h1, h⟩ := hf.between P Q {x, y} x y ((first_pair P x y).2 hP.le)
    (by rw [pair_comm]; exact (first_pair Q y x).2 hQ.le)
  have ex : f P Q {x, y} x = t := by rw [h]; simp [sure, hne]
  have ey : f P Q {x, y} y = 1 - t := by rw [h]; simp [sure, hne.symm]
  rw [ex, ey]
  exact ⟨h0, h1, rfl⟩

/-- **The step of Proposition 6**: the chance of x against y is at most that of x against z. -/
lemma Both.step (hf : Both f) {P Q P' Q' : A ≃ Fin (m + 3)} {x y z : A} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hP : P x < P y) (hQ : Q y < Q x) (hP' : P' x < P' z) (hQ' : Q' z < Q' x) :
    f P Q {x, y} x ≤ f P' Q' {x, z} x := by
  classical
  obtain ⟨R, hR1, hR2⟩ := exists_rank P hxy hxz hyz
  obtain ⟨T, hT1, hT2⟩ := exists_rank P hyz hxy.symm hxz.symm
  have agree_sym : ∀ {R R' : A ≃ Fin (m + 3)} {u v : A}, R v < R u → R' v < R' u →
      Agree R R' {u, v} := fun h h' => by rw [pair_comm]; exact agree_pair h h'
  rw [hf.agenda P R Q T _ (agree_pair hP hR1) (agree_sym hQ (hT1.trans hT2)),
    hf.agenda P' R Q' T _ (agree_pair hP' (hR1.trans hR2)) (agree_sym hQ' hT2)]
  obtain ⟨μ, h0, -, hμ⟩ := hf.rankings R T
  -- both voters have y over z, so every ranking with positive weight has
  have hz : f R T {y, z} z = 0 := by
    obtain ⟨t, -, -, h⟩ := hf.between R T {y, z} y y ((first_pair R y z).2 hR2.le)
      ((first_pair T y z).2 hT1.le)
    rw [h]; simp [sure, hyz.symm]
  rw [hμ _ ⟨y, by simp⟩] at hz
  have hz' := (sum_eq_zero_iff_of_nonneg fun S _ =>
    mul_nonneg (h0 S) (by split_ifs <;> norm_num)).1 hz
  rw [hμ _ ⟨x, by simp⟩, hμ _ ⟨x, by simp⟩]
  refine sum_le_sum fun S _ => ?_
  by_cases hS : S y ≤ S z
  · refine mul_le_mul_of_nonneg_left ?_ (h0 S)
    by_cases h : S x ≤ S y
    · rw [ite_eq_left ((first_pair S x y).2 h), ite_eq_left ((first_pair S x z).2 (h.trans hS))]
    · rw [ite_eq_right (fun h' => h ((first_pair S x y).1 h'))]
      split_ifs <;> norm_num
  · have h1 := hz' S (mem_univ S)
    rw [ite_eq_left (by rw [pair_comm]; exact (first_pair S z y).2 (not_le.1 hS).le), mul_one] at h1
    rw [h1, zero_mul, zero_mul]

/-- **Proposition 6.** One number is the chance of the first voter's alternative, at every profile and on every
agenda. -/
theorem two_voters (hf : Both f) (R₀ : A ≃ Fin (m + 3)) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ P Q B x y, First P B x → First Q B y →
      ∀ a, f P Q B a = l * sure x a + (1 - l) * sure y a := by
  classical
  have third : ∀ x y : A, ∃ z, z ≠ x ∧ z ≠ y := fun x y => by
    have hc : ({x, y} : Finset A).card < (univ : Finset A).card := by
      rw [card_univ, Fintype.card_congr R₀, Fintype.card_fin]
      exact (card_le_two).trans_lt (by omega)
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card hc
    simp only [mem_insert, mem_singleton, not_or] at hz
    exact ⟨z, hz⟩
  have above : ∀ x y : A, x ≠ y → ∃ R : A ≃ Fin (m + 3), R x < R y := fun x y h => by
    obtain ⟨z, hzx, hzy⟩ := third x y
    obtain ⟨R, h1, -⟩ := exists_rank R₀ h hzx.symm hzy.symm
    exact ⟨R, h1⟩
  -- the same voter's alternative, another opponent
  have row : ∀ {g : (A ≃ Fin (m + 3)) → (A ≃ Fin (m + 3)) → Finset A → A → ℝ}, Both g →
      ∀ {P Q P' Q' : A ≃ Fin (m + 3)} {x y z : A}, P x < P y → Q y < Q x → P' x < P' z →
      Q' z < Q' x → g P Q {x, y} x = g P' Q' {x, z} x := by
    intro g hg P Q P' Q' x y z h1 h2 h3 h4
    have hxy : x ≠ y := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    have hxz : x ≠ z := fun h => by rw [h] at h3; exact lt_irrefl _ h3
    by_cases hyz : y = z
    · subst hyz
      rw [hg.agenda P P' Q Q' _ (agree_pair h1 h3) (by rw [pair_comm]; exact agree_pair h2 h4)]
    · exact le_antisymm (hg.step hxy hxz hyz h1 h2 h3 h4)
        (hg.step hxz hxy (Ne.symm hyz) h3 h4 h1 h2)
  have col : ∀ {P Q P' Q' : A ≃ Fin (m + 3)} {x y z : A}, P x < P y → Q y < Q x → P' z < P' y →
      Q' y < Q' z → f P Q {x, y} x = f P' Q' {z, y} z := by
    intro P Q P' Q' x y z h1 h2 h3 h4
    have h := row hf.swap (P := Q) (Q := P) (P' := Q') (Q' := P') h2 h1 h4 h3
    rw [pair_comm y x, pair_comm y z, (hf.pair h1 h2).2.2, (hf.pair h3 h4).2.2] at h
    linarith
  obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀ : A, x₀ ≠ y₀ := by
    obtain ⟨z, hz, -⟩ := third (R₀.symm 0) (R₀.symm 0)
    exact ⟨_, _, hz⟩
  obtain ⟨P₀, hP₀⟩ := above x₀ y₀ hxy₀
  obtain ⟨Q₀, hQ₀⟩ := above y₀ x₀ hxy₀.symm
  have all : ∀ {P Q : A ≃ Fin (m + 3)} {x y : A}, P x < P y → Q y < Q x →
      f P Q {x, y} x = f P₀ Q₀ {x₀, y₀} x₀ := by
    intro P Q x y h1 h2
    obtain ⟨z, hzx, hz0⟩ := third x x₀
    obtain ⟨P1, hP1⟩ := above x z hzx.symm
    obtain ⟨Q1, hQ1⟩ := above z x hzx
    obtain ⟨P2, hP2⟩ := above x₀ z hz0.symm
    obtain ⟨Q2, hQ2⟩ := above z x₀ hz0
    rw [row hf h1 h2 hP1 hQ1, col hP1 hQ1 hP2 hQ2, row hf hP2 hQ2 hP₀ hQ₀]
  obtain ⟨l0, l1, -⟩ := hf.pair hP₀ hQ₀
  refine ⟨_, l0, l1, fun P Q B x y hx hy a => ?_⟩
  obtain ⟨t, -, -, ht⟩ := hf.between P Q B x y hx hy
  by_cases hxy : x = y
  · subst hxy; rw [ht]; ring
  have h1 : P x < P y := lt_of_le_of_ne (hx.2 y hy.1) (P.injective.ne hxy)
  have h2 : Q y < Q x := lt_of_le_of_ne (hy.2 x hx.1) (Q.injective.ne (Ne.symm hxy))
  obtain ⟨μ, h0, -, hμ⟩ := hf.rankings P Q
  -- a chance does not rise when the agenda grows
  have mono : ∀ u, u ∈ ({x, y} : Finset A) → f P Q B u ≤ f P Q {x, y} u := fun u hu => by
    rw [hμ _ ⟨x, hx.1⟩, hμ _ ⟨x, by simp⟩]
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (h0 S)
    by_cases h : First S B u
    · have h' : First S {x, y} u := ⟨hu, fun v hv => h.2 v (by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        exacts [hx.1, hy.1])⟩
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have m1 := mono x (by simp)
  have m2 := mono y (by simp)
  rw [(hf.pair h1 h2).2.2, all h1 h2, ht] at m2
  rw [all h1 h2, ht] at m1
  simp only [sure, ite_true, ite_eq_right hxy, ite_eq_right (Ne.symm hxy)] at m1 m2
  have : t = f P₀ Q₀ {x₀, y₀} x₀ := by linarith
  rw [ht, this]

omit [Fintype A] [DecidableEq A] in
lemma first_unique {R : A ≃ Fin (m + 3)} {B : Finset A} {x y : A} (hx : First R B x)
    (hy : First R B y) : x = y :=
  R.injective (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

omit [Fintype A] [DecidableEq A] in
lemma agree_first {R R' : A ≃ Fin (m + 3)} {B : Finset A} (h : Agree R R' B) (x : A) :
    First R B x ↔ First R' B x := by
  refine and_congr_right fun hx => forall₂_congr fun y hy => ?_
  rw [← not_lt, ← not_lt, h y hy x hx]

open Classical in
/-- **Every number occurs**: drawing the first voter with chance l satisfies both conditions. -/
theorem two_voters_conv {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    Both fun (P Q : A ≃ Fin (m + 3)) B a =>
      l * (if First P B a then 1 else 0) + (1 - l) * (if First Q B a then 1 else 0) where
  agenda P P' Q Q' B h h' := by
    funext a
    simp only [agree_first h a, agree_first h' a]
  between P Q B x y hx hy := by
    have e : ∀ {R : A ≃ Fin (m + 3)} {u : A}, First R B u → ∀ a,
        (if First R B a then (1 : ℝ) else 0) = sure u a := fun hu a => by
      unfold sure
      exact if_congr ⟨fun h => first_unique h hu, fun h => h ▸ hu⟩ rfl rfl
    exact ⟨l, h0, h1, fun a => by simp only [e hx, e hy]⟩
  rankings P Q := by
    refine ⟨fun R => l * (if R = P then 1 else 0) + (1 - l) * (if R = Q then 1 else 0),
      fun R => ?_, ?_, fun B _ x => ?_⟩
    · have : 0 ≤ 1 - l := by linarith
      have b : ∀ c : Prop, ∀ [Decidable c], (0 : ℝ) ≤ if c then 1 else 0 := fun c _ => by
        split_ifs <;> norm_num
      exact add_nonneg (mul_nonneg h0 (b _)) (mul_nonneg this (b _))
    · simp [sum_add_distrib]
    · simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, ite_true]

end Two

/-! ### A voter is drawn at every electorate (Proposition 7) -/

section Drawn

variable {V : Type*} [DecidableEq V] {A : Type*} [DecidableEq A]

/-- The lottery at the electorate N when a voter is drawn with the chances w N; top i is the first alternative
of i. -/
def drawn (w : Finset V → V → ℝ) (N : Finset V) (top : V → A) (a : A) : ℝ :=
  ∑ i ∈ N, w N i * if top i = a then 1 else 0

/-- The lottery of a union lies between those of its parts. -/
def Between (A : Type*) [DecidableEq A] (w : Finset V → V → ℝ) : Prop :=
  ∀ N₁ N₂ : Finset V, N₁.Nonempty → N₂.Nonempty → Disjoint N₁ N₂ → ∀ top : V → A,
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ a, drawn w (N₁ ∪ N₂) top a = t * drawn w N₁ top a + (1 - t) * drawn w N₂ top a

/-- **Proposition 7.** -/
theorem between_iff {w : Finset V → V → ℝ} (h0 : ∀ N, ∀ i ∈ N, 0 ≤ w N i)
    (h1 : ∀ N : Finset V, N.Nonempty → ∑ i ∈ N, w N i = 1) {x y z : A} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : Between A w ↔ TwoDirectionsLotteries.Proportional w := by
  constructor
  · intro h N N₁ hsub i hi
    rcases (N \ N₁).eq_empty_or_nonempty with he | hne
    · have : N₁ = N := hsub.antisymm (sdiff_eq_empty_iff_subset.1 he)
      subst this
      rw [h1 _ ⟨i, hi⟩, one_mul]
    let top : V → A := fun j => if j = i then x else if j ∈ N₁ then y else z
    obtain ⟨t, -, -, ht⟩ := h N₁ (N \ N₁) ⟨i, hi⟩ hne disjoint_sdiff top
    rw [union_sdiff_of_subset hsub] at ht
    have ti : top i = x := by simp [top]
    have tx : ∀ j, j ≠ i → top j ≠ x := fun j hj => by
      dsimp only [top]; rw [ite_eq_right hj]; split_ifs; exacts [hxy.symm, hxz.symm]
    have tz : ∀ j, top j = z ↔ j ∉ N₁ := fun j => by
      dsimp only [top]
      by_cases hj : j = i
      · subst hj; simp [hi, hxz]
      · rw [ite_eq_right hj]; by_cases hj' : j ∈ N₁ <;> simp [hj', hyz]
    -- the chance of x
    have ex : ∀ M : Finset V, i ∈ M → drawn w M top x = w M i := fun M hM => by
      unfold drawn
      rw [sum_eq_single i (fun j _ hj => by rw [ite_eq_right (tx j hj), mul_zero])
        (fun h => absurd hM h), ite_eq_left ti, mul_one]
    have ex2 : drawn w (N \ N₁) top x = 0 := sum_eq_zero fun j hj => by
      rw [ite_eq_right (tx j fun h => (mem_sdiff.1 hj).2 (h ▸ hi)), mul_zero]
    -- the chance of z
    have ez1 : drawn w N₁ top z = 0 := sum_eq_zero fun j hj => by
      rw [ite_eq_right (fun h => (tz j).1 h hj), mul_zero]
    have ez2 : drawn w (N \ N₁) top z = 1 := by
      rw [← h1 _ hne]
      exact sum_congr rfl fun j hj => by rw [ite_eq_left ((tz j).2 (mem_sdiff.1 hj).2), mul_one]
    have ez : drawn w N top z = ∑ j ∈ N \ N₁, w N j := by
      unfold drawn
      rw [← sum_sdiff hsub, sum_eq_zero (s := N₁) fun j hj => by
        rw [ite_eq_right (fun h => (tz j).1 h hj), mul_zero], add_zero]
      exact sum_congr rfl fun j hj => by rw [ite_eq_left ((tz j).2 (mem_sdiff.1 hj).2), mul_one]
    have hx := ht x
    have hz := ht z
    rw [ex N (hsub hi), ex N₁ hi, ex2, mul_zero, add_zero] at hx
    rw [ez, ez1, ez2, mul_zero, zero_add, mul_one] at hz
    have hs := sum_sdiff hsub (f := w N)
    rw [h1 N ⟨i, hsub hi⟩] at hs
    rw [hx, show t = ∑ j ∈ N₁, w N j by linarith]
  · intro h N₁ N₂ hn1 hn2 hd top
    have hs : ∑ j ∈ N₁, w (N₁ ∪ N₂) j + ∑ j ∈ N₂, w (N₁ ∪ N₂) j = 1 := by
      rw [← sum_union hd, h1 _ (hn1.mono subset_union_left)]
    have p1 : 0 ≤ ∑ j ∈ N₁, w (N₁ ∪ N₂) j :=
      sum_nonneg fun j hj => h0 _ j (mem_union_left _ hj)
    have p2 : 0 ≤ ∑ j ∈ N₂, w (N₁ ∪ N₂) j :=
      sum_nonneg fun j hj => h0 _ j (mem_union_right _ hj)
    refine ⟨_, p1, by linarith, fun a => ?_⟩
    rw [show 1 - ∑ j ∈ N₁, w (N₁ ∪ N₂) j = ∑ j ∈ N₂, w (N₁ ∪ N₂) j by linarith]
    unfold drawn
    rw [sum_union hd, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [h _ N₁ subset_union_left j hj, mul_assoc]
    · exact sum_congr rfl fun j hj => by rw [h _ N₂ subset_union_right j hj, mul_assoc]

omit [DecidableEq V] in
open Classical in
/-- **The condition on agendas**: the chances of the voters, carried to their rankings, are one lottery over
rankings that gives the lottery on every agenda. -/
theorem drawn_agendas [Fintype A] {m : ℕ} (N : Finset V) (w : V → ℝ) (h0 : ∀ i ∈ N, 0 ≤ w i)
    (h1 : ∑ i ∈ N, w i = 1) (P : V → A ≃ Fin (m + 3)) :
    ∃ μ : (A ≃ Fin (m + 3)) → ℝ, (∀ R, 0 ≤ μ R) ∧ ∑ R, μ R = 1 ∧ ∀ (B : Finset A) (x : A),
      ∑ i ∈ N, w i * (if First (P i) B x then 1 else 0) =
        ∑ R, μ R * if First R B x then 1 else 0 := by
  refine ⟨fun R => ∑ i ∈ N, if P i = R then w i else 0, fun R => sum_nonneg fun i hi => ?_, ?_,
    fun B x => ?_⟩
  · split_ifs; exacts [h0 i hi, le_rfl]
  · rw [sum_comm, ← h1]; exact sum_congr rfl fun i _ => by simp
  · simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (P i) (fun R _ hR => by rw [ite_eq_right (Ne.symm hR), zero_mul])
      (fun h => absurd (mem_univ _) h), ite_eq_left rfl]

/-- **The corollary**: if exchanging two voters never changes the lottery, every voter is drawn with the same
chance. -/
theorem anonymous {w : Finset V → V → ℝ} (h1 : ∀ N : Finset V, N.Nonempty → ∑ i ∈ N, w N i = 1)
    {x y : A} (hxy : x ≠ y)
    (han : ∀ N, ∀ i ∈ N, ∀ j ∈ N, ∀ top : V → A,
      drawn w N (top ∘ Equiv.swap i j) = drawn w N top) (N : Finset V) {i : V} (hi : i ∈ N) :
    w N i = 1 / N.card := by
  have same : ∀ j ∈ N, w N j = w N i := fun j hj => by
    have h := congrFun (han N i hi j hj fun k => if k = i then x else y) x
    have e : ∀ k, ((if Equiv.swap i j k = i then x else y) = x) ↔ k = j := fun k => by
      have h2 : Equiv.swap i j k = i ↔ k = j := by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      by_cases hk : k = j
      · simp [hk]
      · simp [h2, hk, hxy.symm]
    have e' : ∀ k, ((if k = i then x else y) = x) ↔ k = i := fun k => by
      by_cases hk : k = i <;> simp [hk, hxy.symm]
    simpa [drawn, e, e', hi, hj] using h
  have hs := h1 N ⟨i, hi⟩
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at hs
  have hc : (N.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨i, hi⟩).ne'
  rw [eq_div_iff hc, mul_comm]; exact hs

end Drawn

/-! ### Three voters with three first alternatives -/

/-- The lottery p on the first alternatives of voters 0, 1, 2 lies between each voter's alternative and the
lottery of the other two, where 0 has the chance l against 1, 1 the chance m against 2 and 2 the chance n
against 0. -/
def OnLines (l m n : ℝ) (p : Fin 3 → ℝ) : Prop :=
  (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p = ![(1 - t) * l, (1 - t) * (1 - l), t]) ∧
  (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p = ![t, (1 - t) * m, (1 - t) * (1 - m)]) ∧
  (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p = ![(1 - t) * (1 - n), t, (1 - t) * n])

variable {l m n : ℝ}

/-- On the three lines the chances of the pairs are in proportion to p, and p is positive. -/
theorem ceva_weights (hl : 0 < l ∧ l < 1) (hm : 0 < m ∧ m < 1) {p : Fin 3 → ℝ}
    (h : OnLines l m n p) : (∀ i, 0 < p i) ∧ l = p 0 / (p 0 + p 1) ∧ m = p 1 / (p 1 + p 2) ∧
      n = p 2 / (p 2 + p 0) := by
  obtain ⟨⟨t, t0, t1, ht⟩, ⟨s, s0, s1, hs⟩, ⟨r, r0, r1, hr⟩⟩ := h
  have a0 : p 0 = (1 - t) * l := by rw [ht]; rfl
  have a1 : p 1 = (1 - t) * (1 - l) := by rw [ht]; rfl
  have a2 : p 2 = t := by rw [ht]; rfl
  have b0 : p 0 = s := by rw [hs]; rfl
  have b1 : p 1 = (1 - s) * m := by rw [hs]; rfl
  have b2 : p 2 = (1 - s) * (1 - m) := by rw [hs]; rfl
  have c0 : p 0 = (1 - r) * (1 - n) := by rw [hr]; rfl
  have c1 : p 1 = r := by rw [hr]; rfl
  have c2 : p 2 = (1 - r) * n := by rw [hr]; rfl
  have ht1 : t < 1 := lt_of_le_of_ne t1 fun e => by
    have h0 : p 0 = 0 := by rw [a0, e]; ring
    have h2 : p 1 = 0 := by rw [a1, e]; ring
    rw [h0] at b0; rw [h2, ← b0] at b1; linarith [hm.1]
  have p0 : 0 < p 0 := by rw [a0]; exact mul_pos (by linarith) hl.1
  have p1 : 0 < p 1 := by rw [a1]; exact mul_pos (by linarith) (by linarith)
  have hs1 : s < 1 := lt_of_le_of_ne s1 fun e => by rw [b1, e] at p1; simp at p1
  have p2 : 0 < p 2 := by rw [b2]; exact mul_pos (by linarith) (by linarith)
  refine ⟨fun i => by fin_cases i; exacts [p0, p1, p2], ?_, ?_, ?_⟩
  · rw [eq_div_iff (by linarith), a0, a1]; ring
  · rw [eq_div_iff (by linarith), b1, b2]; ring
  · rw [eq_div_iff (by linarith), c0, c2]; ring

/-- **Ceva**: the three lines meet exactly when the product of the ratios is 1. -/
theorem ceva_iff (hl : 0 < l ∧ l < 1) (hm : 0 < m ∧ m < 1) (hn : 0 < n ∧ n < 1) :
    (∃ p, OnLines l m n p) ↔ l / (1 - l) * (m / (1 - m)) * (n / (1 - n)) = 1 := by
  have l' : 0 < 1 - l := by linarith
  have m' : 0 < 1 - m := by linarith
  have n' : 0 < 1 - n := by linarith
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h0, e1, e2, e3⟩ := ceva_weights hl hm hp
    rw [e1, e2, e3]
    exact TwoDirectionsLotteries.ceva (p 0) (p 1) (p 2) (h0 0) (h0 1) (h0 2)
  · intro h
    have key : l * m * n = (1 - l) * (1 - m) * (1 - n) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (by positivity)] at h
      exact h
    -- the weights l m, (1 − l) m, (1 − l)(1 − m)
    let d := l * m + (1 - l) * m + (1 - l) * (1 - m)
    have hd : 0 < d := by
      have h1 := mul_pos hl.1 hm.1
      have h2 := mul_pos l' hm.1
      have h3 := mul_pos l' m'
      dsimp only [d]; linarith
    have q0 := mul_pos hl.1 hm.1
    have q1 := mul_pos l' hm.1
    have q2 := mul_pos l' m'
    refine ⟨![l * m / d, (1 - l) * m / d, (1 - l) * (1 - m) / d],
      ⟨(1 - l) * (1 - m) / d, by positivity, ?_, ?_⟩, ⟨l * m / d, by positivity, ?_, ?_⟩,
      ⟨(1 - l) * m / d, by positivity, ?_, ?_⟩⟩
    · rw [div_le_one hd]; dsimp only [d]; linarith
    · funext i
      fin_cases i <;> simp <;> field_simp <;> dsimp only [d] <;> ring
    · rw [div_le_one hd]; dsimp only [d]; linarith
    · funext i
      fin_cases i <;> simp <;> field_simp <;> dsimp only [d] <;> ring
    · rw [div_le_one hd]; dsimp only [d]; linarith
    · funext i
      fin_cases i <;> simp <;> field_simp <;> dsimp only [d] <;> linarith [key]

end WeightsAcrossElectorates
