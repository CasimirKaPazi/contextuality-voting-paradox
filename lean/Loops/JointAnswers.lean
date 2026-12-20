module

public import Mathlib
public import Loops.CommonPoint

@[expose] public section

/-!
# Opponents who can vary their answers only jointly

The statements of *Loops of Relations* (`notes/loops/loops-of-relations.md`, Section 5a). The
strategies `Y` are divided into cells by `σ : Y → S`. A family is *spliced over the cells* if
every choice of a member for each cell is followed, on each cell, by one member.

* `cells_common` (Proposition 7): every member leaves a point in place exactly when there is a
  cell in which every member does. `CommonPoint.spliced_common` is the case of cells of one
  point.
* `cells_perm`: a family of permutations spliced over the cells that contains the identity
  carries every cell onto itself.
* `cells_flow`, `flow_cells` (Proposition 8): a lottery is left in place by all members of such
  a family of channels exactly when one member leaves it in place and the flow out of every cell
  is the same for all members.
* `guarantee_cells` (Proposition 9): against opponents who see the cell, a lottery guarantees `t`
  exactly when one with its support in a single cell does so against a fixed answer.
* `right_is_dominant`: a lottery without regret against all fixed answers has only strategies
  that are right against every answer.
* `sure_bet`, `no_common_iff` (Proposition 11): for any family of channels on a finite set, no
  lottery is left in place by all exactly when some combination of bets wins at every value.

* `margin_nonpos`, `margin_zero`, `margin_zero_unique` (Corollary 10): for margins, a lottery
  guarantees at most 0 against a challenger who sees the cell, and 0 exactly when some maximal
  lottery has its support in one cell; where there is one maximal lottery, when its support lies in
  one cell. That the value of the game is 0 is not needed; that there is one maximal lottery for odd
  margins is cited in the note and is the hypothesis here.
-/

namespace JointAnswers

open Finset

variable {F Y S C : Type*}

/-- A family of relations is spliced over the cells of `σ`. -/
def SplicedOver (σ : Y → S) (M : F → Y → Y → Prop) : Prop :=
  ∀ c : S → F, ∃ f, ∀ b b', M f b b' ↔ M (c (σ b)) b b'

/-- **Proposition 7.** -/
theorem cells_common {σ : Y → S} {M : F → Y → Y → Prop} (hM : SplicedOver σ M) [Nonempty S] :
    (∀ f, ∃ b, M f b b) ↔ ∃ s, ∀ f, ∃ b, σ b = s ∧ M f b b := by
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ f => (hs f).imp fun _ h => h.2⟩
  by_contra hne
  push Not at hne
  choose c hc using hne
  obtain ⟨f, hf⟩ := hM c
  obtain ⟨b, hb⟩ := h f
  exact hc (σ b) b rfl ((hf b b).1 hb)

/-- Permutations spliced over the cells, with the identity among them, keep every cell. -/
theorem cells_perm {σ : Y → S} (G : Set (Equiv.Perm Y)) (h1 : 1 ∈ G)
    (hG : SplicedOver σ fun (g : G) x y => g.1 x = y) : ∀ g ∈ G, ∀ b, σ (g b) = σ b := by
  classical
  intro g hg b
  by_contra hb
  obtain ⟨f, hf⟩ := hG fun s => if s = σ b then ⟨g, hg⟩ else ⟨1, h1⟩
  have e1 : f.1 b = g b := (hf b (g b)).2 (by simp)
  have e2 : f.1 (g b) = g b := (hf (g b) (g b)).2 (by simp [hb])
  exact hb (congrArg σ (f.1.injective (e2.trans e1.symm)))

section Channels

variable [Fintype Y]

/-- A family of channels is spliced over the cells. -/
def SplicedOverK (σ : Y → S) (K : F → Y → Y → ℝ) : Prop :=
  ∀ c : S → F, ∃ f, ∀ b, K f b = K (c (σ b)) b

/-- **Proposition 8, first half.** What flows out of each cell does not depend on the member. -/
theorem cells_flow [DecidableEq S] {σ : Y → S} {K : F → Y → Y → ℝ} (hK : SplicedOverK σ K)
    {μ : Y → ℝ} (h : ∀ f, CommonPoint.Rests μ (K f)) (f g : F) (s : S) (y : Y) :
    ∑ b with σ b = s, μ b * K f b y = ∑ b with σ b = s, μ b * K g b y := by
  obtain ⟨k, hk⟩ := hK fun t => if t = s then g else f
  have e : ∑ b, μ b * K k b y = ∑ b, μ b * K f b y := (h k y).trans (h f y).symm
  rw [← sum_filter_add_sum_filter_not univ (fun b => σ b = s) (fun b => μ b * K k b y),
    ← sum_filter_add_sum_filter_not univ (fun b => σ b = s) (fun b => μ b * K f b y)] at e
  have e1 : ∑ b with σ b = s, μ b * K k b y = ∑ b with σ b = s, μ b * K g b y :=
    sum_congr rfl fun b hb => by
      rw [hk b, ite_eq_left (by simpa using hb)]
  have e2 : ∑ b with ¬ σ b = s, μ b * K k b y = ∑ b with ¬ σ b = s, μ b * K f b y :=
    sum_congr rfl fun b hb => by
      rw [hk b, ite_eq_right (by simpa using hb)]
  rw [e1, e2] at e
  linarith

/-- **Proposition 8, second half.** No splicing is needed. -/
theorem flow_cells [Fintype S] [DecidableEq S] {σ : Y → S} {K : F → Y → Y → ℝ} {μ : Y → ℝ}
    {f : F} (hf : CommonPoint.Rests μ (K f)) (g : F)
    (h : ∀ s y, ∑ b with σ b = s, μ b * K f b y = ∑ b with σ b = s, μ b * K g b y) :
    CommonPoint.Rests μ (K g) := fun y => by
  rw [← hf y, ← sum_fiberwise univ σ, ← sum_fiberwise univ σ (fun b => μ b * K f b y)]
  exact sum_congr rfl fun s _ => (h s y).symm

/-- A lottery on a finite set. -/
def IsLottery (β : Y → ℝ) : Prop := (∀ b, 0 ≤ β b) ∧ ∑ b, β b = 1

/-- **Proposition 9.** The opponents answer the cell. A lottery guarantees `t` against all their
plans exactly when a lottery inside one cell guarantees `t` against every fixed answer. -/
theorem guarantee_cells [Fintype S] [DecidableEq S] (σ : Y → S) (u : Y → C → ℝ) (t : ℝ) :
    (∃ β, IsLottery β ∧ ∀ g : S → C, t ≤ ∑ b, β b * u b (g (σ b))) ↔
      ∃ s β, IsLottery β ∧ (∀ b, σ b ≠ s → β b = 0) ∧ ∀ c, t ≤ ∑ b, β b * u b c := by
  classical
  constructor
  · rintro ⟨β, ⟨h0, h1⟩, hβ⟩
    by_contra hne
    push Not at hne
    let w : S → ℝ := fun s => ∑ b with σ b = s, β b
    have hw0 : ∀ s, 0 ≤ w s := fun s => sum_nonneg fun b _ => h0 b
    have hw1 : ∑ s, w s = 1 := by rw [← h1]; exact sum_fiberwise univ σ β
    -- in a cell with positive weight some answer keeps the part of the cell below `t`
    have key : ∀ s, 0 < w s → ∃ c, ∑ b with σ b = s, β b * u b c < t * w s := by
      intro s hs
      obtain ⟨c, hc⟩ := hne s (fun b => if σ b = s then β b / w s else 0)
        ⟨fun b => by dsimp only; split_ifs; exacts [div_nonneg (h0 b) hs.le, le_rfl], by
          rw [← sum_filter, ← sum_div]; exact div_self hs.ne'⟩
        (fun b hb => ite_eq_right hb)
      refine ⟨c, ?_⟩
      have e : ∑ b, (if σ b = s then β b / w s else 0) * u b c
          = (∑ b with σ b = s, β b * u b c) / w s := by
        rw [sum_div, sum_filter]
        exact sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [e, div_lt_iff₀ hs] at hc
      exact hc
    obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < w s := by
      by_contra hn
      push Not at hn
      have : ∑ s, w s ≤ 0 := sum_nonpos fun s _ => hn s
      linarith
    obtain ⟨c₀, _⟩ := key s₀ hs₀
    let g : S → C := fun s => if hs : 0 < w s then (key s hs).choose else c₀
    have hle : ∀ s, ∑ b with σ b = s, β b * u b (g (σ b)) ≤ t * w s := by
      intro s
      have e : ∑ b with σ b = s, β b * u b (g (σ b)) = ∑ b with σ b = s, β b * u b (g s) :=
        sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]
      rw [e]
      by_cases hs : 0 < w s
      · simpa [g, hs] using (key s hs).choose_spec.le
      · have hz : w s = 0 := le_antisymm (not_lt.1 hs) (hw0 s)
        have hb0 : ∀ b ∈ univ.filter (fun b => σ b = s), β b = 0 :=
          (sum_eq_zero_iff_of_nonneg fun b _ => h0 b).1 hz
        rw [hz, mul_zero]
        exact (sum_eq_zero fun b hb => by rw [hb0 b hb, zero_mul]).le
    have hlt : ∑ b with σ b = s₀, β b * u b (g (σ b)) < t * w s₀ := by
      have e : ∑ b with σ b = s₀, β b * u b (g (σ b)) = ∑ b with σ b = s₀, β b * u b (g s₀) :=
        sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]
      rw [e]
      simpa [g, hs₀] using (key s₀ hs₀).choose_spec
    have := hβ g
    rw [← sum_fiberwise univ σ] at this
    have h2 : ∑ s, ∑ b with σ b = s, β b * u b (g (σ b)) < ∑ s, t * w s :=
      sum_lt_sum (fun s _ => hle s) ⟨s₀, mem_univ _, hlt⟩
    rw [← mul_sum, hw1, mul_one] at h2
    linarith
  · rintro ⟨s, β, hβ, hs, h⟩
    refine ⟨β, hβ, fun g => (h (g s)).trans (le_of_eq (sum_congr rfl fun b _ => ?_))⟩
    by_cases hb : σ b = s
    · rw [hb]
    · rw [hs b hb, zero_mul, zero_mul]

/-- A lottery whose mean regret is zero against every fixed answer has in its support only
strategies without regret against any answer. So hiding the draw does not help to be right. -/
theorem right_is_dominant {r : Y → C → ℝ} (hr : ∀ b c, 0 ≤ r b c) {β : Y → ℝ}
    (hβ : IsLottery β) (h : ∀ c, ∑ b, β b * r b c ≤ 0) {b : Y} (hb : 0 < β b) (c : C) :
    r b c = 0 := by
  have h0 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hβ.1 x) (hr x c)).1
    (le_antisymm (h c) (sum_nonneg fun x _ => mul_nonneg (hβ.1 x) (hr x c))) b (mem_univ b)
  exact (mul_eq_zero.1 h0).resolve_left hb.ne'

/-! ### Any family: a sure bet -/

/-- What a bettor with the stake `h` gains on average when `K` moves the value `b`. -/
def gain (K : Y → Y → ℝ) (h : Y → ℝ) (b : Y) : ℝ := ∑ y, K b y * h y - h b

theorem mean_gain {K : Y → Y → ℝ} {μ : Y → ℝ} (hμ : CommonPoint.Rests μ K) (h : Y → ℝ) :
    ∑ b, μ b * gain K h b = 0 := by
  have : ∑ b, μ b * ∑ y, K b y * h y = ∑ y, μ y * h y := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← hμ y, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  simp only [gain, mul_sub, sum_sub_distrib, this, sub_self]

/-- The gains that combinations of bets can have. -/
def gains (K : F → Y → Y → ℝ) : Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ {x | ∃ f h, x = gain (K f) h}

/-- **Proposition 11, first half.** If a lottery is left in place by all, no combination of bets
wins at every value. -/
theorem sure_bet {K : F → Y → Y → ℝ} {μ : Y → ℝ} (hμ : IsLottery μ)
    (h : ∀ f, CommonPoint.Rests μ (K f)) {x : Y → ℝ} (hx : x ∈ gains K) : ¬ ∀ b, 0 < x b := by
  intro hpos
  let L : (Y → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ μ
  have hL : ∀ x, L x = ∑ b, μ b * x b := fun x => by
    simp [L, Fintype.linearCombination_apply, mul_comm]
  have h0 : L x = 0 := by
    have hle : gains K ≤ LinearMap.ker L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨f, k, rfl⟩
      exact (hL _).trans (mean_gain (h f) k)
    exact hle hx
  rw [hL, sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (hμ.1 b) (hpos b).le] at h0
  have : ∑ b, μ b = 0 := sum_eq_zero fun b hb =>
    (mul_eq_zero.1 (h0 b hb)).resolve_right (hpos b).ne'
  rw [hμ.2] at this
  exact one_ne_zero this

/-- **Proposition 11.** For any family of channels on a finite non-empty set, no lottery is left
in place by all members exactly when some combination of bets wins at every value. -/
theorem no_common_iff [Nonempty Y] (K : F → Y → Y → ℝ) :
    (¬ ∃ μ, IsLottery μ ∧ ∀ f, CommonPoint.Rests μ (K f)) ↔ ∃ x ∈ gains K, ∀ b, 0 < x b := by
  classical
  refine ⟨fun hne => ?_, fun ⟨x, hx, hpos⟩ ⟨μ, hμ, h⟩ => sure_bet hμ h hx hpos⟩
  by_contra hno
  push Not at hno
  let P : Set (Y → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  have hPc : Convex ℝ P := convex_pi fun _ _ => convex_Ioi 0
  have hPo : IsOpen P := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hd : Disjoint P (gains K : Set (Y → ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨b, hb⟩ := hno x hx'
    exact absurd (hx b trivial) (not_lt.2 hb)
  obtain ⟨φ, v, h1, h2⟩ := geometric_hahn_banach_open hPc hPo (gains K).convex hd
  have hv : v ≤ 0 := by simpa using h2 0 (gains K).zero_mem
  -- the functional vanishes on the gains
  have hz : ∀ x ∈ gains K, φ x = 0 := by
    intro x hx
    by_contra hx0
    have := h2 (((v - 1) / φ x) • x) ((gains K).smul_mem _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx0] at this
    linarith
  let ν : Y → ℝ := fun y => -φ (Pi.single y 1)
  have hφ : ∀ x, φ x = -∑ y, ν y * x y := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [ν, map_sum, mul_comm]
  have hneg : ∀ x ∈ P, φ x < 0 := fun x hx => (h1 x hx).trans_le hv
  have hν : ∀ y, 0 ≤ ν y := by
    intro y
    by_contra hy
    push Not at hy
    let s := ∑ z, ν z
    have hs : 0 < s := by
      have := hneg (fun _ => 1) (fun _ _ => one_pos)
      rw [hφ] at this
      simpa [s] using this
    have := hneg (fun z => 1 + if z = y then s / (-ν y) else 0) (fun z _ => by
      have : 0 < s / (-ν y) := div_pos hs (by linarith)
      change (0 : ℝ) < 1 + (if z = y then s / (-ν y) else 0)
      split_ifs <;> linarith)
    rw [hφ] at this
    simp only [mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ite_true] at this
    have e : ν y * (s / (-ν y)) = -s := by
      rw [div_neg, mul_neg, mul_div_cancel₀ _ hy.ne]
    rw [e] at this
    simp [s] at this
  have hs : 0 < ∑ z, ν z := by
    have := hneg (fun _ => 1) (fun _ _ => one_pos)
    rw [hφ] at this
    simpa using this
  refine hne ⟨fun y => ν y / ∑ z, ν z, ⟨fun y => div_nonneg (hν y) hs.le, ?_⟩, fun f y => ?_⟩
  · rw [← sum_div, div_self hs.ne']
  · have := hz _ (Submodule.subset_span ⟨f, Pi.single y 1, rfl⟩)
    rw [hφ, neg_eq_zero] at this
    have e : ∑ b, ν b * K f b y = ν y := by
      simpa [gain, mul_sub, sum_sub_distrib, Pi.single_apply, sub_eq_zero] using this
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, e]

end Channels

/-! ### Corollary 10: margins -/

section Margins

variable [Fintype Y] [Fintype S] [DecidableEq S]

/-- A lottery that no alternative beats on average. -/
def Maximal (u : Y → Y → ℝ) (β : Y → ℝ) : Prop :=
  IsLottery β ∧ ∀ c, 0 ≤ ∑ b, β b * u b c

/-- **Corollary 10**, the bound: the guaranteed margin is at most 0. Against itself a lottery has the
margin 0. -/
theorem margin_nonpos (σ : Y → S) {u : Y → Y → ℝ} (hu : ∀ b c, u b c = -u c b) {t : ℝ}
    (h : ∃ β, IsLottery β ∧ ∀ g : S → Y, t ≤ ∑ b, β b * u b (g (σ b))) : t ≤ 0 := by
  obtain ⟨s, β, hβ, -, h⟩ := (guarantee_cells σ u t).1 h
  have h1 : t ≤ ∑ c, ∑ b, β c * (β b * u b c) := by
    calc t = ∑ c, β c * t := by rw [← sum_mul, hβ.2, one_mul]
      _ ≤ ∑ c, β c * ∑ b, β b * u b c :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (hβ.1 c)
      _ = _ := sum_congr rfl fun c _ => mul_sum _ _ _
  have h2 : ∑ c, ∑ b, β c * (β b * u b c) = -∑ c, ∑ b, β c * (β b * u b c) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by rw [hu b c]; ring
  linarith

/-- **Corollary 10**: the margin 0 is guaranteed exactly when some maximal lottery has its support in
one cell. -/
theorem margin_zero (σ : Y → S) (u : Y → Y → ℝ) :
    (∃ β, IsLottery β ∧ ∀ g : S → Y, 0 ≤ ∑ b, β b * u b (g (σ b))) ↔
      ∃ s β, Maximal u β ∧ ∀ b, σ b ≠ s → β b = 0 :=
  (guarantee_cells σ u 0).trans
    ⟨fun ⟨s, β, h1, h2, h3⟩ => ⟨s, β, ⟨h1, h3⟩, h2⟩, fun ⟨s, β, h, h2⟩ => ⟨s, β, h.1, h2, h.2⟩⟩

/-- Where p is the only maximal lottery, as for odd margins, this says that the support of p lies in one
cell. -/
theorem margin_zero_unique (σ : Y → S) {u : Y → Y → ℝ} {p : Y → ℝ} (hp : Maximal u p)
    (h1 : ∀ β, Maximal u β → β = p) :
    (∃ β, IsLottery β ∧ ∀ g : S → Y, 0 ≤ ∑ b, β b * u b (g (σ b))) ↔
      ∃ s, ∀ b, σ b ≠ s → p b = 0 := by
  rw [margin_zero]
  exact exists_congr fun s => ⟨fun ⟨β, h, h2⟩ => h1 β h ▸ h2, fun h => ⟨p, hp, h⟩⟩

end Margins

end JointAnswers
