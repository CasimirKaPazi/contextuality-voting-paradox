/-
  Adding a point that stays in place: *Where the Fixed Point Goes*
  (`notes/loops/where-the-fixed-point-goes.md`, Section 5a), Propositions 1 to 4.

  * `natural_of_empty`, `empty_of_natural`: Proposition 3. For an enlargement T
    of sets (a functor), the choices of one point in every T Y that every
    function carries along are given by the elements of T of the empty set.
    `natural_section`: such a choice is a section of every family of contexts
    joined by functions, loops or not.
  * `option_symmetric`, `set_symmetric`, `lottery_symmetric`: Proposition 1. For
    two or more values each of the three enlargements has exactly one point that
    all renamings of the values leave in place: "undefined", the set of all
    values, the uniform lottery.
  * `undefined_all`, `whole_iff`, `uniform_iff`: Proposition 2. "Undefined" is
    carried along by every function, the set of all values by the functions that
    are onto, the uniform lottery by the functions that take every value equally
    often. `no_lottery_for_all`: no lottery on two or more values is left in
    place by all functions.
  * `flat_step`: Proposition 4. A step on values with "undefined" that respects
    the order of information leaves "undefined" in place or is constant.
    `flat_fixed`: in the second case the constant is the only point left in
    place.
  * `rel_natural`, `sub_natural`: Proposition 8 (Section 5c). A set of values that
    every total relation carries along is empty; a weight that every channel
    which may fail leaves in place is zero. `rel_whole_iff`, `rel_two`:
    Proposition 9, the set of all values and the relations that reach every
    value. `channel_uniform_iff`: Proposition 10, the channels that carry the
    uniform lottery along. `fail_zero`: a channel that fails with a fixed chance
    leaves only the zero weight in place.
  * `fill`, `fill_perm`: an answer given with some probability, completed by the
    uniform lottery; this commutes with renamings. `fill_not_natural`: it does
    not commute with functions in general.
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace Cone

/-! ### Points carried along by every function -/

section Functor

variable {T : Type → Type} [Functor T] [LawfulFunctor T]

/-- A choice of a point in every T Y that every function carries along. -/
def Natural (p : ∀ Y, T Y) : Prop := ∀ (X Y : Type) (f : X → Y), f <$> p X = p Y

/-- **Proposition 3**, first half: an element of T of the empty set gives such a choice. -/
theorem natural_of_empty (e : T Empty) : Natural fun Y => (Empty.elim : Empty → Y) <$> e := by
  intro X Y f
  rw [← comp_map]
  congr 1
  funext x
  exact x.elim

omit [LawfulFunctor T] in
/-- **Proposition 3**, second half: every such choice arises in this way. -/
theorem empty_of_natural {p : ∀ Y, T Y} (h : Natural p) (Y : Type) :
    p Y = (Empty.elim : Empty → Y) <$> p Empty := (h Empty Y _).symm

omit [LawfulFunctor T] in
/-- The chosen points are a section of any family of contexts joined by functions. -/
theorem natural_section {p : ∀ Y, T Y} (h : Natural p) {I E : Type*} (Y : I → Type)
    (s t : E → I) (f : ∀ e, Y (s e) → Y (t e)) :
    ∃ v : ∀ i, T (Y i), ∀ e, f e <$> v (s e) = v (t e) :=
  ⟨fun i => p (Y i), fun e => h _ _ (f e)⟩

end Functor

/-! ### The one symmetric point -/

variable {Y : Type*}

/-- **Proposition 1**, "undefined". -/
theorem option_symmetric [DecidableEq Y] [Nontrivial Y] (x : Option Y) :
    (∀ σ : Equiv.Perm Y, x.map σ = x) ↔ x = none := by
  refine ⟨fun h => ?_, by rintro rfl σ; rfl⟩
  cases x with
  | none => rfl
  | some a =>
    obtain ⟨b, hb⟩ := exists_ne a
    have := h (Equiv.swap a b)
    simp only [Option.map_some, Equiv.swap_apply_left, Option.some.injEq] at this
    exact absurd this hb

/-- **Proposition 1**, the set of all values, among the non-empty sets. -/
theorem set_symmetric [DecidableEq Y] {S : Set Y} (hS : S.Nonempty) :
    (∀ σ : Equiv.Perm Y, σ '' S = S) ↔ S = Set.univ := by
  refine ⟨fun h => ?_, by rintro rfl σ; simp⟩
  obtain ⟨a, ha⟩ := hS
  ext b
  simp only [Set.mem_univ, iff_true]
  rw [← h (Equiv.swap a b)]
  exact ⟨a, ha, Equiv.swap_apply_left a b⟩

/-- The lottery μ carried along by f. -/
noncomputable def push {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y) (μ : X → ℝ) (y : Y) :
    ℝ := ∑ x with f x = y, μ x

lemma push_perm [Fintype Y] [DecidableEq Y] (σ : Equiv.Perm Y) (μ : Y → ℝ) (y : Y) :
    push σ μ y = μ (σ.symm y) := by
  unfold push
  rw [sum_eq_single (σ.symm y)]
  · intro b hb hne
    exact absurd (by rw [← (mem_filter.1 hb).2, Equiv.symm_apply_apply]) hne
  · intro h
    simp at h

/-- **Proposition 1**, the uniform lottery. -/
theorem lottery_symmetric [Fintype Y] [DecidableEq Y] {μ : Y → ℝ} (h1 : ∑ y, μ y = 1) :
    (∀ σ : Equiv.Perm Y, push σ μ = μ) ↔ ∀ y, μ y = 1 / Fintype.card Y := by
  constructor
  · intro h y
    have hc : ∀ z, μ z = μ y := fun z => by
      have := congrFun (h (Equiv.swap y z)) z
      rw [push_perm] at this
      simpa using this.symm
    have hne : (Fintype.card Y : ℝ) ≠ 0 := by
      have : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨y⟩
      exact_mod_cast this.ne'
    rw [sum_congr rfl fun z _ => hc z, sum_const, card_univ, nsmul_eq_mul] at h1
    field_simp
    linarith
  · intro h σ
    funext y
    rw [push_perm, h, h]

/-! ### Which functions carry the point along -/

/-- **Proposition 2**, "undefined". -/
theorem undefined_all {X Y : Type*} (f : X → Y) : (none : Option X).map f = none := rfl

/-- **Proposition 2**, the set of all values. -/
theorem whole_iff {X Y : Type*} (f : X → Y) :
    f '' Set.univ = Set.univ ↔ Function.Surjective f := by
  rw [Set.image_univ, Set.range_eq_univ]

/-- **Proposition 2**, the uniform lottery: every value has to be taken equally often. -/
theorem uniform_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) :
    (push f fun _ => 1 / (Fintype.card X : ℝ)) = (fun _ => 1 / (Fintype.card Y : ℝ)) ↔
      ∀ y, Fintype.card Y * (univ.filter fun x => f x = y).card = Fintype.card X := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [funext_iff]
  refine forall_congr' fun y => ?_
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by
    have : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨y⟩
    exact_mod_cast this.ne'
  simp only [push, sum_const, nsmul_eq_mul]
  rw [mul_one_div, div_eq_div_iff hX hY, one_mul, mul_comm]
  exact_mod_cast Iff.rfl

/-- No lottery on two or more values is left in place by all functions. -/
theorem no_lottery_for_all [Fintype Y] [DecidableEq Y] [Nontrivial Y] {μ : Y → ℝ}
    (h1 : ∑ y, μ y = 1) : ¬ ∀ f : Y → Y, push f μ = μ := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  have ha : μ a = 1 := by rw [← h fun _ => a]; simpa [push] using h1
  have ha' : μ a = 0 := by rw [← h fun _ => b]; simp [push, hab.symm]
  linarith

/-! ### Steps that need not keep "undefined" -/

/-- The order of information on values with "undefined": less is known, or the same. -/
def Below (x y : Option Y) : Prop := x = none ∨ x = y

/-- **Proposition 4.** -/
theorem flat_step {g : Option Y → Option Y} (hg : ∀ x y, Below x y → Below (g x) (g y)) :
    g none = none ∨ ∀ x, g x = g none := by
  by_cases h : g none = none
  · exact Or.inl h
  · exact Or.inr fun x => ((hg none x (Or.inl rfl)).resolve_left h).symm

/-- A constant step leaves its constant in place and nothing else. -/
theorem flat_fixed {g : Option Y → Option Y} (hg : ∀ x, g x = g none) (x : Option Y) :
    g x = x ↔ x = g none :=
  ⟨fun h => by rw [← h, hg], fun h => by rw [hg, ← h]⟩

/-! ### From "undefined" to the uniform lottery -/

/-- An answer given with total probability at most one, completed by the uniform lottery. -/
noncomputable def fill [Fintype Y] (μ : Y → ℝ) (y : Y) : ℝ :=
  μ y + (1 - ∑ z, μ z) / Fintype.card Y

theorem fill_zero [Fintype Y] : fill (fun _ : Y => 0) = fun _ => 1 / (Fintype.card Y : ℝ) := by
  funext y; simp [fill]

theorem fill_perm [Fintype Y] [DecidableEq Y] (σ : Equiv.Perm Y) (μ : Y → ℝ) :
    fill (push σ μ) = push σ (fill μ) := by
  funext y
  have : ∑ z, push σ μ z = ∑ z, μ z := by
    simp only [push_perm]
    exact Equiv.sum_comp σ.symm μ
  rw [push_perm]
  simp only [fill]
  rw [this, push_perm]

/-- The completion does not commute with a function that takes one value only. -/
theorem fill_not_natural : ∃ (f : Bool → Bool) (μ : Bool → ℝ),
    fill (push f μ) ≠ push f (fill μ) := by
  refine ⟨fun _ => true, fun _ => 0, fun h => ?_⟩
  have := congrFun h false
  simp [fill, push] at this

/-! ### Passages that are relations or channels (Section 5c) -/

/-- The image of a set of values under a relation. -/
def image {X Y : Type*} (R : X → Y → Prop) (S : Set X) : Set Y := {y | ∃ x ∈ S, R x y}

/-- The empty set is carried along by every relation. -/
theorem image_empty {X Y : Type*} (R : X → Y → Prop) : image R ∅ = ∅ := by
  ext y; simp [image]

/-- **Proposition 8**, for relations: a choice of a set of values in every set that every total
relation carries along is the empty set everywhere. The relation used starts from no values. -/
theorem rel_natural {p : ∀ Y : Type, Set Y}
    (h : ∀ (X Y : Type) (R : X → Y → Prop), (∀ x, ∃ y, R x y) → image R (p X) = p Y)
    (Y : Type) : p Y = ∅ := by
  rw [← h Empty Y (fun x _ => x.elim) (fun x => x.elim)]
  ext y; simp [image]

/-- **Proposition 9**: the set of all values is carried along exactly by the relations that reach
every value. -/
theorem rel_whole_iff {X Y : Type*} (R : X → Y → Prop) :
    image R Set.univ = Set.univ ↔ ∀ y, ∃ x, R x y := by
  simp [image, Set.eq_univ_iff_forall]

/-- **Proposition 9**: a set that every total relation onto the values leaves in place is empty or
the whole. -/
theorem rel_two {S : Set Y} (h : ∀ R : Y → Y → Prop, (∀ x, ∃ y, R x y) → (∀ y, ∃ x, R x y) →
    image R S = S) : S = ∅ ∨ S = Set.univ := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · exact Or.inl h0
  · right
    rw [← h (fun _ _ => True) (fun x => ⟨x, trivial⟩) (fun y => ⟨y, trivial⟩)]
    ext y; simp only [image, Set.mem_ofPred_eq, and_true, Set.mem_univ, iff_true]
    exact ⟨a, ha⟩

/-- A weight on `X` sent through a channel `K`. -/
def through {X Y : Type*} [Fintype X] (K : X → Y → ℝ) (μ : X → ℝ) (y : Y) : ℝ := ∑ x, μ x * K x y

/-- **Proposition 8**, for channels that may fail: a weight that every such channel leaves in
place is zero. -/
theorem sub_natural [Fintype Y] {μ : Y → ℝ}
    (h : ∀ K : Y → Y → ℝ, (∀ x y, 0 ≤ K x y) → (∀ x, ∑ y, K x y ≤ 1) → through K μ = μ) : μ = 0 := by
  rw [← h (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => by simp)]
  ext y; simp [through]

/-- **Proposition 10**: a channel carries the uniform lottery to the uniform lottery exactly when
every value is reached with the same total chance. -/
theorem channel_uniform_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (K : X → Y → ℝ) :
    through K (fun _ => 1 / (Fintype.card X : ℝ)) = (fun _ => 1 / (Fintype.card Y : ℝ)) ↔
      ∀ y, ∑ x, K x y = (Fintype.card X : ℝ) / Fintype.card Y := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  constructor
  · intro h y
    have := congrFun h y
    simp only [through, ← Finset.mul_sum] at this
    field_simp at this ⊢
    linarith
  · intro h
    funext y
    simp only [through, ← Finset.mul_sum, h y]
    field_simp

/-- A channel that fails with the chance `ε > 0` at every value leaves only the zero weight in
place. -/
theorem fail_zero [Fintype Y] {K : Y → Y → ℝ} {μ : Y → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hK : ∀ x, ∑ y, K x y = 1 - ε) (hμ : ∀ y, 0 ≤ μ y) (h : through K μ = μ) : μ = 0 := by
  have h1 : ∑ y, μ y = (1 - ε) * ∑ x, μ x := by
    calc ∑ y, μ y = ∑ y, through K μ y := by rw [h]
      _ = ∑ x, ∑ y, μ x * K x y := Finset.sum_comm
      _ = ∑ x, μ x * (1 - ε) := by simp_rw [← Finset.mul_sum, hK]
      _ = (1 - ε) * ∑ x, μ x := by rw [← Finset.sum_mul, mul_comm]
  have h0 : ∑ y, μ y = 0 := by
    have : ε * ∑ y, μ y = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  funext y
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hμ y).1 h0 y (Finset.mem_univ y)

end Cone
