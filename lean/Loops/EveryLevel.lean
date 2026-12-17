module

public import Mathlib
public import Loops.LoopsInSystems

@[expose] public section

/-!
# The law at every level

The statements of the working note *Agreement between Views*
(`notes/loops/agreement-between-views.md`, Section 2a).

A system is a type `A` of programs, which are also the inputs, with `T : A → A → W`. A *level*
is a set of programs. A row `b` *describes* a level `S` by the step `N : W → W → Prop` when on
every program of `S` it returns a value that `N` allows after the value of that program on
itself. No level is named in the statements: they hold for every set of programs.

* `outside_or_fixed` (the law): a describing row is outside the level it describes, or its own
  value is a point that the step leaves in place. `section_of_realises` of
  *Loops inside a System* is the case of the level of all programs.
* `Below`, `below_trans`, `below_irrefl`: without such a point "is described at" is a strict
  order on levels; `univ_not_below`: the level of all programs is described at none.
* `exists_extension`, `exists_common_extension`: every system, and every family of systems over
  any index type, is contained in a system with a row that describes all of it.
* `lift_fixed_iff`, `outside_or_undefined`, `exists_self_describing`: with the value
  "undefined", which the step leaves in place, every system is contained in one with a row that
  describes everything, itself included; its value on itself is undefined, and no other value on
  the diagonal is changed.
* `answer_no_fixed`, `revenge`: if the step answers "undefined" with a value, only the outside
  is left.
* `copy_described`: an infinite system can contain an exact copy of itself and a row that
  describes the copy; `finite_copy`: a finite one cannot. `one_describes_all`: if programs with
  the same value on themselves may be identified, one system describes every system.
-/

namespace EveryLevel

variable {A W V : Type*}

/-- Row `b` describes the level `S` by the step `N`. -/
def Describes (T : A → A → W) (N : W → W → Prop) (b : A) (S : Set A) : Prop :=
  ∀ a ∈ S, N (T a a) (T b a)

/-- **The law.** A describing row is outside what it describes, or its value on itself is left
in place. -/
theorem outside_or_fixed {T : A → A → W} {N : W → W → Prop} {b : A} {S : Set A}
    (h : Describes T N b S) : b ∉ S ∨ N (T b b) (T b b) := by
  by_cases hb : b ∈ S
  · exact Or.inr (h b hb)
  · exact Or.inl hb

/-! ## Levels are strictly ordered -/

/-- The level `S` is contained in `S'` and described at `S'`. -/
def Below (T : A → A → W) (N : W → W → Prop) (S S' : Set A) : Prop :=
  S ⊆ S' ∧ ∃ b ∈ S', Describes T N b S

theorem below_trans {T : A → A → W} {N : W → W → Prop} {S S' S'' : Set A}
    (h : Below T N S S') (h' : Below T N S' S'') : Below T N S S'' := by
  obtain ⟨b, hb, hd⟩ := h'.2
  exact ⟨h.1.trans h'.1, b, hb, fun a ha => hd a (h.1 ha)⟩

theorem below_irrefl {T : A → A → W} {N : W → W → Prop} (hN : ¬ ∃ x, N x x) (S : Set A) :
    ¬ Below T N S S := by
  rintro ⟨_, b, hb, hd⟩
  exact hN ⟨_, hd b hb⟩

/-- The level of all programs is described at no level of the system. -/
theorem univ_not_below {T : A → A → W} {N : W → W → Prop} (hN : ¬ ∃ x, N x x) (S : Set A) :
    ¬ Below T N Set.univ S := by
  rintro ⟨_, b, _, hd⟩
  exact hN ⟨_, hd b trivial⟩

/-! ## There is always a next level -/

/-- A family of systems is contained in one system with a row that describes all of them. The
value `w` of the new row on itself is free. -/
theorem exists_common_extension {ι : Type*} {B : ι → Type*} (T : ∀ i, B i → B i → W)
    {N : W → W → Prop} (hN : ∀ x, ∃ y, N x y) (w : W) :
    ∃ T' : Option (Σ i, B i) → Option (Σ i, B i) → W,
      (∀ i a a', T' (some ⟨i, a⟩) (some ⟨i, a'⟩) = T i a a') ∧
      Describes T' N none (Set.range some) ∧ T' none none = w := by
  classical
  choose f hf using hN
  refine ⟨fun p q => match p, q with
    | some p, some q => if h : q.1 = p.1 then T p.1 p.2 (h ▸ q.2) else w
    | some _, none => w
    | none, some q => f (T q.1 q.2 q.2)
    | none, none => w, ?_, ?_, rfl⟩
  · intro i a a'
    simp
  · rintro _ ⟨q, rfl⟩
    simpa using hf (T q.1 q.2 q.2)

/-- Every system is contained in one with a row that describes it. -/
theorem exists_extension (T : A → A → W) {N : W → W → Prop} (hN : ∀ x, ∃ y, N x y) (w : W) :
    ∃ T' : Option A → Option A → W,
      (∀ a a', T' (some a) (some a') = T a a') ∧
      Describes T' N none (Set.range some) ∧ T' none none = w := by
  choose f hf using hN
  refine ⟨fun p q => match p, q with
    | some a, some a' => T a a'
    | some _, none => w
    | none, some a => f (T a a)
    | none, none => w, fun _ _ => rfl, ?_, rfl⟩
  rintro _ ⟨a, rfl⟩
  exact hf _

/-! ## The hole: "undefined" left in place -/

/-- The step with "undefined" (`none`) left in place. -/
def Lift (M : V → V → Prop) : Option V → Option V → Prop
  | none, v => v = none
  | some x, v => ∃ y, v = some y ∧ M x y

theorem lift_fixed_iff {M : V → V → Prop} (hM : ¬ ∃ x, M x x) (v : Option V) :
    Lift M v v ↔ v = none := by
  cases v with
  | none => simp [Lift]
  | some x =>
    simp only [Lift, reduceCtorEq, iff_false]
    rintro ⟨y, hy, h⟩
    cases hy
    exact hM ⟨_, h⟩

/-- The two payments: an outside, or a hole at the describing row. -/
theorem outside_or_undefined {T : A → A → Option V} {M : V → V → Prop} (hM : ¬ ∃ x, M x x)
    {b : A} {S : Set A} (h : Describes T (Lift M) b S) : b ∉ S ∨ T b b = none :=
  (outside_or_fixed h).imp_right (lift_fixed_iff hM _).1

/-- Every system is contained in one with a row that describes everything, itself included, at
the price of one undefined value on the diagonal. -/
theorem exists_self_describing (T : A → A → Option V) {M : V → V → Prop}
    (hM : ∀ x, ∃ y, M x y) :
    ∃ T' : Option A → Option A → Option V,
      (∀ a a', T' (some a) (some a') = T a a') ∧
      Describes T' (Lift M) none Set.univ ∧ T' none none = none := by
  have hL : ∀ x, ∃ y, Lift M x y := by
    rintro (_ | x)
    · exact ⟨none, rfl⟩
    · obtain ⟨y, hy⟩ := hM x
      exact ⟨some y, y, rfl, hy⟩
  obtain ⟨T', h1, h2, h3⟩ := exists_extension T hL none
  refine ⟨T', h1, ?_, h3⟩
  rintro (_ | a) _
  · rw [h3]
    exact rfl
  · exact h2 _ ⟨a, rfl⟩

/-- The step that also answers "undefined" with a value. -/
def Answer (M : V → V → Prop) : Option V → Option V → Prop
  | none, v => ∃ y, v = some y
  | some x, v => ∃ y, v = some y ∧ M x y

theorem answer_no_fixed {M : V → V → Prop} (hM : ¬ ∃ x, M x x) : ¬ ∃ v, Answer M v v := by
  rintro ⟨_ | x, h⟩
  · obtain ⟨y, hy⟩ := h
    cases hy
  · obtain ⟨y, hy, h⟩ := h
    cases hy
    exact hM ⟨_, h⟩

/-- A row that also reports what is undefined has only the outside. -/
theorem revenge {T : A → A → Option V} {M : V → V → Prop} (hM : ¬ ∃ x, M x x) {b : A}
    {S : Set A} (h : Describes T (Answer M) b S) : b ∉ S :=
  (outside_or_fixed h).resolve_right fun h' => answer_no_fixed hM ⟨_, h'⟩

/-! ## Copies in place of levels -/

/-- An infinite system that contains an exact copy of itself, and a row outside the copy that
describes it. -/
theorem copy_described : ∃ T : ℕ → ℕ → Bool, (∀ a a', T (a + 1) (a' + 1) = T a a') ∧
    Describes T (fun x y => y = !x) 0 (Set.range Nat.succ) := by
  refine ⟨fun a a' => decide (a' ≤ a), by simp, ?_⟩
  rintro _ ⟨a, rfl⟩
  simp

/-- A finite system cannot describe a copy of itself inside itself. -/
theorem finite_copy [Finite A] {T : A → A → W} {N : W → W → Prop} (hN : ¬ ∃ x, N x x)
    {i : A → A} (hi : Function.Injective i) (b : A) : ¬ Describes T N b (Set.range i) := by
  intro h
  exact hN ⟨_, h b (Finite.surjective_of_injective hi b)⟩

/-- If only the value of a program on itself is kept, one system describes every system. -/
theorem one_describes_all {N : W → W → Prop} (hN : ∀ x, ∃ y, N x y) (w : W) :
    ∃ U : Option W → Option W → W, ∀ {B : Type*} (T : B → B → W), ∃ i : B → Option W,
      (∀ a, U (i a) (i a) = T a a) ∧ Describes U N none (Set.range i) := by
  choose f hf using hN
  refine ⟨fun p q => match p, q with
    | some x, _ => x
    | none, some x => f x
    | none, none => w, fun T => ⟨fun a => some (T a a), fun _ => rfl, ?_⟩⟩
  rintro _ ⟨a, rfl⟩
  exact hf _

end EveryLevel
