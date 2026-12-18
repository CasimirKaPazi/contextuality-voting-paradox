/-
  Constraints, what they leave open, and what passages keep: *Agreement between
  Views* (`notes/loops/agreement-between-views.md`, Section 2b).

  * `galois`, `models_anti`, `models_none`: Proposition 5. Sets of constraints and
    sets of assignments determine each other in reverse order; without
    constraints every assignment is left.
  * `value_anti`, `value_none`, `value_empty_iff`: Proposition 6. The values of a
    variable over the assignments that are left: fewer with more constraints,
    all with none, and none exactly when no assignment is left, which does not
    depend on the variable.
  * `told_invol`, `told_anti`, `told_univ`, `told_empty`, `told_single`: the sets
    of possible truth values and the four values "told true", "told false" of
    Belnap and Dunn correspond, in reverse order.
  * `image_subset_iff`, `must_univ`, `must_empty_iff`: Proposition 7. Along a
    relation, possibilities go forwards and requirements backwards, and the two
    are adjoint. Backwards "nothing is required" is always kept, and "nothing
    is allowed" exactly when the relation is total. The forward half is in
    `Loops/Cone.lean` (`image_empty`, `rel_whole_iff`).
-/
module

public import Mathlib
public import Loops.Cone

@[expose] public section

namespace Constraints

variable {Ω K V X Y : Type*}

/-! ### Constraints and assignments -/

/-- The assignments that satisfy every constraint in `C`. -/
def models (sat : Ω → K → Prop) (C : Set K) : Set Ω := {s | ∀ c ∈ C, sat s c}

/-- The constraints that every assignment in `S` satisfies. -/
def theory (sat : Ω → K → Prop) (S : Set Ω) : Set K := {c | ∀ s ∈ S, sat s c}

/-- **Proposition 5.** -/
theorem galois (sat : Ω → K → Prop) (S : Set Ω) (C : Set K) :
    S ⊆ models sat C ↔ C ⊆ theory sat S :=
  ⟨fun h _ hc _ hs => h hs _ hc, fun h _ hs _ hc => h hc _ hs⟩

theorem models_anti (sat : Ω → K → Prop) {C C' : Set K} (h : C ⊆ C') :
    models sat C' ⊆ models sat C := fun _ hs c hc => hs c (h hc)

theorem models_none (sat : Ω → K → Prop) : models sat ∅ = Set.univ := by
  ext s; simp [models]

/-! ### The value of a variable -/

/-- The values that the variable `v` takes on the assignments left by `C`. -/
def value (sat : Ω → K → Prop) (v : Ω → V) (C : Set K) : Set V := v '' models sat C

/-- **Proposition 6 (a).** -/
theorem value_anti (sat : Ω → K → Prop) (v : Ω → V) {C C' : Set K} (h : C ⊆ C') :
    value sat v C' ⊆ value sat v C := Set.image_mono (models_anti sat h)

theorem value_none (sat : Ω → K → Prop) {v : Ω → V} (hv : Function.Surjective v) :
    value sat v ∅ = Set.univ := by
  rw [value, models_none, Set.image_univ, hv.range_eq]

/-- **Proposition 6 (b).** No value is left for a variable exactly when no assignment is left. -/
theorem value_empty_iff (sat : Ω → K → Prop) (v : Ω → V) (C : Set K) :
    value sat v C = ∅ ↔ models sat C = ∅ := Set.image_eq_empty

/-! ### Possible values and what one has been told -/

/-- A truth value has been told when the other one is excluded. -/
def told (P : Set Bool) : Set Bool := {b | (!b) ∉ P}

theorem told_invol (P : Set Bool) : told (told P) = P := by
  ext b; simp [told]

theorem told_anti {P Q : Set Bool} (h : P ⊆ Q) : told Q ⊆ told P := fun _ hb hP => hb (h hP)

theorem told_univ : told Set.univ = ∅ := by ext b; simp [told]

theorem told_empty : told ∅ = Set.univ := by ext b; simp [told]

theorem told_single (b : Bool) : told {b} = {b} := by
  ext c; cases b <;> cases c <;> simp [told]

/-! ### Forwards and backwards along a relation -/

/-- The values of `X` from which the relation allows only values in `P`. -/
def must (R : X → Y → Prop) (P : Set Y) : Set X := {x | ∀ y, R x y → y ∈ P}

/-- **Proposition 7.** -/
theorem image_subset_iff (R : X → Y → Prop) (S : Set X) (P : Set Y) :
    Cone.image R S ⊆ P ↔ S ⊆ must R P :=
  ⟨fun h x hx _ hy => h ⟨x, hx, hy⟩, fun h _ ⟨_, hx, hy⟩ => h hx _ hy⟩

theorem must_univ (R : X → Y → Prop) : must R Set.univ = Set.univ := by
  ext x; simp [must]

theorem must_empty_iff (R : X → Y → Prop) : must R ∅ = ∅ ↔ ∀ x, ∃ y, R x y := by
  simp only [must, Set.mem_empty_iff_false, imp_false, Set.eq_empty_iff_forall_notMem,
    Set.mem_ofPred_eq, not_forall, not_not]

end Constraints
