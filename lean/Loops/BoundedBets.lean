/-
  Bets against a family of maps of any set: *Where the Fixed Point Goes* (`notes/loops/where-the-fixed-point-goes.md`),
  the theorem on bets with finite lotteries, which are additive for finitely many events only. For channels on a
  finite set it is `JointAnswers.no_common_iff`.

  A finite lottery on X is given here by the averages it assigns to bounded functions (`Mean`): linear, non-negative
  on non-negative functions, 1 on the constant 1. A bet on a bounded function h against the member f gains
  h(f x) − h(x) at x; `gains` are the finite combinations.

  * `mean_or_bets`: either some finite lottery is left in place by all members, or some finite combination of bets
    wins at least a fixed amount at every value, and not both. The finite lottery is a linear extension of 0 from the
    gains that stays below the least upper bound.
  * `Mean.chance`: the chances of the events under a finite lottery: additive, and left in place with it.
-/
module

public import Mathlib

@[expose] public section

open Set

namespace BoundedBets

variable {X I : Type*}

/-- The bounded functions. -/
def Bdd (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {h | ∃ c, ∀ x, |h x| ≤ c}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩
  smul_mem' := fun r _ ⟨c, hc⟩ => ⟨|r| * c, fun x => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg r)⟩

/-- A constant. -/
def const (X : Type*) (c : ℝ) : Bdd X := ⟨fun _ => c, |c|, fun _ => le_rfl⟩

/-- h after f. -/
def after (f : X → X) (h : Bdd X) : Bdd X := ⟨fun x => h.1 (f x), h.2.imp fun _ hc x => hc (f x)⟩

/-- A finite lottery, by its averages of bounded functions. -/
structure Mean (X : Type*) where
  avg : Bdd X →ₗ[ℝ] ℝ
  nonneg : ∀ h : Bdd X, (∀ x, 0 ≤ h.1 x) → 0 ≤ avg h
  one : avg (const X 1) = 1

/-- The finite lottery is left in place by f. -/
def Mean.Rests (m : Mean X) (f : X → X) : Prop := ∀ h, m.avg (after f h) = m.avg h

/-- The gains of finite combinations of bets. -/
def gains (F : I → X → X) : Submodule ℝ (Bdd X) := Submodule.span ℝ {g | ∃ i h, g = after (F i) h - h}

/-- The least upper bound. -/
noncomputable def top (h : Bdd X) : ℝ := ⨆ x, h.1 x

lemma bdd_above (h : Bdd X) : BddAbove (range h.1) := by
  obtain ⟨c, hc⟩ := h.2
  exact ⟨c, by rintro _ ⟨x, rfl⟩; exact (abs_le.1 (hc x)).2⟩

lemma le_top (h : Bdd X) (x : X) : h.1 x ≤ top h := le_ciSup (bdd_above h) x

/-- A combination of bets that wins at least δ > 0 everywhere excludes a common finite lottery. -/
lemma sure_bet {F : I → X → X} {m : Mean X} (hm : ∀ i, m.Rests (F i)) {g : Bdd X} (hg : g ∈ gains F) {δ : ℝ}
    (hδ : 0 < δ) : ¬ ∀ x, δ ≤ g.1 x := fun h => by
  have h0 : m.avg g = 0 := by
    have : gains F ≤ LinearMap.ker m.avg := Submodule.span_le.2 (by
      rintro _ ⟨i, h, rfl⟩
      simp [hm i h])
    exact this hg
  have h1 := m.nonneg (g - δ • const X 1) fun x => by
    show 0 ≤ g.1 x - δ * 1
    linarith [h x]
  rw [map_sub, map_smul, m.one, h0, smul_eq_mul] at h1
  linarith

/-- **The theorem on bets.** For any family of maps of a non-empty set, no finite lottery is left in place by all
members exactly when some finite combination of bets wins at least a fixed amount at every value. -/
theorem mean_or_bets [Nonempty X] (F : I → X → X) :
    (¬ ∃ m : Mean X, ∀ i, m.Rests (F i)) ↔ ∃ g ∈ gains F, ∃ δ > 0, ∀ x, δ ≤ g.1 x := by
  refine ⟨fun hne => ?_, fun ⟨g, hg, δ, hδ, h⟩ ⟨m, hm⟩ => sure_bet hm hg hδ h⟩
  by_contra hno
  push Not at hno
  -- the gains never stay below a negative number
  have hG : ∀ g ∈ gains F, 0 ≤ top g := fun g hg => by
    by_contra hlt
    obtain ⟨x, hx⟩ := hno (-g) (neg_mem hg) (-top g) (by linarith)
    have h1 : (-g).1 x = -g.1 x := rfl
    linarith [le_top g x]
  obtain ⟨φ, h0, hle⟩ := exists_extension_of_le_sublinear (⟨gains F, 0⟩ : Bdd X →ₗ.[ℝ] ℝ) top
    (fun c hc h => (Real.mul_iSup_of_nonneg hc.le _).symm)
    (fun g h => ciSup_le fun x => add_le_add (le_top g x) (le_top h x))
    (fun g => hG g.1 g.2)
  refine hne ⟨⟨φ, fun h hh => ?_, le_antisymm ?_ ?_⟩, fun i h => ?_⟩
  · have h1 := hle (-h)
    have h2 : top (-h) ≤ 0 := ciSup_le fun x => neg_nonpos.2 (hh x)
    rw [map_neg] at h1
    linarith
  · exact (hle _).trans (ciSup_le fun _ => le_rfl)
  · have h1 := hle (-const X 1)
    have h2 : top (-const X 1) ≤ -1 := ciSup_le fun _ => le_rfl
    rw [map_neg] at h1
    linarith
  · have h1 := h0 ⟨after (F i) h - h, Submodule.subset_span ⟨i, h, rfl⟩⟩
    have h2 : φ (after (F i) h - h) = 0 := h1
    rw [map_sub] at h2
    exact sub_eq_zero.1 h2

/-! ### The chances of events -/

open Classical in
/-- The function that is 1 on A and 0 elsewhere. -/
noncomputable def mark (A : Set X) : Bdd X :=
  ⟨fun x => if x ∈ A then 1 else 0, 1, fun x => by
    by_cases h : x ∈ A <;> simp [h]⟩

lemma mark_in {A : Set X} {x : X} (h : x ∈ A) : (mark A).1 x = 1 := by
  classical exact ite_eq_left h

lemma mark_out {A : Set X} {x : X} (h : x ∉ A) : (mark A).1 x = 0 := by
  classical exact ite_eq_right h

/-- The chance of an event. -/
noncomputable def Mean.chance (m : Mean X) (A : Set X) : ℝ := m.avg (mark A)

theorem Mean.chance_nonneg (m : Mean X) (A : Set X) : 0 ≤ m.chance A :=
  m.nonneg _ fun x => by
    by_cases h : x ∈ A
    · rw [mark_in h]; exact zero_le_one
    · rw [mark_out h]

theorem Mean.chance_univ (m : Mean X) : m.chance univ = 1 := by
  rw [← m.one]
  exact congrArg m.avg (Subtype.ext (funext fun x => mark_in (mem_univ x)))

theorem Mean.chance_union (m : Mean X) {A B : Set X} (h : Disjoint A B) :
    m.chance (A ∪ B) = m.chance A + m.chance B := by
  unfold Mean.chance
  rw [← map_add]
  refine congrArg m.avg (Subtype.ext (funext fun x => ?_))
  show (mark (A ∪ B)).1 x = (mark A).1 x + (mark B).1 x
  by_cases hA : x ∈ A
  · rw [mark_in (mem_union_left B hA), mark_in hA, mark_out (disjoint_left.1 h hA), add_zero]
  · by_cases hB : x ∈ B
    · rw [mark_in (mem_union_right A hB), mark_out hA, mark_in hB, zero_add]
    · rw [mark_out (fun h' => (mem_or_mem_of_mem_union h').elim hA hB), mark_out hA, mark_out hB, add_zero]

/-- The chances of a finite lottery that f leaves in place are left in place. -/
theorem Mean.chance_rests {m : Mean X} {f : X → X} (h : m.Rests f) (A : Set X) : m.chance (f ⁻¹' A) = m.chance A :=
  h (mark A)

end BoundedBets
