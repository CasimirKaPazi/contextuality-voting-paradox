/-
  Section 1a of *More than Loops* (`notes/loops/more-than-loops.md`): two loops
  through one root, as on a torus, and two programs for them in one system.

  The monodromies are functions m and n on the values; a system is a table
  T a a' of what program a returns on a'. A program b realises m if
  T b a = m (T a a) for every a.

  * `common`: a program that realises both returns on itself a value that both
    leave in place;
  * `cross_section`: if m and n commute, b realises m and c realises n, then
    T b c is again left in place by n;
  * `cross_ne`: if no value is left in place by both, T b c ≠ T c c: each
    program is right about itself and differs on the other;
  * `stab_orbit`: for commuting m and n, what mⁱ nʲ leaves in place is carried
    along by m and by n, so the turns that close are the same along an orbit;
  * `swap_pair`, `two_swaps`: two pairs of commuting loops, each loop closing
    after two turns and not after one; in the first, going around both at once
    returns, in the second it does not;
  * `apart`: two commuting loops, each with a section, without a common one;
  * `face_turn`: two loops with sections that do not commute; the way around
    the face between them is a turn of three without section.
-/

module

public import Mathlib.Tactic

@[expose] public section

namespace TwoLoops

variable {A V : Type*}

/-- Program b does one turn of m on the diagonal. -/
def Realises (T : A → A → V) (m : V → V) (b : A) : Prop := ∀ a, T b a = m (T a a)

theorem common {T : A → A → V} {m n : V → V} {d : A} (hm : Realises T m d)
    (hn : Realises T n d) : m (T d d) = T d d ∧ n (T d d) = T d d :=
  ⟨(hm d).symm, (hn d).symm⟩

theorem cross_section {T : A → A → V} {m n : V → V} {b c : A} (hmn : ∀ x, m (n x) = n (m x))
    (hb : Realises T m b) (hc : Realises T n c) : n (T b c) = T b c := by
  rw [hb c, ← hmn, ← hc c]

theorem cross_ne {T : A → A → V} {m n : V → V} {b c : A}
    (hno : ∀ x, ¬ (m x = x ∧ n x = x)) (hb : Realises T m b) (hc : Realises T n c) :
    T b c ≠ T c c := by
  intro h
  apply hno (T c c)
  refine ⟨?_, (hc c).symm⟩
  rw [← hb c, h]

/-- The turns that close at x close at m x and at n x. -/
theorem stab_orbit {m n : V → V} (hmn : ∀ x, m (n x) = n (m x)) (i j : ℕ) (x : V)
    (h : m^[i] (n^[j] x) = x) : m^[i] (n^[j] (m x)) = m x ∧ m^[i] (n^[j] (n x)) = n x := by
  have cmn : Function.Commute m n := hmn
  constructor
  · have h1 : n^[j] (m x) = m (n^[j] x) := ((cmn.iterate_right j).eq x).symm
    rw [h1, ← Function.iterate_succ_apply, Function.iterate_succ_apply', h]
  · have h1 : n^[j] (n x) = n (n^[j] x) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have h2 : m^[i] (n (n^[j] x)) = n (m^[i] (n^[j] x)) := (cmn.iterate_left i).eq _
    rw [h1, h2, h]

/-! ### Examples -/

/-- One swap taken as both loops: neither closes after one turn, both together do. -/
theorem swap_pair : let m : Fin 2 → Fin 2 := fun x => x + 1
    (∀ x, m x ≠ x) ∧ (∀ x, m (m x) = x) := by decide

/-- Two swaps side by side: neither closes after one turn, nor both together. -/
theorem two_swaps : let m : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun x => (x.1 + 1, x.2)
    let n : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun x => (x.1, x.2 + 1)
    (∀ x, m (n x) = n (m x)) ∧ (∀ x, m x ≠ x) ∧ (∀ x, n x ≠ x) ∧ (∀ x, m (n x) ≠ x) ∧
      (∀ x, m (m x) = x) ∧ (∀ x, n (n x) = x) := by decide

/-- Two commuting loops, each with a section, without a common one. -/
theorem apart : let m : Fin 4 → Fin 4 := ![1, 0, 2, 3]
    let n : Fin 4 → Fin 4 := ![0, 1, 3, 2]
    (∀ x, m (n x) = n (m x)) ∧ (∃ x, m x = x) ∧ (∃ x, n x = x) ∧ ∀ x, ¬ (m x = x ∧ n x = x) := by
  decide

/-- Two loops with sections that do not commute: around the face between them (m, n, back by m,
back by n; both are their own inverses) nothing is left in place, and three times around returns. -/
theorem face_turn : let m : Fin 3 → Fin 3 := ![1, 0, 2]
    let n : Fin 3 → Fin 3 := ![0, 2, 1]
    let f : Fin 3 → Fin 3 := fun x => n (m (n (m x)))
    (∃ x, m x = x) ∧ (∃ x, n x = x) ∧ (∀ x, f x ≠ x) ∧ ∀ x, f (f (f x)) = x := by decide

end TwoLoops
