module

public import Mathlib
public import Loops.LoopsInSystems

@[expose] public section

/-!
# A loop placed in time

The statements of Sections 1 to 3 of the working note *Runs, Models and Grounds of a Loop*
(`notes/loops/runs-models-grounds.md`).

A loop of contexts enters through its monodromy `M : V → V → Prop`, as in `LoopsInSystems.lean`.
A *run* is a sequence of values in which each is allowed by `M` after the one before: the loop
unrolled along the stages of a process.

* `exists_run_iff` (Proposition 1(a)): a run exists exactly when the loop can be run.
* `rest_iff_section` (Proposition 1(b)): a run that stays at one value exists exactly when the
  loop has a section.
* `no_rest` (Proposition 1(b)): in a loop without section no run has two equal consecutive
  stages.
* `exists_returning_run` (Proposition 1(c)): on a finite set of values a loop that can be run has
  a run that returns to its start.
* `run_of_move`, `move_returns_iff` (Proposition 1(d)): with the single move of a group acting
  freely, the run from any value returns after `k` stages exactly when the order of the move
  divides `k`.
* `tower_iff_runs` (Proposition 2): a tower of rows, each a step further than the one before, is
  a run at every input.
* `play_rest_iff` (Theorem 3): a play in which each side answers the other's last move is at rest
  exactly at a pair of mutual best replies.
* `count_shift` (Proposition 4): along any sequence, the number of the first `N` stages with a
  given value and the number of the next `N` (one stage later) differ by what the first and the
  last stage contribute; so the averages of a run are moved by one step at two values at most,
  by `1 / N` each.
-/

namespace LoopInTime

open LoopsInSystems

variable {V : Type*}

/-- A run of the loop: each stage is allowed after the one before. -/
def Run (M : V → V → Prop) (x : ℕ → V) : Prop := ∀ t, M (x t) (x (t + 1))

/-- **Proposition 1(a).** A run exists exactly when the loop can be run. -/
theorem exists_run_iff (M : V → V → Prop) : (∃ x, Run M x) ↔ Runnable M := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Set.range x, ⟨x 0, 0, rfl⟩, by rintro _ ⟨t, rfl⟩; exact ⟨x (t + 1), ⟨t + 1, rfl⟩, hx t⟩⟩
  · rintro ⟨S, ⟨a0, ha0⟩, hs⟩
    classical
    let succ : S → S := fun a => ⟨(hs a a.2).choose, (hs a a.2).choose_spec.1⟩
    refine ⟨fun t => (succ^[t] ⟨a0, ha0⟩ : S), fun t => ?_⟩
    show M (succ^[t] ⟨a0, ha0⟩ : S) (succ^[t + 1] ⟨a0, ha0⟩ : S)
    rw [Function.iterate_succ_apply']
    exact (hs _ (succ^[t] ⟨a0, ha0⟩ : S).2).choose_spec.2

/-- **Proposition 1(b).** A run at rest exists exactly when the loop has a section. -/
theorem rest_iff_section (M : V → V → Prop) :
    (∃ x, Run M x ∧ ∀ t, x t = x 0) ↔ ∃ v, M v v := by
  constructor
  · rintro ⟨x, hx, hc⟩
    have h := hx 0
    rw [hc 1] at h
    exact ⟨x 0, h⟩
  · rintro ⟨v, hv⟩
    exact ⟨fun _ => v, fun _ => hv, fun _ => rfl⟩

/-- In a loop without section a run never stays where it is, at any stage. -/
theorem no_rest {M : V → V → Prop} (hM : ¬ ∃ v, M v v) {x : ℕ → V} (hx : Run M x) (t : ℕ) :
    x (t + 1) ≠ x t := by
  intro h
  have := hx t
  rw [h] at this
  exact hM ⟨x t, this⟩

/-- **Proposition 1(c).** On a finite set of values, a loop that can be run has a run that
returns to its start: a section on a finite cover, read as a period in time. -/
theorem exists_returning_run [Finite V] {M : V → V → Prop} (h : Runnable M) :
    ∃ v, Relation.TransGen M v v :=
  cycle_of_runnable h

section Move

variable {G : Type*} [Group G] [MulAction G V]

/-- With a single move `h`, the run from `v` is `v, h • v, h² • v, …`. -/
theorem run_of_move (h : G) (v : V) : Run (fun x y => y = h • x) (fun t => h ^ t • v) := by
  intro t
  show h ^ (t + 1) • v = h • h ^ t • v
  rw [pow_succ', mul_smul]

/-- **Proposition 1(d).** If the group acts freely, the run of a single move returns after `k`
stages exactly when the order of the move divides `k`. -/
theorem move_returns_iff (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (h : G) (v : V) (k : ℕ) :
    h ^ k • v = v ↔ orderOf h ∣ k := by
  constructor
  · intro hk
    exact orderOf_dvd_of_pow_eq_one (hfree _ _ hk)
  · intro hk
    rw [orderOf_dvd_iff_pow_eq_one.mp hk, one_smul]

end Move

/-- **Proposition 2.** A tower of rows, each one step further than the one before at every
input, is the same as a run at every input. -/
theorem tower_iff_runs {A : Type*} (M : V → V → Prop) (r : ℕ → A → V) :
    (∀ n a, M (r n a) (r (n + 1) a)) ↔ ∀ a, Run M (fun n => r n a) :=
  ⟨fun h a n => h n a, fun h n a => h a n⟩

/-! ## Theorem 3: a play in time -/

section Play

variable {B C : Type*}

/-- A play in which each side answers the other's last move with a best reply. -/
def Play (BR₁ : C → B → Prop) (BR₂ : B → C → Prop) (b : ℕ → B) (c : ℕ → C) : Prop :=
  ∀ t, BR₁ (c t) (b (t + 1)) ∧ BR₂ (b t) (c (t + 1))

/-- **Theorem 3.** A play at rest exists exactly at a pair of mutual best replies: a section of
the loop of the two edges, with no condition on the other answers the opponent might give. -/
theorem play_rest_iff (BR₁ : C → B → Prop) (BR₂ : B → C → Prop) :
    (∃ b c, Play BR₁ BR₂ b c ∧ (∀ t, b t = b 0) ∧ ∀ t, c t = c 0) ↔
      ∃ b₀ c₀, BR₁ c₀ b₀ ∧ BR₂ b₀ c₀ := by
  constructor
  · rintro ⟨b, c, hp, hb, hc⟩
    have h := hp 0
    rw [hb 1, hc 1] at h
    exact ⟨b 0, c 0, h⟩
  · rintro ⟨b₀, c₀, h⟩
    exact ⟨fun _ => b₀, fun _ => c₀, fun _ => h, fun _ => rfl, fun _ => rfl⟩

/-- From any start a play exists if every move has a best reply: a state at every stage. -/
theorem exists_play (BR₁ : C → B → Prop) (BR₂ : B → C → Prop)
    (h₁ : ∀ c, ∃ b, BR₁ c b) (h₂ : ∀ b, ∃ c, BR₂ b c) (b₀ : B) (c₀ : C) :
    ∃ b c, Play BR₁ BR₂ b c ∧ b 0 = b₀ ∧ c 0 = c₀ := by
  classical
  choose f hf using h₁
  choose g hg using h₂
  let s : ℕ → B × C := fun t => (fun p : B × C => (f p.2, g p.1))^[t] (b₀, c₀)
  refine ⟨fun t => (s t).1, fun t => (s t).2, fun t => ?_, rfl, rfl⟩
  have hs : s (t + 1) = (f (s t).2, g (s t).1) := by
    show (fun p : B × C => (f p.2, g p.1))^[t + 1] (b₀, c₀) = _
    rw [Function.iterate_succ_apply']
  show BR₁ (s t).2 (s (t + 1)).1 ∧ BR₂ (s t).1 (s (t + 1)).2
  rw [hs]
  exact ⟨hf _, hg _⟩

end Play

/-! ## Proposition 4: averages along a run -/

/-- **Proposition 4.** Along any sequence, counting a value `v` among the stages `1, …, N` and
among the stages `0, …, N - 1` gives numbers that differ only by what the stages `0` and `N`
contribute. -/
theorem count_shift [DecidableEq V] (x : ℕ → V) (v : V) (N : ℕ) :
    ((Finset.range N).filter (fun t => x (t + 1) = v)).card + (if x 0 = v then 1 else 0)
      = ((Finset.range N).filter (fun t => x t = v)).card + (if x N = v then 1 else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases h1 : x (N + 1) = v <;> by_cases h2 : x N = v <;>
      simp [h1, h2] at ih ⊢ <;> omega

end LoopInTime
