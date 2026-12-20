/-
  Lemma 5 of *The Global Form* (`notes/symmetry/global-form.md`) as a case of Proposition 2 of *Flat Squares: What a
  Product of Loops Keeps* (`notes/loops/flat-squares.md`).

  The factors are the hexagons of the voters, with an edge from each ranking to the next. The outcome of a rule moves on
  the triangle of the alternatives, and a step of a voter carries the step of the outcome, +1, 0 or −1 (`step`).

  * `flat_of_sp`: for a strategy-proof rule the squares are flat. This is the only property of the rule that is used.
  * `loop_sum`: the sum along a voter's loop is the winding `W3` of `GlobalFormSP.lean`.
  * `W3_step`: so by Proposition 2 (a) the winding of a voter does not change when another voter takes a step.
  * `closed_sum`: by Proposition 2 (b) the sum along any closed path of forward steps is the sum of the sums along what
    each voter walks in it. The staircase of Lemma 5 is such a path.

  `GlobalFormSP.lean` proves the lemma directly, without the general statement.
-/
module

public import Mathlib
public import Loops.FlatProducts
public import Symmetry.GlobalFormSP

@[expose] public section

open Finset Function GlobalForm GlobalFormSP

namespace FlatVoters

variable {ι : Type*} [DecidableEq ι] {G : (ι → Fin 6) → Fin 3}

/-- The edges of each hexagon: from a ranking to the next. -/
def Next (_ : ι) (k k' : Fin 6) : Prop := k' = k + 1

/-- The step of the outcome when voter i goes to v. -/
def step (G : (ι → Fin 6) → Fin 3) (i : ι) (s : ι → Fin 6) (v : Fin 6) : ℤ := d3 (G s) (G (update s i v))

lemma setS_one (i : ι) (k : Fin 6) (c : ι → Fin 6) : setS {i} k c = update c i k := by
  funext j
  by_cases h : j = i
  · subst h; simp [setS]
  · simp [setS, h]

lemma perm_step (hG : SP G) (s : ι → Fin 6) (i : ι) : Perm (s i) (G s) (G (update s i (s i + 1))) := by
  have := swap_step hG i s (s i)
  rwa [setS_one, setS_one, update_eq_self] at this

/-- The squares of a strategy-proof rule are flat. -/
theorem flat_of_sp (hG : SP G) : FlatProducts.Flat (V := fun _ : ι => Fin 6) Next (step G) := by
  intro s i j hij v w hv hw
  obtain rfl : v = s i + 1 := hv
  obtain rfl : w = s j + 1 := hw
  have h1 := perm_step hG (update s j (s j + 1)) i
  have h2 := perm_step hG (update s i (s i + 1)) j
  rw [update_of_ne hij] at h1
  rw [update_of_ne hij.symm] at h2
  have e := update_comm hij (s i + 1) (s j + 1) s
  unfold step
  rw [e] at h2 ⊢
  exact square_fin (s i) (s j) _ _ _ _ (perm_step hG s i) h1 (perm_step hG s j) h2

/-- Once around the hexagon of voter i. -/
def loop (i : ι) : List (Σ _ : ι, Fin 6) := [⟨i, 1⟩, ⟨i, 2⟩, ⟨i, 3⟩, ⟨i, 4⟩, ⟨i, 5⟩, ⟨i, 0⟩]

omit [DecidableEq ι] in
lemma loop_mem {i : ι} {x : Σ _ : ι, Fin 6} (h : x ∈ loop i) : x.1 = i := by
  simp only [loop, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h]

lemma loop_go (i : ι) (c : ι → Fin 6) :
    FlatProducts.go (V := fun _ : ι => Fin 6) (update c i 0) (loop i) = update c i 0 := by
  simp [loop, FlatProducts.go]

lemma loop_valid (i : ι) (c : ι → Fin 6) :
    FlatProducts.Valid (V := fun _ : ι => Fin 6) Next (update c i 0) (loop i) := by
  simp [loop, FlatProducts.Valid, Next]

lemma loop_sum (i : ι) (c : ι → Fin 6) :
    FlatProducts.sum (V := fun _ : ι => Fin 6) (step G) (update c i 0) (loop i) = W3 G {i} c := by
  simp only [loop, FlatProducts.sum, step, update_idem, W3, wind3, setS_one, add_zero]
  ring

/-- **Lemma 5 (invariance)** from Proposition 2 (a): the winding of a voter does not change when another voter takes a
step. -/
theorem W3_step (hG : SP G) {i j : ι} (hij : i ≠ j) (c : ι → Fin 6) :
    W3 G {i} (update c j (c j + 1)) = W3 G {i} c := by
  have h := (FlatProducts.context (flat_of_sp hG) (l := loop i) (j := j) (w := c j + 1)
    (fun x hx => by rw [loop_mem hx]; exact hij) (loop_valid i c) (loop_go i c)
    (by rw [update_of_ne hij.symm]; rfl)).1
  rwa [update_comm hij, loop_sum, loop_sum] at h

/-- **Lemma 5 (sum)** from Proposition 2 (b): along a closed path of forward steps the outcome winds as much as along
the walks of the single voters together. -/
theorem closed_sum [Fintype ι] (hG : SP G) {s : ι → Fin 6} {l : List (Σ _ : ι, Fin 6)}
    (hv : FlatProducts.Valid (V := fun _ : ι => Fin 6) Next s l)
    (hc : FlatProducts.go (V := fun _ : ι => Fin 6) s l = s) :
    FlatProducts.sum (V := fun _ : ι => Fin 6) (step G) s l =
      ∑ i, FlatProducts.sum (V := fun _ : ι => Fin 6) (step G) s (FlatProducts.part (fun j => decide (j = i)) l) :=
  FlatProducts.sum_factors (flat_of_sp hG) hv hc univ fun _ _ => mem_univ _

end FlatVoters
