/-
  The noncontextual fraction with channels at the root and copies elsewhere: *Flat Squares: What a Product of
  Loops Keeps* (`notes/loops/flat-squares.md`, Section 4, Proposition 4 (e)).

  A system has finitely many places W, and every step c carries the value at `src c` to the value at `tgt c`: as a
  copy, by the channel M or by the channel N. The copies join all places, so the model has the same lottery π at
  every place, and its table at the step c is π(a) K c a b. The noncontextual fraction is the largest weight of a
  weighting of the global assignments below all tables.

  * `fraction`: the fraction is Σ_x π(x) min(M(x, x), N(x, x)). With N = M it is that of one loop, Σ_x π(x) M(x, x)
    (`fraction_one`).
  * `bounds`: f₁ + f₂ − 1 ≤ f ≤ min(f₁, f₂).
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace CopiesFraction

variable {W V C : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {src tgt : C → W} {π : V → ℝ} {M N : V → V → ℝ}

/-- The copy. -/
def copy (a b : V) : ℝ := if b = a then 1 else 0

/-- A weighting of the assignments that is below the model on every step. -/
def Below (src tgt : C → W) (K : C → V → V → ℝ) (π : V → ℝ) (ν : (W → V) → ℝ) : Prop :=
  (∀ g, 0 ≤ ν g) ∧ ∀ c a b, (∑ g, if g (src c) = a ∧ g (tgt c) = b then ν g else 0) ≤ π a * K c a b

/-- Two places joined by a copy. -/
def Adj (src tgt : C → W) (K : C → V → V → ℝ) (u v : W) : Prop :=
  ∃ c, K c = copy ∧ ((src c = u ∧ tgt c = v) ∨ (src c = v ∧ tgt c = u))

/-- **Proposition 4 (e).** -/
theorem fraction {K : C → V → V → ℝ} (hπ : ∀ a, 0 ≤ π a) (hM : ∀ a b, 0 ≤ M a b) (hN : ∀ a b, 0 ≤ N a b)
    (hM1 : ∀ a, M a a ≤ 1) (hK : ∀ c, K c = copy ∨ K c = M ∨ K c = N) (cM : ∃ c, K c = M) (cN : ∃ c, K c = N)
    {o : W} (hcon : ∀ w, Relation.ReflTransGen (Adj src tgt K) o w) :
    IsGreatest {m | ∃ ν, Below src tgt K π ν ∧ ∑ g, ν g = m} (∑ x, π x * min (M x x) (N x x)) := by
  have inj : ∀ {x y : V}, (fun _ : W => x) = (fun _ => y) → x = y := fun h => congrFun h o
  have hmin : ∀ x, 0 ≤ π x * min (M x x) (N x x) := fun x => mul_nonneg (hπ x) (le_min (hM x x) (hN x x))
  constructor
  · -- the weight of x on the assignment that is x everywhere
    let ν : (W → V) → ℝ := fun g => ∑ x, if g = (fun _ => x) then π x * min (M x x) (N x x) else 0
    have hν : ∀ φ : (W → V) → ℝ, ∑ g, φ g * ν g = ∑ x, φ (fun _ => x) * (π x * min (M x x) (N x x)) := fun φ => by
      simp only [ν, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by simp
    refine ⟨ν, ⟨fun g => sum_nonneg fun x _ => by split_ifs; exacts [hmin x, le_rfl], fun c a b => ?_⟩, ?_⟩
    · have e := hν fun g => if g (src c) = a ∧ g (tgt c) = b then 1 else 0
      simp only [ite_mul, one_mul, zero_mul] at e
      rw [e]
      have hKc : 0 ≤ K c a b := by
        rcases hK c with h | h | h <;> rw [h]
        · unfold copy; split_ifs <;> norm_num
        · exact hM a b
        · exact hN a b
      by_cases hab : a = b
      · subst hab
        simp only [and_self, sum_ite_eq', mem_univ, ite_true]
        refine mul_le_mul_of_nonneg_left ?_ (hπ a)
        rcases hK c with h | h | h <;> rw [h]
        · simpa [copy] using Or.inl (hM1 a)
        · exact min_le_left _ _
        · exact min_le_right _ _
      · rw [sum_eq_zero fun x _ => ite_eq_right fun h => hab (h.1.symm.trans h.2)]
        exact mul_nonneg (hπ a) hKc
    · simpa using hν fun _ => 1
  · rintro _ ⟨ν, ⟨hν0, hν⟩, rfl⟩
    -- the copies leave weight on the constant assignments only
    have supp : ∀ g, ν g ≠ 0 → g = fun _ => g o := fun g hg => by
      funext w
      induction hcon w with
      | refl => rfl
      | tail _ h ih =>
        obtain ⟨c, hc, h⟩ := h
        have same : g (tgt c) = g (src c) := by
          by_contra hne
          have h1 := hν c (g (src c)) (g (tgt c))
          rw [hc] at h1
          unfold copy at h1
          rw [ite_eq_right hne, mul_zero] at h1
          have h2 := single_le_sum
            (f := fun g' => if g' (src c) = g (src c) ∧ g' (tgt c) = g (tgt c) then ν g' else 0)
            (fun g' _ => by split_ifs; exacts [hν0 g', le_rfl]) (mem_univ g)
          simp only [and_self, ite_true] at h2
          exact hg (le_antisymm (h2.trans h1) (hν0 g))
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [same, ih]
        · rw [← same, ih]
    have e : ∑ g, ν g = ∑ x, ν fun _ => x := by
      have h1 : ∀ g, ν g = ∑ x, if g = (fun _ => x) then ν g else 0 := fun g => by
        by_cases hg : ν g = 0
        · simp [hg]
        · have hc := supp g hg
          rw [sum_eq_single (g o)]
          · rw [ite_eq_left hc]
          · intro x _ hx
            exact ite_eq_right fun h => hx (inj (hc.symm.trans h)).symm
          · intro h; exact absurd (mem_univ _) h
      rw [sum_congr rfl fun g _ => h1 g, sum_comm]
      exact sum_congr rfl fun x _ => by simp
    have le : ∀ c x, (ν fun _ => x) ≤ π x * K c x x := fun c x => by
      have h2 := single_le_sum (f := fun g' : W → V => if g' (src c) = x ∧ g' (tgt c) = x then ν g' else 0)
        (fun g' _ => by split_ifs; exacts [hν0 g', le_rfl]) (mem_univ fun _ => x)
      simp only [and_self, ite_true] at h2
      exact h2.trans (hν c x x)
    obtain ⟨c, hc⟩ := cM
    obtain ⟨d, hd⟩ := cN
    rw [e]
    refine sum_le_sum fun x _ => ?_
    rw [mul_min_of_nonneg _ _ (hπ x)]
    exact le_min (hc ▸ le c x) (hd ▸ le d x)

/-- One loop with a channel at the root. -/
theorem fraction_one {K : C → V → V → ℝ} (hπ : ∀ a, 0 ≤ π a) (hM : ∀ a b, 0 ≤ M a b) (hM1 : ∀ a, M a a ≤ 1)
    (hK : ∀ c, K c = copy ∨ K c = M) (cM : ∃ c, K c = M) {o : W}
    (hcon : ∀ w, Relation.ReflTransGen (Adj src tgt K) o w) :
    IsGreatest {m | ∃ ν, Below src tgt K π ν ∧ ∑ g, ν g = m} (∑ x, π x * M x x) := by
  simpa using fraction hπ hM hM hM1 (fun c => (hK c).imp_right Or.inl) cM cM hcon

omit [DecidableEq V] in
/-- **The bounds of (d) hold**: f₁ + f₂ − 1 ≤ f ≤ min(f₁, f₂). -/
theorem bounds (hπ : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (hM1 : ∀ a, M a a ≤ 1) (hN1 : ∀ a, N a a ≤ 1) :
    ∑ x, π x * M x x + ∑ x, π x * N x x - 1 ≤ ∑ x, π x * min (M x x) (N x x) ∧
      ∑ x, π x * min (M x x) (N x x) ≤ min (∑ x, π x * M x x) (∑ x, π x * N x x) := by
  refine ⟨?_, le_min (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hπ x))
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hπ x))⟩
  rw [← hπ1, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have h : M x x + N x x - 1 ≤ min (M x x) (N x x) := le_min (by linarith [hN1 x]) (by linarith [hM1 x])
  linarith [mul_le_mul_of_nonneg_left h (hπ x)]

end CopiesFraction
