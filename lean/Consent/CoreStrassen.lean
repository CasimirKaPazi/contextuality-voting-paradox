/-
  Part 3 of the proposition on safe agreements of *CORE and the Formal Results*
  (`notes/consent/core-connection.md`, Section 3f), with Strassen's theorem as a
  hypothesis.

  Setting as in `CoreDraw.lean`, Section 3f: outcomes are finitely many points
  `pos x` of a real vector space, and every reached group agrees on a safe
  lottery or calls (`hsafe`). Strassen's theorem for finitely supported
  lotteries (`StrassenFin`, a hypothesis here, proved in `Strassen.lean`):
  if every concave utility weakly prefers L to M, there is a joint law π of a
  pair (A, B) with A distributed as L, B as M and E[B | A] = A.

  * `part3`: the outcome law from a reached group S is realised as
    E[p_D | Z], with D a member of S drawn uniformly, as the participant left
    last is (`CoreDraw.last_uniform`), and Z the outcome: there is a joint law
    of (Z, D) with Z distributed as the outcome, D uniform on S, and the
    expected ideal of D given Z = x equal to the point of x. By part 1
    (`CoreDraw.safe_ge_endowment`) and Strassen's theorem.
  * `full_information`, `no_information`: the two extremes. If Z reveals D,
    the outcome is the random ballot; if Z is constant, it is the point at
    the mean of the ideals, the mean rule.
-/

module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset CoreDraw

namespace CoreStrassen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Strassen's theorem for finitely supported lotteries** (the hypothesis):
    if every concave utility weakly prefers the lottery L (weights at the
    points `a`) to M (weights at the points `b`), there is a coupling π of L
    and M under which the conditional mean of B given A is A. -/
def StrassenFin (E : Type*) [AddCommGroup E] [Module ℝ E] : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (a : X → E) (b : Y → E) (L : X → ℝ) (M : Y → ℝ),
    (∀ x, 0 ≤ L x) → ∑ x, L x = 1 → (∀ y, 0 ≤ M y) → ∑ y, M y = 1 →
    (∀ u : E → ℝ, ConcaveOn ℝ Set.univ u → ∑ y, M y * u (b y) ≤ ∑ x, L x * u (a x)) →
    ∃ π : X → Y → ℝ, (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = L x) ∧ (∀ y, ∑ x, π x y = M y) ∧
      ∀ x, ∑ y, π x y • b y = L x • a x

variable {V X : Type} [DecidableEq V] [Fintype X]

/-- **Part 3.** Under safe behaviour, the outcome law from a reached group S is
    E[p_D | Z]: a joint law of the outcome Z and a uniformly drawn member D of
    S, with the expected ideal of D given Z = x the point of x. -/
theorem part3 (hS : StrassenFin E) (pos : X → E) (ideal : V → X) (R : Finset V → X → ℝ)
    (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hsafe : ∀ f : E → ℝ, ConcaveOn ℝ Set.univ f → ∀ S : Finset V, 2 ≤ S.card →
      avg S (fun k => eu (R (S.erase k)) (fun x => f (pos x))) ≤ eu (R S) (fun x => f (pos x)))
    (S : Finset V) (hne : S.Nonempty) :
    ∃ π : X → S → ℝ, (∀ x k, 0 ≤ π x k) ∧ (∀ x, ∑ k, π x k = R S x) ∧
      (∀ k, ∑ x, π x k = (S.card : ℝ)⁻¹) ∧
      ∀ x, ∑ k, π x k • pos (ideal k) = R S x • pos x := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  refine hS X S pos (fun k => pos (ideal k)) (R S) (fun _ => (S.card : ℝ)⁻¹) (hR0 S) (hR1 S)
    (fun _ => inv_nonneg.mpr hc.le) ?_ fun u hu => ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  · have := safe_ge_endowment pos ideal R h1 hsafe hu S hne
    unfold avg eu at this
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S] at this
    exact this

omit [DecidableEq V] [Fintype X] in
/-- **Full information**: if Z reveals D, the outcome is the random ballot. -/
theorem full_information (pos : X → E) (ideal : V → X) (S : Finset V) [DecidableEq X] :
    let π : X → S → ℝ := fun x k => if ideal k = x then (S.card : ℝ)⁻¹ else 0
    (∀ x, ∑ k, π x k = avg S fun k => if ideal k = x then 1 else 0) ∧
      ∀ x, ∑ k, π x k • pos (ideal k) = (avg S fun k => if ideal k = x then 1 else 0) • pos x := by
  intro π
  have hπ : ∀ x, ∑ k, π x k = avg S fun k => if ideal k = x then 1 else 0 := fun x => by
    simp only [π, avg, Finset.mul_sum]
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  refine ⟨hπ, fun x => ?_⟩
  rw [← hπ x, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by simp only [π]; split_ifs with h <;> simp [h]

omit [DecidableEq V] in
/-- **No information**: if Z is constant, the outcome is the point at the mean
    of the members' ideals, the mean rule. -/
theorem no_information (pos : X → E) (ideal : V → X) (S : Finset V) [DecidableEq X] (x₀ : X) :
    let π : X → S → ℝ := fun x _ => if x = x₀ then (S.card : ℝ)⁻¹ else 0
    (∀ k, ∑ x, π x k = (S.card : ℝ)⁻¹) ∧
      ∑ k, π x₀ k • pos (ideal k) = mean S fun k => pos (ideal k) := by
  intro π
  refine ⟨fun k => by simp [π], ?_⟩
  simp only [π, ite_true, mean]
  rw [← Finset.smul_sum, ← Finset.sum_coe_sort S]

end CoreStrassen
