/-
  Examples of *Equality of Voters and Alternatives*
  (`notes/equality-of-voters-and-alternatives.md`, Sections 4, 6 and 7), as
  finite checks.

  * `tie6`, Section 6: three voters with equal ranks, a = c > b = d,
    b > a > d > c and d > c > b > a, together with any fourth ballot, with
    any equal ranks, have two different maximal lotteries: no single ballot
    settles this tie. Any levels compress to levels below 4 with the same
    comparisons (`compress`), and for the 256 such ballots two maximal
    lotteries, found by vertex enumeration, are data checked in the kernel
    (`certs`, `check`). The note counts 75 ballots, the rankings with equal
    ranks; the check runs over all 256 level vectors, which give the same
    margins.
  * `maxL_G4`, `half_not_max`, `best_G4`, Section 4: with a tying b, a
    beating c by 2 and c beating b by 4, the maximal lotteries put nothing
    on c and need π(a) ≥ 2 π(b); one half each to a and b is not among them,
    and the best maximal lottery of a voter b > a > c is (2/3, 1/3, 0), of a
    voter a > b > c it is a.
  * `score_adjacent`, Section 7: candidates adjacent in the order of every
    score ballot need not be clones: a wins 15 to 13, and x′ next to x wins
    with 22.
  * `uniform_not_clones`, Section 7: with ties broken by the uniform lottery
    over the score winners, two tied candidates get one half each, and once
    one is cloned the clones get two thirds.
  * `star_not_clones`, Section 7: under STAR, a wins the runoff against x
    three to two; with x replaced by two clones, both clones have larger
    totals than a, which is then not in the runoff.

  Not here: the other examples of Sections 4, 6 and 9 (the six candidates of
  Section 6, ranked pairs with seven voters, Schulze with clones, Split
  Cycle), which need the complete rules on profiles.
-/

module

public import Mathlib
public import Schulze
public import MaximalLotteries
public import ScoreVoting

@[expose] public section

open Finset

namespace EqualityExamples

open ClonesMaximal

/-! ### Section 6: a tie that no single ballot settles -/

section Tie6

/-- The three voters, as levels (smaller is higher) of the candidates
    a, b, c, d: a = c > b = d; b > a > d > c; d > c > b > a. -/
def v₁ : Fin 4 → ℕ := ![0, 1, 0, 1]
def v₂ : Fin 4 → ℕ := ![1, 0, 3, 2]
def v₃ : Fin 4 → ℕ := ![3, 2, 1, 0]

/-- The margins of the three voters and a fourth ballot r. -/
def marg4 (r : Fin 4 → ℕ) (u v : Fin 4) : ℤ :=
  Schulze.ballot v₁ u v + Schulze.ballot v₂ u v + Schulze.ballot v₃ u v + Schulze.ballot r u v

/-- Two maximal lotteries, times 6, for each fourth ballot with levels below
    4, indexed by 64 r(a) + 16 r(b) + 4 r(c) + r(d) (found by vertex
    enumeration; here only data). -/
def certs : List ((Fin 4 → ℤ) × (Fin 4 → ℤ)) := [
  (![0,3,0,3], ![3,0,3,0]),
  (![0,0,6,0], ![3,0,3,0]),
  (![0,0,6,0], ![3,0,3,0]),
  (![0,0,6,0], ![3,0,3,0]),
  (![0,3,0,3], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,3,0,3], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,3,0,3], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![3,0,3,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![3,0,3,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![2,4,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![3,0,3,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![0,0,0,6], ![0,3,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,2,4,0], ![0,6,0,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,3,0,3], ![3,0,3,0]),
  (![0,0,6,0], ![3,0,3,0]),
  (![0,0,6,0], ![3,0,3,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,3,0,3], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,3,0,3], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![3,0,3,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![0,6,0,0], ![6,0,0,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![3,0,3,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![4,2,0,0], ![6,0,0,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![0,0,0,6], ![0,3,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,3,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,3,0,3], ![3,0,3,0]),
  (![0,0,6,0], ![3,0,3,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,3,0,3], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![4,0,0,2]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,4,2], ![0,0,6,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![3,0,3,0], ![6,0,0,0]),
  (![0,0,6,0], ![6,0,0,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![0,0,0,6], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![3,3,0,0], ![6,0,0,0]),
  (![0,0,0,6], ![0,3,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,2,4], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,3,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,6,0], ![0,6,0,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,4,2,0], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,3,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![2,0,0,4]),
  (![0,0,0,6], ![0,6,0,0]),
  (![0,3,3,0], ![0,6,0,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![0,0,6,0]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,3,3], ![0,0,6,0]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,0,0,6], ![3,0,0,3]),
  (![0,3,0,3], ![3,0,3,0])]

/-- π, times 6, is a maximal lottery for the margins G. -/
def IsMax6 (G : Fin 4 → Fin 4 → ℤ) (π : Fin 4 → ℤ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 6 ∧ ∀ b, 0 ≤ ∑ a, π a * G a b

instance (G : Fin 4 → Fin 4 → ℤ) (π : Fin 4 → ℤ) : Decidable (IsMax6 G π) := by
  unfold IsMax6; infer_instance

def code (g : Fin 4 → Fin 4) : ℕ := 64 * g 0 + 16 * g 1 + 4 * g 2 + g 3

/-- The check: for every fourth ballot with levels below 4, two different
    maximal lotteries. -/
lemma check : ∀ g : Fin 4 → Fin 4,
    (certs.getD (code g) (0, 0)).1 ≠ (certs.getD (code g) (0, 0)).2 ∧
    IsMax6 (marg4 fun i => g i) (certs.getD (code g) (0, 0)).1 ∧
    IsMax6 (marg4 fun i => g i) (certs.getD (code g) (0, 0)).2 := by
  decide +kernel

/-- Any levels compress to levels below 4 with the same comparisons. -/
lemma compress (r : Fin 4 → ℕ) : ∃ g : Fin 4 → Fin 4, ∀ u v, (r u < r v ↔ g u < g v) := by
  let c : Fin 4 → ℕ := fun u => (univ.filter fun w => r w < r u).card
  have hc : ∀ u, c u < 4 := by
    intro u
    have : (univ.filter fun w => r w < r u) ⊂ univ :=
      ⟨subset_univ _, fun h => by simpa using h (mem_univ u)⟩
    simpa using card_lt_card this
  have hmono : ∀ u v, r u < r v → c u < c v := by
    intro u v h
    apply card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢; omega
    · have := hsub (show u ∈ univ.filter (fun w => r w < r v) by simp [h])
      simp at this
  refine ⟨fun u => ⟨c u, hc u⟩, fun u v => ⟨fun h => hmono u v h, fun h => ?_⟩⟩
  by_contra hn
  push Not at hn
  rcases lt_or_eq_of_le hn with h' | h'
  · have := hmono v u h'
    simp only [Fin.lt_def] at h
    omega
  · have : c u = c v := by simp only [c, h']
    simp only [Fin.lt_def] at h
    omega

/-- **The tie of Section 6.** For every fourth ballot r, with any equal
    ranks, the three voters and r have two different maximal lotteries: no
    single ballot settles this tie. -/
theorem tie6 (r : Fin 4 → ℕ) : ∃ π σ : Fin 4 → ℝ, π ≠ σ ∧
    IsMaxL (fun u v => (marg4 r u v : ℝ)) π ∧ IsMaxL (fun u v => (marg4 r u v : ℝ)) σ := by
  obtain ⟨g, hg⟩ := compress r
  have hm : marg4 r = marg4 fun i => g i := by
    funext u v
    simp only [marg4, Schulze.ballot, hg u v, hg v u, Fin.lt_def]
  obtain ⟨hne, hp, hq⟩ := check g
  set p := (certs.getD (code g) (0, 0)).1
  set q := (certs.getD (code g) (0, 0)).2
  have toMax : ∀ x : Fin 4 → ℤ, IsMax6 (marg4 fun i => g i) x →
      IsMaxL (fun u v => (marg4 r u v : ℝ)) (fun a => (x a : ℝ) / 6) := by
    intro x ⟨h0, h1, h2⟩
    refine ⟨fun a => by have := h0 a; positivity, ?_, fun b => ?_⟩
    · rw [← sum_div]; exact_mod_cast (by rw [← Int.cast_sum, h1]; norm_num : (∑ a, (x a : ℝ)) / 6 = 1)
    · rw [hm]
      have := h2 b
      have h' : (0 : ℝ) ≤ ∑ a, (x a : ℝ) * (marg4 (fun i => g i) a b : ℝ) := by exact_mod_cast this
      have : ∑ a, (x a : ℝ) / 6 * (marg4 (fun i => g i) a b : ℝ) =
          (∑ a, (x a : ℝ) * (marg4 (fun i => g i) a b : ℝ)) / 6 := by
        rw [sum_div]; exact sum_congr rfl fun a _ => by ring
      rw [this]; positivity
  refine ⟨_, _, fun h => hne ?_, toMax p hp, toMax q hq⟩
  funext a
  have := congrFun h a
  have : (p a : ℝ) = q a := by linarith
  exact_mod_cast this

end Tie6

/-! ### Section 4: a tie-breaker that leaves the maximal lotteries -/

section Sec4

open MaximalLotteries

/-- a ties b, a beats c by 2, c beats b by 4 (candidates a, b, c = 0, 1, 2). -/
def G4 : Fin 3 → Fin 3 → ℝ := ![![0, 0, 2], ![0, 0, -4], ![-2, 4, 0]]

/-- The maximal lotteries put nothing on c and need π(a) ≥ 2 π(b). -/
theorem maxL_G4 (π : Fin 3 → ℝ) :
    IsMaxL G4 π ↔ (∀ x, 0 ≤ π x) ∧ π 0 + π 1 = 1 ∧ π 2 = 0 ∧ 2 * π 1 ≤ π 0 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have ha := h2 0; have hc := h2 2
    simp [Fin.sum_univ_three, G4] at ha hc h1
    have := h0 2
    refine ⟨h0, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, by simp [Fin.sum_univ_three]; linarith, fun y => ?_⟩
    fin_cases y
    · simp [Fin.sum_univ_three, G4, h2]
    · simp [Fin.sum_univ_three, G4, h2]
    · simp [Fin.sum_univ_three, G4, h2]; linarith [h0 0, h0 1]

/-- A random voter's favourite among a and b, at a profile where half the
    voters prefer each, gives one half each: outside the maximal
    lotteries. -/
theorem half_not_max : ¬ IsMaxL G4 ![1 / 2, 1 / 2, 0] := by
  rw [maxL_G4]
  rintro ⟨-, -, -, h⟩
  norm_num at h

/-- The best maximal lottery of a voter b > a > c is (2/3, 1/3, 0); of a
    voter a > b > c it is a. -/
theorem best_G4 :
    LexBest true ![1, 0, 2] (maxSet G4) ![2 / 3, 1 / 3, 0] ∧
      LexBest true ![0, 1, 2] (maxSet G4) ![1, 0, 0] := by
  constructor
  · refine ⟨(maxL_G4 _).2 ⟨fun x => by fin_cases x <;> norm_num, by norm_num, rfl, by norm_num⟩, ?_⟩
    rintro σ hσ ⟨c, hagr, hb⟩
    obtain ⟨h0, h1, h2, h3⟩ := (maxL_G4 σ).1 hσ
    simp only [Better, ↓reduceIte] at hb
    fin_cases c
    · have := hagr 1 (by decide); simp at this hb; linarith
    · simp at hb; linarith
    · simp at hb; linarith
  · refine ⟨(maxL_G4 _).2 ⟨fun x => by fin_cases x <;> norm_num, by norm_num, rfl, by norm_num⟩, ?_⟩
    rintro σ hσ ⟨c, hagr, hb⟩
    obtain ⟨h0, h1, h2, h3⟩ := (maxL_G4 σ).1 hσ
    simp only [Better, ↓reduceIte] at hb
    fin_cases c
    · simp at hb; linarith [h0 1]
    · have := hagr 0 (by decide); simp at this hb; linarith
    · simp at hb; linarith

end Sec4

/-! ### Section 7: score ballots -/

section Sec7

open ScoreVoting

/-- Three voters score a 5 and x 1, two score x 5 and a 0 (a, x = 0, 1). -/
def pS : Multiset (Ballot (Fin 2)) := {![5, 1], ![5, 1], ![5, 1], ![0, 5], ![0, 5]}

/-- x′ next to x on every ballot, with 4 from the first three voters and 5
    from the other two (x′ = 2). -/
def pS' : Multiset (Ballot (Fin 3)) :=
  {![5, 1, 4], ![5, 1, 4], ![5, 1, 4], ![0, 5, 5], ![0, 5, 5]}

/-- **Adjacent candidates that are not clones.** a wins with 15 to 13; with
    x′ added next to x, x′ wins with 22. The two are not clones: removing
    one or the other leaves different profiles. -/
theorem score_adjacent :
    tot pS 0 = 15 ∧ tot pS 1 = 13 ∧ winners pS = {0} ∧ tot pS' 2 = 22 ∧ winners pS' = {2} ∧
      ∃ b ∈ pS', b 1 ≠ b 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨![5, 1, 4], by decide, by decide⟩⟩

/-- Two voters, one approving a, one approving b; and a cloned. -/
def pU : Multiset (Ballot (Fin 2)) := {![1, 0], ![0, 1]}
def pU' : Multiset (Ballot (Fin 3)) := {![1, 0, 1], ![0, 1, 0]}

/-- **Ties broken by the uniform lottery over the winners are not
    independent of clones.** a and b tie and get one half each; with a
    replaced by two clones, the clones get two thirds. -/
theorem uniform_not_clones :
    winners pU = {0, 1} ∧ unif (winners pU) 0 = 1 / 2 ∧ winners pU' = univ ∧
      unif (winners pU') 0 + unif (winners pU') 2 = 2 / 3 := by
  have h1 : winners pU = {0, 1} := by decide
  have h2 : winners pU' = univ := by decide
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [h1]; norm_num [unif]
  · rw [h2]; norm_num [unif]

/-- Three voters score a 1 and x 0, two score x 5 and a 0, and nobody
    scores the third candidate y (a, x, y = 0, 1, 2); then x replaced by two
    clones x, x′ (x′ = 3). -/
def pR : Multiset (Ballot (Fin 3)) := {![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 5, 0], ![0, 5, 0]}
def pR' : Multiset (Ballot (Fin 4)) :=
  {![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 5, 0, 5], ![0, 5, 0, 5]}

/-- **STAR is not independent of clones.** At p the two largest totals are
    those of x and a, and a wins the runoff three to two; at p′ the two
    clones have larger totals than a, so a is not in the runoff. -/
theorem star_not_clones :
    tot pR 1 = 10 ∧ tot pR 0 = 3 ∧ tot pR 2 = 0 ∧
      (pR.filter fun b => b 1 < b 0).card = 3 ∧ (pR.filter fun b => b 0 < b 1).card = 2 ∧
      tot pR' 1 = 10 ∧ tot pR' 3 = 10 ∧ tot pR' 0 = 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Sec7

end EqualityExamples
