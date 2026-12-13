/-
  The proposition on pairs under distance of *CORE and the Formal Results*
  (`notes/consent/core-connection.md`, Section 3b, "When the floor is the endowment").

  Setting. Outcomes are finitely many points `pos x` of a Euclidean space (a real inner product
  space of any dimension). A utility is `b − a · dist (pos x) q` with `a ≥ 0` (`distUtil`), and
  member `m` has such a utility with slope `α m > 0` and peak at the position of its ideal
  outcome. Lotteries, expected utility `eu` and averages `avg` are those of `CoreDraw.lean`.

  * `pair_star`: condition (∗) for a group of two members with different peaks and any utility
    of the class. With `d` the distance between the two peaks `q₁`, `q₂` and `q` the peak of the
    utility, the weights are `a · dist q₂ q / (d α₁)` and `a · dist q₁ q / (d α₂)`, and the
    inequality is Ptolemy's inequality for the four points `pos x`, `q₁`, `q`, `q₂`, with equality
    at `q₁` and at `q₂`. No case for points on a line is needed.
  * `pair_star_same`: the same when the two peaks coincide, by the triangle inequality.
  * `pair_no_harm`: a pair cannot harm anyone at one step. A lottery that both members weakly
    prefer to the random ballot over the pair is worth at least that ballot to every utility of
    the class.
  * `pair_floor`: in the removal process, if the outcome law of a pair is worth at least its
    call to both members, it is worth at least the random ballot over the pair to every utility
    of the class. A pair's subgroups are single participants, so its call is that ballot.

  The criterion itself, its bound for one layer of groups, and the statement for three
  participants about the whole process (`three_distance`) are in `CoreCriterion.lean`. The
  proposition on squared distance is in `CoreSquared.lean`.
-/
module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset

namespace CorePairs

open CoreDraw

variable {V : Type*} [DecidableEq V] {X : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The utility `b − a · dist (pos x) q`: a loss proportional to the distance from the peak `q`. -/
noncomputable def distUtil (b a : ℝ) (q : E) (pos : X → E) (x : X) : ℝ := b - a * dist (pos x) q

/-- **Condition (∗) for a pair** (Section 3b): by Ptolemy's inequality, every utility
`b − a · dist (pos x) q` with `a ≥ 0` lies above a non-negative combination of the two members'
utilities plus a constant, with equality at the two members' ideals. -/
lemma pair_star (pos : X → E) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (m₁ m₂ : V) (hm : m₁ ≠ m₂) (hq : pos (ideal m₁) ≠ pos (ideal m₂))
    (b a : ℝ) (q : E) (ha : 0 ≤ a) :
    ∃ w : V → ℝ, ∃ c : ℝ, (∀ m ∈ ({m₁, m₂} : Finset V), 0 ≤ w m) ∧
      (∀ x, ∑ m ∈ ({m₁, m₂} : Finset V), w m * distUtil (β m) (α m) (pos (ideal m)) pos x + c
        ≤ distUtil b a q pos x) ∧
      (∀ k ∈ ({m₁, m₂} : Finset V), distUtil b a q pos (ideal k)
        = ∑ m ∈ ({m₁, m₂} : Finset V),
            w m * distUtil (β m) (α m) (pos (ideal m)) pos (ideal k) + c) := by
  set q₁ := pos (ideal m₁) with hq₁
  set q₂ := pos (ideal m₂) with hq₂
  have hd : 0 < dist q₁ q₂ := dist_pos.mpr hq
  have hα₁ := hα m₁
  have hα₂ := hα m₂
  set w₁ := a * dist q₂ q / (dist q₁ q₂ * α m₁) with hw₁
  set w₂ := a * dist q₁ q / (dist q₁ q₂ * α m₂) with hw₂
  have hw₁0 : 0 ≤ w₁ := div_nonneg (mul_nonneg ha dist_nonneg) (mul_pos hd hα₁).le
  have hw₂0 : 0 ≤ w₂ := div_nonneg (mul_nonneg ha dist_nonneg) (mul_pos hd hα₂).le
  have e₁ : w₁ * α m₁ = a * dist q₂ q / dist q₁ q₂ := by
    rw [hw₁]; field_simp
  have e₂ : w₂ * α m₂ = a * dist q₁ q / dist q₁ q₂ := by
    rw [hw₂]; field_simp
  -- the combination, written out
  have key : ∀ x, w₁ * distUtil (β m₁) (α m₁) q₁ pos x
      + w₂ * distUtil (β m₂) (α m₂) q₂ pos x + (b - w₁ * β m₁ - w₂ * β m₂)
      = b - a * (dist q₂ q * dist (pos x) q₁ + dist q₁ q * dist (pos x) q₂) / dist q₁ q₂ := by
    intro x
    simp only [distUtil]
    have : w₁ * (β m₁ - α m₁ * dist (pos x) q₁) + w₂ * (β m₂ - α m₂ * dist (pos x) q₂)
        + (b - w₁ * β m₁ - w₂ * β m₂)
        = b - (w₁ * α m₁) * dist (pos x) q₁ - (w₂ * α m₂) * dist (pos x) q₂ := by ring
    rw [this, e₁, e₂]
    field_simp
    ring
  refine ⟨fun m => if m = m₁ then w₁ else w₂, b - w₁ * β m₁ - w₂ * β m₂, ?_, ?_, ?_⟩
  · intro m _
    by_cases h : m = m₁ <;> simp [h, hw₁0, hw₂0]
  · intro x
    rw [Finset.sum_pair hm]
    have i1 : (if m₁ = m₁ then w₁ else w₂) = w₁ := by simp
    have i2 : (if m₂ = m₁ then w₁ else w₂) = w₂ := by simp [hm.symm]
    dsimp only
    rw [i1, i2]
    refine le_trans (le_of_eq (key x)) ?_
    simp only [distUtil]
    -- Ptolemy for `pos x`, `q₁`, `q`, `q₂`
    have pt := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (pos x) q₁ q q₂
    have h1 : dist (pos x) q ≤
        (dist q₂ q * dist (pos x) q₁ + dist q₁ q * dist (pos x) q₂) / dist q₁ q₂ := by
      rw [le_div_iff₀ hd]
      rw [dist_comm q q₂] at pt
      linarith
    have := mul_le_mul_of_nonneg_left h1 ha
    have e : a * ((dist q₂ q * dist (pos x) q₁ + dist q₁ q * dist (pos x) q₂) / dist q₁ q₂)
        = a * (dist q₂ q * dist (pos x) q₁ + dist q₁ q * dist (pos x) q₂) / dist q₁ q₂ := by
      ring
    linarith
  · intro k hk
    rw [Finset.sum_pair hm]
    have i1 : (if m₁ = m₁ then w₁ else w₂) = w₁ := by simp
    have i2 : (if m₂ = m₁ then w₁ else w₂) = w₂ := by simp [hm.symm]
    dsimp only
    rw [i1, i2]
    refine Eq.trans ?_ (key (ideal k)).symm
    simp only [distUtil]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [← hq₁, dist_self]
      field_simp
      ring
    · rw [Finset.mem_singleton.mp hk, ← hq₂, dist_self, dist_comm q₂ q₁]
      field_simp
      ring

omit [InnerProductSpace ℝ E] in
/-- Condition (∗) for a pair whose peaks coincide, by the triangle inequality. -/
lemma pair_star_same (pos : X → E) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (m₁ m₂ : V) (hm : m₁ ≠ m₂) (hq : pos (ideal m₁) = pos (ideal m₂))
    (b a : ℝ) (q : E) (ha : 0 ≤ a) :
    ∃ w : V → ℝ, ∃ c : ℝ, (∀ m ∈ ({m₁, m₂} : Finset V), 0 ≤ w m) ∧
      (∀ x, ∑ m ∈ ({m₁, m₂} : Finset V), w m * distUtil (β m) (α m) (pos (ideal m)) pos x + c
        ≤ distUtil b a q pos x) ∧
      (∀ k ∈ ({m₁, m₂} : Finset V), distUtil b a q pos (ideal k)
        = ∑ m ∈ ({m₁, m₂} : Finset V),
            w m * distUtil (β m) (α m) (pos (ideal m)) pos (ideal k) + c) := by
  have hα₁ := hα m₁
  set q₁ := pos (ideal m₁) with hq₁
  set w₁ := a / α m₁ with hw₁
  have hw₁0 : 0 ≤ w₁ := div_nonneg ha hα₁.le
  have e₁ : w₁ * α m₁ = a := by rw [hw₁]; field_simp
  have key : ∀ x, w₁ * distUtil (β m₁) (α m₁) q₁ pos x
      + 0 * distUtil (β m₂) (α m₂) (pos (ideal m₂)) pos x + (b - w₁ * β m₁ - a * dist q₁ q)
      = b - a * (dist (pos x) q₁ + dist q₁ q) := by
    intro x
    simp only [distUtil]
    have : w₁ * (β m₁ - α m₁ * dist (pos x) q₁) + 0 * (β m₂ - α m₂ * dist (pos x) (pos (ideal m₂)))
        + (b - w₁ * β m₁ - a * dist q₁ q)
        = b - (w₁ * α m₁) * dist (pos x) q₁ - a * dist q₁ q := by ring
    rw [this, e₁]
    ring
  refine ⟨fun m => if m = m₁ then w₁ else 0, b - w₁ * β m₁ - a * dist q₁ q, ?_, ?_, ?_⟩
  · intro m _
    by_cases h : m = m₁ <;> simp [h, hw₁0]
  · intro x
    rw [Finset.sum_pair hm]
    have i1 : (if m₁ = m₁ then w₁ else (0 : ℝ)) = w₁ := by simp
    have i2 : (if m₂ = m₁ then w₁ else (0 : ℝ)) = 0 := by simp [hm.symm]
    dsimp only
    rw [i1, i2]
    refine le_trans (le_of_eq (key x)) ?_
    simp only [distUtil]
    have := mul_le_mul_of_nonneg_left (dist_triangle (pos x) q₁ q) ha
    linarith
  · intro k hk
    rw [Finset.sum_pair hm]
    have i1 : (if m₁ = m₁ then w₁ else (0 : ℝ)) = w₁ := by simp
    have i2 : (if m₂ = m₁ then w₁ else (0 : ℝ)) = 0 := by simp [hm.symm]
    dsimp only
    rw [i1, i2]
    refine Eq.trans ?_ (key (ideal k)).symm
    simp only [distUtil]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [← hq₁, dist_self]
      ring
    · rw [Finset.mem_singleton.mp hk, ← hq, dist_self]
      ring

variable [Fintype X]

/-- **A pair cannot harm anyone at one step** (Section 3b). If both members weakly prefer the
lottery `L` to the random ballot over the pair, then so does every utility
`b − a · dist (pos x) q` with `a ≥ 0`, whatever the dimension. -/
theorem pair_no_harm (pos : X → E) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (m₁ m₂ : V) (hm : m₁ ≠ m₂) (L : X → ℝ) (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hIR : ∀ m ∈ ({m₁, m₂} : Finset V),
      avg {m₁, m₂} (fun k => distUtil (β m) (α m) (pos (ideal m)) pos (ideal k))
        ≤ eu L (distUtil (β m) (α m) (pos (ideal m)) pos))
    (b a : ℝ) (q : E) (ha : 0 ≤ a) :
    avg {m₁, m₂} (fun k => distUtil b a q pos (ideal k)) ≤ eu L (distUtil b a q pos) := by
  set S : Finset V := {m₁, m₂} with hS
  have hne : S.Nonempty := ⟨m₁, by simp [hS]⟩
  obtain ⟨w, c, hw, hle, heq⟩ :
      ∃ w : V → ℝ, ∃ c : ℝ, (∀ m ∈ S, 0 ≤ w m) ∧
        (∀ x, ∑ m ∈ S, w m * distUtil (β m) (α m) (pos (ideal m)) pos x + c
          ≤ distUtil b a q pos x) ∧
        (∀ k ∈ S, distUtil b a q pos (ideal k)
          = ∑ m ∈ S, w m * distUtil (β m) (α m) (pos (ideal m)) pos (ideal k) + c) := by
    by_cases hq : pos (ideal m₁) = pos (ideal m₂)
    · exact pair_star_same pos ideal α β hα m₁ m₂ hm hq b a q ha
    · exact pair_star pos ideal α β hα m₁ m₂ hm hq b a q ha
  set U : V → X → ℝ := fun m => distUtil (β m) (α m) (pos (ideal m)) pos with hU
  have hs : ∑ m ∈ S, w m * avg S (fun k => U m (ideal k)) ≤ ∑ m ∈ S, w m * eu L (U m) :=
    Finset.sum_le_sum fun m hm' => mul_le_mul_of_nonneg_left (hIR m hm') (hw m hm')
  calc avg S (fun k => distUtil b a q pos (ideal k))
      = avg S (fun k => ∑ m ∈ S, w m * U m (ideal k) + c) := avg_congr S heq
    _ = ∑ m ∈ S, w m * avg S (fun k => U m (ideal k)) + c :=
        avg_lin S hne S w (fun m k => U m (ideal k)) c
    _ ≤ ∑ m ∈ S, w m * eu L (U m) + c := by linarith
    _ = eu L (fun x => ∑ m ∈ S, w m * U m x + c) := (eu_lin L hL1 S w U c).symm
    _ ≤ eu L (distUtil b a q pos) := eu_mono L hL0 hle

/-- **The floor at a pair** (Section 3b). `R S` is the outcome law from the group `S`, and a
single participant enacts its ideal. If the outcome law of the pair is worth at least its call to
both members, it is worth at least the random ballot over the pair to every utility
`b − a · dist (pos x) q` with `a ≥ 0`: with losses proportional to distance, harm needs a group
of at least three. -/
theorem pair_floor (pos : X → E) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (m₁ m₂ : V) (hm : m₁ ≠ m₂)
    (hIR : ∀ m ∈ ({m₁, m₂} : Finset V),
      avg {m₁, m₂} (fun k => eu (R (({m₁, m₂} : Finset V).erase k))
          (distUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu (R {m₁, m₂}) (distUtil (β m) (α m) (pos (ideal m)) pos))
    (b a : ℝ) (q : E) (ha : 0 ≤ a) :
    avg {m₁, m₂} (fun k => distUtil b a q pos (ideal k))
      ≤ eu (R {m₁, m₂}) (distUtil b a q pos) := by
  refine pair_no_harm pos ideal α β hα m₁ m₂ hm (R {m₁, m₂}) (hR0 _) (hR1 _) ?_ b a q ha
  intro m hm'
  refine le_trans (le_of_eq ?_) (hIR m hm')
  have hcard : ({m₁, m₂} : Finset V).card = 2 := Finset.card_pair hm
  rw [← avg_erase ({m₁, m₂} : Finset V) _ (by omega)]
  apply avg_congr
  intro k hk
  have hk1 : (({m₁, m₂} : Finset V).erase k).card = 1 := by
    rw [Finset.card_erase_of_mem hk, hcard]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hk1
  rw [hj, avg_singleton, h1]

end CorePairs
