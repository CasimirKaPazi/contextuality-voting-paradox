/-
  The real degrees add up to 1: *The Global Form* (`notes/symmetry/global-form.md`, Section 7, "Real
  degrees"), for three alternatives and any finite set of voters.

  Encoding as in `SPDegree.lean`, where the degree of a voter under a lottery rule that is strategy-proof in
  the sense of stochastic dominance is shown not to depend on the other ballots.

  * `grid`: a lottery at each pair of rankings (a, b), where a step of either entry keeps the probability of
    the alternative that the step does not swap. The expected winding along the diagonal is the sum of
    the windings along the two sides. This is a linear identity in the 108 probabilities; its
    coefficients are written out.
  * `block_fix`: voters who take the same step together keep the probability of the alternative the step does
    not swap, since each of them moves probability within the same pair.
  * `block_sum`: so the winding of voters who go around the hexagon together is the sum of their degrees,
    by adding one voter at a time.
  * `deg_sum`, `deg_sum_one`: the degrees of all voters add up to the winding of the diagonal, and that is 1
    when identical ballots give their common top.
-/
module

public import Mathlib
public import Symmetry.SPDegree

@[expose] public section

open Finset GlobalFormLottery SPDegree
open ContextualFraction (Prof LRule slice Lot SDSPn Model degAt lottery_slice)

namespace SPDegreeSum

/-- **Two entries going around together.** -/
theorem grid (F : Fin 6 → Fin 6 → Fin 3 → ℝ)
    (ha : ∀ a b, F (a + 1) b (fixd a) = F a b (fixd a))
    (hb : ∀ a b, F a (b + 1) (fixd b) = F a b (fixd b))
    (hs : ∀ a b, F a b 0 + F a b 1 + F a b 2 = 1) :
    (deg fun r => F r r) = (deg fun r => F r 0) + deg fun r => F 0 r := by
  unfold deg
  have a00 : F 1 0 0 = F 0 0 0 := ha 0 0
  have b00 : F 0 1 0 = F 0 0 0 := hb 0 0
  have s00 := hs 0 0
  have a01 : F 1 1 0 = F 0 1 0 := ha 0 1
  have s01 := hs 0 1
  have a02 : F 1 2 0 = F 0 2 0 := ha 0 2
  have a03 : F 1 3 0 = F 0 3 0 := ha 0 3
  have a04 : F 1 4 0 = F 0 4 0 := ha 0 4
  have b04 : F 0 5 1 = F 0 4 1 := hb 0 4
  have s04 := hs 0 4
  have a05 : F 1 5 0 = F 0 5 0 := ha 0 5
  have b05 : F 0 0 2 = F 0 5 2 := hb 0 5
  have s05 := hs 0 5
  have a10 : F 2 0 1 = F 1 0 1 := ha 1 0
  have s10 := hs 1 0
  have a11 : F 2 1 1 = F 1 1 1 := ha 1 1
  have a12 : F 2 2 1 = F 1 2 1 := ha 1 2
  have b12 : F 1 3 2 = F 1 2 2 := hb 1 2
  have s12 := hs 1 2
  have a13 : F 2 3 1 = F 1 3 1 := ha 1 3
  have b13 : F 1 4 0 = F 1 3 0 := hb 1 3
  have s13 := hs 1 3
  have a14 : F 2 4 1 = F 1 4 1 := ha 1 4
  have b14 : F 1 5 1 = F 1 4 1 := hb 1 4
  have b15 : F 1 0 2 = F 1 5 2 := hb 1 5
  have s15 := hs 1 5
  have a20 : F 3 0 2 = F 2 0 2 := ha 2 0
  have b20 : F 2 1 0 = F 2 0 0 := hb 2 0
  have s20 := hs 2 0
  have a21 : F 3 1 2 = F 2 1 2 := ha 2 1
  have s21 := hs 2 1
  have b22 : F 2 3 2 = F 2 2 2 := hb 2 2
  have s22 := hs 2 2
  have b23 : F 2 4 0 = F 2 3 0 := hb 2 3
  have s23 := hs 2 3
  have a24 : F 3 4 2 = F 2 4 2 := ha 2 4
  have s24 := hs 2 4
  have b30 : F 3 1 0 = F 3 0 0 := hb 3 0
  have b31 : F 3 2 1 = F 3 1 1 := hb 3 1
  have s31 := hs 3 1
  have a32 : F 4 2 0 = F 3 2 0 := ha 3 2
  have b32 : F 3 3 2 = F 3 2 2 := hb 3 2
  have s32 := hs 3 2
  have b33 : F 3 4 0 = F 3 3 0 := hb 3 3
  have a34 : F 4 4 0 = F 3 4 0 := ha 3 4
  have b34 : F 3 5 1 = F 3 4 1 := hb 3 4
  have s34 := hs 3 4
  have a35 : F 4 5 0 = F 3 5 0 := ha 3 5
  have b35 : F 3 0 2 = F 3 5 2 := hb 3 5
  have s35 := hs 3 5
  have a42 : F 5 2 1 = F 4 2 1 := ha 4 2
  have b42 : F 4 3 2 = F 4 2 2 := hb 4 2
  have s42 := hs 4 2
  have a43 : F 5 3 1 = F 4 3 1 := ha 4 3
  have b43 : F 4 4 0 = F 4 3 0 := hb 4 3
  have s43 := hs 4 3
  have a44 : F 5 4 1 = F 4 4 1 := ha 4 4
  have b44 : F 4 5 1 = F 4 4 1 := hb 4 4
  have s44 := hs 4 4
  have a45 : F 5 5 1 = F 4 5 1 := ha 4 5
  have b45 : F 4 0 2 = F 4 5 2 := hb 4 5
  have s45 := hs 4 5
  have b50 : F 5 1 0 = F 5 0 0 := hb 5 0
  have s50 := hs 5 0
  have a51 : F 0 1 2 = F 5 1 2 := ha 5 1
  have b51 : F 5 2 1 = F 5 1 1 := hb 5 1
  have s51 := hs 5 1
  have a53 : F 0 3 2 = F 5 3 2 := ha 5 3
  have b53 : F 5 4 0 = F 5 3 0 := hb 5 3
  have s53 := hs 5 3
  have a54 : F 0 4 2 = F 5 4 2 := ha 5 4
  have s54 := hs 5 4
  have a55 : F 0 5 2 = F 5 5 2 := ha 5 5
  linear_combination (1/3) * a00 + (1/3) * b00 + (2/3) * s00 + (1/3) * a01 + (-1/3) * s01 +
    (-2/3) * a02 + (1/3) * a03 + (1/3) * a04 + (1/3) * b04 + (1/3) * s04 + (-2/3) * a05 +
    (-2/3) * b05 + (-2/3) * s05 + (-1/3) * a10 + (-2/3) * s10 + (-1/3) * a11 + (2/3) * a12 +
    (2/3) * b12 + (2/3) * s12 + (-2/3) * a13 + (-1/3) * b13 + (-2/3) * s13 + (2/3) * a14 +
    (-2/3) * b14 + (2/3) * b15 + (2/3) * s15 + (1/3) * a20 + (-1/3) * b20 + (1/3) * s20 +
    (1/3) * a21 + (1/3) * s21 + (-2/3) * b22 + (-2/3) * s22 + (2/3) * b23 + (2/3) * s23 +
    (-2/3) * a24 + (-2/3) * s24 + (1/3) * b30 + (-1/3) * b31 + (-1/3) * s31 + (1/3) * a32 +
    (1/3) * b32 + (1/3) * s32 + (-1/3) * b33 + (1/3) * a34 + (2/3) * b34 + (2/3) * s34 +
    (-2/3) * a35 + (-2/3) * b35 + (-2/3) * s35 + (-1/3) * a42 + (-1/3) * b42 + (-1/3) * s42 +
    (1/3) * a43 + (1/3) * b43 + (1/3) * s43 + (-1/3) * a44 + (-1/3) * b44 + (-2/3) * s44 +
    (1/3) * a45 + (2/3) * b45 + (2/3) * s45 + (-1/3) * b50 + (-1/3) * s50 + (1/3) * a51 +
    (1/3) * b51 + (1/3) * s51 + (-1/3) * a53 + (-1/3) * b53 + (-1/3) * s53 + (1/3) * a54 +
    (1/3) * s54 + (-1/3) * a55

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **Voters who step together** keep the probability of the alternative the step does not swap. -/
theorem block_fix {L : LRule ι} (hM : Model L) (U : Finset ι) (π : Prof ι) (a : Fin 6) :
    L (fun v => if v ∈ U then a + 1 else π v) (fixd a) =
      L (fun v => if v ∈ U then a else π v) (fixd a) := by
  have key : ∀ W : Finset ι, W ⊆ U →
      L (fun v => if v ∈ W then a + 1 else if v ∈ U then a else π v) (fixd a) =
        L (fun v => if v ∈ U then a else π v) (fixd a) := by
    intro W
    induction W using Finset.induction_on with
    | empty => intro _; simp
    | @insert j W hj ih =>
      intro hW
      rw [← ih fun v hv => hW (mem_insert_of_mem hv)]
      have hjU : j ∈ U := hW (mem_insert_self j W)
      have h := swap_fix (lottery_slice hM.1 (fun v => if v ∈ W then a + 1 else if v ∈ U then a
        else π v) j) (hM.2 _ j) a
      unfold ContextualFraction.slice at h
      convert h using 2
      · funext v
        by_cases hv : v = j
        · subst hv; simp
        · simp [hv]
      · funext v
        by_cases hv : v = j
        · subst hv; simp [hj, hjU]
        · simp [hv]
  rw [← key U subset_rfl]
  congr 1
  funext v
  by_cases hv : v ∈ U <;> simp [hv]

omit [Fintype ι] in
/-- **The winding of voters who go around together** is the sum of their degrees. -/
theorem block_sum {L : LRule ι} (hM : Model L) (U : Finset ι) :
    (deg fun r => L fun v => if v ∈ U then r else 0) = ∑ i ∈ U, degAt L (fun _ => 0) i := by
  induction U using Finset.induction_on with
  | empty => simp [deg]
  | @insert i U hi ih =>
    have hg := grid (fun a b => L fun v => if v ∈ U then a else if v = i then b else 0)
      (fun a b => block_fix hM U (fun v => if v = i then b else 0) a)
      (fun a b => by
        have h := swap_fix (lottery_slice hM.1 (fun v => if v ∈ U then a else 0) i) (hM.2 _ i) b
        unfold ContextualFraction.slice at h
        convert h using 2 <;>
        · funext v
          by_cases hv : v = i
          · subst hv; simp [hi]
          · simp [hv])
      (fun a b => (hM.1 _).2)
    rw [sum_insert hi, ← ih, add_comm]
    convert hg using 2
    · funext r
      congr 1
      funext v
      by_cases hv : v = i
      · subst hv; simp
      · simp [hv]
    · congr 1
      funext r
      congr 1
      funext v
      by_cases hv : v ∈ U <;> simp [hv]
    · unfold degAt ContextualFraction.slice
      congr 1
      funext r
      congr 1
      funext v
      by_cases hv : v = i
      · subst hv; simp [hi]
      · simp [hv]

/-- **The degrees add up to the winding of the diagonal.** -/
theorem deg_sum {L : LRule ι} (hM : Model L) (π : Prof ι) :
    ∑ i, degAt L π i = deg fun r => L fun _ => r := by
  rw [sum_congr rfl fun i _ => degAt_indep_sp hM i π fun _ => 0, ← block_sum hM univ]
  simp

/-- **Under unanimity the degrees add up to 1.** -/
theorem deg_sum_one {L : LRule ι} (hM : Model L) (hU : UnanTop L) (π : Prof ι) :
    ∑ i, degAt L π i = 1 := by
  rw [deg_sum hM]
  have h01 : L (fun _ => 0) 1 = 0 := others_zero hM.1 (hU 0) 1 (by decide)
  have h11 : L (fun _ => 1) 1 = 0 := others_zero hM.1 (hU 1) 1 (by decide)
  have h10 : L (fun _ => 1) 0 = 1 := hU 1
  have h20 : L (fun _ => 2) 0 = 0 := others_zero hM.1 (hU 2) 0 (by decide)
  have h30 : L (fun _ => 3) 0 = 0 := others_zero hM.1 (hU 3) 0 (by decide)
  have h32 : L (fun _ => 3) 2 = 1 := hU 3
  have h42 : L (fun _ => 4) 2 = 0 := others_zero hM.1 (hU 4) 2 (by decide)
  have h52 : L (fun _ => 5) 2 = 0 := others_zero hM.1 (hU 5) 2 (by decide)
  have h51 : L (fun _ => 5) 1 = 1 := hU 5
  unfold deg
  simp only [h01, h11, h10, h20, h30, h32, h42, h52, h51]
  norm_num

end SPDegreeSum
