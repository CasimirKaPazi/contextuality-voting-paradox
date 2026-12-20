module

public import Mathlib
public import Information.PivotLottery

@[expose] public section

/-!
# The pivot lottery as beliefs sharpen

*Self-Confirming Polls as Fixed Points* (`notes/strategy/strategic-information/self-confirming-polls.md`),
Section 6, Corollary 2 (3) and (4), on the tallies of `Information/PivotLottery.lean`. The weights
`w 0, …, w 5` are those of the rankings abc, acb, bac, bca, cab, cba, and a pivot lottery is a triple
`q = (q_a, q_b, q_c)`. The statements are about any pivot lotteries with full support; that they come
from self-confirming polls is not used.

* `to_maximal` (Corollary 2 (3)): if the differences of the tallies tend to zero and the maximal
  lottery `p` is the only one, the pivot lotteries tend to `p`.
* `tallies_half`, `share_tendsto`: if `p` has full support, every tally then tends to one half, and the
  share of the ranking x, y, z that approves y to `p_z / (p_x + p_z)`.
* `race_first`, `race_second` (Corollary 2 (4)), for x = a, y = b, z = c: if `q_b / q_c` tends to zero,
  the tally of `a` tends to the share that prefers `a` to `c`; and if `q_b / q_a` tends to zero, the
  tally of `c` tends to the share that prefers `c` to `a`.
* `race_fails`: the first condition alone does not give the second statement. With `q_a = q_b` small,
  `q_b / q_c` tends to zero, and the tally of `c` tends to its first places and half of its second
  places.
-/

namespace PivotLimits

open Filter Topology PivotLottery

/-- The tallies and the margins of `PivotLottery`, for weights and a pivot lottery in one piece. -/
noncomputable def TA (w : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Ta (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) q.1 q.2.1 q.2.2
noncomputable def TB (w : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Tb (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) q.1 q.2.1 q.2.2
noncomputable def TC (w : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Tc (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) q.1 q.2.1 q.2.2
noncomputable def GA (w : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  ga (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) q.1 q.2.1 q.2.2
noncomputable def GB (w : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  gb (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) q.1 q.2.1 q.2.2
noncomputable def GC (w : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  gc (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) q.1 q.2.1 q.2.2

/-- The lotteries on the three candidates. -/
def Lot : Set (ℝ × ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.1 + q.2.1 + q.2.2 = 1}

/-- The lotteries with full support. -/
def Full : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ q.1 + q.2.1 + q.2.2 = 1}

/-- The maximal lotteries: no candidate has a positive margin against `q`. -/
def IsMax (w : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) : Prop := q ∈ Lot ∧ GA w q ≤ 0 ∧ GB w q ≤ 0 ∧ GC w q ≤ 0

lemma isCompact_Lot : IsCompact Lot := by
  refine (isCompact_Icc (a := ((0, 0, 0) : ℝ × ℝ × ℝ)) (b := (1, 1, 1))).of_isClosed_subset ?_ ?_
  · have h : Lot = {q : ℝ × ℝ × ℝ | 0 ≤ q.1} ∩ ({q | 0 ≤ q.2.1} ∩
        ({q | 0 ≤ q.2.2} ∩ {q | q.1 + q.2.1 + q.2.2 = 1})) := rfl
    rw [h]
    have h1 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.1} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.2.1} := isClosed_le (by fun_prop) (by fun_prop)
    have h3 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.2.2} := isClosed_le (by fun_prop) (by fun_prop)
    have h4 : IsClosed {q : ℝ × ℝ × ℝ | q.1 + q.2.1 + q.2.2 = 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h⟩
    simp only at ha hb hc h
    exact ⟨⟨ha, hb, hc⟩, ⟨by change a ≤ 1; linarith, by change b ≤ 1; linarith,
      by change c ≤ 1; linarith⟩⟩

variable {ι : Type*} {l : Filter ι} {w : Fin 6 → ℝ} {q : ι → ℝ × ℝ × ℝ}

/-- The margins against the pivot lotteries vanish as the tallies approach a tie. -/
lemma margins_tendsto (hw : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1) (hq : ∀ i, q i ∈ Full)
    (hAB : Tendsto (fun i => TA w (q i) - TB w (q i)) l (𝓝 0))
    (hBC : Tendsto (fun i => TB w (q i) - TC w (q i)) l (𝓝 0)) :
    Tendsto (fun i => GA w (q i)) l (𝓝 0) ∧ Tendsto (fun i => GB w (q i)) l (𝓝 0) ∧
      Tendsto (fun i => GC w (q i)) l (𝓝 0) := by
  let D : ι → ℝ := fun i => |TA w (q i) - TB w (q i)| + |TB w (q i) - TC w (q i)|
  have hD : Tendsto (fun i => 2 * D i) l (𝓝 0) := by simpa [D] using (hAB.abs.add hBC.abs).const_mul 2
  have key : ∀ i, |GA w (q i)| ≤ 2 * D i ∧ |GB w (q i)| ≤ 2 * D i ∧ |GC w (q i)| ≤ 2 * D i :=
    fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hq i
      refine margin_bound hw h1 h2 h3 h4 (Δ := D i) (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _)) ?_
      change |TC w (q i) - TA w (q i)| ≤ D i
      rw [abs_sub_comm]
      exact abs_sub_le _ _ _
  exact ⟨squeeze_zero_norm (fun i => (key i).1) hD, squeeze_zero_norm (fun i => (key i).2.1) hD,
    squeeze_zero_norm (fun i => (key i).2.2) hD⟩

/-- **Corollary 2 (3).** As the tallies approach a tie of all three, the pivot lotteries tend to the
maximal lottery, if there is only one. -/
theorem to_maximal (hw : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1) (hq : ∀ i, q i ∈ Full)
    (hAB : Tendsto (fun i => TA w (q i) - TB w (q i)) l (𝓝 0))
    (hBC : Tendsto (fun i => TB w (q i) - TC w (q i)) l (𝓝 0)) {p : ℝ × ℝ × ℝ}
    (hp : ∀ r, IsMax w r → r = p) : Tendsto q l (𝓝 p) := by
  obtain ⟨hA, hB, hC⟩ := margins_tendsto hw hq hAB hBC
  refine isCompact_Lot.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun i => ⟨(hq i).1.le, (hq i).2.1.le, (hq i).2.2.1.le, (hq i).2.2.2⟩)
    fun x hx hcl => hp x ?_
  have zero : ∀ G : ℝ × ℝ × ℝ → ℝ, Continuous G → Tendsto (fun i => G (q i)) l (𝓝 0) → G x = 0 :=
    fun G hG h => by
      have h1 : MapClusterPt (G x) l (G ∘ q) := hcl.continuousAt_comp hG.continuousAt
      have : (𝓝 (G x) ⊓ 𝓝 0).NeBot := NeBot.mono h1 (inf_le_inf_left _ h)
      exact eq_of_nhds_neBot this
  exact ⟨hx, (zero (GA w) (by unfold GA ga; fun_prop) hA).le,
    (zero (GB w) (by unfold GB gb; fun_prop) hB).le, (zero (GC w) (by unfold GC gc; fun_prop) hC).le⟩

/-- **Corollary 2 (3), the tallies.** Every tally tends to one half. -/
theorem tallies_half (hw : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1) (hq : ∀ i, q i ∈ Full)
    (hAB : Tendsto (fun i => TA w (q i) - TB w (q i)) l (𝓝 0))
    (hBC : Tendsto (fun i => TB w (q i) - TC w (q i)) l (𝓝 0)) {p : ℝ × ℝ × ℝ}
    (hp : ∀ r, IsMax w r → r = p) (hpf : p ∈ Full) :
    Tendsto (fun i => TA w (q i)) l (𝓝 (1 / 2)) ∧ Tendsto (fun i => TB w (q i)) l (𝓝 (1 / 2)) ∧
      Tendsto (fun i => TC w (q i)) l (𝓝 (1 / 2)) := by
  obtain ⟨hA, -, -⟩ := margins_tendsto hw hq hAB hBC
  have hlim := to_maximal hw hq hAB hBC hp
  obtain ⟨p1, p2, p3, p4⟩ := hpf
  have h1 : Tendsto (fun i => (q i).1) l (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hTA : Tendsto (fun i => TA w (q i)) l (𝓝 (1 / 2)) := by
    have h := (hA.div ((h1.const_sub 1).const_mul 2)
      (by linarith : (2 : ℝ) * (1 - p.1) ≠ 0)).const_add (1 / 2)
    rw [zero_div, add_zero] at h
    refine h.congr fun i => ?_
    exact (tally_a hw (hq i).2.1 (hq i).2.2.1 (hq i).2.2.2).symm
  have hTB : Tendsto (fun i => TB w (q i)) l (𝓝 (1 / 2)) := by
    have h := hTA.sub hAB
    simpa using h
  refine ⟨hTA, hTB, ?_⟩
  have h := hTB.sub hBC
  simpa using h

/-- **Corollary 2 (3), the replies.** The share `q_z / (q_x + q_z)` of a ranking x, y, z that approves
y tends to `p_z / (p_x + p_z)`; here for any two of the weights. -/
theorem share_tendsto {x z : ι → ℝ} {px pz : ℝ} (hx : Tendsto x l (𝓝 px)) (hz : Tendsto z l (𝓝 pz))
    (h1 : 0 < px) (h2 : 0 < pz) :
    Tendsto (fun i => z i / (x i + z i)) l (𝓝 (pz / (px + pz))) :=
  hz.div (hx.add hz) (by linarith)

/-- If `y / z` tends to zero, so does `y / (y + z)`, and `z / (y + z)` tends to one. -/
lemma ratio {y z : ι → ℝ} (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (h : Tendsto (fun i => y i / z i) l (𝓝 0)) :
    Tendsto (fun i => y i / (y i + z i)) l (𝓝 0) ∧ Tendsto (fun i => z i / (y i + z i)) l (𝓝 1) := by
  have h1 : Tendsto (fun i => 1 / (y i / z i + 1)) l (𝓝 1) := by
    have h2 : Tendsto (fun i => 1 / (y i / z i + 1)) l (𝓝 (1 / (0 + 1))) :=
      tendsto_const_nhds.div (h.add_const 1) (by norm_num)
    simpa using h2
  have e1 : ∀ i, 1 / (y i / z i + 1) = z i / (y i + z i) := fun i => by
    have := (hz i).ne'; have := (add_pos (hy i) (hz i)).ne'
    field_simp
  have e2 : ∀ i, y i / z i * (1 / (y i / z i + 1)) = y i / (y i + z i) := fun i => by
    rw [e1]; have := (hz i).ne'; field_simp
  refine ⟨?_, h1.congr e1⟩
  have := (h.mul h1).congr e2
  simpa using this

/-- **Corollary 2 (4), the tally of x.** If `q_b / q_c` tends to zero, the tally of `a` tends to the
share that prefers `a` to `c`. -/
theorem race_first (hq : ∀ i, q i ∈ Full) (h : Tendsto (fun i => (q i).2.1 / (q i).2.2) l (𝓝 0)) :
    Tendsto (fun i => TA w (q i)) l (𝓝 (w 0 + w 1 + w 2)) := by
  obtain ⟨h1, h2⟩ := ratio (fun i => (hq i).2.1) (fun i => (hq i).2.2.1) h
  have := ((h2.const_mul (w 2)).const_add (w 0 + w 1)).add (h1.const_mul (w 4))
  simpa [TA, Ta] using this

/-- **Corollary 2 (4), the tally of z.** If `q_b / q_a` tends to zero, the tally of `c` tends to the
share that prefers `c` to `a`. -/
theorem race_second (hq : ∀ i, q i ∈ Full) (h : Tendsto (fun i => (q i).2.1 / (q i).1) l (𝓝 0)) :
    Tendsto (fun i => TC w (q i)) l (𝓝 (w 4 + w 5 + w 3)) := by
  obtain ⟨h1, h2⟩ := ratio (fun i => (hq i).2.1) (fun i => (hq i).1) h
  have := ((h1.const_mul (w 1)).const_add (w 4 + w 5)).add (h2.const_mul (w 3))
  simpa [TC, Tc, add_comm] using this

/-- **The first condition does not give the second statement.** Along `q = (e, e, 1 - 2e)` with
`e = 1 / (n + 3)` the ratio `q_b / q_c` tends to zero, and the tally of `c` is its first places and half
of its second places throughout. This is the share that prefers `c` to `a` only if as many voters have
the ranking acb as bca. -/
theorem race_fails (w : Fin 6 → ℝ) :
    ∃ q : ℕ → ℝ × ℝ × ℝ, (∀ i, q i ∈ Full) ∧
      Tendsto (fun i => (q i).2.1 / (q i).2.2) atTop (𝓝 0) ∧
      (∀ i, TC w (q i) = w 4 + w 5 + (w 1 + w 3) / 2) ∧
      (Tendsto (fun i => TC w (q i)) atTop (𝓝 (w 4 + w 5 + w 3)) ↔ w 1 = w 3) := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  have e0 : ∀ n, 0 < e n := fun n => by positivity
  have e1 : ∀ n, e n ≤ 1 / 3 := fun n =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have he : Tendsto e atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hT : ∀ n, TC w (e n, e n, 1 - 2 * e n) = w 4 + w 5 + (w 1 + w 3) / 2 := fun n => by
    have := (e0 n).ne'
    simp only [TC, Tc]
    have h : e n / (e n + e n) = 1 / 2 := by field_simp; norm_num
    rw [h]; ring
  refine ⟨fun n => (e n, e n, 1 - 2 * e n), fun n => ⟨e0 n, e0 n, ?_, ?_⟩, ?_, hT, ?_⟩
  · change 0 < 1 - 2 * e n; linarith [e1 n]
  · change e n + e n + (1 - 2 * e n) = 1; ring
  · have : Tendsto (fun n => e n / (1 - 2 * e n)) atTop (𝓝 (0 / (1 - 2 * 0))) :=
      he.div ((he.const_mul 2).const_sub 1) (by norm_num)
    simpa using this
  · simp only [hT, tendsto_const_nhds_iff]
    constructor <;> intro h <;> linarith

end PivotLimits
