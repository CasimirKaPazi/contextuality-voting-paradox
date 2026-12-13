/-
  The proposition on concave loss of *CORE and the Formal Results*
  (`notes/consent/core-connection.md`, Section 3b).

  Setting. Outcomes are finitely many points `pos x` of a line, different
  outcomes at different points. A loss h is strictly concave and increasing
  on [0, ∞) with h(0) = 0 (`Loss`; increasing weakly suffices, strictly
  follows, `Loss.lt`). Member m has utility β_m − α_m h(|x − p_m|) with
  α_m > 0 (`util`), and every peak p_m is the position of m's ideal outcome.
  Lotteries, expected utility `eu`, averages `avg` and the individually
  rational outcome laws are those of `CoreDraw.lean`.

  * `fact` (the fact of the proof of part 2): positive weights on a finite set
    T of points with the same weighted loss c at every point of T have
    weighted loss larger than c at every other point of the line, not only at
    the other peaks.
  * Part 2, for a finite set of at least two distinct peaks:
    `maximiser`, a lottery maximising the expected loss h(|X − Y|) of two
    independent draws puts positive mass on every peak and has the same
    weighted loss λ > 0 at every peak (first order, `first_order`, and the
    fact); `weights`, so w = p*/λ is positive with A w = 1;
    `lossM_inj`, A is invertible (move along w + t c until a weight vanishes,
    and use the fact); `maximiser_unique`, the maximiser is unique.
  * Part 1 (`part1`, from `move_point`): a lottery with mass away from the
    members' peaks is strictly worse for every member than the lottery that
    moves that mass to the neighbouring peaks, or to the nearest end.
  * Part 3 (`part3`): the random ballot over S (`rb`) is the only lottery
    every member weakly prefers to it. The proof: with the weights W of the
    peaks, the weighted loss is at least 1 everywhere and exactly 1 at the
    peaks (`weights_finset`, `wloss_gt`), so the weighted total of the
    members' losses is at least 1 for every lottery and exactly 1 for the
    random ballot; a lottery every member weakly prefers then lies on the
    peaks and has the same losses, hence the same masses (`inj_finset`). With
    a single peak the random ballot is that outcome and nothing else is as
    good.
  * Part 4 (`part4`, `part4_endowment`): if every group's outcome law is
    individually rational, every group's law is the random ballot over its
    members, and every participant, member or not, holds exactly their
    endowment.
-/

module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset

namespace CoreConcave

/-- A loss: strictly concave and increasing on [0, ∞), zero at zero. -/
structure Loss (h : ℝ → ℝ) : Prop where
  concave : StrictConcaveOn ℝ (Set.Ici 0) h
  mono : MonotoneOn h (Set.Ici 0)
  zero : h 0 = 0

section LossFacts

variable {h : ℝ → ℝ} (hh : Loss h)
include hh

/-- A loss is strictly increasing: a flat piece would contradict strict
    concavity. -/
lemma Loss.lt {d e : ℝ} (hd : 0 ≤ d) (hde : d < e) : h d < h e := by
  rcases lt_or_eq_of_le (hh.mono hd (Set.mem_Ici.mpr (by linarith)) hde.le) with h1 | h1
  · exact h1
  · exfalso
    have hm := hh.concave.2 (Set.mem_Ici.mpr hd) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ e))
      hde.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle := hh.mono (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) * d + (1 / 2) * e))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ e)) (by linarith)
    simp only [smul_eq_mul] at hm
    rw [← h1] at hm hle
    linarith

lemma Loss.pos {d : ℝ} (hd : 0 < d) : 0 < h d := by
  have := hh.lt le_rfl hd
  rwa [hh.zero] at this

lemma Loss.nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ h d := by
  rcases eq_or_lt_of_le hd with h0 | h0
  · rw [← h0, hh.zero]
  · exact (hh.pos h0).le

/-- Between two points a < b and away from (a, b), the distance to z is the
    mixture of the distances, and the loss lies strictly above the mixture of
    the losses. -/
lemma Loss.mix {a b z l : ℝ} (hab : a < b) (hl0 : 0 < l) (hl1 : l < 1) (hz : z ≤ a ∨ b ≤ z) :
    l * h |a - z| + (1 - l) * h |b - z| < h |l * a + (1 - l) * b - z| := by
  have hne : |a - z| ≠ |b - z| := by
    rcases hz with hz | hz
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hd : |l * a + (1 - l) * b - z| = l * |a - z| + (1 - l) * |b - z| := by
    rcases hz with hz | hz
    · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  have := hh.concave.2 (Set.mem_Ici.mpr (abs_nonneg (a - z))) (Set.mem_Ici.mpr (abs_nonneg (b - z)))
    hne hl0 (by linarith : (0 : ℝ) < 1 - l) (by ring)
  simp only [smul_eq_mul] at this
  rwa [hd]

end LossFacts

/-! ### The one fact -/

section Fact

variable {ι : Type*} {h : ℝ → ℝ} (hh : Loss h) (q : ι → ℝ)

/-- The weighted loss at y of weights v on the points of T. -/
noncomputable def wloss (T : Finset ι) (v : ι → ℝ) (y : ℝ) : ℝ := ∑ m ∈ T, v m * h |y - q m|

include hh in
/-- **The fact.** Positive weights on a finite set T of points, with the same
    weighted loss c at every point of T, have weighted loss larger than c at
    every other point of the line. -/
theorem fact {T : Finset ι} (hT : T.Nonempty) {v : ι → ℝ} (hv : ∀ m ∈ T, 0 < v m) {c : ℝ}
    (hc : ∀ m ∈ T, wloss (h := h) q T v (q m) = c) {y : ℝ} (hy : ∀ m ∈ T, q m ≠ y) :
    c < wloss (h := h) q T v y := by
  classical
  by_cases hlo : ∃ m ∈ T, q m < y
  · by_cases hhi : ∃ m ∈ T, y < q m
    · -- between two consecutive points of T
      obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (T.filter fun m => q m < y) q
        (by obtain ⟨m, hm, h⟩ := hlo; exact ⟨m, by simp [hm, h]⟩)
      obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (T.filter fun m => y < q m) q
        (by obtain ⟨m, hm, h⟩ := hhi; exact ⟨m, by simp [hm, h]⟩)
      simp only [Finset.mem_filter] at ha hb hamax hbmin
      have hab : q a < q b := by linarith [ha.2, hb.2]
      set l := (q b - y) / (q b - q a) with hl
      have hpos : 0 < q b - q a := by linarith
      have hl0 : 0 < l := div_pos (by linarith [hb.2]) hpos
      have hl1 : l < 1 := by rw [hl, div_lt_one hpos]; linarith [ha.2]
      have hy' : y = l * q a + (1 - l) * q b := by
        rw [hl]; field_simp; ring
      have hside : ∀ m ∈ T, q m ≤ q a ∨ q b ≤ q m := fun m hm => by
        rcases lt_or_gt_of_ne (hy m hm) with h1 | h1
        · exact Or.inl (hamax m ⟨hm, h1⟩)
        · exact Or.inr (hbmin m ⟨hm, h1⟩)
      have key : ∑ m ∈ T, v m * (l * h |q a - q m| + (1 - l) * h |q b - q m|) <
          wloss (h := h) q T v y := by
        unfold wloss
        refine Finset.sum_lt_sum_of_nonempty hT fun m hm => ?_
        rw [hy']
        exact mul_lt_mul_of_pos_left (hh.mix hab hl0 hl1 (hside m hm)) (hv m hm)
      have hsplit : ∑ m ∈ T, v m * (l * h |q a - q m| + (1 - l) * h |q b - q m|) =
          l * wloss (h := h) q T v (q a) + (1 - l) * wloss (h := h) q T v (q b) := by
        unfold wloss
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hsplit, hc a ha.1, hc b hb.1] at key
      linarith
    · -- beyond the highest point of T
      push Not at hhi
      obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image T q hT
      have hlt : ∀ m ∈ T, q m < y := fun m hm => lt_of_le_of_ne (hhi m hm) (hy m hm)
      rw [← hc a ha]
      unfold wloss
      refine Finset.sum_lt_sum_of_nonempty hT fun m hm => mul_lt_mul_of_pos_left ?_ (hv m hm)
      have h1 := hamax m hm
      have h2 := hlt a ha
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact hh.lt (by linarith) (by linarith)
  · -- below the lowest point of T
    push Not at hlo
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image T q hT
    have hlt : ∀ m ∈ T, y < q m := fun m hm => lt_of_le_of_ne (hlo m hm) (hy m hm).symm
    rw [← hc a ha]
    unfold wloss
    refine Finset.sum_lt_sum_of_nonempty hT fun m hm => mul_lt_mul_of_pos_left ?_ (hv m hm)
    have h1 := hamin m hm
    have h2 := hlt a ha
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    exact hh.lt (by linarith) (by linarith)

end Fact

/-! ### Part 2: the matrix of losses between the peaks -/

section Matrix

variable {ι : Type*}

/-- The losses between the peaks. -/
noncomputable def lossM (h : ℝ → ℝ) (q : ι → ℝ) : ι → ι → ℝ := fun m k => h |q m - q k|

lemma lossM_symm (h : ℝ → ℝ) (q : ι → ℝ) (m k : ι) : lossM h q m k = lossM h q k m := by
  unfold lossM; rw [abs_sub_comm]

lemma lossM_diag {h : ℝ → ℝ} (hh : Loss h) (q : ι → ℝ) (m : ι) : lossM h q m m = 0 := by
  simp [lossM, hh.zero]

lemma lossM_nonneg {h : ℝ → ℝ} (hh : Loss h) (q : ι → ℝ) (m k : ι) : 0 ≤ lossM h q m k :=
  hh.nonneg (abs_nonneg _)

lemma lossM_pos {h : ℝ → ℝ} (hh : Loss h) {q : ι → ℝ} (hq : Function.Injective q) {m k : ι}
    (hmk : m ≠ k) : 0 < lossM h q m k :=
  hh.pos (abs_pos.mpr (sub_ne_zero.mpr (hq.ne hmk)))

variable [Fintype ι]

/-- A lottery on the peaks. -/
def Lot (p : ι → ℝ) : Prop := (∀ m, 0 ≤ p m) ∧ ∑ m, p m = 1

lemma isCompact_lot : IsCompact {p : ι → ℝ | Lot p} := by
  have hclosed : IsClosed {p : ι → ℝ | Lot p} := by
    have : {p : ι → ℝ | Lot p} = (⋂ m, {p : ι → ℝ | 0 ≤ p m}) ∩ {p | ∑ m, p m = 1} := by
      ext p; simp [Lot]
    rw [this]
    exact (isClosed_iInter fun m => isClosed_le continuous_const (continuous_apply m)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hsub : {p : ι → ℝ | Lot p} ⊆ Metric.closedBall 0 1 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro m
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 m), ← hp.2]
    exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ m)
  exact Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hsub)

/-- The quadratic form x ↦ xᵀ A x. -/
def qf (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ m, ∑ k, x m * x k * A m k

lemma qf_add_smul (A : ι → ι → ℝ) (hA : ∀ m k, A m k = A k m) (x y : ι → ℝ) (t : ℝ) :
    qf A (x + t • y) = qf A x + 2 * t * (∑ m, ∑ k, y m * x k * A m k) + t ^ 2 * qf A y := by
  have hsym : ∑ m, ∑ k, x m * y k * A m k = ∑ m, ∑ k, y m * x k * A m k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by rw [hA]; ring
  have e : qf A (x + t • y) = qf A x + t * (∑ m, ∑ k, y m * x k * A m k) +
      t * (∑ m, ∑ k, x m * y k * A m k) + t ^ 2 * qf A y := by
    unfold qf
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e, hsym]
  ring

/-- Moving mass from k to l: the first-order term is the difference of the
    weighted losses at l and at k, the second-order term −2 A l k. -/
lemma qf_move [DecidableEq ι] (A : ι → ι → ℝ) (hA : ∀ m k, A m k = A k m)
    (hdiag : ∀ m, A m m = 0) (x : ι → ℝ) (k l : ι) (t : ℝ) :
    qf A (x + t • ((Pi.single l 1 : ι → ℝ) - Pi.single k 1)) = qf A x +
      2 * t * (∑ j, x j * A l j - ∑ j, x j * A k j) - 2 * t ^ 2 * A l k := by
  rw [qf_add_smul A hA]
  have h1 : ∑ m, ∑ j, ((Pi.single l 1 - Pi.single k 1 : ι → ℝ) m) * x j * A m j =
      ∑ j, x j * A l j - ∑ j, x j * A k j := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
      simp
  have h2 : qf A ((Pi.single l 1 : ι → ℝ) - Pi.single k 1) = -2 * A l k := by
    unfold qf
    simp only [Pi.sub_apply, Pi.single_apply, sub_mul, mul_sub, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hdiag, hdiag, hA k l]
    ring
  rw [h1, h2]
  ring

/-- **First order.** At a maximiser of xᵀ A x over the lotteries, the weighted
    loss at any point is at most that at a point of the support. -/
lemma first_order [DecidableEq ι] (A : ι → ι → ℝ) (hA : ∀ m k, A m k = A k m)
    (hdiag : ∀ m, A m m = 0) (hpos : ∀ m k, 0 ≤ A m k) {p : ι → ℝ} (hp : Lot p)
    (hmax : ∀ x, Lot x → qf A x ≤ qf A p) {k : ι} (hk : 0 < p k) (l : ι) :
    ∑ j, p j * A l j ≤ ∑ j, p j * A k j := by
  by_cases hkl : k = l
  · rw [hkl]
  by_contra hlt
  push Not at hlt
  set D := ∑ j, p j * A l j - ∑ j, p j * A k j with hD
  have hDpos : 0 < D := by linarith
  have hAlk := hpos l k
  set t := min (p k) (D / (2 * A l k + 1)) with ht
  have htpos : 0 < t := lt_min hk (div_pos hDpos (by linarith))
  have htk : t ≤ p k := min_le_left _ _
  have htD : t * A l k < D := by
    have h1 : t ≤ D / (2 * A l k + 1) := min_le_right _ _
    have h2 : t * (2 * A l k + 1) ≤ D := by rwa [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have hmem : Lot (p + t • ((Pi.single l 1 : ι → ℝ) - Pi.single k 1)) := by
    refine ⟨fun m => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      have := hp.1 m
      by_cases h1 : m = l
      · subst h1; simp [Ne.symm hkl]; nlinarith
      · by_cases h2 : m = k
        · subst h2; simp [h1]; linarith
        · simp [h1, h2, this]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
      rw [hp.2]; ring
  have := hmax _ hmem
  rw [qf_move A hA hdiag p k l t] at this
  nlinarith

variable {h : ℝ → ℝ} (hh : Loss h) {q : ι → ℝ} (hq : Function.Injective q)

omit [Fintype ι] in
lemma wloss_univ [Fintype ι] (v : ι → ℝ) (m : ι) :
    wloss (h := h) q univ v (q m) = ∑ j, v j * lossM h q m j := rfl

omit [Fintype ι] in
/-- Restricting to the points with positive weight does not change the
    weighted loss. -/
lemma wloss_support [Fintype ι] (v : ι → ℝ) (y : ℝ) :
    wloss (h := h) q (univ.filter fun m => v m ≠ 0) v y = wloss (h := h) q univ v y := by
  classical
  unfold wloss
  exact Finset.sum_filter_of_ne fun m _ hm => left_ne_zero_of_mul hm

include hh hq in
/-- **The maximiser.** A lottery on the peaks that maximises the expected loss
    between two independent draws puts positive mass on every peak, and its
    weighted loss is the same positive number λ at every peak. -/
theorem maximiser (hcard : 2 ≤ Fintype.card ι) {p : ι → ℝ} (hp : Lot p)
    (hmax : ∀ x, Lot x → qf (lossM h q) x ≤ qf (lossM h q) p) :
    (∀ m, 0 < p m) ∧ ∃ l, 0 < l ∧ ∀ m, ∑ j, p j * lossM h q m j = l := by
  classical
  have hA := lossM_symm h q
  have hdiag := lossM_diag hh q
  have hpos := lossM_nonneg hh q
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < p k := by
    by_contra hno
    push Not at hno
    have : ∑ m, p m ≤ 0 := Finset.sum_nonpos fun m _ => hno m
    linarith [hp.2]
  set l := ∑ j, p j * lossM h q k₀ j with hl
  have heq : ∀ k, 0 < p k → ∑ j, p j * lossM h q k j = l := fun k hk =>
    le_antisymm (first_order _ hA hdiag hpos hp hmax hk₀ k) (first_order _ hA hdiag hpos hp hmax hk k₀)
  have hle : ∀ m, ∑ j, p j * lossM h q m j ≤ l := fun m => first_order _ hA hdiag hpos hp hmax hk₀ m
  -- every peak is in the support, by the fact
  have hall : ∀ m, 0 < p m := by
    by_contra hno
    push Not at hno
    obtain ⟨m₀, hm₀⟩ := hno
    have hm₀' : p m₀ = 0 := le_antisymm hm₀ (hp.1 m₀)
    set T := univ.filter fun m => p m ≠ 0 with hT
    have hTne : T.Nonempty := ⟨k₀, by simp [hT, hk₀.ne']⟩
    have hvT : ∀ m ∈ T, 0 < p m := fun m hm => by
      simp only [hT, Finset.mem_filter] at hm
      exact lt_of_le_of_ne (hp.1 m) (Ne.symm hm.2)
    have hcT : ∀ m ∈ T, wloss (h := h) q T p (q m) = l := fun m hm => by
      rw [hT, wloss_support, wloss_univ]; exact heq m (hvT m hm)
    have hyT : ∀ m ∈ T, q m ≠ q m₀ := fun m hm e => by
      have := hq e; subst this
      simp [hT, hm₀'] at hm
    have := fact hh q hTne hvT hcT hyT
    rw [hT, wloss_support, wloss_univ] at this
    linarith [hle m₀]
  refine ⟨hall, l, ?_, fun m => heq m (hall m)⟩
  -- λ is positive: some other peak is at positive distance
  obtain ⟨k₁, hk₁⟩ : ∃ k, k ≠ k₀ := by
    by_contra hno
    push Not at hno
    have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hno a).trans (hno b).symm
    omega
  rw [hl]
  calc (0 : ℝ) < p k₁ * lossM h q k₀ k₁ := mul_pos (hall k₁) (lossM_pos hh hq (Ne.symm hk₁))
    _ ≤ ∑ j, p j * lossM h q k₀ j :=
        Finset.single_le_sum (f := fun j => p j * lossM h q k₀ j)
          (fun j _ => mul_nonneg (hp.1 j) (hpos k₀ j)) (Finset.mem_univ k₁)

include hh hq in
/-- **Part 2, the weights.** With at least two peaks there are positive weights
    w with A w = 1. -/
theorem weights (hcard : 2 ≤ Fintype.card ι) :
    ∃ w : ι → ℝ, (∀ m, 0 < w m) ∧ ∀ m, ∑ j, w j * lossM h q m j = 1 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m₀⟩ := hne
  classical
  have hcont : Continuous (qf (lossM h q)) := by unfold qf; fun_prop
  obtain ⟨p, hp, hmax⟩ := isCompact_lot.exists_isMaxOn
    ⟨Pi.single m₀ 1, fun m => by simp [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    hcont.continuousOn
  obtain ⟨hall, l, hl, heq⟩ := maximiser hh hq hcard hp (fun x hx => hmax hx)
  refine ⟨fun m => l⁻¹ * p m, fun m => mul_pos (inv_pos.mpr hl) (hall m), fun m => ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, heq m]
  exact inv_mul_cancel₀ hl.ne'

include hh hq in
/-- **Part 2, invertibility.** With at least two peaks, A c = 0 only for c = 0. -/
theorem lossM_inj (hcard : 2 ≤ Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ m, ∑ j, c j * lossM h q m j = 0) : ∀ m, c m = 0 := by
  classical
  obtain ⟨w, hw, hAw⟩ := weights hh hq hcard
  -- a version of c with a negative entry
  have main : ∀ c' : ι → ℝ, (∀ m, ∑ j, c' j * lossM h q m j = 0) → ¬ ∃ k, c' k < 0 := by
    rintro c' hc' ⟨k, hk⟩
    set N := univ.filter fun k => c' k < 0 with hN
    obtain ⟨k₀, hk₀N, hk₀min⟩ := Finset.exists_min_image N (fun k => w k / -c' k)
      ⟨k, by simp [hN, hk]⟩
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hk₀N hk₀min
    set t := w k₀ / -c' k₀ with ht
    have htpos : 0 < t := div_pos (hw k₀) (by linarith)
    set v : ι → ℝ := fun j => w j + t * c' j with hv
    have hv0 : ∀ j, 0 ≤ v j := fun j => by
      by_cases hj : c' j < 0
      · have h1 := hk₀min j hj
        have hne : c' j ≠ 0 := hj.ne
        have h2 : w j / -c' j * c' j = -w j := by field_simp
        simp only [hv]
        nlinarith [mul_le_mul_of_nonpos_right h1 hj.le]
      · push Not at hj
        simp only [hv]
        nlinarith [hw j]
    have hvk₀ : v k₀ = 0 := by
      have hne : c' k₀ ≠ 0 := hk₀N.ne
      simp only [hv, ht]; field_simp; ring
    have hAv : ∀ m, ∑ j, v j * lossM h q m j = 1 := fun m => by
      simp only [hv, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hc' m, hAw m]
      ring
    set T := univ.filter fun m => v m ≠ 0 with hT
    have hTne : T.Nonempty := by
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      have := hAv k₀
      rw [← wloss_univ, ← wloss_support, ← hT, hno] at this
      simp [wloss] at this
    have hvT : ∀ m ∈ T, 0 < v m := fun m hm => by
      simp only [hT, Finset.mem_filter] at hm
      exact lt_of_le_of_ne (hv0 m) (Ne.symm hm.2)
    have hcT : ∀ m ∈ T, wloss (h := h) q T v (q m) = 1 := fun m _ => by
      rw [hT, wloss_support, wloss_univ]; exact hAv m
    have hyT : ∀ m ∈ T, q m ≠ q k₀ := fun m hm e => by
      have := hq e; subst this
      simp [hT, hvk₀] at hm
    have := fact hh q hTne hvT hcT hyT
    rw [hT, wloss_support, wloss_univ, hAv k₀] at this
    exact lt_irrefl _ this
  intro m
  by_contra hm
  rcases lt_or_gt_of_ne hm with h1 | h1
  · exact main c hc ⟨m, h1⟩
  · exact main (fun j => -c j) (fun m' => by simp [neg_mul, hc m']) ⟨m, by simp; linarith⟩

include hh hq in
/-- **Part 2, the maximiser is unique.** Two lotteries that maximise the
    expected loss between two independent draws are equal; by `maximiser` and
    `weights`, the maximiser is the normalised vector of weights. -/
theorem maximiser_unique (hcard : 2 ≤ Fintype.card ι) {p p' : ι → ℝ} (hp : Lot p) (hp' : Lot p')
    (hmax : ∀ x, Lot x → qf (lossM h q) x ≤ qf (lossM h q) p)
    (hmax' : ∀ x, Lot x → qf (lossM h q) x ≤ qf (lossM h q) p') : p = p' := by
  obtain ⟨-, l, hl, heq⟩ := maximiser hh hq hcard hp hmax
  obtain ⟨-, l', hl', heq'⟩ := maximiser hh hq hcard hp' hmax'
  have h0 := lossM_inj hh hq hcard (c := fun j => l' * p j - l * p' j) fun m => by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, heq m, heq' m]
    ring
  have hsum : l' = l := by
    have : ∑ j, (l' * p j - l * p' j) = 0 := Finset.sum_eq_zero fun j _ => h0 j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hp'.2] at this
    linarith
  funext j
  have := h0 j
  rw [hsum] at this
  have : l * (p j - p' j) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hl.ne'
  · linarith

end Matrix

/-! ### Weights on a finite set of points of the line -/

section Points

variable {h : ℝ → ℝ} (hh : Loss h)

include hh in
/-- Weights on a finite set P of at least two points of the line, positive on
    P, with weighted loss 1 at every point of P. -/
lemma weights_finset {P : Finset ℝ} (hP : 2 ≤ P.card) :
    ∃ W : ℝ → ℝ, (∀ y ∈ P, 0 < W y) ∧ ∀ y ∈ P, wloss (h := h) id P W y = 1 := by
  classical
  obtain ⟨w, hw, hAw⟩ := weights (ι := P) hh (q := Subtype.val) Subtype.val_injective
    (by rwa [Fintype.card_coe])
  refine ⟨fun y => if hy : y ∈ P then w ⟨y, hy⟩ else 0, fun y hy => by simp [hy, hw], fun y hy => ?_⟩
  have := hAw ⟨y, hy⟩
  unfold wloss lossM at *
  rw [← Finset.sum_coe_sort P]
  simpa using this

include hh in
/-- Invertibility for a finite set of points. -/
lemma inj_finset {P : Finset ℝ} (hP : 2 ≤ P.card) {c : ℝ → ℝ}
    (hc : ∀ y ∈ P, wloss (h := h) id P c y = 0) : ∀ y ∈ P, c y = 0 := by
  classical
  have := lossM_inj (ι := P) hh (q := Subtype.val) Subtype.val_injective
    (by rwa [Fintype.card_coe]) (c := fun z => c z.1) (fun m => by
      have := hc m.1 m.2
      unfold wloss lossM at *
      rw [← Finset.sum_coe_sort P] at this
      simpa using this)
  exact fun y hy => this ⟨y, hy⟩

include hh in
/-- Away from P the weighted loss of the weights exceeds 1. -/
lemma wloss_gt {P : Finset ℝ} {W : ℝ → ℝ} (hW : ∀ y ∈ P, 0 < W y)
    (hW1 : ∀ y ∈ P, wloss (h := h) id P W y = 1) {y : ℝ} (hy : y ∉ P) (hP : P.Nonempty) :
    1 < wloss (h := h) id P W y :=
  fact hh id hP hW hW1 fun _ hm e => hy (e ▸ hm)

end Points

/-! ### Lotteries over outcomes on the line -/

section Group

open CoreDraw

variable {V X : Type*} [DecidableEq V] [Fintype X] [DecidableEq X]
variable {h : ℝ → ℝ} (hh : Loss h) (pos : X → ℝ) (ideal : V → X)

/-- The utility β − α h(|x − z|) with peak z. -/
noncomputable def util (h : ℝ → ℝ) (β α z : ℝ) (x : X) : ℝ := β - α * h |pos x - z|

/-- The expected loss of a lottery for the peak z. -/
noncomputable def lossOf (h : ℝ → ℝ) (L : X → ℝ) (z : ℝ) : ℝ := ∑ x, L x * h |pos x - z|

/-- The random ballot over S. -/
noncomputable def rb (S : Finset V) (x : X) : ℝ := avg S fun k => if ideal k = x then 1 else 0

/-- The positions of the members' peaks. -/
noncomputable def peaks (S : Finset V) : Finset ℝ := S.image fun k => pos (ideal k)

omit [DecidableEq V] [DecidableEq X] in
lemma eu_util {L : X → ℝ} (hL : ∑ x, L x = 1) (β α z : ℝ) :
    eu L (util pos h β α z) = β - α * lossOf pos h L z := by
  unfold eu util lossOf
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hL, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq V] [Fintype X] in
lemma rb_nonneg (S : Finset V) (x : X) : 0 ≤ rb ideal S x := by
  unfold rb avg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num)

omit [DecidableEq V] in
lemma rb_sum {S : Finset V} (hS : S.Nonempty) : ∑ x, rb ideal S x = 1 := by
  unfold rb avg
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast hS.card_pos.ne')

omit [DecidableEq V] [Fintype X] in
lemma rb_support {S : Finset V} {x : X} (hx : rb ideal S x ≠ 0) : pos x ∈ peaks pos ideal S := by
  classical
  by_contra hno
  apply hx
  unfold rb avg
  rw [Finset.sum_eq_zero, mul_zero]
  intro k hk
  split_ifs with he
  · subst he; exact absurd (Finset.mem_image_of_mem _ hk) hno
  · rfl

omit [DecidableEq V] in
lemma lossOf_rb (S : Finset V) (z : ℝ) :
    lossOf pos h (rb ideal S) z = avg S fun k => h |pos (ideal k) - z| := by
  unfold lossOf rb avg
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

omit [DecidableEq V] [DecidableEq X] in
/-- The weighted losses of a lottery are its expected weighted loss. -/
lemma sum_weighted (P : Finset ℝ) (W : ℝ → ℝ) (L : X → ℝ) :
    ∑ y ∈ P, W y * lossOf pos h L y = ∑ x, L x * wloss (h := h) id P W (pos x) := by
  unfold lossOf wloss
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp; ring

omit [DecidableEq V] [DecidableEq X] in
/-- For a lottery on outcomes at the points of P, the loss is a sum over P of
    the masses at the points. -/
lemma lossOf_masses {P : Finset ℝ} {L : X → ℝ} (hsupp : ∀ x, L x ≠ 0 → pos x ∈ P) (z : ℝ) :
    lossOf pos h L z = ∑ y ∈ P, (∑ x ∈ univ.filter fun x => pos x = y, L x) * h |y - z| := by
  unfold lossOf
  rw [← Finset.sum_filter_of_ne (p := fun x => pos x ∈ P) (fun x _ hx => hsupp x
    (left_ne_zero_of_mul hx))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun x => pos x ∈ P) (t := P)
    (g := pos) (fun x hx => (Finset.mem_filter.mp hx).2)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_mul]
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun x hx => ?_
  · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro e; exact ⟨e ▸ hy, e⟩
  · simp only [Finset.mem_filter] at hx
    rw [hx.2]

variable {pos}

omit [DecidableEq V] in
include hh in
/-- **Part 3.** The random ballot over S is the only lottery that every member
    weakly prefers to it. -/
theorem part3 (hpos : Function.Injective pos) {S : Finset V} (hS : S.Nonempty) (α β : V → ℝ)
    (hα : ∀ m, 0 < α m) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hpref : ∀ m ∈ S, eu (rb ideal S) (util pos h (β m) (α m) (pos (ideal m))) ≤
      eu L (util pos h (β m) (α m) (pos (ideal m)))) :
    L = rb ideal S := by
  classical
  set P := peaks pos ideal S with hPdef
  have hrb1 := rb_sum ideal hS
  -- the members' losses: L is at least as good as the random ballot
  have hloss : ∀ y ∈ P, lossOf pos h L y ≤ lossOf pos h (rb ideal S) y := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    have := hpref m hm
    rw [eu_util pos hrb1, eu_util pos hL1] at this
    have := hα m
    nlinarith
  have hLnn : ∀ y, 0 ≤ lossOf pos h L y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hL0 x) (hh.nonneg (abs_nonneg _))
  have hPne : P.Nonempty := hS.image _
  -- L lives on the outcomes at the peaks, and has the random ballot's losses there
  have key : (∀ x, L x ≠ 0 → pos x ∈ P) ∧ ∀ y ∈ P, lossOf pos h L y = lossOf pos h (rb ideal S) y := by
    by_cases hP : 2 ≤ P.card
    · obtain ⟨W, hW, hW1⟩ := weights_finset hh hP
      have hge : ∀ x, 1 ≤ wloss (h := h) id P W (pos x) := fun x => by
        by_cases hx : pos x ∈ P
        · rw [hW1 _ hx]
        · exact (wloss_gt hh hW hW1 hx hPne).le
      have hrbW : ∑ y ∈ P, W y * lossOf pos h (rb ideal S) y = 1 := by
        rw [sum_weighted, ← hrb1]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : rb ideal S x = 0
        · simp [hx]
        · rw [hW1 _ (rb_support pos ideal hx), mul_one]
      have hLW : ∑ y ∈ P, W y * lossOf pos h L y ≤ 1 := by
        rw [← hrbW]
        exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hloss y hy) (hW y hy).le
      have hdiff : ∑ x, L x * (wloss (h := h) id P W (pos x) - 1) = 0 := by
        have h1 : ∑ x, L x * (wloss (h := h) id P W (pos x) - 1) =
            ∑ y ∈ P, W y * lossOf pos h L y - 1 := by
          rw [sum_weighted]; simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hL1]
        have h2 : 0 ≤ ∑ x, L x * (wloss (h := h) id P W (pos x) - 1) :=
          Finset.sum_nonneg fun x _ => mul_nonneg (hL0 x) (by linarith [hge x])
        linarith
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · by_contra hno
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hL0 x)
          (by linarith [hge x]))).mp hdiff x (Finset.mem_univ x)
        rcases mul_eq_zero.mp hterm with h0 | h0
        · exact hx h0
        · linarith [wloss_gt hh hW hW1 hno hPne]
      · -- the weighted totals agree, so every loss agrees
        have hsum : ∑ y ∈ P, W y * (lossOf pos h (rb ideal S) y - lossOf pos h L y) = 0 := by
          have : ∑ y ∈ P, W y * lossOf pos h L y = 1 := by
            have h1 : ∑ x, L x * wloss (h := h) id P W (pos x) = 1 := by
              have := hdiff; simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hL1] at this
              linarith
            rw [sum_weighted]; exact h1
          simp only [mul_sub, Finset.sum_sub_distrib, hrbW, this, sub_self]
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => mul_nonneg (hW y hy).le
          (by linarith [hloss y hy]))).mp hsum y hy
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 (hW y hy).ne'
        · linarith
    · -- one peak: the random ballot is that outcome, and nothing else is as good
      have hP1 : P.card = 1 := by have := hPne.card_pos; omega
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hP1
      have hrb0 : lossOf pos h (rb ideal S) y₀ = 0 := by
        unfold lossOf
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : rb ideal S x = 0
        · simp [hx]
        · have := rb_support pos ideal hx
          rw [← hPdef, hy₀, Finset.mem_singleton] at this
          simp [this, hh.zero]
      have hL0' : lossOf pos h L y₀ = 0 :=
        le_antisymm (hrb0 ▸ hloss y₀ (by rw [hy₀]; exact Finset.mem_singleton_self _)) (hLnn y₀)
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hL0 x)
          (hh.nonneg (abs_nonneg _)))).mp hL0' x (Finset.mem_univ x)
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hx
        · rw [hy₀, Finset.mem_singleton]
          by_contra hne
          exact (hh.pos (abs_pos.mpr (sub_ne_zero.mpr hne))).ne' h0
      · rw [hy₀, Finset.mem_singleton] at hy
        rw [hy, hL0', hrb0]
  obtain ⟨hsupp, hequal⟩ := key
  -- the masses at the peaks agree, by invertibility
  set mass : (X → ℝ) → ℝ → ℝ := fun L' y => ∑ x ∈ univ.filter fun x => pos x = y, L' x
  have hmass : ∀ y ∈ P, mass L y = mass (rb ideal S) y := by
    by_cases hP : 2 ≤ P.card
    · have := inj_finset hh hP (c := fun y => mass L y - mass (rb ideal S) y) (fun z hz => by
        unfold wloss
        have e1 := lossOf_masses (h := h) pos hsupp z
        have e2 := lossOf_masses (h := h) pos (P := P) (L := rb ideal S)
          (fun x hx => rb_support pos ideal (S := S) hx) z
        have : lossOf pos h L z - lossOf pos h (rb ideal S) z = 0 := by rw [hequal z hz]; ring
        rw [e1, e2, ← Finset.sum_sub_distrib] at this
        rw [← this]
        exact Finset.sum_congr rfl fun y _ => by simp only [id]; rw [abs_sub_comm]; ring)
      exact fun y hy => sub_eq_zero.mp (this y hy)
    · -- one peak: both lotteries put all their mass there
      have hP1 : P.card = 1 := by have := hPne.card_pos; omega
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hP1
      have htot : ∀ L' : X → ℝ, (∀ x, L' x ≠ 0 → pos x ∈ P) → mass L' y₀ = ∑ x, L' x := by
        intro L' hs
        refine (Finset.sum_filter_of_ne fun x _ hx => ?_)
        have := hs x hx
        rwa [hy₀, Finset.mem_singleton] at this
      intro y hy
      rw [hy₀, Finset.mem_singleton] at hy
      rw [hy, htot L hsupp, htot _ (fun x hx => rb_support pos ideal (S := S) hx), hL1, hrb1]
  -- each mass is the probability of the one outcome there
  funext x
  have hfib : ∀ L' : X → ℝ, mass L' (pos x) = L' x := fun L' => by
    simp only [mass]
    rw [Finset.sum_eq_single x (fun y hy hyx => absurd (hpos (Finset.mem_filter.mp hy).2) hyx)
      (by simp)]
  by_cases hx : pos x ∈ P
  · rw [← hfib L, ← hfib (rb ideal S), hmass _ hx]
  · have h1 : L x = 0 := by by_contra h0; exact hx (hsupp x h0)
    have h2 : rb ideal S x = 0 := by by_contra h0; exact hx (rb_support pos ideal h0)
    rw [h1, h2]

include hh in
/-- **Part 4.** If every group's outcome law is individually rational, every
    group calls: the outcome law of every group is the random ballot over its
    members. -/
theorem part4 (hpos : Function.Injective pos) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j x, R {j} x = if ideal j = x then 1 else 0)
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (util pos h (β m) (α m) (pos (ideal m))))
        ≤ eu (R S) (util pos h (β m) (α m) (pos (ideal m)))) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n + 1 → R S = rb ideal S := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
    funext x
    rw [h1, rb, avg_singleton]
  | succ n ih =>
    intro S hS
    have h2 : 2 ≤ S.card := by omega
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsub : ∀ k ∈ S, R (S.erase k) = rb ideal (S.erase k) := fun k hk =>
      ih _ (by rw [Finset.card_erase_of_mem hk]; omega)
    -- a call at S is the random ballot over S
    have hcall : ∀ u : X → ℝ, avg S (fun k => eu (R (S.erase k)) u) = eu (rb ideal S) u := by
      intro u
      rw [avg_congr S (fun k hk => by rw [hsub k hk]), ← eu_avg]
      congr 1
      funext x
      unfold rb
      exact avg_erase S _ h2
    refine part3 hh ideal hpos hne α β hα (hR0 S) (hR1 S) fun m hm => ?_
    rw [← hcall]
    exact hIR S h2 m hm

include hh in
/-- **Part 4, the holdings.** Then every participant, member or not, holds
    exactly their endowment at every group: the value of the outcome law is
    the average of their utilities for the ideals of the members. -/
theorem part4_endowment (hpos : Function.Injective pos) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j x, R {j} x = if ideal j = x then 1 else 0)
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (util pos h (β m) (α m) (pos (ideal m))))
        ≤ eu (R S) (util pos h (β m) (α m) (pos (ideal m))))
    (S : Finset V) (hS : S.Nonempty) (u : X → ℝ) :
    eu (R S) u = avg S fun k => u (ideal k) := by
  rw [part4 hh ideal hpos α β hα R hR0 hR1 h1 hIR (S.card - 1) S (by have := hS.card_pos; omega)]
  unfold eu rb avg
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by simp

end Group

/-! ### Part 1: mass away from the peaks -/

section Move

variable {h : ℝ → ℝ} (hh : Loss h)

include hh in
/-- A point y off a finite set P of peaks is replaced by a lottery on P that
    every peak finds strictly closer: the two neighbours of y in P, mixed so
    that their mean is y, or the nearest end of P. -/
lemma move_point {P : Finset ℝ} (hP : P.Nonempty) {y : ℝ} (hy : y ∉ P) :
    ∃ ρ : ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ ∑ q ∈ P, ρ q = 1 ∧
      ∀ z ∈ P, ∑ q ∈ P, ρ q * h |q - z| < h |y - z| := by
  classical
  have hne : ∀ p ∈ P, p ≠ y := fun p hp e => hy (e ▸ hp)
  by_cases hlo : ∃ p ∈ P, p < y
  · by_cases hhi : ∃ p ∈ P, y < p
    · obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (P.filter fun p => p < y) id
        (by obtain ⟨p, hp, h⟩ := hlo; exact ⟨p, by simp [hp, h]⟩)
      obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (P.filter fun p => y < p) id
        (by obtain ⟨p, hp, h⟩ := hhi; exact ⟨p, by simp [hp, h]⟩)
      simp only [Finset.mem_filter, id] at ha hb hamax hbmin
      have hab : a < b := by linarith [ha.2, hb.2]
      have hab' : a ≠ b := hab.ne
      set l := (b - y) / (b - a) with hl
      have hpos : 0 < b - a := by linarith
      have hl0 : 0 < l := div_pos (by linarith [hb.2]) hpos
      have hl1 : l < 1 := by rw [hl, div_lt_one hpos]; linarith [ha.2]
      have hy' : y = l * a + (1 - l) * b := by rw [hl]; field_simp; ring
      refine ⟨fun q => l * (if q = a then 1 else 0) + (1 - l) * (if q = b then 1 else 0),
        fun q => by positivity, ?_, fun z hz => ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ha.1, hb.1,
          ite_true]
        ring
      · have hside : z ≤ a ∨ b ≤ z := by
          rcases lt_or_gt_of_ne (hne z hz) with h1 | h1
          · exact Or.inl (hamax z ⟨hz, h1⟩)
          · exact Or.inr (hbmin z ⟨hz, h1⟩)
        have hsum : ∑ q ∈ P, (l * (if q = a then 1 else 0) + (1 - l) * (if q = b then 1 else 0)) *
            h |q - z| = l * h |a - z| + (1 - l) * h |b - z| := by
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', ha.1, hb.1, ite_true]
        rw [hsum, hy']
        exact hh.mix hab hl0 hl1 hside
    · -- above the highest peak: its top
      push Not at hhi
      obtain ⟨e, he, hemax⟩ := Finset.exists_max_image P id hP
      have hey : e < y := lt_of_le_of_ne (hhi e he) (hne e he)
      refine ⟨fun q => if q = e then 1 else 0, fun q => by positivity, by simp [he], fun z hz => ?_⟩
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', he, ite_true]
      have := hemax z hz
      simp only [id] at this
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact hh.lt (by linarith) (by linarith)
  · -- below the lowest peak
    push Not at hlo
    obtain ⟨e, he, hemin⟩ := Finset.exists_min_image P id hP
    have hey : y < e := lt_of_le_of_ne (hlo e he) (hne e he).symm
    refine ⟨fun q => if q = e then 1 else 0, fun q => by positivity, by simp [he], fun z hz => ?_⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', he, ite_true]
    have := hemin z hz
    simp only [id] at this
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    exact hh.lt (by linarith) (by linarith)

open CoreDraw

variable {V X : Type*} [Fintype X] {pos : X → ℝ} (ideal : V → X)

include hh in
/-- **Part 1.** A lottery that puts mass away from the members' peaks is
    strictly worse for every member than the lottery that moves that mass onto
    the peaks. -/
theorem part1 (hpos : Function.Injective pos) {S : Finset V} (hS : S.Nonempty) (α β : V → ℝ)
    (hα : ∀ m, 0 < α m) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hoff : ∃ x, L x ≠ 0 ∧ pos x ∉ peaks pos ideal S) :
    ∃ L' : X → ℝ, (∀ x, 0 ≤ L' x) ∧ ∑ x, L' x = 1 ∧ (∀ x, L' x ≠ 0 → pos x ∈ peaks pos ideal S) ∧
      ∀ m ∈ S, eu L (util pos h (β m) (α m) (pos (ideal m))) <
        eu L' (util pos h (β m) (α m) (pos (ideal m))) := by
  classical
  set P := peaks pos ideal S with hPdef
  have hPne : P.Nonempty := hS.image _
  have hmove : ∀ y, y ∉ P → ∃ ρ : ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ ∑ q ∈ P, ρ q = 1 ∧
      ∀ z ∈ P, ∑ q ∈ P, ρ q * h |q - z| < h |y - z| := fun y hy => move_point hh hPne hy
  choose! ρ hρ0 hρ1 hρlt using hmove
  set On := univ.filter fun x : X => pos x ∈ P with hOn
  set Off := univ.filter fun x : X => pos x ∉ P with hOff
  -- sums over the outcomes at the peaks are sums over the peaks
  have hOnP : ∀ f : ℝ → ℝ, ∑ x ∈ On, f (pos x) = ∑ q ∈ P, f q := by
    intro f
    have himg : On.image pos = P := by
      ext q
      simp only [hOn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hq
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨ideal m, hq, rfl⟩
    rw [← himg, Finset.sum_image fun x _ y _ e => hpos e]
  have hsplit : ∀ g : X → ℝ, ∑ x, g x = ∑ x ∈ On, g x + ∑ x ∈ Off, g x := fun g => by
    rw [hOn, hOff, Finset.sum_filter_add_sum_filter_not]
  set L' : X → ℝ := fun x => if pos x ∈ P then L x + ∑ y ∈ Off, L y * ρ (pos y) (pos x) else 0
    with hL'
  have hL'0 : ∀ x, 0 ≤ L' x := fun x => by
    simp only [hL']
    split_ifs
    · exact add_nonneg (hL0 x) (Finset.sum_nonneg fun y hy =>
        mul_nonneg (hL0 y) (hρ0 _ (Finset.mem_filter.mp hy).2 _))
    · exact le_rfl
  have hL'on : ∀ x ∈ On, L' x = L x + ∑ y ∈ Off, L y * ρ (pos y) (pos x) := fun x hx => by
    simp only [hOn, Finset.mem_filter] at hx
    simp [hL', hx.2]
  have hL'off : ∀ x ∈ Off, L' x = 0 := fun x hx => by
    simp only [hOff, Finset.mem_filter] at hx
    simp [hL', hx.2]
  -- the losses after the move
  have hloss : ∀ z ∈ P, lossOf pos h L' z < lossOf pos h L z := by
    intro z hz
    have e1 : lossOf pos h L' z = ∑ x ∈ On, L x * h |pos x - z| +
        ∑ y ∈ Off, L y * ∑ q ∈ P, ρ (pos y) q * h |q - z| := by
      unfold lossOf
      have hoffz : ∑ x ∈ Off, L' x * h |pos x - z| = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hL'off x hx, zero_mul]
      have honz : ∑ x ∈ On, L' x * h |pos x - z| =
          ∑ x ∈ On, (L x + ∑ y ∈ Off, L y * ρ (pos y) (pos x)) * h |pos x - z| :=
        Finset.sum_congr rfl fun x hx => by rw [hL'on x hx]
      rw [hsplit, hoffz, add_zero, honz]
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, ← hOnP (fun q => L y * (ρ (pos y) q * h |q - z|))]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : lossOf pos h L z = ∑ x ∈ On, L x * h |pos x - z| + ∑ y ∈ Off, L y * h |pos y - z| := by
      unfold lossOf; rw [hsplit]
    rw [e1, e2]
    obtain ⟨x₀, hx₀, hx₀P⟩ := hoff
    have hx₀Off : x₀ ∈ Off := by simp [hOff, hx₀P]
    have : ∑ y ∈ Off, L y * ∑ q ∈ P, ρ (pos y) q * h |q - z| < ∑ y ∈ Off, L y * h |pos y - z| := by
      refine Finset.sum_lt_sum (fun y hy => ?_) ⟨x₀, hx₀Off, ?_⟩
      · simp only [hOff, Finset.mem_filter] at hy
        exact mul_le_mul_of_nonneg_left (hρlt _ hy.2 z hz).le (hL0 y)
      · exact mul_lt_mul_of_pos_left (hρlt _ hx₀P z hz) (lt_of_le_of_ne (hL0 x₀) (Ne.symm hx₀))
    linarith
  have hL'1 : ∑ x, L' x = 1 := by
    rw [hsplit, Finset.sum_congr rfl hL'off, Finset.sum_const_zero, add_zero,
      Finset.sum_congr rfl hL'on, Finset.sum_add_distrib, Finset.sum_comm]
    have : ∀ y ∈ Off, ∑ x ∈ On, L y * ρ (pos y) (pos x) = L y := fun y hy => by
      simp only [hOff, Finset.mem_filter] at hy
      rw [← Finset.mul_sum, hOnP (ρ (pos y)), hρ1 _ hy.2, mul_one]
    rw [Finset.sum_congr rfl this, ← hsplit, hL1]
  refine ⟨L', hL'0, hL'1, fun x hx => ?_, fun m hm => ?_⟩
  · by_contra hno
    exact hx (hL'off x (by simp [hOff, hno]))
  · rw [eu_util pos hL1, eu_util pos hL'1]
    have := hloss _ (Finset.mem_image_of_mem _ hm)
    have := hα m
    nlinarith

end Move

end CoreConcave
