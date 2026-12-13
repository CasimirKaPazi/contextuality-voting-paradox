/-
  The proposition on cautious proposers of *CORE and the Formal Results*
  (`notes/consent/core-connection.md`, Section 3h, private attitudes, public ideals).

  Setting as in `CoreDraw.lean`, Section 3f: outcomes are finitely many points
  `pos x` of a real vector space E, lotteries are weights `L : X → ℝ`, and every
  group the process reaches has so far followed the mean rule, so the call at
  S is uniform over the means μ_{S∖k} of the groups with one member removed.
  A proposal is *acceptable for all types* (`Acceptable`) if every member
  weakly prefers it to the call under every concave utility on E that has its
  maximum at that member's ideal.

  * `cautious1` (part 1): every proposal acceptable for all types has the
    mean μ_S of the members' ideals as its mean. For a linear functional φ,
    the member whose ideal is lowest under φ, with the utility
    −max(0, φ(x) − φ(p)), rejects a proposal whose mean is higher under φ than
    μ_S. No norm is needed.
  * `cautious2_safe`, `cautious2_best` (part 2): the mean μ_S is worth at least
    the call to every concave utility, so it is acceptable for all types; and
    every concave utility weakly prefers it to every lottery with mean μ_S.
  * `cautious3` (part 3), on the line: the proposals acceptable for all types
    are exactly the safe ones, those that every concave utility weakly prefers
    to the call. A proposal acceptable for all types lies at or above the
    lowest ideal, has mean μ_S, and has at most the call's expected excess
    E max(0, X − t) at every t; by the hinge representation of concave
    functions on finitely many points (`hinge_rep`), the step of Rothschild
    and Stiglitz, every concave utility then weakly prefers it to the call
    (`convex_order`).
  * `acceptable_of_strict`: in a normed space, a proposal acceptable for all
    strictly peaked types (maximum only at the ideal) is acceptable for all
    types with the maximum at the ideal (subtract ε ‖x − p‖, let ε → 0), so
    all three parts hold for either reading of the class.
-/

module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset CoreDraw

namespace CoreCautious

/-! ### Concave functions on finitely many points of the line -/

/-- The hinge max(0, x − t). -/
noncomputable def hinge (t x : ℝ) : ℝ := max 0 (x - t)

lemma hinge_nonneg (t x : ℝ) : 0 ≤ hinge t x := le_max_left _ _

lemma hinge_of_le {t x : ℝ} (h : t ≤ x) : hinge t x = x - t := max_eq_right (by linarith)

lemma hinge_of_ge {t x : ℝ} (h : x ≤ t) : hinge t x = 0 := max_eq_left (by linarith)

lemma concave_neg_hinge (t : ℝ) : ConcaveOn ℝ Set.univ fun x => -hinge t x := by
  have h1 : ConvexOn ℝ Set.univ fun x : ℝ => max 0 (x - t) := by
    have hc : ConvexOn ℝ Set.univ fun _ : ℝ => (0 : ℝ) := convexOn_const 0 convex_univ
    have hl : ConvexOn ℝ Set.univ fun x : ℝ => x - t :=
      (convexOn_id convex_univ).sub (concaveOn_const t convex_univ)
    exact hc.sup hl
  exact h1.neg

/-- **Hinge representation, for at least two points.** On a finite set Z of
    at least two points, a concave function is affine minus a non-negative
    combination of hinges at the points of Z. -/
lemma hinge_rep_two {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (Z : Finset ℝ) :
    2 ≤ Z.card → ∃ a b : ℝ, ∃ c : ℝ → ℝ, (∀ t, 0 ≤ c t) ∧
      ∀ z ∈ Z, u z = a + b * z - ∑ t ∈ Z, c t * hinge t z := by
  induction Z using Finset.induction_on_max with
  | empty => intro h; simp at h
  | insert M Z hlt ih =>
    intro hcard
    have hM : M ∉ Z := fun h => lt_irrefl _ (hlt M h)
    rw [Finset.card_insert_of_notMem hM] at hcard
    by_cases h2 : 2 ≤ Z.card
    · obtain ⟨a, b, c, hc, hrep⟩ := ih h2
      have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
      set z₁ := Z.max' hZne with hz₁
      have hz₁Z : z₁ ∈ Z := Z.max'_mem hZne
      have hle : ∀ t ∈ Z, t ≤ z₁ := fun t ht => Z.le_max' t ht
      have hZ1ne : (Z.erase z₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hz₁Z]; omega
      set z₀ := (Z.erase z₁).max' hZ1ne with hz₀
      have hz₀Z : z₀ ∈ Z := Finset.mem_of_mem_erase ((Z.erase z₁).max'_mem hZ1ne)
      have hz₀ne : z₀ ≠ z₁ := Finset.ne_of_mem_erase ((Z.erase z₁).max'_mem hZ1ne)
      have hz₀lt : z₀ < z₁ := lt_of_le_of_ne (hle z₀ hz₀Z) hz₀ne
      have hle₀ : ∀ t ∈ Z, t ≠ z₁ → t ≤ z₀ := fun t ht htne =>
        (Z.erase z₁).le_max' t (Finset.mem_erase.mpr ⟨htne, ht⟩)
      have hMz : z₁ < M := hlt z₁ hz₁Z
      set σ := b - ∑ t ∈ Z, c t with hσ
      -- the old representation beyond z₁, and its slope between z₀ and z₁
      have hbeyond : a + b * M - ∑ t ∈ Z, c t * hinge t M =
          a + b * z₁ - ∑ t ∈ Z, c t * hinge t z₁ + σ * (M - z₁) := by
        have : ∑ t ∈ Z, c t * hinge t M = ∑ t ∈ Z, c t * hinge t z₁ + (∑ t ∈ Z, c t) * (M - z₁) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hinge_of_le (by linarith [hle t ht]), hinge_of_le (hle t ht)]; ring
        rw [this, hσ]; ring
      have hchord : u z₁ - u z₀ = (σ + c z₁) * (z₁ - z₀) := by
        rw [hrep z₁ hz₁Z, hrep z₀ hz₀Z]
        have : ∑ t ∈ Z, c t * hinge t z₁ = ∑ t ∈ Z, c t * hinge t z₀ +
            (∑ t ∈ Z, c t - c z₁) * (z₁ - z₀) := by
          rw [← Finset.sum_erase_add Z _ hz₁Z, ← Finset.sum_erase_add Z _ hz₁Z,
            ← Finset.sum_erase_add Z (fun t => c t) hz₁Z]
          rw [hinge_of_ge (le_refl z₁), hinge_of_ge hz₀lt.le]
          simp only [mul_zero, add_zero, add_sub_cancel_right, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          have := hle₀ t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
          rw [hinge_of_le (by linarith), hinge_of_le this]; ring
        rw [this, hσ]; ring
      -- concavity: the next chord is no steeper
      set s' := (u M - u z₁) / (M - z₁) with hs'
      have hslope : s' ≤ σ + c z₁ := by
        have := hu.slope_anti_adjacent (Set.mem_univ z₀) (Set.mem_univ M) hz₀lt hMz
        rw [← hs'] at this
        have e : (u z₁ - u z₀) / (z₁ - z₀) = σ + c z₁ := by
          rw [hchord]; field_simp [(sub_pos.mpr hz₀lt).ne']
        linarith
      refine ⟨a, b, fun t => if t = z₁ then c z₁ + σ - s' else if t = M then 0 else c t,
        fun t => by dsimp only; split_ifs <;> [linarith; exact le_rfl; exact hc t],
        fun z hz => ?_⟩
      have hsum : ∀ x, ∑ t ∈ insert M Z, (if t = z₁ then c z₁ + σ - s' else if t = M then 0 else c t)
          * hinge t x = ∑ t ∈ Z, c t * hinge t x + (σ - s') * hinge z₁ x := by
        intro x
        have e1 : (if M = z₁ then c z₁ + σ - s' else if M = M then (0 : ℝ) else c M) = 0 := by
          simp [ne_of_gt hMz]
        have e2 : (if z₁ = z₁ then c z₁ + σ - s' else if z₁ = M then (0 : ℝ) else c z₁) =
            c z₁ + σ - s' := by simp
        rw [Finset.sum_insert hM, e1, zero_mul, zero_add,
          ← Finset.sum_erase_add Z _ hz₁Z, ← Finset.sum_erase_add Z (fun t => c t * hinge t x) hz₁Z,
          e2]
        have : ∑ t ∈ Z.erase z₁, (if t = z₁ then c z₁ + σ - s' else if t = M then 0 else c t) *
            hinge t x = ∑ t ∈ Z.erase z₁, c t * hinge t x :=
          Finset.sum_congr rfl fun t ht => by
            have h1 : t ≠ z₁ := Finset.ne_of_mem_erase ht
            have h2 : t ≠ M := fun (e : t = M) => hM (e ▸ Finset.mem_of_mem_erase ht)
            simp [h1, h2]
        rw [this]; ring
      rw [hsum]
      rcases Finset.mem_insert.mp hz with rfl | hzZ
      · -- the new point
        rw [hinge_of_le hMz.le]
        have := hbeyond
        rw [← hrep z₁ hz₁Z] at this
        have hs'def : u z = u z₁ + s' * (z - z₁) := by
          rw [hs']; field_simp [(sub_pos.mpr hMz).ne']; ring
        rw [hs'def]
        linarith
      · rw [hinge_of_ge (hle z hzZ), mul_zero, add_zero]
        exact hrep z hzZ
    · -- two points: a line
      have h1 : Z.card = 1 := by omega
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
      have hzM : z < M := hlt z (Finset.mem_singleton_self z)
      refine ⟨u z - (u M - u z) / (M - z) * z, (u M - u z) / (M - z), fun _ => 0,
        fun _ => le_rfl, fun y hy => ?_⟩
      simp only [zero_mul, Finset.sum_const_zero, sub_zero]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · field_simp [(sub_pos.mpr hzM).ne']; ring
      · rw [Finset.mem_singleton.mp hy]; ring

/-- **Hinge representation.** On a finite set Z of points, a concave function
    agrees with an affine function minus a non-negative combination of hinges. -/
lemma hinge_rep {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (Z : Finset ℝ) :
    ∃ a b : ℝ, ∃ K : Finset ℝ, ∃ c : ℝ → ℝ, (∀ t, 0 ≤ c t) ∧
      ∀ z ∈ Z, u z = a + b * z - ∑ t ∈ K, c t * hinge t z := by
  set s := 1 + ∑ z ∈ Z, |z| with hs
  have hbig : ∀ z ∈ Z, z < s := fun z hz => by
    have := Finset.single_le_sum (fun y _ => abs_nonneg y) hz
    linarith [le_abs_self z]
  have h1 : s ∉ Z := fun h => lt_irrefl _ (hbig s h)
  have h2 : s + 1 ∉ insert s Z := by
    rw [Finset.mem_insert]; push Not
    exact ⟨by linarith, fun h => by linarith [hbig _ h]⟩
  obtain ⟨a, b, c, hc, hrep⟩ := hinge_rep_two hu (insert (s + 1) (insert s Z)) (by
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]; omega)
  exact ⟨a, b, _, c, hc, fun z hz => hrep z (by simp [hz])⟩

/-- **The convex order on the line** (Rothschild and Stiglitz, for finitely
    many points). If two lotteries, A with weights `wa` at points `za` and B
    with weights `wb` at `zb`, have the same mean and A has at most B's
    expected excess over every t, every concave utility weakly prefers A. -/
theorem convex_order {α β : Type*} (sa : Finset α) (sb : Finset β) (wa za : α → ℝ)
    (wb zb : β → ℝ) (hwa : ∑ i ∈ sa, wa i = 1) (hwb : ∑ j ∈ sb, wb j = 1)
    (hmean : ∑ i ∈ sa, wa i * za i = ∑ j ∈ sb, wb j * zb j)
    (hhinge : ∀ t, ∑ i ∈ sa, wa i * hinge t (za i) ≤ ∑ j ∈ sb, wb j * hinge t (zb j))
    {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) :
    ∑ j ∈ sb, wb j * u (zb j) ≤ ∑ i ∈ sa, wa i * u (za i) := by
  classical
  obtain ⟨a, b, K, c, hc, hrep⟩ := hinge_rep hu (sa.image za ∪ sb.image zb)
  have ea : ∑ i ∈ sa, wa i * u (za i) =
      a + b * ∑ i ∈ sa, wa i * za i - ∑ t ∈ K, c t * ∑ i ∈ sa, wa i * hinge t (za i) := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [hrep (za i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))]]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hwa, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · rw [one_mul]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
  have eb : ∑ j ∈ sb, wb j * u (zb j) =
      a + b * ∑ j ∈ sb, wb j * zb j - ∑ t ∈ K, c t * ∑ j ∈ sb, wb j * hinge t (zb j) := by
    rw [Finset.sum_congr rfl fun j hj => by
      rw [hrep (zb j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))]]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hwb, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · rw [one_mul]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
  rw [ea, eb, hmean]
  have : ∑ t ∈ K, c t * ∑ i ∈ sa, wa i * hinge t (za i) ≤
      ∑ t ∈ K, c t * ∑ j ∈ sb, wb j * hinge t (zb j) :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hhinge t) (hc t)
  linarith

/-! ### Cautious proposers -/

section Cautious

variable {V X E : Type*} [DecidableEq V] [Fintype X] [AddCommGroup E] [Module ℝ E]
variable (pos : X → E) (ideal : V → X)

/-- **Acceptable for all types.** Every member weakly prefers L to the call of
    the mean rule, under every concave utility with its maximum at the
    member's ideal. -/
def Acceptable (S : Finset V) (L : X → ℝ) : Prop :=
  ∀ m ∈ S, ∀ u : E → ℝ, ConcaveOn ℝ Set.univ u → (∀ y, u y ≤ u (pos (ideal m))) →
    avg S (fun k => u (mean (S.erase k) (fun k => pos (ideal k)))) ≤ eu L fun x => u (pos x)

omit [DecidableEq V] [Fintype X] in
lemma dual_mean (φ : Module.Dual ℝ E) (T : Finset V) :
    φ (mean T (fun k => pos (ideal k))) = avg T fun k => φ (pos (ideal k)) := by
  unfold mean avg
  rw [map_smul, map_sum, smul_eq_mul]

omit [Fintype X] in
/-- Under the mean rule, a linear functional averages to its value at μ_S over
    the call. -/
lemma dual_call (φ : Module.Dual ℝ E) {S : Finset V} (hS : 2 ≤ S.card) :
    avg S (fun k => φ (mean (S.erase k) (fun k => pos (ideal k)))) = φ (mean S (fun k => pos (ideal k))) := by
  rw [← mean_erase S _ hS, map_smul, map_sum, smul_eq_mul]
  rfl

/-- The mean of a lottery. -/
def lmean (L : X → ℝ) : E := ∑ x, L x • pos x

omit [DecidableEq V] in
lemma dual_lmean (φ : Module.Dual ℝ E) (L : X → ℝ) :
    φ (lmean pos L) = eu L fun x => φ (pos x) := by
  unfold lmean eu
  rw [map_sum]
  simp [map_smul]

/-- The member whose ideal is lowest under φ, with the utility
    −max(0, φ(x) − φ(p)), keeps φ of an acceptable lottery at most φ(μ_S). -/
lemma dual_le {S : Finset V} (hS : 2 ≤ S.card) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, L x = 1) (hacc : Acceptable pos ideal S L) (φ : Module.Dual ℝ E) :
    φ (lmean pos L) ≤ φ (mean S (fun k => pos (ideal k))) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S (fun k => φ (pos (ideal k))) hne
  set c := φ (pos (ideal m)) with hc
  let u : E → ℝ := fun y => -max 0 (φ y - c)
  have hu : ConcaveOn ℝ Set.univ u := by
    have h1 : ConvexOn ℝ Set.univ fun y : E => max 0 (φ y - c) :=
      (convexOn_const 0 convex_univ).sup ((φ.convexOn convex_univ).sub (concaveOn_const c convex_univ))
    exact h1.neg
  have hmax : ∀ y, u y ≤ u (pos (ideal m)) := fun y => by
    show -max 0 (φ y - c) ≤ -max 0 (c - c)
    simp only [sub_self, max_self, neg_zero, neg_nonpos]
    exact le_max_left _ _
  have h := hacc m hm u hu hmax
  -- the call: every point of it lies above c under φ
  have hcall : avg S (fun k => u (mean (S.erase k) (fun k => pos (ideal k)))) =
      -(φ (mean S (fun k => pos (ideal k))) - c) := by
    have : ∀ k ∈ S, u (mean (S.erase k) (fun k => pos (ideal k))) =
        -(φ (mean (S.erase k) (fun k => pos (ideal k))) - c) := fun k hk => by
      have hne' : (S.erase k).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hk]; omega
      have : c ≤ φ (mean (S.erase k) (fun k => pos (ideal k))) := by
        rw [dual_mean]
        exact avg_ge_min (S.erase k) hne' (fun j => φ (pos (ideal j))) m
          fun j hj => hmin j (Finset.mem_of_mem_erase hj)
      simp only [u, max_eq_right (by linarith : (0 : ℝ) ≤ φ (mean (S.erase k) (fun k => pos (ideal k))) - c)]
    rw [avg_congr S this, avg_neg, avg_sub_const S hne, dual_call pos ideal φ hS]
  -- the proposal: −max(0, ·) is at most −(·)
  have hprop : (eu L fun x => u (pos x)) ≤ -(φ (lmean pos L) - c) := by
    rw [dual_lmean]
    have : (eu L fun x => u (pos x)) ≤ eu L fun x => -(φ (pos x) - c) :=
      eu_mono L hL0 fun x => by simp only [u]; linarith [le_max_right 0 (φ (pos x) - c)]
    refine this.trans (le_of_eq ?_)
    unfold eu
    simp only [mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hL1, one_mul]
  linarith

/-- **Part 1.** Every proposal acceptable for all types has mean μ_S. -/
theorem cautious1 {S : Finset V} (hS : 2 ≤ S.card) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, L x = 1) (hacc : Acceptable pos ideal S L) :
    lmean pos L = mean S (fun k => pos (ideal k)) := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff (R := ℝ) (v := _)).mp
  intro φ
  have h1 := dual_le pos ideal hS hL0 hL1 hacc φ
  have h2 := dual_le pos ideal hS hL0 hL1 hacc (-φ)
  simp only [LinearMap.neg_apply] at h2
  rw [map_sub]
  linarith

omit [Fintype X] in
/-- **Part 2, the mean is acceptable.** Every concave utility, member or not,
    weakly prefers the mean μ_S to the call. -/
theorem cautious2_safe {u : E → ℝ} (hu : ConcaveOn ℝ Set.univ u) {S : Finset V} (hS : 2 ≤ S.card) :
    avg S (fun k => u (mean (S.erase k) (fun k => pos (ideal k)))) ≤ u (mean S (fun k => pos (ideal k))) :=
  mean_safe hu S _ hS

omit [DecidableEq V] in
/-- **Part 2, the proposer's choice.** Every concave utility weakly prefers the
    mean of a lottery to the lottery: among the proposals with mean μ_S, the
    point μ_S is best for every proposer with a concave utility. -/
theorem cautious2_best {u : E → ℝ} (hu : ConcaveOn ℝ Set.univ u) {L : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1) :
    (eu L fun x => u (pos x)) ≤ u (lmean pos L) := by
  have := hu.le_map_sum (t := univ) (w := L) (p := pos) (fun x _ => hL0 x) hL1
    (fun _ _ => Set.mem_univ _)
  simpa [eu, lmean, smul_eq_mul] using this

end Cautious

/-! ### Part 3: on the line -/

section Line

variable {V X : Type*} [DecidableEq V] [Fintype X] (pos : X → ℝ) (ideal : V → X)

/-- **Part 3.** On a line, a proposal is acceptable for all types exactly
    when it is safe: every concave utility weakly prefers it to the call. -/
theorem cautious3 {S : Finset V} (hS : 2 ≤ S.card) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, L x = 1) :
    Acceptable pos ideal S L ↔ ∀ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u →
      avg S (fun k => u (mean (S.erase k) (fun k => pos (ideal k)))) ≤ eu L fun x => u (pos x) := by
  constructor
  · intro hacc u hu
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hmeanL := cautious1 pos ideal hS hL0 hL1 hacc
    -- the member with the lowest ideal
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S (fun k => pos (ideal k)) hne
    set q₁ := pos (ideal m) with hq₁
    -- the points of the call lie at or above q₁
    have hcallge : ∀ k ∈ S, q₁ ≤ mean (S.erase k) (fun k => pos (ideal k)) := fun k hk => by
      have hne' : (S.erase k).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hk]; omega
      have := avg_ge_min (S.erase k) hne' (fun k => pos (ideal k)) m fun j hj =>
        hmin j (Finset.mem_of_mem_erase hj)
      unfold mean; unfold avg at this; simpa [smul_eq_mul] using this
    -- L lies at or above q₁
    have hsupp : ∀ x, L x ≠ 0 → q₁ ≤ pos x := by
      have hu1 : ConcaveOn ℝ Set.univ fun y : ℝ => -max 0 (q₁ - y) := by
        have : ConvexOn ℝ Set.univ fun y : ℝ => max 0 (q₁ - y) :=
          (convexOn_const 0 convex_univ).sup ((concaveOn_id convex_univ).neg.add
            (convexOn_const q₁ convex_univ) |>.congr fun y _ => by simp; ring)
        exact this.neg
      have h := hacc m hm _ hu1 fun y => by
        show -max 0 (q₁ - y) ≤ -max 0 (q₁ - q₁)
        simp only [sub_self, max_self, neg_zero, neg_nonpos]
        exact le_max_left _ _
      have hcall0 : avg S (fun k => -max 0 (q₁ - mean (S.erase k) (fun k => pos (ideal k)))) = 0 := by
        rw [avg_congr S fun k hk => by rw [max_eq_left (by linarith [hcallge k hk]), neg_zero]]
        exact avg_const S hne 0
      rw [hcall0] at h
      have hsum : ∑ x, L x * max 0 (q₁ - pos x) = 0 := by
        have h0 : 0 ≤ ∑ x, L x * max 0 (q₁ - pos x) :=
          Finset.sum_nonneg fun x _ => mul_nonneg (hL0 x) (le_max_left _ _)
        unfold eu at h
        simp only [mul_neg, Finset.sum_neg_distrib] at h
        linarith
      intro x hx
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hL0 x)
        (le_max_left 0 (q₁ - pos x))).mp hsum x (Finset.mem_univ x)
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hx
      · by_contra hlt
        push Not at hlt
        have : 0 < q₁ - pos x := by linarith
        rw [max_eq_right this.le] at h0
        linarith
    -- the means agree
    have hmeans : ∑ x, L x * pos x =
        ∑ k ∈ S, (S.card : ℝ)⁻¹ * mean (S.erase k) (fun k => pos (ideal k)) := by
      have := hmeanL
      unfold lmean at this
      simp only [smul_eq_mul] at this
      rw [this, ← Finset.mul_sum]
      have := mean_erase S (fun k => pos (ideal k)) hS
      simpa [smul_eq_mul] using this.symm
    -- the expected excess over every t
    have hhinge : ∀ t, ∑ x, L x * hinge t (pos x) ≤
        ∑ k ∈ S, (S.card : ℝ)⁻¹ * hinge t (mean (S.erase k) (fun k => pos (ideal k))) := by
      intro t
      by_cases ht : q₁ ≤ t
      · have h := hacc m hm _ (concave_neg_hinge t) fun y => by
          show -hinge t y ≤ -hinge t q₁
          rw [hinge_of_ge ht, neg_zero, neg_nonpos]; exact hinge_nonneg _ _
        unfold eu avg at h
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum] at h
        linarith
      · push Not at ht
        have e1 : ∑ x, L x * hinge t (pos x) = ∑ x, L x * pos x - t := by
          have : ∀ x, L x * hinge t (pos x) = L x * (pos x - t) := fun x => by
            by_cases hx : L x = 0
            · simp [hx]
            · rw [hinge_of_le (by linarith [hsupp x hx])]
          simp only [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hL1, one_mul]
        have e2 : ∑ k ∈ S, (S.card : ℝ)⁻¹ * hinge t (mean (S.erase k) (fun k => pos (ideal k))) =
            ∑ k ∈ S, (S.card : ℝ)⁻¹ * mean (S.erase k) (fun k => pos (ideal k)) - t := by
          have : ∀ k ∈ S, (S.card : ℝ)⁻¹ * hinge t (mean (S.erase k) (fun k => pos (ideal k))) =
              (S.card : ℝ)⁻¹ * (mean (S.erase k) (fun k => pos (ideal k)) - t) := fun k hk => by
            rw [hinge_of_le (by linarith [hcallge k hk])]
          rw [Finset.sum_congr rfl this]
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [mul_inv_cancel_left₀ (by exact_mod_cast hne.card_pos.ne')]
        rw [e1, e2, hmeans]
    have hw : ∑ _k ∈ S, (S.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')]
    have := convex_order univ S L pos (fun _ => (S.card : ℝ)⁻¹)
      (fun k => mean (S.erase k) (fun k => pos (ideal k))) hL1 hw hmeans hhinge hu
    unfold avg eu
    rw [Finset.mul_sum]
    exact this
  · intro hsafe m _ u hu _
    exact hsafe u hu

end Line

/-! ### Strictly peaked types -/

section Strict

variable {V X E : Type*} [DecidableEq V] [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (pos : X → E) (ideal : V → X)

/-- Acceptable for all strictly peaked types: concave utilities whose maximum
    is attained only at the member's ideal. -/
def AcceptableStrict (S : Finset V) (L : X → ℝ) : Prop :=
  ∀ m ∈ S, ∀ u : E → ℝ, ConcaveOn ℝ Set.univ u → (∀ y, y ≠ pos (ideal m) → u y < u (pos (ideal m))) →
    avg S (fun k => u (mean (S.erase k) fun k => pos (ideal k))) ≤ eu L fun x => u (pos x)

/-- **Strict and weak peaks give the same proposals.** A proposal that every
    member accepts under every strictly peaked type is accepted under every
    type with its maximum at the ideal: subtract ε ‖x − p‖ and let ε go to
    zero. So the results above hold for strictly peaked types as well. -/
theorem acceptable_of_strict {S : Finset V} {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x)
    (h : AcceptableStrict pos ideal S L) : Acceptable pos ideal S L := by
  intro m hm u hu hmax
  set p := pos (ideal m)
  set A := avg S fun k => u (mean (S.erase k) fun k => pos (ideal k))
  set B := eu L fun x => u (pos x)
  set a := avg S fun k => ‖mean (S.erase k) (fun k => pos (ideal k)) - p‖
  have ha : 0 ≤ a := by
    unfold a avg
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hb : 0 ≤ eu L fun x => ‖pos x - p‖ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hL0 x) (norm_nonneg _)
  have key : ∀ ε, 0 < ε → A ≤ B + ε * a := by
    intro ε hε
    have hconc : ConcaveOn ℝ Set.univ fun y => u y - ε * ‖y - p‖ := by
      have : ConvexOn ℝ Set.univ fun y : E => ε * ‖y - p‖ := by
        have h1 : ConvexOn ℝ Set.univ fun y : E => ‖y - p‖ :=
          (convexOn_norm convex_univ).comp_affineMap (AffineMap.id ℝ E - AffineMap.const ℝ E p)
            |>.congr fun y _ => by simp
        exact h1.smul hε.le |>.congr fun y _ => by simp [smul_eq_mul]
      exact hu.sub this
    have hpeak : ∀ y, y ≠ p → u y - ε * ‖y - p‖ < u p - ε * ‖p - p‖ := fun y hy => by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      have := hmax y
      simp only [sub_self, norm_zero, mul_zero, sub_zero]
      nlinarith
    have hacc := h m hm _ hconc hpeak
    have e1 : (avg S fun k => u (mean (S.erase k) fun k => pos (ideal k)) -
        ε * ‖mean (S.erase k) (fun k => pos (ideal k)) - p‖) = A - ε * a := by
      unfold A a avg
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have e2 : (eu L fun x => u (pos x) - ε * ‖pos x - p‖) = B - ε * eu L fun x => ‖pos x - p‖ := by
      unfold B eu
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2] at hacc
    nlinarith
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le ha with h0 | hpos
  · have := key 1 one_pos; rw [← h0] at this; linarith
  · have := key ((A - B) / (2 * a)) (div_pos (by linarith) (by linarith))
    have e : (A - B) / (2 * a) * a = (A - B) / 2 := by field_simp
    rw [e] at this
    linarith

end Strict

end CoreCautious
