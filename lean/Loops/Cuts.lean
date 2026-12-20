module

public import Mathlib

@[expose] public section

/-!
# A total for maps with cuts

The statements of *Where the Fixed Point Goes* (`notes/loops/where-the-fixed-point-goes.md`),
Section 3b, for maps of an interval to itself with no assumption of continuity.

* `crossing` (Proposition 11): any map `f` with `a ≤ f a` and `f b ≤ b` has a point `c` of the
  interval near which, as near as one likes, `f` is at or above the diagonal at one point and at
  or below it at another. So `c` is fixed, or the map jumps across the diagonal at `c`.
* `index_sum` (Proposition 12, the count): signs that start at `+1` and end at `-1`, with no
  zero between, change downwards once more than upwards.
* `total` (Proposition 12): let a map of `[a, b]` to itself be continuous and off the diagonal
  outside a finite set `Z`, which therefore contains every cut and every fixed point. Give a point
  of `Z` the number `+1`, `-1` or `0` by the side of the diagonal on which the map is just before
  and just after it (`index`), with "above" before `a` and "below" after `b`. The numbers add up
  to `1`. `sides_exist`: the sides just before and just after a point are well defined.
  `index_zero`: a point of `Z` that is neither a cut nor fixed has the number `0`.

The note does not say that the fixed points are finitely many. The sum needs it, or that all but
finitely many have the number `0`.
-/

namespace Cuts

/-- **Proposition 11.** A map of an interval that starts at or above the diagonal and ends at or
below it, however it jumps, has a point at which it passes the diagonal. -/
theorem crossing (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (ha : a ≤ f a) (hb : f b ≤ b) :
    ∃ c ∈ Set.Icc a b, ∀ ε > 0,
      (∃ x ∈ Set.Icc a b, |x - c| < ε ∧ x ≤ f x) ∧ (∃ y ∈ Set.Icc a b, |y - c| < ε ∧ f y ≤ y) := by
  set S : Set ℝ := {x | x ∈ Set.Icc a b ∧ x ≤ f x} with hS
  have hne : S.Nonempty := ⟨a, ⟨le_refl a, hab⟩, ha⟩
  have hbd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hc1 : a ≤ sSup S := le_csSup hbd ⟨⟨le_refl a, hab⟩, ha⟩
  have hc2 : sSup S ≤ b := csSup_le hne fun x hx => hx.1.2
  refine ⟨sSup S, ⟨hc1, hc2⟩, fun ε hε => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
    refine ⟨x, hx.1, ?_, hx.2⟩
    have := le_csSup hbd hx
    rw [abs_lt]; constructor <;> linarith
  · rcases eq_or_lt_of_le hc2 with h | h
    · refine ⟨b, ⟨hab, le_refl b⟩, ?_, hb⟩
      rw [h]; simpa using hε
    · set y := min b (sSup S + ε / 2) with hy
      have hy1 : sSup S < y := lt_min h (by linarith)
      have hy2 : y ≤ b := min_le_left _ _
      have hy3 : y ≤ sSup S + ε / 2 := min_le_right _ _
      refine ⟨y, ⟨by linarith, hy2⟩, ?_, ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · by_contra hcon
        have : y ∈ S := ⟨⟨by linarith, hy2⟩, le_of_lt (not_le.mp hcon)⟩
        exact absurd (le_csSup hbd this) (not_le.mpr hy1)

/-- **Proposition 12**, the count. Along a list of signs `+1` and `-1`, half the sum of the
changes from each to the next is half of first minus last: one if the list starts at `+1` and
ends at `-1`. -/
theorem index_sum (s : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (s i - s (i + 1)) = s 0 - s n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-! ### Proposition 12 for maps of an interval -/

open Filter Topology Set

/-- The side of the diagonal on which the map is at `x`: `1` above, `-1` otherwise. -/
noncomputable def side (f : ℝ → ℝ) (x : ℝ) : ℤ := if x < f x then 1 else -1

lemma side_or (f : ℝ → ℝ) (x : ℝ) : side f x = 1 ∨ side f x = -1 := by
  unfold side; split_ifs <;> simp

/-- Without cuts and fixed points the side does not change. -/
theorem side_const {f : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, f x ≠ x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : side f x = side f y := by
  have key : ∀ x ∈ s, ∀ y ∈ s, x < f x → ¬y < f y → False := fun x hx y hy h1 h2 => by
    obtain ⟨z, hz, h⟩ := hs.intermediate_value₂ hy hx hf continuousOn_id (not_lt.1 h2) h1.le
    exact h0 z hz h
  unfold side
  split_ifs with h1 h2 h2
  · rfl
  · exact (key x hx y hy h1 h2).elim
  · exact (key y hy x hx h2 h1).elim
  · rfl

/-- The number of a point with the sides `l` before and `r` after it. -/
def index (l r : ℤ) : ℤ := (l - r) / 2

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The sum up to a point `c` from which nothing but the side just before it is seen. -/
lemma sum_before {L R : ℝ → ℤ} (hL0 : L a = 1) (ha : a ≤ f a) (Z : Finset ℝ) :
    ∀ c, a < c → (∀ z ∈ Z, z ∈ Ico a c) →
      (∀ x ∈ Ico a c, x ∉ Z → ContinuousWithinAt f (Ico a c) x ∧ f x ≠ x) →
      (∀ z ∈ Z, a < z → ∀ᶠ x in 𝓝[<] z, side f x = L z) →
      (∀ z ∈ Z, ∀ᶠ x in 𝓝[>] z, side f x = R z) →
      ∀ v, (∀ᶠ x in 𝓝[<] c, side f x = v) → ∑ z ∈ Z, (L z - R z) = 1 - v := by
  induction Z using Finset.induction_on_max with
  | empty =>
    intro c hac _ hc _ _ v hv
    obtain ⟨x, hx, hxc⟩ := (hv.and (Ioo_mem_nhdsLT hac)).exists
    have haa : a ∈ Ico a c := ⟨le_rfl, hac⟩
    have h1 : side f a = 1 := by
      have := (hc a haa (by simp)).2
      simp [side, lt_of_le_of_ne ha this.symm]
    have h2 := side_const isPreconnected_Ico (fun x hx => (hc x hx (by simp)).1)
      (fun x hx => (hc x hx (by simp)).2) haa ⟨hxc.1.le, hxc.2⟩
    rw [← hx, ← h2, h1]; simp
  | insert m Z hm ih =>
    intro c hac hZ hc hl hr v hv
    have hmZ : m ∉ Z := fun h => lt_irrefl _ (hm m h)
    obtain ⟨ham, hmc⟩ := hZ m (Finset.mem_insert_self _ _)
    have hsub : Ioo m c ⊆ Ico a c := fun x hx => ⟨ham.trans hx.1.le, hx.2⟩
    have hout : ∀ x ∈ Ioo m c, x ∉ insert m Z := fun x hx h => by
      rcases Finset.mem_insert.1 h with h | h
      · exact hx.1.ne' h
      · exact lt_asymm hx.1 (hm x h)
    have hRv : R m = v := by
      obtain ⟨x, hx, hxc⟩ := ((hr m (Finset.mem_insert_self _ _)).and (Ioo_mem_nhdsGT hmc)).exists
      obtain ⟨y, hy, hyc⟩ := (hv.and (Ioo_mem_nhdsLT hmc)).exists
      rw [← hx, ← hy]
      exact side_const isPreconnected_Ioo
        (fun x hx => (hc x (hsub hx) (hout x hx)).1.mono hsub)
        (fun x hx => (hc x (hsub hx) (hout x hx)).2) hxc hyc
    rw [Finset.sum_insert hmZ, hRv]
    rcases ham.eq_or_lt with h | h
    · have : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
        have h1 := (hZ z (Finset.mem_insert_of_mem hz)).1
        have h2 := hm z hz
        linarith
      rw [this, ← h, hL0]; simp
    · have hs : Ico a m ⊆ Ico a c := Ico_subset_Ico_right hmc.le
      have := ih m h (fun z hz => ⟨(hZ z (Finset.mem_insert_of_mem hz)).1, hm z hz⟩)
        (fun x hx hxZ => by
          have h1 := hc x (hs hx) fun h => by
            rcases Finset.mem_insert.1 h with h | h
            · exact hx.2.ne h
            · exact hxZ h
          exact ⟨h1.1.mono hs, h1.2⟩)
        (fun z hz => hl z (Finset.mem_insert_of_mem hz))
        (fun z hz => hr z (Finset.mem_insert_of_mem hz)) (L m)
        (hl m (Finset.mem_insert_self _ _) h)
      rw [this]; ring

/-- **Proposition 12.** The numbers of the fixed points and the cuts add up to one. -/
theorem total (hab : a < b) (ha : a ≤ f a) (hb : f b ≤ b) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, z ∈ Icc a b)
    (hc : ∀ x ∈ Icc a b, x ∉ Z → ContinuousWithinAt f (Icc a b) x ∧ f x ≠ x)
    {L R : ℝ → ℤ} (hL0 : L a = 1) (hR0 : R b = -1)
    (hL : ∀ z ∈ Z, a < z → ∀ᶠ x in 𝓝[<] z, side f x = L z)
    (hR : ∀ z ∈ Z, z < b → ∀ᶠ x in 𝓝[>] z, side f x = R z) :
    ∑ z ∈ Z, index (L z) (R z) = 1 := by
  have hs : Ico a b ⊆ Icc a b := Ico_subset_Icc_self
  have hLv : ∀ z ∈ Z, L z = 1 ∨ L z = -1 := fun z hz => by
    rcases (hZ z hz).1.eq_or_lt with h | h
    · exact Or.inl (h ▸ hL0)
    · obtain ⟨x, hx⟩ := (hL z hz h).exists
      exact hx ▸ side_or f x
  have hRv : ∀ z ∈ Z, R z = 1 ∨ R z = -1 := fun z hz => by
    rcases (hZ z hz).2.eq_or_lt with h | h
    · exact Or.inr (h ▸ hR0)
    · obtain ⟨x, hx⟩ := (hR z hz h).exists
      exact hx ▸ side_or f x
  have h2 : ∑ z ∈ Z, (L z - R z) = 2 := by
    by_cases hbZ : b ∈ Z
    · have := sum_before hL0 ha (Z.erase b) b hab
        (fun z hz => ⟨(hZ z (Finset.mem_of_mem_erase hz)).1,
          lt_of_le_of_ne (hZ z (Finset.mem_of_mem_erase hz)).2 (Finset.ne_of_mem_erase hz)⟩)
        (fun x hx hxZ => by
          have h1 := hc x (hs hx) fun h => hxZ (Finset.mem_erase.2 ⟨hx.2.ne, h⟩)
          exact ⟨h1.1.mono hs, h1.2⟩)
        (fun z hz => hL z (Finset.mem_of_mem_erase hz))
        (fun z hz => hR z (Finset.mem_of_mem_erase hz)
          (lt_of_le_of_ne (hZ z (Finset.mem_of_mem_erase hz)).2 (Finset.ne_of_mem_erase hz)))
        (L b) (hL b hbZ hab)
      rw [← Finset.add_sum_erase Z _ hbZ, this, hR0]; ring
    · have hlt : ∀ z ∈ Z, z < b := fun z hz =>
        lt_of_le_of_ne (hZ z hz).2 fun h => hbZ (h ▸ hz)
      obtain ⟨h1, h3⟩ := hc b ⟨hab.le, le_rfl⟩ hbZ
      have hev : ∀ᶠ x in 𝓝[<] b, side f x = -1 := by
        have h4 : ∀ᶠ x in 𝓝[Icc a b] b, f x < x :=
          h1.eventually_lt continuousWithinAt_id (lt_of_le_of_ne hb h3)
        have h5 : 𝓝[<] b ≤ 𝓝[Icc a b] b := by
          rw [← nhdsWithin_Ico_eq_nhdsLT hab]
          exact nhdsWithin_mono _ hs
        filter_upwards [h5 h4] with x hx
        simp [side, not_lt.2 hx.le]
      have := sum_before hL0 ha Z b hab (fun z hz => ⟨(hZ z hz).1, hlt z hz⟩)
        (fun x hx hxZ => ⟨(hc x (hs hx) hxZ).1.mono hs, (hc x (hs hx) hxZ).2⟩) hL
        (fun z hz => hR z hz (hlt z hz)) (-1) hev
      rw [this]; norm_num
  have h3 : ∑ z ∈ Z, (L z - R z) = 2 * ∑ z ∈ Z, index (L z) (R z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases hLv z hz with h | h <;> rcases hRv z hz with h' | h' <;> rw [h, h'] <;> decide
  omega

/-- The sides just before and just after a point are well defined. -/
theorem sides_exist (Z : Finset ℝ)
    (hc : ∀ x ∈ Icc a b, x ∉ Z → ContinuousWithinAt f (Icc a b) x ∧ f x ≠ x) {z : ℝ}
    (hz : z ∈ Icc a b) :
    (a < z → ∃ v, ∀ᶠ x in 𝓝[<] z, side f x = v) ∧
      (z < b → ∃ v, ∀ᶠ x in 𝓝[>] z, side f x = v) := by
  have hfar : ∀ᶠ x in 𝓝 z, x ∉ Z.erase z :=
    (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  have hgap : ∀ m n, Ioo m n ⊆ Icc a b → (∀ x ∈ Ioo m n, x ∉ Z) →
      ∀ x ∈ Ioo m n, ∀ y ∈ Ioo m n, side f x = side f y := fun m n h1 h2 x hx y hy =>
    side_const isPreconnected_Ioo (fun x hx => (hc x (h1 hx) (h2 x hx)).1.mono h1)
      (fun x hx => (hc x (h1 hx) (h2 x hx)).2) hx hy
  constructor
  · intro h
    obtain ⟨m, hm, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1
      (inter_mem (mem_nhdsWithin_of_mem_nhds hfar) (Ioo_mem_nhdsLT h))
    obtain ⟨y, hy⟩ := exists_between (show m < z from hm)
    refine ⟨side f y, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show m < z from hm)] with x hx
    refine hgap m z (fun x hx => ⟨(hsub hx).2.1.le, hx.2.le.trans hz.2⟩) (fun x hx h => ?_) x hx y hy
    exact (hsub hx).1 (Finset.mem_erase.2 ⟨hx.2.ne, h⟩)
  · intro h
    obtain ⟨n, hn, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h).1
      (inter_mem (mem_nhdsWithin_of_mem_nhds hfar) (Ioo_mem_nhdsGT h))
    obtain ⟨y, hy⟩ := exists_between (show z < n from hn)
    refine ⟨side f y, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show z < n from hn)] with x hx
    refine hgap z n (fun x hx => ⟨hz.1.trans hx.1.le, (hsub hx).2.2.le⟩) (fun x hx h => ?_) x hx y hy
    exact (hsub hx).1 (Finset.mem_erase.2 ⟨hx.1.ne', h⟩)

/-- A point that is neither a cut nor fixed has the number `0`. -/
theorem index_zero {z : ℝ} {l r : ℤ} (hf : ContinuousAt f z) (h0 : f z ≠ z)
    (hl : ∀ᶠ x in 𝓝[<] z, side f x = l) (hr : ∀ᶠ x in 𝓝[>] z, side f x = r) :
    index l r = 0 := by
  have hev : ∀ᶠ x in 𝓝 z, side f x = side f z := by
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [hf.eventually_lt continuousAt_id h] with x hx
      simp only [id] at hx
      simp [side, not_lt.2 hx.le, not_lt.2 h.le]
    · filter_upwards [continuousAt_id.eventually_lt hf h] with x hx
      simp only [id] at hx
      simp [side, hx, h]
  obtain ⟨x, hx, hx'⟩ := (hl.and (mem_nhdsWithin_of_mem_nhds hev)).exists
  obtain ⟨y, hy, hy'⟩ := (hr.and (mem_nhdsWithin_of_mem_nhds hev)).exists
  rw [← hx, ← hy, hx', hy']; simp [index]

end Cuts
