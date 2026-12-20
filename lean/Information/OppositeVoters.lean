/-
  Proposition 4 of *Bounds from Criteria*
  (`notes/strategy/strategic-information/bounds.md`, Section 4): the odd functions in
  the row space of the strategic count have dimension d − e.

  Setting. Types T with an opposite type `opp t`. A function r on types is a
  row: what a voter of each type adds. Its even part is
  ½ (r(t) + r(opp t)) (`ev`), and r is odd if its even part is constant. The
  row space V is any subspace of functions on types that contains the
  constants (for a strategic count, the span of its rows and the size of the
  electorate). Write d + 1 for its dimension and e + 1 for that of the even
  parts of its members, so that d and e do not count constants.

  * `odd_eq_sup`: the odd functions in V are the kernel of the even part on V
    plus the constants.
  * `prop4`: dim(odd functions in V) + dim(even parts of V) = dim V + 1, that
    is, the odd functions in V have dimension d − e, not counting constants.
  * `odd_lt`: if some member of V is not odd, the odd functions in V have
    smaller dimension than V.
  * `prop6` (Proposition 6): if all pairs of opposite voters add the same vector
    to the count and the summary of a poll does not change with it, profiles
    with the same odd part have the same summary. `prop6_fails`: if two pairs
    add different vectors, the count tells such profiles apart.
-/

module

public import Mathlib

@[expose] public section

open Module

namespace OppositeVoters

variable {T : Type*} [Fintype T] (opp : T → T)

/-- The even part of a function on types. -/
def ev : (T → ℚ) →ₗ[ℚ] (T → ℚ) := (1 / 2 : ℚ) • (LinearMap.id + LinearMap.funLeft ℚ ℚ opp)

omit [Fintype T] in
lemma ev_apply (r : T → ℚ) (t : T) : ev opp r t = (r t + r (opp t)) / 2 := by
  simp only [ev, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.funLeft_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

omit [Fintype T] in
lemma ev_one : ev opp (1 : T → ℚ) = 1 := by
  funext t
  rw [ev_apply]
  simp only [Pi.one_apply]
  norm_num

/-- The constant functions. -/
def consts : Submodule ℚ (T → ℚ) := Submodule.span ℚ {1}

/-- The odd functions in V: those whose even part is constant. -/
def odd (V : Submodule ℚ (T → ℚ)) : Submodule ℚ (T → ℚ) :=
  V ⊓ (consts (T := T)).comap (ev opp)

omit [Fintype T] in
/-- The odd functions in V are the kernel of the even part on V plus the
    constants. -/
theorem odd_eq_sup (V : Submodule ℚ (T → ℚ)) (h1 : (1 : T → ℚ) ∈ V) :
    odd opp V = (V ⊓ LinearMap.ker (ev opp)) ⊔ consts := by
  ext r
  simp only [odd, consts, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_sup,
    LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hV, c, hc⟩
    refine ⟨r - c • 1, ⟨V.sub_mem hV (V.smul_mem c h1), ?_⟩, c • 1, ⟨c, rfl⟩, sub_add_cancel r _⟩
    rw [map_sub, map_smul, ev_one, hc, sub_self]
  · rintro ⟨y, ⟨hyV, hy⟩, z, ⟨c, rfl⟩, rfl⟩
    refine ⟨V.add_mem hyV (V.smul_mem c h1), c, ?_⟩
    rw [map_add, hy, zero_add, map_smul, ev_one]

/-- The kernel of the even part on V has dimension dim V − dim ev(V). -/
lemma finrank_ker (V : Submodule ℚ (T → ℚ)) :
    finrank ℚ (V.map (ev opp)) + finrank ℚ ↥(V ⊓ LinearMap.ker (ev opp)) = finrank ℚ V := by
  have h := LinearMap.finrank_range_add_finrank_ker ((ev opp).domRestrict V)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  have e1 : (LinearMap.ker (ev opp)).comap V.subtype =
      (V ⊓ LinearMap.ker (ev opp)).comap V.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [e1]
  exact (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)).symm

/-- **Proposition 4.** dim(odd functions in V) + dim(even parts of V) = dim V + 1. -/
theorem prop4 [Nonempty T] (V : Submodule ℚ (T → ℚ)) (h1 : (1 : T → ℚ) ∈ V) :
    finrank ℚ (odd opp V) + finrank ℚ (V.map (ev opp)) = finrank ℚ V + 1 := by
  have hne : (1 : T → ℚ) ≠ 0 := fun h => by
    have := congr_fun h (Classical.arbitrary T)
    simp at this
  have hnot : (1 : T → ℚ) ∉ V ⊓ LinearMap.ker (ev opp) := fun h => by
    have := (Submodule.mem_inf.mp h).2
    rw [LinearMap.mem_ker, ev_one] at this
    exact hne this
  have hbot : (V ⊓ LinearMap.ker (ev opp)) ⊓ consts = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    obtain ⟨hA, hB⟩ := Submodule.mem_inf.mp hr
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hB
    by_cases hc : c = 0
    · simp [hc]
    · have h1' : (1 : T → ℚ) ∈ V ⊓ LinearMap.ker (ev opp) := by
        have := (V ⊓ LinearMap.ker (ev opp)).smul_mem c⁻¹ hA
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact absurd h1' hnot
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ LinearMap.ker (ev opp))
    (consts (T := T))
  rw [hbot, finrank_bot, add_zero, consts, finrank_span_singleton hne] at hsup
  rw [odd_eq_sup opp V h1, consts, hsup, ← finrank_ker opp V]
  ring

/-- If some member of V is not odd, the odd functions in V have smaller
    dimension than V. -/
theorem odd_lt [Nonempty T] (V : Submodule ℚ (T → ℚ)) (h1 : (1 : T → ℚ) ∈ V)
    (hnot : ¬ V ≤ odd opp V) : finrank ℚ (odd opp V) < finrank ℚ V := by
  have h4 := prop4 opp V h1
  -- the even parts contain the constants and something more
  have hc : consts ≤ V.map (ev opp) := by
    rw [consts, Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨1, h1, ev_one opp⟩
  have hne : consts ≠ V.map (ev opp) := by
    intro heq
    apply hnot
    intro r hr
    refine ⟨hr, ?_⟩
    show ev opp r ∈ consts
    rw [heq]
    exact ⟨r, hr, rfl⟩
  have hlt : finrank ℚ (consts (T := T)) < finrank ℚ (V.map (ev opp)) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hc hne)
  have hone : finrank ℚ (consts (T := T)) = 1 := by
    rw [consts]
    exact finrank_span_singleton fun h => by
      have := congr_fun h (Classical.arbitrary T)
      simp at this
  omega

/-! ### Proposition 6: the worst case sees what the count sees -/

section Pairs

variable {R Y : Type*}

/-- The strategic count of a profile with n t voters of type t, who each add the column `col t`. -/
def count (col : T → R → ℚ) (n : T → ℤ) (r : R) : ℚ := ∑ t, (n t : ℚ) * col t r

/-- A number of pairs of opposite voters is even as a number of voters. -/
lemma even_sum {opp : T → T} (hinv : ∀ t, opp (opp t) = t) (hfix : ∀ t, opp t ≠ t) {d : T → ℤ}
    (hd : ∀ t, d (opp t) = d t) : ∃ k : ℤ, ∑ t, d t = 2 * k := by
  have h : ((∑ t, d t : ℤ) : ZMod 2) = 0 := by
    push_cast
    refine Finset.sum_involution (fun t _ => opp t) (fun t _ => ?_) (fun t _ _ => hfix t)
      (fun t _ => Finset.mem_univ _) fun t _ => hinv t
    rw [hd t, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
  exact ⟨k, by exact_mod_cast hk⟩

/-- **Proposition 6.** If every pair of opposite voters adds the same vector w to the count, and adding w does
not change the summary that a poll reports, then two profiles with the same odd part, the
same numbers n t − n (opp t), have the same summary at the poll. So whether the poll is
self-confirming, and who wins at it, depends on the profile only through its odd part. -/
theorem prop6 {opp : T → T} (hinv : ∀ t, opp (opp t) = t) (hfix : ∀ t, opp t ≠ t)
    {col : T → R → ℚ} {w : R → ℚ} (hw : ∀ t r, col t r + col (opp t) r = w r)
    {summary : (R → ℚ) → Y} (hs : ∀ v, summary (v + w) = summary v) {n n' : T → ℤ}
    (hodd : ∀ t, n t - n (opp t) = n' t - n' (opp t)) :
    summary (count col n) = summary (count col n') := by
  have hd : ∀ t, n (opp t) - n' (opp t) = n t - n' t := fun t => by linarith [hodd t]
  obtain ⟨k, hk⟩ := even_sum hinv hfix (d := fun t => n t - n' t) hd
  have hz : ∀ (k : ℤ) v, summary (v + (k : ℚ) • w) = summary v := by
    intro k
    induction k using Int.induction_on with
    | zero => intro v; simp
    | succ i ih =>
      intro v
      rw [show v + (((i : ℤ) + 1 : ℤ) : ℚ) • w = (v + ((i : ℤ) : ℚ) • w) + w by
        push_cast; rw [add_smul, one_smul, add_assoc], hs, ih]
    | pred i ih =>
      intro v
      rw [← hs, show v + ((-(i : ℤ) - 1 : ℤ) : ℚ) • w + w = v + ((-(i : ℤ) : ℤ) : ℚ) • w by
        push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel], ih]
  have key : count col n = count col n' + (k : ℚ) • w := by
    funext r
    let e : T ≃ T := ⟨opp, opp, hinv, hinv⟩
    have h1 : ∑ t, ((n t : ℚ) - n' t) * col t r = ∑ t, ((n t : ℚ) - n' t) * col (opp t) r := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ((n (opp t) : ℚ) - n' (opp t)) = n t - n' t := by exact_mod_cast hd t
      change ((n (opp t) : ℚ) - n' (opp t)) * col (opp t) r = _
      rw [this]
    have h2 : ∑ t, ((n t : ℚ) - n' t) * col t r + ∑ t, ((n t : ℚ) - n' t) * col (opp t) r =
        2 * k * w r := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ => by rw [← mul_add, hw t r],
        ← Finset.sum_mul]
      congr 1
      exact_mod_cast hk
    have h3 : count col n r - count col n' r = ∑ t, ((n t : ℚ) - n' t) * col t r := by
      simp only [count, sub_mul, Finset.sum_sub_distrib]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  rw [key, hz]

/-- The converse direction: if two pairs of opposite voters add different vectors, the count differs between
two profiles with the same odd part. -/
theorem prop6_fails [DecidableEq T] {opp : T → T} (hinv : ∀ t, opp (opp t) = t)
    {col : T → R → ℚ} {t t' : T}
    (hne : (fun r => col t r + col (opp t) r) ≠ fun r => col t' r + col (opp t') r) (n : T → ℤ) :
    ∃ m m' : T → ℤ, (∀ s, m s - m (opp s) = n s - n (opp s)) ∧
      (∀ s, m' s - m' (opp s) = n s - n (opp s)) ∧ (∀ s, n s ≤ m s ∧ n s ≤ m' s) ∧
      count col m ≠ count col m' := by
  let pr : T → T → ℤ := fun a s => (if s = a then 1 else 0) + if s = opp a then 1 else 0
  have hpr : ∀ a s, pr a (opp s) = pr a s := fun a s => by
    have e1 : opp s = a ↔ s = opp a := ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩
    have e2 : opp s = opp a ↔ s = a := ⟨fun h => by rw [← hinv s, h, hinv], fun h => by rw [h]⟩
    simp only [pr, e1, e2]
    ring
  have hc : ∀ a, count col (fun s => n s + pr a s) =
      fun r => count col n r + (col a r + col (opp a) r) := fun a => by
    funext r
    simp [count, pr, add_mul, Finset.sum_add_distrib]
  have h0 : ∀ a s, 0 ≤ pr a s := fun a s => by simp only [pr]; split_ifs <;> norm_num
  refine ⟨fun s => n s + pr t s, fun s => n s + pr t' s, fun s => ?_, fun s => ?_,
    fun s => ⟨by linarith [h0 t s], by linarith [h0 t' s]⟩, fun h => hne ?_⟩
  · dsimp only; rw [hpr]; ring
  · dsimp only; rw [hpr]; ring
  · rw [hc, hc] at h
    funext r
    have := congrFun h r
    simpa using this

end Pairs

end OppositeVoters
