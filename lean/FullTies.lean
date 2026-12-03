/-
  Proposition 14 of *Equality of Voters and Alternatives*
  (`notes/equality-of-voters-and-alternatives.md`, Section 8 and Appendix C):
  what proportionality, neutrality and independence of clones force where all
  margins are zero.

  Setting. A profile says how many voters cast each strict ranking of m
  candidates (`Pr m`); `FT` are those with all margins zero. `IsRule` are the
  assumptions on the rule L, all on these profiles only: lotteries, neutral,
  proportional as the note defines it (the lottery of a union is the average,
  weighted by the sizes), and independent of clones. Clones are needed only
  where a candidate is replaced by two and every ballot occurs once in either
  order (`clone`), and only for the other candidates; this is weaker than the
  note's assumption. `randomBallot_isRule`: random ballot satisfies them.

  * `weights` (Step 1): the rule adds up weights of positions. Proportionality
    makes size times lottery additive on the fully tied profiles, which extends
    to a linear map over the rationals (`exists_linear`), averaged over the
    renamings.
  * `progression` (Step 2): the weights between the first and the last position
    form an arithmetic progression.
  * `three_parts` (Step 3), `two_parts` (Step 4).
  * `prop14a`, `prop14b`, `prop14c` (Step 5, the three statements).

  A difference in Step 2. The note shows that the change Δ under cloning is a
  combination of the comparisons and averages it over renamings. Here two pairs
  of rankings with the same margins have the same sum of Δ (`four`). Exchanging y
  with a neighbour changes one margin only (`sg_swap`), so it changes Δ by the
  same amount at every position, and the progression follows from three such
  exchanges.
-/

module

public import Mathlib
public import StrategicCount

@[expose] public section

open Finset

namespace FullTies

open Equiv (Perm)

variable {m : ℕ}

/-! ### Profiles -/

/-- A profile of strict rankings: how many voters cast each ranking. A ranking r
    gives candidate y the position r y, 0 being the first. -/
abbrev Pr (m : ℕ) := Perm (Fin m) → ℕ

/-- The comparison of u and v on the ranking r. -/
def sg (r : Perm (Fin m)) (u v : Fin m) : ℤ := if r u < r v then 1 else if r v < r u then -1 else 0

/-- All margins are zero. -/
def FT (p : Pr m) : Prop := ∀ u v, ∑ r, (p r : ℤ) * sg r u v = 0

/-- The number of voters. -/
def size (p : Pr m) : ℕ := ∑ r, p r

/-- The number of voters who rank y first. -/
def top (p : Pr m) (y : Fin m) : ℕ := ∑ r, if (r y).val = 0 then p r else 0

/-- The number of voters who rank y last. -/
def bot (p : Pr m) (y : Fin m) : ℕ := ∑ r, if (r y).val + 1 = m then p r else 0

/-- The candidates renamed by σ. -/
def act (σ : Perm (Fin m)) (p : Pr m) : Pr m := fun r => p (r * σ)

/-- The position of the old candidates and of the clones x and x′, the clone x′
    being the last candidate, directly below x (b = true) or above it. -/
def insPos (r : Perm (Fin m)) (x : Fin m) (b : Bool) : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases (if b then (r x).succ else (r x).castSucc) fun y =>
    if y = x then (if b then (r x).castSucc else (r x).succ)
    else if r x < r y then (r y).succ else (r y).castSucc

lemma insPos_inj (r : Perm (Fin m)) (x : Fin m) (b : Bool) : Function.Injective (insPos r x b) := by
  have hr : ∀ {y z : Fin m}, (r y).val = (r z).val → y = z := fun h => r.injective (Fin.ext h)
  intro y z h
  have h' := congrArg Fin.val h
  revert h'
  refine Fin.lastCases ?_ (fun y => ?_) y <;> refine Fin.lastCases ?_ (fun z => ?_) z
  · intro _; rfl
  · intro h'
    exfalso
    simp only [insPos, Fin.lastCases_last, Fin.lastCases_castSucc] at h'
    by_cases hz : z = x
    · cases b <;> simp [hz] at h'
    · have : (r x).val ≠ (r z).val := fun e => hz (hr e).symm
      cases b <;> simp only [hz, ite_false, Fin.lt_def, Bool.false_eq_true, ite_true] at h' <;>
        split_ifs at h' <;> simp at h' <;> omega
  · intro h'
    exfalso
    simp only [insPos, Fin.lastCases_last, Fin.lastCases_castSucc] at h'
    by_cases hz : y = x
    · cases b <;> simp [hz] at h'
    · have : (r x).val ≠ (r y).val := fun e => hz (hr e).symm
      cases b <;> simp only [hz, ite_false, Fin.lt_def, Bool.false_eq_true, ite_true] at h' <;>
        split_ifs at h' <;> simp at h' <;> omega
  · intro h'
    simp only [insPos, Fin.lastCases_castSucc] at h'
    congr 1
    by_cases hy : y = x <;> by_cases hz : z = x
    · rw [hy, hz]
    · exfalso
      have : (r x).val ≠ (r z).val := fun e => hz (hr e).symm
      cases b <;> simp only [hy, hz, ite_false, Fin.lt_def, Bool.false_eq_true, ite_true] at h' <;>
        split_ifs at h' <;> simp at h' <;> omega
    · exfalso
      have : (r x).val ≠ (r y).val := fun e => hy (hr e).symm
      cases b <;> simp only [hy, hz, ite_false, Fin.lt_def, Bool.false_eq_true, ite_true] at h' <;>
        split_ifs at h' <;> simp at h' <;> omega
    · apply hr
      simp only [hy, hz, ite_false, Fin.lt_def] at h'
      split_ifs at h' <;> simp at h' <;> omega

/-- The ranking r with the clone x′ inserted next to x. -/
noncomputable def ins (r : Perm (Fin m)) (x : Fin m) (b : Bool) : Perm (Fin (m + 1)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (insPos_inj r x b))

lemma ins_apply (r : Perm (Fin m)) (x : Fin m) (b : Bool) (y : Fin (m + 1)) :
    ins r x b y = insPos r x b y := rfl

lemma ins_old (r : Perm (Fin m)) {x y : Fin m} (h : y ≠ x) (b : Bool) :
    ins r x b y.castSucc = if r x < r y then (r y).succ else (r y).castSucc := by
  rw [ins_apply, insPos, Fin.lastCases_castSucc, ite_eq_right h]

/-- **Cloning**: x is replaced by two clones, every ballot once in either order. -/
noncomputable def clone (x : Fin m) (p : Pr m) : Pr (m + 1) :=
  fun r' => ∑ r, ∑ b : Bool, if ins r x b = r' then p r else 0

/-- Sums over the profile with clones. -/
lemma sum_clone {M : Type*} [CommSemiring M] (x : Fin m) (p : Pr m) (f : Perm (Fin (m + 1)) → M) :
    ∑ r', (clone x p r' : M) * f r' = ∑ r, (p r : M) * (f (ins r x true) + f (ins r x false)) := by
  simp only [clone, Nat.cast_sum, Finset.sum_mul, Fintype.sum_bool]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [add_mul, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
  ring

/-! ### The conditions on the rule -/

/-- The assumptions of Proposition 14, on the profiles with all margins zero. A
    rule gives every number of candidates m and profile a lottery; it depends on
    how many voters cast each ranking (anonymous). -/
structure IsRule (L : (m : ℕ) → Pr m → Fin m → ℝ) : Prop where
  nonneg : ∀ m p, FT p → p ≠ 0 → ∀ y, 0 ≤ L m p y
  total : ∀ m p, 0 < m → FT p → p ≠ 0 → ∑ y, L m p y = 1
  neutral : ∀ m p, FT p → p ≠ 0 → ∀ σ y, L m (act σ p) (σ y) = L m p y
  /-- Proportional: the lottery of a union is the average, weighted by the sizes. -/
  prop : ∀ m (p q : Pr m), FT p → FT q → p ≠ 0 → q ≠ 0 → ∀ y,
    (size (p + q) : ℝ) * L m (p + q) y = size p * L m p y + size q * L m q y
  /-- Independent of clones, for two clones that each ballot has in either order. -/
  clones : ∀ m (p : Pr m), FT p → p ≠ 0 → ∀ x y, y ≠ x →
    L (m + 1) (clone x p) y.castSucc = L m p y

/-! ### Step 1: weights of the positions -/

lemma FT.add {p q : Pr m} (hp : FT p) (hq : FT q) : FT (p + q) := fun u v => by
  have := hp u v; have := hq u v
  simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  omega

lemma FT.zero : FT (0 : Pr m) := fun u v => by simp

lemma size_add (p q : Pr m) : size (p + q) = size p + size q := by
  simp [size, Finset.sum_add_distrib]

lemma size_pos {p : Pr m} (h : p ≠ 0) : 0 < size p := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  exact (Nat.pos_of_ne_zero hr).trans_le (Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
    (mem_univ r))

/-- The fully tied profiles. -/
def S (m : ℕ) : AddSubmonoid (Pr m) where
  carrier := {p | FT p}
  add_mem' := FT.add
  zero_mem' := FT.zero

/-- The lottery times the number of voters, an additive map. -/
noncomputable def F {L : (m : ℕ) → Pr m → Fin m → ℝ} (hL : IsRule L) (m : ℕ) :
    S m →+ (Fin m → ℝ) where
  toFun p := fun y => size p.1 * L m p.1 y
  map_zero' := by funext y; simp [size]
  map_add' p q := by
    funext y
    by_cases hp : p.1 = 0
    · simp [hp, size]
    by_cases hq : q.1 = 0
    · simp [hq, size]
    exact hL.prop m _ _ p.2 q.2 hp hq y

/-- An additive map on a monoid of profiles is the restriction of a linear map. -/
lemma exists_linear {R W : Type*} [Fintype R] [AddCommGroup W] [Module ℚ W]
    (T : AddSubmonoid (R → ℕ)) (f : T →+ W) :
    ∃ ψ : (R → ℚ) →ₗ[ℚ] W, ∀ p : T, f p = ψ fun r => (p.1 r : ℚ) := by
  classical
  let c : T → R → ℚ := fun p r => (p.1 r : ℚ)
  obtain ⟨ψ, hψ⟩ := StrategicCount.factor (Finsupp.linearCombination ℚ c)
    (Finsupp.linearCombination ℚ fun p => f p) (by
      intro a ha
      rw [LinearMap.mem_ker] at ha ⊢
      -- clear the denominators
      let d : ℕ := ∏ p ∈ a.support, (a p).den
      have hd : (d : ℚ) ≠ 0 := by
        exact_mod_cast (Finset.prod_pos fun p _ => (a p).den_pos).ne'
      have hz : ∀ p ∈ a.support, ∃ z : ℤ, (d : ℚ) * a p = z := fun p hp => by
        refine ⟨(∏ q ∈ a.support.erase p, (a q).den : ℕ) * (a p).num, ?_⟩
        have e : d = (a p).den * ∏ q ∈ a.support.erase p, (a q).den :=
          (Finset.mul_prod_erase _ _ hp).symm
        have key : a p * (a p).den = (a p).num := Rat.mul_den_eq_num (a p)
        rw [e]
        push_cast
        linear_combination (∏ q ∈ a.support.erase p, ((a q).den : ℚ)) * key
      choose! z hz using hz
      let P : T := ∑ p ∈ a.support, (z p).toNat • p
      let N : T := ∑ p ∈ a.support, (-z p).toNat • p
      have hzz : ∀ p, ((z p : ℤ) : ℚ) = ((z p).toNat : ℚ) - ((-z p).toNat : ℚ) := fun p => by
        have := Int.toNat_sub_toNat_neg (z p)
        exact_mod_cast this.symm
      have hPN : P = N := by
        refine Subtype.ext (funext fun r => ?_)
        have h1 := congrFun ha r
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at h1
        have h2 : ∑ p ∈ a.support, (z p : ℚ) * (p.1 r : ℚ) = 0 := by
          have h3 : (d : ℚ) * ∑ p ∈ a.support, (a p • c p) r = 0 := by rw [h1]; simp
          rw [Finset.mul_sum] at h3
          rw [← h3]
          refine sum_congr rfl fun p hp => ?_
          simp only [Pi.smul_apply, smul_eq_mul, c]
          rw [← hz p hp]; ring
        have h4 : ((P.1 r : ℕ) : ℚ) - (N.1 r : ℕ) = 0 := by
          rw [← h2]
          have hsm : ∀ (n : ℕ) (p : T), (n • p).1 r = n * p.1 r := fun n p => by
            show (n • p.1) r = _
            simp
          simp only [P, N, AddSubmonoid.coe_finsetSum, Finset.sum_apply, hsm, Nat.cast_sum,
            Nat.cast_mul, ← Finset.sum_sub_distrib]
          exact sum_congr rfl fun p _ => by rw [hzz p]; ring
        exact_mod_cast sub_eq_zero.1 h4
      have h5 := congrArg f hPN
      simp only [P, N, map_sum, map_nsmul] at h5
      have h6 : (d : ℚ) • Finsupp.linearCombination ℚ (fun p => f p) a = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
        have h7 : ∀ p ∈ a.support, (d : ℚ) • a p • f p = (z p).toNat • f p - (-z p).toNat • f p := by
          intro p hp
          rw [smul_smul, hz p hp, hzz p, sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        rw [Finset.sum_congr rfl h7, Finset.sum_sub_distrib, h5, sub_self]
      exact (smul_eq_zero.1 h6).resolve_left hd)
  refine ⟨ψ, fun p => ?_⟩
  have := hψ (Finsupp.single p 1)
  simpa [Finsupp.linearCombination_single, c] using this

lemma FT.act {p : Pr m} (hp : FT p) (σ : Perm (Fin m)) : FT (act σ p) := fun u v => by
  rw [← hp (σ⁻¹ u) (σ⁻¹ v)]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun r => ?_
  simp [FullTies.act, sg]

lemma size_act (σ : Perm (Fin m)) (p : Pr m) : size (act σ p) = size p :=
  Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl

lemma act_ne {p : Pr m} (hp : p ≠ 0) (σ : Perm (Fin m)) : act σ p ≠ 0 := fun h => by
  have h1 := size_pos hp
  rw [← size_act σ, h] at h1
  simp [size] at h1

/-- **Step 1.** On the fully tied profiles with m candidates the rule gives y the
    sum of weights w k, one for each voter who puts y in position k. -/
theorem weights {L : (m : ℕ) → Pr m → Fin m → ℝ} (hL : IsRule L) (m : ℕ) :
    ∃ w : Fin m → ℝ, ∀ p : Pr m, FT p → p ≠ 0 → ∀ y,
      (size p : ℝ) * L m p y = ∑ r, (p r : ℝ) * w (r y) := by
  obtain ⟨ψ, hψ⟩ := exists_linear (S m) (F hL m)
  have hfac : ((Fintype.card (Perm (Fin m)) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun k => (∑ τ : Perm (Fin m), ψ (Pi.single τ⁻¹ 1) (τ k)) / Fintype.card (Perm (Fin m)),
    fun p hp hp0 y => ?_⟩
  -- the value, averaged over the renamings
  have h1 : ∀ σ : Perm (Fin m), (size p : ℝ) * L m p y =
      ∑ r, (p r : ℝ) * ψ (Pi.single (r * σ⁻¹) 1) (σ y) := by
    intro σ
    have h2 := congrFun (hψ ⟨act σ p, hp.act σ⟩) (σ y)
    have h3 : (F hL m ⟨act σ p, hp.act σ⟩) (σ y) = size p * L m p y := by
      show (size (act σ p) : ℝ) * L m (act σ p) (σ y) = _
      rw [size_act, hL.neutral m p hp hp0]
    rw [← h3, h2]
    have h4 : (fun r => ((act σ p r : ℕ) : ℚ)) = ∑ r, (p r : ℚ) • Pi.single (r * σ⁻¹) 1 := by
      funext r'
      rw [Finset.sum_apply, Finset.sum_eq_single (r' * σ)]
      · simp [act]
      · intro r _ hr
        rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
        rintro rfl
        simp at hr
      · simp
    show ψ (fun r => ((act σ p r : ℕ) : ℚ)) (σ y) = _
    rw [h4, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [map_smul, Pi.smul_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have h5 : (Fintype.card (Perm (Fin m)) : ℝ) * ((size p : ℝ) * L m p y) =
      ∑ r, (p r : ℝ) * ∑ τ : Perm (Fin m), ψ (Pi.single τ⁻¹ 1) (τ (r y)) := by
    have h6 : ∑ σ : Perm (Fin m), (size p : ℝ) * L m p y =
        ∑ σ : Perm (Fin m), ∑ r, (p r : ℝ) * ψ (Pi.single (r * σ⁻¹) 1) (σ y) :=
      sum_congr rfl fun σ _ => h1 σ
    rw [Finset.sum_const, card_univ, nsmul_eq_mul] at h6
    rw [h6, Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight r⁻¹) _ _ fun σ => ?_
    simp
  simp only [mul_div_assoc']
  rw [← Finset.sum_div, ← h5]
  field_simp

/-! ### Cloning -/

/-- The candidate of which an old candidate or the clone is a copy. -/
def back (x : Fin m) : Fin (m + 1) → Fin m := Fin.lastCases x id

lemma sg_ins (r : Perm (Fin m)) (x : Fin m) (u v : Fin (m + 1)) :
    sg (ins r x true) u v + sg (ins r x false) u v = 2 * sg r (back x u) (back x v) := by
  have hr : ∀ {y : Fin m}, y ≠ x → (r y).val ≠ (r x).val := fun h e => h (r.injective (Fin.ext e))
  have hl : ∀ b, ins r x b (Fin.last m) = if b then (r x).succ else (r x).castSucc := fun b => by
    rw [ins_apply, insPos, Fin.lastCases_last]
  have hx : ∀ b, ins r x b x.castSucc = if b then (r x).castSucc else (r x).succ := fun b => by
    rw [ins_apply, insPos, Fin.lastCases_castSucc, ite_eq_left rfl]
  refine Fin.lastCases ?_ (fun u => ?_) u <;> refine Fin.lastCases ?_ (fun v => ?_) v
  · simp [sg]
  · simp only [back, Fin.lastCases_last, Fin.lastCases_castSucc, id, sg, hl]
    by_cases hv : v = x
    · subst hv; simp [hx, Fin.lt_def]
    · have := hr hv
      simp only [ins_old r hv, Fin.lt_def, ite_true, Bool.false_eq_true, ite_false,
        apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  · simp only [back, Fin.lastCases_last, Fin.lastCases_castSucc, id, sg, hl]
    by_cases hv : u = x
    · subst hv; simp [hx, Fin.lt_def]
    · have := hr hv
      simp only [ins_old r hv, Fin.lt_def, ite_true, Bool.false_eq_true, ite_false,
        apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  · simp only [back, Fin.lastCases_castSucc, id, sg]
    by_cases hu : u = x <;> by_cases hv : v = x
    · subst hu hv; simp
    · subst hu
      have := hr hv
      simp only [ins_old r hv, hx, Fin.lt_def, ite_true, Bool.false_eq_true, ite_false,
        apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    · subst hv
      have := hr hu
      simp only [ins_old r hu, hx, Fin.lt_def, ite_true, Bool.false_eq_true, ite_false,
        apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    · have h1 := hr hu
      have h2 := hr hv
      simp only [ins_old r hu, ins_old r hv, Fin.lt_def, apply_ite Fin.val, Fin.val_succ,
        Fin.val_castSucc]
      split_ifs <;> omega

lemma FT.clone {p : Pr m} (hp : FT p) (x : Fin m) : FT (clone x p) := fun u v => by
  have h := sum_clone (M := ℤ) x p fun r' => sg r' u v
  rw [h]
  simp only [sg_ins]
  have := hp (back x u) (back x v)
  rw [← mul_zero (2 : ℤ), ← this, Finset.mul_sum]
  exact sum_congr rfl fun r _ => by ring

lemma size_clone (x : Fin m) (p : Pr m) : size (clone x p) = 2 * size p := by
  have h := sum_clone (M := ℕ) x p fun _ => 1
  simp only [Nat.cast_id, mul_one] at h
  rw [size, h, size, Finset.mul_sum]
  exact sum_congr rfl fun r _ => by ring

lemma ne_zero_of_size {p : Pr m} (h : 0 < size p) : p ≠ 0 := fun h' => by simp [h', size] at h

lemma clone_ne {p : Pr m} (hp : p ≠ 0) (x : Fin m) : clone x p ≠ 0 := by
  have h := size_pos hp
  exact ne_zero_of_size (by rw [size_clone]; omega)

lemma top_clone {x y : Fin m} (h : y ≠ x) (p : Pr m) :
    top (clone x p) y.castSucc = 2 * top p y := by
  have h1 := sum_clone (M := ℕ) x p fun r' => if (r' y.castSucc).val = 0 then 1 else 0
  simp only [Nat.cast_id, mul_ite, mul_one, mul_zero] at h1
  rw [top, h1, top, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [ins_old r h, Fin.lt_def]
  split_ifs <;> simp_all
  omega

lemma bot_clone {x y : Fin m} (h : y ≠ x) (p : Pr m) :
    bot (clone x p) y.castSucc = 2 * bot p y := by
  have h1 := sum_clone (M := ℕ) x p fun r' => if (r' y.castSucc).val + 1 = m + 1 then 1 else 0
  simp only [Nat.cast_id, mul_ite, mul_one, mul_zero] at h1
  rw [bot, h1, bot, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h2 := (r x).isLt
  have h3 : (r y).val ≠ (r x).val := fun e => h (r.injective (Fin.ext e))
  simp only [ins_old r h, Fin.lt_def]
  split_ifs <;> simp_all <;> omega

/-! ### Step 2: clones -/

/-- The profile with every ranking once is fully tied. -/
lemma FT.one : FT (1 : Pr m) := fun u v => by
  have h : ∑ r : Perm (Fin m), sg r u v = - ∑ r : Perm (Fin m), sg r u v := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap u v))]
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [sg, Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    split_ifs with h1 h2 <;> first | rfl | (exact absurd h1 h2.not_gt)
  simp only [Pi.one_apply, Nat.cast_one, one_mul]
  omega

lemma one_ne : (1 : Pr m) ≠ 0 := fun h => by simpa using congrFun h 1

/-- A function on the rankings whose sum over every fully tied profile vanishes
    takes equal sums on two pairs of rankings with the same margins. -/
lemma four {Δ : Perm (Fin m) → ℝ} (h : ∀ p : Pr m, FT p → p ≠ 0 → ∑ r, (p r : ℝ) * Δ r = 0)
    {a b c d : Perm (Fin m)} (hm : ∀ u v, sg a u v + sg b u v = sg c u v + sg d u v) :
    Δ a + Δ b = Δ c + Δ d := by
  have e1 := h 1 FT.one one_ne
  simp only [Pi.one_apply, Nat.cast_one, one_mul] at e1
  let p : Pr m := fun r => 2 + ((if r = a then 1 else 0) + if r = b then 1 else 0) -
    ((if r = c then 1 else 0) + if r = d then 1 else 0)
  have hpr : ∀ r, ((p r : ℕ) : ℤ) = 2 + ((if r = a then 1 else 0) + if r = b then 1 else 0) -
      ((if r = c then 1 else 0) + if r = d then 1 else 0) := fun r => by
    simp only [p]; split_ifs <;> norm_num
  have hp : FT p := fun u v => by
    have h1 := FT.one u v
    simp only [Pi.one_apply, Nat.cast_one, one_mul] at h1
    simp only [hpr, sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.mul_sum, h1]
    have := hm u v
    omega
  by_cases hp0 : p = 0
  · -- then every ranking is c and d, and there is one ranking only
    have h2 : ∀ r, c = r ∧ d = r := fun r => by
      have h3 := congrFun hp0 r
      simp only [p, Pi.zero_apply] at h3
      split_ifs at h3
      exact ⟨by simp_all, by simp_all⟩
    rw [← (h2 a).1, ← (h2 b).2]
  have h2 := h p hp hp0
  have hprR : ∀ r, ((p r : ℕ) : ℝ) = 2 + ((if r = a then 1 else 0) + if r = b then 1 else 0) -
      ((if r = c then 1 else 0) + if r = d then 1 else 0) := fun r => by
    have := hpr r
    have h3 := congrArg (Int.cast : ℤ → ℝ) this
    push_cast at h3
    exact h3
  simp only [hprR, sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.mul_sum, e1] at h2
  linarith

/-- Exchanging neighbours changes one comparison only. -/
lemma sg_swap (r : Perm (Fin m)) {y z i j : Fin m} (hij : j.val = i.val + 1) (hy : r y = i)
    (hz : r z = j) (u v : Fin m) : sg r u v - sg (Equiv.swap i j * r) u v =
      2 * ((if u = y ∧ v = z then 1 else 0) - if u = z ∧ v = y then 1 else 0) := by
  have hyi : ∀ u, u = y ↔ (r u).val = i.val := fun u => by
    rw [← hy, ← Fin.ext_iff, r.injective.eq_iff]
  have hzi : ∀ u, u = z ↔ (r u).val = j.val := fun u => by
    rw [← hz, ← Fin.ext_iff, r.injective.eq_iff]
  have hs : ∀ u, ((Equiv.swap i j * r) u).val =
      if (r u).val = i.val then j.val else if (r u).val = j.val then i.val else (r u).val := fun u => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    simp only [Fin.ext_iff]
    split_ifs <;> rfl
  simp only [sg, Fin.lt_def, hs, hyi, hzi]
  generalize (r u).val = a
  generalize (r v).val = b
  split_ifs <;> omega

/-- A ranking with three candidates in given positions. -/
lemma exists_perm {x y z a b c : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∃ r : Perm (Fin m), r x = a ∧ r y = b ∧ r z = c := by
  let s₁ : Perm (Fin m) := Equiv.swap x a
  have h1 : s₁ x = a := Equiv.swap_apply_left _ _
  have n1 : a ≠ s₁ y := fun h => hxy (s₁.injective (h1.trans h))
  let s₂ : Perm (Fin m) := Equiv.swap (s₁ y) b * s₁
  have h2 : s₂ x = a := by
    show Equiv.swap (s₁ y) b (s₁ x) = a
    rw [h1, Equiv.swap_apply_of_ne_of_ne n1 hab]
  have h3 : s₂ y = b := Equiv.swap_apply_left _ _
  have n2 : a ≠ s₂ z := fun h => hxz (s₂.injective (h2.trans h))
  have n3 : b ≠ s₂ z := fun h => hyz (s₂.injective (h3.trans h))
  refine ⟨Equiv.swap (s₂ z) c * s₂, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · show Equiv.swap (s₂ z) c (s₂ x) = a
    rw [h2, Equiv.swap_apply_of_ne_of_ne n2 hac]
  · show Equiv.swap (s₂ z) c (s₂ y) = b
    rw [h3, Equiv.swap_apply_of_ne_of_ne n3 hbc]

variable {L : (m : ℕ) → Pr m → Fin m → ℝ}

/-- The weights as a function on the numbers. -/
lemma weights' (hL : IsRule L) (m : ℕ) : ∃ W : ℕ → ℝ, ∀ p : Pr m, FT p → p ≠ 0 → ∀ y,
    (size p : ℝ) * L m p y = ∑ r, (p r : ℝ) * W (r y).val := by
  obtain ⟨w, hw⟩ := weights hL m
  refine ⟨fun k => if h : k < m then w ⟨k, h⟩ else 0, fun p hp hp0 y => ?_⟩
  rw [hw p hp hp0 y]
  exact sum_congr rfl fun r _ => by simp

/-- **Step 2.** The weights of the positions between the first and the last form
    an arithmetic progression. -/
theorem progression (hL : IsRule L) (hm : 3 ≤ m) {W : ℕ → ℝ}
    (hW : ∀ p : Pr m, FT p → p ≠ 0 → ∀ y, (size p : ℝ) * L m p y = ∑ r, (p r : ℝ) * W (r y).val) :
    ∃ g : ℝ, ∀ i, 1 ≤ i → i + 2 < m → W (i + 1) = W i + g := by
  obtain ⟨W', hW'⟩ := weights' hL (m + 1)
  let x : Fin m := ⟨0, by omega⟩
  let y : Fin m := ⟨1, by omega⟩
  let z : Fin m := ⟨2, by omega⟩
  have hxy : x ≠ y := by simp [x, y]
  have hxz : x ≠ z := by simp [x, z]
  have hyz : y ≠ z := by simp [y, z]
  let Δ : Perm (Fin m) → ℝ := fun r =>
    W' (if r x < r y then (r y).val + 1 else (r y).val) - W (r y).val
  have hΔ : ∀ p : Pr m, FT p → p ≠ 0 → ∑ r, (p r : ℝ) * Δ r = 0 := by
    intro p hp hp0
    have h1 := hW' (clone x p) (hp.clone x) (clone_ne hp0 x) y.castSucc
    rw [hL.clones m p hp hp0 x y hxy.symm, size_clone,
      sum_clone (M := ℝ) x p fun r' => W' (r' y.castSucc).val] at h1
    have h2 := hW p hp hp0 y
    have h3 : ∀ r b, (ins r x b y.castSucc).val = if r x < r y then (r y).val + 1 else (r y).val := by
      intro r b
      rw [ins_old r hxy.symm]
      split_ifs <;> rfl
    simp only [h3] at h1
    simp only [Δ, mul_sub, Finset.sum_sub_distrib]
    rw [← h2]
    simp only [← two_mul, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at h1
    push_cast at h1
    linarith
  -- exchanging the neighbours y and another candidate has the same effect everywhere
  have key : ∀ {t : Fin m} {r r' : Perm (Fin m)} {i j i' j' : Fin m}, j.val = i.val + 1 →
      j'.val = i'.val + 1 → r y = i → r t = j → r' y = i' → r' t = j' →
      Δ r - Δ (Equiv.swap i j * r) = Δ r' - Δ (Equiv.swap i' j' * r') := by
    intro t r r' i j i' j' hij hij' h1 h2 h3 h4
    have := four hΔ (a := r) (b := Equiv.swap i' j' * r') (c := Equiv.swap i j * r) (d := r')
      fun u v => by
        have e1 := sg_swap r hij h1 h2 u v
        have e2 := sg_swap r' hij' h3 h4 u v
        omega
    linarith
  let U : ℕ → ℝ := fun i => W' i - W i
  let D : ℕ → ℝ := fun i => W' (i + 1) - W i
  have hab : ∀ r : Perm (Fin m), (r y).val < (r x).val → Δ r = U (r y).val := fun r h => by
    have : ¬ r x < r y := fun h' => by rw [Fin.lt_def] at h'; omega
    simp only [Δ, this, ite_false, U]
  have hbe : ∀ r : Perm (Fin m), (r x).val < (r y).val → Δ r = D (r y).val := fun r h => by
    have : r x < r y := by rwa [Fin.lt_def]
    simp only [Δ, this, ite_true, D]
  -- y and z exchanged below x
  have hD : ∀ i, 1 ≤ i → ∀ h : i + 1 < m, ∃ r : Perm (Fin m), r y = ⟨i, by omega⟩ ∧
      r z = ⟨i + 1, h⟩ ∧ Δ r - Δ (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ * r) = D i - D (i + 1) := by
    intro i hi h
    obtain ⟨r, h1, h2, h3⟩ := exists_perm (a := (⟨0, by omega⟩ : Fin m)) (b := ⟨i, by omega⟩)
      (c := ⟨i + 1, h⟩) hxy hxz hyz (by simp; omega) (by simp) (by simp)
    refine ⟨r, h2, h3, ?_⟩
    have e1 : (Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩ * r) x = ⟨0, by omega⟩ := by
      rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne (by simp; omega) (by simp)]
    have e2 : (Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩ * r) y = ⟨i + 1, h⟩ := by
      rw [Equiv.Perm.mul_apply, h2, Equiv.swap_apply_left]
    rw [hbe r (by rw [h1, h2]; simp; omega), hbe _ (by rw [e1, e2]; simp), h2, e2]
  -- y and x exchanged
  have hU : ∀ i, ∀ h : i + 1 < m, ∃ r : Perm (Fin m), r y = ⟨i, by omega⟩ ∧ r x = ⟨i + 1, h⟩ ∧
      Δ r - Δ (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ * r) = U i - D (i + 1) := by
    intro i h
    obtain ⟨c, hc⟩ : ∃ c : Fin m, c.val ≠ i ∧ c.val ≠ i + 1 := by
      by_cases h0 : i = 0
      · exact ⟨⟨2, by omega⟩, by simp; omega, by simp; omega⟩
      · exact ⟨⟨0, by omega⟩, by simp; omega, by simp⟩
    obtain ⟨r, h1, h2, -⟩ := exists_perm (a := (⟨i + 1, h⟩ : Fin m)) (b := ⟨i, by omega⟩)
      (c := c) hxy hxz hyz (by simp) (fun e => hc.2 (by rw [← e])) (fun e => hc.1 (by rw [← e]))
    refine ⟨r, h2, h1, ?_⟩
    have e1 : (Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩ * r) x = ⟨i, by omega⟩ := by
      rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_right]
    have e2 : (Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩ * r) y = ⟨i + 1, h⟩ := by
      rw [Equiv.Perm.mul_apply, h2, Equiv.swap_apply_left]
    rw [hab r (by rw [h1, h2]; simp), hbe _ (by rw [e1, e2]; simp), h2, e2]
  have hDD : ∀ i, 1 ≤ i → i + 1 < m → D i - D (i + 1) = D 1 - D 2 := by
    intro i hi h
    obtain ⟨r, h1, h2, h3⟩ := hD i hi h
    obtain ⟨r', h1', h2', h3'⟩ := hD 1 le_rfl (by omega)
    rw [← h3, ← h3']
    exact key rfl rfl h1 h2 h1' h2'
  have hUD : ∀ i, i + 1 < m → U i - D (i + 1) = U 0 - D 1 := by
    intro i h
    obtain ⟨r, h1, h2, h3⟩ := hU i h
    obtain ⟨r', h1', h2', h3'⟩ := hU 0 (by omega)
    rw [← h3, ← h3']
    exact key rfl rfl h1 h2 h1' h2'
  refine ⟨2 * (D 1 - D 2) - (U 0 - D 1), fun i hi h => ?_⟩
  have e1 := hDD i hi (by omega)
  have e2 := hDD (i + 1) (by omega) (by omega)
  have e3 := hUD (i + 1) (by omega)
  have e4 : W (i + 1) - W i = D i - U (i + 1) := by simp only [D, U]; ring
  linarith

/-! ### Step 3: three parts -/

lemma sum_sg (r : Perm (Fin m)) (y : Fin m) : ∑ v, sg r y v = (m : ℤ) - 1 - 2 * (r y).val := by
  have h1 : ∑ v, sg r y v = ∑ k : Fin m, if r y < k then (1 : ℤ) else if k < r y then -1 else 0 :=
    Fintype.sum_equiv r _ _ fun v => rfl
  have h2 : ∀ k : Fin m, (if r y < k then (1 : ℤ) else if k < r y then -1 else 0) =
      (if r y < k then 1 else 0) - if k < r y then 1 else 0 := fun k => by
    split_ifs with h3 h4 <;> first | rfl | (exact absurd h3 h4.not_gt)
  rw [h1]
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_boole]
  have e1 : (univ.filter fun k : Fin m => r y < k) = Finset.Ioi (r y) := by ext; simp
  have e2 : (univ.filter fun k : Fin m => k < r y) = Finset.Iio (r y) := by ext; simp
  rw [e1, e2, Fin.card_Ioi, Fin.card_Iio]
  have := (r y).isLt
  omega

/-- The mean position of every candidate is the middle. -/
lemma sum_pos (p : Pr m) (hp : FT p) (y : Fin m) :
    2 * ∑ r, (p r : ℝ) * (r y).val = size p * ((m : ℝ) - 1) := by
  have h1 : ∑ r, (p r : ℤ) * ((m : ℤ) - 1 - 2 * (r y).val) = 0 := by
    simp only [← sum_sg, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v _ => hp y v
  have h2 := congrArg (Int.cast : ℤ → ℝ) h1
  push_cast at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_left_comm _ (2 : ℝ),
    ← Finset.mul_sum, mul_one] at h2
  have h3 : (size p : ℝ) = ∑ r, (p r : ℝ) := by simp [size]
  rw [h3]
  linarith

/-- **Step 3.** First places, last places and a uniform part. -/
theorem three_parts (hL : IsRule L) (hm : 3 ≤ m) : ∃ a b c : ℝ, ∀ p : Pr m, FT p → p ≠ 0 →
    ∀ y, (size p : ℝ) * L m p y = a * top p y + b * bot p y + c * size p := by
  obtain ⟨W, hW⟩ := weights' hL m
  obtain ⟨g, hg⟩ := progression hL hm hW
  have hlin : ∀ i, 1 ≤ i → i + 1 < m → W i = W 1 - g + g * i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simp
    | succ i hi ih =>
      intro h
      rw [hg i hi (by omega), ih (by omega)]
      push_cast; ring
  refine ⟨W 0 - (W 1 - g), W (m - 1) - (W 1 - g) - g * ((m : ℝ) - 1),
    W 1 - g + g * ((m : ℝ) - 1) / 2, fun p hp hp0 y => ?_⟩
  have hk : ∀ k < m, W k = W 1 - g + g * k + (if k = 0 then W 0 - (W 1 - g) else 0) +
      if k + 1 = m then W (m - 1) - (W 1 - g) - g * ((m : ℝ) - 1) else 0 := by
    intro k hkm
    by_cases h0 : k = 0
    · subst h0
      have : ¬ 0 + 1 = m := by omega
      simp [this]
    by_cases h1 : k + 1 = m
    · have e : m - 1 = k := by omega
      have e2 : (m : ℝ) = k + 1 := by rw [← h1]; push_cast; ring
      rw [e, e2]
      simp [h0, h1]
    · rw [hlin k (by omega) (by omega)]
      simp [h0, h1]
  rw [hW p hp hp0 y, Finset.sum_congr rfl fun r _ => by rw [hk _ (r y).isLt]]
  have h3 := sum_pos p hp y
  have h4 : (size p : ℝ) = ∑ r, (p r : ℝ) := by simp [size]
  have h5 : (top p y : ℝ) = ∑ r, if (r y).val = 0 then (p r : ℝ) else 0 := by simp [top]
  have h6 : (bot p y : ℝ) = ∑ r, if (r y).val + 1 = m then (p r : ℝ) else 0 := by simp [bot]
  rw [h5, h6]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ← Finset.sum_mul,
    mul_left_comm _ g, ← Finset.mul_sum, Finset.mul_sum (a := W 0 - (W 1 - g))]
  rw [← h4]
  have e1 : ∀ c : ℝ, ∑ r, (if (r y).val = 0 then (p r : ℝ) * c else 0) =
      ∑ r, if (r y).val = 0 then c * (p r : ℝ) else 0 := fun c =>
    sum_congr rfl fun r _ => by rw [mul_comm]
  have e2 : ∀ c : ℝ, ∑ r, (if (r y).val + 1 = m then (p r : ℝ) * c else 0) =
      c * ∑ r, if (r y).val + 1 = m then (p r : ℝ) else 0 := fun c => by
    rw [Finset.mul_sum]; exact sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [e1, e2]
  linear_combination (g / 2) * h3

/-! ### Step 4: no uniform part -/

lemma sum_top (hm : 0 < m) (p : Pr m) : ∑ y, top p y = size p := by
  unfold top size
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (r⁻¹ ⟨0, hm⟩)]
  · simp
  · intro y _ hy
    refine ite_eq_right fun h => hy ?_
    rw [Equiv.Perm.eq_inv_iff_eq]; exact Fin.ext h
  · simp

lemma sum_bot (hm : 0 < m) (p : Pr m) : ∑ y, bot p y = size p := by
  unfold bot size
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (r⁻¹ ⟨m - 1, by omega⟩)]
  · simp; omega
  · intro y _ hy
    refine ite_eq_right fun h => hy ?_
    rw [Equiv.Perm.eq_inv_iff_eq]; exact Fin.ext (by simp; omega)
  · simp

/-- A function of the candidates that no renaming changes. -/
lemma const_mul {f : Fin m → ℝ} (h : ∀ (σ : Perm (Fin m)) y, f (σ y) = f y) (y : Fin m) :
    (m : ℝ) * f y = ∑ z, f z := by
  have : ∀ z, f z = f y := fun z => by
    have := h (Equiv.swap y z) y
    rwa [Equiv.swap_apply_left] at this
  simp [this]

/-- **Step 4.** From three candidates on there is no uniform part. -/
theorem two_parts (hL : IsRule L) (hm : 3 ≤ m) : ∃ α : ℝ, ∀ p : Pr m, FT p → p ≠ 0 →
    ∀ y, (size p : ℝ) * L m p y = α * top p y + (1 - α) * bot p y := by
  obtain ⟨a, b, c, h⟩ := three_parts hL hm
  -- the total
  have h1 : a + b + m * c = 1 := by
    have e1 : ∑ y, (size (1 : Pr m) : ℝ) * L m 1 y = size (1 : Pr m) := by
      rw [← Finset.mul_sum, hL.total m 1 (by omega) FT.one one_ne, mul_one]
    rw [Finset.sum_congr rfl fun y _ => h 1 FT.one one_ne y] at e1
    have e2 : ∑ y, (top (1 : Pr m) y : ℝ) = size (1 : Pr m) := by
      exact_mod_cast sum_top (by omega) 1
    have e3 : ∑ y, (bot (1 : Pr m) y : ℝ) = size (1 : Pr m) := by
      exact_mod_cast sum_bot (by omega) 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e2, e3, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at e1
    have hs : (size (1 : Pr m) : ℝ) ≠ 0 := by exact_mod_cast (size_pos one_ne).ne'
    have e4 : (size (1 : Pr m) : ℝ) * (a + b + m * c) = size (1 : Pr m) * 1 := by linarith
    exact mul_left_cancel₀ hs e4
  -- the uniform profile with one candidate fewer, cloned
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hyx : y ≠ x := by simp [x, y]
  have h2 := h (clone x 1) (FT.one.clone x) (clone_ne one_ne x) y.castSucc
  rw [hL.clones n 1 FT.one one_ne x y hyx, size_clone, top_clone hyx, bot_clone hyx] at h2
  have hs : (size (1 : Pr n) : ℝ) ≠ 0 := by exact_mod_cast (size_pos one_ne).ne'
  have hT : (n : ℝ) * top (1 : Pr n) y = size (1 : Pr n) := by
    rw [const_mul (f := fun y => (top (1 : Pr n) y : ℝ)) (fun σ z => ?_) y]
    · exact_mod_cast sum_top (by omega) 1
    · congr 1
      exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl
  have hB : (n : ℝ) * bot (1 : Pr n) y = size (1 : Pr n) := by
    rw [const_mul (f := fun y => (bot (1 : Pr n) y : ℝ)) (fun σ z => ?_) y]
    · exact_mod_cast sum_bot (by omega) 1
    · congr 1
      exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl
  have hLu : (n : ℝ) * L n 1 y = 1 := by
    rw [const_mul (fun σ z => ?_) y, hL.total n 1 (by omega) FT.one one_ne]
    exact hL.neutral n 1 FT.one one_ne σ z
  have hn : (n : ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                              exact_mod_cast this
  have h3 : a + b + n * c = 1 := by
    push_cast at h2
    have e1 : (n : ℝ) * (2 * size (1 : Pr n) * L n 1 y) = (n : ℝ) * (a * (2 * top (1 : Pr n) y) +
        b * (2 * bot (1 : Pr n) y) + c * (2 * size (1 : Pr n))) := by rw [h2]
    have e2 : (2 * size (1 : Pr n) : ℝ) * (a + b + n * c) = (2 * size (1 : Pr n)) * 1 := by
      linear_combination (2 * size (1 : Pr n) : ℝ) * hLu - e1 - 2 * a * hT - 2 * b * hB
    exact mul_left_cancel₀ (by positivity) e2
  have hc : c = 0 := by push_cast at h1; linarith
  refine ⟨a, fun p hp hp0 z => ?_⟩
  have hb : b = 1 - a := by rw [hc] at h3; linarith
  rw [h p hp hp0 z, hc, hb]
  ring

/-! ### Step 5: the three statements -/

/-- With three candidates the shares of first and last places are equal. -/
lemma top_eq_bot (p : Pr 3) (hp : FT p) (y : Fin 3) : top p y = bot p y := by
  have h1 : ∑ r, (p r : ℤ) * ∑ v, sg r y v = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v _ => hp y v
  simp only [sum_sg] at h1
  have h2 : ∀ r : Perm (Fin 3), (p r : ℤ) * ((3 : ℕ) - 1 - 2 * ((r y).val : ℤ)) =
      2 * ((if (r y).val = 0 then (p r : ℤ) else 0) - if (r y).val + 1 = 3 then (p r : ℤ) else 0) := by
    intro r
    have := (r y).isLt
    have h3 : (r y).val = 0 ∨ (r y).val = 1 ∨ (r y).val = 2 := by omega
    rcases h3 with h | h | h <;> simp [h] <;> ring
  simp only [h2, ← Finset.mul_sum, Finset.sum_sub_distrib] at h1
  have h3 : ((top p y : ℕ) : ℤ) - bot p y = 0 := by
    simp only [top, bot, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    omega
  omega

/-- **Proposition 14 (a).** With three candidates the rule is random ballot. -/
theorem prop14a (hL : IsRule L) (p : Pr 3) (hp : FT p) (hp0 : p ≠ 0) (y : Fin 3) :
    L 3 p y = top p y / size p ∧ top p y = bot p y := by
  obtain ⟨α, h⟩ := two_parts hL (m := 3) le_rfl
  have h1 := h p hp hp0 y
  have hs : (size p : ℝ) ≠ 0 := by exact_mod_cast (size_pos hp0).ne'
  refine ⟨?_, top_eq_bot p hp y⟩
  rw [eq_div_iff hs, mul_comm, h1, ← top_eq_bot p hp y]
  ring

/-- One ballot each of bacd, cabd, dacb and dbca, as positions of a, b, c, d. -/
def p4 : Pr 4 := fun r => if (r 0, r 1, r 2, r 3) ∈
  [((1 : Fin 4), (0 : Fin 4), (2 : Fin 4), (3 : Fin 4)), (1, 2, 0, 3), (1, 3, 2, 0), (3, 1, 2, 0)]
  then 1 else 0

/-- The same with all ballots reversed. -/
def p4' : Pr 4 := fun r => if (r 0, r 1, r 2, r 3) ∈
  [((2 : Fin 4), (3 : Fin 4), (1 : Fin 4), (0 : Fin 4)), (2, 1, 3, 0), (2, 0, 1, 3), (0, 2, 1, 3)]
  then 1 else 0

lemma p4_facts : FT p4 ∧ top p4 0 = 0 ∧ bot p4 0 = 1 ∧ size p4 = 4 := by
  unfold FT; decide +kernel

lemma p4'_facts : FT p4' ∧ top p4' 0 = 1 ∧ bot p4' 0 = 0 ∧ size p4' = 4 := by
  unfold FT; decide +kernel

/-- From four candidates on there is a fully tied profile with a candidate that is
    sometimes last and never first. -/
lemma exists_profile (hm : 4 ≤ m) : ∃ (p : Pr m) (x y : Fin m), y ≠ x ∧ FT p ∧ p ≠ 0 ∧
    top p y = 0 ∧ 0 < bot p y := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2, h3, h4⟩ := p4_facts
    exact ⟨p4, 1, 0, by decide, h1, ne_zero_of_size (by omega), h2, by omega⟩
  | succ n hn ih =>
    obtain ⟨p, x, y, hyx, hp, hp0, h1, h2⟩ := ih
    refine ⟨clone x p, x.castSucc, y.castSucc, fun h => hyx (Fin.castSucc_injective _ h),
      hp.clone x, clone_ne hp0 x, ?_, ?_⟩
    · rw [top_clone hyx, h1]
    · rw [bot_clone hyx]; omega

/-- **Proposition 14 (b).** From four candidates on the rule is a mixture of first
    and last places, with one number α for all numbers of candidates. -/
theorem prop14b (hL : IsRule L) : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ ∀ m, 4 ≤ m → ∀ p : Pr m, FT p →
    p ≠ 0 → ∀ y, L m p y = α * (top p y / size p) + (1 - α) * (bot p y / size p) := by
  have h := fun m (hm : 4 ≤ m) => two_parts hL (m := m) (by omega)
  choose α hα using h
  have hstep : ∀ m (hm : 4 ≤ m), α (m + 1) (by omega) = α m hm := by
    intro m hm
    obtain ⟨p, x, y, hyx, hp, hp0, h1, h2⟩ := exists_profile hm
    have e1 := hα (m + 1) (by omega) (clone x p) (hp.clone x) (clone_ne hp0 x) y.castSucc
    have e2 := hα m hm p hp hp0 y
    rw [hL.clones m p hp hp0 x y hyx, size_clone, top_clone hyx, bot_clone hyx] at e1
    rw [h1] at e1 e2
    push_cast at e1 e2
    have h3 : (0 : ℝ) < bot p y := by exact_mod_cast h2
    have e3 : (bot p y : ℝ) * (1 - α (m + 1) (by omega)) = bot p y * (1 - α m hm) := by linarith
    have := mul_left_cancel₀ h3.ne' e3
    linarith
  have hall : ∀ m (hm : 4 ≤ m), α m hm = α 4 le_rfl := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep n hn, ih]
  obtain ⟨f1, f2, f3, f4⟩ := p4_facts
  obtain ⟨g1, g2, g3, g4⟩ := p4'_facts
  have hp4 : p4 ≠ 0 := ne_zero_of_size (by omega)
  have hp4' : p4' ≠ 0 := ne_zero_of_size (by omega)
  refine ⟨α 4 le_rfl, ?_, ?_, fun m hm p hp hp0 y => ?_⟩
  · have e1 := hα 4 le_rfl p4' g1 hp4' 0
    have e2 := hL.nonneg 4 p4' g1 hp4' 0
    rw [g2, g3, g4] at e1
    push_cast at e1
    linarith
  · have e1 := hα 4 le_rfl p4 f1 hp4 0
    have e2 := hL.nonneg 4 p4 f1 hp4 0
    rw [f2, f3, f4] at e1
    push_cast at e1
    linarith
  · have e1 := hα m hm p hp hp0 y
    rw [hall m hm] at e1
    have hs : (size p : ℝ) ≠ 0 := by exact_mod_cast (size_pos hp0).ne'
    field_simp
    linarith

/-- **Proposition 14 (c).** If a candidate whom no voter ranks first gets nothing,
    the rule is random ballot. -/
theorem prop14c (hL : IsRule L)
    (h0 : ∀ m, 4 ≤ m → ∀ p : Pr m, FT p → p ≠ 0 → ∀ y, top p y = 0 → L m p y = 0) :
    ∀ m, 3 ≤ m → ∀ p : Pr m, FT p → p ≠ 0 → ∀ y, L m p y = top p y / size p := by
  obtain ⟨α, -, -, h⟩ := prop14b hL
  obtain ⟨f1, f2, f3, f4⟩ := p4_facts
  have hp4 : p4 ≠ 0 := ne_zero_of_size (by omega)
  have e1 := h 4 le_rfl p4 f1 hp4 0
  rw [h0 4 le_rfl p4 f1 hp4 0 f2, f2, f3, f4] at e1
  have hα : α = 1 := by push_cast at e1; linarith
  intro m hm p hp hp0 y
  rcases Nat.lt_or_ge m 4 with h4 | h4
  · obtain rfl : m = 3 := by omega
    exact (prop14a hL p hp hp0 y).1
  · rw [h m h4 p hp hp0 y, hα]; ring

/-- **The assumptions can be met**: random ballot satisfies them. -/
theorem randomBallot_isRule : IsRule fun _ p y => (top p y : ℝ) / size p where
  nonneg _ p _ _ y := by positivity
  total m p hm _ hp0 := by
    have hs : (size p : ℝ) ≠ 0 := by exact_mod_cast (size_pos hp0).ne'
    rw [← Finset.sum_div, div_eq_one_iff_eq hs]
    exact_mod_cast sum_top hm p
  neutral _ p _ _ σ y := by
    rw [size_act]
    congr 2
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun r => rfl
  prop _ p q _ _ hp0 hq0 y := by
    have h1 : (size p : ℝ) ≠ 0 := by exact_mod_cast (size_pos hp0).ne'
    have h2 : (size q : ℝ) ≠ 0 := by exact_mod_cast (size_pos hq0).ne'
    have h3 : (size (p + q) : ℝ) ≠ 0 := by
      rw [size_add]; exact_mod_cast (Nat.add_pos_left (size_pos hp0) _).ne'
    have h4 : top (p + q) y = top p y + top q y := by
      simp only [top, Pi.add_apply, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun r _ => by split_ifs <;> rfl
    rw [mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h2, h4]
    push_cast; rfl
  clones _ p _ _ x y hyx := by
    rw [top_clone hyx, size_clone]
    push_cast
    exact mul_div_mul_left _ _ two_ne_zero

end FullTies
