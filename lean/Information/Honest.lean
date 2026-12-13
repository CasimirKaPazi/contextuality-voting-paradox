/-
  Propositions 1 to 4 of *The Honest Axis* (`notes/strategy/strategic-information/honest.md`,
  Sections 2 and 3).

  Voters `V`, candidates `X`; `ν v x` is voter v's normalised utility of x
  (worst at 0, best at 1), `s v x` the score v gives x.
  * `honest_round`: the honest score, k ν rounded to a whole score, is
    within one half of k ν.
  * `prop2`: if every score is within one half of k ν and w has the largest
    total score, then for every candidate y the sum of ν for w is at least
    the sum for y minus n/k. Each total, divided by k, is within n/(2k) of the
    sum of ν.


  Proposition 1. Types form any set `U`; a ballot adds `b u` to the count, and
  the target is `ν u`. The count holds the sums of the targets (`Contains`)
  when profiles, as multisets of types, with the same count have the same
  sums.
  * `contains_iff`: this holds exactly when `ν` is an additive (ℤ-linear)
    function of `b`, defined on the group the ballots generate. The note says
    "one linear function"; that is the same for ballots with whole or
    rational entries, but not for real ones: `contains_ex` and
    `not_linear_ex` give two types adding 1 and √2, whose count holds the
    sums while no ℝ-linear map recovers the targets.
  * `no_finite_method`: with normalised utilities (`NU`, worst at 0, best
    at 1) and three distinct candidates, no method with finitely many ballots
    holds the sums. With two candidates the claim fails: plurality recovers
    the normalised utilities, which are 0 and 1 (`two_candidates`).
  * That score voting with a continuous scale and round ballots hold the sums
    is the identity map, and is not stated.

  Proposition 3, on utilities `ν`: the favourites are read off the ranking
  (`favourite_of_ranking`); two profiles with the same ranking and different
  candidates above the mean (`approval_not_of_ranking`), and two with the
  same candidates above the mean and different rankings
  (`ranking_not_of_approval`). That every honest ballot is a function of the
  utilities is the definition.

  Proposition 4, with the valuation of ballots of `StrategicInformation.lean`
  at the belief `flat` in which all pairwise ties are equally likely, where
  the coefficient of a candidate is m times its utility above the mean
  (`coef_flat`): the honest ballot is a best reply under approval among all
  ballots in [0, 1] (`prop4_approval`), under plurality (`prop4_plurality`),
  under Borda among all rearrangements of its scores (`prop4_borda`, by the
  rearrangement inequality), and under round ballots among all ballots with
  ∑ s² = m (`prop4_round`, by Cauchy–Schwarz). Under score voting, at every
  belief, a ballot with an intermediate score is not the unique best reply
  (`prop4_score`).
-/

module

public import Mathlib
public import Information.StrategicInformation

@[expose] public section

open Finset

namespace Honest

/-- The honest score is within one half of k ν. -/
lemma honest_round (k ν : ℝ) : |(round (k * ν) : ℝ) - k * ν| ≤ 1 / 2 := by
  rw [abs_sub_comm]
  exact abs_sub_round _

variable {V X : Type} [Fintype V]

/-- **Proposition 2.** The winner of score voting with honest scores 0 to k
    has a sum of normalised utilities within n/k of the largest. -/
theorem prop2 (k : ℕ) (hk : 0 < k) (ν s : V → X → ℝ) (hs : ∀ v x, |s v x - k * ν v x| ≤ 1 / 2)
    (w : X) (hw : ∀ y, ∑ v, s v y ≤ ∑ v, s v w) (y : X) :
    ∑ v, ν v y - (Fintype.card V : ℝ) / k ≤ ∑ v, ν v w := by
  have hA : ∀ x, |∑ v, s v x - k * ∑ v, ν v x| ≤ (Fintype.card V : ℝ) / 2 := fun x =>
    calc |∑ v, s v x - k * ∑ v, ν v x| = |∑ v, (s v x - k * ν v x)| := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ v, |s v x - k * ν v x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : V, (1 / 2 : ℝ) := Finset.sum_le_sum fun v _ => hs v x
      _ = (Fintype.card V : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  obtain ⟨hw1, hw2⟩ := abs_le.mp (hA w)
  obtain ⟨hy1, hy2⟩ := abs_le.mp (hA y)
  have hwy := hw y
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (k : ℝ) * ((Fintype.card V : ℝ) / k) = Fintype.card V := by
    field_simp [hkpos.ne']
  have key : (k : ℝ) * (∑ v, ν v y - (Fintype.card V : ℝ) / k) ≤ k * ∑ v, ν v w := by
    rw [mul_sub, hkn]
    linarith
  exact le_of_mul_le_mul_left key hkpos

/-! ### Proposition 1: which methods hold the utilitarian sums -/

section Prop1

open Finsupp

variable {U Y : Type*}


lemma sum_map_toMultiset {G : Type*} [AddCommMonoid G] (f : U →₀ ℕ) (g : U → G) :
    ((Finsupp.toMultiset f).map g).sum = f.sum (fun u n => n • g u) := by
  classical
  rw [Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun a n => n • a) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]

/-- The count of ballots `b` holds the sums of `ν`: profiles with the same count have the same
    sums. -/
def Contains {ι : Type*} (b : U → ι → ℝ) (ν : U → Y → ℝ) : Prop :=
  ∀ P Q : Multiset U, (P.map b).sum = (Q.map b).sum → (P.map ν).sum = (Q.map ν).sum

/-- One voter: the target is a function of what the ballot adds. -/
lemma Contains.single {ι : Type*} {b : U → ι → ℝ} {ν : U → Y → ℝ} (h : Contains b ν)
    {u v : U} (huv : b u = b v) : ν u = ν v := by
  simpa using h {u} {v} (by simpa using huv)

/-- An integer combination of ballots as the difference of two profiles. -/
lemma lc_eq {G : Type*} [AddCommGroup G] (g : U → G) (z : U →₀ ℤ) :
    Finsupp.linearCombination ℤ g z
      = ((Finsupp.toMultiset (z.mapRange Int.toNat (by simp))).map g).sum
        - ((Finsupp.toMultiset ((-z).mapRange Int.toNat (by simp))).map g).sum := by
  classical
  rw [sum_map_toMultiset, sum_map_toMultiset, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun u n => n • g u) (fun _ => zero_smul _ _),
    Finsupp.sum_mapRange_index (h := fun u n => n • g u) (fun _ => zero_smul _ _)]
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr (by simp) fun u _ => ?_
  simp only
  rcases le_total 0 (z u) with h | h
  · rw [Int.toNat_of_nonpos (by omega : -z u ≤ 0), zero_smul, sub_zero, ← natCast_zsmul,
      Int.toNat_of_nonneg h]
  · rw [Int.toNat_of_nonpos h, zero_smul, zero_sub, ← natCast_zsmul,
      Int.toNat_of_nonneg (by omega : 0 ≤ -z u), neg_zsmul, neg_neg]

/-- **Proposition 1**, the criterion: the count holds the sums exactly when the target is an
    additive (ℤ-linear) function of what the ballot adds, defined on the group the ballots
    generate. -/
theorem contains_iff {ι : Type*} (b : U → ι → ℝ) (ν : U → Y → ℝ) :
    Contains b ν ↔ ∃ L : LinearMap.range (Finsupp.linearCombination ℤ b) →ₗ[ℤ] (Y → ℝ),
      ∀ u, ν u = L ⟨b u, ⟨Finsupp.single u 1, by simp⟩⟩ := by
  classical
  constructor
  · intro h
    have hker : LinearMap.ker (Finsupp.linearCombination ℤ b)
        ≤ LinearMap.ker (Finsupp.linearCombination ℤ ν) := by
      intro z hz
      rw [LinearMap.mem_ker] at hz ⊢
      rw [lc_eq] at hz ⊢
      exact sub_eq_zero.mpr (h _ _ (sub_eq_zero.mp hz))
    refine ⟨((LinearMap.ker _).liftQ _ hker).comp
      ((Finsupp.linearCombination ℤ b).quotKerEquivRange.symm : _ →ₗ[ℤ] _), fun u => ?_⟩
    have : (Finsupp.linearCombination ℤ b).quotKerEquivRange.symm
        ⟨b u, ⟨Finsupp.single u 1, by simp⟩⟩ = Submodule.Quotient.mk (Finsupp.single u 1) := by
      rw [LinearEquiv.symm_apply_eq]
      ext1
      simp
    simp [this]
  · rintro ⟨L, hL⟩ P Q hPQ
    let bb : U → LinearMap.range (Finsupp.linearCombination ℤ b) :=
      fun u => ⟨b u, ⟨Finsupp.single u 1, by simp⟩⟩
    have key : ∀ P : Multiset U, (P.map ν).sum = L ((P.map bb).sum) := by
      intro P
      induction P using Multiset.induction_on with
      | empty => simp
      | cons u P ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, map_add, ih]
        rw [hL u]
    have coe : ∀ P : Multiset U, (((P.map bb).sum : _) : ι → ℝ) = (P.map b).sum := by
      intro P
      rw [show (((P.map bb).sum : _) : ι → ℝ) = (Submodule.subtype _) ((P.map bb).sum) from rfl,
        map_multiset_sum, Multiset.map_map]
      rfl
    rw [key P, key Q]
    congr 1
    exact Subtype.ext (by rw [coe, coe, hPQ])

/-- Linear over ℝ is too much to ask when ballots have real entries: two types adding 1 and √2
    to the count, with targets 1 and 0. -/
noncomputable def bEx : Bool → Unit → ℝ := fun t _ => if t then 1 else Real.sqrt 2
def νEx : Bool → Unit → ℝ := fun t _ => if t then 1 else 0

lemma count_bEx (P : Multiset Bool) :
    (P.map bEx).sum () = (P.count true : ℝ) + (P.count false : ℝ) * Real.sqrt 2 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons t P ih =>
    cases t <;> simp [bEx, ih] <;> ring

lemma count_νEx (P : Multiset Bool) : (P.map νEx).sum () = (P.count true : ℝ) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons t P ih =>
    cases t
    · simp [νEx, ih]
    · simp [νEx, ih]; ring

theorem contains_ex : Contains bEx νEx := by
  intro P Q h
  have h' := congrFun h ()
  rw [count_bEx, count_bEx] at h'
  have hirr := irrational_sqrt_two
  have hc : (P.count false : ℝ) = Q.count false := by
    by_contra hne
    apply hirr
    refine ⟨((Q.count true : ℚ) - P.count true) / ((P.count false : ℚ) - Q.count false), ?_⟩
    have hne' : (P.count false : ℝ) - Q.count false ≠ 0 := sub_ne_zero.mpr hne
    push_cast
    field_simp
    linarith
  have ht : (P.count true : ℝ) = Q.count true := by
    rw [hc] at h'; linarith
  funext x
  rw [count_νEx, count_νEx, ht]

theorem not_linear_ex : ¬ ∃ L : (Unit → ℝ) →ₗ[ℝ] (Unit → ℝ), ∀ t, νEx t = L (bEx t) := by
  rintro ⟨L, hL⟩
  have h1 := congrFun (hL true) ()
  have h0 := congrFun (hL false) ()
  have hs : bEx false = Real.sqrt 2 • bEx true := by
    funext x; simp [bEx]
  rw [hs, map_smul] at h0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [← h1] at h0
  simp [νEx] at h0 h1
  have := Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)
  linarith

/-- Normalised utilities: worst at 0, best at 1. -/
def NU (Y : Type*) := {v : Y → ℝ // (∃ x, v x = 0) ∧ (∃ x, v x = 1) ∧ ∀ x, 0 ≤ v x ∧ v x ≤ 1}

/-- **Proposition 1**, finitely many ballots: with three candidates or more, no method with
    finitely many ballots holds the normalised sums. -/
theorem no_finite_method {B ι : Type*} [Finite B] [DecidableEq Y] (β : NU Y → B) (c : B → ι → ℝ)
    {x y z : Y} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Contains (fun v => c (β v)) (fun v : NU Y => v.1) := by
  intro h
  let g : Set.Icc (0 : ℝ) 1 → NU Y := fun t =>
    ⟨fun w => if w = x then 1 else if w = y then t.1 else 0,
     ⟨⟨z, by simp [hxz.symm, hyz.symm]⟩, ⟨x, by simp⟩, fun w => by
        have := t.2
        simp only
        split_ifs <;> constructor <;> linarith [this.1, this.2]⟩⟩
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  obtain ⟨t, t', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t => β (g t))
  have := congrFun (h.single (show c (β (g t)) = c (β (g t')) by rw [heq])) y
  simp [g, hxy.symm] at this
  exact hne (Subtype.ext this)

/-- With two candidates, plurality (two ballots) recovers the normalised utilities. -/
theorem two_candidates :
    ∃ (β : NU (Fin 2) → Fin 2) (c : Fin 2 → Fin 2 → ℝ),
      ∀ v : NU (Fin 2), c (β v) = v.1 := by
  refine ⟨fun v => if v.1 0 = 1 then 0 else 1, fun b => Pi.single b 1, fun v => ?_⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := v.2
  funext w
  by_cases h0 : v.1 0 = 1
  · have ha1 : a = 1 := by
      fin_cases a
      · simp at ha; rw [ha] at h0; norm_num at h0
      · rfl
    subst ha1
    fin_cases w <;> simp [h0, ha]
  · have hb1 : b = 1 := by
      fin_cases b
      · exact absurd hb h0
      · rfl
    subst hb1
    have ha0 : a = 0 := by
      fin_cases a
      · rfl
      · simp at ha hb; rw [ha] at hb; norm_num at hb
    subst ha0
    fin_cases w <;> simp [ha, hb]

/-! ### Proposition 3: the honest order

Honest ballots read off the normalised utilities `ν`: the ranking (`above`), the candidates
above the mean (`approves`) and the favourites (`favourite`). -/

def above (ν : Y → ℝ) (x y : Y) : Prop := ν y < ν x
def approves [Fintype Y] (ν : Y → ℝ) (x : Y) : Prop := (∑ y, ν y) / Fintype.card Y < ν x
def favourite (ν : Y → ℝ) (x : Y) : Prop := ∀ y, ν y ≤ ν x

theorem favourite_of_ranking (ν : Y → ℝ) (x : Y) : favourite ν x ↔ ∀ y, ¬ above ν y x := by
  simp [favourite, above]

theorem approval_not_of_ranking :
    above ![1, 9/10, 0] = above ![(1 : ℝ), 1/10, 0] ∧
      approves ![(1 : ℝ), 9/10, 0] ≠ approves ![(1 : ℝ), 1/10, 0] := by
  refine ⟨?_, fun h => ?_⟩
  · funext x y
    fin_cases x <;> fin_cases y <;> simp [above] <;> norm_num
  · have := congrFun h 1
    simp [approves, Fin.sum_univ_three] at this
    norm_num at this

theorem ranking_not_of_approval :
    approves ![(1 : ℝ), 1/10, 0] = approves ![(1 : ℝ), 0, 1/10] ∧
      above ![(1 : ℝ), 1/10, 0] ≠ above ![(1 : ℝ), 0, 1/10] := by
  refine ⟨?_, fun h => ?_⟩
  · funext x
    fin_cases x <;> simp [approves, Fin.sum_univ_three] <;> norm_num
  · have := congrFun (congrFun h 1) 2
    simp [above] at this
    norm_num at this

end Prop1

/-! ### Proposition 4: honest ballots as best replies -/

section Prop4

open StrategicInformation

variable {Y : Type*} [Fintype Y]


/-- The belief at which all pairwise ties are equally likely. -/
def flat : Y → Y → ℝ := fun _ _ => 1

lemma coef_flat (u : Y → ℝ) (x : Y) :
    coef flat u x = Fintype.card Y * (u x - (∑ y, u y) / Fintype.card Y) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact isEmptyElim x
  have hc : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coef, flat, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

lemma val_flat (u s : Y → ℝ) :
    val flat u s = 2 * Fintype.card Y * ∑ x, s x * (u x - (∑ y, u y) / Fintype.card Y) := by
  rw [val_eq flat (fun _ _ => rfl) u s, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coef_flat]; ring

/-- Approval: the honest ballot, the candidates above the mean, is a best reply. -/
theorem prop4_approval (u s : Y → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1) :
    val flat u s ≤ val flat u (fun x => if (∑ y, u y) / Fintype.card Y < u x then 1 else 0) := by
  have h := approval_best flat (fun _ _ => rfl) u s hs
  have he : approveR flat u = fun x => if (∑ y, u y) / Fintype.card Y < u x then 1 else 0 := by
    funext x
    have hpos : (0 : ℝ) < Fintype.card Y := by
      have : Nonempty Y := ⟨x⟩
      exact_mod_cast Fintype.card_pos
    simp only [approveR, coef_flat]
    congr 1
    apply propext
    constructor
    · intro h; nlinarith
    · intro h; exact mul_pos hpos (by linarith)
  rwa [he] at h

/-- Plurality: a vote for a favourite is a best reply. -/
theorem prop4_plurality [DecidableEq Y] (u : Y → ℝ) {f : Y} (hf : ∀ y, u y ≤ u f) (z : Y) :
    val flat u (fun x => if x = z then 1 else 0) ≤ val flat u (fun x => if x = f then 1 else 0) := by
  rw [val_single flat (fun _ _ => rfl), val_single flat (fun _ _ => rfl), coef_flat, coef_flat]
  have : (0 : ℝ) ≤ Fintype.card Y := by positivity
  nlinarith [hf z]

/-- Borda: the honest ballot, scores in the order of the utilities, is best among its
    rearrangements, which are all Borda ballots. -/
theorem prop4_borda (u b : Y → ℝ) (hb : ∀ x y, u x < u y → b x ≤ b y) (σ : Equiv.Perm Y) :
    val flat u (b ∘ σ) ≤ val flat u b := by
  rw [val_flat, val_flat]
  have hpos : (0 : ℝ) ≤ 2 * Fintype.card Y := by positivity
  apply mul_le_mul_of_nonneg_left _ hpos
  have hm : Monovary b (fun x => u x - (∑ y, u y) / Fintype.card Y) := by
    intro i j h
    exact hb i j (by linarith)
  exact hm.sum_comp_perm_mul_le_sum_mul

/-- Round ballots: the honest ballot, the utilities with mean zero and variance one, is best among
    the ballots with ∑ s² = m. -/
theorem prop4_round (u s : Y → ℝ) (hs : ∑ x, s x ^ 2 = Fintype.card Y)
    (hu : ∑ x, (u x - (∑ y, u y) / Fintype.card Y) ^ 2 ≠ 0) :
    val flat u s ≤ val flat u (fun x => (u x - (∑ y, u y) / Fintype.card Y)
        * (Real.sqrt (Fintype.card Y) / Real.sqrt (∑ x, (u x - (∑ y, u y) / Fintype.card Y) ^ 2))) := by
  set c : Y → ℝ := fun x => u x - (∑ y, u y) / Fintype.card Y with hc
  set N := ∑ x, c x ^ 2
  have hN : 0 < N := lt_of_le_of_ne (by positivity) (Ne.symm hu)
  rw [val_flat, val_flat]
  have hpos : (0 : ℝ) ≤ 2 * Fintype.card Y := by positivity
  apply mul_le_mul_of_nonneg_left _ hpos
  have hrhs : ∑ x, (c x * (Real.sqrt (Fintype.card Y) / Real.sqrt N)) * c x
      = Real.sqrt (Fintype.card Y) * Real.sqrt N := by
    have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    rw [show ∑ x, (c x * (Real.sqrt (Fintype.card Y) / Real.sqrt N)) * c x
        = (Real.sqrt (Fintype.card Y) / Real.sqrt N) * N by
          simp only [N, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
    field_simp
    rw [Real.sq_sqrt hN.le]
  show ∑ x, s x * c x ≤ ∑ x, (c x * (Real.sqrt (Fintype.card Y) / Real.sqrt N)) * c x
  rw [hrhs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s c
  rw [hs] at hcs
  have : ∑ x, s x * c x ≤ Real.sqrt ((Fintype.card Y) * N) :=
    Real.le_sqrt_of_sq_le hcs
  rwa [Real.sqrt_mul (by positivity)] at this

/-- Score voting, any belief: a ballot with an intermediate score is not the unique best reply. -/
theorem prop4_score [DecidableEq Y] (p : Y → Y → ℝ) (hp : ∀ x y, p x y = p y x) (u : Y → ℝ)
    (k : ℕ) (s : Y → ℕ) (hs : ∀ x, s x ≤ k) {x : Y} (h0 : 0 < s x) (hk : s x < k) :
    ∃ s' : Y → ℕ, s' ≠ s ∧ (∀ y, s' y ≤ k) ∧
      val p u (fun y => (s y : ℝ)) ≤ val p u (fun y => (s' y : ℝ)) := by
  rcases le_total 0 (coef p u x) with hc | hc
  · refine ⟨Function.update s x (s x + 1), fun h => ?_, fun y => ?_, ?_⟩
    · have := congrFun h x; simp at this
    · by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, hs y]
    · rw [val_eq p hp, val_eq p hp]
      have : ∑ y, (s y : ℝ) * coef p u y ≤ ∑ y, ((Function.update s x (s x + 1) y : ℕ) : ℝ) * coef p u y := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : y = x
        · subst hy; simp; nlinarith
        · simp [hy]
      linarith
  · refine ⟨Function.update s x (s x - 1), fun h => ?_, fun y => ?_, ?_⟩
    · have := congrFun h x; simp at this; omega
    · by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, hs y]
    · rw [val_eq p hp, val_eq p hp]
      have : ∑ y, (s y : ℝ) * coef p u y ≤ ∑ y, ((Function.update s x (s x - 1) y : ℕ) : ℝ) * coef p u y := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : y = x
        · subst hy
          simp only [Function.update_self]
          rw [Nat.cast_sub (by omega)]
          push_cast; nlinarith
        · simp [hy]
      linarith

end Prop4

end Honest
