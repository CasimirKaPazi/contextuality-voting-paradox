/-
  Sections 4.1, 4.2 (Lemma 3) and 5 of the draft *Representative Consistency with Lotteries*
  (`papers/drafts/representative-consistency-with-lotteries.md`; working note *Consistency as an
  Extension Problem*, Section 3g): the rules of the family are representatively consistent, and
  the equation on three single votes with its case analysis, and dependent draws.

  A profile is a vector of counts `k : X → ℕ`, a rule a map from profiles to vectors over the
  alternatives, and a grouping a finite family `kd : Fin D → X → ℕ` of non-empty profiles whose
  sum is the profile. Each group draws independently (`twoStage`: the sum over all results `y`
  of the product of the groups' probabilities), every member of a group votes for its result
  (`second`), and the rule is applied again.

  * `sum_prod_mul`, `sum_prod_one`: expectations over independent draws.
  * `phi`, `geo`: the geometric rule with the order given by injective ranks ρ (smaller is
    higher) and ratio r; `sum_geo`: on a set closed upwards it gives `phi` of the set's votes.
  * `expect_phi`: **the key identity** 1 − p(1 − r^g) = r^c, multiplied over the groups, and for
    r = 1 linearity of expectation.
  * `geo_repCons`: the geometric rules are representatively consistent, for 0 ≤ r ≤ 1.
  * `fam`, `fam_repCons`: **the family**, a chain of the alternatives of rank below t on top of a
    geometric rule, is representatively consistent: the first case of Section 4.1, where the
    highest alternative of the chain with a vote is the result of every draw of positive weight,
    and the second, where the family is the geometric rule throughout.

  Three single votes (Section 4.2). `IsRule` collects the hypotheses: lotteries on non-empty
  profiles, the support condition, representative consistency. `e x` is one vote for x and
  `q f x y` the probability q_xy.

  * `cons2`, `cons_pair`: consistency for the grouping into one group and one single voter, and
    for a mixed pair as the group; `q_swap`: q_yx = 1 − q_xy.
  * `two_one`: **Lemma 1 for three voters**: on two votes for x and one for z, x wins with
    P(q_xz) = q_xz/(1 − q_xz(1 − q_xz)).
  * `three`, `star`: x wins on three single votes with q_xy P(q_xz), and so **the equation (∗)**
    q_xy P(q_xz) = q_xz P(q_xy); `three_sum`: the three probabilities add up to one.
  * `tau_eq`, `no_cycle`: **Lemma 3 (a)**: q(1 − q) agrees on two pairs with a common alternative
    when both are positive, and if all three pairs are mixed, "q_uv > 1/2" is not a cycle.
  * `lemma3b`: **Lemma 3 (b)**: if a pair is not mixed, one of the three beats both others for
    certain.

  Dependent draws (Section 5). `DepCons`: consistency for every joint law of the groups' results
  with the given marginals.

  * `ballot_depCons`: **Theorem 3, the random ballot**: it is consistent under dependent draws.
  * `Δ_neg`: **Proposition 4, the sign**: Δ = −r^s(1 − r^g₁)(1 − r^g₂)/(1 − r^n) < 0 for
    0 < r < 1; `expect_two`: the expectation of a function of two indicators with covariance c
    is the one under independent draws plus cΔ. The example of Section 5 (4/5, 2/3, 13/15) is
    computed.

  Remark. The proof admits r = 0, where the geometric rule (with 0⁰ = 1) is the priority rule
  of its order; the draft takes 0 < r ≤ 1 and obtains the priority rules through t ≥ m − 1.
  Not here: Lemmas 1 and 2 in general (the gambler's ruin) and the conclusion of Theorem 1; in
  Theorem 3 the chain on top of the random ballot under dependent draws, and the converse, which
  rests on Theorem 1; districts that count once (Section 5) and districts that count once
  (Section 6).
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace RepConsistency

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Profiles, rules and the two-stage procedure -/

/-- The number of voters of a profile. -/
def size (k : X → ℕ) : ℕ := ∑ x, k x

/-- The votes of a profile for a set of alternatives. -/
def mass (k : X → ℕ) (U : Finset X) : ℕ := ∑ x ∈ U, k x

/-- The profile after the first stage: every member of group d votes for its result `y d`. -/
def second {D : ℕ} (kd : Fin D → X → ℕ) (y : Fin D → X) (z : X) : ℕ :=
  ∑ d, if y d = z then size (kd d) else 0

/-- The lottery of the two-stage procedure with independent draws in the groups. -/
noncomputable def twoStage (f : (X → ℕ) → X → ℝ) {D : ℕ} (kd : Fin D → X → ℕ) (x : X) : ℝ :=
  ∑ y : Fin D → X, (∏ d, f (kd d) (y d)) * f (second kd y) x

/-- Representative consistency: for every grouping into non-empty groups, the two-stage
procedure gives the lottery of the whole profile. -/
def RepCons (f : (X → ℕ) → X → ℝ) : Prop :=
  ∀ (D : ℕ) (kd : Fin D → X → ℕ), (∀ d, 0 < size (kd d)) → ∀ x,
    twoStage f kd x = f (∑ d, kd d) x

/-! ### Expectations over independent draws -/

omit [DecidableEq X] in
/-- The expectation of a product over independent draws is the product of expectations. -/
lemma sum_prod_mul {D : ℕ} (p h : Fin D → X → ℝ) :
    ∑ y : Fin D → X, (∏ d, p d (y d)) * ∏ d, h d (y d) = ∏ d, ∑ z, p d z * h d z := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl (fun y _ => by rw [← prod_mul_distrib])

omit [DecidableEq X] in
/-- With lotteries in the groups, the expectation of a function of one group's result. -/
lemma sum_prod_one {D : ℕ} (p : Fin D → X → ℝ) (hp : ∀ d, ∑ z, p d z = 1) (d : Fin D)
    (g : X → ℝ) : ∑ y : Fin D → X, (∏ e, p e (y e)) * g (y d) = ∑ z, p d z * g z := by
  have := sum_prod_mul p (fun e z => if e = d then g z else 1)
  simp only [prod_ite_eq', mem_univ, ↓reduceIte, mul_ite, mul_one] at this
  rw [this, ← mul_prod_erase univ _ (mem_univ d)]
  simp only [↓reduceIte]
  rw [prod_congr rfl (fun e he => by simp only [ne_of_mem_erase he, ↓reduceIte]; exact hp e),
    prod_const_one,
    mul_one]

/-! ### The geometric rules and the family -/

/-- The probability that the upper alternatives, with s of the n votes, win: the geometric law,
and s/n for r = 1. -/
noncomputable def phi (r : ℝ) (n s : ℕ) : ℝ := if r = 1 then (s : ℝ) / n else (1 - r ^ s) / (1 - r ^ n)

variable (ρ : X → ℕ)

/-- The alternatives at or above x in the order given by the ranks ρ (smaller is higher). -/
def le (x : X) : Finset X := univ.filter fun y => ρ y ≤ ρ x

/-- The alternatives above x. -/
def lt (x : X) : Finset X := univ.filter fun y => ρ y < ρ x

/-- The geometric rule with ratio r and the order ρ. -/
noncomputable def geo (r : ℝ) (k : X → ℕ) (x : X) : ℝ :=
  phi r (size k) (mass k (le ρ x)) - phi r (size k) (mass k (lt ρ x))

/-- The sure lottery. -/
def sure (u : X) (z : X) : ℝ := if z = u then 1 else 0

/-- A set of alternatives closed upwards in the order. -/
def Upper (S : Finset X) : Prop := ∀ x ∈ S, ∀ y, ρ y ≤ ρ x → y ∈ S

variable {ρ}

lemma le_eq_insert (hρ : Function.Injective ρ) (x : X) : le ρ x = insert x (lt ρ x) := by
  ext y
  simp only [le, lt, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inr h
    · exact Or.inl (hρ h)
  · rintro (rfl | h)
    · exact le_rfl
    · exact h.le

omit [DecidableEq X] in
lemma notMem_lt (x : X) : x ∉ lt ρ x := by simp [lt]

lemma mass_le (hρ : Function.Injective ρ) (k : X → ℕ) (x : X) :
    mass k (le ρ x) = mass k (lt ρ x) + k x := by
  unfold mass
  rw [le_eq_insert hρ, sum_insert (notMem_lt x), add_comm]

/-- The geometric rule gives nothing to an alternative without votes. -/
lemma geo_support (hρ : Function.Injective ρ) (r : ℝ) (k : X → ℕ) {x : X} (hx : k x = 0) :
    geo ρ r k x = 0 := by
  simp [geo, mass_le hρ, hx]

/-- **Telescoping**: on a set closed upwards the geometric rule gives the probability of the
upper alternatives, `phi` of their votes. -/
lemma sum_geo (hρ : Function.Injective ρ) (r : ℝ) (k : X → ℕ) :
    ∀ S : Finset X, Upper ρ S →
      ∑ x ∈ S, geo ρ r k x = phi r (size k) (mass k S) - phi r (size k) 0 := by
  intro S
  induction S using Finset.induction_on_max_value (f := ρ) with
  | empty => intro _; simp [mass]
  | insert a s ha hmax' ih =>
    intro hS
    have hmax : ∀ x ∈ s, ρ x < ρ a := fun x hx =>
      lt_of_le_of_ne (hmax' x hx) (fun e => ha (hρ e ▸ hx))
    have hs : Upper ρ s := by
      intro x hx y hy
      have hy' : y ∈ insert a s := hS x (mem_insert_of_mem hx) y hy
      rcases mem_insert.mp hy' with rfl | h
      · exact absurd (lt_of_le_of_lt hy (hmax x hx)) (lt_irrefl _)
      · exact h
    have hle : le ρ a = insert a s := by
      ext y
      simp only [le, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro h
        rcases mem_insert.mp (hS a (mem_insert_self a s) y h) with e | e
        · exact Or.inl e
        · exact Or.inr e
      · rintro (rfl | h)
        · exact le_rfl
        · exact (hmax y h).le
    have hlt : lt ρ a = s := by
      have := le_eq_insert hρ a
      rw [hle] at this
      ext y
      constructor
      · intro hy
        have : y ∈ insert a s := by rw [le_eq_insert hρ a] at hle; rw [← hle]; exact mem_insert_of_mem hy
        rcases mem_insert.mp this with rfl | h
        · exact absurd hy (notMem_lt y)
        · exact h
      · intro hy
        simp only [lt, mem_filter, mem_univ, true_and]
        exact hmax y hy
    rw [sum_insert ha, ih hs, geo, hle, hlt]
    ring

omit [DecidableEq X] in
lemma upper_le (x : X) : Upper ρ (le ρ x) := by
  intro z hz y hy
  simp only [le, mem_filter, mem_univ, true_and] at hz ⊢
  exact hy.trans hz

omit [DecidableEq X] in
lemma upper_lt (x : X) : Upper ρ (lt ρ x) := by
  intro z hz y hy
  simp only [lt, mem_filter, mem_univ, true_and] at hz ⊢
  exact lt_of_le_of_lt hy hz

omit [DecidableEq X] in
lemma upper_univ : Upper ρ (univ : Finset X) := fun _ _ _ _ => mem_univ _

lemma phi_zero (r : ℝ) (n : ℕ) : phi r n 0 = 0 := by simp [phi]

lemma pow_ne_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) {n : ℕ} (hn : 0 < n) : r ^ n ≠ 1 := by
  intro h
  exact hr1 ((pow_eq_one_iff_of_nonneg hr0 hn.ne').mp h)

lemma phi_self {r : ℝ} (hr0 : 0 ≤ r) {n : ℕ} (hn : 0 < n) : phi r n n = 1 := by
  unfold phi
  split_ifs with h
  · exact div_self (by exact_mod_cast hn.ne')
  · exact div_self (sub_ne_zero.mpr (pow_ne_one hr0 h hn).symm)

/-- The geometric rule is a lottery on non-empty profiles. -/
lemma sum_geo_univ (hρ : Function.Injective ρ) {r : ℝ} (hr0 : 0 ≤ r) {k : X → ℕ}
    (hk : 0 < size k) : ∑ x, geo ρ r k x = 1 := by
  rw [sum_geo hρ r k univ upper_univ, phi_zero, sub_zero]
  exact phi_self hr0 hk

/-! ### The geometric rules are consistent (Section 4.1) -/

/-- The size of the profile after the first stage. -/
lemma size_second {D : ℕ} (kd : Fin D → X → ℕ) (y : Fin D → X) :
    size (second kd y) = ∑ d, size (kd d) := by
  unfold size second
  rw [sum_comm]
  exact sum_congr rfl (fun d _ => by simp [size])

lemma mass_second {D : ℕ} (kd : Fin D → X → ℕ) (y : Fin D → X) (U : Finset X) :
    mass (second kd y) U = ∑ d, if y d ∈ U then size (kd d) else 0 := by
  unfold mass second
  rw [sum_comm]
  exact sum_congr rfl (fun d _ => by simp [sum_ite_eq])

omit [Fintype X] [DecidableEq X] in
lemma mass_sum {D : ℕ} (kd : Fin D → X → ℕ) (U : Finset X) :
    mass (∑ d, kd d) U = ∑ d, mass (kd d) U := by
  unfold mass
  simp only [Finset.sum_apply]
  exact sum_comm

omit [DecidableEq X] in
lemma size_sum {D : ℕ} (kd : Fin D → X → ℕ) : size (∑ d, kd d) = ∑ d, size (kd d) := by
  unfold size
  simp only [Finset.sum_apply]
  exact sum_comm

/-- **The key identity**: if each group returns a set U with the probability `phi` of its votes
for U, the expected `phi` of the second-stage votes for U is `phi` of the votes for U. -/
lemma expect_phi {r : ℝ} (hr0 : 0 ≤ r) {D : ℕ} (p : Fin D → X → ℝ) (n c : Fin D → ℕ)
    (hn : ∀ d, 0 < n d) (hp : ∀ d, ∑ z, p d z = 1) (U : Finset X)
    (hU : ∀ d, ∑ z ∈ U, p d z = phi r (n d) (c d)) :
    ∑ y : Fin D → X, (∏ d, p d (y d)) * phi r (∑ d, n d) (∑ d, if y d ∈ U then n d else 0) =
      phi r (∑ d, n d) (∑ d, c d) := by
  by_cases hr1 : r = 1
  · subst hr1
    simp only [phi, ↓reduceIte, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, ← mul_div_assoc]
    rw [← sum_div]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun d _ => ?_)
    rw [sum_prod_one p hp d (fun z => if z ∈ U then (n d : ℝ) else 0)]
    have h := hU d
    simp only [phi, ↓reduceIte] at h
    simp only [mul_ite, mul_zero, ← sum_filter]
    rw [← sum_mul, filter_mem_eq_inter, univ_inter, h]
    field_simp [(Nat.cast_pos.mpr (hn d)).ne']
  · simp only [phi, hr1, ↓reduceIte, ← mul_div_assoc]
    rw [← sum_div]
    congr 1
    simp only [mul_sub, mul_one, sum_sub_distrib, ← prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum, prod_congr rfl (fun d _ => hp d), prod_const_one]
    rw [sum_prod_mul p (fun d z => r ^ (if z ∈ U then n d else 0))]
    have : ∀ d, ∑ z, p d z * r ^ (if z ∈ U then n d else 0) = r ^ c d := by
      intro d
      have h := hU d
      simp only [phi, hr1, ↓reduceIte] at h
      have hnd : (1 : ℝ) - r ^ n d ≠ 0 := sub_ne_zero.mpr (pow_ne_one hr0 hr1 (hn d)).symm
      calc ∑ z, p d z * r ^ (if z ∈ U then n d else 0)
          = ∑ z, (p d z - (1 - r ^ n d) * if z ∈ U then p d z else 0) :=
            sum_congr rfl (fun z _ => by split_ifs <;> ring)
        _ = ∑ z, p d z - (1 - r ^ n d) * ∑ z ∈ U, p d z := by
            rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
        _ = r ^ c d := by rw [hp d, h, mul_div_cancel₀ _ hnd]; ring
    rw [prod_congr rfl (fun d _ => this d)]

/-- **The geometric rules are representatively consistent** (Section 4.1, the case t = 0), for
every ratio 0 ≤ r ≤ 1; r = 0 is the priority rule and r = 1 the random ballot. -/
theorem geo_repCons (hρ : Function.Injective ρ) {r : ℝ} (hr0 : 0 ≤ r) : RepCons (geo ρ r) := by
  intro D kd hkd x
  have hp : ∀ d, ∑ z, geo ρ r (kd d) z = 1 := fun d => sum_geo_univ hρ hr0 (hkd d)
  have key : ∀ U, Upper ρ U → ∑ y : Fin D → X, (∏ d, geo ρ r (kd d) (y d)) *
      phi r (size (second kd y)) (mass (second kd y) U) =
      phi r (size (∑ d, kd d)) (mass (∑ d, kd d) U) := by
    intro U hU
    simp only [size_second, mass_second, size_sum, mass_sum]
    refine expect_phi hr0 _ _ _ hkd hp U (fun d => ?_)
    rw [sum_geo hρ r _ U hU, phi_zero, sub_zero]
  unfold twoStage
  rw [geo, ← key _ (upper_le x), ← key _ (upper_lt x), ← sum_sub_distrib]
  exact sum_congr rfl (fun y _ => by rw [← mul_sub]; rfl)

/-! ### The chain on top (Section 4.1, the family) -/

variable (ρ) in
/-- Some alternative of the chain, the alternatives of rank below t, received a vote. -/
def ChainVoted (t : ℕ) (k : X → ℕ) : Prop := ∃ y, ρ y < t ∧ 0 < k y

variable (ρ) in
/-- x is the highest alternative that received a vote. -/
def IsTop (k : X → ℕ) (x : X) : Prop := 0 < k x ∧ ∀ y, 0 < k y → ρ x ≤ ρ y

variable (ρ) in
/-- **The family**: the highest alternative of the chain that received a vote wins for certain;
if there is none, the geometric rule is applied. -/
noncomputable def fam (t : ℕ) (r : ℝ) (k : X → ℕ) (x : X) : ℝ := by
  classical
  exact if ChainVoted ρ t k then (if IsTop ρ k x then 1 else 0) else geo ρ r k x

lemma fam_support (hρ : Function.Injective ρ) (t : ℕ) (r : ℝ) (k : X → ℕ) {z : X}
    (hz : fam ρ t r k z ≠ 0) : 0 < k z := by
  unfold fam at hz
  split_ifs at hz with h1 h2
  · exact h2.1
  · exact absurd rfl hz
  · by_contra h
    exact hz (geo_support hρ r k (by omega))

omit [Fintype X] [DecidableEq X] in
lemma top_unique (hρ : Function.Injective ρ) {k : X → ℕ} {x y : X} (hx : IsTop ρ k x)
    (hy : IsTop ρ k y) : x = y :=
  hρ (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

omit [DecidableEq X] in
lemma exists_top {k : X → ℕ} (h : ∃ y, 0 < k y) : ∃ x, IsTop ρ k x := by
  classical
  obtain ⟨x, hx, hmin⟩ := (univ.filter fun y => 0 < k y).exists_min_image ρ
    (by obtain ⟨y, hy⟩ := h; exact ⟨y, by simp [hy]⟩)
  simp only [mem_filter, mem_univ, true_and] at hx hmin
  exact ⟨x, hx, hmin⟩

omit [Fintype X] [DecidableEq X] in
lemma pos_sum {D : ℕ} {kd : Fin D → X → ℕ} {z : X} : 0 < (∑ d, kd d) z ↔ ∃ d, 0 < kd d z := by
  simp only [Finset.sum_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_univ, true_and]

lemma pos_second {D : ℕ} {kd : Fin D → X → ℕ} {y : Fin D → X} {z : X}
    (h : 0 < second kd y z) : ∃ d, y d = z := by
  unfold second at h
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  by_contra hno
  push Not at hno
  simp [hno d] at hd

lemma fam_sum (hρ : Function.Injective ρ) {r : ℝ} (hr0 : 0 ≤ r) (t : ℕ) {k : X → ℕ}
    (hk : 0 < size k) : ∑ x, fam ρ t r k x = 1 := by
  classical
  unfold fam
  split_ifs with h
  · obtain ⟨u, hu⟩ := exists_top (ρ := ρ) (k := k) (by obtain ⟨y, -, hy⟩ := h; exact ⟨y, hy⟩)
    rw [sum_eq_single u (fun b _ hb => by
      have hb' : ¬ IsTop ρ k b := fun hb' => hb (top_unique hρ hb' hu)
      simp only [hb', ↓reduceIte]) (by simp)]
    simp [hu]
  · exact sum_geo_univ hρ hr0 hk

/-- **The rules of the family are representatively consistent** (Section 4.1). -/
theorem fam_repCons (hρ : Function.Injective ρ) {r : ℝ} (hr0 : 0 ≤ r) (t : ℕ) :
    RepCons (fam ρ t r) := by
  classical
  intro D kd hkd x
  have hp : ∀ d, ∑ z, fam ρ t r (kd d) z = 1 := fun d => fam_sum hρ hr0 t (hkd d)
  -- on draws of positive weight every group returns an alternative it voted for
  have voted : ∀ y : Fin D → X, (∏ d, fam ρ t r (kd d) (y d)) ≠ 0 → ∀ d, 0 < kd d (y d) :=
    fun y hy d => fam_support hρ t r _ (fun h0 => hy (prod_eq_zero (mem_univ d) h0))
  have total : ∑ y : Fin D → X, ∏ d, fam ρ t r (kd d) (y d) = 1 := by
    rw [← Fintype.prod_sum, prod_congr rfl (fun d _ => hp d), prod_const_one]
  by_cases hc : ChainVoted ρ t (∑ d, kd d)
  · -- the highest alternative u of the chain with a vote is the result of every draw
    obtain ⟨u, hu⟩ := exists_top (ρ := ρ) (k := ∑ d, kd d)
      (by obtain ⟨y, -, hy⟩ := hc; exact ⟨y, hy⟩)
    have same : ∀ y : Fin D → X, (∏ d, fam ρ t r (kd d) (y d)) ≠ 0 →
        fam ρ t r (second kd y) x = fam ρ t r (∑ d, kd d) x := by
      intro y hy
      have hv := voted y hy
      have above : ∀ d, ρ u ≤ ρ (y d) := fun d => hu.2 _ (pos_sum.mpr ⟨d, hv d⟩)
      obtain ⟨d0, hd0⟩ := pos_sum.mp hu.1
      have hut : ρ u < t := by
        obtain ⟨w, hwt, hw⟩ := hc
        exact lt_of_le_of_lt (hu.2 w hw) hwt
      -- group d0 returns u
      have hyd0 : y d0 = u := by
        have hne : fam ρ t r (kd d0) (y d0) ≠ 0 := fun h0 => hy (prod_eq_zero (mem_univ d0) h0)
        have htop0 : IsTop ρ (kd d0) u := ⟨hd0, fun z hz => hu.2 z (pos_sum.mpr ⟨d0, hz⟩)⟩
        have hcv : ChainVoted ρ t (kd d0) := ⟨u, hut, hd0⟩
        unfold fam at hne
        simp only [hcv, ↓reduceIte] at hne
        by_cases htop : IsTop ρ (kd d0) (y d0)
        · exact top_unique hρ htop htop0
        · simp [htop] at hne
      have hsec : IsTop ρ (second kd y) u := by
        refine ⟨?_, fun z hz => ?_⟩
        · unfold second
          refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d0))
          simp only [hyd0, ↓reduceIte]
          exact hkd d0
        · obtain ⟨d, rfl⟩ := pos_second hz
          exact above d
      have hcs : ChainVoted ρ t (second kd y) := ⟨u, hut, hsec.1⟩
      unfold fam
      simp only [hcs, hc, ↓reduceIte]
      by_cases hx : IsTop ρ (∑ d, kd d) x
      · have hx' : IsTop ρ (second kd y) x := by rw [top_unique hρ hx hu]; exact hsec
        simp only [hx, hx', ↓reduceIte]
      · have hx' : ¬ IsTop ρ (second kd y) x := fun h => hx (by rw [top_unique hρ h hsec]; exact hu)
        simp only [hx, hx', ↓reduceIte]
    unfold twoStage
    rw [sum_congr rfl (fun y _ => show (∏ d, fam ρ t r (kd d) (y d)) * fam ρ t r (second kd y) x =
        (∏ d, fam ρ t r (kd d) (y d)) * fam ρ t r (∑ d, kd d) x by
      by_cases h0 : (∏ d, fam ρ t r (kd d) (y d)) = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [same y h0]), ← sum_mul, total, one_mul]
  · -- no vote for the chain: the family is the geometric rule throughout
    have hg : ∀ k : X → ℕ, ¬ ChainVoted ρ t k → fam ρ t r k = geo ρ r k := by
      intro k hk
      funext z
      unfold fam
      simp only [hk, ↓reduceIte]
    have hgd : ∀ d, ¬ ChainVoted ρ t (kd d) := by
      rintro d ⟨z, hzt, hz⟩
      exact hc ⟨z, hzt, pos_sum.mpr ⟨d, hz⟩⟩
    have hsec : ∀ y : Fin D → X, (∏ d, fam ρ t r (kd d) (y d)) ≠ 0 →
        ¬ ChainVoted ρ t (second kd y) := by
      rintro y hy ⟨z, hzt, hz⟩
      obtain ⟨d, rfl⟩ := pos_second hz
      exact hgd d ⟨y d, hzt, voted y hy d⟩
    rw [hg _ hc, ← geo_repCons hρ hr0 D kd hkd x]
    unfold twoStage
    refine sum_congr rfl (fun y _ => ?_)
    by_cases h0 : (∏ d, fam ρ t r (kd d) (y d)) = 0
    · have h0' := h0
      simp only [hg _ (hgd _)] at h0'
      rw [h0, h0', zero_mul, zero_mul]
    · rw [hg _ (hsec y h0)]
      simp only [hg _ (hgd _)]

/-! ### Three single votes (Section 4.2, Lemma 3) -/

/-- A rule: lotteries on non-empty profiles, with the support condition, representatively
consistent. -/
structure IsRule (f : (X → ℕ) → X → ℝ) : Prop where
  nn : ∀ k x, 0 ≤ f k x
  sum : ∀ k, 0 < size k → ∑ x, f k x = 1
  supp : ∀ k x, k x = 0 → f k x = 0
  cons : RepCons f

/-- The profile of one voter for x. -/
def e (x : X) : X → ℕ := fun z => if z = x then 1 else 0

omit [Fintype X] in
lemma e_apply (x z : X) : e x z = if z = x then 1 else 0 := rfl

lemma size_e (x : X) : size (e x) = 1 := by simp [size, e]

omit [DecidableEq X] in
lemma size_add (k l : X → ℕ) : size (k + l) = size k + size l := by
  simp [size, sum_add_distrib]

/-- The probability q_xy that x is elected on one vote for x and one for y. -/
def q (f : (X → ℕ) → X → ℝ) (x y : X) : ℝ := f (e x + e y) x

/-- The probability that x wins on two votes for x and one for z, as a function of q_xz. -/
noncomputable def P (a : ℝ) : ℝ := a / (1 - a * (1 - a))

lemma P_den (a : ℝ) : 0 < 1 - a * (1 - a) := by nlinarith [sq_nonneg (a - 1/2)]

lemma P_zero : P 0 = 0 := by simp [P]

lemma P_one : P 1 = 1 := by simp [P]

/-- P(a) = a only for a = 0 and a = 1. -/
lemma P_fix {a : ℝ} (h : P a = a) : a = 0 ∨ a = 1 := by
  unfold P at h
  rw [div_eq_iff (P_den a).ne'] at h
  have : a * (a * (1 - a)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact Or.inl h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl h1
    · right; linarith

section Rule

variable {f : (X → ℕ) → X → ℝ} (R : IsRule f)
include R

lemma f_single (w z : X) : f (e w) z = if z = w then 1 else 0 := by
  split_ifs with h
  · have hs := R.sum (e w) (by simp only [size_e]; norm_num)
    rw [sum_eq_single w (fun b _ hb => R.supp _ _ (by simp [e, hb])) (by simp)] at hs
    rw [h, hs]
  · exact R.supp _ _ (by simp [e, h])

/-- Consistency for the grouping into a group p and one voter for w. -/
lemma cons2 (p : X → ℕ) (hp : 0 < size p) (w x : X) :
    f (p + e w) x = ∑ a, f p a * f (size p • e a + e w) x := by
  have h := R.cons 2 ![p, e w] (by intro d; fin_cases d <;> simp [hp, size_e]) x
  have hsum : ∑ d, (![p, e w] : Fin 2 → X → ℕ) d = p + e w := by simp [Fin.sum_univ_two]
  rw [hsum] at h
  rw [← h]
  unfold twoStage
  rw [← Equiv.sum_comp (piFinTwoEquiv (fun _ : Fin 2 => X)).symm, Fintype.sum_prod_type]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_eq_single w]
  · have hsec : second ![p, e w] ((piFinTwoEquiv fun _ : Fin 2 => X).symm (a, w)) =
        size p • e a + e w := by
      funext z
      simp [second, Fin.sum_univ_two, e, size_e, eq_comm]
    rw [hsec]
    simp [Fin.prod_univ_two, f_single R]
  · intro b _ hb
    simp [Fin.prod_univ_two, f_single R, hb]
  · simp

lemma q_swap {x y : X} (hxy : x ≠ y) : q f y x = 1 - q f x y := by
  have hs := R.sum (e x + e y) (by simp only [size_add, size_e]; norm_num)
  rw [Fintype.sum_eq_add x y hxy (fun b hb => R.supp _ _ (by simp [e, hb.1, hb.2]))] at hs
  unfold q
  rw [add_comm (e y)]
  linarith

lemma q_nn (x y : X) : 0 ≤ q f x y := R.nn _ _

lemma q_le {x y : X} (hxy : x ≠ y) : q f x y ≤ 1 := by
  have := q_swap R hxy
  have := R.nn (e y + e x) y
  unfold q at *
  linarith

/-- The pair as a group: on a pair and one voter for w, x is elected with
q_xy · f(2e_x + e_w) + q_yx · f(2e_y + e_w). -/
lemma cons_pair {x y : X} (hxy : x ≠ y) (w z : X) :
    f (e x + e y + e w) z =
      q f x y * f (e x + e x + e w) z + q f y x * f (e y + e y + e w) z := by
  have hsz : size (e x + e y) = 2 := by simp only [size_add, size_e]
  rw [cons2 R _ (by omega) w z, hsz, Fintype.sum_eq_add x y hxy (fun b hb => by
    rw [R.supp _ b (by simp [e, hb.1, hb.2]), zero_mul])]
  rw [q, q, add_comm (e y) (e x), two_nsmul, two_nsmul]

/-- **Lemma 1 for three voters**: on two votes for x and one for z, x wins with P(q_xz). -/
lemma two_one {x z : X} (hxz : x ≠ z) : f (e x + e x + e z) x = P (q f x z) := by
  have h1 := cons_pair R hxz x x
  have h2 := cons_pair R hxz z x
  have hzx := q_swap R hxz
  have hxxx : f (e x + e x + e x) x = 1 := by
    have hs := R.sum (e x + e x + e x) (by simp only [size_add, size_e]; norm_num)
    rwa [sum_eq_single x (fun b _ hb => R.supp _ _ (by simp [e, hb])) (by simp)] at hs
  have hzzz : f (e z + e z + e z) x = 0 := R.supp _ _ (by simp [e, hxz])
  rw [hxxx] at h1
  rw [hzzz] at h2
  have hc1 : e x + e x + e z = e x + e z + e x := by abel
  have hc2 : e z + e z + e x = e x + e z + e z := by abel
  rw [← hc1] at h1
  rw [hc2] at h1
  unfold P
  have hd := P_den (q f x z)
  rw [eq_div_iff hd.ne']
  rw [h2, hzx] at h1
  nlinarith [h1]

/-- **The equation on three single votes**: x is elected on e_x + e_y + e_z with
q_xy · P(q_xz). -/
lemma three {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) :
    f (e x + e y + e z) x = q f x y * P (q f x z) := by
  rw [cons_pair R hxy z x, two_one R hxz, R.supp (e y + e y + e z) x (by simp [e, hxy, hxz])]
  ring

lemma three_sum {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    q f x y * P (q f x z) + q f y z * P (q f y x) + q f z x * P (q f z y) = 1 := by
  have hs := R.sum (e x + e y + e z) (by simp only [size_add, size_e]; norm_num)
  have hsub : ({x, y, z} : Finset X) ⊆ univ := subset_univ _
  rw [← sum_subset hsub (fun b _ hb => R.supp _ _ (by
    simp only [mem_insert, mem_singleton, not_or] at hb
    simp [e, hb.1, hb.2.1, hb.2.2]))] at hs
  rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton] at hs
  have t1 := three R hxy hxz
  have t2 := three R hyz hxy.symm
  have t3 := three R hxz.symm hyz.symm
  rw [show e y + e z + e x = e x + e y + e z by abel] at t2
  rw [show e z + e x + e y = e x + e y + e z by abel] at t3
  linarith

/-- **The equation (∗)**: grouping x with y and grouping x with z give the same probability
for x. -/
lemma star {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) :
    q f x y * P (q f x z) = q f x z * P (q f x y) := by
  rw [← three R hxy hxz, ← three R hxz hxy, show e x + e z + e y = e x + e y + e z by abel]

/-- **Lemma 3 (a), first part**: if q_xy and q_xz are positive, q(1 − q) has the same value
on both pairs. -/
lemma tau_eq {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (h1 : 0 < q f x y) (h2 : 0 < q f x z) :
    q f x y * (1 - q f x y) = q f x z * (1 - q f x z) := by
  have h := star R hxy hxz
  unfold P at h
  have d1 := P_den (q f x y)
  have d2 := P_den (q f x z)
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff d2.ne' d1.ne', mul_comm (q f x z)] at h
  have hab : 0 < q f x y * q f x z := mul_pos h1 h2
  have := mul_left_cancel₀ hab.ne' h
  linarith

/-- **Lemma 3 (a), second part**: if all three pairs are mixed, the relation "q_uv > 1/2" is
not a cycle. -/
lemma no_cycle {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (mxy : 0 < q f x y ∧ q f x y < 1) (myz : 0 < q f y z ∧ q f y z < 1)
    (mzx : 0 < q f z x ∧ q f z x < 1)
    (h1 : 1/2 < q f x y) (h2 : 1/2 < q f y z) (h3 : 1/2 < q f z x) : False := by
  have sxy := q_swap R hxy
  have syz := q_swap R hyz
  have szx := q_swap R hxz.symm
  -- the three values of q(1 − q) agree
  have tx := tau_eq R hxy hxz mxy.1 (by rw [szx]; linarith)
  have ty := tau_eq R hyz hxy.symm myz.1 (by linarith)
  have hs := three_sum R hxy hxz hyz
  rw [szx] at tx hs
  rw [sxy] at ty hs
  rw [show q f z y = 1 - q f y z by rw [syz]] at hs
  set a := q f x y
  set c := q f y z
  set d := q f z x
  -- equal values of q(1 − q) above one half give equal q
  have had : a = d := by nlinarith
  have hca : c = a := by nlinarith
  rw [← had, hca] at hs
  unfold P at hs
  have hd := P_den (1 - a)
  have hP : a * ((1 - a) / (1 - (1 - a) * (1 - (1 - a)))) * 3 = 1 := by linarith
  rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hd.ne'] at hP
  nlinarith

/-- **Lemma 3 (b)**, in the case q_xy = 1: one of the three beats both others for certain. -/
lemma beats_of_one {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : q f x y = 1) :
    (q f x y = 1 ∧ q f x z = 1) ∨ (q f y x = 1 ∧ q f y z = 1) ∨ (q f z x = 1 ∧ q f z y = 1) := by
  have e1 := star R hxy hxz
  rw [h, P_one, one_mul, mul_one] at e1
  rcases P_fix e1 with hb | hb
  · -- z beats x for certain
    have hzx : q f z x = 1 := by rw [q_swap R hxz, hb]; ring
    have e2 := star R hxz.symm hyz.symm
    rw [hzx, P_one, one_mul, mul_one] at e2
    rcases P_fix e2 with hc | hc
    · -- a cycle of certain wins: no alternative is elected on three single votes
      exfalso
      have hyz1 : q f y z = 1 := by rw [q_swap R hyz.symm, hc]; ring
      have hyx : q f y x = 0 := by rw [q_swap R hxy, h]; ring
      have hs := three_sum R hxy hxz hyz
      rw [hb, hyx, hc, P_zero] at hs
      simp at hs
    · exact Or.inr (Or.inr ⟨hzx, hc⟩)
  · exact Or.inl ⟨h, hb⟩

/-- **Lemma 3 (b)**: if the pair x, y is not mixed, one of the three beats both others for
certain. -/
lemma lemma3b {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : q f x y = 0 ∨ q f x y = 1) :
    (q f x y = 1 ∧ q f x z = 1) ∨ (q f y x = 1 ∧ q f y z = 1) ∨ (q f z x = 1 ∧ q f z y = 1) := by
  rcases h with h | h
  · have h' : q f y x = 1 := by rw [q_swap R hxy, h]; ring
    rcases beats_of_one R hxy.symm hyz hxz h' with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨h1.2, h1.1⟩)
  · exact beats_of_one R hxy hxz hyz h

end Rule

/-! ### Dependent draws (Section 5) -/

/-- Consistency under dependent draws: for every grouping and every joint law μ of the
results in which group d returns z with probability `f (kd d) z`. -/
def DepCons (f : (X → ℕ) → X → ℝ) : Prop :=
  ∀ (D : ℕ) (kd : Fin D → X → ℕ), (∀ d, 0 < size (kd d)) → ∀ μ : (Fin D → X) → ℝ,
    (∀ d z, ∑ y, μ y * (if y d = z then 1 else 0) = f (kd d) z) → ∀ x,
      ∑ y, μ y * f (second kd y) x = f (∑ d, kd d) x

/-- The geometric rule with r = 1 is the random ballot. -/
lemma geo_one (hρ : Function.Injective ρ) (k : X → ℕ) (x : X) :
    geo ρ 1 k x = k x / size k := by
  simp only [geo, phi, ↓reduceIte, mass_le hρ, Nat.cast_add]
  ring

/-- **Theorem 3, the random ballot**: it is consistent under dependent draws, by linearity of
expectation. -/
theorem ballot_depCons (hρ : Function.Injective ρ) : DepCons (geo ρ 1) := by
  intro D kd hkd μ hμ x
  simp only [geo_one hρ, size_second, size_sum, second, Finset.sum_apply]
  simp only [mul_div_assoc']
  rw [← sum_div]
  congr 1
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  have h := hμ d x
  rw [geo_one hρ] at h
  have hs : (size (kd d) : ℝ) ≠ 0 := by exact_mod_cast (hkd d).ne'
  calc ∑ y, μ y * (if y d = x then (size (kd d) : ℝ) else 0)
      = (size (kd d) : ℝ) * ∑ y, μ y * (if y d = x then 1 else 0) := by
        rw [mul_sum]
        exact sum_congr rfl (fun y _ => by split_ifs <;> ring)
    _ = kd d x := by rw [h]; field_simp

/-- The second difference Δ of Proposition 4, for the probability φ_n(k) = (1 − r^k)/(1 − r^n)
that the favoured alternative wins with k of n votes. -/
noncomputable def Δ (r : ℝ) (n s g₁ g₂ : ℕ) : ℝ :=
  phi r n (s + g₁ + g₂) - phi r n (s + g₁) - phi r n (s + g₂) + phi r n s

/-- **Proposition 4, the sign**: for 0 < r < 1 and groups of positive size, Δ < 0; it equals
−r^s(1 − r^g₁)(1 − r^g₂)/(1 − r^n). -/
lemma Δ_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n s g₁ g₂ : ℕ} (hn : 0 < n) (h1 : 0 < g₁)
    (h2 : 0 < g₂) : Δ r n s g₁ g₂ < 0 := by
  have hne : r ≠ 1 := hr1.ne
  have hpow : ∀ m, 0 < m → r ^ m < 1 := fun m hm => pow_lt_one₀ hr0.le hr1 hm.ne'
  have hd : 0 < 1 - r ^ n := by linarith [hpow n hn]
  have eq : Δ r n s g₁ g₂ = -(r ^ s * (1 - r ^ g₁) * (1 - r ^ g₂)) / (1 - r ^ n) := by
    simp only [Δ, phi, hne, ↓reduceIte, pow_add]
    field_simp
    ring
  rw [eq]
  apply div_neg_of_neg_of_pos _ hd
  have := hpow g₁ h1
  have := hpow g₂ h2
  have : 0 < r ^ s := pow_pos hr0 s
  have : 0 < r ^ s * (1 - r ^ g₁) * (1 - r ^ g₂) := by positivity
  linarith

/-- **Proposition 4, the formula**: let two groups return the favoured alternative with
probabilities p₁, p₂ and jointly with p₁p₂ + c. A function F of the two indicators then has
expectation F(0,0) + p₁(F(1,0) − F(0,0)) + p₂(F(0,1) − F(0,0)) + (p₁p₂ + c)Δ_F, which is the
expectation under independent draws plus cΔ_F. -/
lemma expect_two (F : Bool → Bool → ℝ) (p₁ p₂ c : ℝ) :
    let p11 := p₁ * p₂ + c
    let law : Bool → Bool → ℝ := fun a b => match a, b with
      | true, true => p11
      | true, false => p₁ - p11
      | false, true => p₂ - p11
      | false, false => 1 - p₁ - p₂ + p11
    (∑ a, ∑ b, law a b * F a b) =
      (∑ a, ∑ b, (if a then p₁ else 1 - p₁) * (if b then p₂ else 1 - p₂) * F a b) +
        c * (F true true - F true false - F false true + F false false) := by
  simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert, sum_singleton, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The example of Section 5: r = 1/2, four voters in two mixed pairs. Directly the favoured
alternative wins with 4/5; with one coin for both pairs with 2/3; with the pairs drawing as
differently as their laws allow, with 13/15. -/
example : phi (1/2) 4 2 = 4/5 ∧
    (2/3 : ℝ) * phi (1/2) 4 4 + 1/3 * phi (1/2) 4 0 = 2/3 ∧
    (1/3 : ℝ) * phi (1/2) 4 4 + 2 * (1/3) * phi (1/2) 4 2 + 0 * phi (1/2) 4 0 = 13/15 := by
  norm_num [phi]

end RepConsistency
