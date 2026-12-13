/-
  Sections 4.1, 4.2 (Lemma 3), 5 and 6 of the draft *Representative Consistency with Lotteries*
  (`papers/drafts/representative-consistency-with-lotteries.md`; working note *Consistency as an
  Extension Problem*, Section 3g): the rules of the family are representatively consistent, and
  the equation on three single votes with its case analysis, dependent draws, and districts
  that count once.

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

  One group and single voters, the grouping of Lemmas 1 and 2.

  * `repCons_index`: consistency for groups indexed by any finite type; `sum_sure_others`: the
    draws collapse when every group but one returns a fixed result for certain.
  * `cons_singles`: **one group p with every voter of r alone**: f(p + r) is the sum over a of
    f(p)(a) times f(|p| e_a + r). The voters of r are indexed by the pairs (z, j) with j < r z
    (`sum_singles`).
  * `cons_mixed`: **the step of the gambler's ruin**: with a mixed pair x, y as the group,
    f(e_x + e_y + r) = q_xy f(2e_x + r) + q_yx f(2e_y + r).

  Lemmas 1 and 2.

  * `ruin_unique`, `ruin_eq`: a solution of g(t) = q g(t+1) + (1 − q) g(t−1) on 0 < t < m is
    determined by its two ends, for 0 ≤ q ≤ 1; for 0 < q < 1 the differences form a geometric
    sequence, for q = 0 or 1 the solution is constant away from one end.
  * `phi_rec`: the geometric probabilities of ratio (1 − q)/q solve it.
  * `line`, `line_rec`: a line of profiles, k′ with t votes for x and m − t for y, on which the
    rule solves the gambler's ruin with q = q_xy.
  * `lemma1`: **Lemma 1**: on i votes for x and n − i for y, x wins for certain if q_xy = 1
    and i > 0, never if q_xy = 0 and i < n, and otherwise with φ of ratio (1 − q_xy)/q_xy.
  * `lemma2`: **Lemma 2**: two rules with the support condition and representative consistency
    that agree on the profiles of two voters are equal; by induction on the number of
    alternatives with votes, along the line through the profile on which the votes for two of
    them are redistributed.

  The classification (Theorem 1).

  * `fam_isRule`: the rules of the family, for 0 ≤ r ≤ 1, are rules (the geometric rule is
    non-negative, `geo_nn`, as φ is monotone).
  * `half_trans`: Lemma 3 in one statement: q_xy ≥ 1/2 and q_yz ≥ 1/2 give q_xz ≥ 1/2, with
    equality only if both are one half.
  * `Above`, `place`: the order, x above y if q_xy > 1/2, ties at one half broken by a fixed
    enumeration; `place` counts the alternatives above.
  * `InChain`, `chain_iff`: the alternatives that beat some other for certain are the
    `chainLen f` highest; `qOut`, `q_out`: outside the chain the higher of two wins their pair
    with one common q ≥ 1/2.
  * `fam_pair`, `thm1`: **Theorem 1, the converse**: the member of the family with this order,
    this chain and r = (1 − q)/q agrees with f on the pairs, hence by Lemma 2 on every profile.
  * `cor2_neutral`: **Corollary 2 (1)**: a neutral rule is the random ballot.
  * `cor2_copies`: **Corollary 2 (3)**: a rule that gives a profile and its double the same
    lottery is a chain on top of the random ballot (φ₄(2) = φ₂(1) only for r = 0 or 1,
    `phi_42`; `qOut_half_of`, `fam_one_of`).

  Dependent draws (Section 5). `DepCons`: consistency for every joint law of the groups' results
  with the given marginals.

  * `ballot_depCons`: **Theorem 3, the random ballot**: it is consistent under dependent draws.
  * `fam_depCons`: **Theorem 3, the chain on top of the random ballot**: every member of the
    family with r = 1 is; under a joint law a draw of positive weight takes from every group a
    result of positive probability (`law_pos`), so the case of a voted chain is as in 4.1.
  * `repCons_of_depCons`: independent draws are one joint law.
  * `qOut_half`, `thm3_converse`, `thm3`: **Theorem 3, the converse**: two mixed pairs of the
    same two alternatives below the chain, coupled to draw the same result, force q = 1/2.
  * `Δ_neg`: **Proposition 4, the sign**: Δ = −r^s(1 − r^g₁)(1 − r^g₂)/(1 − r^n) < 0 for
    0 < r < 1; `expect_two`: the expectation of a function of two indicators with covariance c
    is the one under independent draws plus cΔ. The example of Section 5 (4/5, 2/3, 13/15) is
    computed.

  Districts that count once (Section 6). `once`: every group contributes one vote for its result;
  `OnceCons`: consistency with independent draws, `OnceDepCons` with every joint law of the
  groups' results; `prio`: the priority rule of an order.

  * `prio_once_top`, `prio_onceCons`: **Proposition 5, the priority rules pass**: when every
    group returns its highest alternative, the profile counted once has the highest alternative
    of the whole profile.
  * `prio_onceDepCons`: the same under dependent draws: every group returns its highest
    alternative for certain, so the only draw of positive weight under a joint law is the tuple
    of these.
  * `q_certain`: every pair is decided for certain (q = q + (1 − q)q); `no_cycle'`: certain wins
    form no cycle; `rank`: the number of alternatives that beat x for certain, an injective rank.
  * `prop5`: **Proposition 5, the converse**: a rule with the support condition that is
    consistent with groups counted once is the priority rule of that rank. The proof is by
    induction on the number of voters with two groups only, a pair of voters for the highest
    alternative and another one, and the rest of the profile, which by induction elects its own
    highest alternative for certain.
  * `onceCons_of_depCons`, `prop5_dep`: **Proposition 5 under dependent draws**, both directions:
    a rule with the support condition is consistent with groups counted once for every joint law
    if and only if it is a priority rule.

  Remark. The proof admits r = 0, where the geometric rule (with 0⁰ = 1) is the priority rule
  of its order; the draft takes 0 < r ≤ 1 and obtains the priority rules through t ≥ m − 1.
  Not here: Corollary 2 (2), cited from Chambers (2008).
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

/-- When the chain received a vote, a draw in which every group returns an alternative of
positive probability elects what the whole profile elects. -/
lemma fam_same (hρ : Function.Injective ρ) {t : ℕ} {r : ℝ} {D : ℕ} {kd : Fin D → X → ℕ}
    (hkd : ∀ d, 0 < size (kd d)) (hc : ChainVoted ρ t (∑ d, kd d)) {y : Fin D → X}
    (hy : ∀ d, fam ρ t r (kd d) (y d) ≠ 0) (x : X) :
    fam ρ t r (second kd y) x = fam ρ t r (∑ d, kd d) x := by
  classical
  obtain ⟨u, hu⟩ := exists_top (ρ := ρ) (k := ∑ d, kd d)
    (by obtain ⟨y, -, hy⟩ := hc; exact ⟨y, hy⟩)
  have hv : ∀ d, 0 < kd d (y d) := fun d => fam_support hρ t r _ (hy d)
  have above : ∀ d, ρ u ≤ ρ (y d) := fun d => hu.2 _ (pos_sum.mpr ⟨d, hv d⟩)
  obtain ⟨d0, hd0⟩ := pos_sum.mp hu.1
  have hut : ρ u < t := by
    obtain ⟨w, hwt, hw⟩ := hc
    exact lt_of_le_of_lt (hu.2 w hw) hwt
  -- group d0 returns u
  have hyd0 : y d0 = u := by
    have hne : fam ρ t r (kd d0) (y d0) ≠ 0 := hy d0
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
  · -- the highest alternative of the chain with a vote is the result of every draw
    have same : ∀ y : Fin D → X, (∏ d, fam ρ t r (kd d) (y d)) ≠ 0 →
        fam ρ t r (second kd y) x = fam ρ t r (∑ d, kd d) x := fun y hy =>
      fam_same hρ hkd hc (fun d h0 => hy (prod_eq_zero (mem_univ d) h0)) x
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

/-- The profile after the first stage, for groups indexed by any finite type. -/
def secondI {ι : Type} [Fintype ι] (kd : ι → X → ℕ) (y : ι → X) (z : X) : ℕ :=
  ∑ d, if y d = z then size (kd d) else 0

/-- Representative consistency for groups indexed by any finite type. -/
lemma repCons_index (hf : RepCons f) {ι : Type} [Fintype ι] [DecidableEq ι] (kd : ι → X → ℕ)
    (hkd : ∀ d, 0 < size (kd d)) (x : X) :
    ∑ y : ι → X, (∏ d, f (kd d) (y d)) * f (secondI kd y) x = f (∑ d, kd d) x := by
  let q := Fintype.equivFin ι
  have h := hf _ (kd ∘ q.symm) (fun d => hkd _) x
  rw [show ∑ d, (kd ∘ q.symm) d = ∑ d, kd d from Equiv.sum_comp q.symm kd] at h
  rw [← h]
  unfold twoStage
  refine (Fintype.sum_equiv (Equiv.arrowCongr q (Equiv.refl X)) _ _ (fun y => ?_))
  have hp : ∏ d, f (kd d) (y d) =
      ∏ d, f ((kd ∘ q.symm) d) ((Equiv.arrowCongr q (Equiv.refl X)) y d) := by
    rw [← Equiv.prod_comp q.symm]
    simp [Equiv.arrowCongr_apply]
  have hs : secondI kd y = second (kd ∘ q.symm) ((Equiv.arrowCongr q (Equiv.refl X)) y) := by
    funext z
    unfold secondI second
    rw [← Equiv.sum_comp q.symm]
    simp [Equiv.arrowCongr_apply]
  rw [hp, hs]

/-- Independent draws in which every group but d₀ returns a fixed result for certain. -/
lemma sum_sure_others {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → X → ℝ) (d₀ : ι)
    (c : ι → X) (hp : ∀ d, d ≠ d₀ → ∀ z, p d z = if z = c d then 1 else 0) (G : (ι → X) → ℝ) :
    ∑ y : ι → X, (∏ d, p d (y d)) * G y = ∑ a, p d₀ a * G (Function.update c d₀ a) := by
  have hprod : ∀ y : ι → X, ∏ d, p d (y d) =
      p d₀ (y d₀) * if ∀ d ∈ univ.erase d₀, y d = c d then 1 else 0 := by
    intro y
    rw [← mul_prod_erase univ _ (mem_univ d₀)]
    congr 1
    rw [prod_congr rfl (fun d hd => hp d (ne_of_mem_erase hd) _), prod_boole]
    by_cases hc : ∀ d ∈ univ.erase d₀, y d = c d <;> simp
  simp only [hprod, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun y => y d₀) (fun a => Function.update c d₀ a) (by simp) (fun a _ => ?_)
    (fun y hy => ?_) (fun a _ => by simp) (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_erase]
    intro d ⟨hd, _⟩
    simp [hd]
  · simp only [mem_filter, mem_univ, true_and, mem_erase] at hy
    funext d
    by_cases hd : d = d₀
    · subst hd; simp
    · rw [Function.update_of_ne hd]; exact (hy d ⟨hd, trivial⟩).symm
  · simp only [mem_filter, mem_univ, true_and, mem_erase] at hy
    have : Function.update c d₀ (y d₀) = y := by
      funext d
      by_cases hd : d = d₀
      · subst hd; simp
      · rw [Function.update_of_ne hd]; exact (hy d ⟨hd, trivial⟩).symm
    rw [this]

/-- The profile r as a sum of one vote for each of its voters, indexed by pairs (z, j), j < r z. -/
lemma sum_singles (r : X → ℕ) :
    ∑ s : (Σ z : X, Fin (r z)), e s.1 = r := by
  funext w
  rw [Finset.sum_apply, Fintype.sum_sigma]
  simp only [e]
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-! ### The gambler's ruin (Section 4.2, Lemma 1) -/

/-- **Uniqueness for the gambler's ruin**: a solution of D(t) = q D(t+1) + (1 − q) D(t−1) on
0 < t < m with D(0) = D(m) = 0 vanishes on 0 ≤ t ≤ m, for 0 ≤ q ≤ 1. -/
lemma ruin_unique {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ} {D : ℕ → ℝ} (h0 : D 0 = 0)
    (hm : D m = 0) (hrec : ∀ t, 0 < t → t < m → D t = q * D (t + 1) + (1 - q) * D (t - 1)) :
    ∀ t ≤ m, D t = 0 := by
  rcases eq_or_lt_of_le hq1 with hq | hq
  · -- q = 1: D(t) = D(t+1), so D is constant from 1 to m
    subst hq
    have : ∀ j, j < m → D (m - j) = 0 := by
      intro j
      induction j with
      | zero => intro _; simpa using hm
      | succ j ih =>
        intro hj
        have := hrec (m - (j + 1)) (by omega) (by omega)
        rw [show m - (j + 1) + 1 = m - j by omega, ih (by omega)] at this
        linarith
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · exact h0
    · have := this (m - t) (by omega)
      rwa [show m - (m - t) = t by omega] at this
  rcases eq_or_lt_of_le hq0 with hq' | hq'
  · -- q = 0: D(t) = D(t−1), so D is constant from 0 to m − 1
    subst hq'
    have : ∀ t, t < m → D t = 0 := by
      intro t
      induction t with
      | zero => intro _; exact h0
      | succ t ih =>
        intro ht
        have := hrec (t + 1) (by omega) ht
        simp only [zero_mul, sub_zero, one_mul, zero_add, Nat.add_sub_cancel] at this
        rw [this, ih (by omega)]
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht'
    · exact hm
    · exact this t ht'
  · -- 0 < q < 1: the differences form a geometric sequence
    set ρ := (1 - q) / q with hρ
    have hρ0 : 0 < ρ := div_pos (by linarith) hq'
    have hd : ∀ s, s + 1 < m → D (s + 2) - D (s + 1) = ρ * (D (s + 1) - D s) := by
      intro s hs
      have := hrec (s + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [hρ, div_mul_eq_mul_div, eq_div_iff hq'.ne']
      linarith
    have hgeo : ∀ s, s < m → D (s + 1) - D s = ρ ^ s * (D 1 - D 0) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [hd s hs, ih (by omega), pow_succ]
        ring
    have hsum : ∀ t, t ≤ m → D t = (∑ s ∈ Finset.range t, ρ ^ s) * D 1 := by
      intro t ht
      rw [← sub_zero (D t), ← h0, ← Finset.sum_range_sub D t, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun s hs => by
        rw [hgeo s (by simp at hs; omega), h0, sub_zero])
    rcases Nat.eq_zero_or_pos m with rfl | hmp
    · intro t ht
      rw [Nat.le_zero.mp ht, h0]
    have hS : 0 < ∑ s ∈ Finset.range m, ρ ^ s :=
      Finset.sum_pos (fun s _ => pow_pos hρ0 s) ⟨0, by simp [hmp]⟩
    have hD1 : D 1 = 0 := by
      have := hsum m le_rfl
      rw [hm] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hS.ne'
      · exact h
    intro t ht
    rw [hsum t ht, hD1, mul_zero]

/-- Two solutions of the gambler's ruin with the same ends agree. -/
lemma ruin_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ} {g g' : ℕ → ℝ} (h0 : g 0 = g' 0)
    (hm : g m = g' m)
    (hrec : ∀ t, 0 < t → t < m → g t = q * g (t + 1) + (1 - q) * g (t - 1))
    (hrec' : ∀ t, 0 < t → t < m → g' t = q * g' (t + 1) + (1 - q) * g' (t - 1)) :
    ∀ t ≤ m, g t = g' t := by
  intro t ht
  have := ruin_unique (D := fun t => g t - g' t) hq0 hq1 (by simp [h0]) (by simp [hm])
    (fun t h1 h2 => by show g t - g' t = _; rw [hrec t h1 h2, hrec' t h1 h2]; ring) t ht
  linarith

/-- The geometric probabilities solve the gambler's ruin with ratio (1 − q)/q. -/
lemma phi_rec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n t : ℕ) (ht : 0 < t) :
    phi ((1 - q) / q) n t = q * phi ((1 - q) / q) n (t + 1) +
      (1 - q) * phi ((1 - q) / q) n (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold phi
  split_ifs with h
  · have hq : q = 1/2 := by
      field_simp at h
      linarith
    subst hq
    push_cast
    ring
  · set ρ := (1 - q) / q with hρ
    have hqρ : q * ρ = 1 - q := by rw [hρ]; field_simp
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    have : q * ρ ^ (s + 1 + 1) = (1 - q) * ρ ^ (s + 1) := by
      rw [pow_succ, ← mul_assoc, mul_comm q, mul_assoc, hqρ]; ring
    have h2 : (1 - q) * ρ ^ s = q * ρ ^ (s + 1) := by
      rw [pow_succ, mul_comm (ρ ^ s), ← mul_assoc, hqρ]
    linear_combination this + h2

/-- A line of profiles: k′ together with t votes for x and m − t for y. -/
def line (k' : X → ℕ) (x y : X) (m t : ℕ) : X → ℕ := k' + (t • e x + (m - t) • e y)

omit [Fintype X] in
lemma line_apply (k' : X → ℕ) (x y : X) (m t : ℕ) (v : X) :
    line k' x y m t v = k' v + (t * (if v = x then 1 else 0) + (m - t) * (if v = y then 1 else 0)) := by
  simp [line, e]

omit [Fintype X] in
/-- On the line, a mixed pair of x and y as a group, with the rest alone. -/
lemma line_split (k' : X → ℕ) {x y : X} (hxy : x ≠ y) {m t : ℕ} (h1 : 0 < t) (h2 : t < m) :
    line k' x y m t = e x + e y + line k' x y (m - 2) (t - 1) ∧
      e x + e x + line k' x y (m - 2) (t - 1) = line k' x y m (t + 1) ∧
      e y + e y + line k' x y (m - 2) (t - 1) = line k' x y m (t - 1) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext v
    simp only [Pi.add_apply, line_apply, e]
    rcases eq_or_ne v x with rfl | hvx
    · first | (simp [hxy]; done) | (simp [hxy]; omega)
    · rcases eq_or_ne v y with rfl | hvy
      · first | (simp [hvx]; done) | (simp [hvx]; omega)
      · simp [hvx, hvy]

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


/-! ### One group and single voters (Section 4.2, the grouping of Lemmas 1 and 2) -/

/-- **Consistency for one group and single voters**: group p, every voter of r alone. -/
lemma cons_singles (p r : X → ℕ) (hp : 0 < size p) (x : X) :
    f (p + r) x = ∑ a, f p a * f (size p • e a + r) x := by
  let ι := Option (Σ z : X, Fin (r z))
  let kd : ι → X → ℕ := fun d => match d with
    | none => p
    | some s => e s.1
  have hkd : ∀ d, 0 < size (kd d) := by
    intro d
    cases d with
    | none => exact hp
    | some s => simp [kd, size_e]
  have h := repCons_index R.cons kd hkd x
  have hsum : ∑ d, kd d = p + r := by
    rw [Fintype.sum_option]
    simp only [kd]
    rw [sum_singles]
  rw [hsum] at h
  rw [← h]
  let c : ι → X := fun d => match d with
    | none => x
    | some s => s.1
  rw [sum_sure_others (fun d => f (kd d)) none c (fun d hd z => by
    cases d with
    | none => exact absurd rfl hd
    | some s => simp only [kd, c]; rw [f_single R s.1 z])]
  refine sum_congr rfl (fun a _ => ?_)
  congr 2
  funext z
  unfold secondI
  rw [Fintype.sum_option]
  simp only [Function.update_self, kd, size_e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  have : ∀ s : (Σ z : X, Fin (r z)), Function.update c none a (some s) = s.1 := fun s => by
    rw [Function.update_of_ne (Option.some_ne_none s)]
  simp only [this]
  congr 1
  · by_cases h : a = z
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [show (∑ s : (Σ z : X, Fin (r z)), if s.1 = z then 1 else 0) =
        ∑ s : (Σ z : X, Fin (r z)), e s.1 z from sum_congr rfl (fun s _ => by simp [e, eq_comm]),
      ← Finset.sum_apply, sum_singles]

/-- **The step of the gambler's ruin**: a mixed pair as a group and every other voter alone.
On e_x + e_y + r the lottery is q_xy times that on 2e_x + r plus q_yx times that on 2e_y + r. -/
lemma cons_mixed {x y : X} (hxy : x ≠ y) (r : X → ℕ) (z : X) :
    f (e x + e y + r) z = q f x y * f (e x + e x + r) z + q f y x * f (e y + e y + r) z := by
  have hsz : size (e x + e y) = 2 := by simp only [size_add, size_e]
  rw [cons_singles R _ r (by omega) z, hsz, Fintype.sum_eq_add x y hxy (fun b hb => by
    rw [R.supp _ b (by simp [e, hb.1, hb.2]), zero_mul])]
  rw [q, q, add_comm (e y) (e x), two_nsmul, two_nsmul]

/-- A profile with votes for w only elects w. -/
lemma sure_of_only {k : X → ℕ} {w : X} (hk : 0 < size k) (hw : ∀ v, v ≠ w → k v = 0) (a : X) :
    f k a = if a = w then 1 else 0 := by
  split_ifs with h
  · have hs := R.sum k hk
    rw [sum_eq_single w (fun b _ hb => R.supp _ _ (hw b hb)) (by simp)] at hs
    rw [h, hs]
  · exact R.supp _ _ (hw a h)

/-- The step equation along a line of profiles. -/
lemma line_rec {x y : X} (hxy : x ≠ y) (k' : X → ℕ) (m : ℕ) (z : X) :
    ∀ t, 0 < t → t < m → f (line k' x y m t) z =
      q f x y * f (line k' x y m (t + 1)) z + (1 - q f x y) * f (line k' x y m (t - 1)) z := by
  intro t h1 h2
  obtain ⟨e1, e2, e3⟩ := line_split k' hxy h1 h2
  rw [e1, cons_mixed R hxy, e2, e3, q_swap R hxy]

/-- **Lemma 1**: on i votes for x and n − i for y, x wins for certain if q_xy = 1 and i > 0,
never if q_xy = 0 and i < n, and otherwise with the geometric probability of ratio
(1 − q_xy)/q_xy. -/
theorem lemma1 {x y : X} (hxy : x ≠ y) {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    f (line 0 x y n i) x =
      if q f x y = 1 then (if 0 < i then 1 else 0)
      else if q f x y = 0 then (if i = n then 1 else 0)
      else phi ((1 - q f x y) / q f x y) n i := by
  have hq0' : 0 ≤ q f x y := q_nn R x y
  have hq1' : q f x y ≤ 1 := q_le R hxy
  have hend0 : f (line 0 x y n 0) x = 0 := R.supp _ _ (by simp [line_apply, hxy])
  have hendn : f (line 0 x y n n) x = 1 := by
    rw [sure_of_only R (w := x) (by simp [size, line_apply]; omega)
      (fun v hv => by simp [line_apply, hv])]
    simp
  refine ruin_eq hq0' hq1' (g' := fun i => if q f x y = 1 then (if 0 < i then 1 else 0)
      else if q f x y = 0 then (if i = n then 1 else 0) else phi ((1 - q f x y) / q f x y) n i)
    ?_ ?_ (line_rec R hxy 0 n x) ?_ i hi
  · simp only [hend0, lt_irrefl, ↓reduceIte, phi_zero]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [hendn, hn, ↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact (phi_self (div_nonneg (by linarith) hq0') hn).symm
  · intro t h1 h2
    by_cases a : q f x y = 1
    · simp [a, h1]
    · by_cases b : q f x y = 0
      · simp [b, h2.ne, show t - 1 ≠ n by omega]
      · simp only [a, b, ↓reduceIte]
        exact phi_rec (lt_of_le_of_ne hq0' (Ne.symm b)) (lt_of_le_of_ne hq1' a) n t h1

end Rule

/-- **Lemma 2 (the pairs determine the rule)**: two rules with the support condition and
representative consistency that agree on all profiles of two voters for different alternatives
are equal. -/
theorem lemma2 {f f' : (X → ℕ) → X → ℝ} (R : IsRule f) (R' : IsRule f')
    (hpair : ∀ x y : X, x ≠ y → ∀ z, f (e x + e y) z = f' (e x + e y) z) :
    ∀ k : X → ℕ, 0 < size k → ∀ z, f k z = f' k z := by
  classical
  intro k
  induction hN : (univ.filter fun v => 0 < k v).card using Nat.strong_induction_on
    generalizing k with
  | _ N ih =>
  intro hk z
  -- one alternative with votes: both elect it
  by_cases hone : ∃ w, ∀ v, v ≠ w → k v = 0
  · obtain ⟨w, hw⟩ := hone
    rw [sure_of_only R hk hw, sure_of_only R' hk hw]
  push Not at hone
  obtain ⟨x, hx⟩ : ∃ x, k x ≠ 0 := by
    by_contra h
    push Not at h
    have : size k = 0 := sum_eq_zero (fun v _ => h v)
    omega
  obtain ⟨y, hyx, hy⟩ := hone x
  have hxy : x ≠ y := Ne.symm hyx
  -- the line through k on which the votes for x and y are redistributed
  let k' : X → ℕ := fun v => if v = x ∨ v = y then 0 else k v
  have hkl : k = line k' x y (k x + k y) (k x) := by
    funext v
    simp only [line_apply, k']
    rcases eq_or_ne v x with rfl | hvx
    · simp [hxy]
    · rcases eq_or_ne v y with rfl | hvy
      · simp [hvx]
      · simp [hvx, hvy]
  -- the two ends have fewer alternatives with votes
  have hsmall : ∀ l : X → ℕ, ∀ w, k w ≠ 0 → (∀ v, 0 < l v → v ≠ w ∧ 0 < k v) →
      (univ.filter fun v => 0 < l v).card < N := by
    intro l w hw hl
    rw [← hN]
    apply card_lt_card
    refine ⟨fun v hv => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact (hl v hv).2
    · have : w ∈ univ.filter fun v => 0 < l v := hsub (by simp; omega)
      simp only [mem_filter, mem_univ, true_and] at this
      exact (hl w this).1 rfl
  have hpos : ∀ t, 0 < size (line k' x y (k x + k y) t) := by
    intro t
    have le_size : ∀ (l : X → ℕ) v, l v ≤ size l := fun l v =>
      single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ v)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h1 := le_size (line k' x y (k x + k y) 0) y
      have h2 : line k' x y (k x + k y) 0 y = k x + k y := by simp [line_apply, k', hyx]
      omega
    · have h1 := le_size (line k' x y (k x + k y) t) x
      have h2 : t ≤ line k' x y (k x + k y) t x := by simp [line_apply, k', hxy]
      omega
  have end0 : ∀ z, f (line k' x y (k x + k y) 0) z = f' (line k' x y (k x + k y) 0) z := by
    refine ih _ (hsmall _ x hx (fun v hv => ?_)) _ rfl (hpos 0)
    simp only [line_apply, k'] at hv
    rcases eq_or_ne v x with rfl | hvx
    · simp [hxy] at hv
    · refine ⟨hvx, ?_⟩
      rcases eq_or_ne v y with rfl | hvy
      · omega
      · simpa [hvx, hvy] using hv
  have endm : ∀ z, f (line k' x y (k x + k y) (k x + k y)) z =
      f' (line k' x y (k x + k y) (k x + k y)) z := by
    refine ih _ (hsmall _ y hy (fun v hv => ?_)) _ rfl (hpos _)
    simp only [line_apply, k'] at hv
    rcases eq_or_ne v y with rfl | hvy
    · simp [hyx] at hv
    · refine ⟨hvy, ?_⟩
      rcases eq_or_ne v x with rfl | hvx
      · omega
      · simpa [hvx, hvy] using hv
  have hq : q f' x y = q f x y := (hpair x y hxy x).symm
  have hrec' := line_rec R' hxy k' (k x + k y) z
  rw [hq] at hrec'
  rw [hkl]
  exact ruin_eq (q_nn R x y) (q_le R hxy) (end0 z) (endm z) (line_rec R hxy k' (k x + k y) z)
    hrec' (k x) (by omega)

/-! ### The classification (Section 4.2, Theorem 1) -/

lemma phi_mono {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) {s s' : ℕ} (h : s ≤ s') :
    phi r n s ≤ phi r n s' := by
  unfold phi
  split_ifs
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · exact div_le_div_of_nonneg_right (by linarith [pow_le_pow_of_le_one hr0 hr1 h])
      (by linarith [pow_le_one₀ hr0 hr1 (n := n)])

omit [Fintype X] [DecidableEq X] in
lemma mass_mono (k : X → ℕ) {S T : Finset X} (h : S ⊆ T) : mass k S ≤ mass k T :=
  sum_le_sum_of_subset h

omit [DecidableEq X] in
lemma lt_sub_le (x : X) : lt ρ x ⊆ le ρ x := by
  intro y
  simp only [lt, le, mem_filter, mem_univ, true_and]
  exact le_of_lt

omit [DecidableEq X] in
lemma geo_nn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : X → ℕ) (x : X) : 0 ≤ geo ρ r k x := by
  unfold geo
  linarith [phi_mono hr0 hr1 (size k) (mass_mono k (lt_sub_le (ρ := ρ) x))]

/-- **The rules of the family are rules**: lotteries with the support condition, and
representatively consistent. -/
theorem fam_isRule (hρ : Function.Injective ρ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℕ) :
    IsRule (fam ρ t r) where
  nn k x := by
    unfold fam
    split_ifs
    · norm_num
    · norm_num
    · exact geo_nn hr0 hr1 k x
  sum k hk := fam_sum hρ hr0 t hk
  supp k x hx := by
    by_contra h
    have := fam_support hρ t r k h
    omega
  cons := fam_repCons hρ hr0 t

omit [Fintype X] in
lemma mass_pair (x y : X) (S : Finset X) :
    mass (e x + e y) S = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  simp [mass, e, sum_add_distrib, sum_ite_eq']

lemma size_pair (x y : X) : size (e x + e y) = 2 := by simp only [size_add, size_e]

/-- The geometric rule on one vote each for x and y, x the higher. -/
lemma geo_pair_hi (r : ℝ) {x y : X} (h : ρ x < ρ y) :
    geo ρ r (e x + e y) x = phi r 2 1 := by
  have h1 : x ∈ le ρ x := by simp [le]
  have h2 : y ∉ le ρ x := by simp [le]; omega
  have h3 : x ∉ lt ρ x := by simp [lt]
  have h4 : y ∉ lt ρ x := by simp [lt]; omega
  simp [geo, size_pair, mass_pair, h1, h2, h3, h4, phi_zero]

/-- The geometric rule on one vote each for x and y, x the lower. -/
lemma geo_pair_lo (r : ℝ) {x y : X} (h : ρ y < ρ x) :
    geo ρ r (e x + e y) x = phi r 2 2 - phi r 2 1 := by
  have h1 : x ∈ le ρ x := by simp [le]
  have h2 : y ∈ le ρ x := by simp [le]; omega
  have h3 : x ∉ lt ρ x := by simp [lt]
  have h4 : y ∈ lt ρ x := by simp [lt]; omega
  simp [geo, size_pair, mass_pair, h1, h2, h3, h4]

/-- With r = (1 − q)/q, φ₂(1) = q. -/
lemma phi21 {q : ℝ} (hq : 1/2 ≤ q) (hq1 : q ≤ 1) : phi ((1 - q) / q) 2 1 = q := by
  have hq0 : 0 < q := by linarith
  unfold phi
  split_ifs with h
  · have : q = 1/2 := by field_simp at h; linarith
    subst this; norm_num
  · have hne : (1 : ℝ) - ((1 - q) / q) ^ 2 ≠ 0 := by
      intro h0
      have : ((1 - q) / q) ^ 2 = 1 := by linarith
      have h' : (1 - q) / q = 1 := by
        have hnn : 0 ≤ (1 - q) / q := div_nonneg (by linarith) hq0.le
        nlinarith
      exact h h'
    rw [div_eq_iff hne]
    field_simp
    ring

section Classify

variable {f : (X → ℕ) → X → ℝ} (R : IsRule f)
include R

/-- Lemma 3 in one statement: "q ≥ 1/2" is transitive, and one half on x, z only if one half on
both steps. -/
lemma half_trans {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : 1/2 ≤ q f x y) (h2 : 1/2 ≤ q f y z) :
    1/2 ≤ q f x z ∧ (q f x z = 1/2 → q f x y = 1/2 ∧ q f y z = 1/2) := by
  have sxy := q_swap R hxy
  have syz := q_swap R hyz
  have sxz := q_swap R hxz
  have bxy := q_le R hxy
  have byz := q_le R hyz
  have bxz := q_le R hxz
  have nxz := q_nn R x z
  have nxy := q_nn R x y
  have nyz := q_nn R y z
  have bin : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 → ¬ (0 < a ∧ a < 1) → a = 0 ∨ a = 1 := by
    intro a h0 h1 h
    by_contra h'
    push Not at h'
    exact h ⟨lt_of_le_of_ne h0 (Ne.symm h'.1), lt_of_le_of_ne h1 h'.2⟩
  -- the case of a pair that is not mixed, by Lemma 3 (b)
  have fin : (q f x y = 1 ∧ q f x z = 1) ∨ (q f y x = 1 ∧ q f y z = 1) ∨
      (q f z x = 1 ∧ q f z y = 1) →
      1/2 ≤ q f x z ∧ (q f x z = 1/2 → q f x y = 1/2 ∧ q f y z = 1/2) := by
    rintro (h | h | h)
    · exact ⟨by linarith [h.2], fun h' => by linarith [h.2]⟩
    · linarith [h.1]
    · have := q_swap R hyz
      linarith [h.2]
  by_cases mxy : 0 < q f x y ∧ q f x y < 1
  · by_cases myz : 0 < q f y z ∧ q f y z < 1
    · by_cases mxz : 0 < q f x z ∧ q f x z < 1
      · -- all three pairs mixed: one value of q(1 − q), by Lemma 3 (a)
        have tx := tau_eq R hxy hxz mxy.1 mxz.1
        have ty := tau_eq R hyz hxy.symm myz.1 (by rw [sxy]; linarith)
        rw [sxy] at ty
        have hac : q f x y = q f y z := by
          have : (q f x y - q f y z) * (q f x y + q f y z - 1) = 0 := by linear_combination ty
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · linarith
        have hd : (q f x z - q f x y) * (q f x z - (1 - q f x y)) = 0 := by
          linear_combination tx
        rcases mul_eq_zero.mp hd with h | h
        · exact ⟨by linarith, fun h' => ⟨by linarith, by linarith⟩⟩
        · rcases eq_or_lt_of_le h1 with h1' | h1'
          · exact ⟨by linarith, fun _ => ⟨h1'.symm, by linarith⟩⟩
          · -- a cycle above one half, excluded by Lemma 3 (a)
            exfalso
            refine no_cycle R hxy hxz hyz mxy myz ⟨by linarith, by linarith⟩ h1' (by linarith)
              (by linarith)
      · rcases lemma3b R hxz hxy hyz.symm (bin nxz bxz mxz) with h | h | h
        · exact fin (Or.inl ⟨h.2, h.1⟩)
        · exact fin (Or.inr (Or.inr h))
        · exact fin (Or.inr (Or.inl ⟨h.1, h.2⟩))
    · rcases lemma3b R hyz hxy.symm hxz.symm (bin nyz byz myz) with h | h | h
      · exact fin (Or.inr (Or.inl ⟨h.2, h.1⟩))
      · exact fin (Or.inr (Or.inr ⟨h.2, h.1⟩))
      · exact fin (Or.inl h)
  · exact fin (lemma3b R hxy hxz hyz (bin nxy bxy mxy))

omit R in
variable (f) in
/-- The order of Theorem 1: x is above y if q_xy exceeds one half, ties at one half being broken
by a fixed enumeration of the alternatives. -/
def Above (x y : X) : Prop :=
  x ≠ y ∧ (1/2 < q f x y ∨ (q f x y = 1/2 ∧ Fintype.equivFin X x < Fintype.equivFin X y))

omit R in
lemma above_half {x y : X} (h : Above f x y) : 1/2 ≤ q f x y := by
  rcases h.2 with h | h
  · exact h.le
  · exact h.1.ge

lemma above_trans {x y z : X} (h1 : Above f x y) (h2 : Above f y z) : Above f x z := by
  have hxz : x ≠ z := by
    rintro rfl
    have s := q_swap R h1.1
    have a1 := above_half h1
    have a2 := above_half h2
    have hx : q f x y = 1/2 := by linarith
    rcases h1.2 with h | h
    · linarith
    rcases h2.2 with h' | h'
    · linarith
    exact absurd (h.2.trans h'.2) (lt_irrefl _)
  obtain ⟨t1, t2⟩ := half_trans R h1.1 hxz h2.1 (above_half h1) (above_half h2)
  refine ⟨hxz, ?_⟩
  rcases eq_or_lt_of_le t1 with h | h
  · obtain ⟨e1, e2⟩ := t2 h.symm
    rcases h1.2 with h1' | h1'
    · linarith
    rcases h2.2 with h2' | h2'
    · linarith
    exact Or.inr ⟨h.symm, h1'.2.trans h2'.2⟩
  · exact Or.inl h

lemma above_total {x y : X} (hxy : x ≠ y) : Above f x y ∨ Above f y x := by
  have s := q_swap R hxy
  rcases lt_trichotomy (q f x y) (1/2) with h | h | h
  · exact Or.inr ⟨hxy.symm, Or.inl (by linarith)⟩
  · rcases lt_or_gt_of_ne ((Fintype.equivFin X).injective.ne hxy) with h' | h'
    · exact Or.inl ⟨hxy, Or.inr ⟨h, h'⟩⟩
    · exact Or.inr ⟨hxy.symm, Or.inr ⟨by linarith, h'⟩⟩
  · exact Or.inl ⟨hxy, Or.inl h⟩

omit R in
variable (f) in
/-- The place of x in the order of Theorem 1: the number of alternatives above it. -/
noncomputable def place (x : X) : ℕ := by
  classical
  exact (univ.filter fun z => Above f z x).card

lemma place_lt {x y : X} (h : Above f x y) : place f x < place f y := by
  classical
  unfold place
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact above_trans R hz h
  · have : x ∈ univ.filter fun z => Above f z x := hsub (by simp [h])
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.1 rfl

lemma place_inj : Function.Injective (place f) := by
  intro x y hxy
  by_contra hne
  rcases above_total R hne with h | h
  · exact absurd hxy (place_lt R h).ne
  · exact absurd hxy.symm (place_lt R h).ne

lemma above_of_place {x y : X} (h : place f x < place f y) : Above f x y := by
  have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ h
  rcases above_total R hxy with h' | h'
  · exact h'
  · exact absurd h (not_lt.mpr (place_lt R h').le)

omit R in
variable (f) in
/-- x beats some alternative for certain: x belongs to the chain. -/
def InChain (x : X) : Prop := ∃ y, x ≠ y ∧ q f x y = 1

/-- A member of the chain and any other alternative: one beats the other for certain. -/
lemma chain_rel {x z : X} (hx : InChain f x) (hzx : z ≠ x) : q f x z = 1 ∨ q f z x = 1 := by
  obtain ⟨y, hxy, h⟩ := hx
  by_cases hzy : z = y
  · subst hzy; exact Or.inl h
  rcases lemma3b R hxy (Ne.symm hzx) (Ne.symm hzy) (Or.inr h) with h' | h' | h'
  · exact Or.inl h'.2
  · have := q_swap R hxy
    linarith [h'.1]
  · exact Or.inr h'.1

lemma chain_down {x w : X} (hx : InChain f x) (h : Above f w x) : InChain f w := by
  rcases chain_rel R hx h.1 with h' | h'
  · have := q_swap R h.1.symm
    have := above_half h
    linarith
  · exact ⟨x, h.1, h'⟩

lemma chain_beats {x z : X} (hx : InChain f x) (hz : ¬ InChain f z) (hxz : x ≠ z) :
    q f x z = 1 := by
  rcases chain_rel R hx (Ne.symm hxz) with h | h
  · exact h
  · exact absurd ⟨x, Ne.symm hxz, h⟩ hz

omit R in
variable (f) in
/-- The length t of the chain. -/
noncomputable def chainLen : ℕ := by
  classical
  exact (univ.filter fun x => InChain f x).card

/-- The chain is the set of the t highest alternatives. -/
lemma chain_iff (x : X) : InChain f x ↔ place f x < chainLen f := by
  classical
  constructor
  · intro hx
    unfold place chainLen
    apply card_lt_card
    refine ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact chain_down R hx hz
    · have : x ∈ univ.filter fun z => Above f z x := hsub (by simp [hx])
      simp only [mem_filter, mem_univ, true_and] at this
      exact this.1 rfl
  · intro h
    by_contra hx
    have : chainLen f ≤ place f x := by
      unfold place chainLen
      apply card_le_card
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have hzx : z ≠ x := fun e => hx (e ▸ hz)
      exact ⟨hzx, Or.inl (by rw [chain_beats R hz hx hzx]; norm_num)⟩
    omega

/-- Outside the chain every pair is mixed. -/
lemma mixed_out {a b : X} (ha : ¬ InChain f a) (hb : ¬ InChain f b) (hab : a ≠ b) :
    0 < q f a b ∧ q f a b < 1 := by
  have s := q_swap R hab
  have n := q_nn R a b
  have l := q_le R hab
  refine ⟨lt_of_le_of_ne n (fun h => hb ⟨a, hab.symm, by linarith⟩),
    lt_of_le_of_ne l (fun h => ha ⟨b, hab, h⟩)⟩

lemma tau_symm {a b : X} (hab : a ≠ b) : q f b a * (1 - q f b a) = q f a b * (1 - q f a b) := by
  rw [q_swap R hab]; ring

/-- Outside the chain q(1 − q) has one value, by Lemma 3 (a). -/
lemma tau_out {a b c d : X} (ha : ¬ InChain f a) (hb : ¬ InChain f b) (hc : ¬ InChain f c)
    (hd : ¬ InChain f d) (hab : a ≠ b) (hcd : c ≠ d) :
    q f a b * (1 - q f a b) = q f c d * (1 - q f c d) := by
  have share : ∀ {u v w : X}, ¬ InChain f u → ¬ InChain f v → ¬ InChain f w → u ≠ v → u ≠ w →
      q f u v * (1 - q f u v) = q f u w * (1 - q f u w) := fun hu hv hw huv huw =>
    tau_eq R huv huw (mixed_out R hu hv huv).1 (mixed_out R hu hw huw).1
  by_cases hca : c = a
  · subst hca
    by_cases hdb : d = b
    · subst hdb; rfl
    · by_cases hbd : b = d
      · exact absurd hbd.symm hdb
      exact share ha hb hd hab hcd
  · by_cases hcb : c = b
    · subst hcb
      rw [← tau_symm R hab]
      by_cases hda : d = a
      · subst hda; rfl
      · exact share hc ha hd (Ne.symm hab) hcd
    · rw [share ha hb hc hab (Ne.symm hca), ← tau_symm R (Ne.symm hca)]
      by_cases hda : d = a
      · subst hda; rfl
      · exact share hc ha hd hca hcd

omit R in
variable (f) in
/-- The common value q ≥ 1/2 outside the chain; one if fewer than two alternatives lie outside. -/
noncomputable def qOut : ℝ := by
  classical
  exact if h : ∃ p : X × X, p.1 ≠ p.2 ∧ ¬ InChain f p.1 ∧ ¬ InChain f p.2 then
    max (q f h.choose.1 h.choose.2) (q f h.choose.2 h.choose.1) else 1

lemma qOut_bounds : 1/2 ≤ qOut f ∧ qOut f ≤ 1 := by
  classical
  unfold qOut
  split_ifs with h
  · have hp := h.choose_spec
    have s := q_swap R hp.1
    have l := q_le R hp.1
    have l' := q_le R hp.1.symm
    constructor
    · rcases le_total (q f h.choose.1 h.choose.2) (1/2) with h' | h'
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left h'
    · exact max_le l l'
  · norm_num

lemma tau_qOut {a b : X} (ha : ¬ InChain f a) (hb : ¬ InChain f b) (hab : a ≠ b) :
    q f a b * (1 - q f a b) = qOut f * (1 - qOut f) := by
  classical
  have h : ∃ p : X × X, p.1 ≠ p.2 ∧ ¬ InChain f p.1 ∧ ¬ InChain f p.2 := ⟨(a, b), hab, ha, hb⟩
  unfold qOut
  simp only [h, ↓reduceDIte]
  have hp := h.choose_spec
  rw [tau_out R ha hb hp.2.1 hp.2.2 hab hp.1]
  rcases le_total (q f h.choose.1 h.choose.2) (q f h.choose.2 h.choose.1) with h' | h'
  · rw [max_eq_right h', tau_symm R hp.1]
  · rw [max_eq_left h']

/-- Outside the chain, the higher of two alternatives wins their pair with the common q. -/
lemma q_out {a b : X} (ha : ¬ InChain f a) (hb : ¬ InChain f b) (h : Above f a b) :
    q f a b = qOut f := by
  have t := tau_qOut R ha hb h.1
  have hh := above_half h
  have hq := (qOut_bounds R).1
  have : (q f a b - qOut f) * (q f a b + qOut f - 1) = 0 := by linear_combination -t
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · linarith

/-- The member of the family with the order, the chain and the ratio of f agrees with f on every
profile of two voters for different alternatives. -/
lemma fam_pair {x y : X} (hxy : x ≠ y) :
    f (e x + e y) x = fam (place f) (chainLen f) ((1 - qOut f) / qOut f) (e x + e y) x := by
  classical
  obtain ⟨hq1, hq2⟩ := qOut_bounds R
  have pos : ∀ v, 0 < (e x + e y) v ↔ v = x ∨ v = y := by
    intro v
    by_cases hvx : v = x
    · subst hvx; simp [e]
    · by_cases hvy : v = y
      · subst hvy; simp [e]
      · simp [e, hvx, hvy]
  have hcv : ChainVoted (place f) (chainLen f) (e x + e y) ↔ InChain f x ∨ InChain f y := by
    unfold ChainVoted
    simp only [pos, ← chain_iff R]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (h | h)
      · exact ⟨x, h, Or.inl rfl⟩
      · exact ⟨y, h, Or.inr rfl⟩
  have htop : IsTop (place f) (e x + e y) x ↔ Above f x y := by
    unfold IsTop
    simp only [pos]
    constructor
    · rintro ⟨-, h⟩
      exact above_of_place R (lt_of_le_of_ne (h y (Or.inr rfl)) ((place_inj R).ne hxy))
    · intro h
      refine ⟨by simp, fun v hv => ?_⟩
      rcases hv with rfl | rfl
      · exact le_rfl
      · exact (place_lt R h).le
  have sxy := q_swap R hxy
  show q f x y = _
  unfold fam
  rcases above_total R hxy with hab | hab
  · -- x above y
    by_cases hc : InChain f x ∨ InChain f y
    · have hx : InChain f x := hc.elim id (fun hy => chain_down R hy hab)
      simp only [hcv.mpr hc, htop.mpr hab, ↓reduceIte]
      rcases chain_rel R hx hxy.symm with h | h
      · exact h
      · have := above_half hab
        linarith
    · push Not at hc
      have hnc : ¬ ChainVoted (place f) (chainLen f) (e x + e y) := fun h => by
        rcases hcv.mp h with h | h
        · exact hc.1 h
        · exact hc.2 h
      simp only [hnc, ↓reduceIte]
      rw [geo_pair_hi _ (place_lt R hab), phi21 hq1 hq2]
      exact q_out R hc.1 hc.2 hab
  · -- y above x
    have hnt : ¬ IsTop (place f) (e x + e y) x := fun h =>
      absurd (place_lt R (htop.mp h)) (not_lt.mpr (place_lt R hab).le)
    by_cases hc : InChain f x ∨ InChain f y
    · have hy : InChain f y := hc.elim (fun hx => chain_down R hx hab) id
      simp only [hcv.mpr hc, hnt, ↓reduceIte]
      rcases chain_rel R hy hxy with h | h
      · linarith
      · have := above_half hab
        linarith
    · push Not at hc
      have hnc : ¬ ChainVoted (place f) (chainLen f) (e x + e y) := fun h => by
        rcases hcv.mp h with h | h
        · exact hc.1 h
        · exact hc.2 h
      simp only [hnc, ↓reduceIte]
      rw [geo_pair_lo _ (place_lt R hab), phi21 hq1 hq2,
        phi_self (div_nonneg (by linarith) (by linarith)) (by norm_num : 0 < 2)]
      rw [q_out R hc.2 hc.1 hab] at sxy
      linarith

lemma qOut_ratio : 0 ≤ (1 - qOut f) / qOut f ∧ (1 - qOut f) / qOut f ≤ 1 := by
  obtain ⟨hq1, hq2⟩ := qOut_bounds R
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- **Theorem 1, the converse**, with the member of the family named: f is the member with the
order `place f`, the chain of length `chainLen f` and the ratio r = (1 − q)/q. -/
theorem thm1_eq : ∀ k : X → ℕ, 0 < size k → ∀ z,
    f k z = fam (place f) (chainLen f) ((1 - qOut f) / qOut f) k z := by
  classical
  obtain ⟨hr0, hr1⟩ := qOut_ratio R
  have F := fam_isRule (place_inj R) hr0 hr1 (chainLen f)
  refine lemma2 R F (fun x y hxy z => ?_)
  by_cases hzx : z = x
  · subst hzx; exact fam_pair R hxy
  · by_cases hzy : z = y
    · subst hzy
      rw [add_comm]
      exact fam_pair R hxy.symm
    · rw [R.supp _ _ (by simp [e, hzx, hzy]), F.supp _ _ (by simp [e, hzx, hzy])]

/-- **Theorem 1, the converse**: a rule with the support condition and representative
consistency belongs to the family: there are an order (the ranks ρ), a chain length t and a
ratio 0 ≤ r ≤ 1 with f equal to the member of the family on every profile. -/
theorem thm1 : ∃ ρ : X → ℕ, Function.Injective ρ ∧ ∃ (t : ℕ) (r : ℝ), 0 ≤ r ∧ r ≤ 1 ∧
    ∀ k : X → ℕ, 0 < size k → ∀ z, f k z = fam ρ t r k z :=
  ⟨place f, place_inj R, chainLen f, _, (qOut_ratio R).1, (qOut_ratio R).2, thm1_eq R⟩

omit R in
variable (f) in
/-- The rule treats the alternatives alike: renaming the alternatives in the profile renames
them in the lottery. -/
def Neutral : Prop := ∀ (σ : Equiv.Perm X) (k : X → ℕ) (x : X), f (k ∘ σ) x = f k (σ x)

lemma q_half (hN : Neutral f) {x y : X} (hxy : x ≠ y) : q f x y = 1/2 := by
  have hk : (e x + e y) ∘ Equiv.swap x y = e x + e y := by
    funext v
    simp only [Function.comp_apply, Pi.add_apply, e, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have h := hN (Equiv.swap x y) (e x + e y) x
  rw [hk, Equiv.swap_apply_left] at h
  have s := q_swap R hxy
  unfold q at s ⊢
  rw [add_comm (e y)] at s
  linarith

/-- **Corollary 2 (1)**: a neutral rule with the support condition and representative
consistency is the random ballot, the geometric rule with ratio one. -/
theorem cor2_neutral (hN : Neutral f) :
    ∀ k : X → ℕ, 0 < size k → ∀ z, f k z = geo (fun x => (Fintype.equivFin X x : ℕ)) 1 k z := by
  classical
  set ρ : X → ℕ := fun x => (Fintype.equivFin X x : ℕ) with hρ
  have hinj : Function.Injective ρ := fun a b h => (Fintype.equivFin X).injective (Fin.ext h)
  have F := fam_isRule hinj zero_le_one le_rfl 0
  have hfam : ∀ k, fam ρ 0 1 k = geo ρ 1 k := by
    intro k
    funext z
    have : ¬ ChainVoted ρ 0 k := fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h
    simp [fam, this]
  have half : phi 1 2 1 = 1/2 := by norm_num [phi]
  have pairx : ∀ x y : X, x ≠ y → f (e x + e y) x = fam ρ 0 1 (e x + e y) x := by
    intro x y hxy
    rw [hfam]
    show q f x y = _
    rw [q_half R hN hxy]
    rcases lt_or_gt_of_ne (hinj.ne hxy) with h | h
    · rw [geo_pair_hi 1 h, half]
    · rw [geo_pair_lo 1 h, phi_self zero_le_one (by norm_num : 0 < 2), half]
      norm_num
  intro k hk z
  rw [← hfam]
  refine lemma2 R F (fun x y hxy z => ?_) k hk z
  by_cases hzx : z = x
  · subst hzx; exact pairx z y hxy
  · by_cases hzy : z = y
    · subst hzy
      rw [add_comm]
      exact pairx z x hxy.symm
    · rw [R.supp _ _ (by simp [e, hzx, hzy]), F.supp _ _ (by simp [e, hzx, hzy])]

end Classify

/-! ### Dependent draws (Section 5) -/

/-- Consistency under dependent draws: for every grouping and every joint law μ of the
results (non-negative weights on the tuples of results) in which group d returns z with
probability `f (kd d) z`. -/
def DepCons (f : (X → ℕ) → X → ℝ) : Prop :=
  ∀ (D : ℕ) (kd : Fin D → X → ℕ), (∀ d, 0 < size (kd d)) → ∀ μ : (Fin D → X) → ℝ,
    (∀ y, 0 ≤ μ y) → (∀ d z, ∑ y, μ y * (if y d = z then 1 else 0) = f (kd d) z) → ∀ x,
      ∑ y, μ y * f (second kd y) x = f (∑ d, kd d) x

/-- The geometric rule with r = 1 is the random ballot. -/
lemma geo_one (hρ : Function.Injective ρ) (k : X → ℕ) (x : X) :
    geo ρ 1 k x = k x / size k := by
  simp only [geo, phi, ↓reduceIte, mass_le hρ, Nat.cast_add]
  ring

/-- **Theorem 3, the random ballot**: it is consistent under dependent draws, by linearity of
expectation. -/
theorem ballot_depCons (hρ : Function.Injective ρ) : DepCons (geo ρ 1) := by
  intro D kd hkd μ _ hμ x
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

/-- Under a joint law with the given marginals, a draw of positive weight takes from every group
a result of positive probability. -/
lemma law_pos {f : (X → ℕ) → X → ℝ} {D : ℕ} {kd : Fin D → X → ℕ} {μ : (Fin D → X) → ℝ}
    (hμ0 : ∀ y, 0 ≤ μ y) (hμ : ∀ d z, ∑ y, μ y * (if y d = z then 1 else 0) = f (kd d) z)
    {y : Fin D → X} (hy : μ y ≠ 0) (d : Fin D) : f (kd d) (y d) ≠ 0 := by
  intro h0
  rw [← hμ d (y d)] at h0
  have := (sum_eq_zero_iff_of_nonneg (fun y' _ => mul_nonneg (hμ0 y')
    (by split_ifs <;> norm_num))).mp h0 y (mem_univ _)
  simp only [↓reduceIte, mul_one] at this
  exact hy this

/-- The weights of a joint law add up to one. -/
lemma law_total {f : (X → ℕ) → X → ℝ} {D : ℕ} {kd : Fin D → X → ℕ} {μ : (Fin D → X) → ℝ}
    (hμ : ∀ d z, ∑ y, μ y * (if y d = z then 1 else 0) = f (kd d) z)
    (hp : ∀ d, ∑ z, f (kd d) z = 1) (d : Fin D) : ∑ y, μ y = 1 := by
  rw [← hp d]
  simp only [← hμ d]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [← mul_sum]
  simp

/-- **Theorem 3, the chain on top of the random ballot**: every member of the family with r = 1
is consistent under dependent draws. -/
theorem fam_depCons (hρ : Function.Injective ρ) (t : ℕ) : DepCons (fam ρ t 1) := by
  classical
  intro D kd hkd μ hμ0 hμ x
  have nz : ∀ y, μ y ≠ 0 → ∀ d, fam ρ t 1 (kd d) (y d) ≠ 0 := fun y hy d => law_pos hμ0 hμ hy d
  by_cases hc : ChainVoted ρ t (∑ d, kd d)
  · -- the highest alternative of the chain with a vote is the result of every draw
    obtain ⟨d0, -⟩ : ∃ d0 : Fin D, True := by
      obtain ⟨w, -, hw⟩ := hc
      obtain ⟨d, -⟩ := pos_sum.mp hw
      exact ⟨d, trivial⟩
    rw [sum_congr rfl (fun y _ => show μ y * fam ρ t 1 (second kd y) x =
        μ y * fam ρ t 1 (∑ d, kd d) x by
      by_cases h0 : μ y = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [fam_same hρ hkd hc (nz y h0) x]), ← sum_mul,
      law_total hμ (fun d => fam_sum hρ zero_le_one t (hkd d)) d0, one_mul]
  · -- no vote for the chain: the random ballot throughout
    have hg : ∀ k : X → ℕ, ¬ ChainVoted ρ t k → fam ρ t 1 k = geo ρ 1 k := by
      intro k hk
      funext z
      unfold fam
      simp only [hk, ↓reduceIte]
    have hgd : ∀ d, ¬ ChainVoted ρ t (kd d) := by
      rintro d ⟨z, hzt, hz⟩
      exact hc ⟨z, hzt, pos_sum.mpr ⟨d, hz⟩⟩
    rw [hg _ hc, ← ballot_depCons hρ D kd hkd μ hμ0 (fun d z => by rw [hμ d z, hg _ (hgd d)]) x]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases h0 : μ y = 0
    · rw [h0, zero_mul, zero_mul]
    · have : ¬ ChainVoted ρ t (second kd y) := by
        rintro ⟨z, hzt, hz⟩
        obtain ⟨d, rfl⟩ := pos_second hz
        exact hgd d ⟨y d, hzt, fam_support hρ t 1 _ (nz y h0 d)⟩
      rw [hg _ this]

/-- Independent draws are one of the joint laws: consistency under dependent draws implies
representative consistency. -/
lemma repCons_of_depCons {f : (X → ℕ) → X → ℝ} (hnn : ∀ k x, 0 ≤ f k x)
    (hsum : ∀ k, 0 < size k → ∑ x, f k x = 1) (h : DepCons f) : RepCons f := by
  intro D kd hkd x
  unfold twoStage
  refine h D kd hkd (fun y => ∏ d, f (kd d) (y d))
    (fun y => prod_nonneg (fun d _ => hnn _ _)) (fun d z => ?_) x
  rw [sum_prod_one (fun d => f (kd d)) (fun d => hsum _ (hkd d)) d
    (fun w => if w = z then 1 else 0)]
  simp

/-- φ₄(2) = φ₂(1) only for r = 0 or r = 1. -/
lemma phi_42 {r : ℝ} (hr0 : 0 ≤ r) (h : phi r 4 2 = phi r 2 1) : r = 0 ∨ r = 1 := by
  by_cases h1 : r = 1
  · exact Or.inr h1
  left
  simp only [phi, h1, ↓reduceIte] at h
  have d2 : (1 : ℝ) - r ^ 2 ≠ 0 := sub_ne_zero.mpr (pow_ne_one hr0 h1 (by norm_num)).symm
  have d4 : (1 : ℝ) - r ^ 4 ≠ 0 := sub_ne_zero.mpr (pow_ne_one hr0 h1 (by norm_num)).symm
  rw [div_eq_div_iff d4 d2] at h
  have : (1 - r) ^ 3 * (1 + r) * r = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd (by linarith [pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h'']) h1
    · linarith
  · exact h'

section DepConverse

variable {f : (X → ℕ) → X → ℝ} (R : IsRule f)
include R

/-- If the rule gives the higher of two alternatives outside the chain the same probability on
two votes each as on one vote each, the common q is one half: φ₄(2) = φ₂(1) forces r = 1. -/
lemma qOut_half_of {a b : X} (ha : ¬ InChain f a) (hb : ¬ InChain f b) (h : Above f a b)
    (hE : f (line 0 a b 4 2) a = q f a b) : qOut f = 1/2 := by
  have hab := h.1
  have hQ : q f a b = qOut f := q_out R ha hb h
  obtain ⟨hq1, hq2⟩ := qOut_bounds R
  obtain ⟨m0, m1⟩ := mixed_out R ha hb hab
  have l1 := lemma1 R hab (n := 4) (by norm_num) (i := 2) (by norm_num)
  rw [hE] at l1
  simp only [m1.ne, m0.ne', ↓reduceIte] at l1
  rw [hQ] at l1
  rcases phi_42 (qOut_ratio R).1 (by rw [phi21 hq1 hq2]; exact l1.symm) with h0 | h1
  · rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · linarith [hQ ▸ m1]
    · linarith
  · rw [div_eq_one_iff_eq (by linarith)] at h1
    linarith

/-- Two mixed pairs of the same two alternatives, both drawing the same result: the two-stage
procedure elects the higher with the probability q of the pair, the rule with φ₄(2). So
consistency under dependent draws forces q = 1/2 outside the chain. -/
lemma qOut_half (hD : DepCons f) {a b : X} (ha : ¬ InChain f a) (hb : ¬ InChain f b)
    (h : Above f a b) : qOut f = 1/2 := by
  classical
  have hab := h.1
  have m1 := (mixed_out R ha hb hab).2
  let ca : Fin 2 → X := fun _ => a
  let cb : Fin 2 → X := fun _ => b
  let kd : Fin 2 → X → ℕ := fun _ => e a + e b
  let μ : (Fin 2 → X) → ℝ := fun y =>
    q f a b * (if y = ca then 1 else 0) + (1 - q f a b) * (if y = cb then 1 else 0)
  have sumμ : ∀ g : (Fin 2 → X) → ℝ, ∑ y, μ y * g y = q f a b * g ca + (1 - q f a b) * g cb := by
    intro g
    simp [μ, add_mul, sum_add_distrib]
  have hm : ∀ d z, ∑ y, μ y * (if y d = z then 1 else 0) = f (kd d) z := by
    intro d z
    rw [sumμ]
    simp only [ca, cb, kd]
    rcases eq_or_ne z a with rfl | hza
    · simp [Ne.symm hab]
      rfl
    · rcases eq_or_ne z b with rfl | hzb
      · simp [hab]
        rw [← q_swap R hab, q, add_comm]
      · simp [Ne.symm hza, Ne.symm hzb]
        exact (R.supp _ _ (by simp [e, hza, hzb])).symm
  have hpos : ∀ d, 0 < size (kd d) := fun d => by simp [kd, size_pair]
  have hμ0 : ∀ y, 0 ≤ μ y := fun y => by
    simp only [μ]
    have h0 : 0 ≤ q f a b := q_nn R a b
    have h1 : 0 ≤ 1 - q f a b := by linarith
    exact add_nonneg (mul_nonneg h0 (by split_ifs <;> norm_num))
      (mul_nonneg h1 (by split_ifs <;> norm_num))
  have hE := hD 2 kd hpos μ hμ0 hm a
  rw [sumμ] at hE
  have s1 : f (second kd ca) a = 1 := by
    rw [sure_of_only R (w := a) (by rw [size_second]; simp [kd, size_pair])
      (fun v hv => by simp [second, ca, Ne.symm hv])]
    simp
  have s2 : f (second kd cb) a = 0 := R.supp _ _ (by simp [second, cb, Ne.symm hab])
  rw [s1, s2, mul_one, mul_zero, add_zero] at hE
  have hsum : (∑ d, kd d) = line 0 a b 4 2 := by
    funext v
    simp only [Finset.sum_apply, Fin.sum_univ_two, kd, Pi.add_apply, line_apply, e,
      Pi.zero_apply]
    rcases eq_or_ne v a with rfl | hva
    · simp [hab]
    · rcases eq_or_ne v b with rfl | hvb
      · simp [hva]
      · simp [hva, hvb]
  rw [hsum] at hE
  exact qOut_half_of R ha hb h hE.symm

/-- With fewer than two alternatives outside the chain the ratio plays no role. -/
lemma fam_eq_one_of_few (hfew : ¬ ∃ a b : X, a ≠ b ∧ ¬ InChain f a ∧ ¬ InChain f b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ∀ k : X → ℕ, 0 < size k → ∀ z,
      fam (place f) (chainLen f) r k z = fam (place f) (chainLen f) 1 k z := by
  classical
  intro k hk z
  by_cases hc : ChainVoted (place f) (chainLen f) k
  · unfold fam
    simp only [hc, ↓reduceIte]
  · obtain ⟨w, hw⟩ : ∃ w, 0 < k w := by
      by_contra h
      push Not at h
      have : size k = 0 := sum_eq_zero (fun v _ => by have := h v; omega)
      omega
    have hout : ∀ v, 0 < k v → ¬ InChain f v := fun v hv hin =>
      hc ⟨v, (chain_iff R v).mp hin, hv⟩
    have honly : ∀ v, v ≠ w → k v = 0 := by
      intro v hvw
      by_contra hv
      exact hfew ⟨v, w, hvw, hout v (by omega), hout w hw⟩
    rw [sure_of_only (fam_isRule (place_inj R) hr0 hr1 _) hk honly,
      sure_of_only (fam_isRule (place_inj R) zero_le_one le_rfl _) hk honly]

/-- If the common q is one half whenever two alternatives lie outside the chain, f is the member
of the family with r = 1. -/
lemma fam_one_of (hh : ∀ a b : X, ¬ InChain f a → ¬ InChain f b → Above f a b → qOut f = 1/2) :
    ∀ k : X → ℕ, 0 < size k → ∀ z, f k z = fam (place f) (chainLen f) 1 k z := by
  classical
  intro k hk z
  rw [thm1_eq R k hk z]
  by_cases hfew : ∃ a b : X, a ≠ b ∧ ¬ InChain f a ∧ ¬ InChain f b
  · obtain ⟨a, b, hab, ha, hb⟩ := hfew
    have hhalf : qOut f = 1/2 := by
      rcases above_total R hab with h | h
      · exact hh a b ha hb h
      · exact hh b a hb ha h
    rw [show (1 - qOut f) / qOut f = 1 by rw [hhalf]; norm_num]
  · exact fam_eq_one_of_few R hfew (qOut_ratio R).1 (qOut_ratio R).2 k hk z

/-- **Theorem 3, the converse**: a rule with the support condition that is consistent under
dependent draws is a chain on top of the random ballot, a member of the family with r = 1. -/
theorem thm3_converse (hD : DepCons f) : ∃ ρ : X → ℕ, Function.Injective ρ ∧ ∃ t : ℕ,
    ∀ k : X → ℕ, 0 < size k → ∀ z, f k z = fam ρ t 1 k z :=
  ⟨place f, place_inj R, chainLen f, fam_one_of R (fun _ _ ha hb h => qOut_half R hD ha hb h)⟩

/-- **Corollary 2 (3)**: a rule with the support condition and representative consistency that
gives the same lottery to a profile and to its double is a chain on top of the random ballot. -/
theorem cor2_copies (hcopy : ∀ k : X → ℕ, f (2 • k) = f k) : ∃ ρ : X → ℕ,
    Function.Injective ρ ∧ ∃ t : ℕ, ∀ k : X → ℕ, 0 < size k → ∀ z, f k z = fam ρ t 1 k z := by
  refine ⟨place f, place_inj R, chainLen f, fam_one_of R (fun a b ha hb h => ?_)⟩
  refine qOut_half_of R ha hb h ?_
  have : line 0 a b 4 2 = 2 • (e a + e b) := by
    funext v
    simp only [line_apply, Pi.smul_apply, Pi.add_apply, e, Pi.zero_apply, smul_eq_mul]
    rcases eq_or_ne v a with rfl | hva
    · simp [h.1]
    · rcases eq_or_ne v b with rfl | hvb
      · simp [hva]
      · simp [hva, hvb]
  rw [this, hcopy]
  rfl

end DepConverse

/-- **Theorem 3, the converse**, from the support condition alone: representative consistency
follows from consistency under dependent draws, as independent draws are one joint law. -/
theorem thm3 {f : (X → ℕ) → X → ℝ} (hnn : ∀ k x, 0 ≤ f k x)
    (hsum : ∀ k, 0 < size k → ∑ x, f k x = 1) (hsupp : ∀ k x, k x = 0 → f k x = 0)
    (hD : DepCons f) : ∃ ρ : X → ℕ, Function.Injective ρ ∧ ∃ t : ℕ,
      ∀ k : X → ℕ, 0 < size k → ∀ z, f k z = fam ρ t 1 k z :=
  thm3_converse ⟨hnn, hsum, hsupp, repCons_of_depCons hnn hsum hD⟩ hD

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

/-! ### Districts that count once (Section 6) -/

/-- The profile after the first stage when every group counts once. -/
def once {D : ℕ} (y : Fin D → X) (z : X) : ℕ := ∑ d, if y d = z then 1 else 0

/-- Consistency with groups counted once, independent draws. -/
def OnceCons (f : (X → ℕ) → X → ℝ) : Prop :=
  ∀ (D : ℕ) (kd : Fin D → X → ℕ), (∀ d, 0 < size (kd d)) → ∀ x,
    ∑ y : Fin D → X, (∏ d, f (kd d) (y d)) * f (once y) x = f (∑ d, kd d) x

variable (ρ) in
/-- The priority rule of the order given by the ranks ρ. -/
noncomputable def prio (k : X → ℕ) (x : X) : ℝ := by
  classical
  exact if IsTop ρ k x then 1 else 0

omit [DecidableEq X] in
/-- Every non-empty profile has a highest alternative with a vote. -/
lemma exists_top_of_size {k : X → ℕ} (hk : 0 < size k) : ∃ u, IsTop ρ k u := exists_top (by
  by_contra h
  push Not at h
  have : size k = 0 := sum_eq_zero (fun z _ => by have := h z; omega)
  omega)

/-- When every group returns its highest alternative, the profile counted once has the same
highest alternative as the whole profile. -/
lemma prio_once_top (hρ : Function.Injective ρ) {D : ℕ} {kd : Fin D → X → ℕ} {top : Fin D → X}
    (htop : ∀ d, IsTop ρ (kd d) (top d)) (x : X) :
    prio ρ (once top) x = prio ρ (∑ d, kd d) x := by
  classical
  by_cases hD : ∃ d : Fin D, True
  · obtain ⟨u, hu⟩ := exists_top (ρ := ρ) (k := ∑ d, kd d) (by
      obtain ⟨d, -⟩ := hD
      exact ⟨top d, pos_sum.mpr ⟨d, (htop d).1⟩⟩)
    obtain ⟨d0, hd0⟩ := pos_sum.mp hu.1
    have hd0top : top d0 = u :=
      top_unique hρ (htop d0) ⟨hd0, fun z hz => hu.2 z (pos_sum.mpr ⟨d0, hz⟩)⟩
    have hon : IsTop ρ (once top) u := by
      refine ⟨?_, fun z hz => ?_⟩
      · exact lt_of_lt_of_le (by simp [hd0top]) (single_le_sum (f := fun d =>
          if top d = u then 1 else 0) (fun _ _ => by positivity) (mem_univ d0))
      · obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
        have hdz : top d = z := by by_contra h; simp [h] at hd
        rw [← hdz]
        exact hu.2 _ (pos_sum.mpr ⟨d, (htop d).1⟩)
    simp only [prio]
    by_cases hx : IsTop ρ (∑ d, kd d) x
    · have hx' : IsTop ρ (once top) x := by rw [top_unique hρ hx hu]; exact hon
      simp only [hx, hx', ↓reduceIte]
    · have hx' : ¬ IsTop ρ (once top) x := fun h => hx (by rw [top_unique hρ h hon]; exact hu)
      simp only [hx, hx', ↓reduceIte]
  · push Not at hD
    have h0 : ∀ z, (∑ d, kd d) z = 0 := fun z => by
      simp only [Finset.sum_apply]
      exact sum_eq_zero (fun i _ => (hD i).elim)
    have hon : ∀ z, once top z = 0 := fun z => sum_eq_zero (fun i _ => (hD i).elim)
    have a : ¬ IsTop ρ (once top) x := fun h => by have := h.1; rw [hon] at this; omega
    have b : ¬ IsTop ρ (∑ d, kd d) x := fun h => by have := h.1; rw [h0] at this; omega
    simp only [prio, a, b, ↓reduceIte]

/-- **Proposition 5, the priority rules pass**: the highest alternative with a vote is the
result of some group, and no group returns a higher one. -/
theorem prio_onceCons (hρ : Function.Injective ρ) : OnceCons (prio ρ) := by
  classical
  intro D kd hkd x
  choose top htop using fun d => exists_top_of_size (ρ := ρ) (hkd d)
  have hprod : ∀ y : Fin D → X, (∏ d, prio ρ (kd d) (y d)) = if y = top then 1 else 0 := by
    intro y
    split_ifs with hy
    · subst hy
      exact prod_eq_one (fun d _ => by simp [prio, htop d])
    · obtain ⟨d, hd⟩ : ∃ d, y d ≠ top d := by
        by_contra h
        push Not at h
        exact hy (funext h)
      exact prod_eq_zero (mem_univ d) (by
        have hn : ¬ IsTop ρ (kd d) (y d) := fun h => hd (top_unique hρ h (htop d))
        simp only [prio, hn, ↓reduceIte])
  simp only [hprod, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  exact prio_once_top hρ htop x

/-- Consistency with groups counted once, dependent draws: for every grouping and every joint
law μ of the results with the given marginals. -/
def OnceDepCons (f : (X → ℕ) → X → ℝ) : Prop :=
  ∀ (D : ℕ) (kd : Fin D → X → ℕ), (∀ d, 0 < size (kd d)) → ∀ μ : (Fin D → X) → ℝ,
    (∀ y, 0 ≤ μ y) → (∀ d z, ∑ y, μ y * (if y d = z then 1 else 0) = f (kd d) z) → ∀ x,
      ∑ y, μ y * f (once y) x = f (∑ d, kd d) x

/-- **Proposition 5 under dependent draws, the priority rules pass**: every group returns its
highest alternative for certain, so the only draw of positive weight is the tuple of these. -/
theorem prio_onceDepCons (hρ : Function.Injective ρ) : OnceDepCons (prio ρ) := by
  classical
  intro D kd hkd μ hμ0 hμ x
  choose top htop using fun d => exists_top_of_size (ρ := ρ) (hkd d)
  have hsum : ∀ d, ∑ z, prio ρ (kd d) z = 1 := fun d => by
    simp only [prio]
    rw [sum_eq_single (top d) (fun b _ hb => by
      simp [show ¬ IsTop ρ (kd d) b from fun h => hb (top_unique hρ h (htop d))])
      (by simp)]
    simp [htop d]
  rw [← prio_once_top hρ htop x]
  calc ∑ y, μ y * prio ρ (once y) x = ∑ y, μ y * prio ρ (once top) x := by
        refine sum_congr rfl (fun y _ => ?_)
        by_cases h0 : μ y = 0
        · rw [h0, zero_mul, zero_mul]
        · have : y = top := funext fun d => by
            have h := law_pos hμ0 hμ h0 d
            by_contra hne
            exact h (by simp [prio, show ¬ IsTop ρ (kd d) (y d) from
              fun h' => hne (top_unique hρ h' (htop d))])
          rw [this]
    _ = prio ρ (once top) x := by
        by_cases hD : ∃ d : Fin D, True
        · obtain ⟨d0, -⟩ := hD
          rw [← sum_mul, law_total hμ hsum d0, one_mul]
        · -- no groups: the empty profile on both sides
          push Not at hD
          have hy : ∀ y : Fin D → X, y = top := fun y => funext fun d => (hD d).elim
          have hu : (univ : Finset (Fin D → X)) = {top} := by
            ext y; simp [hy y]
          simp only [hu, sum_singleton]
          have h0 : ∀ z, once top z = 0 := fun z => sum_eq_zero (fun i _ => (hD i).elim)
          have b : ¬ IsTop ρ (once top) x := fun h => by have := h.1; rw [h0] at this; omega
          simp [prio, b]

/-- Independent draws are one of the joint laws: consistency with groups counted once under
dependent draws implies it under independent draws. -/
lemma onceCons_of_depCons {f : (X → ℕ) → X → ℝ} (hnn : ∀ k x, 0 ≤ f k x)
    (hsum : ∀ k, 0 < size k → ∑ x, f k x = 1) (h : OnceDepCons f) : OnceCons f := by
  intro D kd hkd x
  refine h D kd hkd (fun y => ∏ d, f (kd d) (y d))
    (fun y => prod_nonneg (fun d _ => hnn _ _)) (fun d z => ?_) x
  rw [sum_prod_one (fun d => f (kd d)) (fun d => hsum _ (hkd d)) d
    (fun w => if w = z then 1 else 0)]
  simp

/-- A rule for districts that count once: lotteries on non-empty profiles, the support
condition, consistency with groups counted once. -/
structure IsOnceRule (f : (X → ℕ) → X → ℝ) : Prop where
  sum : ∀ k, 0 < size k → ∑ x, f k x = 1
  supp : ∀ k x, k x = 0 → f k x = 0
  cons : OnceCons f

/-- The rule elects w for certain on k. -/
def Sure (f : (X → ℕ) → X → ℝ) (k : X → ℕ) (w : X) : Prop := ∀ a, f k a = if a = w then 1 else 0

section Once

variable {f : (X → ℕ) → X → ℝ} (R : IsOnceRule f)
include R

/-- A profile with votes for w only elects w. -/
lemma sure_only {k : X → ℕ} {w : X} (hk : 0 < size k) (hw : ∀ z, z ≠ w → k z = 0) :
    Sure f k w := by
  intro a
  split_ifs with h
  · have hs := R.sum k hk
    rw [sum_eq_single w (fun b _ hb => R.supp _ _ (hw b hb)) (by simp)] at hs
    rw [h, hs]
  · exact R.supp _ _ (hw a h)

lemma sure_e (w : X) : Sure f (e w) w :=
  sure_only R (by simp [size_e]) (fun z hz => by simp [e, hz])

lemma sure_ee (w : X) : Sure f (e w + e w) w :=
  sure_only R (by simp only [size_add, size_e]; norm_num) (fun z hz => by simp [e, hz])

/-- Consistency counted once for a grouping into two groups. -/
lemma once2 (p p' : X → ℕ) (hp : 0 < size p) (hp' : 0 < size p') (x : X) :
    f (p + p') x = ∑ a, ∑ b, f p a * f p' b * f (e a + e b) x := by
  have h := R.cons 2 ![p, p'] (by intro d; fin_cases d <;> simp [hp, hp']) x
  have hsum : ∑ d, (![p, p'] : Fin 2 → X → ℕ) d = p + p' := by simp [Fin.sum_univ_two]
  rw [hsum] at h
  rw [← h, ← Equiv.sum_comp (piFinTwoEquiv (fun _ : Fin 2 => X)).symm, Fintype.sum_prod_type]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  have hon : once ((piFinTwoEquiv fun _ : Fin 2 => X).symm (a, b)) = e a + e b := by
    funext z
    simp only [once, Fin.sum_univ_two, Pi.add_apply, e]
    simp [piFinTwoEquiv, eq_comm]
  rw [hon]
  simp [Fin.prod_univ_two]

/-- Two groups that each elect for certain. -/
lemma once_sure {p p' : X → ℕ} {w w' : X} (hp : 0 < size p) (hp' : 0 < size p')
    (h : Sure f p w) (h' : Sure f p' w') (x : X) : f (p + p') x = f (e w + e w') x := by
  rw [once2 R p p' hp hp' x]
  unfold Sure at h h'
  simp [h, h']

lemma q_swap' {x y : X} (hxy : x ≠ y) : q f y x = 1 - q f x y := by
  have hs := R.sum (e x + e y) (by simp only [size_add, size_e]; norm_num)
  rw [Fintype.sum_eq_add x y hxy (fun b hb => R.supp _ _ (by simp [e, hb.1, hb.2]))] at hs
  unfold q
  rw [add_comm (e y)]
  linarith

/-- **Every pair is decided for certain**: q = q + (1 − q)q. -/
lemma q_certain {x y : X} (hxy : x ≠ y) : q f x y = 0 ∨ q f x y = 1 := by
  -- two voters for x as a group count once
  have h1 : f (e x + e x + e y) x = q f x y := by
    rw [once_sure R (by simp only [size_add, size_e]; norm_num) (by simp [size_e]) (sure_ee R x)
      (sure_e R y)]
    rfl
  -- a mixed pair as a group, one voter for x alone
  have h2 : f (e x + e y + e x) x = q f x y + (1 - q f x y) * q f x y := by
    rw [once2 R _ _ (by simp only [size_add, size_e]; norm_num) (by simp [size_e])]
    have hx := sure_e R x
    unfold Sure at hx
    simp only [hx, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ↓reduceIte]
    rw [Fintype.sum_eq_add x y hxy (fun b hb => by rw [R.supp _ b (by simp [e, hb.1, hb.2]),
      zero_mul])]
    rw [(sure_ee R x) x, add_comm (e y) (e x)]
    have := q_swap' R hxy
    unfold q at this ⊢
    rw [add_comm (e y) (e x)] at this
    rw [this]
    simp
  rw [show e x + e y + e x = e x + e x + e y by abel, h1] at h2
  have : q f x y * (1 - q f x y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- x beats y for certain. -/
def Beats (f : (X → ℕ) → X → ℝ) (x y : X) : Prop := x ≠ y ∧ q f x y = 1

lemma sure_pair {x y : X} (h : Beats f x y) : Sure f (e x + e y) x := by
  have hs := q_swap' R h.1
  intro a
  by_cases hax : a = x
  · subst hax; simp only [↓reduceIte]; exact h.2
  · by_cases hay : a = y
    · subst hay
      have h2 := h.2
      unfold q at hs h2
      simp only [hax, ↓reduceIte]
      rw [add_comm, hs, h2]
      ring
    · simp only [hax, ↓reduceIte]; exact R.supp _ _ (by simp [e, hax, hay])

lemma beats_total {x y : X} (hxy : x ≠ y) : Beats f x y ∨ Beats f y x := by
  rcases q_certain R hxy with h | h
  · right
    refine ⟨hxy.symm, ?_⟩
    rw [q_swap' R hxy, h]
    ring
  · exact Or.inl ⟨hxy, h⟩

/-- **No cycle of certain wins**: grouping x with y elects z, grouping y with z elects x. -/
lemma no_cycle' {x y z : X} (h1 : Beats f x y) (h2 : Beats f y z) (h3 : Beats f z x) : False := by
  have a := once_sure R (by simp only [size_add, size_e]; norm_num) (by simp [size_e])
    (sure_pair R h1) (sure_e R z) x
  have b := once_sure R (by simp only [size_add, size_e]; norm_num) (by simp [size_e])
    (sure_pair R h2) (sure_e R x) x
  rw [show e y + e z + e x = e x + e y + e z by abel, a, add_comm (e x) (e z),
    add_comm (e y) (e x), sure_pair R h3 x, sure_pair R h1 x] at b
  simp [h3.1.symm] at b

lemma beats_trans {x y z : X} (h1 : Beats f x y) (h2 : Beats f y z) : Beats f x z := by
  have hxz : x ≠ z := by
    rintro rfl
    have := q_swap' R h1.1
    rw [h1.2, h2.2] at this
    norm_num at this
  rcases beats_total R hxz with h | h
  · exact h
  · exact (no_cycle' R h1 h2 h).elim

variable (f) in
/-- The rank of x: the number of alternatives that beat it for certain. -/
noncomputable def rank (x : X) : ℕ := by
  classical
  exact (univ.filter fun z => Beats f z x).card

lemma rank_lt {x y : X} (h : Beats f x y) : rank f x < rank f y := by
  classical
  unfold rank
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact beats_trans R hz h
  · have : x ∈ univ.filter fun z => Beats f z x := hsub (by simp [h])
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.1 rfl

lemma rank_inj : Function.Injective (rank f) := by
  intro x y hxy
  by_contra hne
  rcases beats_total R hne with h | h
  · exact absurd hxy (rank_lt R h).ne
  · exact absurd hxy.symm (rank_lt R h).ne

lemma beats_of_rank {x y : X} (hxy : x ≠ y) (h : rank f x ≤ rank f y) : Beats f x y := by
  rcases beats_total R hxy with h' | h'
  · exact h'
  · exact absurd h (not_le.mpr (rank_lt R h'))

lemma prio_of_sure {k : X → ℕ} {u : X} (hu : IsTop (rank f) k u) (h : Sure f k u) (x : X) :
    f k x = prio (rank f) k x := by
  rw [h x]
  by_cases hx : x = u
  · subst hx; simp [prio, hu]
  · have : ¬ IsTop (rank f) k x := fun h' => hx (top_unique (rank_inj R) h' hu)
    simp [prio, hx, this]

/-- **Proposition 5, the converse**: a rule with the support condition that is consistent with
groups counted once is the priority rule of the order "beats for certain". -/
theorem prop5 : ∀ k : X → ℕ, 0 < size k → ∀ x, f k x = prio (rank f) k x := by
  intro k
  induction hn : size k using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  intro hk0 x
  have hk : 0 < size k := by omega
  obtain ⟨u, hu⟩ := exists_top (ρ := rank f) (k := k) (by
    by_contra h
    push Not at h
    have : size k = 0 := sum_eq_zero (fun z _ => by have := h z; omega)
    omega)
  by_cases hone : ∀ z, z ≠ u → k z = 0
  · exact prio_of_sure R hu (sure_only R hk hone) x
  push Not at hone
  obtain ⟨v, hvu, hv⟩ := hone
  have hv : 0 < k v := Nat.pos_of_ne_zero hv
  have huv : Beats f u v := beats_of_rank R hvu.symm (hu.2 v hv)
  set rest : X → ℕ := fun z => k z - e u z - e v z with hrest
  have hsplit : k = (e u + e v) + rest := by
    funext z
    simp only [Pi.add_apply, hrest, e]
    have := hu.1
    by_cases hzu : z = u
    · subst hzu; simp [hvu.symm]; omega
    · by_cases hzv : z = v
      · subst hzv; simp [hzu]; omega
      · simp [hzu, hzv]
  have hsz : size k = 2 + size rest := by
    rw [hsplit, size_add, size_add, size_e, size_e]
  by_cases hr : size rest = 0
  · have hr0 : ∀ z, rest z = 0 := fun z => (sum_eq_zero_iff.mp hr) z (mem_univ z)
    have hk2 : k = e u + e v := by rw [hsplit]; funext z; simp [hr0]
    have hs : Sure f k u := by rw [hk2]; exact sure_pair R huv
    exact prio_of_sure R hu hs x
  · have hr' : 0 < size rest := Nat.pos_of_ne_zero hr
    obtain ⟨t, ht⟩ := exists_top (ρ := rank f) (k := rest) (by
      by_contra h
      push Not at h
      exact hr (sum_eq_zero (fun z _ => by have := h z; omega)))
    have hst : Sure f rest t := fun a => by
      rw [ih (size rest) (by omega) rest rfl hr' a]
      by_cases ha : a = t
      · subst ha; simp [prio, ht]
      · have : ¬ IsTop (rank f) rest a := fun h' => ha (top_unique (rank_inj R) h' ht)
        simp [prio, ha, this]
    have hfk : ∀ a, f k a = f (e u + e t) a := fun a => by
      rw [hsplit]
      exact once_sure R (by simp only [size_add, size_e]; norm_num) hr' (sure_pair R huv) hst a
    have htk : 0 < k t := by
      have := ht.1
      simp only [hrest] at this
      omega
    have hs : Sure f k u := by
      intro a
      rw [hfk a]
      by_cases htu : t = u
      · rw [htu]; exact sure_ee R u a
      · exact sure_pair R (beats_of_rank R (Ne.symm htu) (hu.2 t htk)) a
    exact prio_of_sure R hu hs x

end Once

/-- **Proposition 5 under dependent draws**: a rule with the support condition is consistent
with groups counted once for every joint law exactly when it is a priority rule. -/
theorem prop5_dep {f : (X → ℕ) → X → ℝ} (hnn : ∀ k x, 0 ≤ f k x)
    (hsum : ∀ k, 0 < size k → ∑ x, f k x = 1) (hsupp : ∀ k x, k x = 0 → f k x = 0) :
    OnceDepCons f ↔ ∃ ρ : X → ℕ, Function.Injective ρ ∧
      ∀ k : X → ℕ, 0 < size k → ∀ x, f k x = prio ρ k x := by
  constructor
  · intro h
    have R : IsOnceRule f := ⟨hsum, hsupp, onceCons_of_depCons hnn hsum h⟩
    exact ⟨rank f, rank_inj R, prop5 R⟩
  · rintro ⟨ρ, hρ, hf⟩ D kd hkd μ hμ0 hμ x
    have hd : ∀ d z, ∑ y, μ y * (if y d = z then 1 else 0) = prio ρ (kd d) z := fun d z => by
      rw [hμ d z, hf _ (hkd d)]
    have hon : ∀ y : Fin D → X, 0 < D → 0 < size (once y) := by
      intro y h
      have h1 : 1 ≤ once y (y ⟨0, h⟩) := by
        unfold once
        exact le_trans (by simp) (single_le_sum (f := fun d => if y d = y ⟨0, h⟩ then 1 else 0)
          (fun _ _ => by positivity) (mem_univ ⟨0, h⟩))
      exact lt_of_lt_of_le h1 (single_le_sum (f := fun z => once y z)
        (fun _ _ => by positivity) (mem_univ _))
    rcases Nat.eq_zero_or_pos D with hD | hD
    · -- no groups: the empty profile, on which f vanishes by the support condition
      subst hD
      have h0 : ∀ z, (∑ d : Fin 0, kd d) z = 0 := fun z => by simp
      have hy : ∀ y : Fin 0 → X, once y = 0 := fun y => funext fun z => by simp [once]
      simp only [hy, hsupp _ x (h0 x), hsupp 0 x rfl, mul_zero, sum_const_zero]
    · have hsz : 0 < size (∑ d, kd d) := by
        rw [size_sum]
        exact lt_of_lt_of_le (hkd ⟨0, hD⟩) (single_le_sum (f := fun d => size (kd d))
          (fun _ _ => Nat.zero_le _) (mem_univ _))
      rw [hf _ hsz, ← prio_onceDepCons hρ D kd hkd μ hμ0 hd x]
      refine sum_congr rfl (fun y _ => ?_)
      by_cases h0 : μ y = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [hf _ (hon y hD)]

end RepConsistency
