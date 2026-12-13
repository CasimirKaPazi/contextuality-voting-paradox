/-
  The third tie-breaker of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Sections 8 and 9): the
  voter votes again. Proposition 15 (b) and (c) for it, and the first
  statement of Proposition 16 for fixed exponents of the weights.

  Setting. Margins are skew-symmetric matrices G on a finite type α, and a
  lottery is maximal as in `ClonesMaximal.IsMaxL`. A voter's strict ballot is
  given by ranks, with margins `ballotR` (those of `Schulze.ballot`). The
  proofs use determinants and Cramer's rule in place of the Pfaffians and
  the lotteries p^E of Appendix B.
  * `tendsto_quot`, `sign_eventually`: near zero from the right, a nonzero
    polynomial has a fixed sign, and a bounded quotient of polynomials has
    a limit.
  * `mul_cand`, `eq_quot`: Cramer's rule. If the margins among S are
    invertible, a maximal lottery whose support is S with one more
    candidate e is a fixed vector of cofactors (`cand`), normalised.
  * `exists_limitP`: for margins whose entries are polynomials in a weight ε,
    skew-symmetric and with a determinant among every even set that is not
    the zero polynomial, the maximal lottery is unique for small ε > 0
    (`MaximalLotteries.unique_of_det`), and it tends to a lottery that is
    maximal at ε = 0. The proof: every small ε has a maximal lottery that is
    the candidate lottery of its support; whether a candidate lottery is
    maximal is a finite set of signs of polynomials, so it holds for all
    small ε or for none (`decided_good`); so one candidate lottery is the
    maximal lottery for all small ε, and it is a bounded quotient of
    polynomials.
  * `exists_limit`, `again`, `again_spec`: for margins G and a ballot R
    invertible among every even set, the margins G + εR (`M`). The
    determinant of G + εR among an even S has the determinant of R among S
    as the coefficient of ε^|S| (`evenInvP_lin`).
  * `prop15b`: Proposition 15 (b): for a strict ranking r, the maximal
    lottery of k copies of the profile with the ballot r (margins kG + R) is
    unique for large k and tends to a maximal lottery of G as k grows. The
    margins of a strict ranking are invertible among every even set
    (`evenInv_ballotR`, from `MaximalLotteries.det_ballot`).
  * `rule`, `rule_max`, `rule_unique`: maximal lotteries with ties broken by
    a random voter who votes again, the average of these limits over the
    voters; it is a maximal lottery, the unique one where there is one.
  * `again_clones`, `rule_clones`: condition 1′ of Proposition 15 (b), on
    margin matrices with clones as in `ClonesMaximal.CloneMargins` and
    ballots with the clones together (`MaximalLotteries.CloneRanks`): the
    enlarged margins have the clones as well, and the Lemma on clones
    carries the merge through the limit. Condition 2′ is Proposition 9
    (`MaximalLotteries.prop9`).
  * `again_full_tie`, `rule_full_tie`: Proposition 15 (c) for the third
    rule: at a full tie the voter's first candidate gets everything, and the
    rule is random ballot.
  * `prop17a`, `prop17b`: Proposition 17 for strict rankings, on profiles
    in which every voter has a positive weight (`marg`, `ruleW`): (a) the
    lottery is the weighted average over the voters of the limit of the
    lottery when that voter's weight is raised by ε (`bump`); (b) a rule
    that gives the maximal lottery wherever it is unique and satisfies this
    equation is this rule.
  * `exists_limit_several`: the first statement of Proposition 16 for fixed
    exponents: with ballots R i added at the weights ε ^ e i and last a
    strict ranking (or any ballot invertible among every even set) at the
    weight ε ^ d, d above every e i, the maximal lottery of the enlarged
    margins is unique for small ε and tends to a maximal lottery of G. The
    determinant among an even S has that of the last ballot as the
    coefficient of ε^(d|S|) (`coeff_det_top`).

  The rest of Proposition 16 (independence of the exponents, the order along
  the tree of clone sets, condition 1′) and Proposition 17 for rankings with
  equal ranks are in `ManyWeights.lean` and `VoteAgainRanks.lean`, and the last
  sentence of Proposition 17 (best first and worst last fail the equation at
  the tie between two cycles) in `TieExamples.lean`. Not here: the step from profiles to clone
  margins for clone sets of more than two members.
-/

module

public import Mathlib
public import Symmetry.MaximalLotteries

@[expose] public section

open Finset Filter Topology Polynomial

namespace VoteAgain

/-! ### Polynomials near zero from the right -/

/-- A property of small positive numbers that eventually holds or eventually
    fails. -/
def Decided (P : ℝ → Prop) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) ∨ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ P ε

lemma Decided.not {P : ℝ → Prop} (h : Decided P) : Decided fun ε => ¬ P ε := by
  rcases h with h | h
  · exact Or.inr (h.mono fun _ h' h'' => h'' h')
  · exact Or.inl h

lemma Decided.and {P Q : ℝ → Prop} (hP : Decided P) (hQ : Decided Q) :
    Decided fun ε => P ε ∧ Q ε := by
  rcases hP with hP | hP
  · rcases hQ with hQ | hQ
    · exact Or.inl (hP.and hQ)
    · exact Or.inr (hQ.mono fun _ h h' => h h'.2)
  · exact Or.inr (hP.mono fun _ h h' => h h'.1)

lemma decided_forall {ι : Type*} [Finite ι] {P : ι → ℝ → Prop} (h : ∀ i, Decided (P i)) :
    Decided fun ε => ∀ i, P i ε := by
  by_cases hall : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P i ε
  · exact Or.inl (eventually_all.2 hall)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rcases h i with h' | h'
    · exact absurd h' (not_eventually.2 hi)
    · exact Or.inr (h'.mono fun _ h h' => h (h' i))

/-- A decided property that holds for arbitrarily small numbers holds for
    all small numbers. -/
lemma Decided.eventually {P : ℝ → Prop} (h : Decided P) (hf : ∃ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε :=
  h.resolve_right fun h' => hf h'

/-- A nonzero polynomial is X^k times one with nonzero constant term. -/
lemma split_X {p : ℝ[X]} (hp : p ≠ 0) : ∃ k q, p = X ^ k * q ∧ q.eval 0 ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, q, by simpa using hq, fun h => hnd ?_⟩
  rw [dvd_iff_isRoot]
  exact h

/-- Near zero from the right, a nonzero polynomial has the sign of the
    constant term of its part without powers of X. -/
lemma sign_eventually (p : ℝ[X]) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < p.eval ε) ∨ (∀ᶠ ε in 𝓝[>] (0 : ℝ), p.eval ε = 0) ∨
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), p.eval ε < 0 := by
  by_cases hp : p = 0
  · exact Or.inr (Or.inl (Eventually.of_forall fun ε => by simp [hp]))
  obtain ⟨k, q, rfl, hq⟩ := split_X hp
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ^ k :=
    eventually_nhdsWithin_of_forall fun ε (h : 0 < ε) => pow_pos h k
  have hcont : Tendsto (fun ε => q.eval ε) (𝓝[>] (0 : ℝ)) (𝓝 (q.eval 0)) :=
    (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hq with hneg | hpos'
  · right; right
    filter_upwards [hpos, hcont.eventually (gt_mem_nhds hneg)] with ε h1 h2
    simp only [eval_mul, eval_pow, eval_X]
    exact mul_neg_of_pos_of_neg h1 h2
  · left
    filter_upwards [hpos, hcont.eventually (lt_mem_nhds hpos')] with ε h1 h2
    simp only [eval_mul, eval_pow, eval_X]
    exact mul_pos h1 h2

lemma decided_nonneg (p : ℝ[X]) : Decided fun ε => 0 ≤ p.eval ε := by
  rcases sign_eventually p with h | h | h
  · exact Or.inl (h.mono fun _ h => h.le)
  · exact Or.inl (h.mono fun _ h => h.ge)
  · exact Or.inr (h.mono fun _ h => not_le.2 h)

lemma decided_ne (p : ℝ[X]) : Decided fun ε => p.eval ε ≠ 0 := by
  rcases sign_eventually p with h | h | h
  · exact Or.inl (h.mono fun _ h => h.ne')
  · exact Or.inr (h.mono fun _ h h' => h' h)
  · exact Or.inl (h.mono fun _ h => h.ne)

/-- A nonzero polynomial does not vanish at small positive numbers. -/
lemma eventually_ne {p : ℝ[X]} (hp : p ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p.eval ε ≠ 0 := by
  rcases sign_eventually p with h | h | h
  · exact h.mono fun _ h => h.ne'
  · obtain ⟨k, q, rfl, hq⟩ := split_X hp
    exfalso
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q.eval ε = 0 := by
      filter_upwards [h, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε)
      simp only [eval_mul, eval_pow, eval_X] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero k h2.ne')
    have hcont : Tendsto (fun ε => q.eval ε) (𝓝[>] (0 : ℝ)) (𝓝 (q.eval 0)) :=
      (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hq (tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (this.mono fun _ h => h.symm)))
  · exact h.mono fun _ h => h.ne

/-- **A bounded quotient of polynomials has a limit at zero from the
    right.** -/
lemma tendsto_quot (p q : ℝ[X]) {B : ℝ}
    (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |p.eval ε / q.eval ε| ≤ B) :
    ∃ L, Tendsto (fun ε => p.eval ε / q.eval ε) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  obtain ⟨a, p₁, rfl, hp₁⟩ := split_X hp
  obtain ⟨b, q₁, rfl, hq₁⟩ := split_X hq
  have hc : ∀ r : ℝ[X], Tendsto (fun ε => r.eval ε) (𝓝[>] (0 : ℝ)) (𝓝 (r.eval 0)) :=
    fun r => (r.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hquot := (hc p₁).div (hc q₁) hq₁
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  rcases le_or_gt b a with hba | hab
  · refine ⟨(0 : ℝ) ^ (a - b) * (p₁.eval 0 / q₁.eval 0), ?_⟩
    have hpow : Tendsto (fun ε : ℝ => ε ^ (a - b)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (a - b))) :=
      ((continuous_pow _).tendsto 0).mono_left nhdsWithin_le_nhds
    refine (hpow.mul hquot).congr' ?_
    filter_upwards [hpos] with ε hε
    simp only [eval_mul, eval_pow, eval_X]
    have : ε ^ a = ε ^ (a - b) * ε ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]
    rw [this]
    simp only [Pi.div_apply]
    field_simp
  · -- the quotient would be unbounded
    exfalso
    have hpow : Tendsto (fun ε : ℝ => ε ^ (b - a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := ((continuous_pow (b - a)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [zero_pow (by omega)] at this
    -- ε^(b-a) times the quotient is p₁/q₁, and tends to 0
    have h0 : Tendsto (fun ε => ε ^ (b - a) * ((X ^ a * p₁).eval ε / (X ^ b * q₁).eval ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hpow.mul_const B)
      filter_upwards [hb, hpos] with ε h1 h2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos h2 _)]
      exact mul_le_mul_of_nonneg_left h1 (pow_pos h2 _).le
    have h1 : Tendsto (fun ε => ε ^ (b - a) * ((X ^ a * p₁).eval ε / (X ^ b * q₁).eval ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (p₁.eval 0 / q₁.eval 0)) := by
      refine hquot.congr' ?_
      filter_upwards [hpos] with ε hε
      simp only [eval_mul, eval_pow, eval_X]
      have : ε ^ b = ε ^ (b - a) * ε ^ a := by rw [← pow_add, Nat.sub_add_cancel hab.le]
      rw [this]
      simp only [Pi.div_apply]
      field_simp
    exact div_ne_zero hp₁ hq₁ (tendsto_nhds_unique h1 h0)

/-! ### The margins with a small added ballot -/

section Margins

open ClonesMaximal MaximalLotteries

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The margins G + εR. -/
def M (G R : α → α → ℝ) (ε : ℝ) : α → α → ℝ := fun x y => G x y + ε * R x y

omit [Fintype α] [DecidableEq α] in
lemma skew_M {G R : α → α → ℝ} (hG : Skew G) (hR : Skew R) (ε : ℝ) : Skew (M G R ε) :=
  fun a b => by simp only [M, hG a b, hR a b]; ring

/-- The margins among every even set of candidates are invertible. -/
def EvenInv (R : α → α → ℝ) : Prop := ∀ S : Finset α, Even S.card → (sub R S).det ≠ 0

/-- Margins whose entries are polynomials in a weight X, evaluated at ε. -/
noncomputable def Mp (P : α → α → ℝ[X]) (ε : ℝ) : α → α → ℝ := fun x y => (P x y).eval ε

/-- Polynomial margins that are skew-symmetric. -/
def SkewP (P : α → α → ℝ[X]) : Prop := ∀ x y, P x y = -P y x

omit [Fintype α] [DecidableEq α] in
lemma skew_Mp {P : α → α → ℝ[X]} (hP : SkewP P) (ε : ℝ) : Skew (Mp P ε) :=
  fun a b => by simp only [Mp, hP a b, eval_neg]

/-- The polynomial margins among S. -/
def subP (P : α → α → ℝ[X]) (S : Finset α) : Matrix S S ℝ[X] := Matrix.of fun i j => P i j

/-- The polynomial margins among every even set have a nonzero
    determinant. -/
def EvenInvP (P : α → α → ℝ[X]) : Prop := ∀ S : Finset α, Even S.card → (subP P S).det ≠ 0

omit [Fintype α] in
lemma eval_subP (P : α → α → ℝ[X]) (S : Finset α) (ε : ℝ) :
    (evalRingHom ε).mapMatrix (subP P S) = sub (Mp P ε) S := by
  ext i j
  simp [subP, sub, Mp]

omit [Fintype α] in
lemma eval_det_subP (P : α → α → ℝ[X]) (S : Finset α) (ε : ℝ) :
    (subP P S).det.eval ε = (sub (Mp P ε) S).det := by
  rw [← eval_subP, ← RingHom.map_det]
  rfl

/-- For small ε the margins among every even set are invertible. -/
lemma eventually_evenInv {P : α → α → ℝ[X]} (hP : EvenInvP P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), EvenInv (Mp P ε) := by
  have : ∀ S : Finset α, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Even S.card → (sub (Mp P ε) S).det ≠ 0 := by
    intro S
    by_cases hS : Even S.card
    · exact (eventually_ne (hP S hS)).mono fun ε h _ => by rwa [eval_det_subP] at h
    · exact Eventually.of_forall fun _ h => absurd h hS
  exact eventually_all.2 this

/-- The candidate lottery for the support S with e added, before
    normalising: the cofactors of Cramer's rule, polynomials in the weight. -/
noncomputable def cand (P : α → α → ℝ[X]) (S : Finset α) (e : α) (x : α) : ℝ[X] :=
  if x = e then (subP P S).det
  else if hx : x ∈ S then
    -∑ y : S, P e y * (subP P S).adjugate y ⟨x, hx⟩
  else 0

/-- **Cramer's rule.** A maximal lottery of G + εR whose support is S with e
    added, where the margins among S are invertible, is proportional to the
    candidate lottery. -/
lemma mul_cand {P : α → α → ℝ[X]} {ε : ℝ} (hM : Skew (Mp P ε)) {π : α → ℝ}
    (hπ : IsMaxL (Mp P ε) π) {S : Finset α} {e : α} (he : e ∉ S)
    (hsupp : ∀ x, 0 < π x ↔ x = e ∨ x ∈ S) (x : α) :
    π x * (sub (Mp P ε) S).det = π e * (cand P S e x).eval ε := by
  set A := sub (Mp P ε) S
  by_cases hxe : x = e
  · subst hxe; simp [cand, eval_det_subP, A]
  by_cases hx : x ∈ S
  swap
  · have : π x = 0 := le_antisymm (not_lt.1 fun h => by
      rcases (hsupp x).1 h with h | h <;> contradiction) (hπ.1 x)
    simp [cand, hxe, hx, this]
  -- the columns of S
  have hcol : ∀ y : S, ∑ i : S, π i * A i y = -(π e * Mp P ε e y) := by
    intro y
    have h0 := zero_of_pos hM hπ ((hsupp y).2 (Or.inr y.2))
    have hsplit : ∑ c, π c * Mp P ε c y =
        ∑ i : S, π i * A i y + π e * Mp P ε e y := by
      rw [← sum_subset (subset_univ (insert e S)) (fun c _ hc => by
        have : π c = 0 := le_antisymm (not_lt.1 fun h => hc (by
          rcases (hsupp c).1 h with h | h
          · simp [h]
          · simp [h])) (hπ.1 c)
        rw [this, zero_mul]), sum_insert he, add_comm]
      simp only [A, sub, Matrix.of_apply]
      rw [Finset.sum_coe_sort S (fun c => π c * Mp P ε c y)]
    linarith
  have hv : Matrix.vecMul (fun i : S => π i) A = fun y : S => -(π e * Mp P ε e y) :=
    funext fun y => by simp only [Matrix.vecMul, dotProduct]; exact hcol y
  have hadj := congrArg (fun v => Matrix.vecMul v A.adjugate) hv
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
    Matrix.vecMul_one] at hadj
  have hx' := congrFun hadj ⟨x, hx⟩
  simp only [Pi.smul_apply, smul_eq_mul] at hx'
  have hadjA : A.adjugate = (evalRingHom ε).mapMatrix (subP P S).adjugate := by
    rw [RingHom.map_adjugate, eval_subP]
  simp only [cand, hxe, ↓reduceIte, hx, ↓reduceDIte, eval_neg, eval_finsetSum, eval_mul]
  rw [mul_comm, hx', Matrix.vecMul, dotProduct, hadjA]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom, Mp, neg_mul,
    sum_neg_distrib, mul_neg, mul_sum, mul_assoc]

/-- The candidate lottery, normalised. -/
noncomputable def quot (P : α → α → ℝ[X]) (S : Finset α) (e : α) (ε : ℝ) (x : α) : ℝ :=
  (cand P S e x).eval ε / (∑ y, cand P S e y).eval ε

/-- With invertible margins among S, the maximal lottery with support S and e
    is the normalised candidate lottery. -/
lemma eq_quot {P : α → α → ℝ[X]} {ε : ℝ} (hM : Skew (Mp P ε)) {π : α → ℝ}
    (hπ : IsMaxL (Mp P ε) π) {S : Finset α} {e : α} (he : e ∉ S)
    (hsupp : ∀ x, 0 < π x ↔ x = e ∨ x ∈ S) (hdet : (sub (Mp P ε) S).det ≠ 0) :
    π = quot P S e ε ∧ (∑ y, cand P S e y).eval ε ≠ 0 := by
  have hc := mul_cand hM hπ he hsupp
  set d := (sub (Mp P ε) S).det
  have hpe : 0 < π e := (hsupp e).2 (Or.inl rfl)
  have hsum : d = π e * (∑ y, cand P S e y).eval ε := by
    rw [eval_finsetSum, mul_sum, ← sum_congr rfl fun x _ => hc x, ← sum_mul, hπ.2.1, one_mul]
  have hs : (∑ y, cand P S e y).eval ε ≠ 0 := fun h => hdet (by rw [hsum, h, mul_zero])
  refine ⟨funext fun x => ?_, hs⟩
  unfold quot
  rw [eq_div_iff hs]
  have := hc x
  rw [hsum] at this
  have h2 : π x * π e * (∑ y, cand P S e y).eval ε = π e * (cand P S e x).eval ε := by
    linarith
  have h3 : π e * (π x * (∑ y, cand P S e y).eval ε) = π e * (cand P S e x).eval ε := by
    linarith
  exact mul_left_cancel₀ hpe.ne' h3

/-- The candidate lottery for S and e is maximal at ε. -/
def Good (P : α → α → ℝ[X]) (w : Finset α × α) (ε : ℝ) : Prop :=
  (∑ y, cand P w.1 w.2 y).eval ε ≠ 0 ∧ IsMaxL (Mp P ε) (quot P w.1 w.2 ε)

/-- Whether a candidate lottery is maximal is decided for small ε: it is a
    finite set of conditions on the signs of polynomials. -/
lemma decided_good (P : α → α → ℝ[X]) (w : Finset α × α) : Decided (Good P w) := by
  set c := cand P w.1 w.2
  set s := ∑ y, c y
  have hiff : ∀ ε, Good P w ε ↔ s.eval ε ≠ 0 ∧ (∀ x, 0 ≤ (c x * s).eval ε) ∧
      ∀ b, 0 ≤ ((∑ a, c a * P a b) * s).eval ε := by
    intro ε
    simp only [Good, IsMaxL, quot, s, c, eval_mul, eval_finsetSum, Mp]
    set t := ∑ i, eval ε (cand P w.1 w.2 i)
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h0, fun x => mul_nonneg_iff.2 (div_nonneg_iff.1 (h1 x)), fun b => ?_⟩
      have := h3 b
      simp only [div_mul_eq_mul_div] at this
      rw [← sum_div] at this
      exact mul_nonneg_iff.2 (div_nonneg_iff.1 this)
    · rintro ⟨h0, h1, h3⟩
      refine ⟨h0, fun x => div_nonneg_iff.2 (mul_nonneg_iff.1 (h1 x)), ?_, fun b => ?_⟩
      · rw [← sum_div, div_self h0]
      · simp only [div_mul_eq_mul_div]
        rw [← sum_div]
        exact div_nonneg_iff.2 (mul_nonneg_iff.1 (h3 b))
  have hd : Decided fun ε => s.eval ε ≠ 0 ∧ (∀ x, 0 ≤ (c x * s).eval ε) ∧
      ∀ b, 0 ≤ ((∑ a, c a * P a b) * s).eval ε :=
    (decided_ne s).and ((decided_forall fun x => decided_nonneg _).and
      (decided_forall fun b => decided_nonneg _))
  rcases hd with h | h
  · exact Or.inl (h.mono fun ε h => (hiff ε).2 h)
  · exact Or.inr (h.mono fun ε h h' => h ((hiff ε).1 h'))

/-- Where the margins among every even set are invertible, every maximal
    lottery is a candidate lottery of its support. -/
lemma exists_good {P : α → α → ℝ[X]} {ε : ℝ} (hM : Skew (Mp P ε)) (hinv : EvenInv (Mp P ε))
    {π : α → ℝ} (hπ : IsMaxL (Mp P ε) π) : ∃ w, Good P w ε ∧ π = quot P w.1 w.2 ε := by
  set E := univ.filter fun x => 0 < π x
  have hout : ∀ x, x ∉ E → π x = 0 := fun x hx =>
    le_antisymm (not_lt.1 fun h => hx (by simp [E, h])) (hπ.1 x)
  have hvan : ∀ y ∈ E, ∑ x, π x * Mp P ε x y = 0 := fun y hy =>
    zero_of_pos hM hπ (mem_filter.1 hy).2
  obtain ⟨e, he⟩ : ∃ e, 0 < π e := by
    by_contra h
    push Not at h
    have : ∑ x, π x = 0 := sum_eq_zero fun x _ => le_antisymm (h x) (hπ.1 x)
    linarith [hπ.2.1]
  have heE : e ∈ E := by simp [E, he]
  rcases Nat.even_or_odd E.card with hE | hE
  · have := ker_zero (hinv E hE) hout hvan e
    linarith
  set S := E.erase e
  have hS : Even S.card := by
    rw [card_erase_of_mem heE]
    obtain ⟨k, hk⟩ := hE
    exact ⟨k, by omega⟩
  have hsupp : ∀ x, 0 < π x ↔ x = e ∨ x ∈ S := by
    intro x
    simp only [S, mem_erase, E, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_cases hx : x = e
      · exact Or.inl hx
      · exact Or.inr ⟨hx, h⟩
    · rintro (rfl | ⟨_, h⟩)
      · exact he
      · exact h
  obtain ⟨hq, hs⟩ := eq_quot hM hπ (notMem_erase e E) hsupp (hinv S hS)
  exact ⟨(S, e), ⟨hs, hq ▸ hπ⟩, hq⟩

/-- **The limit.** If the polynomial margins are skew-symmetric and their
    determinant among every even set is not the zero polynomial, then for
    small ε > 0 the margins at ε have one maximal lottery, and as ε tends to
    zero it tends to a lottery L, along every way of tending to zero. L is
    maximal for the margins at 0. -/
theorem exists_limitP [Nonempty α] {P : α → α → ℝ[X]} (hP : SkewP P) (hinv : EvenInvP P) :
    ∃ L, IsMaxL (Mp P 0) L ∧
      ∀ {β : Type} {F : Filter β} {ε : β → ℝ} {π : β → α → ℝ},
        Tendsto ε F (𝓝[>] 0) → (∀ᶠ b in F, IsMaxL (Mp P (ε b)) (π b)) →
          Tendsto π F (𝓝 L) := by
  have hev := eventually_evenInv hinv
  -- some candidate lottery is maximal for all small ε
  obtain ⟨w, hw⟩ : ∃ w, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Good P w ε := by
    by_contra hno
    push Not at hno
    have hnot : ∀ w, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ Good P w ε := fun w =>
      ((decided_good P w).resolve_left (not_eventually.2 (hno w)))
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, ¬ Good P w ε := eventually_all.2 hnot
    obtain ⟨ε, hε1, hε2⟩ := (h1.and hev).exists
    obtain ⟨π, hπ⟩ := exists_maxL (skew_Mp hP ε)
    obtain ⟨w, hw, _⟩ := exists_good (skew_Mp hP ε) hε2 hπ
    exact hε1 w hw
  -- each coordinate has a limit
  have hlim : ∀ x, ∃ l, Tendsto (fun ε => quot P w.1 w.2 ε x) (𝓝[>] 0) (𝓝 l) := by
    intro x
    refine tendsto_quot _ _ (B := 1) (hw.mono fun ε h => ?_)
    have h0 := h.2.1 x
    change |quot P w.1 w.2 ε x| ≤ 1
    have h1 : quot P w.1 w.2 ε x ≤ 1 := by
      rw [← h.2.2.1]
      exact single_le_sum (fun y _ => h.2.1 y) (mem_univ x)
    exact abs_le.2 ⟨by linarith, h1⟩
  choose L hL using hlim
  have hT : Tendsto (quot P w.1 w.2) (𝓝[>] 0) (𝓝 L) := tendsto_pi_nhds.2 hL
  refine ⟨L, ?_, fun {β F ε π} hε hπ => ?_⟩
  swap
  · refine (hT.comp hε).congr' ?_
    filter_upwards [hπ, hε.eventually hw, hε.eventually hev] with b h1 h2 h3
    exact unique_of_det (skew_Mp hP _) h3 h2.2 h1
  -- L is maximal at 0
  have hmax : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMaxL (Mp P ε) (quot P w.1 w.2 ε) := hw.mono fun _ h => h.2
  have hco : ∀ x, Tendsto (fun ε => quot P w.1 w.2 ε x) (𝓝[>] 0) (𝓝 (L x)) := hL
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨fun x => ge_of_tendsto (hco x) (hmax.mono fun _ h => h.1 x), ?_, fun b => ?_⟩
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun x _ => hco x) ?_
    exact tendsto_const_nhds.congr' (hmax.mono fun _ h => h.2.1.symm)
  · have : Tendsto (fun ε => ∑ a, quot P w.1 w.2 ε a * Mp P ε a b) (𝓝[>] 0)
        (𝓝 (∑ a, L a * Mp P 0 a b)) :=
      tendsto_finsetSum _ fun a _ =>
        (hco a).mul (((P a b).continuous.tendsto 0).comp hid)
    exact ge_of_tendsto this (hmax.mono fun _ h => h.2.2 b)

/-- The polynomial margins G + XR. -/
noncomputable def lin (G R : α → α → ℝ) : α → α → ℝ[X] := fun x y => C (G x y) + X * C (R x y)

omit [Fintype α] [DecidableEq α] in
lemma Mp_lin (G R : α → α → ℝ) (ε : ℝ) : Mp (lin G R) ε = M G R ε := by
  funext x y
  simp only [Mp, lin, M, eval_add, eval_mul, eval_C, eval_X]

omit [Fintype α] [DecidableEq α] in
lemma skewP_lin {G R : α → α → ℝ} (hG : Skew G) (hR : Skew R) : SkewP (lin G R) := by
  intro x y
  simp only [lin, hG x y, hR x y, map_neg]
  ring

omit [Fintype α] in
/-- The determinant of G + XR among an even set has the determinant of R
    among it as the coefficient of its highest possible power, so it is not
    zero. -/
lemma evenInvP_lin {G R : α → α → ℝ} (hR : EvenInv R) : EvenInvP (lin G R) := by
  intro S hS h0
  have h : subP (lin G R) S = (X : ℝ[X]) • (sub R S).map C + (sub G S).map C := by
    ext i j
    simp [subP, lin, sub, add_comm]
  have := coeff_det_X_add_C_card (sub R S) (sub G S)
  rw [← h, h0, coeff_zero] at this
  exact hR S hS this.symm

/-- **The limit for one added ballot.** If R is skew-symmetric and invertible
    among every even set, the maximal lottery of G + εR is unique for small
    ε > 0 and tends to a lottery that is maximal for G. -/
theorem exists_limit [Nonempty α] {G R : α → α → ℝ} (hG : Skew G) (hR : Skew R)
    (hinv : EvenInv R) : ∃ L, IsMaxL G L ∧
      ∀ {β : Type} {F : Filter β} {ε : β → ℝ} {π : β → α → ℝ},
        Tendsto ε F (𝓝[>] 0) → (∀ᶠ b in F, IsMaxL (M G R (ε b)) (π b)) →
          Tendsto π F (𝓝 L) := by
  obtain ⟨L, hL, hT⟩ := exists_limitP (skewP_lin hG hR) (evenInvP_lin (G := G) hinv)
  refine ⟨L, ?_, fun hε hπ => hT hε (by simpa only [Mp_lin] using hπ)⟩
  have : Mp (lin G R) 0 = G := by rw [Mp_lin]; funext x y; simp [M]
  rwa [this] at hL

end Margins

/-! ### Several added ballots -/

section Several

open ClonesMaximal MaximalLotteries

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If no entry has degree above d, the coefficient of the determinant at
    the highest possible power is the determinant of the coefficients at
    d. -/
lemma coeff_det_top {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ[X]) (d : ℕ)
    (h : ∀ i j, (Q i j).natDegree ≤ d) :
    Q.det.coeff (Fintype.card n * d) = (Q.map fun p => p.coeff d).det := by
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul,
    ← card_univ, coeff_prod_of_natDegree_le (n := d) (h := fun i _ => h _ _)]
  simp

/-- The margins G with ballots R i added at the weights X ^ e i and a last
    ballot T at the weight X ^ d. -/
noncomputable def several {ι : Type*} [Fintype ι] (G : α → α → ℝ) (R : ι → α → α → ℝ)
    (e : ι → ℕ) (T : α → α → ℝ) (d : ℕ) : α → α → ℝ[X] :=
  fun x y => C (G x y) + ∑ i, C (R i x y) * X ^ e i + C (T x y) * X ^ d

omit [Fintype α] [DecidableEq α] in
lemma coeff_several {ι : Type*} [Fintype ι] (G : α → α → ℝ) (R : ι → α → α → ℝ) (e : ι → ℕ)
    (T : α → α → ℝ) (d : ℕ) (x y : α) (N : ℕ) :
    (several G R e T d x y).coeff N =
      (if N = 0 then G x y else 0) + (∑ i, if N = e i then R i x y else 0) +
        if N = d then T x y else 0 := by
  simp [several, coeff_C]

/-- **The limit for several added ballots** (the first statement of
    Proposition 16, for fixed exponents). Let the ballots R i be added with
    the weights ε ^ e i, all positive powers, and last a ballot T that is
    invertible among every even set, such as a strict ranking, with the
    weight ε ^ d, a higher power than all others. Then for small ε > 0 the
    enlarged margins have one maximal lottery, and as ε tends to zero it
    tends to a lottery that is maximal for G. -/
theorem exists_limit_several [Nonempty α] {ι : Type*} [Fintype ι] {G : α → α → ℝ}
    {R : ι → α → α → ℝ} {e : ι → ℕ} {T : α → α → ℝ} {d : ℕ} (hG : Skew G)
    (hR : ∀ i, Skew (R i)) (hT : Skew T) (hinv : EvenInv T) (he : ∀ i, 0 < e i)
    (hd : ∀ i, e i < d) (hd0 : 0 < d) :
    ∃ L, IsMaxL G L ∧
      ∀ {β : Type} {F : Filter β} {ε : β → ℝ} {π : β → α → ℝ},
        Tendsto ε F (𝓝[>] 0) → (∀ᶠ b in F, IsMaxL (Mp (several G R e T d) (ε b)) (π b)) →
          Tendsto π F (𝓝 L) := by
  have hskew : SkewP (several G R e T d) := by
    intro x y
    simp only [several, hG x y, hR _ x y, hT x y, map_neg, neg_mul, sum_neg_distrib]
    ring
  have hdeg : ∀ x y, (several G R e T d x y).natDegree ≤ d := by
    intro x y
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    have hN' : d < N := by exact_mod_cast hN
    rw [coeff_several]
    have h1 : N ≠ 0 := by omega
    have h2 : ∀ i, N ≠ e i := fun i => by have := hd i; omega
    simp [h1, h2, hN'.ne']
  have htop : ∀ x y, (several G R e T d x y).coeff d = T x y := by
    intro x y
    rw [coeff_several]
    have h2 : ∀ i, d ≠ e i := fun i => (hd i).ne'
    simp [hd0.ne', h2]
  have hinvP : EvenInvP (several G R e T d) := by
    intro S hS h0
    have := coeff_det_top (subP (several G R e T d) S) d fun i j => hdeg i j
    rw [h0, coeff_zero] at this
    refine hinv S hS ?_
    rw [this]
    congr 1
    ext i j
    simp [subP, sub, htop]
  obtain ⟨L, hL, hT'⟩ := exists_limitP hskew hinvP
  refine ⟨L, ?_, hT'⟩
  have : Mp (several G R e T d) 0 = G := by
    funext x y
    simp [Mp, several, eval_finsetSum, (he _).ne', hd0.ne']
  rwa [this] at hL

end Several

/-! ### The voter votes again -/

section Rule

open ClonesMaximal MaximalLotteries

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A maximal lottery of G + εR, chosen. -/
noncomputable def path (G R : α → α → ℝ) (ε : ℝ) : α → ℝ := by
  classical
  exact if h : ∃ π, IsMaxL (M G R ε) π then Classical.choose h else 0

omit [DecidableEq α] in
lemma path_spec [Nonempty α] {G R : α → α → ℝ} (hG : Skew G) (hR : Skew R) (ε : ℝ) :
    IsMaxL (M G R ε) (path G R ε) := by
  have h := exists_maxL (skew_M hG hR ε)
  simp only [path, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- **The voter votes again**: the limit of the maximal lottery of G + εR
    as ε tends to zero from above. -/
noncomputable def again (G R : α → α → ℝ) : α → ℝ := limUnder (𝓝[>] (0 : ℝ)) (path G R)

/-- The limit exists, is maximal for G, and every choice of maximal lotteries
    of G + εR tends to it. -/
theorem again_spec [Nonempty α] {G R : α → α → ℝ} (hG : Skew G) (hR : Skew R)
    (hinv : EvenInv R) : IsMaxL G (again G R) ∧
      ∀ {β : Type} {F : Filter β} {ε : β → ℝ} {π : β → α → ℝ},
        Tendsto ε F (𝓝[>] 0) → (∀ᶠ b in F, IsMaxL (M G R (ε b)) (π b)) →
          Tendsto π F (𝓝 (again G R)) := by
  obtain ⟨L, hL, hT⟩ := exists_limit hG hR hinv
  have h : Tendsto (path G R) (𝓝[>] 0) (𝓝 L) :=
    hT tendsto_id (Eventually.of_forall fun ε => path_spec hG hR ε)
  have hE : again G R = L := tendsto_nhds_unique (tendsto_nhds_limUnder ⟨L, h⟩) h
  rw [hE]
  exact ⟨hL, hT⟩

/-- Where G has one maximal lottery, the limit is that lottery. -/
theorem again_unique [Nonempty α] {G R : α → α → ℝ} (hG : Skew G) (hR : Skew R)
    (hinv : EvenInv R) {π : α → ℝ} (hu : ∀ σ, IsMaxL G σ ↔ σ = π) : again G R = π :=
  (hu _).1 (again_spec hG hR hinv).1

/-- The margins of one ballot, given by ranks (smaller is higher). -/
def ballotR (r : α → ℕ) (x y : α) : ℝ := (Schulze.ballot r x y : ℝ)

omit [Fintype α] [DecidableEq α] in
lemma skew_ballotR (r : α → ℕ) : Skew (ballotR r) := by
  intro x y
  unfold ballotR Schulze.ballot
  split_ifs <;> first | omega | norm_num

omit [Fintype α] in
/-- The margins of a strict ranking are invertible among every even set
    (`MaximalLotteries.det_ballot`). -/
lemma evenInv_ballotR {r : α → ℕ} (hr : Function.Injective r) : EvenInv (ballotR r) := by
  intro S hS
  have h : sub (ballotR r) S =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j : S => Schulze.ballot r i j) := by
    ext i j; simp [sub, ballotR]
  rw [h, ← RingHom.map_det, det_ballot hr hS]
  simp

omit [DecidableEq α] in
lemma isMaxL_smul {G : α → α → ℝ} {c : ℝ} (hc : 0 < c) {π : α → ℝ} :
    IsMaxL (fun x y => c * G x y) π ↔ IsMaxL G π := by
  unfold IsMaxL
  have : ∀ b, ∑ a, π a * (c * G a b) = c * ∑ a, π a * G a b := fun b => by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  simp only [this]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun b => ⟨fun h => nonneg_of_mul_nonneg_right (by linarith) hc,
      fun h => mul_nonneg hc.le h⟩

/-- **Proposition 15 (b).** For margins G and a strict ranking r, the
    maximal lottery of k copies of the profile together with the ballot r,
    with margins kG + R, is unique for large k (`again_spec`), and as k grows
    it tends to a lottery that is maximal for G. -/
theorem prop15b [Nonempty α] {G : α → α → ℝ} (hG : Skew G) {r : α → ℕ}
    (hr : Function.Injective r) {π : ℕ → α → ℝ}
    (hπ : ∀ᶠ k : ℕ in atTop, IsMaxL (fun x y => (k : ℝ) * G x y + ballotR r x y) (π k)) :
    Tendsto π atTop (𝓝 (again G (ballotR r))) ∧ IsMaxL G (again G (ballotR r)) := by
  have hs := again_spec hG (skew_ballotR r) (evenInv_ballotR hr)
  refine ⟨hs.2 (ε := fun k : ℕ => (k : ℝ)⁻¹)
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop) ?_, hs.1⟩
  filter_upwards [hπ, eventually_gt_atTop (0 : ℕ)] with k h hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← isMaxL_smul hk']
  convert h using 2 with x y
  simp only [M]
  field_simp

/-- The maximal lotteries with ties broken by a random voter who votes again:
    the average over the voters ι of the limits for their ballots. -/
noncomputable def rule {ι : Type*} [Fintype ι] (G : α → α → ℝ) (r : ι → α → ℕ) : α → ℝ :=
  fun a => ∑ v, again G (ballotR (r v)) a / Fintype.card ι

omit [DecidableEq α] in
/-- An average of maximal lotteries is maximal. -/
lemma isMaxL_avg {ι : Type*} [Fintype ι] [Nonempty ι] {G : α → α → ℝ} {f : ι → α → ℝ}
    (hf : ∀ v, IsMaxL G (f v)) : IsMaxL G fun a => ∑ v, f v a / Fintype.card ι := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun a => sum_nonneg fun v _ => div_nonneg ((hf v).1 a) hc.le, ?_, fun b => ?_⟩
  · rw [sum_comm]
    simp only [← sum_div, (hf _).2.1, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self hc.ne'
  · simp only [sum_mul, div_mul_eq_mul_div, ← sum_div]
    rw [sum_comm]
    exact div_nonneg (sum_nonneg fun v _ => (hf v).2.2 b) hc.le

/-- The rule gives a maximal lottery. -/
theorem rule_max {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty α] {G : α → α → ℝ}
    (hG : Skew G) {r : ι → α → ℕ} (hr : ∀ v, Function.Injective (r v)) : IsMaxL G (rule G r) :=
  isMaxL_avg fun v => (again_spec hG (skew_ballotR _) (evenInv_ballotR (hr v))).1

/-- Where the maximal lottery is unique, the rule gives it. -/
theorem rule_unique {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty α] {G : α → α → ℝ}
    (hG : Skew G) {r : ι → α → ℕ} (hr : ∀ v, Function.Injective (r v)) {π : α → ℝ}
    (hu : ∀ σ, IsMaxL G σ ↔ σ = π) : rule G r = π :=
  (hu _).1 (rule_max hG hr)

/-- At a full tie the voter who votes again gets the first candidate. -/
theorem again_full_tie [Nonempty α] {r : α → ℕ} (hr : Function.Injective r) {t : α}
    (ht : ∀ b, r t ≤ r b) :
    again (fun _ _ => 0) (ballotR r) = fun a => if a = t then 1 else 0 := by
  have hs := again_spec (G := fun _ _ => (0 : ℝ)) (fun _ _ => by simp) (skew_ballotR r)
    (evenInv_ballotR hr)
  refine tendsto_nhds_unique (hs.2 (π := fun _ => fun a => if a = t then 1 else 0) tendsto_id
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)) tendsto_const_nhds
  refine ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp, fun b => ?_⟩
  simp only [M, zero_add, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  refine mul_nonneg hε.le ?_
  have := ht b
  unfold ballotR Schulze.ballot
  split_ifs <;> first | omega | norm_num

/-- **Proposition 15 (c)** for the third rule: at a full tie each candidate
    gets the share of the voters who rank it first, which is random
    ballot. -/
theorem rule_full_tie [Nonempty α] {ι : Type*} [Fintype ι] {r : ι → α → ℕ}
    (hr : ∀ v, Function.Injective (r v)) {t : ι → α} (ht : ∀ v b, r v (t v) ≤ r v b) (a : α) :
    rule (fun _ _ => 0) r a = ((univ.filter fun v => t v = a).card : ℝ) / Fintype.card ι := by
  simp only [rule, again_full_tie (hr _) (ht _), ← sum_div]
  congr 1
  rw [sum_boole]
  simp [eq_comm]

end Rule

/-! ### Clones -/

section Clones

open ClonesMaximal MaximalLotteries

variable {O X : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X]

omit [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X] in
/-- A ballot with the clones together, in the place of x, has the margins of
    the ballot with x against every outsider. -/
lemma cloneMargins_ballot {r : Option O → ℕ} {r' : O ⊕ X → ℕ} (hc : CloneRanks r r') :
    CloneMargins (ballotR r) (ballotR r') (ballotR fun k => r' (.inr k)) where
  out_out u v := by
    unfold ballotR Schulze.ballot
    simp only [hc.out_out u v, hc.out_out v u]
  out_cl u k := by
    unfold ballotR Schulze.ballot
    simp only [hc.out_cl u k, hc.cl_out k u]
  cl_out k u := by
    unfold ballotR Schulze.ballot
    simp only [hc.out_cl u k, hc.cl_out k u]
  cl_cl k l := rfl

omit [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X] in
lemma cloneMargins_M {G R : Option O → Option O → ℝ} {G' R' : O ⊕ X → O ⊕ X → ℝ}
    {H HR : X → X → ℝ} (hc : CloneMargins G G' H) (hcR : CloneMargins R R' HR) (ε : ℝ) :
    CloneMargins (M G R ε) (M G' R' ε) (M H HR ε) where
  out_out u v := by simp only [M, hc.out_out, hcR.out_out]
  out_cl u k := by simp only [M, hc.out_cl, hcR.out_cl]
  cl_out k u := by simp only [M, hc.cl_out, hcR.cl_out]
  cl_cl k l := by simp only [M, hc.cl_cl, hcR.cl_cl]

omit [Fintype O] [DecidableEq O] [DecidableEq X] in
lemma tendsto_merge {β : Type} {F : Filter β} {π : β → O ⊕ X → ℝ} {L : O ⊕ X → ℝ}
    (h : Tendsto π F (𝓝 L)) : Tendsto (fun b => merge (π b)) F (𝓝 (merge L)) := by
  refine tendsto_pi_nhds.2 fun a => ?_
  cases a with
  | none => exact tendsto_finsetSum _ fun k _ => (continuous_apply (Sum.inr k)).tendsto _ |>.comp h
  | some u => exact ((continuous_apply (Sum.inl u)).tendsto _).comp h

/-- **Condition 1′ for the voter who votes again.** With x replaced by a
    nonempty set of clones X, and a strict ballot that keeps the clones
    together in the place of x, the limit for p′ merges to the limit for
    p. -/
theorem again_clones [Nonempty X] {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ}
    {H : X → X → ℝ} (hG : Skew G) (hG' : Skew G') (hH : Skew H) (hc : CloneMargins G G' H)
    {r : Option O → ℕ} {r' : O ⊕ X → ℕ} (hr : Function.Injective r)
    (hr' : Function.Injective r') (hcr : CloneRanks r r') :
    merge (again G' (ballotR r')) = again G (ballotR r) := by
  have hs' := again_spec hG' (skew_ballotR r') (evenInv_ballotR hr')
  have hs := again_spec hG (skew_ballotR r) (evenInv_ballotR hr)
  have hT' : Tendsto (path G' (ballotR r')) (𝓝[>] 0) (𝓝 (again G' (ballotR r'))) :=
    hs'.2 tendsto_id (Eventually.of_forall fun ε => path_spec hG' (skew_ballotR r') ε)
  have hT : Tendsto (fun ε => merge (path G' (ballotR r') ε)) (𝓝[>] 0)
      (𝓝 (again G (ballotR r))) := by
    refine hs.2 tendsto_id (Eventually.of_forall fun ε => ?_)
    have hp := path_spec hG' (skew_ballotR r') ε
    have hcM := cloneMargins_M hc (cloneMargins_ballot hcr) ε
    exact ((lemma_clones (skew_M hG (skew_ballotR r) ε) (skew_M hH (skew_ballotR _) ε) hcM
      hp.1).1 hp).1
  exact tendsto_nhds_unique (tendsto_merge hT') hT

/-- **Condition 1′ for the rule**: maximal lotteries with ties broken by a
    random voter who votes again are independent of clones. -/
theorem rule_clones [Nonempty X] {ι : Type*} [Fintype ι] {G : Option O → Option O → ℝ}
    {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ} (hG : Skew G) (hG' : Skew G') (hH : Skew H)
    (hc : CloneMargins G G' H) {r : ι → Option O → ℕ} {r' : ι → O ⊕ X → ℕ}
    (hr : ∀ v, Function.Injective (r v)) (hr' : ∀ v, Function.Injective (r' v))
    (hcr : ∀ v, CloneRanks (r v) (r' v)) : merge (rule G' r') = rule G r := by
  unfold rule
  rw [merge_sum]
  funext b
  refine sum_congr rfl fun v _ => ?_
  rw [again_clones hG hG' hH hc (hr v) (hr' v) (hcr v)]

end Clones

/-! ### Proposition 17 for strict rankings -/

section Prop17

open ClonesMaximal MaximalLotteries

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The margins of a profile in which the voter v has the weight w v. -/
def marg (w : ι → ℝ) (r : ι → α → ℕ) (x y : α) : ℝ := ∑ v, w v * ballotR (r v) x y

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
lemma skew_marg (w : ι → ℝ) (r : ι → α → ℕ) : Skew (marg w r) := by
  intro x y
  simp only [marg, skew_ballotR _ x y, mul_neg, sum_neg_distrib]

/-- The weight of the voter v raised by ε. -/
def bump (w : ι → ℝ) (v : ι) (ε : ℝ) : ι → ℝ := w + Pi.single v ε

omit [Fintype α] [DecidableEq α] in
lemma marg_bump (w : ι → ℝ) (r : ι → α → ℕ) (v : ι) (ε : ℝ) :
    marg (bump w v ε) r = M (marg w r) (ballotR (r v)) ε := by
  funext x y
  simp only [marg, bump, M, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **The voter votes again, on a weighted profile**: every voter's limit,
    averaged with the voters' weights. -/
noncomputable def ruleW (w : ι → ℝ) (r : ι → α → ℕ) : α → ℝ :=
  fun a => ∑ v, w v * again (marg w r) (ballotR (r v)) a / ∑ v, w v

omit [DecidableEq α] [DecidableEq ι] in
/-- An average of maximal lotteries with positive weights is maximal. -/
lemma isMaxL_wavg {G : α → α → ℝ} {w : ι → ℝ} (hw : ∀ v, 0 < w v) [Nonempty ι]
    {f : ι → α → ℝ} (hf : ∀ v, IsMaxL G (f v)) :
    IsMaxL G fun a => ∑ v, w v * f v a / ∑ v, w v := by
  have hc : 0 < ∑ v, w v := sum_pos (fun v _ => hw v) univ_nonempty
  refine ⟨fun a => ?_, ?_, fun b => ?_⟩
  · exact sum_nonneg fun v _ => div_nonneg (mul_nonneg (hw v).le ((hf v).1 a)) hc.le
  · have : ∑ a, ∑ v, w v * f v a = ∑ v, w v := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [← mul_sum, (hf v).2.1, mul_one]
    simp only [← sum_div, this]
    exact div_self hc.ne'
  · have : ∑ a, ∑ v, w v * f v a * G a b = ∑ v, w v * ∑ a, f v a * G a b := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    simp only [div_mul_eq_mul_div, sum_mul, ← sum_div, this]
    exact div_nonneg (sum_nonneg fun v _ => mul_nonneg (hw v).le ((hf v).2.2 b)) hc.le

omit [DecidableEq ι] in
/-- The rule on a weighted profile of strict rankings gives a maximal
    lottery. -/
theorem ruleW_max [Nonempty α] [Nonempty ι] {w : ι → ℝ} (hw : ∀ v, 0 < w v) {r : ι → α → ℕ}
    (hr : ∀ v, Function.Injective (r v)) : IsMaxL (marg w r) (ruleW w r) :=
  isMaxL_wavg hw fun v => (again_spec (skew_marg w r) (skew_ballotR _) (evenInv_ballotR (hr v))).1

/-- With the weight of v raised a little, the maximal lottery is unique and is
    the chosen maximal lottery of G + εR. -/
lemma eventually_unique_bump [Nonempty α] (w : ι → ℝ) {r : ι → α → ℕ}
    (hr : ∀ v, Function.Injective (r v)) (v : ι) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ, IsMaxL (marg (bump w v ε) r) σ ↔
      σ = path (marg w r) (ballotR (r v)) ε := by
  have hev := eventually_evenInv (evenInvP_lin (G := marg w r) (evenInv_ballotR (hr v)))
  filter_upwards [hev] with ε h
  rw [Mp_lin] at h
  intro σ
  rw [marg_bump]
  have hp := path_spec (skew_marg w r) (skew_ballotR (r v)) ε
  exact ⟨fun hσ => unique_of_det (skew_M (skew_marg w r) (skew_ballotR _) ε) h hσ hp,
    fun h' => h' ▸ hp⟩

omit [Fintype ι] in
lemma pos_bump {w : ι → ℝ} (hw : ∀ v, 0 < w v) (v : ι) {ε : ℝ} (hε : 0 < ε) (u : ι) :
    0 < bump w v ε u := by
  simp only [bump, Pi.add_apply, Pi.single_apply]
  split_ifs
  · linarith [hw u]
  · simpa using hw u

/-- **Proposition 17 (a)** for strict rankings. The lottery at a profile is
    the average, with the voters' weights, of what the rule gives when that
    voter's weight is raised a little and brought back: as ε tends to zero
    from above, the lottery with the weight of v raised by ε tends to the
    limit of v, and the lottery at w is their weighted average. -/
theorem prop17a [Nonempty α] [Nonempty ι] {w : ι → ℝ} (hw : ∀ v, 0 < w v) {r : ι → α → ℕ}
    (hr : ∀ v, Function.Injective (r v)) :
    (∀ v, Tendsto (fun ε => ruleW (bump w v ε) r) (𝓝[>] 0)
      (𝓝 (again (marg w r) (ballotR (r v))))) ∧
    ruleW w r = fun a => ∑ v, w v / (∑ u, w u) * again (marg w r) (ballotR (r v)) a := by
  refine ⟨fun v => ?_, funext fun a => sum_congr rfl fun v _ => by ring⟩
  refine (again_spec (skew_marg w r) (skew_ballotR _) (evenInv_ballotR (hr v))).2 tendsto_id ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [id, ← marg_bump]
  exact ruleW_max (pos_bump hw v hε) hr

/-- **Proposition 17 (b)** for strict rankings. A rule that gives the maximal
    lottery wherever it is unique and satisfies the equation of (a) is the
    rule of the voter who votes again, at every weighted profile of strict
    rankings. -/
theorem prop17b [Nonempty α] {r : ι → α → ℕ} (hr : ∀ v, Function.Injective (r v))
    (L' : (ι → ℝ) → α → ℝ)
    (hU : ∀ w : ι → ℝ, (∀ v, 0 < w v) → ∀ π, (∀ σ, IsMaxL (marg w r) σ ↔ σ = π) → L' w = π)
    (hE : ∀ w : ι → ℝ, (∀ v, 0 < w v) → ∃ l : ι → α → ℝ,
      (∀ v, Tendsto (fun ε => L' (bump w v ε)) (𝓝[>] 0) (𝓝 (l v))) ∧
        L' w = fun a => ∑ v, w v / (∑ u, w u) * l v a)
    {w : ι → ℝ} (hw : ∀ v, 0 < w v) : L' w = ruleW w r := by
  obtain ⟨l, hl, hL⟩ := hE w hw
  have hlv : ∀ v, l v = again (marg w r) (ballotR (r v)) := by
    intro v
    have hT := (again_spec (skew_marg w r) (skew_ballotR _) (evenInv_ballotR (hr v))).2
      tendsto_id (Eventually.of_forall fun ε => path_spec (skew_marg w r) (skew_ballotR (r v)) ε)
    refine tendsto_nhds_unique (hl v) (hT.congr' ?_)
    filter_upwards [eventually_unique_bump w hr v, self_mem_nhdsWithin] with ε h (hε : 0 < ε)
    exact (hU _ (pos_bump hw v hε) _ h).symm
  rw [hL]
  funext a
  simp only [ruleW, hlv]
  exact sum_congr rfl fun v _ => by ring

end Prop17

end VoteAgain
