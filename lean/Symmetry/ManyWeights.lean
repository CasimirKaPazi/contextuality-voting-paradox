/-
  Several weights that tend to zero, each infinitely faster than the one before,
  for Proposition 16 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9).

  Setting. The weights of k ballots are a function on `Fin k`, the ballot added
  last at 0. `Fl k` is the filter of nested weights: something holds for nested
  weights if it holds for all small first weights, then for all second weights
  small enough depending on the first, and so on.

  * `sign_dec`: a nonzero polynomial in the weights has a fixed sign along nested
    weights.
  * `Follow D F`: the filter F gives the polynomials of total degree up to D the
    signs of nested weights.
  * `curve`, `curve_lead`, `follow_curve`: the weights ε, ε^N, ε^(N²), … of the
    note do so for every N > D. The lowest term in the last weight, in the one
    before, and so on decides, as in the note.
  * `exists_limitM`: for margins that are polynomials in the weights, with a
    nonzero determinant among every even set, the maximal lotteries tend to one
    lottery along nested weights and along every filter that follows them up to
    some degree D. The proof is that of `VoteAgain.exists_limitP`, with Cramer's
    rule taken from there (`eval_cand`, `exists_quot`), and the limit found from
    the comparisons with constants, which are signs of polynomials
    (`limit_of_decided`).

  The degree D is not made explicit. The note's bound on N, half the number of
  candidates, belongs to Pfaffians and is not checked.
-/

module

public import Mathlib
public import Symmetry.VoteAgain

@[expose] public section

open Finset Filter Topology MvPolynomial

namespace ManyWeights

/-! ### Weights, each infinitely small against the one before -/

/-- The weights of k ballots, the last added first in the list: every weight is
    small enough, depending on those of the ballots added before. -/
noncomputable def Fl : (k : ℕ) → Filter (Fin k → ℝ)
  | 0 => pure Fin.elim0
  | k + 1 => (Fl k).bind fun ε => (𝓝[>] (0 : ℝ)).map fun t => (Fin.cons t ε : Fin (k + 1) → ℝ)

lemma ev_succ {k : ℕ} {p : (Fin (k + 1) → ℝ) → Prop} :
    (∀ᶠ ε in Fl (k + 1), p ε) ↔ ∀ᶠ ε in Fl k, ∀ᶠ t in 𝓝[>] (0 : ℝ), p (Fin.cons t ε) := by
  rw [Fl, Filter.eventually_bind]
  simp only [Filter.eventually_map]

instance neBot : ∀ k, (Fl k).NeBot
  | 0 => by rw [Fl]; infer_instance
  | k + 1 => by
    have := neBot k
    refine ⟨fun h => ?_⟩
    have h1 : ∀ᶠ ε in Fl (k + 1), False := by rw [h]; exact eventually_bot
    rw [ev_succ] at h1
    obtain ⟨ε, hε⟩ := h1.exists
    exact hε.exists.choose_spec

/-- A nonzero polynomial over a commutative ring as a power of X times one with a
    nonzero constant coefficient. -/
lemma split {A : Type*} [CommRing A] {q : Polynomial A} (hq : q ≠ 0) :
    ∃ (n : ℕ) (q' : Polynomial A), q = Polynomial.X ^ n * q' ∧
      q'.coeff 0 = q.coeff n ∧ q'.coeff 0 ≠ 0 ∧ n ≤ q.natDegree := by
  obtain ⟨q', h⟩ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := q) hd
  have h1 : q.coeff q.natTrailingDegree = q'.coeff 0 := by
    have := congrArg (fun p : Polynomial A => p.coeff q.natTrailingDegree) h
    simp only [Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at this
    exact this
  refine ⟨_, q', h, h1.symm, ?_, Polynomial.natTrailingDegree_le_natDegree _⟩
  rw [← h1]
  exact Polynomial.trailingCoeff_ne_zero.2 hq

/-- The value of a polynomial that is a power of the last weight times another. -/
lemma eval_split {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ} {n : ℕ}
    {q' : Polynomial (MvPolynomial (Fin k) ℝ)} (e : finSuccEquiv ℝ k p = Polynomial.X ^ n * q')
    (ε : Fin k → ℝ) (t : ℝ) : eval (Fin.cons t ε : Fin (k + 1) → ℝ) p =
      t ^ n * (q'.map (eval ε)).eval t := by
  rw [eval_eq_eval_mv_eval', e, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X]

/-- **A polynomial in the weights has a fixed sign.** -/
theorem sign_dec : ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ), p ≠ 0 →
    (∀ᶠ ε in Fl k, 0 < eval ε p) ∨ ∀ᶠ ε in Fl k, eval ε p < 0
  | 0, p, hp => by
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_isEmpty p⟩
    have hc : c ≠ 0 := fun h => hp (by rw [h, C_0])
    simp only [eval_C]
    rcases lt_or_gt_of_ne hc with h | h
    · exact Or.inr (Eventually.of_forall fun _ => h)
    · exact Or.inl (Eventually.of_forall fun _ => h)
  | k + 1, p, hp => by
    have hq : finSuccEquiv ℝ k p ≠ 0 := fun h => hp ((map_eq_zero_iff _
      (finSuccEquiv ℝ k).injective).1 h)
    obtain ⟨n, q', e, -, h0, -⟩ := split hq
    have hev := eval_split e
    have hlim : ∀ ε : Fin k → ℝ, Tendsto (fun t => (q'.map (eval ε)).eval t) (𝓝[>] 0)
        (𝓝 (eval ε (q'.coeff 0))) := by
      intro ε
      have h1 := ((q'.map (eval ε)).continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
    rcases sign_dec k _ h0 with h | h
    · left
      rw [ev_succ]
      filter_upwards [h] with ε hε
      filter_upwards [(hlim ε).eventually (lt_mem_nhds hε), self_mem_nhdsWithin] with t h1 h2
      rw [hev]
      exact mul_pos (pow_pos h2 _) h1
    · right
      rw [ev_succ]
      filter_upwards [h] with ε hε
      filter_upwards [(hlim ε).eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with t h1 h2
      rw [hev]
      exact mul_neg_of_pos_of_neg (pow_pos h2 _) h1

/-- A filter of weights gives the polynomials up to degree D the same signs. -/
def Follow {k : ℕ} (D : ℕ) (F : Filter (Fin k → ℝ)) : Prop :=
  ∀ p : MvPolynomial (Fin k) ℝ, p.totalDegree ≤ D →
    (∀ᶠ ε in Fl k, 0 < eval ε p) → ∀ᶠ ε in F, 0 < eval ε p

lemma follow_self {k : ℕ} (D : ℕ) : Follow D (Fl k) := fun _ _ h => h

lemma Follow.neg {k D : ℕ} {F : Filter (Fin k → ℝ)} (hF : Follow D F)
    {p : MvPolynomial (Fin k) ℝ} (hp : p.totalDegree ≤ D) (h : ∀ᶠ ε in Fl k, eval ε p < 0) :
    ∀ᶠ ε in F, eval ε p < 0 := by
  have := hF (-p) (by rwa [totalDegree_neg]) (h.mono fun ε h => by rw [map_neg]; linarith)
  exact this.mono fun ε h => by rw [map_neg] at h; linarith

lemma Follow.nonneg {k D : ℕ} {F : Filter (Fin k → ℝ)} (hF : Follow D F)
    {p : MvPolynomial (Fin k) ℝ} (hp : p.totalDegree ≤ D) (h : ∀ᶠ ε in Fl k, 0 ≤ eval ε p) :
    ∀ᶠ ε in F, 0 ≤ eval ε p := by
  by_cases h0 : p = 0
  · exact Eventually.of_forall fun ε => by rw [h0, map_zero]
  rcases sign_dec k p h0 with h1 | h1
  · exact (hF p hp h1).mono fun _ h => h.le
  · obtain ⟨ε, h2, h3⟩ := (h.and h1).exists
    exact absurd h2 (not_le.2 h3)

lemma Follow.ne {k D : ℕ} {F : Filter (Fin k → ℝ)} (hF : Follow D F)
    {p : MvPolynomial (Fin k) ℝ} (hp : p.totalDegree ≤ D) (h0 : p ≠ 0) :
    ∀ᶠ ε in F, eval ε p ≠ 0 := by
  rcases sign_dec k p h0 with h1 | h1
  · exact (hF p hp h1).mono fun _ h => h.ne'
  · exact (hF.neg hp h1).mono fun _ h => h.ne

lemma Follow.mono {k D D' : ℕ} {F : Filter (Fin k → ℝ)} (hF : Follow D F) (h : D' ≤ D) :
    Follow D' F := fun p hp => hF p (hp.trans h)

/-! ### The curve of the note -/

/-- The weights ε, ε^N, ε^(N²), …, the last added first. -/
def curve (N : ℕ) : (k : ℕ) → ℝ → Fin k → ℝ
  | 0, _ => Fin.elim0
  | k + 1, ε => Fin.cons (ε ^ N ^ k) (curve N k ε)

lemma curve_cont (N : ℕ) : ∀ k, Continuous (curve N k)
  | 0 => continuous_const
  | k + 1 => by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [curve, Fin.cons_zero]; fun_prop
    · simp only [curve, Fin.cons_succ]
      exact (continuous_apply j).comp (curve_cont N k)

/-- Along the curve a polynomial with all degrees below N is of a fixed order,
    with the sign it has for nested weights. -/
lemma curve_lead {N : ℕ} : ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ), p ≠ 0 →
    (∀ i, p.degreeOf i < N) → ∃ m < N ^ k, ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun ε => eval (curve N k ε) p / ε ^ m) (𝓝[>] 0) (𝓝 c) ∧
      (0 < c → ∀ᶠ ε in Fl k, 0 < eval ε p) ∧ (c < 0 → ∀ᶠ ε in Fl k, eval ε p < 0)
  | 0, p, hp, _ => by
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_isEmpty p⟩
    have hc : c ≠ 0 := fun h => hp (by rw [h, C_0])
    refine ⟨0, by simp, c, hc, by simp, fun h => Eventually.of_forall fun _ => by simpa,
      fun h => Eventually.of_forall fun _ => by simpa⟩
  | k + 1, p, hp, hN => by
    have hq : finSuccEquiv ℝ k p ≠ 0 := fun h => hp ((map_eq_zero_iff _
      (finSuccEquiv ℝ k).injective).1 h)
    obtain ⟨j, q', e, hc0, h0, hj⟩ := split hq
    have hdeg : ∀ i, (q'.coeff 0).degreeOf i < N := fun i => by
      rw [hc0]
      exact (degreeOf_coeff_finSuccEquiv p i _).trans_lt (hN i.succ)
    have hjN : j < N := by
      refine lt_of_le_of_lt ?_ (hN 0)
      rwa [← natDegree_finSuccEquiv]
    obtain ⟨m, hm, c, hc, hlim, hpos, hneg⟩ := curve_lead k (q'.coeff 0) h0 hdeg
    have hev := eval_split e
    -- the sign for nested weights, from that of the lowest coefficient
    have hl : ∀ ε : Fin k → ℝ, Tendsto (fun t => (q'.map (eval ε)).eval t) (𝓝[>] 0)
        (𝓝 (eval ε (q'.coeff 0))) := by
      intro ε
      have h1 := ((q'.map (eval ε)).continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
    refine ⟨N ^ k * j + m, ?_, c, hc, ?_, fun h => ?_, fun h => ?_⟩
    · calc N ^ k * j + m < N ^ k * j + N ^ k := by omega
        _ = N ^ k * (j + 1) := by ring
        _ ≤ N ^ k * N := Nat.mul_le_mul_left _ hjN
        _ = N ^ (k + 1) := (pow_succ N k).symm
    · -- q' = its constant coefficient + X * r
      have hr : ∀ ε t, (q'.map (eval ε)).eval t =
          eval ε (q'.coeff 0) + t * (q'.divX.map (eval ε)).eval t := by
        intro ε t
        conv_lhs => rw [← Polynomial.divX_mul_X_add q']
        simp [Polynomial.eval_add]; ring
      have hbd : Continuous fun ε : ℝ => (q'.divX.map (eval (curve N k ε))).eval (ε ^ N ^ k) := by
        simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
        refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ (by fun_prop)
        exact (MvPolynomial.continuous_eval _).comp (curve_cont N k)
      have hz : Tendsto (fun ε : ℝ => ε ^ (N ^ k - m) *
          (q'.divX.map (eval (curve N k ε))).eval (ε ^ N ^ k)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Continuous fun ε : ℝ => ε ^ (N ^ k - m) *
            (q'.divX.map (eval (curve N k ε))).eval (ε ^ N ^ k) := (continuous_pow _).mul hbd
        have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [zero_pow (by omega), zero_mul] at h2
      have hs := hlim.add hz
      rw [add_zero] at hs
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := (show (0 : ℝ) < ε from hε).ne'
      simp only [curve]
      rw [hev, hr, pow_add, pow_mul]
      have e1 : ε ^ N ^ k = ε ^ (N ^ k - m) * ε ^ m := by rw [← pow_add]; congr 1; omega
      have h3 : (ε ^ N ^ k) ^ j ≠ 0 := by positivity
      rw [mul_div_mul_left _ _ h3, add_div]
      congr 1
      conv_rhs => rw [mul_div_assoc]
      rw [eq_comm]
      conv_lhs => rw [e1]
      field_simp
      rw [← pow_add]
      congr 3
      omega
    · rw [ev_succ]
      filter_upwards [hpos h] with ε hε
      filter_upwards [(hl ε).eventually (lt_mem_nhds hε), self_mem_nhdsWithin] with t h1 h2
      rw [hev]
      exact mul_pos (pow_pos h2 _) h1
    · rw [ev_succ]
      filter_upwards [hneg h] with ε hε
      filter_upwards [(hl ε).eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with t h1 h2
      rw [hev]
      exact mul_neg_of_pos_of_neg (pow_pos h2 _) h1

/-- **The exponents do not matter.** Along the curve with any N above D the
    polynomials up to degree D have the signs of nested weights. -/
theorem follow_curve {k D N : ℕ} (hN : D < N) : Follow D ((𝓝[>] (0 : ℝ)).map (curve N k)) := by
  intro p hp h
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨ε, hε⟩ := h.exists
    simp at hε
  obtain ⟨m, -, c, hc, hlim, -, hneg⟩ := curve_lead (N := N) k p hp0 fun i =>
    ((degreeOf_le_totalDegree p i).trans hp).trans_lt hN
  have hcpos : 0 < c := by
    rcases lt_or_gt_of_ne hc with h' | h'
    · obtain ⟨ε, h1, h2⟩ := (h.and (hneg h')).exists
      exact absurd h1 h2.not_gt
    · exact h'
  rw [eventually_map]
  filter_upwards [hlim.eventually (lt_mem_nhds hcpos), self_mem_nhdsWithin] with ε h1 h2
  exact (div_pos_iff_of_pos_right (pow_pos h2 m)).1 h1

/-! ### The limit in several weights -/

section Limit

open ClonesMaximal MaximalLotteries
open VoteAgain (EvenInv)

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- Margins that are polynomials in the weights, at the weights ε. -/
noncomputable def Mm (P : α → α → MvPolynomial (Fin k) ℝ) (ε : Fin k → ℝ) : α → α → ℝ :=
  fun x y => eval ε (P x y)

/-- The polynomial margins among S. -/
def subM (P : α → α → MvPolynomial (Fin k) ℝ) (S : Finset α) :
    Matrix S S (MvPolynomial (Fin k) ℝ) := Matrix.of fun i j => P i j

omit [Fintype α] in
lemma eval_subM (P : α → α → MvPolynomial (Fin k) ℝ) (S : Finset α) (ε : Fin k → ℝ) :
    (eval ε).mapMatrix (subM P S) = sub (Mm P ε) S := by
  ext i j; simp [subM, sub, Mm]

omit [Fintype α] in
lemma eval_det_subM (P : α → α → MvPolynomial (Fin k) ℝ) (S : Finset α) (ε : Fin k → ℝ) :
    eval ε (subM P S).det = (sub (Mm P ε) S).det := by
  rw [← eval_subM, ← RingHom.map_det]

/-- The cofactors of Cramer's rule for the support S with e added. -/
noncomputable def cand (P : α → α → MvPolynomial (Fin k) ℝ) (w : Finset α × α) (x : α) :
    MvPolynomial (Fin k) ℝ :=
  if x = w.2 then (subM P w.1).det
  else if hx : x ∈ w.1 then -∑ y : w.1, P w.2 y * (subM P w.1).adjugate y ⟨x, hx⟩
  else 0

omit [Fintype α] in
/-- At fixed weights these are the cofactors of `VoteAgain.cand` for constant
    margins. -/
lemma eval_cand (P : α → α → MvPolynomial (Fin k) ℝ) (w : Finset α × α) (x : α) (ε : Fin k → ℝ) :
    eval ε (cand P w x) =
      (VoteAgain.cand (fun x y => Polynomial.C (Mm P ε x y)) w.1 w.2 x).eval 0 := by
  have h1 : VoteAgain.Mp (fun x y => Polynomial.C (Mm P ε x y)) 0 = Mm P ε := by
    funext x y; simp [VoteAgain.Mp]
  have hadj : ∀ i j, eval ε ((subM P w.1).adjugate i j) = (sub (Mm P ε) w.1).adjugate i j := by
    intro i j
    rw [← eval_subM, ← RingHom.map_adjugate]; rfl
  have hadj' : ∀ i j, ((VoteAgain.subP (fun x y => Polynomial.C (Mm P ε x y)) w.1).adjugate i
      j).eval 0 = (sub (Mm P ε) w.1).adjugate i j := by
    intro i j
    conv_rhs => rw [← h1]
    rw [← VoteAgain.eval_subP, ← RingHom.map_adjugate]; rfl
  unfold cand VoteAgain.cand
  split_ifs with h h'
  · rw [eval_det_subM, VoteAgain.eval_det_subP, h1]
  · simp only [map_neg, map_sum, map_mul, hadj, Polynomial.eval_neg, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, hadj', Polynomial.eval_C]
    rfl
  · simp

/-- The candidate lottery, normalised. -/
noncomputable def quot (P : α → α → MvPolynomial (Fin k) ℝ) (w : Finset α × α) (ε : Fin k → ℝ)
    (x : α) : ℝ := eval ε (cand P w x) / eval ε (∑ y, cand P w y)

lemma exists_quot {P : α → α → MvPolynomial (Fin k) ℝ} {ε : Fin k → ℝ} (hM : Skew (Mm P ε))
    (hinv : EvenInv (Mm P ε)) {π : α → ℝ} (hπ : IsMaxL (Mm P ε) π) :
    ∃ w, eval ε (∑ y, cand P w y) ≠ 0 ∧ π = quot P w ε := by
  have h1 : VoteAgain.Mp (fun x y => Polynomial.C (Mm P ε x y)) 0 = Mm P ε := by
    funext x y; simp [VoteAgain.Mp]
  obtain ⟨w, hw, he⟩ := VoteAgain.exists_good (P := fun x y => Polynomial.C (Mm P ε x y)) (ε := 0)
    (by rw [h1]; exact hM) (by rw [h1]; exact hinv) (by rw [h1]; exact hπ)
  have e1 : (∑ y, VoteAgain.cand (fun x y => Polynomial.C (Mm P ε x y)) w.1 w.2 y).eval 0 =
      eval ε (∑ y, cand P w y) := by
    rw [Polynomial.eval_finsetSum, map_sum]
    exact sum_congr rfl fun y _ => (eval_cand P w y ε).symm
  refine ⟨w, e1 ▸ hw.1, he.trans (funext fun x => ?_)⟩
  rw [VoteAgain.quot, quot, eval_cand, e1]

/-- The conditions that the candidate lottery is maximal, as signs. -/
def Good (P : α → α → MvPolynomial (Fin k) ℝ) (w : Finset α × α) (ε : Fin k → ℝ) : Prop :=
  eval ε (∑ y, cand P w y) ≠ 0 ∧ (∀ x, 0 ≤ eval ε (cand P w x * ∑ y, cand P w y)) ∧
    ∀ b, 0 ≤ eval ε ((∑ a, cand P w a * P a b) * ∑ y, cand P w y)

lemma good_iff (P : α → α → MvPolynomial (Fin k) ℝ) (w : Finset α × α) (ε : Fin k → ℝ) :
    Good P w ε ↔ eval ε (∑ y, cand P w y) ≠ 0 ∧ IsMaxL (Mm P ε) (quot P w ε) := by
  unfold Good
  refine and_congr_right fun h0 => ?_
  have hsq : 0 < eval ε (∑ y, cand P w y) ^ 2 := by positivity
  have e1 : ∀ c : ℝ, 0 ≤ c / eval ε (∑ y, cand P w y) ↔ 0 ≤ c * eval ε (∑ y, cand P w y) :=
    fun c => by rw [div_nonneg_iff, mul_nonneg_iff]
  have e2 : ∀ b, ∑ a, quot P w ε a * Mm P ε a b =
      eval ε (∑ a, cand P w a * P a b) / eval ε (∑ y, cand P w y) := fun b => by
    rw [map_sum, Finset.sum_div]
    exact sum_congr rfl fun a _ => by rw [map_mul, quot, Mm]; ring
  have e3 : ∑ x, quot P w ε x = 1 := by
    simp only [quot]
    rw [← Finset.sum_div, ← map_sum, div_self h0]
  have e0 : ∀ x, 0 ≤ quot P w ε x ↔ 0 ≤ eval ε (cand P w x) * eval ε (∑ y, cand P w y) :=
    fun x => e1 _
  simp only [IsMaxL, e2, e1, e3, e0, true_and, map_mul]

/-- A number between 0 and 1 all of whose comparisons with constants are decided
    has a limit. -/
lemma limit_of_decided {β : Type*} {F : Filter β} [F.NeBot] {f : β → ℝ}
    (hb : ∀ᶠ b in F, 0 ≤ f b ∧ f b ≤ 1) (hd : ∀ q : ℝ, (∀ᶠ b in F, q < f b) ∨ ∀ᶠ b in F, f b ≤ q) :
    ∃ l : ℝ, (∀ q < l, ∀ᶠ b in F, q < f b) ∧ ∀ q > l, ∀ᶠ b in F, f b < q := by
  set T := {q : ℝ | ∀ᶠ b in F, q < f b}
  have hne : T.Nonempty := ⟨-1, hb.mono fun b h => by linarith [h.1]⟩
  have hbd : BddAbove T := ⟨1, fun q hq => by
    obtain ⟨b, h1, h2⟩ := ((show ∀ᶠ b in F, q < f b from hq).and hb).exists
    linarith [h2.2]⟩
  refine ⟨sSup T, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨r, hr, hqr⟩ := exists_lt_of_lt_csSup hne hq
    exact (show ∀ᶠ b in F, r < f b from hr).mono fun b h => hqr.trans h
  · obtain ⟨r, h1, h2⟩ := exists_between hq
    rcases hd r with h | h
    · exact absurd (le_csSup hbd h) (not_le.2 h1)
    · exact h.mono fun b h => h.trans_lt h2

/-- **The limit in several weights.** Let the margins be polynomials in the
    weights, skew-symmetric and with a determinant among every even set that is
    not the zero polynomial. Then the maximal lotteries tend to one lottery L
    along nested weights, and along every way of letting the weights tend to zero
    that gives the polynomials up to some degree D the same signs. -/
theorem exists_limitM [Nonempty α] {P : α → α → MvPolynomial (Fin k) ℝ}
    (hP : ∀ ε, Skew (Mm P ε)) (hinv : ∀ S : Finset α, Even S.card → (subM P S).det ≠ 0) :
    ∃ (L : α → ℝ) (D : ℕ), ∀ {β : Type} {F : Filter β} {e : β → Fin k → ℝ} {π : β → α → ℝ},
      Follow D (F.map e) → (∀ᶠ b in F, IsMaxL (Mm P (e b)) (π b)) → Tendsto π F (𝓝 L) := by
  -- all determinants among even sets are nonzero
  have hev : ∀ D, (∀ S, (subM P S).det.totalDegree ≤ D) → ∀ {F : Filter (Fin k → ℝ)},
      Follow D F → ∀ᶠ ε in F, EvenInv (Mm P ε) := by
    intro D hD F hF
    refine eventually_all.2 fun S => ?_
    by_cases hS : Even S.card
    · exact (hF.ne (hD S) (hinv S hS)).mono fun ε h _ => by rwa [eval_det_subM] at h
    · exact Eventually.of_forall fun _ h => absurd h hS
  have hbd : ∀ {κ : Type _} [Finite κ] (f : κ → MvPolynomial (Fin k) ℝ),
      ∃ D, ∀ i, (f i).totalDegree ≤ D := by
    intro κ _ f
    obtain ⟨D, hD⟩ := (Set.finite_range fun i => (f i).totalDegree).bddAbove
    exact ⟨D, fun i => hD ⟨i, rfl⟩⟩
  -- a candidate lottery that is maximal for nested weights
  have hdec : ∀ p : MvPolynomial (Fin k) ℝ, (∀ᶠ ε in Fl k, 0 ≤ eval ε p) ∨
      ∀ᶠ ε in Fl k, ¬ 0 ≤ eval ε p := fun p => by
    by_cases h0 : p = 0
    · exact Or.inl (Eventually.of_forall fun ε => by rw [h0, map_zero])
    · exact (sign_dec k p h0).imp (fun h => h.mono fun _ h => h.le)
        fun h => h.mono fun _ h => not_le.2 h
  obtain ⟨w, hw⟩ : ∃ w, ∀ᶠ ε in Fl k, Good P w ε := by
    by_contra hno
    push Not at hno
    have hnot : ∀ w, ∀ᶠ ε in Fl k, ¬ Good P w ε := by
      intro w
      by_cases h0 : (∑ y, cand P w y) = 0
      · exact Eventually.of_forall fun ε h => h.1 (by rw [h0, map_zero])
      by_cases h1 : ∃ x, ∀ᶠ ε in Fl k, ¬ 0 ≤ eval ε (cand P w x * ∑ y, cand P w y)
      · obtain ⟨x, hx⟩ := h1
        exact hx.mono fun ε h h' => h (h'.2.1 x)
      by_cases h2 : ∃ b, ∀ᶠ ε in Fl k, ¬ 0 ≤ eval ε ((∑ a, cand P w a * P a b) * ∑ y, cand P w y)
      · obtain ⟨x, hx⟩ := h2
        exact hx.mono fun ε h h' => h (h'.2.2 x)
      push Not at h1 h2
      refine absurd ?_ (not_eventually.2 (hno w))
      refine ((follow_self _).ne le_rfl h0).and ((eventually_all.2 fun x => ?_).and
        (eventually_all.2 fun b => ?_))
      · exact (hdec _).resolve_right (not_eventually.2 ((h1 x).mono fun _ h => not_not.2 h))
      · exact (hdec _).resolve_right (not_eventually.2 ((h2 b).mono fun _ h => not_not.2 h))
    obtain ⟨D, hD⟩ := hbd fun S : Finset α => (subM P S).det
    obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 hnot).and (hev D hD (follow_self D))).exists
    obtain ⟨π, hπ⟩ := exists_maxL (hP ε)
    obtain ⟨w, hw, he⟩ := exists_quot (hP ε) h2 hπ
    exact h1 w ((good_iff P w ε).2 ⟨hw, he ▸ hπ⟩)
  set s := ∑ y, cand P w y with hs
  have hs0 : s ≠ 0 := by
    obtain ⟨ε, h⟩ := hw.exists
    exact fun h0 => h.1 (by rw [← hs, h0, map_zero])
  -- the comparisons of a coordinate with q, as signs
  have hcmp : ∀ ε, eval ε s ≠ 0 → ∀ x q, (q < quot P w ε x ↔
      0 < eval ε (cand P w x * s - q • s ^ 2)) ∧
      (quot P w ε x < q ↔ eval ε (cand P w x * s - q • s ^ 2) < 0) := by
    intro ε h0 x q
    have hsq : 0 < eval ε s ^ 2 := by positivity
    have e : eval ε (cand P w x * s - q • s ^ 2) = (quot P w ε x - q) * eval ε s ^ 2 := by
      simp only [map_sub, map_mul, smul_eval, map_pow, quot, ← hs]
      field_simp
    rw [e]
    constructor
    · rw [mul_pos_iff_of_pos_right hsq, sub_pos]
    · constructor
      · intro h; exact mul_neg_of_neg_of_pos (by linarith) hsq
      · intro h
        by_contra h'
        exact absurd (mul_nonneg (by linarith : 0 ≤ quot P w ε x - q) hsq.le) (not_le.2 h)
  have hlim : ∀ x, ∃ l : ℝ, (∀ q < l, ∀ᶠ ε in Fl k, q < quot P w ε x) ∧
      ∀ q > l, ∀ᶠ ε in Fl k, quot P w ε x < q := by
    intro x
    refine limit_of_decided (hw.mono fun ε h => ?_) fun q => ?_
    · have hm := ((good_iff P w ε).1 h).2
      refine ⟨hm.1 x, ?_⟩
      rw [← hm.2.1]
      exact single_le_sum (fun y _ => hm.1 y) (mem_univ x)
    · rcases hdec (-(cand P w x * s - q • s ^ 2)) with h | h
      · right
        filter_upwards [h, hw] with ε h1 h2
        rw [map_neg] at h1
        exact not_lt.1 fun h3 => absurd (((hcmp ε h2.1 x q).1).1 h3) (by linarith)
      · left
        filter_upwards [h, hw] with ε h1 h2
        rw [map_neg] at h1
        exact ((hcmp ε h2.1 x q).1).2 (by linarith)
  choose L hL1 hL2 using hlim
  obtain ⟨D₁, hD₁⟩ := hbd fun S : Finset α => (subM P S).det
  obtain ⟨D₂, hD₂⟩ := hbd fun x => cand P w x * s
  obtain ⟨D₃, hD₃⟩ := hbd fun b => (∑ a, cand P w a * P a b) * s
  set D := D₁ + D₂ + D₃ + (s ^ 2).totalDegree + s.totalDegree
  refine ⟨L, D, fun {β F e π} hF hπ => ?_⟩
  have hFs : ∀ᶠ ε in F.map e, eval ε s ≠ 0 := hF.ne (by omega) hs0
  have hgood : ∀ᶠ ε in F.map e, Good P w ε := by
    refine hFs.and ((eventually_all.2 fun x => ?_).and (eventually_all.2 fun b => ?_))
    · exact hF.nonneg ((hD₂ x).trans (by omega)) (hw.mono fun ε h => h.2.1 x)
    · exact hF.nonneg ((hD₃ b).trans (by omega)) (hw.mono fun ε h => h.2.2 b)
  have hdeg : ∀ x (q : ℝ), (cand P w x * s - q • s ^ 2).totalDegree ≤ D := fun x q =>
    (totalDegree_sub _ _).trans (max_le ((hD₂ x).trans (by omega))
      ((totalDegree_smul_le _ _).trans (by omega)))
  have hT : Tendsto (fun b => quot P w (e b)) F (𝓝 L) := by
    refine tendsto_pi_nhds.2 fun x => ?_
    rw [tendsto_order]
    constructor
    · intro q hq
      have h1 : ∀ᶠ ε in Fl k, 0 < eval ε (cand P w x * s - q • s ^ 2) := by
        filter_upwards [hL1 x q hq, hw] with ε h1 h2
        exact (hcmp ε h2.1 x q).1.1 h1
      have h2 := (hF _ (hdeg x q) h1).and hFs
      rw [eventually_map] at h2
      exact h2.mono fun b h => (hcmp _ h.2 x q).1.2 h.1
    · intro q hq
      have h1 : ∀ᶠ ε in Fl k, eval ε (cand P w x * s - q • s ^ 2) < 0 := by
        filter_upwards [hL2 x q hq, hw] with ε h1 h2
        exact (hcmp ε h2.1 x q).2.1 h1
      have h2 := (hF.neg (hdeg x q) h1).and hFs
      rw [eventually_map] at h2
      exact h2.mono fun b h => (hcmp _ h.2 x q).2.2 h.1
  refine hT.congr' ?_
  have h3 := hgood.and (hev D (fun S => (hD₁ S).trans (by omega)) hF)
  rw [eventually_map] at h3
  filter_upwards [h3, hπ] with b h4 h5
  exact unique_of_det (hP _) h4.2 ((good_iff P w _).1 h4.1).2 h5

end Limit

end ManyWeights
