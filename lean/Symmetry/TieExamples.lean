/-
  Two examples of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Sections 8 and 9).

  The tie between two cycles (20 voters, the profile of
  `scripts/symmetry/equality_tie_breakers.py`).
  * `segment`: the maximal lotteries are the segment from (0.4, 0, 0.2, 0.4) to
    (0.25, 0.25, 0, 0.5).
  * `best_e₁`, `best_e₂`, `again_e₁`, `again_e₂`: the end a voter takes, under best
    first and worst last and when voting again; the last by the sign of a
    polynomial of degree two in the weight.
  * `ruleB_a`, `ruleW_a`: the candidate a has 0.3025 under best first, 0.34 under
    worst last and 0.3175 when the voters vote again.
  * `equation_fails`: so best first and worst last do not satisfy the equation of
    Proposition 17 there (the last sentence of its part (b)).

  Sharing equally among several Schulze winners (Section 9).
  * `share_clone`: in the cycle of x, y and z with two voters of each kind and x
    replaced by n clones with margins zero among them, every clone has 1/(3n),
    however the voters order the clones otherwise.
  * `share_example`: the profiles of the note, 1/6 for a′ and 1/9 once a is
    replaced by two clones.
-/

module

public import Mathlib
public import Symmetry.VoteAgainRanks

@[expose] public section

open Finset Filter Topology

namespace TieExamples

open ClonesMaximal MaximalLotteries
open VoteAgain (ballotR again)

/-! ### The tie between two cycles -/

/-- The margins of the tie: b beats a by 4, c beats a and b by 4, a beats d by 2,
    d beats b by 2 and c by 4. -/
def G : Fin 4 → Fin 4 → ℝ := ![![0, -4, -4, 2], ![4, 0, -4, -2], ![4, 4, 0, -4], ![-2, 2, 4, 0]]

/-- The ends of the segment of maximal lotteries. -/
noncomputable def e₁ : Fin 4 → ℝ := ![2 / 5, 0, 1 / 5, 2 / 5]
noncomputable def e₂ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 0, 1 / 2]

lemma skew_G : Skew G := fun x y => by fin_cases x <;> fin_cases y <;> simp [G]

lemma max_e₁ : IsMaxL G e₁ := by
  refine ⟨fun x => ?_, ?_, fun y => ?_⟩
  · fin_cases x <;> simp [e₁] <;> norm_num
  · simp [e₁, Fin.sum_univ_four]; norm_num
  · fin_cases y <;> simp [e₁, G, Fin.sum_univ_four] <;> norm_num

lemma max_e₂ : IsMaxL G e₂ := by
  refine ⟨fun x => ?_, ?_, fun y => ?_⟩
  · fin_cases x <;> simp [e₂]
  · simp [e₂, Fin.sum_univ_four]; norm_num
  · fin_cases y <;> simp [e₂, G, Fin.sum_univ_four]
    norm_num

/-- **The maximal lotteries form the segment.** -/
theorem segment {π : Fin 4 → ℝ} (h : IsMaxL G π) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ x, π x = t * e₁ x + (1 - t) * e₂ x := by
  obtain ⟨h0, h1, h2⟩ := h
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  simp only [Fin.sum_univ_four] at h1 b0 b1 b2 b3
  simp [G] at b0 b1 b2 b3
  refine ⟨5 * π 2, by linarith, by linarith, fun x => ?_⟩
  fin_cases x <;> simp [e₁, e₂] <;> linarith

/-- **A voter's best maximal lottery** is the end that is better at the candidate
    the voter looks at first. -/
lemma best_e₁ (up : Bool) {r : Fin 4 → ℕ} (hr : Function.Injective r) {c : Fin 4}
    (hc : ∀ d, r c ≤ r d) (hb : Better up (e₁ c) (e₂ c)) : best up G r = e₁ := by
  have h := best_spec up skew_G hr
  obtain ⟨t, h0, h1, ht⟩ := segment h.1
  rcases h1.eq_or_lt with rfl | h1
  · funext x; rw [ht]; ring
  · exfalso
    refine h.2 e₁ max_e₁ ⟨c, fun d hd => absurd hd (hc d).not_gt, ?_⟩
    rw [ht]
    cases up <;> simp only [Better, Bool.false_eq_true, ite_true, ite_false] at hb ⊢ <;> nlinarith

lemma best_e₂ (up : Bool) {r : Fin 4 → ℕ} (hr : Function.Injective r) {c : Fin 4}
    (hc : ∀ d, r c ≤ r d) (hb : Better up (e₂ c) (e₁ c)) : best up G r = e₂ := by
  have h := best_spec up skew_G hr
  obtain ⟨t, h0, h1, ht⟩ := segment h.1
  rcases h0.eq_or_lt with rfl | h0
  · funext x; rw [ht]; ring
  · exfalso
    refine h.2 e₂ max_e₂ ⟨c, fun d hd => absurd hd (hc d).not_gt, ?_⟩
    rw [ht]
    cases up <;> simp only [Better, Bool.false_eq_true, ite_true, ite_false] at hb ⊢ <;> nlinarith

/-- A quadratic without constant term is eventually not negative. -/
lemma ev_quad {S Q : ℝ} (h : 0 < S ∨ S = 0 ∧ 0 ≤ Q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ S * ε + Q * ε ^ 2 := by
  rcases h with h | ⟨rfl, h⟩
  · have h1 : Tendsto (fun ε : ℝ => S + Q * ε) (𝓝[>] 0) (𝓝 (S + Q * 0)) :=
      ((by fun_prop : Continuous fun ε : ℝ => S + Q * ε).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, add_zero] at h1
    filter_upwards [h1.eventually (lt_mem_nhds h), self_mem_nhdsWithin] with ε h2 (h3 : 0 < ε)
    have : S * ε + Q * ε ^ 2 = ε * (S + Q * ε) := by ring
    rw [this]; positivity
  · exact Eventually.of_forall fun ε => by
      rw [zero_mul, zero_add]; exact mul_nonneg h (sq_nonneg ε)

lemma ballot_abs (r : Fin 4 → ℕ) (x y : Fin 4) : -1 ≤ ballotR r x y ∧ ballotR r x y ≤ 1 := by
  unfold ballotR Schulze.ballot
  split_ifs <;> norm_num

/-- **The voter votes again**: the end e₁, if the ballot moves the Pfaffian that
    way. -/
lemma again_e₁ {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (h : 0 < -4 * ballotR r 3 2 + 4 * ballotR r 0 1 + 4 * ballotR r 0 3 + 2 * ballotR r 2 1 +
        2 * ballotR r 2 0 + 4 * ballotR r 3 1 ∨
      -4 * ballotR r 3 2 + 4 * ballotR r 0 1 + 4 * ballotR r 0 3 + 2 * ballotR r 2 1 +
        2 * ballotR r 2 0 + 4 * ballotR r 3 1 = 0 ∧
      0 ≤ ballotR r 3 2 * ballotR r 0 1 + ballotR r 0 3 * ballotR r 2 1 +
        ballotR r 2 0 * ballotR r 3 1) : again G (ballotR r) = e₁ := by
  have hs := VoteAgain.skew_ballotR r
  have b1 := ballot_abs r 3 2; have b2 := ballot_abs r 0 3; have b3 := ballot_abs r 2 0
  set R := ballotR r
  let s : ℝ → ℝ := fun ε => 10 + ε * (R 3 2 + R 0 3 + R 2 0)
  let π : ℝ → Fin 4 → ℝ := fun ε =>
    ![(4 + ε * R 3 2) / s ε, 0, (2 + ε * R 0 3) / s ε, (4 + ε * R 2 0) / s ε]
  have hmax : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMaxL (VoteAgain.M G R ε) (π ε) := by
    filter_upwards [ev_quad h, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hq (h0 : 0 < ε) h1
    have p1 : 0 < 4 + ε * R 3 2 := by nlinarith
    have p2 : 0 < 2 + ε * R 0 3 := by nlinarith
    have p3 : 0 < 4 + ε * R 2 0 := by nlinarith
    have ps : 0 < s ε := by simp only [s]; linarith
    have d0 : ∀ x, R x x = 0 := fun x => by have := hs x x; linarith
    refine ⟨fun x => ?_, ?_, fun y => ?_⟩
    · fin_cases x <;> simp [π] <;> positivity
    · simp only [π, Fin.sum_univ_four]
      simp
      field_simp
      simp only [s]; ring
    · have hform : ∑ a, π ε a * VoteAgain.M G R ε a y = ((4 + ε * R 3 2) * (G 0 y + ε * R 0 y) +
          (2 + ε * R 0 3) * (G 2 y + ε * R 2 y) + (4 + ε * R 2 0) * (G 3 y + ε * R 3 y)) / s ε := by
        simp only [π, Fin.sum_univ_four, VoteAgain.M]
        simp
        field_simp
      rw [hform]
      refine div_nonneg ?_ ps.le
      fin_cases y
      · simp [G, d0, hs 3 0, hs 2 0]; nlinarith [hs 0 2, hs 0 3]
      · simp [G]; nlinarith
      · simp [G, d0, hs 0 2]; nlinarith [hs 2 3]
      · simp [G, d0, hs 2 3]; nlinarith [hs 0 3]
  have h1 := (VoteAgain.again_spec skew_G hs (VoteAgain.evenInv_ballotR hr)).2 tendsto_id hmax
  refine tendsto_nhds_unique h1 (tendsto_pi_nhds.2 fun x => ?_)
  have hsc : Tendsto s (𝓝[>] 0) (𝓝 10) := by
    have := ((by simp only [s]; fun_prop : Continuous s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [s] using this
  have hn : ∀ c d : ℝ, Tendsto (fun ε : ℝ => (c + ε * d) / s ε) (𝓝[>] 0) (𝓝 (c / 10)) := fun c d => by
    have := ((by fun_prop : Continuous fun ε : ℝ => c + ε * d).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [zero_mul, add_zero] at this
    exact this.div hsc (by norm_num)
  fin_cases x
  · have := hn 4 (R 3 2); norm_num at this; simpa [π, e₁] using this
  · simp [π, e₁]
  · have := hn 2 (R 0 3); norm_num at this; simpa [π, e₁] using this
  · have := hn 4 (R 2 0); norm_num at this; simpa [π, e₁] using this

/-- The other end. -/
lemma again_e₂ {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (h : 0 < 4 * ballotR r 3 2 - 4 * ballotR r 0 1 - 4 * ballotR r 0 3 - 2 * ballotR r 2 1 -
        2 * ballotR r 2 0 - 4 * ballotR r 3 1 ∨
      4 * ballotR r 3 2 - 4 * ballotR r 0 1 - 4 * ballotR r 0 3 - 2 * ballotR r 2 1 -
        2 * ballotR r 2 0 - 4 * ballotR r 3 1 = 0 ∧
      0 ≤ ballotR r 3 1 * ballotR r 0 2 + ballotR r 0 3 * ballotR r 1 2 +
        ballotR r 1 0 * ballotR r 3 2) : again G (ballotR r) = e₂ := by
  have hs := VoteAgain.skew_ballotR r
  have b1 := ballot_abs r 3 1; have b2 := ballot_abs r 0 3; have b3 := ballot_abs r 1 0
  set R := ballotR r
  let s : ℝ → ℝ := fun ε => 8 + ε * (R 3 1 + R 0 3 + R 1 0)
  let π : ℝ → Fin 4 → ℝ := fun ε =>
    ![(2 + ε * R 3 1) / s ε, (2 + ε * R 0 3) / s ε, 0, (4 + ε * R 1 0) / s ε]
  have hmax : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMaxL (VoteAgain.M G R ε) (π ε) := by
    filter_upwards [ev_quad h, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hq (h0 : 0 < ε) h1
    have p1 : 0 < 2 + ε * R 3 1 := by nlinarith
    have p2 : 0 < 2 + ε * R 0 3 := by nlinarith
    have p3 : 0 < 4 + ε * R 1 0 := by nlinarith
    have ps : 0 < s ε := by simp only [s]; linarith
    have d0 : ∀ x, R x x = 0 := fun x => by have := hs x x; linarith
    refine ⟨fun x => ?_, ?_, fun y => ?_⟩
    · fin_cases x <;> simp [π] <;> positivity
    · simp only [π, Fin.sum_univ_four]
      simp
      field_simp
      simp only [s]; ring
    · have hform : ∑ a, π ε a * VoteAgain.M G R ε a y = ((2 + ε * R 3 1) * (G 0 y + ε * R 0 y) +
          (2 + ε * R 0 3) * (G 1 y + ε * R 1 y) + (4 + ε * R 1 0) * (G 3 y + ε * R 3 y)) / s ε := by
        simp only [π, Fin.sum_univ_four, VoteAgain.M]
        simp
        field_simp
      rw [hform]
      refine div_nonneg ?_ ps.le
      fin_cases y
      · simp [G, d0, hs 3 0]; nlinarith [hs 0 3]
      · simp [G, d0, hs 0 1]; nlinarith [hs 3 1]
      · have e1 := hs 0 1
        have e2 := hs 2 1
        have e3 := hs 2 0
        simp [G]
        rw [e1, e2, e3] at hq
        nlinarith
      · simp [G, d0, hs 1 3]; nlinarith [hs 0 3]
  have h1 := (VoteAgain.again_spec skew_G hs (VoteAgain.evenInv_ballotR hr)).2 tendsto_id hmax
  refine tendsto_nhds_unique h1 (tendsto_pi_nhds.2 fun x => ?_)
  have hsc : Tendsto s (𝓝[>] 0) (𝓝 8) := by
    have := ((by simp only [s]; fun_prop : Continuous s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [s] using this
  have hn : ∀ c d : ℝ, Tendsto (fun ε : ℝ => (c + ε * d) / s ε) (𝓝[>] 0) (𝓝 (c / 8)) := fun c d => by
    have := ((by fun_prop : Continuous fun ε : ℝ => c + ε * d).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [zero_mul, add_zero] at this
    exact this.div hsc (by norm_num)
  fin_cases x
  · have := hn 2 (R 3 1); norm_num at this; simpa [π, e₂] using this
  · have := hn 2 (R 0 3); norm_num at this; simpa [π, e₂] using this
  · simp [π, e₂]
  · have := hn 4 (R 1 0); norm_num at this; simpa [π, e₂] using this

/-- The eleven different ballots of the 20 voters, as the positions of a, b, c, d. -/
def rk : Fin 11 → Fin 4 → ℕ := ![![0, 2, 3, 1], ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3],
  ![1, 3, 0, 2], ![2, 1, 0, 3], ![1, 3, 2, 0], ![2, 1, 3, 0], ![3, 1, 2, 0], ![2, 3, 1, 0],
  ![3, 2, 1, 0]]

/-- How many voters cast them. -/
def nv : Fin 11 → ℕ := ![1, 2, 2, 2, 1, 3, 2, 1, 2, 2, 2]

/-- The numbers of voters as weights. -/
def wv (v : Fin 11) : ℝ := nv v

/-- The voters who take the end e₁ when they vote again. -/
def first : Fin 11 → Bool := ![true, false, false, true, true, true, false, false, false, true, false]

lemma rk_inj : ∀ v, Function.Injective (rk v) := by decide +kernel

lemma wv_pos (v : Fin 11) : 0 < wv v := by
  have : ∀ v, 0 < nv v := by decide
  unfold wv
  exact_mod_cast this v

lemma sum_wv : ∑ v, wv v = 20 := by
  have : ∑ v, nv v = 20 := by decide
  simp only [wv]
  exact_mod_cast this

/-- The margins of the profile. -/
lemma marg_eq : VoteAgain.marg wv rk = G := by
  have h : ∀ x y, ∑ v, (nv v : ℤ) * Schulze.ballot (rk v) x y =
      (![![0, -4, -4, 2], ![4, 0, -4, -2], ![4, 4, 0, -4], ![-2, 2, 4, 0]] : Fin 4 → Fin 4 → ℤ) x y := by
    decide +kernel
  funext x y
  have h1 := congrArg (Int.cast : ℤ → ℝ) (h x y)
  push_cast at h1
  simp only [VoteAgain.marg, wv, ballotR]
  rw [h1]
  fin_cases x <;> fin_cases y <;> simp [G]

/-- What each voter takes when voting again. -/
lemma again_eq (v : Fin 11) : again G (ballotR (rk v)) = if first v then e₁ else e₂ := by
  have key : ∀ v, if first v then
      (0 < -4 * Schulze.ballot (rk v) 3 2 + 4 * Schulze.ballot (rk v) 0 1 +
        4 * Schulze.ballot (rk v) 0 3 + 2 * Schulze.ballot (rk v) 2 1 +
        2 * Schulze.ballot (rk v) 2 0 + 4 * Schulze.ballot (rk v) 3 1)
      else (0 < 4 * Schulze.ballot (rk v) 3 2 - 4 * Schulze.ballot (rk v) 0 1 -
        4 * Schulze.ballot (rk v) 0 3 - 2 * Schulze.ballot (rk v) 2 1 -
        2 * Schulze.ballot (rk v) 2 0 - 4 * Schulze.ballot (rk v) 3 1 ∨
      4 * Schulze.ballot (rk v) 3 2 - 4 * Schulze.ballot (rk v) 0 1 -
        4 * Schulze.ballot (rk v) 0 3 - 2 * Schulze.ballot (rk v) 2 1 -
        2 * Schulze.ballot (rk v) 2 0 - 4 * Schulze.ballot (rk v) 3 1 = 0 ∧
      0 ≤ Schulze.ballot (rk v) 3 1 * Schulze.ballot (rk v) 0 2 +
        Schulze.ballot (rk v) 0 3 * Schulze.ballot (rk v) 1 2 +
        Schulze.ballot (rk v) 1 0 * Schulze.ballot (rk v) 3 2) := by decide +kernel
  have h := key v
  by_cases hv : first v = true
  · rw [ite_eq_left hv] at h ⊢
    refine again_e₁ (rk_inj v) (Or.inl ?_)
    unfold ballotR
    exact_mod_cast h
  · rw [ite_eq_right hv] at h ⊢
    refine again_e₂ (rk_inj v) ?_
    unfold ballotR
    exact_mod_cast h

/-- The rules best first (`up`, with the ranks of the ballot) and worst last (with
    the ranks of the reversed ballot) on weighted profiles. -/
noncomputable def ruleB (up : Bool) (w : Fin 11 → ℝ) : Fin 4 → ℝ :=
  fun a => ∑ v, w v * best up (VoteAgain.marg w rk) (if up then rk v else fun x => 3 - rk v x) a /
    ∑ v, w v

lemma rk_rev (up : Bool) (v : Fin 11) :
    Function.Injective (if up then rk v else fun x => 3 - rk v x) := by
  have : ∀ v, Function.Injective fun x => 3 - rk v x := by decide +kernel
  cases up
  · exact this v
  · exact rk_inj v

/-- The end each voter takes under best first and worst last. -/
def firstB : Bool → Fin 11 → Bool
  | true => ![true, false, false, true, true, true, false, false, false, false, false]
  | false => ![false, true, false, true, true, true, true, false, false, true, false]

lemma firstB_spec : ∀ up v, ∃ c : Fin 4,
    (∀ d, (if up then rk v else fun x => 3 - rk v x) c ≤ (if up then rk v else fun x => 3 - rk v x) d) ∧
      (firstB up v = true ↔ (c = 0 ∨ c = 2 ↔ up = true)) := by decide +kernel

lemma best_eq (up : Bool) (v : Fin 11) :
    best up G (if up then rk v else fun x => 3 - rk v x) = if firstB up v then e₁ else e₂ := by
  obtain ⟨c, hc, h⟩ := firstB_spec up v
  by_cases hv : firstB up v = true
  · rw [ite_eq_left hv]
    refine best_e₁ up (rk_rev up v) hc ?_
    have := h.1 hv
    cases up <;> fin_cases c <;> simp [Better, e₁, e₂] at this ⊢ <;> norm_num
  · rw [ite_eq_right hv]
    refine best_e₂ up (rk_rev up v) hc ?_
    have := fun h' => hv (h.2 h')
    cases up <;> fin_cases c <;> simp [Better, e₁, e₂] at this ⊢ <;> norm_num

/-- The probability of a: 0.3025 under best first, 0.34 under worst last. -/
lemma ruleB_a (up : Bool) : ruleB up wv 0 = if up then 121 / 400 else 17 / 50 := by
  unfold ruleB
  rw [marg_eq, sum_wv]
  simp only [best_eq]
  cases up <;> simp [Fin.sum_univ_succ, firstB, wv, nv, e₁, e₂] <;> norm_num

/-- The probability of a when the voters vote again is 0.3175. -/
lemma ruleW_a : VoteAgain.ruleW wv rk 0 = 127 / 400 := by
  unfold VoteAgain.ruleW
  rw [marg_eq, sum_wv]
  simp only [again_eq]
  simp [Fin.sum_univ_succ, first, wv, nv, e₁, e₂]
  norm_num

/-- **Proposition 17 (b), the last sentence.** Best first and worst last do not
    satisfy the equation of Proposition 17 at the tie between two cycles. -/
theorem equation_fails (up : Bool) : ¬ ∃ l : Fin 11 → Fin 4 → ℝ,
    (∀ v, Tendsto (fun ε => ruleB up (VoteAgain.bump wv v ε)) (𝓝[>] 0) (𝓝 (l v))) ∧
      ruleB up wv = fun a => ∑ v, wv v / (∑ u, wv u) * l v a := by
  rintro ⟨l, hl, hL⟩
  have hlv : ∀ v, l v = again G (ballotR (rk v)) := by
    intro v
    have hs := VoteAgain.skew_marg wv rk
    have hT := (VoteAgain.again_spec hs (VoteAgain.skew_ballotR (rk v))
      (VoteAgain.evenInv_ballotR (rk_inj v))).2 tendsto_id
        (Eventually.of_forall fun ε => VoteAgain.path_spec hs (VoteAgain.skew_ballotR (rk v)) ε)
    rw [marg_eq] at hT
    refine tendsto_nhds_unique (hl v) (hT.congr' ?_)
    filter_upwards [VoteAgain.eventually_unique_bump wv rk_inj v, self_mem_nhdsWithin]
      with ε h (hε : 0 < ε)
    have hp := VoteAgain.pos_bump wv_pos v hε
    have hW : ∑ u, VoteAgain.bump wv v ε u ≠ 0 := (Finset.sum_pos (fun u _ => hp u) univ_nonempty).ne'
    have hb : ∀ u, best up (VoteAgain.marg (VoteAgain.bump wv v ε) rk)
        (if up then rk u else fun x => 3 - rk u x) = VoteAgain.path G (ballotR (rk v)) ε := fun u => by
      rw [← marg_eq]
      exact (h _).1 (best_spec up (VoteAgain.skew_marg _ rk) (rk_rev up u)).1
    funext a
    simp only [ruleB, hb]
    rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ hW]
  have h1 := congrFun hL 0
  have h2 : ∑ v, wv v / (∑ u, wv u) * l v 0 = VoteAgain.ruleW wv rk 0 := by
    simp only [VoteAgain.ruleW, marg_eq, hlv]
    exact sum_congr rfl fun v _ => by ring
  rw [h2, ruleW_a, ruleB_a] at h1
  cases up <;> norm_num at h1

/-! ### Sharing equally among Schulze winners -/

section Share

open Schulze (Reach Step Winner Beats)
open ProfileStrengths (cmp marg strength)
open Relation (TransGen)

/-- Sharing equally among the winners. -/
noncomputable def share {α S : Type*} [Fintype α] [LinearOrder S] (d : α → α → S) : α → ℝ := by
  classical
  exact fun a => if Winner d a then 1 / ((univ.filter fun c => Winner d c).card : ℝ) else 0

/-- The Schulze method with the voters voting again and several remaining winners
    sharing equally: the voters are drawn in turn, each once. -/
noncomputable def shareRule {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (b : ι → α → ℤ) :
    α → ℝ :=
  DrawnVoters.E (fun _ => (1 : ℝ)) univ fun s => share (strength b s)

variable {X : Type*} [Fintype X]

/-- Two voters each for x > y > z, y > z > x and z > x > y, with x replaced by
    clones that the voters order by c; y and z are `inl 0` and `inl 1`. The clones
    have levels 10 i + c, with c between 0 and 9. -/
def cyc (c : Fin 6 → X → ℤ) : Fin 6 → Fin 2 ⊕ X → ℤ := fun i => Sum.elim
  (fun u => if i.val < 2 then (if u = 0 then 10 else 0)
    else if i.val < 4 then (if u = 0 then 30 else 20) else (if u = 0 then -10 else 30))
  fun k => if i.val < 2 then 20 + c i k else if i.val < 4 then c i k else c i k

variable (c : Fin 6 → X → ℤ)

lemma sign_eq {a b e : ℤ} (h : e = 1 ∧ b < a ∨ e = -1 ∧ a < b) : Int.sign (a - b) = e := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)

omit [Fintype X] in
/-- The comparisons of the six voters: y against z, a clone against y, and z
    against a clone. -/
lemma cmps (hc : ∀ i k, 0 ≤ c i k ∧ c i k < 10) (i : Fin 6) (k : X) :
    cmp (cyc c i) (.inl 0) (.inl 1) = (![1, 1, 1, 1, -1, -1] : Fin 6 → ℤ) i ∧
    cmp (cyc c i) (.inr k) (.inl 0) = (![1, 1, -1, -1, 1, 1] : Fin 6 → ℤ) i ∧
    cmp (cyc c i) (.inl 1) (.inr k) = (![-1, -1, 1, 1, 1, 1] : Fin 6 → ℤ) i := by
  have h := hc i k
  refine ⟨sign_eq ?_, sign_eq ?_, sign_eq ?_⟩ <;> fin_cases i <;> simp [cyc] at h ⊢ <;> omega

/-- A set that no strong step enters: its members beat what they reach. -/
lemma beats_in {α S : Type*} [LinearOrder S] {d : α → α → S} {t : S} (A : Set α) {a g : α}
    (ha : a ∈ A) (hg : g ∉ A) (hin : ∀ p ∉ A, ∀ q ∈ A, d p q < t) (h : Reach d t a g) :
    Beats d a g := by
  refine ⟨t, h, fun hr => ?_⟩
  have key : ∀ q, Reach d t g q → q ∉ A := by
    intro q hq
    induction hq with
    | single h1 => exact fun hq => absurd h1.2 (not_le.2 (hin _ hg _ hq))
    | tail _ h1 ih => exact fun hq => absurd h1.2 (not_le.2 (hin _ ih _ hq))
  exact key a hr ha

lemma not_winner_of_beats {α S : Type*} [LinearOrder S] {d : α → α → S} {a g : α}
    (h : Beats d a g) : ¬ Winner d g := fun hw => hw a h

/-- The heads of the lists of strengths in a cycle x > y > z > x with clones in the
    place of x: p, q and r are the comparisons of the first voter for y over z, a
    clone over y and z over a clone. -/
structure Heads (d : Fin 2 ⊕ X → Fin 2 ⊕ X → List ℤ) (p q r : ℤ) : Prop where
  yz : ∃ l, d (.inl 0) (.inl 1) = 2 :: p :: l
  ky : ∀ k, ∃ l, d (.inr k) (.inl 0) = 2 :: q :: l
  zk : ∀ k, ∃ l, d (.inl 1) (.inr k) = 2 :: r :: l
  zy : ∃ l, d (.inl 1) (.inl 0) = -2 :: l
  yk : ∀ k, ∃ l, d (.inl 0) (.inr k) = -2 :: l
  kz : ∀ k, ∃ l, d (.inr k) (.inl 1) = -2 :: l
  kk : ∀ k m, ∃ l, d (.inr k) (.inr m) = 0 :: l
  same : ∀ k m, d (.inl 1) (.inr k) = d (.inl 1) (.inr m)

variable {d : Fin 2 ⊕ X → Fin 2 ⊕ X → List ℤ}

omit [Fintype X] in
lemma win_y (h : Heads d 1 (-1) 1) (g : Fin 2 ⊕ X) : Winner d g ↔ g = .inl 0 := by
  obtain ⟨l₁, e₁⟩ := h.yz
  obtain ⟨l₂, e₂⟩ := h.zy
  have hin : ∀ t l, t = 2 :: (1 : ℤ) :: l → ∀ p ∉ ({.inl 0} : Set (Fin 2 ⊕ X)),
      ∀ q ∈ ({.inl 0} : Set (Fin 2 ⊕ X)), d p q < t := by
    rintro t l rfl p hp q rfl
    rcases p with p | k
    · fin_cases p
      · exact absurd rfl hp
      · show d (.inl 1) (.inl 0) < _
        rw [e₂]; simp [List.cons_lt_cons_iff]
    · obtain ⟨l₃, e₃⟩ := h.ky k
      rw [e₃]; simp [List.cons_lt_cons_iff]
  have s1 : Step d (d (.inl 0) (.inl 1)) (.inl 0) (.inl 1) := ⟨by simp, le_rfl⟩
  refine SchulzeRule.single_of_beats (fun g hg => ?_) g
  rcases g with g | k
  · fin_cases g
    · exact absurd rfl hg
    · exact beats_in {.inl 0} rfl hg (hin _ _ e₁) (TransGen.single s1)
  · obtain ⟨l₃, e₃⟩ := h.zk k
    rcases le_total (d (.inl 0) (.inl 1)) (d (.inl 1) (.inr k)) with h1 | h1
    · exact beats_in {.inl 0} rfl hg (hin _ _ e₁) (TransGen.tail (TransGen.single s1) ⟨by simp, h1⟩)
    · exact beats_in {.inl 0} rfl hg (hin _ _ e₃)
        (TransGen.tail (TransGen.single ⟨by simp, h1⟩) ⟨by simp, le_rfl⟩)

omit [Fintype X] in
lemma win_z [Nonempty X] (h : Heads d (-1) 1 1) (g : Fin 2 ⊕ X) : Winner d g ↔ g = .inl 1 := by
  obtain ⟨l₁, e₁⟩ := h.yz
  have hin : ∀ t l, t = 2 :: (1 : ℤ) :: l → ∀ p ∉ ({.inl 1} : Set (Fin 2 ⊕ X)),
      ∀ q ∈ ({.inl 1} : Set (Fin 2 ⊕ X)), d p q < t := by
    rintro t l rfl p hp q rfl
    rcases p with p | k
    · fin_cases p
      · show d (.inl 0) (.inl 1) < _
        rw [e₁]; simp [List.cons_lt_cons_iff]
      · exact absurd rfl hp
    · obtain ⟨l₃, e₃⟩ := h.kz k
      rw [e₃]; simp [List.cons_lt_cons_iff]
  refine SchulzeRule.single_of_beats (fun g hg => ?_) g
  rcases g with g | k
  · fin_cases g
    · let k : X := Classical.arbitrary X
      obtain ⟨l₂, e₂⟩ := h.zk k
      obtain ⟨l₃, e₃⟩ := h.ky k
      rcases le_total (d (.inl 1) (.inr k)) (d (.inr k) (.inl 0)) with h1 | h1
      · exact beats_in {.inl 1} rfl hg (hin _ _ e₂)
          (TransGen.tail (TransGen.single (b := .inr k) ⟨by simp, le_rfl⟩) ⟨by simp, h1⟩)
      · exact beats_in {.inl 1} rfl hg (hin _ _ e₃)
          (TransGen.tail (TransGen.single (b := .inr k) ⟨by simp, h1⟩) ⟨by simp, le_rfl⟩)
    · exact absurd rfl hg
  · obtain ⟨l₂, e₂⟩ := h.zk k
    exact beats_in {.inl 1} rfl hg (hin _ _ e₂) (TransGen.single ⟨by simp, le_rfl⟩)

omit [Fintype X] in
/-- If the clones come first with the first voter, all of them remain, however
    the later voters order them. -/
lemma win_clones [Nonempty X] (h : Heads d 1 1 (-1)) (g : Fin 2 ⊕ X) :
    Winner d g ↔ ∃ k, g = .inr k := by
  obtain ⟨l₁, e₁⟩ := h.yz
  have hin : ∀ t l, t = 2 :: (1 : ℤ) :: l → ∀ p ∉ Set.range (Sum.inr : X → Fin 2 ⊕ X),
      ∀ q ∈ Set.range (Sum.inr : X → Fin 2 ⊕ X), d p q < t := by
    rintro t l rfl p hp _ ⟨k, rfl⟩
    rcases p with p | k'
    · fin_cases p
      · show d (.inl 0) (.inr k) < _
        obtain ⟨l₃, e₃⟩ := h.yk k
        rw [e₃]; simp [List.cons_lt_cons_iff]
      · show d (.inl 1) (.inr k) < _
        obtain ⟨l₃, e₃⟩ := h.zk k
        rw [e₃]; simp [List.cons_lt_cons_iff]
    · exact absurd ⟨k', rfl⟩ hp
  have b0 : ∀ k, Beats d (.inr k) (.inl 0) := fun k => by
    obtain ⟨l₂, e₂⟩ := h.ky k
    exact beats_in (Set.range Sum.inr) ⟨k, rfl⟩ (by simp) (hin _ _ e₂) (TransGen.single ⟨by simp, le_rfl⟩)
  have b1 : ∀ k, Beats d (.inr k) (.inl 1) := fun k => by
    obtain ⟨l₂, e₂⟩ := h.ky k
    rcases le_total (d (.inr k) (.inl 0)) (d (.inl 0) (.inl 1)) with h1 | h1
    · exact beats_in (Set.range Sum.inr) ⟨k, rfl⟩ (by simp) (hin _ _ e₂)
        (TransGen.tail (TransGen.single (b := .inl 0) ⟨by simp, le_rfl⟩) ⟨by simp, h1⟩)
    · exact beats_in (Set.range Sum.inr) ⟨k, rfl⟩ (by simp) (hin _ _ e₁)
        (TransGen.tail (TransGen.single (b := .inl 0) ⟨by simp, h1⟩) ⟨by simp, le_rfl⟩)
  have k₀ : X := Classical.arbitrary X
  constructor
  · intro hw
    rcases g with g | k
    · fin_cases g
      · exact absurd (b0 k₀) (hw _)
      · exact absurd (b1 k₀) (hw _)
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩ v hv
    rcases v with v | m
    · fin_cases v
      · exact Schulze.beats_irrefl d _ (Schulze.beats_trans hv (b0 k))
      · exact Schulze.beats_irrefl d _ (Schulze.beats_trans hv (b1 k))
    · -- two clones: every step into k is at most that from z, and the cycle is as strong
      obtain ⟨t, h1, h2⟩ := hv
      obtain ⟨l₂, e₂⟩ := h.ky k
      obtain ⟨l₃, e₃⟩ := h.zk k
      have ht : t ≤ d (.inl 1) (.inr k) := by
        obtain ⟨c, -, h3⟩ := TransGen.tail'_iff.1 h1
        refine h3.2.trans ?_
        rcases c with c | c
        · fin_cases c
          · show d (.inl 0) (.inr k) ≤ _
            obtain ⟨l₄, e₄⟩ := h.yk k
            rw [e₄, e₃]; exact le_of_lt (by simp [List.cons_lt_cons_iff])
          · exact le_rfl
        · obtain ⟨l₄, e₄⟩ := h.kk c k
          rw [e₄, e₃]; exact le_of_lt (by simp [List.cons_lt_cons_iff])
      refine h2 (TransGen.tail (TransGen.tail (TransGen.single (b := .inl 0) ⟨by simp, ?_⟩)
        (c := .inl 1) ⟨by simp, ?_⟩) ⟨by simp, ?_⟩)
      · refine ht.trans ?_
        rw [e₂, e₃]; exact le_of_lt (by simp [List.cons_lt_cons_iff])
      · refine ht.trans ?_
        rw [e₁, e₃]; exact le_of_lt (by simp [List.cons_lt_cons_iff])
      · exact ht.trans (h.same k m).le

omit [Fintype X] in
/-- The lists of the profile have these heads. -/
lemma heads [Nonempty X] (hc : ∀ i k, 0 ≤ c i k ∧ c i k < 10)
    (hM : ∀ k l, marg (cyc c) (.inr k) (.inr l) = 0) (i : Fin 6) (s : List (Fin 6)) :
    Heads (strength (cyc c) (i :: s)) ((![1, 1, 1, 1, -1, -1] : Fin 6 → ℤ) i)
      ((![1, 1, -1, -1, 1, 1] : Fin 6 → ℤ) i) ((![-1, -1, 1, 1, 1, 1] : Fin 6 → ℤ) i) := by
  have h := fun j k => cmps c hc j k
  have k₀ : X := Classical.arbitrary X
  have m1 : marg (cyc c) (.inl 0) (.inl 1) = 2 := by
    simp only [marg, fun j => (h j k₀).1]; decide
  have m2 : ∀ k, marg (cyc c) (.inr k) (.inl 0) = 2 := fun k => by
    simp only [marg, fun j => (h j k).2.1]; decide
  have m3 : ∀ k, marg (cyc c) (.inl 1) (.inr k) = 2 := fun k => by
    simp only [marg, fun j => (h j k).2.2]; decide
  have anti : ∀ u v, marg (cyc c) v u = - marg (cyc c) u v := fun u v => by
    simp only [marg, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun j _ => ProfileStrengths.cmp_swap _ _ _
  have e : ∀ u v, strength (cyc c) (i :: s) u v =
      marg (cyc c) u v :: cmp (cyc c i) u v :: s.map fun j => cmp (cyc c j) u v := fun _ _ => rfl
  exact ⟨⟨s.map fun j => cmp (cyc c j) (.inl 0) (.inl 1), by rw [e, m1, (h i k₀).1]⟩,
    fun k => ⟨s.map fun j => cmp (cyc c j) (.inr k) (.inl 0), by rw [e, m2, (h i k).2.1]⟩,
    fun k => ⟨s.map fun j => cmp (cyc c j) (.inl 1) (.inr k), by rw [e, m3, (h i k).2.2]⟩,
    ⟨(i :: s).map fun j => cmp (cyc c j) (.inl 1) (.inl 0), by
      rw [e, anti (.inl 0) (.inl 1), m1]; rfl⟩,
    fun k => ⟨(i :: s).map fun j => cmp (cyc c j) (.inl 0) (.inr k), by
      rw [e, anti (.inr k) (.inl 0), m2]; rfl⟩,
    fun k => ⟨(i :: s).map fun j => cmp (cyc c j) (.inr k) (.inl 1), by
      rw [e, anti (.inl 1) (.inr k), m3]; rfl⟩,
    fun k l => ⟨(i :: s).map fun j => cmp (cyc c j) (.inr k) (.inr l), by rw [e, hM]; rfl⟩,
    fun k l => by
      rw [e, e, m3, m3, (h i k).2.2, (h i l).2.2]
      congr 2
      exact List.map_congr_left fun j _ => by rw [(h j k).2.2, (h j l).2.2]⟩

/-- **Sharing equally is not independent of clones.** In the cycle with n clones
    in the place of x, each order of two clones cast by half of the voters, every
    clone has the probability 1/(3n). -/
theorem share_clone [Nonempty X] (hc : ∀ i k, 0 ≤ c i k ∧ c i k < 10)
    (hM : ∀ k l, marg (cyc c) (.inr k) (.inr l) = 0) (k : X) :
    shareRule (cyc c) (.inr k) = 1 / (3 * (Fintype.card X : ℝ)) := by
  classical
  have hcard : (univ.filter fun g : Fin 2 ⊕ X => ∃ k, g = .inr k).card = Fintype.card X := by
    have : (univ.filter fun g : Fin 2 ⊕ X => ∃ k, g = .inr k) =
        (univ : Finset X).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext g; simp [eq_comm]
    rw [this, card_map, card_univ]
  -- the share of the clone k, by the first voter
  have hs : ∀ (i : Fin 6) s, share (strength (cyc c) (i :: s)) (.inr k) =
      if i.val < 2 then 1 / (Fintype.card X : ℝ) else 0 := by
    intro i s
    have h := heads c hc hM i s
    unfold share
    by_cases hi : i.val < 2
    · have h' : Heads (strength (cyc c) (i :: s)) 1 1 (-1) := by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> exact h
      simp only [win_clones h', hi, ite_true]
      rw [ite_eq_left ⟨k, rfl⟩, hcard]
    · rw [ite_eq_right hi]
      by_cases hi' : i.val < 4
      · have h' : Heads (strength (cyc c) (i :: s)) 1 (-1) 1 := by
          have : i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl <;> exact h
        simp [win_y h']
      · have h' : Heads (strength (cyc c) (i :: s)) (-1) 1 1 := by
          have : i = 4 ∨ i = 5 := by omega
          rcases this with rfl | rfl <;> exact h
        simp [win_z h']
  let ev : (Fin 2 ⊕ X → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (.inr k)
  show ev (shareRule (cyc c)) = _
  unfold shareRule
  rw [DrawnVoters.E_map, DrawnVoters.E_ne _ univ_nonempty.ne_empty]
  have h1 : ∀ i : Fin 6, DrawnVoters.E (fun _ => (1 : ℝ)) (univ.erase i)
      (fun s => ev (share (strength (cyc c) (i :: s)))) =
      if i.val < 2 then 1 / (Fintype.card X : ℝ) else 0 := fun i => by
    rw [show (fun s => ev (share (strength (cyc c) (i :: s)))) = fun _ =>
      if i.val < 2 then 1 / (Fintype.card X : ℝ) else 0 from funext fun s => hs i s]
    exact DrawnVoters.E_const _ _ _ fun _ _ => one_pos
  simp only [h1]
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Fin.sum_univ_succ]
  field_simp
  norm_num

/-- The clones a and a′, ordered each way by one voter of each kind. -/
def c₂ (i : Fin 6) (k : Fin 2) : ℤ := if i.val % 2 = k.val then 1 else 0

/-- The same with a replaced by two clones a and a″, which half of the voters
    order each way; the clones are a, a′ and a″. -/
def c₃ (i : Fin 6) (k : Fin 3) : ℤ :=
  if i.val % 2 = 0 then ![2, 1, 3] k else ![2, 3, 1] k

/-- **The example of Section 9**: the clone a′ has 1/6, and 1/9 once a is replaced
    by two clones. -/
theorem share_example : shareRule (cyc c₂) (.inr 1) = 1 / 6 ∧
    shareRule (cyc c₃) (.inr 1) = 1 / 9 := by
  constructor
  · rw [share_clone c₂ (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [share_clone c₃ (by decide +kernel) (by decide +kernel)]; norm_num

end Share

end TieExamples
