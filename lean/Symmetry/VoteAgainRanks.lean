/-
  Propositions 16 and 17 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9) for rankings with
  equal ranks: the voters vote again in turn.

  Setting. Ballots are levels (`ProfileStrengths.cmp`), voters have positive
  weights, margins are `CloneTreeRules.margW`. `lm G R` is the limit of the
  maximal lotteries of G with the ballots R added at nested weights
  (`ManyWeights.Fl`), the last added first in the list; `lmL` the same for lists.

  The limit.
  * `lm_tendsto`, `lm_max`: it exists and is a maximal lottery of G, if one added
    ballot is invertible among every even set, such as a strict ranking.
  * `lm_curve`: with the weights ε, ε^N, ε^(N²), … it is the same for every large
    N.
  * `lm_dup`, `lmL_dup`: a ballot that comes up again changes nothing.
  * `lm_first`: the limit with r added first is the limit, as the weight of r
    tends to zero, of the limits at the profile with r added.
  * `lm_strict_first`: if the first ballot is a strict ranking, the later ones do
    not matter.

  The rule.
  * `vaRule`: the voters drawn in turn, each once, and last an order drawn along
    the tree of clone sets (`CloneTreeRules.treeOf`). `vaRule_eq_ballots`: this is
    the form that draws the ballots by their shares until each has come up.
  * `vaRule_max` (Proposition 16): it is a maximal lottery, so the unique one
    where there is one. Condition 2′ then is `MaximalLotteries.prop9`.
  * `vaRule_strict`, with `inv_strict` (Proposition 16): on strict rankings it is
    the third rule of Proposition 15.
  * `prop16_clones` (Proposition 16, condition 1′), with the exception as in
    `CloneTree.Distinguished`.
  * `prop17a`, `prop17b` (Proposition 17). In the proof of (a),
    by `lm_first` the limit at the profile with r raised is the limit with
    r added first, by `lm_dup` the voter r may then be left out of the draw, and
    the order of the other voters is as if r had not been there (`E_erase`). No
    induction over the ballots that have come up is needed.

  That best first and worst last fail the equation of Proposition 17 at the tie
  between two cycles is in `TieExamples.lean`.
-/

module

public import Mathlib
public import Symmetry.ManyWeights
public import Symmetry.CloneTreeRules

@[expose] public section

open Finset Filter Topology

namespace VoteAgainRanks

open ClonesMaximal MaximalLotteries ManyWeights
open VoteAgain (EvenInv)

/-! ### The limit for ballots added in turn -/

section Limit

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The margins G with the ballots R i added at the weights ε i. -/
def add (G : α → α → ℝ) (R : Fin k → α → α → ℝ) (ε : Fin k → ℝ) : α → α → ℝ :=
  fun x y => G x y + ∑ i, ε i * R i x y

/-- The same as polynomials in the weights. -/
noncomputable def addP (G : α → α → ℝ) (R : Fin k → α → α → ℝ) :
    α → α → MvPolynomial (Fin k) ℝ :=
  fun x y => MvPolynomial.C (G x y) + ∑ i, MvPolynomial.X i * MvPolynomial.C (R i x y)

omit [Fintype α] [DecidableEq α] in
lemma Mm_addP (G : α → α → ℝ) (R : Fin k → α → α → ℝ) (ε : Fin k → ℝ) :
    Mm (addP G R) ε = add G R ε := by
  funext x y; simp [Mm, addP, add]

omit [Fintype α] [DecidableEq α] in
lemma skew_add {G : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G) (hR : ∀ i, Skew (R i))
    (ε : Fin k → ℝ) : Skew (add G R ε) := fun x y => by
  simp only [add, hG x y, hR _ x y, mul_neg, sum_neg_distrib]; ring

omit [Fintype α] in
/-- If one of the ballots is invertible among every even set, the determinants of
    the enlarged margins are not the zero polynomial. -/
lemma det_addP {G : α → α → ℝ} {R : Fin k → α → α → ℝ} {i : Fin k} (hi : EvenInv (R i))
    (S : Finset α) (hS : Even S.card) : (subM (addP G R) S).det ≠ 0 := by
  intro h0
  have h1 := VoteAgain.evenInvP_lin (G := G) hi S hS
  obtain ⟨t, ht⟩ := (VoteAgain.eventually_ne h1).exists
  rw [VoteAgain.eval_det_subP, VoteAgain.Mp_lin] at ht
  apply ht
  have h2 := congrArg (MvPolynomial.eval (Pi.single i t : Fin k → ℝ)) h0
  rw [eval_det_subM, Mm_addP, map_zero] at h2
  rw [← h2]
  congr 2
  funext x y
  simp [add, VoteAgain.M, Pi.single_apply]

/-- A maximal lottery of the enlarged margins. -/
noncomputable def path (G : α → α → ℝ) (R : Fin k → α → α → ℝ) (ε : Fin k → ℝ) : α → ℝ := by
  classical
  exact if h : ∃ π, IsMaxL (add G R ε) π then h.choose else 0

omit [DecidableEq α] in
lemma path_spec [Nonempty α] {G : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G)
    (hR : ∀ i, Skew (R i)) (ε : Fin k → ℝ) : IsMaxL (add G R ε) (path G R ε) := by
  have h := exists_maxL (skew_add hG hR ε)
  rw [path, dite_eq_left h]
  exact h.choose_spec

/-- **The limit** of the maximal lotteries, each weight infinitely small against
    the one before. The ballots are listed with the last added first. -/
noncomputable def lm (G : α → α → ℝ) (R : Fin k → α → α → ℝ) : α → ℝ := limUnder (Fl k) (path G R)

/-- Every way of letting the weights tend to zero that gives polynomials up to
    some degree the signs of nested weights leads to this limit. -/
theorem lm_spec [Nonempty α] {G : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G)
    (hR : ∀ i, Skew (R i)) {i : Fin k} (hi : EvenInv (R i)) :
    ∃ D : ℕ, ∀ {β : Type} {F : Filter β} {e : β → Fin k → ℝ} {π : β → α → ℝ},
      Follow D (F.map e) → (∀ᶠ b in F, IsMaxL (add G R (e b)) (π b)) →
        Tendsto π F (𝓝 (lm G R)) := by
  obtain ⟨L, D, h⟩ := exists_limitM (P := addP G R)
    (fun ε => by rw [Mm_addP]; exact skew_add hG hR ε) (det_addP hi)
  simp only [Mm_addP] at h
  have h1 : Tendsto (path G R) (Fl k) (𝓝 L) :=
    h (e := id) (by rw [Filter.map_id]; exact follow_self D)
      (Eventually.of_forall fun ε => path_spec hG hR ε)
  have e : lm G R = L := h1.limUnder_eq
  exact ⟨D, fun hF hπ => by rw [e]; exact h hF hπ⟩

/-- Along nested weights. -/
theorem lm_tendsto [Nonempty α] {G : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G)
    (hR : ∀ i, Skew (R i)) {i : Fin k} (hi : EvenInv (R i)) {π : (Fin k → ℝ) → α → ℝ}
    (hπ : ∀ᶠ ε in Fl k, IsMaxL (add G R ε) (π ε)) : Tendsto π (Fl k) (𝓝 (lm G R)) := by
  obtain ⟨D, h⟩ := lm_spec hG hR hi
  exact h (e := id) (by rw [Filter.map_id]; exact follow_self D) hπ

/-- **The exponents do not matter.** For every large enough N the maximal lottery
    with the weights ε, ε^N, ε^(N²), … tends to the same limit. -/
theorem lm_curve [Nonempty α] {G : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G)
    (hR : ∀ i, Skew (R i)) {i : Fin k} (hi : EvenInv (R i)) :
    ∃ D : ℕ, ∀ N > D, ∀ π : ℝ → α → ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMaxL (add G R (curve N k ε)) (π ε)) →
        Tendsto π (𝓝[>] 0) (𝓝 (lm G R)) := by
  obtain ⟨D, h⟩ := lm_spec hG hR hi
  exact ⟨D, fun N hN π hπ => h (follow_curve hN) hπ⟩

lemma Fl_le : ∀ k, Tendsto (fun ε : Fin k → ℝ => ε) (Fl k) (𝓝 0)
  | 0 => tendsto_pi_nhds.2 fun i => i.elim0
  | k + 1 => by
    refine tendsto_pi_nhds.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · intro U hU
      rw [Filter.mem_map]
      refine ev_succ.2 (Eventually.of_forall fun ε => ?_)
      have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ U := nhdsWithin_le_nhds hU
      simpa using this
    · intro U hU
      rw [Filter.mem_map]
      have h1 := (tendsto_pi_nhds.1 (Fl_le k) j) hU
      refine ev_succ.2 ?_
      have h2 : ∀ᶠ ε in Fl k, ε j ∈ U := h1
      filter_upwards [h2] with ε hε
      exact Eventually.of_forall fun t => by simpa using hε

omit [DecidableEq α] in
/-- A limit of maximal lotteries is maximal for the limit of the margins. -/
lemma isMaxL_limit {β : Type*} {F : Filter β} [F.NeBot] {G : β → α → α → ℝ} {G₀ : α → α → ℝ}
    {π : β → α → ℝ} {L : α → ℝ} (hG : ∀ x y, Tendsto (fun b => G b x y) F (𝓝 (G₀ x y)))
    (hπ : Tendsto π F (𝓝 L)) (h : ∀ᶠ b in F, IsMaxL (G b) (π b)) : IsMaxL G₀ L := by
  have hc := tendsto_pi_nhds.1 hπ
  refine ⟨fun x => ge_of_tendsto (hc x) (h.mono fun _ h => h.1 x), ?_, fun y => ?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun x _ => hc x)
      (tendsto_const_nhds.congr' (h.mono fun _ h => h.2.1.symm))
  · exact ge_of_tendsto (tendsto_finsetSum _ fun x _ => (hc x).mul (hG x y))
      (h.mono fun _ h => h.2.2 y)

/-- **The limit is a maximal lottery of the profile.** -/
theorem lm_max [Nonempty α] {G : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G)
    (hR : ∀ i, Skew (R i)) {i : Fin k} (hi : EvenInv (R i)) : IsMaxL G (lm G R) := by
  refine isMaxL_limit (F := Fl k) (G := add G R) (fun x y => ?_)
    (lm_tendsto hG hR hi (Eventually.of_forall fun ε => path_spec hG hR ε))
    (Eventually.of_forall fun ε => path_spec hG hR ε)
  have h1 : Continuous fun ε : Fin k → ℝ => add G R ε x y := by unfold add; fun_prop
  have h2 := (h1.tendsto 0).comp (Fl_le k)
  have h3 : add G R 0 x y = G x y := by simp [add]
  rw [h3] at h2
  exact h2

/-! ### A ballot that comes up again -/

/-- The weights with the weight at j moved to the place i. -/
def move (j : Fin (k + 1)) (i : Fin k) (ε : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun l => ε (j.succAbove l) + if l = i then ε j else 0

/-- Adding a weight to one of the ballots added before it changes no sign. -/
lemma follow_move : ∀ {k : ℕ} (j : Fin (k + 1)) (i : Fin k), j ≤ i.castSucc → ∀ D,
    Follow D ((Fl (k + 1)).map (move j i)) := by
  intro k
  induction k with
  | zero => intro j i; exact i.elim0
  | succ k ih =>
    intro j i hji D p _ hp
    rw [eventually_map, ev_succ]
    refine Fin.cases (fun _ => ?_) (fun j' hji => ?_) j hji
    · -- the smallest weight is moved
      filter_upwards [hp] with ε hε
      have h1 : Continuous fun t : ℝ =>
          MvPolynomial.eval (move 0 i (Fin.cons t ε : Fin (k + 2) → ℝ)) p := by
        refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun l => ?_)
        simp only [move, Fin.zero_succAbove, Fin.cons_succ, Fin.cons_zero]
        split_ifs <;> fun_prop
      have h2 : MvPolynomial.eval (move 0 i (Fin.cons 0 ε : Fin (k + 2) → ℝ)) p =
          MvPolynomial.eval ε p := by
        congr 2
        funext l
        simp [move]
      have h3 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rw [h2] at h3
      exact h3.eventually (lt_mem_nhds hε)
    · -- the smallest weight stays
      obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i'.succ = i := Fin.exists_succ_eq.2 fun h => by
        rw [h] at hji
        exact absurd hji (by simp)
      have hji' : j' ≤ i'.castSucc := by
        simpa [Fin.le_def] using hji
      have hmv : ∀ (t : ℝ) (ε : Fin (k + 1) → ℝ), move j'.succ i'.succ (Fin.cons t ε : Fin (k + 2) → ℝ) =
          Fin.cons t (move j' i' ε) := by
        intro t ε
        funext l
        refine Fin.cases ?_ (fun l' => ?_) l
        · simp [move, Fin.succ_ne_zero, (Fin.succ_ne_zero i').symm]
        · simp [move, Fin.succ_succAbove_succ]
      have hp0 : p ≠ 0 := by
        rintro rfl
        obtain ⟨ε, hε⟩ := hp.exists
        simp at hε
      have hq : MvPolynomial.finSuccEquiv ℝ k p ≠ 0 := fun h => hp0 ((map_eq_zero_iff _
        (MvPolynomial.finSuccEquiv ℝ k).injective).1 h)
      obtain ⟨n, q', e, -, h0, -⟩ := split hq
      have hl : ∀ ε : Fin k → ℝ, Tendsto (fun t => (q'.map (MvPolynomial.eval ε)).eval t) (𝓝[>] 0)
          (𝓝 (MvPolynomial.eval ε (q'.coeff 0))) := by
        intro ε
        have h1 := ((q'.map (MvPolynomial.eval ε)).continuous.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
      have hpos : ∀ᶠ ε in Fl k, 0 < MvPolynomial.eval ε (q'.coeff 0) := by
        rcases sign_dec k _ h0 with h | h
        · exact h
        · exfalso
          rw [ev_succ] at hp
          obtain ⟨ε, h1, h2⟩ := (hp.and h).exists
          obtain ⟨t, h3, h4, h5⟩ := (h1.and (((hl ε).eventually (gt_mem_nhds h2)).and
            self_mem_nhdsWithin)).exists
          rw [eval_split e] at h3
          exact absurd h3 (mul_neg_of_pos_of_neg (pow_pos h5 n) h4).not_gt
      have h1 := ih j' i' hji' _ (q'.coeff 0) le_rfl hpos
      rw [eventually_map] at h1
      filter_upwards [h1] with ε hε
      filter_upwards [(hl _).eventually (lt_mem_nhds hε), self_mem_nhdsWithin] with t h2 h3
      rw [hmv, eval_split e]
      exact mul_pos (pow_pos h3 n) h2

/-- **A ballot that comes up again changes nothing.** -/
theorem lm_dup [Nonempty α] {G : α → α → ℝ} {R : Fin (k + 1) → α → α → ℝ} (hG : Skew G)
    (hR : ∀ i, Skew (R i)) (j : Fin (k + 1)) (i : Fin k) (hji : j ≤ i.castSucc)
    (he : R j = R (j.succAbove i)) {l : Fin k} (hl : EvenInv (R (j.succAbove l))) :
    lm G R = lm G fun l => R (j.succAbove l) := by
  obtain ⟨D, h⟩ := lm_spec (R := fun l => R (j.succAbove l)) hG (fun l => hR _) hl
  have h1 := h (e := move j i) (follow_move j i hji D) (π := path G R)
    (Eventually.of_forall fun ε => by
      have : add G (fun l => R (j.succAbove l)) (move j i ε) = add G R ε := by
        funext x y
        simp only [add, move, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
          ite_true]
        rw [Fin.sum_univ_succAbove _ j, he]
        ring
      rw [this]
      exact path_spec hG hR ε)
  exact tendsto_nhds_unique (lm_tendsto hG hR hl
    (Eventually.of_forall fun ε => path_spec hG hR ε)) h1

/-! ### The first ballot as a limit of its own -/

/-- Nested weights can be nested from the other end. -/
lemma ev_last : ∀ {k : ℕ} {p : (Fin (k + 1) → ℝ) → Prop},
    (∀ᶠ ε in Fl (k + 1), p ε) ↔ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in Fl k, p (Fin.snoc ε δ) := by
  intro k
  induction k with
  | zero =>
    intro p
    rw [ev_succ]
    have h1 : ∀ t : ℝ, (Fin.cons t (Fin.elim0 : Fin 0 → ℝ) : Fin 1 → ℝ) =
        Fin.snoc (Fin.elim0 : Fin 0 → ℝ) t := fun t => by
      funext i; fin_cases i; rfl
    simp only [Fl, eventually_pure, h1]
  | succ k ih =>
    intro p
    rw [ev_succ, ih]
    refine eventually_congr (Eventually.of_forall fun δ => ?_)
    rw [ev_succ]
    simp only [Fin.cons_snoc_eq_snoc_cons]

/-- **The first ballot.** The limit with r added first is the limit, as the
    weight of r tends to zero, of the limits at the profile with r added. -/
theorem lm_first [Nonempty α] {G r : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G)
    (hr : Skew r) (hR : ∀ i, Skew (R i)) {i : Fin k} (hi : EvenInv (R i)) :
    Tendsto (fun δ => lm (VoteAgain.M G r δ) R) (𝓝[>] 0) (𝓝 (lm G (Fin.snoc R r : Fin (k + 1) → _))) := by
  have hR' : ∀ j, Skew ((Fin.snoc R r : Fin (k + 1) → α → α → ℝ) j) := fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hr
    · simpa using hR j
  have hi' : EvenInv ((Fin.snoc R r : Fin (k + 1) → α → α → ℝ) i.castSucc) := by simpa using hi
  have hT := lm_tendsto hG hR' hi' (Eventually.of_forall fun ε => path_spec hG hR' ε)
  have hadd : ∀ ε δ, add G (Fin.snoc R r : Fin (k + 1) → α → α → ℝ) (Fin.snoc ε δ) =
      add (VoteAgain.M G r δ) R ε := by
    intro ε δ
    funext x y
    simp only [add, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, VoteAgain.M]
    ring
  intro U hU
  obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset hU
  have h1 : ∀ᶠ ε in Fl (k + 1), path G (Fin.snoc R r : Fin (k + 1) → α → α → ℝ) ε ∈ V := hT hV
  rw [ev_last] at h1
  rw [Filter.mem_map]
  filter_upwards [h1] with δ hδ
  refine hVU (hVc.mem_of_tendsto (lm_tendsto (VoteAgain.skew_M hG hr δ) hR hi
    (π := fun ε => path G (Fin.snoc R r : Fin (k + 1) → α → α → ℝ) (Fin.snoc ε δ))
    (Eventually.of_forall fun ε => ?_)) hδ)
  rw [← hadd]
  exact path_spec hG hR' _

/-- If the first ballot is invertible among every even set, such as a strict
    ranking, the later ones do not matter: the limit is that of
    `VoteAgain.again` (Proposition 15 (b)). -/
theorem lm_strict_first [Nonempty α] {G r : α → α → ℝ} {R : Fin k → α → α → ℝ} (hG : Skew G)
    (hr : Skew r) (hR : ∀ i, Skew (R i)) {i : Fin k} (hi : EvenInv (R i)) (hinv : EvenInv r) :
    lm G (Fin.snoc R r : Fin (k + 1) → _) = VoteAgain.again G r :=
  tendsto_nhds_unique (lm_first hG hr hR hi) ((VoteAgain.again_spec hG hr hinv).2 tendsto_id
    (Eventually.of_forall fun δ => lm_max (VoteAgain.skew_M hG hr δ) hR hi))

end Limit

/-! ### Lists of ballots -/

section Lists

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The limit for a list of ballots, the last added first. -/
noncomputable def lmL (G : α → α → ℝ) (l : List (α → α → ℝ)) : α → ℝ := lm G l.get

omit [DecidableEq α] in
lemma lmL_ofFn (G : α → α → ℝ) {k : ℕ} (R : Fin k → α → α → ℝ) : lmL G (List.ofFn R) = lm G R := by
  have key : ∀ (l : List (α → α → ℝ)) (h : l.length = k), (∀ i : Fin k, l.get (i.cast h.symm) = R i) →
      lm G l.get = lm G R := by
    intro l h hl
    subst h
    congr 1
    funext i
    exact hl i
  exact key _ List.length_ofFn fun i => by simp

/-- Skew ballots, one of them invertible among every even set. -/
def Ok (l : List (α → α → ℝ)) : Prop := (∀ R ∈ l, Skew R) ∧ ∃ R ∈ l, EvenInv R

lemma lmL_max [Nonempty α] {G : α → α → ℝ} (hG : Skew G) {l : List (α → α → ℝ)} (hl : Ok l) :
    IsMaxL G (lmL G l) := by
  obtain ⟨R, hR, hi⟩ := hl.2
  obtain ⟨i, rfl⟩ := List.get_of_mem hR
  exact lm_max hG (fun i => hl.1 _ (List.get_mem l i)) hi

lemma lmL_first [Nonempty α] {G r : α → α → ℝ} (hG : Skew G) (hr : Skew r)
    {l : List (α → α → ℝ)} (hl : Ok l) :
    Tendsto (fun δ => lmL (VoteAgain.M G r δ) l) (𝓝[>] 0) (𝓝 (lmL G (l ++ [r]))) := by
  obtain ⟨R, hR, hi⟩ := hl.2
  obtain ⟨i, rfl⟩ := List.get_of_mem hR
  have h := lm_first hG hr (fun i => hl.1 _ (List.get_mem l i)) hi
  have e : List.ofFn (Fin.snoc l.get r : Fin (l.length + 1) → α → α → ℝ) = l ++ [r] := by
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]
  rw [← lmL_ofFn, e] at h
  exact h

lemma lmL_strict_first [Nonempty α] {G r : α → α → ℝ} (hG : Skew G) (hr : Skew r)
    (hinv : EvenInv r) {l : List (α → α → ℝ)} (hl : Ok l) :
    lmL G (l ++ [r]) = VoteAgain.again G r :=
  tendsto_nhds_unique (lmL_first hG hr hl) ((VoteAgain.again_spec hG hr hinv).2 tendsto_id
    (Eventually.of_forall fun δ => lmL_max (VoteAgain.skew_M hG hr δ) hl))

/-- A ballot that has been added before may be left out. -/
lemma lmL_dup [Nonempty α] {G : α → α → ℝ} (hG : Skew G) {A B : List (α → α → ℝ)}
    {r : α → α → ℝ} (hr : r ∈ B) (hl : Ok (A ++ B)) : lmL G (A ++ r :: B) = lmL G (A ++ B) := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hr
  set l := A ++ B with hldef
  have hAl : A.length ≤ l.length := by simp [l]
  let j : Fin (l.length + 1) := ⟨A.length, by omega⟩
  let R : Fin (l.length + 1) → α → α → ℝ := j.insertNth B[n] l.get
  have hins : ∀ m : Fin l.length, R (j.succAbove m) = l.get m := fun m => by simp [R]
  have hRj : R j = B[n] := by simp [R]
  let i : Fin l.length := ⟨A.length + n, by simp [l]; omega⟩
  have hi : l.get i = B[n] := by simp [l, i]
  have e : List.ofFn R = A ++ B[n] :: B := by
    refine List.ext_getElem (by simp [l]; omega) fun m h1 h2 => ?_
    rw [List.getElem_ofFn]
    rcases lt_trichotomy m A.length with h | h | h
    · have hm : m < l.length := by omega
      have e1 : (⟨m, by simpa using h1⟩ : Fin (l.length + 1)) = j.succAbove ⟨m, hm⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def, j] using h)]
        rfl
      rw [e1, hins]
      simp [l, List.getElem_append_left h]
    · subst h
      have e1 : (⟨A.length, by simpa using h1⟩ : Fin (l.length + 1)) = j := rfl
      rw [e1, hRj]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hm : m < l.length := by simpa using h1
      have e1 : (⟨m + 1, by simpa using h1⟩ : Fin (l.length + 1)) = j.succAbove ⟨m, hm⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j]; omega)]
        rfl
      rw [e1, hins]
      have h3 : A.length ≤ m := by omega
      simp only [List.get_eq_getElem, l]
      rw [List.getElem_append_right h3, List.getElem_append_right (by omega)]
      have : m + 1 - A.length = (m - A.length) + 1 := by omega
      simp [this]
  have hRs : ∀ m, Skew (R m) := by
    intro m
    refine Fin.succAboveCases j ?_ (fun m => ?_) m
    · rw [hRj]; exact hl.1 _ (List.mem_append_right _ (List.getElem_mem hn))
    · rw [hins]; exact hl.1 _ (List.get_mem l m)
  obtain ⟨T, hT, hTi⟩ := hl.2
  obtain ⟨t, rfl⟩ := List.get_of_mem hT
  have h := lm_dup hG hRs j i (by simp [Fin.le_def, j, i]) (by rw [hRj, hins, hi])
    (l := t) (by rw [hins]; exact hTi)
  rw [← lmL_ofFn, e] at h
  rw [h]
  simp only [hins]
  rfl

end Lists

/-! ### The rule -/

section Rule

open ProfileStrengths (IsClones)
open CloneOrder (Tr leaves)
open CloneTreeRules (margW margW_skew treeOf dec_treeOf leaves_treeOf)
open VoteAgain (bump)

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The margins of one ballot given by levels. -/
def cR (f : α → ℤ) (x y : α) : ℝ := (ProfileStrengths.cmp f x y : ℝ)

omit [Fintype α] [DecidableEq α] in
lemma skew_cR (f : α → ℤ) : Skew (cR f) := fun x y => by
  unfold cR; rw [ProfileStrengths.cmp_swap]; push_cast; ring

/-- The margins of an order of the candidates. -/
def ordR (o : List α) : α → α → ℝ := VoteAgain.ballotR (RankedPairsRule.pos o)

omit [Fintype α] in
lemma ordR_inv {o : List α} (ho : ∀ a, a ∈ o) : EvenInv (ordR o) :=
  VoteAgain.evenInv_ballotR fun a _ h => (List.idxOf_inj (ho a)).1 h

/-- The ballots of the voters s, drawn in this order, and of the order o, the last
    added first. -/
def ballots (o : List α) (l : List (α → ℤ)) : List (α → α → ℝ) := ordR o :: (l.map cR).reverse

omit [Fintype α] in
lemma ok_ballots {o : List α} (ho : ∀ a, a ∈ o) (l : List (α → ℤ)) : Ok (ballots o l) := by
  refine ⟨fun R hR => ?_, ordR o, List.mem_cons_self, ordR_inv ho⟩
  rcases List.mem_cons.1 hR with rfl | hR
  · exact VoteAgain.skew_ballotR _
  · obtain ⟨f, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hR)
    exact skew_cR f

/-- The average over the orders drawn along a tree, once the ballots l have been
    added in turn. -/
noncomputable def avgO (t : Tr α) (G : α → α → ℝ) (l : List (α → ℤ)) : α → ℝ :=
  CloneOrder.E (CloneOrder.dist t) fun o => lmL G (ballots o l)

/-- **The rule of Proposition 16**: the voters, drawn in turn, vote again, each
    with a weight infinitely small against the one before, and last an order
    drawn along the tree of clone sets. -/
noncomputable def vaRule [Nonempty α] (w : ι → ℝ) (b : ι → α → ℤ) : α → ℝ :=
  DrawnVoters.E w univ fun s => avgO (treeOf b) (margW w b) (s.map b)

/-! #### It is a maximal lottery -/

omit [Fintype α] [DecidableEq α] in
lemma dist_nonneg : ∀ t : Tr α, ∀ p ∈ CloneOrder.dist t, 0 ≤ p.1 := by
  have hseq : ∀ ds : List (CloneOrder.Dist α), (∀ d ∈ ds, ∀ p ∈ d, 0 ≤ p.1) →
      ∀ p ∈ CloneOrder.seqD ds, 0 ≤ p.1 := by
    intro ds
    induction ds with
    | nil => intro _ p hp; simp [CloneOrder.seqD] at hp; simp [hp]
    | cons d ds ih =>
      intro h p hp
      simp only [CloneOrder.seqD, CloneOrder.prod, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨a, ha, c, hc, rfl⟩ := hp
      exact mul_nonneg (h d (by simp) a ha) (ih (fun e he => h e (by simp [he])) c hc)
  have hsc : ∀ (c : ℝ) (d : CloneOrder.Dist α), 0 ≤ c → (∀ p ∈ d, 0 ≤ p.1) →
      ∀ p ∈ CloneOrder.scale c d, 0 ≤ p.1 := by
    intro c d hc h p hp
    simp only [CloneOrder.scale, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact mul_nonneg hc (h q hq)
  refine CloneOrder.Tr.ind (fun a p hp => ?_) fun k cs ih => ?_
  · simp [CloneOrder.dist] at hp; simp [hp]
  have hds : ∀ d ∈ cs.map CloneOrder.dist, ∀ p ∈ d, 0 ≤ p.1 := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    exact ih c hc
  cases k with
  | perm =>
    rw [CloneOrder.dist_perm, CloneOrder.permD]
    intro p hp
    obtain ⟨l, hl, hp⟩ := List.mem_flatMap.1 hp
    exact hsc _ _ (by positivity) (hseq l fun d hd =>
      hds d ((List.mem_permutations.1 hl).subset hd)) p hp
  | line =>
    rw [CloneOrder.dist_line, CloneOrder.lineD]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hsc _ _ (by norm_num) (hseq _ hds) p hp
    · exact hsc _ _ (by norm_num) (hseq _ fun d hd => hds d (List.mem_reverse.1 hd)) p hp

omit [DecidableEq α] in
/-- The maximal lotteries form a convex set. -/
lemma convex_max (G : α → α → ℝ) : Convex ℝ {π | IsMaxL G π} := by
  intro p hp q hq a c ha hc hac
  refine ⟨fun x => ?_, ?_, fun y => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hc (hq.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2.1,
      hq.2.1, mul_one, hac]
  · have e : ∑ x, (a • p + c • q) x * G x y = a * ∑ x, p x * G x y + c * ∑ x, q x * G x y := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact add_nonneg (mul_nonneg ha (hp.2.2 y)) (mul_nonneg hc (hq.2.2 y))

omit [Fintype α] [DecidableEq α] in
lemma E_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (d : CloneOrder.Dist α) (g : List α → M) :
    CloneOrder.E d g = ∑ i : Fin d.length, (d.get i).1 • g (d.get i).2 := by
  rw [CloneOrder.E, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n h1 h2 => by simp

omit [Fintype α] [DecidableEq α] in
lemma E_order_mem {M : Type*} [AddCommGroup M] [Module ℝ M] {K : Set M} (hK : Convex ℝ K)
    (t : Tr α) {g : List α → M} (hg : ∀ o, o.Perm (leaves t) → g o ∈ K) :
    CloneOrder.E (CloneOrder.dist t) g ∈ K := by
  have h1 : ∑ i : Fin (CloneOrder.dist t).length, ((CloneOrder.dist t).get i).1 = 1 := by
    have h := E_sum (CloneOrder.dist t) fun _ => (1 : ℝ)
    rw [CloneOrder.E_const, CloneOrder.mass_dist] at h
    simpa using h.symm
  rw [E_sum]
  exact hK.sum_mem (fun i _ => dist_nonneg t _ (List.get_mem _ i)) h1
    fun i _ => hg _ (CloneOrder.supp_dist t _ (List.get_mem _ i))

omit [Fintype ι] in
lemma E_mem {M : Type*} [AddCommGroup M] [Module ℝ M] {K : Set M} (hK : Convex ℝ K) (w : ι → ℝ) :
    ∀ (D : Finset ι) (g : List ι → M), (∀ i ∈ D, 0 < w i) → (∀ s, g s ∈ K) →
      DrawnVoters.E w D g ∈ K := by
  intro D
  induction h : D.card generalizing D with
  | zero => intro g _ hg; rw [card_eq_zero] at h; subst h; rw [DrawnVoters.E_empty]; exact hg _
  | succ n ih =>
    intro g hw hg
    have hD : D ≠ ∅ := fun h' => by simp [h'] at h
    have hW : 0 < ∑ e ∈ D, w e := sum_pos hw (nonempty_iff_ne_empty.2 hD)
    rw [DrawnVoters.E_ne w hD]
    refine hK.sum_mem (fun i hi => div_nonneg (hw i hi).le hW.le) ?_ fun i hi => ?_
    · rw [← sum_div, div_self hW.ne']
    · exact ih _ (by rw [card_erase_of_mem hi, h]; rfl) _
        (fun j hj => hw j (mem_of_mem_erase hj)) fun s => hg _

lemma avgO_max [Nonempty α] {G : α → α → ℝ} (hG : Skew G) {t : Tr α} (ht : ∀ c, c ∈ leaves t)
    (l : List (α → ℤ)) : IsMaxL G (avgO t G l) :=
  E_order_mem (convex_max G) t fun _ ho =>
    lmL_max hG (ok_ballots (fun a => ho.mem_iff.2 (ht a)) l)

/-- **Proposition 16, a maximal lottery.** So where the maximal lottery is unique
    the rule gives it. -/
theorem vaRule_max [Nonempty α] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (b : ι → α → ℤ) :
    IsMaxL (margW w b) (vaRule w b) :=
  E_mem (convex_max _) w univ _ (fun i _ => hw i) fun _ =>
    avgO_max (margW_skew w b) (leaves_treeOf b).2 _

/-! #### The first voter -/

omit [Fintype α] in
lemma ballots_first (o : List α) (f : α → ℤ) (l : List (α → ℤ)) :
    ballots o (f :: l) = ballots o l ++ [cR f] := by simp [ballots]

/-- The limit of the average when the weight of a ballot is raised a little. -/
lemma avgO_first [Nonempty α] {G : α → α → ℝ} (hG : Skew G) {t : Tr α} (ht : ∀ c, c ∈ leaves t)
    (f : α → ℤ) (l : List (α → ℤ)) :
    Tendsto (fun δ => avgO t (VoteAgain.M G (cR f) δ) l) (𝓝[>] 0) (𝓝 (avgO t G (f :: l))) := by
  simp only [avgO, E_sum, ballots_first]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_smul ?_ _
  have ho := CloneOrder.supp_dist t _ (List.get_mem (CloneOrder.dist t) i)
  exact lmL_first hG (skew_cR f) (ok_ballots (fun a => ho.mem_iff.2 (ht a)) l)

/-- A ballot that has come up may be left out later. -/
lemma avgO_dup [Nonempty α] {G : α → α → ℝ} (hG : Skew G) {t : Tr α} (ht : ∀ c, c ∈ leaves t)
    {A B : List (α → ℤ)} {f : α → ℤ} (hf : f ∈ A) : avgO t G (A ++ f :: B) = avgO t G (A ++ B) := by
  refine CloneOrder.E_congr fun p hp => ?_
  have ho := CloneOrder.supp_dist t p hp
  have hok := ok_ballots (fun a => ho.mem_iff.2 (ht a)) (A ++ B)
  have e1 : ballots p.2 (A ++ B) = (ordR p.2 :: (B.map cR).reverse) ++ (A.map cR).reverse := by
    simp [ballots]
  have e2 : ballots p.2 (A ++ f :: B) =
      (ordR p.2 :: (B.map cR).reverse) ++ cR f :: (A.map cR).reverse := by
    simp [ballots]
  rw [e1] at hok ⊢
  rw [e2]
  exact lmL_dup hG (List.mem_reverse.2 (List.mem_map_of_mem hf)) hok

/-- **Proposition 16, strict rankings.** If every ballot is a strict ranking, the
    rule is the third rule of Proposition 15. -/
theorem vaRule_strict [Nonempty α] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {b : ι → α → ℤ}
    (hb : ∀ i, EvenInv (cR (b i))) :
    vaRule w b = ∑ i, (w i / ∑ j, w j) • VoteAgain.again (margW w b) (cR (b i)) := by
  unfold vaRule
  rw [DrawnVoters.E_ne w univ_nonempty.ne_empty]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have hG := margW_skew w b
  have h1 : ∀ s : List ι, avgO (treeOf b) (margW w b) ((i :: s).map b) =
      VoteAgain.again (margW w b) (cR (b i)) := by
    intro s
    rw [List.map_cons, avgO]
    rw [CloneOrder.E_congr (h := fun _ => VoteAgain.again (margW w b) (cR (b i))) fun p hp => by
      have ho := CloneOrder.supp_dist _ p hp
      rw [ballots_first]
      exact lmL_strict_first hG (skew_cR _) (hb i)
        (ok_ballots (fun a => ho.mem_iff.2 ((leaves_treeOf b).2 a)) _)]
    rw [CloneOrder.E_const, CloneOrder.mass_dist, one_smul]
  simp only [h1]
  exact DrawnVoters.E_const w _ _ fun j _ => hw j

/-- A strict ranking is invertible among every even set. -/
lemma inv_strict {f : α → ℤ} (hf : Function.Injective f) : EvenInv (cR f) := by
  obtain ⟨r, hr, hrf⟩ : ∃ r : α → ℕ, Function.Injective r ∧ ∀ x y, r x < r y ↔ f y < f x := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ x, f x ≤ m := by
      obtain ⟨m, hm⟩ := (Set.finite_range f).bddAbove
      exact ⟨m, fun x => hm ⟨x, rfl⟩⟩
    refine ⟨fun x => (m - f x).toNat, fun x y h => hf ?_, fun x y => ?_⟩
    · have h1 := hm x; have h2 := hm y
      simp only at h; omega
    · have h1 := hm x; have h2 := hm y
      simp only; omega
  have e : cR f = VoteAgain.ballotR r := by
    funext x y
    simp only [cR, ProfileStrengths.cmp, VoteAgain.ballotR, Schulze.ballot, hrf, CloneSets.sgn]
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [e]
  exact VoteAgain.evenInv_ballotR hr

/-! #### Proposition 17 -/

omit [Fintype ι] in
lemma E_tendsto {β M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul ℝ M] {F : Filter β} {w : ι → ℝ} {w' : β → ι → ℝ}
    (hw' : ∀ i, Tendsto (fun d => w' d i) F (𝓝 (w i))) :
    ∀ (D : Finset ι) (g : List ι → M) (g' : β → List ι → M), (∀ i ∈ D, 0 < w i) →
      (∀ s, Tendsto (fun d => g' d s) F (𝓝 (g s))) →
      Tendsto (fun d => DrawnVoters.E (w' d) D (g' d)) F (𝓝 (DrawnVoters.E w D g)) := by
  intro D
  induction h : D.card generalizing D with
  | zero =>
    intro g g' _ hg
    rw [card_eq_zero] at h; subst h
    simp only [DrawnVoters.E_empty]; exact hg _
  | succ n ih =>
    intro g g' hw hg
    have hD : D ≠ ∅ := fun h' => by simp [h'] at h
    have hW : 0 < ∑ e ∈ D, w e := sum_pos hw (nonempty_iff_ne_empty.2 hD)
    rw [DrawnVoters.E_ne w hD]
    simp only [DrawnVoters.E_ne _ hD]
    refine tendsto_finsetSum _ fun i hi => Tendsto.smul ?_ ?_
    · exact (hw' i).div (tendsto_finsetSum _ fun j _ => hw' j) hW.ne'
    · exact ih _ (by rw [card_erase_of_mem hi, h]; rfl) _ _
        (fun j hj => hw j (mem_of_mem_erase hj)) fun s => hg _

omit [Fintype ι] in
/-- The order of the voters with r left out is the order of the others. -/
lemma E_erase {M : Type*} [AddCommGroup M] [Module ℝ M] (w : ι → ℝ) (r : ι) :
    ∀ (D : Finset ι) (g : List ι → M), (∀ i ∈ D, 0 < w i) → r ∈ D →
      DrawnVoters.E w D (fun s => g (s.erase r)) = DrawnVoters.E w (D.erase r) g := by
  intro D
  induction h : D.card generalizing D with
  | zero => intro g _ hr; rw [card_eq_zero] at h; subst h; simp at hr
  | succ n ih =>
    intro g hw hr
    have hD : D ≠ ∅ := fun h' => by simp [h'] at h
    have hW : 0 < ∑ e ∈ D, w e := sum_pos hw (nonempty_iff_ne_empty.2 hD)
    rw [DrawnVoters.E_ne w hD, ← add_sum_erase _ _ hr]
    simp only [List.erase_cons_head]
    by_cases hD' : D.erase r = ∅
    · have h1 : ∑ e ∈ D, w e = w r := by rw [← add_sum_erase _ _ hr, hD', sum_empty, add_zero]
      rw [hD', sum_empty, add_zero, h1, div_self (hw r hr).ne', one_smul]
    have hW' : 0 < ∑ e ∈ D.erase r, w e :=
      sum_pos (fun i hi => hw i (mem_of_mem_erase hi)) (nonempty_iff_ne_empty.2 hD')
    have h2 : ∀ i ∈ D.erase r, (w i / ∑ e ∈ D, w e) •
        DrawnVoters.E w (D.erase i) (fun s => g ((i :: s).erase r)) =
        ((∑ e ∈ D.erase r, w e) / ∑ e ∈ D, w e) • ((w i / ∑ e ∈ D.erase r, w e) •
          DrawnVoters.E w ((D.erase r).erase i) fun s => g (i :: s)) := by
      intro i hi
      have hir := ne_of_mem_erase hi
      have hiD := mem_of_mem_erase hi
      have e1 : (fun s : List ι => g ((i :: s).erase r)) = fun s => g (i :: s.erase r) :=
        funext fun s => by rw [List.erase_cons_tail (by simpa using hir)]
      rw [e1, ih (D.erase i) (by rw [card_erase_of_mem hiD, h]; rfl) (fun s => g (i :: s))
        (fun j hj => hw j (mem_of_mem_erase hj)) (mem_erase.2 ⟨hir.symm, hr⟩), smul_smul,
        erase_right_comm]
      congr 1
      field_simp
    rw [sum_congr rfl h2, ← smul_sum, ← DrawnVoters.E_ne w hD' g, ← add_smul]
    have h3 : w r / ∑ e ∈ D, w e + (∑ e ∈ D.erase r, w e) / ∑ e ∈ D, w e = 1 := by
      rw [← add_div, add_sum_erase _ _ hr, div_self hW.ne']
    rw [h3, one_smul]

omit [Fintype α] [DecidableEq α] in
lemma margW_bump (w : ι → ℝ) (b : ι → α → ℤ) (r : ι) (δ : ℝ) :
    margW (bump w r δ) b = VoteAgain.M (margW w b) (cR (b r)) δ := by
  funext x y
  simp only [margW, bump, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true, VoteAgain.M, cR]

/-- What the rule gives once the voter r has come up first. -/
noncomputable def after [Nonempty α] (w : ι → ℝ) (b : ι → α → ℤ) (r : ι) : α → ℝ :=
  DrawnVoters.E w (univ.erase r) fun s => avgO (treeOf b) (margW w b) ((r :: s).map b)

/-- **Proposition 17 (a)**, for rankings with equal ranks. When the weight of the
    voter r is raised by δ and δ tends to zero, the lottery of the rule tends to
    `after w b r`; and the lottery at the profile is the average of these limits
    with the shares of the voters. -/
theorem prop17a [Nonempty α] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (b : ι → α → ℤ) :
    (∀ r, Tendsto (fun δ => vaRule (bump w r δ) b) (𝓝[>] 0) (𝓝 (after w b r))) ∧
      vaRule w b = ∑ r, (w r / ∑ i, w i) • after w b r := by
  refine ⟨fun r => ?_, ?_⟩
  swap
  · unfold vaRule after
    rw [DrawnVoters.E_ne w univ_nonempty.ne_empty]
  have hG := margW_skew w b
  have ht := (leaves_treeOf b).2
  have hwt : ∀ i, Tendsto (fun δ => bump w r δ i) (𝓝[>] (0 : ℝ)) (𝓝 (w i)) := by
    intro i
    have h1 : Continuous fun δ : ℝ => bump w r δ i := by
      simp only [bump, Pi.add_apply, Pi.single_apply]
      split_ifs <;> fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h3 : bump w r 0 i = w i := by simp [bump]
    rwa [h3] at h2
  have h1 := E_tendsto hwt univ (fun s => avgO (treeOf b) (margW w b) (b r :: s.map b))
    (fun δ s => avgO (treeOf b) (margW (bump w r δ) b) (s.map b)) (fun i _ => hw i) fun s => by
      simp only [margW_bump]
      exact avgO_first hG ht (b r) (s.map b)
  -- the ballot of r comes up again and changes nothing
  have h2 : ∀ s : List ι, avgO (treeOf b) (margW w b) (b r :: s.map b) =
      avgO (treeOf b) (margW w b) (b r :: (s.erase r).map b) := by
    intro s
    by_cases hr : r ∈ s
    · obtain ⟨u, v, -, e1, e2⟩ := List.exists_erase_eq hr
      rw [e2]
      conv_lhs => rw [e1]
      have := avgO_dup hG ht (A := b r :: u.map b) (B := v.map b) (f := b r) List.mem_cons_self
      simpa using this
    · rw [List.erase_of_not_mem hr]
  rw [funext h2, E_erase w r univ (fun s => avgO (treeOf b) (margW w b) (b r :: s.map b)) (fun i _ => hw i)
    (mem_univ r)] at h1
  exact h1

/-- **Proposition 17 (b)**, for rankings with equal ranks. A rule that gives the
    maximal lottery wherever it is unique and satisfies the equation of (a) at w
    agrees with the rule of Proposition 16 at w, if every ballot, added with a
    small weight, leaves a unique maximal lottery. -/
theorem prop17b [Nonempty α] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (b : ι → α → ℤ)
    (L' : (ι → ℝ) → α → ℝ)
    (hU : ∀ w : ι → ℝ, (∀ v, 0 < w v) → ∀ π, (∀ σ, IsMaxL (margW w b) σ ↔ σ = π) → L' w = π)
    (hE : ∃ l : ι → α → ℝ, (∀ v, Tendsto (fun δ => L' (bump w v δ)) (𝓝[>] 0) (𝓝 (l v))) ∧
      L' w = ∑ v, (w v / ∑ i, w i) • l v)
    (hone : ∀ v, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ π, ∀ σ, IsMaxL (margW (bump w v δ) b) σ ↔ σ = π) :
    L' w = vaRule w b := by
  obtain ⟨l, hl, hL⟩ := hE
  rw [hL, (prop17a hw b).2]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine tendsto_nhds_unique (hl v) (((prop17a hw b).1 v).congr' ?_)
  filter_upwards [hone v, self_mem_nhdsWithin] with δ ⟨π, hπ⟩ (hδ : 0 < δ)
  have hp := VoteAgain.pos_bump hw v hδ
  rw [hU _ hp π hπ]
  exact (hπ _).1 (vaRule_max hp b)

/-! #### The note's form -/

/-- The rule with the ballots drawn by their shares until each has come up. -/
theorem vaRule_eq_ballots [Nonempty α] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (b : ι → α → ℤ) :
    vaRule w b = DrawnVoters.E (fun c => ∑ i ∈ univ.filter (fun i => b i = c), w i) (univ.image b)
      (avgO (treeOf b) (margW w b)) := by
  have hG := margW_skew w b
  have ht := (leaves_treeOf b).2
  have key : ∀ (s : List ι) (S : Finset (α → ℤ)) (A : List (α → ℤ)), (∀ c ∈ S, c ∈ A) →
      avgO (treeOf b) (margW w b) (A ++ s.map b) =
        avgO (treeOf b) (margW w b) (A ++ DrawnVoters.newImgs b S s) := by
    intro s
    induction s with
    | nil => intro S A _; rfl
    | cons i s ih =>
      intro S A hA
      by_cases hi : b i ∈ S
      · simp only [List.map_cons, DrawnVoters.newImgs, hi, ite_true]
        rw [avgO_dup hG ht (hA _ hi)]
        exact ih S A hA
      · simp only [List.map_cons, DrawnVoters.newImgs, hi, ite_false]
        have := ih (insert (b i) S) (A ++ [b i]) fun c hc => by
          rcases mem_insert.1 hc with rfl | hc
          · simp
          · simp [hA c hc]
        simpa using this
  exact DrawnVoters.E_clones b w (fun i _ => hw i) (LinearMap.id : (α → ℝ) →ₗ[ℝ] (α → ℝ)) _ _
    fun s => by simpa using key s ∅ [] (by simp)

end Rule

/-! ### Condition 1′ -/

section Clones

open ProfileStrengths (IsClones)
open CloneTreeRules (margW margW_skew treeOf dec_treeOf leaves_treeOf)

variable {O X ι : Type*} [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X] [Nonempty X]

/-- **Clones and the limit.** If the margins and every added ballot have X as
    clones, the limit for p′ merges to that for p. -/
theorem lm_clones {k : ℕ} {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ}
    (hG : Skew G) (hG' : Skew G') (hH : Skew H) (hc : CloneMargins G G' H)
    {R : Fin k → Option O → Option O → ℝ} {R' : Fin k → O ⊕ X → O ⊕ X → ℝ}
    {HR : Fin k → X → X → ℝ} (hR : ∀ i, Skew (R i)) (hR' : ∀ i, Skew (R' i))
    (hHR : ∀ i, Skew (HR i)) (hcR : ∀ i, CloneMargins (R i) (R' i) (HR i)) {i : Fin k}
    (hi : EvenInv (R i)) (hi' : EvenInv (R' i)) : merge (lm G' R') = lm G R := by
  have hT' := lm_tendsto hG' hR' hi' (Eventually.of_forall fun ε => path_spec hG' hR' ε)
  have hT : Tendsto (fun ε => merge (path G' R' ε)) (Fl k) (𝓝 (lm G R)) := by
    refine lm_tendsto hG hR hi (Eventually.of_forall fun ε => ?_)
    have hp := path_spec hG' hR' ε
    have hcM : CloneMargins (add G R ε) (add G' R' ε) (add H HR ε) :=
      ⟨fun u v => by simp only [add, hc.out_out, (hcR _).out_out],
        fun u k => by simp only [add, hc.out_cl, (hcR _).out_cl],
        fun k u => by simp only [add, hc.cl_out, (hcR _).cl_out],
        fun k l => by simp only [add, hc.cl_cl, (hcR _).cl_cl]⟩
    exact ((lemma_clones (skew_add hG hR ε) (skew_add hH hHR ε) hcM hp.1).1 hp).1
  have hm : Continuous (merge : (O ⊕ X → ℝ) → Option O → ℝ) := by
    refine continuous_pi fun a => ?_
    cases a with
    | none => exact continuous_finsetSum _ fun k _ => continuous_apply _
    | some u => exact continuous_apply _
  exact tendsto_nhds_unique ((hm.tendsto _).comp hT') hT

variable [Fintype ι] [DecidableEq ι]

omit [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X] [Nonempty X] [Fintype ι]
  [DecidableEq ι] in
lemma cloneMargins_cR {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X) (i : ι) :
    CloneMargins (cR (ProfileStrengths.merge b k₀ i)) (cR (b i)) (cR fun k => b i (.inr k)) where
  out_out _ _ := rfl
  out_cl u k := by unfold cR; rw [hb i u k k₀]; rfl
  cl_out k u := by
    unfold cR
    rw [ProfileStrengths.cmp_swap (b i), hb i u k k₀, ← ProfileStrengths.cmp_swap]
    rfl
  cl_cl _ _ := rfl

/-- **Proposition 16, condition 1′.** -/
theorem prop16_clones {w : ι → ℝ} {b : ι → O ⊕ X → ℤ} (hb : IsClones b) (k₀ : X)
    (hdis : CloneTree.Distinguished b) :
    merge (vaRule w b) = vaRule w (ProfileStrengths.merge b k₀) := by
  obtain ⟨hnd, hall⟩ := leaves_treeOf (ProfileStrengths.merge b k₀)
  have hc : CloneMargins (margW w (ProfileStrengths.merge b k₀)) (margW w b)
      (margW w fun i k => b i (.inr k)) :=
    ⟨fun u v => rfl, fun u k => sum_congr rfl fun i _ => by
        have := (cloneMargins_cR hb k₀ i).out_cl u k
        simp only [cR] at this
        rw [this],
      fun k u => sum_congr rfl fun i _ => by
        have := (cloneMargins_cR hb k₀ i).cl_out k u
        simp only [cR] at this
        rw [this],
      fun k l => rfl⟩
  show NarrowingRule.mergeL _ = _
  unfold vaRule
  rw [DrawnVoters.E_map]
  congr 1
  funext s
  unfold avgO
  rw [CloneOrder.E_lin]
  refine CloneTree.rel_trees hb k₀ hdis (dec_treeOf b) (dec_treeOf _) _ _ fun o' o hcorr hp => ?_
  obtain ⟨A, B, K, hK, rfl, rfl⟩ := RankedPairsRule.corr_shape hnd hall hcorr hp
  obtain ⟨-, hall', hlift, -⟩ := RankedPairsRule.shape hb k₀ s A B K hK (hp.nodup_iff.2 hnd)
    fun c => hp.mem_iff.2 (hall c)
  set o := A.map some ++ none :: B.map some
  set o' := A.map (Sum.inl : O → O ⊕ X) ++ K.map .inr ++ B.map .inl
  have hcr : CloneRanks (RankedPairsRule.pos o) (RankedPairsRule.pos o') :=
    ⟨fun u v => hlift k₀ (some u) (some v), fun u k => hlift k (some u) none,
      fun k u => hlift k none (some u)⟩
  -- the lists of ballots, as functions on Fin
  let R : Fin (s.length + 1) → Option O → Option O → ℝ :=
    Fin.cons (ordR o) fun i => cR (ProfileStrengths.merge b k₀ (s.reverse.get (i.cast (by simp))))
  let R' : Fin (s.length + 1) → O ⊕ X → O ⊕ X → ℝ :=
    Fin.cons (ordR o') fun i => cR (b (s.reverse.get (i.cast (by simp))))
  let HR : Fin (s.length + 1) → X → X → ℝ :=
    Fin.cons (VoteAgain.ballotR fun k => RankedPairsRule.pos o' (.inr k))
      fun i => cR fun k => b (s.reverse.get (i.cast (by simp))) (.inr k)
  have eR : List.ofFn R = ballots o (s.map (ProfileStrengths.merge b k₀)) := by
    refine List.ext_getElem (by simp [ballots]) fun n h1 h2 => ?_
    rw [List.getElem_ofFn]
    rcases n with _ | n
    · rfl
    · show cR (ProfileStrengths.merge b k₀ (s.reverse.get _)) = _
      simp [ballots, ← List.map_reverse]
  have eR' : List.ofFn R' = ballots o' (s.map b) := by
    refine List.ext_getElem (by simp [ballots]) fun n h1 h2 => ?_
    rw [List.getElem_ofFn]
    rcases n with _ | n
    · rfl
    · show cR (b (s.reverse.get _)) = _
      simp [ballots, ← List.map_reverse]
  show merge (lmL _ _) = lmL _ _
  rw [← eR, ← eR', lmL_ofFn, lmL_ofFn]
  refine lm_clones (margW_skew w _) (margW_skew w b) (margW_skew w _) hc (HR := HR)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (i := 0)
    (ordR_inv fun a => hp.mem_iff.2 (hall a)) (ordR_inv hall')
  · exact Fin.cases (VoteAgain.skew_ballotR _) (fun i => skew_cR _) i
  · exact Fin.cases (VoteAgain.skew_ballotR _) (fun i => skew_cR _) i
  · exact Fin.cases (VoteAgain.skew_ballotR _) (fun i => skew_cR _) i
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact VoteAgain.cloneMargins_ballot hcr
    · exact cloneMargins_cR hb k₀ _

end Clones

end VoteAgainRanks
