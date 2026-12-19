/-
  Maximal lotteries with ties broken by a random voter, from *Equality of
  Voters and Alternatives* (`notes/symmetry/equality-of-voters-and-alternatives.md`,
  Sections 4 and 8): the existence of maximal lotteries, condition 1′ of
  Proposition 6 (best first) and of Proposition 15 (a) (worst last),
  Proposition 15 (c), Proposition 7 (a) and (c), Proposition 9, and condition
  2′ of Propositions 6 and 15 for strict rankings.

  Setting. Candidates form a finite type α with skew-symmetric margins G,
  and a lottery π is maximal if πᵀG ≥ 0 (`ClonesMaximal.IsMaxL`).
  * `exists_maxL`: every skew-symmetric margin matrix has a maximal lottery.
    The proof is the minimax theorem (Sion's form, `Sion.exists_isSaddlePointOn`
    in Mathlib) for the bilinear function −xᵀGy on the lotteries: at a saddle
    point (a, b), taking x = b gives aᵀG ≥ 0, since bᵀGb = 0.

  A voter's ballot is given by ranks (smaller is higher). A lottery σ is
  better than π for the ballot (`LexBetter`) if they agree on the candidates
  above some c and σ is better at c. With `up` this is best first, the
  largest probability for the voter's first candidate, then for the second,
  and so on; otherwise, with the ranks of the reversed ballot, it is worst
  last, the smallest probability for the last candidate, then the second
  last, and so on.
  * `exists_lexBest`, `lexBest_unique`: a nonempty compact set, such as the
    maximal lotteries (`isCompact_maxSet`), has exactly one best member for
    every ballot with distinct ranks (`best`, `best_spec`).
  * `rule`: maximal lotteries with ties broken by a random voter, the
    average over the voters of their best maximal lotteries. Where the
    maximal lottery is unique, the rule gives it (`rule_unique`).
  * `merge_lexBest`: with x replaced by a nonempty set of clones X, with the
    margins of `ClonesMaximal.CloneMargins` and a ballot that keeps the
    clones together in the place of x (`CloneRanks`), the merge of the best
    maximal lottery of p′ is the best maximal lottery of p. The proof is the
    note's, through the Lemma on clones (`ClonesMaximal.lemma_clones`): a
    lottery of p that were better would give one of p′ that is better, from
    its value at x and a division among the clones (`compose`), either the
    division of the best lottery of p′ or a maximal division of the clones.
  * `rule_clones`: condition 1′ of Propositions 6 and 15 (a): the lottery of
    p′ merges to that of p.
  * `prop7a`: Proposition 7 (a): a maximal lottery gives probability only to
    the essential candidates (`Essential`), and restricted to them it lies
    in the kernel of their margins; on the way, πᵀG vanishes wherever
    another maximal lottery gives probability (`vanish_of_max`).
  * `unique_of_det`: if the margins among every even set of candidates have
    nonzero determinant, there is at most one maximal lottery. This is the
    contrapositive of Proposition 7 (b), with determinants in place of
    Pfaffians: on the candidates either lottery uses, with an even number
    of them the lottery would be zero, and with an odd number two lotteries
    that agree at one of their candidates agree everywhere (`ker_zero`).
  * `prop7c`: Proposition 7 (c): if all margins are odd, the maximal lottery
    is unique. An even skew-symmetric integer matrix with odd entries off
    the diagonal is J − I modulo 2, whose determinant is 1 by the matrix
    determinant lemma (`det_ne_zero_of_odd`). For profiles of strict
    rankings in the encoding of `EqualityVA.lean`, an odd number of voters
    gives odd margins (`margZ_parity`), so the maximal lottery is unique
    (`prop7c_profile`).
  * `settled_of_odd`, `tie_one_ballot`: condition 2′ of Propositions 6 and
    15 (a) for strict rankings, for every rule that gives the maximal lottery
    where it is unique (`GivesUnique`, as `rule` does by `rule_unique`): a
    balanced profile adds nothing to any margin and an even number of
    voters (`balanced_margZ`), so a profile with an odd number of voters is
    settled, and every tie becomes settled when any one strict ballot is
    added.
  * `prop9`: Proposition 9: for integer margins G, a strict ranking r (ranks,
    with margins `Schulze.ballot`) and k ≥ 2, the margins k G + R of k
    copies of a profile with the ballot r have a unique maximal lottery.
    Modulo k they are the margins R of r, and among an even set these have
    determinant 1 (`det_ballot`): ordered by r they are the matrix T with 1
    above the diagonal and −1 below, and removing the first two candidates
    keeps its determinant, by the Schur complement (`det_T_add_two`).
  * `best_full_tie`, `rule_full_tie`: Proposition 15 (c) for best first and
    worst last: with all margins zero, every voter's first candidate gets
    the voter's share, which is random ballot.
  * `cyc3`, `apart`, `mixApart`, `apart_maximal`: *How Cycles Compose*
    (`notes/loops/how-cycles-compose.md`, Section 2, "Apart"). For two cycles
    of three, a, b, c with margin μ > 0 inside and d, e, f with margin ν > 0
    inside, and every comparison between the two groups tied, the maximal
    lotteries are exactly t times the uniform lottery on a, b, c plus 1 − t
    times that on d, e, f, for t in [0, 1]. The margins of the two cycles may
    differ.

  Not here: Proposition 9
  for profiles of rankings with equal ranks (here on margins);
  the third rule of Proposition 15 (b), a limit (in `VoteAgain.lean`); and the step from profiles
  of strict rankings to clone margins for clone sets of more than two
  members (for a pair, `ClonesMaximal.lemma_clones_profile`).
-/

module

public import Mathlib
public import Symmetry.ClonesMaximal
public import Symmetry.Schulze

@[expose] public section

open Finset

namespace MaximalLotteries

open ClonesMaximal

/-! ### Existence -/

section Existence

variable {α : Type*} [Fintype α]

/-- A linear function of the lottery. -/
lemma lin_convex (c : α → ℝ) {s : Set (α → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x => ∑ i, x i * c i) ∧ ConcaveOn ℝ s (fun x => ∑ i, x i * c i) := by
  let g : (α → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, x i * c i
      map_add' := fun x y => by simp [add_mul, sum_add_distrib]
      map_smul' := fun r x => by simp [mul_sum, mul_assoc] }
  exact ⟨g.convexOn hs, g.concaveOn hs⟩

lemma lin_cont (c : α → ℝ) : Continuous (fun x : α → ℝ => ∑ i, x i * c i) := by
  fun_prop

/-- The lotteries. -/
def simplex (α : Type*) [Fintype α] : Set (α → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma convex_simplex : Convex ℝ (simplex α) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i; have := hy.1 i; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2]
    linarith

lemma isClosed_simplex : IsClosed (simplex α) := by
  have : simplex α = (⋂ i, {x : α → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
    ext x; simp [simplex]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

lemma isCompact_simplex : IsCompact (simplex α) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_simplex
  refine (Metric.isBounded_closedBall (x := (0 : α → ℝ)) (r := 1)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  rw [← hx.2]
  exact single_le_sum (fun j _ => hx.1 j) (mem_univ i)

/-- **Existence of a maximal lottery** for skew-symmetric margins, from the
    minimax theorem (Sion's form, in Mathlib). -/
theorem exists_maxL [Nonempty α] {G : α → α → ℝ} (hG : Skew G) : ∃ π, IsMaxL G π := by
  classical
  let f : (α → ℝ) → (α → ℝ) → ℝ := fun x y => -∑ i, x i * ∑ j, G i j * y j
  have hf' : ∀ x y, f x y = ∑ j, y j * (-∑ i, x i * G i j) := by
    intro x y
    simp only [f, mul_sum, mul_neg, Finset.sum_neg_distrib]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hf : ∀ x y, f x y = ∑ i, x i * (-∑ j, G i j * y j) := by
    intro x y; simp only [f, mul_neg, Finset.sum_neg_distrib]
  have hne : (simplex α).Nonempty :=
    ⟨fun _ => 1 / Fintype.card α, fun _ => by positivity, by
      simp [Finset.card_univ]⟩
  have hc := convex_simplex (α := α)
  have hk := isCompact_simplex (α := α)
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := f) hne hc hk
    (fun y _ => by
      simp_rw [hf]; exact (lin_cont _).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ => by simp_rw [hf]; exact (lin_convex _ hc).1.quasiconvexOn)
    hc hne hk
    (fun x _ => by
      simp_rw [hf']; exact (lin_cont _).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => by simp_rw [hf']; exact (lin_convex _ hc).2.quasiconcaveOn)
  refine ⟨a, ha.1, ha.2, fun j => ?_⟩
  -- the saddle point at x = b, y = the vertex j
  have h1 := hab b hb (Pi.single j 1) ⟨fun i => by
    by_cases h : i = j <;> simp [h], by simp⟩
  have h0 : f b b = 0 := by
    simp only [f, neg_eq_zero, mul_sum]
    have := ClonesMaximal.inner_zero hG b
    simp only [mul_sum] at this
    rw [sum_comm] at this
    rw [← this]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [hf', h0] at h1
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h1
  linarith

end Existence

/-! ### The lexicographically best lottery for a ballot -/

section Lex

variable {α : Type*} [Fintype α]

/-- s is better than t: larger if `up`, smaller otherwise. -/
def Better (up : Bool) (s t : ℝ) : Prop := if up then t < s else s < t

/-- σ is better than π for the ballot with ranks r (smaller is higher), in
    lexicographic order: they agree on the candidates above some c, and σ
    is better at c. With `up` this reads the ballot from the top and asks
    for large probabilities (best first); otherwise, with the ranks of the
    reversed ballot, it reads from the bottom and asks for small ones (worst
    last). -/
def LexBetter (up : Bool) (r : α → ℕ) (σ π : α → ℝ) : Prop :=
  ∃ c, (∀ d, r d < r c → σ d = π d) ∧ Better up (σ c) (π c)

/-- π is the best member of M for the ballot. -/
def LexBest (up : Bool) (r : α → ℕ) (M : Set (α → ℝ)) (π : α → ℝ) : Prop :=
  π ∈ M ∧ ∀ σ ∈ M, ¬ LexBetter up r σ π

lemma better_or (up : Bool) {s t : ℝ} (h : s ≠ t) : Better up s t ∨ Better up t s := by
  cases up <;> simp only [Better, Bool.false_eq_true, ↓reduceIte] <;> rcases lt_or_gt_of_ne h with h | h <;>
    simp [h]

/-- A nonempty compact set has a best member for every ballot. -/
theorem exists_lexBest (up : Bool) (r : α → ℕ) (hr : Function.Injective r) {M : Set (α → ℝ)}
    (hM : IsCompact M) (hne : M.Nonempty) : ∃ π, LexBest up r M π := by
  classical
  -- the members of M that are best on the candidates of rank below n
  have key : ∀ n, ∃ N ⊆ M, IsCompact N ∧ N.Nonempty ∧
      (∀ π ∈ N, ∀ σ ∈ M, ∀ c, r c < n → (∀ d, r d < r c → σ d = π d) → ¬ Better up (σ c) (π c)) ∧
      (∀ π ∈ N, ∀ σ ∈ N, ∀ d, r d < n → π d = σ d) ∧
      (∀ σ ∈ M, (∃ π ∈ N, ∀ d, r d < n → σ d = π d) → σ ∈ N) := by
    intro n
    induction n with
    | zero =>
      refine ⟨M, subset_rfl, hM, hne, fun _ _ _ _ c hc => absurd hc (Nat.not_lt_zero _),
        fun _ _ _ _ d hd => absurd hd (Nat.not_lt_zero _), fun σ hσ _ => hσ⟩
    | succ n ih =>
      obtain ⟨N, hNM, hNc, hNne, hbest, hagree, hclosed⟩ := ih
      by_cases hc : ∃ c, r c = n
      · obtain ⟨c, hcn⟩ := hc
        -- the best value at c over N
        obtain ⟨π₀, hπ₀, hopt⟩ : ∃ π₀ ∈ N, ∀ σ ∈ N, ¬ Better up (σ c) (π₀ c) := by
          cases up
          · obtain ⟨π₀, h, hmin⟩ := hNc.exists_isMinOn hNne (continuous_apply c).continuousOn
            exact ⟨π₀, h, fun σ hσ => by simp [Better]; exact hmin hσ⟩
          · obtain ⟨π₀, h, hmax⟩ := hNc.exists_isMaxOn hNne (continuous_apply c).continuousOn
            exact ⟨π₀, h, fun σ hσ => by simp [Better]; exact hmax hσ⟩
        let N' := N ∩ {π | π c = π₀ c}
        refine ⟨N', fun π h => hNM h.1, hNc.inter_right (isClosed_eq (continuous_apply c)
          continuous_const), ⟨π₀, hπ₀, rfl⟩, ?_, ?_, ?_⟩
        · intro π hπ σ hσ c' hc' hagr
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hlt | heq
          · exact hbest π hπ.1 σ hσ c' hlt hagr
          · have : c' = c := hr (heq.trans hcn.symm)
            subst this
            have hσN : σ ∈ N := hclosed σ hσ ⟨π, hπ.1, fun d hd => hagr d (heq ▸ hd)⟩
            rw [hπ.2]
            exact hopt σ hσN
        · intro π hπ σ hσ d hd
          rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hlt | heq
          · exact hagree π hπ.1 σ hσ.1 d hlt
          · have : d = c := hr (heq.trans hcn.symm)
            subst this
            rw [hπ.2, hσ.2]
        · rintro σ hσ ⟨π, hπ, hagr⟩
          refine ⟨hclosed σ hσ ⟨π, hπ.1, fun d hd => hagr d (Nat.lt_succ_of_lt hd)⟩, ?_⟩
          show σ c = π₀ c
          rw [hagr c (by omega), hπ.2]
      · push Not at hc
        refine ⟨N, hNM, hNc, hNne, ?_, ?_, ?_⟩
        · intro π hπ σ hσ c' hc'
          have : r c' < n := by have := hc c'; omega
          exact hbest π hπ σ hσ c' this
        · intro π hπ σ hσ d hd
          have : r d < n := by have := hc d; omega
          exact hagree π hπ σ hσ d this
        · rintro σ hσ ⟨π, hπ, hagr⟩
          exact hclosed σ hσ ⟨π, hπ, fun d hd => hagr d (Nat.lt_succ_of_lt hd)⟩
  obtain ⟨N, hNM, -, ⟨π, hπ⟩, hbest, -, -⟩ := key (univ.sup r + 1)
  refine ⟨π, hNM hπ, fun σ hσ ⟨c, hagr, hb⟩ => ?_⟩
  exact hbest π hπ σ hσ c (Nat.lt_succ_of_le (le_sup (mem_univ c))) hagr hb

/-- The best member is unique. -/
theorem lexBest_unique {up : Bool} {r : α → ℕ} {M : Set (α → ℝ)}
    {π σ : α → ℝ} (hπ : LexBest up r M π) (hσ : LexBest up r M σ) : π = σ := by
  classical
  by_contra hne
  have hex : (univ.filter fun c => π c ≠ σ c).Nonempty := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
    exact ⟨c, by simp [hc]⟩
  obtain ⟨c, hc, hmin⟩ := (univ.filter fun c => π c ≠ σ c).exists_min_image r hex
  have hc' : π c ≠ σ c := (mem_filter.1 hc).2
  have hagr : ∀ d, r d < r c → π d = σ d := by
    intro d hd
    by_contra h
    have := hmin d (by simp [h])
    omega
  rcases better_or up hc' with h | h
  · exact hσ.2 π hπ.1 ⟨c, hagr, h⟩
  · exact hπ.2 σ hσ.1 ⟨c, fun d hd => (hagr d hd).symm, h⟩

/-- The maximal lotteries. -/
def maxSet (G : α → α → ℝ) : Set (α → ℝ) := {π | IsMaxL G π}

lemma isCompact_maxSet (G : α → α → ℝ) : IsCompact (maxSet G) := by
  apply isCompact_simplex.of_isClosed_subset
  · have : maxSet G = simplex α ∩ ⋂ b, {π : α → ℝ | 0 ≤ ∑ a, π a * G a b} := by
      ext π; simp [maxSet, IsMaxL, simplex, and_assoc]
    rw [this]
    exact isClosed_simplex.inter (isClosed_iInter fun b => isClosed_le continuous_const
      (by fun_prop))
  · exact fun π h => ⟨h.1, h.2.1⟩

end Lex

/-! ### Clones -/

section Clones

variable {O X : Type*} [Fintype O] [Fintype X]

/-- The lottery on the candidates of p′ from a lottery σ of p and a division
    d of the share of x among the clones. -/
def compose (σ : Option O → ℝ) (d : X → ℝ) : O ⊕ X → ℝ
  | .inl u => σ (some u)
  | .inr k => σ none * d k

omit [Fintype O] in
lemma merge_compose (σ : Option O → ℝ) {d : X → ℝ} (hd : ∑ k, d k = 1) :
    merge (compose σ d) = σ := by
  funext a
  cases a with
  | none => simp [merge, compose, ← mul_sum, hd]
  | some u => rfl

omit [Fintype O] in
lemma sum_compose (σ : Option O → ℝ) {d : X → ℝ} (hd : ∑ k, d k = 1) :
    ∑ k, compose σ d (.inr k) = σ none := by
  simp [compose, ← mul_sum, hd]

omit [Fintype O] in
lemma division_compose (σ : Option O → ℝ) {d : X → ℝ} (hd : ∑ k, d k = 1) (hs : 0 < σ none) :
    division (compose σ d) = d := by
  funext k
  simp only [division, sum_compose σ hd]
  simp only [compose]
  field_simp

/-- The composed lottery is maximal for p′ when σ is maximal for p and d is
    maximal for the clones. -/
lemma compose_max [Nonempty X] {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ}
    {H : X → X → ℝ} (hG : Skew G) (hH : Skew H) (hc : CloneMargins G G' H) {σ : Option O → ℝ}
    (hσ : IsMaxL G σ) {d : X → ℝ} (hd : IsMaxL H d) : IsMaxL G' (compose σ d) := by
  have hnn : ∀ a, 0 ≤ compose σ d a := by
    intro a; cases a with
    | inl u => exact hσ.1 _
    | inr k => exact mul_nonneg (hσ.1 _) (hd.1 k)
  rw [lemma_clones hG hH hc hnn, merge_compose σ hd.2.1]
  refine ⟨hσ, fun hpos => ?_⟩
  rw [sum_compose σ hd.2.1] at hpos
  rw [division_compose σ hd.2.1 hpos]
  exact hd

/-- The ranks of a ballot of p′ with the clones together, in the place of x
    in the ballot of p. -/
structure CloneRanks (r : Option O → ℕ) (r' : O ⊕ X → ℕ) : Prop where
  out_out : ∀ u v, r' (.inl u) < r' (.inl v) ↔ r (some u) < r (some v)
  out_cl : ∀ u k, r' (.inl u) < r' (.inr k) ↔ r (some u) < r none
  cl_out : ∀ k u, r' (.inr k) < r' (.inl u) ↔ r none < r (some u)

/-- **Clones and the best maximal lottery.** If π′ is the best maximal
    lottery of p′ for a ballot with the clones together, its merge is the
    best maximal lottery of p for the ballot with x in their place. This
    holds reading from the top (best first, Proposition 6) and from the
    bottom (worst last, Proposition 15 (a)). -/
theorem merge_lexBest [Nonempty X] {up : Bool} {G : Option O → Option O → ℝ}
    {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ} (hG : Skew G) (hH : Skew H)
    (hc : CloneMargins G G' H) {r : Option O → ℕ} {r' : O ⊕ X → ℕ} (hr : CloneRanks r r')
    {π' : O ⊕ X → ℝ} (hπ' : LexBest up r' (maxSet G') π') :
    LexBest up r (maxSet G) (merge π') := by
  classical
  have hmax' : IsMaxL G' π' := hπ'.1
  have hnn : ∀ a, 0 ≤ π' a := hmax'.1
  have hl := (lemma_clones hG hH hc hnn).1 hmax'
  refine ⟨hl.1, fun σ hσ ⟨c, hagr, hb⟩ => ?_⟩
  have hσ' : IsMaxL G σ := hσ
  set s := ∑ k, π' (.inr k) with hs_def
  have hs0 : 0 ≤ s := sum_nonneg fun k _ => hnn _
  have hmnone : merge π' none = s := rfl
  -- a maximal division of the clones
  obtain ⟨d₀, hd₀⟩ := exists_maxL hH
  -- the division of π′ when it gives the clones something, otherwise d₀
  let d : X → ℝ := if 0 < s then division π' else d₀
  have hd : IsMaxL H d := by
    by_cases h : 0 < s
    · simp only [d, h, ↓reduceIte]; exact hl.2 h
    · simp only [d, h, ↓reduceIte]; exact hd₀
  -- the composed lottery agrees with π′ on the clones when σ gives x the share s
  have hagrX : σ none = s → ∀ k, compose σ d (.inr k) = π' (.inr k) := by
    intro hsn k
    simp only [compose, hsn]
    by_cases h : 0 < s
    · simp only [d, h, ↓reduceIte, division]
      rw [← hs_def]; field_simp
    · have h0 : s = 0 := le_antisymm (not_lt.1 h) hs0
      have : π' (.inr k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn (.inr l))).1 (by rw [← hs_def]; exact h0) k (mem_univ k)
      rw [this, h0, zero_mul]
  apply hπ'.2 _ (compose_max hG hH hc hσ' hd)
  cases c with
  | some u =>
    -- the first difference at an outsider
    refine ⟨.inl u, fun e he => ?_, hb⟩
    cases e with
    | inl v => exact hagr (some v) ((hr.out_out v u).1 he)
    | inr k => exact hagrX (hagr none ((hr.cl_out k u).1 he)) k
  | none =>
    -- the first difference at x
    have hout : ∀ v : O, r (some v) < r none → σ (some v) = π' (.inl v) :=
      fun v hv => hagr (some v) hv
    by_cases hpos : 0 < s
    · -- scale the division of π′: take the highest clone it gives something
      obtain ⟨k, hk, hkmin⟩ := (univ.filter fun k => 0 < π' (.inr k)).exists_min_image
        (fun k => r' (.inr k)) (by
          by_contra h
          rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
          have : s = 0 := sum_eq_zero fun k _ => le_antisymm (not_lt.1 (h (mem_univ k))) (hnn _)
          linarith)
      have hk' : 0 < π' (.inr k) := (mem_filter.1 hk).2
      have hσd : ∀ l, compose σ d (.inr l) = σ none / s * π' (.inr l) := by
        intro l
        simp only [compose, d, hpos, ↓reduceIte, division]
        rw [← hs_def]; ring
      refine ⟨.inr k, fun e he => ?_, ?_⟩
      · cases e with
        | inl v => exact hout v ((hr.out_cl v k).1 he)
        | inr l =>
          have hl0 : π' (.inr l) = 0 := by
            by_contra hne
            have := hkmin l (by simp [lt_of_le_of_ne (hnn _) (Ne.symm hne)])
            omega
          rw [hσd, hl0, mul_zero]
      · rw [hσd]
        have hb' : Better up (σ none) s := hb
        cases up
        · simp only [Better, Bool.false_eq_true, ↓reduceIte] at hb' ⊢
          have : σ none / s < 1 := (div_lt_one hpos).2 hb'
          nlinarith
        · simp only [Better, ↓reduceIte] at hb' ⊢
          have : 1 < σ none / s := (one_lt_div hpos).2 hb'
          nlinarith
    · -- x had nothing: only better if larger; take the highest clone of d₀
      have h0 : s = 0 := le_antisymm (not_lt.1 hpos) hs0
      have hzero : ∀ l, π' (.inr l) = 0 := fun l =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn (.inr l))).1 (by rw [← hs_def]; exact h0) l (mem_univ l)
      have hb' : Better up (σ none) 0 := by rw [← h0]; exact hb
      have hup : up = true := by
        cases up
        · simp only [Better, Bool.false_eq_true, ↓reduceIte] at hb'
          exact absurd (hσ'.1 none) (not_le.2 hb')
        · rfl
      subst hup
      have hdd : d = d₀ := by simp [d, hpos]
      obtain ⟨k, hk, hkmin⟩ := (univ.filter fun k => 0 < d₀ k).exists_min_image
        (fun k => r' (.inr k)) (by
          by_contra h
          rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
          have : ∑ k, d₀ k = 0 := sum_eq_zero fun k _ => le_antisymm (not_lt.1 (h (mem_univ k)))
            (hd₀.1 k)
          linarith [hd₀.2.1])
      have hk' : 0 < d₀ k := (mem_filter.1 hk).2
      refine ⟨.inr k, fun e he => ?_, ?_⟩
      · cases e with
        | inl v => exact hout v ((hr.out_cl v k).1 he)
        | inr l =>
          have hl0 : d₀ l = 0 := by
            by_contra hne
            have := hkmin l (by simp [lt_of_le_of_ne (hd₀.1 l) (Ne.symm hne)])
            omega
          simp only [compose, hdd, hl0, mul_zero, hzero]
      · simp only [Better, ↓reduceIte, compose, hdd, hzero] at hb' ⊢
        exact mul_pos hb' hk'

end Clones

/-! ### The rule -/

section Rule

variable {α : Type*} [Fintype α]

/-- The voter's best maximal lottery. -/
noncomputable def best (up : Bool) (G : α → α → ℝ) (r : α → ℕ) : α → ℝ := by
  classical
  exact if h : ∃ π, LexBest up r (maxSet G) π then Classical.choose h else 0

lemma best_spec [Nonempty α] (up : Bool) {G : α → α → ℝ} (hG : Skew G) {r : α → ℕ}
    (hr : Function.Injective r) : LexBest up r (maxSet G) (best up G r) := by
  classical
  have h := exists_lexBest up r hr (isCompact_maxSet G) (exists_maxL hG)
  simp only [best, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- **Maximal lotteries with ties broken by a random voter**: each voter's
    best maximal lottery, best first (`up`) or worst last, averaged over the
    voters ι with ballots given by their ranks. -/
noncomputable def rule {ι : Type*} [Fintype ι] (up : Bool) (G : α → α → ℝ) (r : ι → α → ℕ) :
    α → ℝ := fun a => ∑ v, best up G (r v) a / Fintype.card ι

/-- Where the maximal lottery is unique, the rule gives it. -/
theorem rule_unique {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty α] (up : Bool)
    {G : α → α → ℝ} (hG : Skew G) {r : ι → α → ℕ} (hr : ∀ v, Function.Injective (r v))
    {π : α → ℝ} (hu : ∀ σ, IsMaxL G σ ↔ σ = π) : rule up G r = π := by
  funext a
  have hb : ∀ v, best up G (r v) = π := fun v => (hu _).1 (best_spec up hG (hr v)).1
  simp only [rule, hb, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- At a full tie every lottery is maximal, and the voter's best maximal
    lottery puts everything on the voter's first candidate t: best first
    reads the ranks of the ballot, where t has the least rank, and worst
    last the ranks of the reversed ballot, where t has the largest. -/
theorem best_full_tie [Nonempty α] (up : Bool) {r : α → ℕ} (hr : Function.Injective r)
    {t : α} (ht : ∀ a, a ≠ t → if up then r t < r a else r a < r t) [DecidableEq α] :
    best up (fun _ _ => 0) r = Pi.single t 1 := by
  have hskew : Skew (fun _ _ : α => (0 : ℝ)) := fun _ _ => by simp
  have hmax : ∀ σ, IsMaxL (fun _ _ : α => (0 : ℝ)) σ ↔ (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = 1 := by
    intro σ; simp [IsMaxL]
  have hδ : LexBest up r (maxSet fun _ _ => 0) (Pi.single t 1) := by
    refine ⟨(hmax _).2 ⟨fun a => by by_cases h : a = t <;> simp [h], by simp⟩, ?_⟩
    rintro σ hσ ⟨c, hagr, hb⟩
    obtain ⟨hnn, hsum⟩ := (hmax σ).1 hσ
    have hle : ∀ a, σ a ≤ 1 := fun a => hsum ▸ single_le_sum (fun b _ => hnn b) (mem_univ a)
    cases up
    · simp only [Better, Bool.false_eq_true, ↓reduceIte] at hb ht
      by_cases hct : c = t
      · subst hct
        -- every other candidate is above t in the reversed ballot, and gets 0
        have hz : ∀ a, a ≠ c → σ a = 0 := fun a ha => by
          rw [hagr a (ht a ha)]; simp [ha]
        have : σ c = 1 := by
          rw [← hsum, ← add_sum_erase _ _ (mem_univ c), sum_eq_zero fun a ha => hz a (ne_of_mem_erase ha),
            add_zero]
        simp [this] at hb
      · simp only [Pi.single_apply, hct, ↓reduceIte] at hb
        linarith [hnn c]
    · simp only [Better, ↓reduceIte] at hb ht
      by_cases hct : c = t
      · subst hct; simp at hb; linarith [hle c]
      · have h1 : σ t = 1 := by rw [hagr t (ht c hct)]; simp
        have : σ c = 0 := by
          have := add_sum_erase _ σ (mem_univ t)
          rw [hsum, h1] at this
          have h0 : ∑ a ∈ univ.erase t, σ a = 0 := by linarith
          exact (sum_eq_zero_iff_of_nonneg fun a _ => hnn a).1 h0 c (mem_erase.2 ⟨hct, mem_univ c⟩)
        simp only [Pi.single_apply, hct, ↓reduceIte, this] at hb
        exact lt_irrefl _ hb
  exact lexBest_unique (best_spec up hskew hr) hδ

/-- **Proposition 15 (c).** At a full tie, maximal lotteries with ties broken
    by best first or worst last are random ballot: every voter's first
    candidate gets the voter's share. -/
theorem rule_full_tie [Nonempty α] [DecidableEq α] {ι : Type*} [Fintype ι] (up : Bool)
    {r : ι → α → ℕ} (hr : ∀ v, Function.Injective (r v)) (top : ι → α)
    (ht : ∀ v a, a ≠ top v → if up then r v (top v) < r v a else r v a < r v (top v)) :
    rule up (fun _ _ => 0) r = fun a => ∑ v, (Pi.single (top v) (1 : ℝ) : α → ℝ) a / (Fintype.card ι : ℝ) := by
  funext a
  simp only [rule]
  refine sum_congr rfl fun v _ => ?_
  rw [best_full_tie up (hr v) (ht v)]

end Rule

section RuleClones

variable {O X : Type*} [Fintype O] [Fintype X]

omit [Fintype O] in
lemma merge_sum {ι : Type*} [Fintype ι] (f : ι → O ⊕ X → ℝ) (c : ℝ) :
    merge (fun a => ∑ v, f v a / c) = fun b => ∑ v, merge (f v) b / c := by
  funext b
  cases b with
  | none => simp only [merge]; rw [sum_comm]; simp [sum_div]
  | some u => rfl

/-- **Propositions 6 and 15 (a), condition 1′.** Maximal lotteries with ties
    broken by a random voter's best maximal lottery, best first or worst
    last, are independent of clones: when x is replaced by the clones X,
    with every voter's ballot keeping the clones together in the place of
    x, the lottery of p′ merges to that of p. -/
theorem rule_clones [Nonempty X] {ι : Type*} [Fintype ι] (up : Bool)
    {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ} (hG : Skew G)
    (hG' : Skew G') (hH : Skew H) (hc : CloneMargins G G' H) {r : ι → Option O → ℕ}
    {r' : ι → O ⊕ X → ℕ} (hr : ∀ v, Function.Injective (r v))
    (hr' : ∀ v, Function.Injective (r' v)) (hcr : ∀ v, CloneRanks (r v) (r' v)) :
    merge (rule up G' r') = rule up G r := by
  unfold rule
  rw [merge_sum]
  funext b
  refine sum_congr rfl fun v _ => ?_
  congr 1
  have h' := best_spec up hG' (hr' v)
  have h := merge_lexBest hG hH hc (hcr v) h'
  rw [lexBest_unique h (best_spec up hG (hr v))]

end RuleClones

/-! ### Proposition 7 (a) -/

section Prop7

variable {α : Type*} [Fintype α]

/-- Two maximal lotteries: πᵀG vanishes wherever the other gives
    probability. -/
lemma vanish_of_max {G : α → α → ℝ} (hG : Skew G) {π ρ : α → ℝ} (hπ : IsMaxL G π)
    (hρ : IsMaxL G ρ) {y : α} (hy : 0 < ρ y) : ∑ x, π x * G x y = 0 := by
  -- πᵀGρ ≥ 0 and ρᵀGπ ≥ 0 are negatives of each other
  have h1 : 0 ≤ ∑ y, ρ y * ∑ x, π x * G x y :=
    sum_nonneg fun y _ => mul_nonneg (hρ.1 y) (hπ.2.2 y)
  have h2 : 0 ≤ ∑ y, π y * ∑ x, ρ x * G x y :=
    sum_nonneg fun y _ => mul_nonneg (hπ.1 y) (hρ.2.2 y)
  have hneg : ∑ y, ρ y * ∑ x, π x * G x y = -∑ y, π y * ∑ x, ρ x * G x y := by
    simp only [mul_sum, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hG]; ring
  have hzero : ∑ y, ρ y * ∑ x, π x * G x y = 0 := by linarith
  have := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hρ.1 y) (hπ.2.2 y)).1 hzero y
    (mem_univ y)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact h

/-- The essential candidates: those some maximal lottery gives probability. -/
def Essential (G : α → α → ℝ) (y : α) : Prop := ∃ ρ, IsMaxL G ρ ∧ 0 < ρ y

open Classical in
/-- **Proposition 7 (a).** Every maximal lottery gives probability only to
    essential candidates, and restricted to them it lies in the kernel of
    their margins. -/
theorem prop7a {G : α → α → ℝ} (hG : Skew G) {π : α → ℝ} (hπ : IsMaxL G π) :
    (∀ x, ¬ Essential G x → π x = 0) ∧
      ∀ y, Essential G y → ∑ x ∈ univ.filter (Essential G), π x * G x y = 0 := by
  have hout : ∀ x, ¬ Essential G x → π x = 0 := fun x hx =>
    le_antisymm (not_lt.1 fun h => hx ⟨π, hπ, h⟩) (hπ.1 x)
  refine ⟨hout, fun y ⟨ρ, hρ, hy⟩ => ?_⟩
  rw [← vanish_of_max hG hπ hρ hy, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · rw [hout x h, zero_mul]

end Prop7

/-! ### Proposition 7 (c), by determinants -/

section Prop7c

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The margins among the candidates of S. -/
def sub (G : α → α → ℝ) (S : Finset α) : Matrix S S ℝ := Matrix.of fun i j => G i j

/-- If the margins among S are invertible, a vector on S that no candidate
    of S gains against is zero. -/
lemma ker_zero {G : α → α → ℝ} {S : Finset α} (hdet : (sub G S).det ≠ 0) {z : α → ℝ}
    (hout : ∀ x, x ∉ S → z x = 0) (hk : ∀ y ∈ S, ∑ x, z x * G x y = 0) : ∀ x, z x = 0 := by
  have hv : Matrix.vecMul (fun i : S => z i) (sub G S) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, sub, Matrix.of_apply, Pi.zero_apply]
    rw [← hk j j.2, Finset.sum_coe_sort S (fun x => z x * G x j)]
    rw [← sum_subset (subset_univ S) (fun x _ hx => by rw [hout x hx, zero_mul])]
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  intro x
  by_cases hx : x ∈ S
  · exact congrFun h0 ⟨x, hx⟩
  · exact hout x hx

/-- **Uniqueness from determinants.** If the margins among every even set of
    candidates are invertible, there is at most one maximal lottery. This is
    the contrapositive of Proposition 7 (b), with determinants in place of
    Pfaffians (the Pfaffian is zero exactly when the determinant is). -/
theorem unique_of_det {G : α → α → ℝ} (hG : Skew G)
    (hdet : ∀ S : Finset α, Even S.card → (sub G S).det ≠ 0) {p q : α → ℝ} (hp : IsMaxL G p)
    (hq : IsMaxL G q) : p = q := by
  have hvp : ∀ y, (0 < p y ∨ 0 < q y) → ∑ x, p x * G x y = 0 := by
    rintro y (h | h)
    · exact zero_of_pos hG hp h
    · exact vanish_of_max hG hp hq h
  have hvq : ∀ y, (0 < p y ∨ 0 < q y) → ∑ x, q x * G x y = 0 := by
    rintro y (h | h)
    · exact vanish_of_max hG hq hp h
    · exact zero_of_pos hG hq h
  set T := univ.filter fun y => 0 < p y ∨ 0 < q y
  have hpT : ∀ x, x ∉ T → p x = 0 := fun x hx =>
    le_antisymm (not_lt.1 fun h => hx (by simp [T, h])) (hp.1 x)
  have hqT : ∀ x, x ∉ T → q x = 0 := fun x hx =>
    le_antisymm (not_lt.1 fun h => hx (by simp [T, h])) (hq.1 x)
  have hmemT : ∀ y ∈ T, 0 < p y ∨ 0 < q y := fun y hy => (mem_filter.1 hy).2
  -- a candidate that p gives probability
  obtain ⟨e, he⟩ : ∃ e, 0 < p e := by
    by_contra h
    push Not at h
    have : ∑ x, p x = 0 := sum_eq_zero fun x _ => le_antisymm (h x) (hp.1 x)
    linarith [hp.2.1]
  have heT : e ∈ T := by simp [T, he]
  rcases Nat.even_or_odd T.card with hT | hT
  · -- T even: p would vanish
    have := ker_zero (hdet T hT) hpT (fun y hy => hvp y (hmemT y hy)) e
    linarith
  · -- T odd: remove e
    set S := T.erase e
    have hS : Even S.card := by
      rw [card_erase_of_mem heT]
      obtain ⟨k, hk⟩ := hT
      exact ⟨k, by omega⟩
    let z : α → ℝ := fun x => q e * p x - p e * q x
    have hz := ker_zero (hdet S hS) (z := z)
      (by
        intro x hx
        by_cases hxe : x = e
        · subst hxe; simp [z]; ring
        · have hxT : x ∉ T := fun h => hx (mem_erase.2 ⟨hxe, h⟩)
          simp [z, hpT x hxT, hqT x hxT])
      (by
        intro y hy
        have hyT := mem_of_mem_erase hy
        simp only [z, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
        rw [hvp y (hmemT y hyT), hvq y (hmemT y hyT)]
        ring)
    have hrel : ∀ x, q e * p x = p e * q x := fun x => by
      have := hz x; simp only [z] at this; linarith
    have hqe : q e = p e := by
      have h1 : ∑ x, q e * p x = ∑ x, p e * q x := sum_congr rfl fun x _ => hrel x
      rw [← mul_sum, ← mul_sum, hp.2.1, hq.2.1] at h1
      linarith
    funext x
    have := hrel x
    rw [hqe] at this
    exact mul_left_cancel₀ he.ne' this

omit [Fintype α] in
/-- An even skew-symmetric integer matrix with odd entries off the diagonal
    has odd determinant, hence not zero: modulo 2 it is J − I, whose
    determinant is 1 + the size by the matrix determinant lemma. -/
lemma det_ne_zero_of_odd {G : α → α → ℤ} (hodd : ∀ x y, x ≠ y → Odd (G x y))
    (hdiag : ∀ x, G x x = 0) {S : Finset α} (hS : Even S.card) :
    (sub (fun x y => (G x y : ℝ)) S).det ≠ 0 := by
  let A : Matrix S S ℤ := Matrix.of fun i j => G i j
  have hR : sub (fun x y => (G x y : ℝ)) S = (Int.castRingHom ℝ).mapMatrix A := by
    ext i j; simp [sub, A]
  rw [hR, ← RingHom.map_det]
  have hZ : (Int.castRingHom (ZMod 2)).mapMatrix A =
      1 + Matrix.replicateCol Unit (fun _ : S => (1 : ZMod 2)) *
        Matrix.replicateRow Unit (fun _ : S => (1 : ZMod 2)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply, eq_intCast,
      Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, mul_one, Finset.univ_unique, Finset.sum_singleton]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hdiag]; rfl
    · have : (i : α) ≠ j := fun h => hij (Subtype.ext h)
      simp [hij, ZMod.intCast_eq_one_iff_odd.2 (hodd _ _ this)]
  have hdet : ((A.det : ℤ) : ZMod 2) = 1 := by
    have := (Int.castRingHom (ZMod 2)).map_det A
    rw [hZ, Matrix.det_one_add_replicateCol_mul_replicateRow] at this
    simp only [eq_intCast] at this
    rw [this]
    simp only [dotProduct, mul_one, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    obtain ⟨k, hk⟩ := hS
    rw [hk]
    push_cast
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  intro h
  simp only [eq_intCast, Int.cast_eq_zero] at h
  rw [h] at hdet
  simp at hdet

/-- **Proposition 7 (c)** (Laffond, Laslier and Le Breton 1997). If all
    margins are odd, the maximal lottery is unique. -/
theorem prop7c {G : α → α → ℤ} (hskew : ∀ x y, G x y = -G y x)
    (hodd : ∀ x y, x ≠ y → Odd (G x y)) {p q : α → ℝ}
    (hp : IsMaxL (fun x y => (G x y : ℝ)) p) (hq : IsMaxL (fun x y => (G x y : ℝ)) q) :
    p = q := by
  have hdiag : ∀ x, G x x = 0 := fun x => by have := hskew x x; omega
  exact unique_of_det (fun a b => by simp [hskew a b]) (fun S hS => det_ne_zero_of_odd hodd hdiag hS)
    hp hq

end Prop7c

/-! ### Proposition 7 (c) for profiles of strict rankings -/

section Prop7cProfile

open EqualityVA

variable {m : ℕ}

lemma mem_of_valid {b : List (Fin m)} (hb : ValidB b) (x : Fin m) : x ∈ b := by
  have : b.toFinset = univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hb.1, hb.2, Fintype.card_fin])
  have hx : x ∈ b.toFinset := this ▸ mem_univ x
  simpa using hx

/-- One voter's contribution to the margin of x over y. -/
def term (b : List (Fin m)) (x y : Fin m) : ℤ :=
  if above b x y then 1 else if above b y x then -1 else 0

lemma term_skew {b : List (Fin m)} (hb : ValidB b) (x y : Fin m) : term b x y = -term b y x := by
  unfold term above
  by_cases hxy : x = y
  · subst hxy
    have : ¬ List.Sublist [x, x] b := fun h => (List.nodup_iff_sublist.1 hb.1) x h
    simp [this]
  rcases pair_total (mem_of_valid hb x) (mem_of_valid hb y) hxy with h | h
  · have h' : ¬ List.Sublist [y, x] b := fun h' => hxy (pair_antisymm hb.1 h h')
    simp [h, h']
  · have h' : ¬ List.Sublist [x, y] b := fun h' => hxy (pair_antisymm hb.1 h' h)
    simp [h, h']

lemma term_odd {b : List (Fin m)} (hb : ValidB b) {x y : Fin m} (hxy : x ≠ y) :
    (term b x y : ZMod 2) = 1 := by
  unfold term above
  rcases pair_total (mem_of_valid hb x) (mem_of_valid hb y) hxy with h | h
  · simp [h]
  · have h' : ¬ List.Sublist [x, y] b := fun h' => hxy (pair_antisymm hb.1 h' h)
    simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte, h, decide_true]
    decide

lemma margZ_eq (p : Multiset (List (Fin m))) (x y : Fin m) :
    margZ p x y = (p.map fun b => term b x y).sum := rfl

lemma margZ_skew {p : Multiset (List (Fin m))} (hp : ValidP p) (x y : Fin m) :
    margZ p x y = -margZ p y x := by
  rw [margZ_eq, margZ_eq, ← Multiset.sum_map_neg]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => term_skew (hp b hb) x y)

lemma margZ_parity {p : Multiset (List (Fin m))} (hp : ValidP p) {x y : Fin m} (hxy : x ≠ y) :
    (margZ p x y : ZMod 2) = p.card := by
  induction p using Multiset.induction_on with
  | empty => simp [margZ]
  | cons b p ih =>
    have hb := hp b (Multiset.mem_cons_self b p)
    have ih := ih (fun c hc => hp c (Multiset.mem_cons_of_mem hc))
    rw [margZ_eq] at ih ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, ih, term_odd hb hxy,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- **Proposition 7 (c) for profiles.** With an odd number of voters, all
    holding strict rankings, the maximal lottery is unique. -/
theorem prop7c_profile {p : Multiset (List (Fin m))} (hp : ValidP p) (hodd : Odd p.card)
    {π σ : Fin m → ℝ} (hπ : IsMaxLot p π) (hσ : IsMaxLot p σ) : π = σ := by
  refine prop7c (G := margZ p) (margZ_skew hp) (fun x y hxy => ?_) hπ hσ
  rw [← ZMod.intCast_eq_one_iff_odd, margZ_parity hp hxy]
  obtain ⟨k, hk⟩ := hodd
  rw [hk]; push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]; ring

lemma margZ_add (p q : Multiset (List (Fin m))) (x y : Fin m) :
    margZ (p + q) x y = margZ p x y + margZ q x y := by
  simp [margZ_eq, Multiset.map_add, Multiset.sum_add]

lemma term_reverse {b : List (Fin m)} (hb : ValidB b) (x y : Fin m) :
    term b.reverse x y = -term b x y := by
  rw [term_skew hb x y, neg_neg]
  simp [term, above, List.sublist_reverse_iff]

lemma margZ_pair {b : List (Fin m)} (hb : ValidB b) (x y : Fin m) : margZ (pair b) x y = 0 := by
  simp [pair, margZ_eq, term_reverse hb]

/-- A balanced profile adds nothing to any margin and an even number of
    voters. -/
lemma balanced_margZ {Q : Multiset (List (Fin m))} (hQ : Balanced Q) :
    (∀ x y, margZ Q x y = 0) ∧ Even Q.card := by
  obtain ⟨bs, hbs, rfl⟩ := hQ
  induction bs with
  | nil => simp [margZ]
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := ih (fun c hc => hbs c (by simp [hc]))
    refine ⟨fun x y => ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [margZ_add, margZ_pair (hbs b (by simp)), h1, add_zero]
    · simp only [List.map_cons, List.sum_cons, Multiset.card_add]
      have : (pair b).card = 2 := by simp [pair]
      rw [this]
      exact Even.add even_two h2

/-- The rule gives the maximal lottery wherever it is unique. -/
def GivesUnique (L : Rule m) : Prop :=
  ∀ p π, ValidP p → (∀ σ, IsMaxLot p σ ↔ σ = π) → L p = π

/-- **Odd electorates are settled**, for every rule that gives the maximal
    lottery wherever it is unique. -/
theorem settled_of_odd (hm : 0 < m) {L : Rule m} (hL : GivesUnique L)
    {p : Multiset (List (Fin m))} (hp : ValidP p) (hodd : Odd p.card) : Settled L p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hskew : Skew (fun x y => (margZ p x y : ℝ)) := fun a b => by
    simp only [margZ_skew hp a b, Int.cast_neg]
  obtain ⟨π, hπ⟩ := exists_maxL hskew
  have huniq : ∀ σ, IsMaxLot p σ ↔ σ = π :=
    fun σ => ⟨fun h => prop7c_profile hp hodd h hπ, fun h => h ▸ hπ⟩
  intro Q hQ
  obtain ⟨hm0, hev⟩ := balanced_margZ hQ
  have hpQ : ValidP (p + Q) := validP_add hp (validP_balanced hQ)
  have hsame : ∀ σ, IsMaxLot (p + Q) σ ↔ IsMaxLot p σ := by
    intro σ
    simp only [IsMaxLot, margZ_add, hm0, add_zero]
  rw [hL p π hp huniq, hL (p + Q) π hpQ (fun σ => (hsame σ).trans (huniq σ))]

/-- **Condition 2′ of Propositions 6 and 15**, for strict rankings: every
    tie becomes settled when any one strict ballot is added, since a tie has
    an even number of voters. -/
theorem tie_one_ballot (hm : 0 < m) {L : Rule m} (hL : GivesUnique L)
    {p : Multiset (List (Fin m))} (hp : ValidP p) (htie : ¬ Settled L p) {r : List (Fin m)}
    (hr : ValidB r) : Settled L (p + {r}) := by
  have hev : Even p.card := by
    rcases Nat.even_or_odd p.card with h | h
    · exact h
    · exact absurd (settled_of_odd hm hL hp h) htie
  apply settled_of_odd hm hL (validP_add hp (fun b hb => by simp at hb; exact hb ▸ hr))
  simpa using hev.add_one

end Prop7cProfile

/-! ### Proposition 9, by determinants -/

section Prop9

open Matrix

/-- The margins of the ranking 0, 1, …, n − 1 among its candidates. -/
def T (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i < j then 1 else if j < i then -1 else 0

/-- The margins of the first two. -/
def A2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

instance : Invertible A2 where
  invOf := !![0, -1; 1, 0]
  invOf_mul_self := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Fin.sum_univ_two]
  mul_invOf_self := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Removing the first two candidates of a ranking leaves the determinant of
    the margins unchanged: the Schur complement is the matrix of the rest. -/
lemma det_T_add_two (n : ℕ) : (T (n + 2)).det = (T n).det := by
  let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  have h : reindex e.symm e.symm (T (n + 2)) =
      fromBlocks A2 (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => -1) (T n) := by
    have hl : ∀ a, (e (.inl a) : ℕ) = a := fun a => by simp [e]
    have hv : ∀ a, (e (.inr a) : ℕ) = 2 + a := fun a => by simp [e]; omega
    ext (i | i) (j | j) <;>
      simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, T,
        Fin.lt_def, hl, hv]
    · fin_cases i <;> fin_cases j <;> simp [A2]
    · have := i.isLt
      simp [show (i : ℕ) < 2 + j by omega]
    · have := j.isLt
      simp [show ¬ (2 + (i : ℕ) < j) by omega, show (j : ℕ) < 2 + i by omega]
    · simp only [add_lt_add_iff_left]
  rw [← det_reindex_self e.symm, h, det_fromBlocks₁₁]
  have hA : A2.det = 1 := by simp [det_fin_two, A2]
  have hS : (Matrix.of fun _ _ => (-1 : ℤ) : Matrix (Fin n) (Fin 2) ℤ) * ⅟A2 *
      (Matrix.of fun _ _ => (1 : ℤ) : Matrix (Fin 2) (Fin n) ℤ) = 0 := by
    have hinv : ⅟A2 = !![0, -1; 1, 0] := rfl
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv]
  rw [hA, hS, sub_zero, one_mul]

lemma det_T_even (k : ℕ) : (T (2 * k)).det = 1 := by
  induction k with
  | zero => simp [T]
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, det_T_add_two, ih]

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- **The margins of one strict ranking among an even set of candidates have
    determinant 1** (the square of its Pfaffian, which is 1). -/
lemma det_ballot {r : α → ℕ} (hr : Function.Injective r) {S : Finset α} (hS : Even S.card) :
    (Matrix.of fun i j : S => Schulze.ballot r i j).det = 1 := by
  set n := S.card
  have hcard : (S.image r).card = n := card_image_of_injective _ hr
  let o : Fin n ≃o S.image r := (S.image r).orderIsoOfFin hcard
  let ψ : S ≃ S.image r := Equiv.ofBijective (fun x => ⟨r x, mem_image_of_mem r x.2⟩) ⟨
    fun x y h => Subtype.ext (hr (congrArg Subtype.val h)),
    fun ⟨v, hv⟩ => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  let e : Fin n ≃ S := o.toEquiv.trans ψ.symm
  have hre : ∀ i, r (e i) = (o i : ℕ) := by
    intro i
    have : ψ (e i) = o i := by simp [e]
    exact congrArg Subtype.val this
  have h : reindex e.symm e.symm (Matrix.of fun i j : S => Schulze.ballot r i j) = T n := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, of_apply, Schulze.ballot, T,
      hre]
    have hlt : ∀ a b : Fin n, (o a : ℕ) < o b ↔ a < b := fun a b =>
      Subtype.coe_lt_coe.trans o.lt_iff_lt
    simp only [hlt]
  rw [← det_reindex_self e.symm, h]
  obtain ⟨k, hk⟩ := hS
  rw [show n = 2 * k by omega]
  exact det_T_even k

/-- **Proposition 9.** For integer margins G, a strict ranking r and k ≥ 2,
    the margins of k copies of the profile together with the ballot r,
    k G + R, have a unique maximal lottery: modulo k they are the margins
    R of r, whose determinant among every even set of candidates is 1. -/
theorem prop9 {G : α → α → ℤ} (hskew : ∀ x y, G x y = -G y x) {r : α → ℕ}
    (hr : Function.Injective r) {k : ℕ} (hk : 2 ≤ k) {p q : α → ℝ}
    (hp : IsMaxL (fun x y => ((k * G x y + Schulze.ballot r x y : ℤ) : ℝ)) p)
    (hq : IsMaxL (fun x y => ((k * G x y + Schulze.ballot r x y : ℤ) : ℝ)) q) : p = q := by
  have hb : ∀ x y, Schulze.ballot r x y = -Schulze.ballot r y x := by
    intro x y; unfold Schulze.ballot; split_ifs <;> omega
  refine unique_of_det (fun a b => by simp only [hskew a b, hb a b]; push_cast; ring)
    (fun S hS => ?_) hp hq
  let A : Matrix S S ℤ := Matrix.of fun i j => k * G i j + Schulze.ballot r i j
  have hR : sub (fun x y => ((k * G x y + Schulze.ballot r x y : ℤ) : ℝ)) S =
      (Int.castRingHom ℝ).mapMatrix A := by
    ext i j; simp [sub, A]
  rw [hR, ← RingHom.map_det]
  have : Fact (1 < k) := ⟨by omega⟩
  have hZ : (Int.castRingHom (ZMod k)).mapMatrix A =
      (Int.castRingHom (ZMod k)).mapMatrix (Matrix.of fun i j : S => Schulze.ballot r i j) := by
    ext i j
    simp [A]
  have hdet : ((A.det : ℤ) : ZMod k) = 1 := by
    have h1 := (Int.castRingHom (ZMod k)).map_det A
    rw [hZ, ← RingHom.map_det, det_ballot hr hS] at h1
    simpa using h1
  intro h
  simp only [eq_intCast, Int.cast_eq_zero] at h
  rw [h] at hdet
  simp at hdet

end Prop9

/-! ### Two cycles apart (*How Cycles Compose*, Section 2) -/

section CyclesApart

/-- The margins of a cycle of three, 0 → 1 → 2 → 0, each beating the next by one. -/
def cyc3 (i j : Fin 3) : ℝ := if j = i + 1 then 1 else if i = j + 1 then -1 else 0

/-- Two cycles of three apart: a, b, c (`Sum.inl`) with margin μ inside, d, e, f (`Sum.inr`)
    with margin ν inside, and every comparison between the two groups tied. -/
def apart (μ ν : ℝ) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℝ
  | Sum.inl i, Sum.inl j => μ * cyc3 i j
  | Sum.inr i, Sum.inr j => ν * cyc3 i j
  | _, _ => 0

/-- The mixture with weight t on the uniform lottery of a, b, c and 1 − t on that of d, e, f. -/
noncomputable def mixApart (t : ℝ) : Fin 3 ⊕ Fin 3 → ℝ
  | Sum.inl _ => t / 3
  | Sum.inr _ => (1 - t) / 3

/-- **Two cycles apart.** For margins μ, ν > 0 inside the two cycles and all comparisons between
    them tied, the maximal lotteries are exactly the mixtures of the two uniform lotteries. -/
theorem apart_maximal {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (π : Fin 3 ⊕ Fin 3 → ℝ) :
    ClonesMaximal.IsMaxL (apart μ ν) π ↔ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ π = mixApart t := by
  have col : ∀ p : Fin 3 ⊕ Fin 3 → ℝ, ∀ b, ∑ a, p a * apart μ ν a b =
      match b with
      | Sum.inl j => μ * (p (Sum.inl (j + 2)) - p (Sum.inl (j + 1)))
      | Sum.inr j => ν * (p (Sum.inr (j + 2)) - p (Sum.inr (j + 1))) := by
    intro p b
    rcases b with j | j <;> fin_cases j <;>
      simp [Fintype.sum_sum_type, Fin.sum_univ_three, apart, cyc3] <;> ring
  constructor
  · rintro ⟨h0, h1, hb⟩
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three] at h1
    have c0 := hb (Sum.inl 0); have c1 := hb (Sum.inl 1); have c2 := hb (Sum.inl 2)
    have d0 := hb (Sum.inr 0); have d1 := hb (Sum.inr 1); have d2 := hb (Sum.inr 2)
    simp only [col] at c0 c1 c2 d0 d1 d2
    simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at c0 c1 c2 d0 d1 d2
    have a1 : π (Sum.inl 0) = π (Sum.inl 1) := by nlinarith
    have a2 : π (Sum.inl 1) = π (Sum.inl 2) := by nlinarith
    have b1 : π (Sum.inr 0) = π (Sum.inr 1) := by nlinarith
    have b2 : π (Sum.inr 1) = π (Sum.inr 2) := by nlinarith
    refine ⟨3 * π (Sum.inl 0), by linarith [h0 (Sum.inl 0)], by linarith [h0 (Sum.inr 0)], ?_⟩
    funext x
    rcases x with j | j <;> fin_cases j <;> simp [mixApart] <;> linarith
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨fun x => by rcases x with j | j <;> simp [mixApart] <;> linarith, ?_, fun b => ?_⟩
    · simp [Fintype.sum_sum_type, mixApart]; ring
    · rw [col]; rcases b with j | j <;> simp [mixApart]

end CyclesApart

end MaximalLotteries
