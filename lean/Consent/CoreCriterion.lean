module

public import Mathlib
public import Consent.CoreDraw
public import Consent.Farkas
public import Consent.CorePairs

@[expose] public section

/-!
# The criterion for the floor

The theorem (criterion) of *CORE and the Formal Results* (`notes/consent/core-connection.md`, Section 3b,
"When the floor is the endowment"), for finitely many outcomes and participants.

The setting is that of `CoreDraw.lean`: outcomes form a finite type `X`, a lottery is a function
`L : X → ℝ` that is non-negative and adds up to one, `eu L u` is its expected utility, participant
`m` has utility `U m` and ideal `ideal m`, and `avg S` is the average over the group `S`. The
random ballot over `S` is the lottery `rb ideal S`, with `eu (rb ideal S) u` the average of
`u (ideal k)` over the members `k` (`eu_rb`). A group `S` *cannot harm* `u` at one step
(`CannotHarm`) if every lottery that each member weakly prefers to the random ballot over `S` is
worth at least the random ballot to `u`. Condition (∗) is `Star`. An individually rational
behaviour (`IR`) is an outcome law `R S` for every group: a lottery, the ideal for a single
participant, and worth at least its call (`callLaw`) to each member of a group of two or more.

* **Part 1** (`part1`). A nonempty group cannot harm `u` at one step exactly when (∗) holds. The
  direction from (∗) is the computation of `random_ballot_floor` (`cannotHarm_of_star`); the
  converse is duality for lotteries (`Farkas.lottery_dual`, from Farkas' lemma in `Farkas.lean`),
  and the slack of the dual solution has average zero under the random ballot, so it vanishes at
  the members' ideals (`star_of_cannotHarm`).
* **One layer of agreements** (`layer`, `layer_IR`, `eu_layer`). Every group of a size `s ≥ 2`
  agrees on a given lottery `M S` that its members weakly prefer to its random ballot, and every
  other group calls. The outcome law is explicit: the random ballot below size `s`, and from size
  `s` on the average of `M` over the subgroups of size `s` (`avgP`). It is a call above size `s`
  because a subgroup of size `s` lies inside `T ∖ {k}` for exactly `|T| − s` members `k`
  (`avgP_call`, from the count of `CoreDraw.holdings_decomposition`), and the random ballot is the
  average of the random ballots of the subgroups of any size (`avgP_rb`).
* **Part 3** (`part3`). For a participant `j`, a size `2 ≤ s ≤ n` and lotteries `L S` for the
  groups of size `s` without `j`, each weakly preferred by the members to their random ballot,
  some individually rational behaviour in which the groups containing `j` call gives `j` exactly
  the endowment less `Σ (loss of L S to j relative to the random ballot of S) / C(n, s)`.
  The largest loss is attained (`exists_worst`: the lotteries a group accepts form a closed
  subset of the compact simplex), so the bound holds with the largest losses `δ(S, j)`
  (`part3_max`).
* **Part 2** (`part2`). Equivalent: (a) no group of two or more members can harm an outsider at
  one step; (b) under every individually rational behaviour, from every group, every participant
  values the outcome at least as much as the random ballot over the group; (c) under every
  individually rational behaviour in which the groups containing `i` call, `i`'s value at the
  whole group is at least `i`'s endowment, for every `i`. (a) gives (b) by the induction of
  `random_ballot_floor`, using part 1's notion directly with the outcome law as the lottery; (c)
  gives (a) by part 3 with a single harmful group.

Differences from the note.

* *Part 1* holds for every utility `u` and every nonempty group, the outsider's or not, and uses
  the ideals only through the random ballot: they need not be the members' best outcomes. Lean proves the duality only in the direction needed (Farkas' lemma, not equality of
  the values).
* *Part 2 (a)* is over groups of two or more. A single participant is never asked to agree: the
  outcome from `{m}` is `m`'s ideal. If an ideal is not `m`'s unique best outcome, a lottery `m`
  weakly prefers to it can be worse for someone else, so "no group can harm" read literally for
  single participants is stronger than needed and can fail while (b) and (c) hold: with two
  participants m and j and two outcomes, m indifferent between them and j's ideal and m's ideal
  the first, `{m}` can harm j with the second outcome, but the only lottery j accepts at
  `{m, j}` is the first.
* *Part 2 (c)* is stated for behaviours in which the groups containing `i` call, which is how the
  note defines `G_i` (i refuses every proposal and calls); (b) is over all individually rational
  behaviours. Since (c) implies (a), the two readings of `G_i = e_i` agree.
* *Part 3* needs `s ≥ 2`, for the reason of part 2 (a).

Three participants under distance (`three_distance`): with outcomes at points of a Euclidean space
and losses proportional to distance, from part 2 and the proposition on pairs
(`CorePairs.pair_no_harm`): a group with an outsider is a pair, and a pair cannot harm.

Not here: the formula for the floor itself (the linear program over all sizes at once), which the
note leaves open, and the computations.
-/

open Finset

namespace CoreCriterion

open CoreDraw (avg avg_mono avg_congr avg_lin avg_erase avg_singleton eu eu_mono eu_lin eu_avg
  callLaw term_eq sum_erase_powerset)

variable {V X : Type*} [DecidableEq V] [Fintype X]

/-! ### Part 1: harm at one step -/

/-- `S` cannot harm the utility `u` at one step: every lottery that each member of `S` weakly
prefers to the random ballot over `S` is worth at least the random ballot to `u`. -/
def CannotHarm (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (u : X → ℝ) : Prop :=
  ∀ L : X → ℝ, (∀ x, 0 ≤ L x) → ∑ x, L x = 1 →
    (∀ m ∈ S, avg S (fun k => U m (ideal k)) ≤ eu L (U m)) →
    avg S (fun k => u (ideal k)) ≤ eu L u

/-- Condition (∗) for the group `S` and the utility `u`: `u` lies above a non-negative combination
of the members' utilities plus a constant, with equality at the members' ideals. -/
def Star (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (u : X → ℝ) : Prop :=
  ∃ w : V → ℝ, ∃ c : ℝ, (∀ m ∈ S, 0 ≤ w m) ∧ (∀ x, ∑ m ∈ S, w m * U m x + c ≤ u x) ∧
    (∀ k ∈ S, u (ideal k) = ∑ m ∈ S, w m * U m (ideal k) + c)

omit [DecidableEq V] in
/-- (∗) is enough: the computation of `random_ballot_floor` at one step. -/
theorem cannotHarm_of_star (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty)
    (u : X → ℝ) (h : Star U ideal S u) : CannotHarm U ideal S u := by
  obtain ⟨w, c, hw, hle, heq⟩ := h
  intro L hL0 hL1 hmem
  have hs : ∑ m ∈ S, w m * avg S (fun k => U m (ideal k)) ≤ ∑ m ∈ S, w m * eu L (U m) :=
    Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hmem m hm) (hw m hm)
  calc avg S (fun k => u (ideal k))
      = avg S (fun k => ∑ m ∈ S, w m * U m (ideal k) + c) := avg_congr S heq
    _ = ∑ m ∈ S, w m * avg S (fun k => U m (ideal k)) + c :=
        avg_lin S hS S w (fun m k => U m (ideal k)) c
    _ ≤ ∑ m ∈ S, w m * eu L (U m) + c := by linarith
    _ = eu L (fun x => ∑ m ∈ S, w m * U m x + c) := (eu_lin L hL1 S w U c).symm
    _ ≤ eu L u := eu_mono L hL0 hle

omit [DecidableEq V] in
/-- A function non-negative on `S` whose average over `S` is at most zero vanishes on `S`. -/
lemma eq_zero_of_avg_le (S : Finset V) (g : V → ℝ) (hg : ∀ k ∈ S, 0 ≤ g k) (h : avg S g ≤ 0) :
    ∀ k ∈ S, g k = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hsum : ∑ k ∈ S, g k ≤ 0 := by
    unfold avg at h
    by_contra hn
    push Not at hn
    have := mul_pos (inv_pos.2 hc) hn
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg hg).1 (le_antisymm hsum (Finset.sum_nonneg hg))

omit [DecidableEq V] in
/-- (∗) is necessary: by duality for lotteries (`Farkas.lottery_dual`). -/
theorem star_of_cannotHarm (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty)
    (u : X → ℝ) (h : CannotHarm U ideal S u) : Star U ideal S u := by
  classical
  obtain ⟨a, ha, c, hle, hr⟩ := Farkas.lottery_dual (ι := S) (fun m => U m.1)
    (fun m => avg S (fun k => U m.1 (ideal k))) u (avg S (fun k => u (ideal k)))
    (fun L hL0 hL1 hm => h L hL0 hL1 fun m hmS => hm ⟨m, hmS⟩)
  let w : V → ℝ := fun m => if hm : m ∈ S then a ⟨m, hm⟩ else 0
  have hsw : ∀ F : V → ℝ, ∑ i : S, a i * F i.1 = ∑ m ∈ S, w m * F m := fun F => by
    rw [← Finset.sum_coe_sort S (fun m => w m * F m)]
    exact Finset.sum_congr rfl fun i _ => by simp [w, i.2]
  have hw : ∀ m ∈ S, 0 ≤ w m := fun m hm => by simp only [w, hm, dite_true]; exact ha _
  have hle' : ∀ x, ∑ m ∈ S, w m * U m x + c ≤ u x := fun x => by
    rw [← hsw (fun m => U m x)]; exact hle x
  -- the slack `u − Σ w U − c` is non-negative and has average at most zero over the ideals
  have havg : avg S (fun k => u (ideal k) - (∑ m ∈ S, w m * U m (ideal k) + c)) ≤ 0 := by
    have e1 : avg S (fun k => u (ideal k) - (∑ m ∈ S, w m * U m (ideal k) + c))
        = avg S (fun k => u (ideal k)) - avg S (fun k => ∑ m ∈ S, w m * U m (ideal k) + c) := by
      unfold avg; rw [Finset.sum_sub_distrib, mul_sub]
    rw [e1, avg_lin S hS S w (fun m k => U m (ideal k)) c, ← hsw]
    linarith
  have hz := eq_zero_of_avg_le S _ (fun k _ => sub_nonneg.2 (hle' (ideal k))) havg
  exact ⟨w, c, hw, hle', fun k hk => by linarith [hz k hk]⟩

omit [DecidableEq V] in
/-- **The criterion, part 1.** A nonempty group cannot harm a utility at one step exactly when
condition (∗) holds for it. -/
theorem part1 (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty) (u : X → ℝ) :
    CannotHarm U ideal S u ↔ Star U ideal S u :=
  ⟨star_of_cannotHarm U ideal S hS u, cannotHarm_of_star U ideal S hS u⟩

/-! ### The random ballot and the averages over subgroups of one size -/

variable [DecidableEq X]

/-- The random ballot over `S`: the lottery that draws a member of `S` uniformly and takes that
member's ideal. -/
noncomputable def rb (ideal : V → X) (S : Finset V) : X → ℝ :=
  fun x => avg S (fun k => if ideal k = x then 1 else 0)

omit [DecidableEq V] in
lemma eu_rb (ideal : V → X) (S : Finset V) (u : X → ℝ) :
    eu (rb ideal S) u = avg S (fun k => u (ideal k)) := by
  unfold eu rb avg
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite, ite_mul]

omit [DecidableEq V] [Fintype X] in
lemma rb_nonneg (ideal : V → X) (S : Finset V) (x : X) : 0 ≤ rb ideal S x := by
  unfold rb avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num)

omit [DecidableEq V] in
lemma rb_sum (ideal : V → X) (S : Finset V) (hS : S.Nonempty) : ∑ x, rb ideal S x = 1 := by
  have := eu_rb ideal S (fun _ => 1)
  simp only [eu, mul_one] at this
  rw [this]
  exact CoreDraw.avg_const S hS 1

omit [Fintype X] in
lemma rb_call (ideal : V → X) (T : Finset V) (hT : 2 ≤ T.card) (x : X) :
    avg T (fun k => rb ideal (T.erase k) x) = rb ideal T x :=
  avg_erase T _ hT

/-- The lotteries that each member of `S` weakly prefers to the random ballot over `S`. -/
def Acceptable (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (L : X → ℝ) : Prop :=
  (∀ x, 0 ≤ L x) ∧ ∑ x, L x = 1 ∧ ∀ m ∈ S, avg S (fun k => U m (ideal k)) ≤ eu L (U m)

omit [DecidableEq V] in
/-- **The largest loss is attained.** Among the lotteries a nonempty group accepts there is one
worst for a given utility: they form a closed subset of the simplex, which is compact, and the
expected utility is continuous. -/
theorem exists_worst (U : V → X → ℝ) (ideal : V → X) (S : Finset V) (hS : S.Nonempty)
    (u : X → ℝ) : ∃ L, Acceptable U ideal S L ∧
      ∀ L', Acceptable U ideal S L' → eu L u ≤ eu L' u := by
  have hcont : ∀ f : X → ℝ, Continuous fun L : X → ℝ => eu L f := fun f => by
    unfold eu; fun_prop
  have hclosed : IsClosed {L : X → ℝ | Acceptable U ideal S L} := by
    simp only [Acceptable, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      ((isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const).inter
        (isClosed_biInter fun m _ => isClosed_le continuous_const (hcont _)))
  have hsub : {L : X → ℝ | Acceptable U ideal S L} ⊆ Set.Icc 0 1 := fun L hL =>
    ⟨fun x => hL.1 x, fun x => by
      have := Finset.single_le_sum (fun y _ => hL.1 y) (Finset.mem_univ x)
      rw [hL.2.1] at this; exact this⟩
  have hK := IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub
  obtain ⟨L, hL, hmin⟩ := hK.exists_isMinOn
    ⟨rb ideal S, fun x => rb_nonneg ideal S x, rb_sum ideal S hS, fun m _ => by rw [eu_rb]⟩
    (hcont u).continuousOn
  exact ⟨L, hL, fun L' hL' => hmin hL'⟩

/-- The average of `M` over the subgroups of `T` of size `s`. -/
noncomputable def avgP (s : ℕ) (M : Finset V → X → ℝ) (T : Finset V) : X → ℝ :=
  fun x => ((T.card.choose s : ℕ) : ℝ)⁻¹ * ∑ S ∈ T.powersetCard s, M S x

omit [DecidableEq V] [Fintype X] [DecidableEq X] in
lemma sum_powersetCard (A : Finset V) (s : ℕ) (G : Finset V → ℝ) :
    ∑ S ∈ A.powersetCard s, G S = ∑ S ∈ A.powerset, if S.card = s then G S else 0 := by
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]

omit [Fintype X] [DecidableEq X] in
/-- A call over the averages of the groups one removal later is the average again: a subgroup of
size `s` of `T` lies inside `T ∖ {k}` for exactly `|T| − s` members `k`. -/
lemma avgP_call (s : ℕ) (M : Finset V → X → ℝ) (T : Finset V) (hT : s < T.card) (x : X) :
    avg T (fun k => avgP s M (T.erase k) x) = avgP s M T x := by
  have hc : ∀ k ∈ T, avgP s M (T.erase k) x
      = ((T.card - 1).choose s : ℝ)⁻¹ * ∑ S ∈ (T.erase k).powerset,
          if S.card = s then M S x else 0 := by
    intro k hk
    unfold avgP
    rw [Finset.card_erase_of_mem hk, sum_powersetCard]
  unfold avg
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_erase_powerset]
  have hterm : ∀ S ∈ T.powerset, ((T.card : ℝ) - S.card) * (if S.card = s then M S x else 0)
      = ((T.card : ℝ) - s) * (if S.card = s then M S x else 0) := fun S _ => by
    split_ifs with h
    · rw [h]
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← sum_powersetCard]
  unfold avgP
  linear_combination term_eq T.card s (∑ S ∈ T.powersetCard s, M S x) hT

omit [DecidableEq V] [Fintype X] [DecidableEq X] in
lemma avgP_self (M : Finset V → X → ℝ) (T : Finset V) : avgP T.card M T = M T := by
  funext x
  simp [avgP, Finset.powersetCard_self]

omit [Fintype X] in
/-- The random ballot is the average of the random ballots over the subgroups of any size. -/
lemma avgP_rb (ideal : V → X) (s : ℕ) (hs : 1 ≤ s) :
    ∀ d : ℕ, ∀ T : Finset V, T.card = s + d → avgP s (rb ideal) T = rb ideal T := by
  intro d
  induction d with
  | zero =>
    intro T hT
    rw [add_zero] at hT
    rw [← hT, avgP_self]
  | succ d ih =>
    intro T hT
    funext x
    rw [← avgP_call s _ T (by omega) x]
    rw [avg_congr T (g := fun k => rb ideal (T.erase k) x) fun k hk => by
      rw [ih (T.erase k) (by rw [Finset.card_erase_of_mem hk]; omega)]]
    exact rb_call ideal T (by omega) x

omit [DecidableEq V] [DecidableEq X] in
lemma eu_avgP (s : ℕ) (M : Finset V → X → ℝ) (T : Finset V) (u : X → ℝ) :
    eu (avgP s M T) u = ((T.card.choose s : ℕ) : ℝ)⁻¹ * ∑ S ∈ T.powersetCard s, eu (M S) u := by
  unfold eu avgP
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring

/-! ### Individually rational behaviour, and one layer of agreements -/

/-- An individually rational behaviour: `R S` is the outcome law from the group `S`, a lottery,
the ideal of a single participant, and worth at least its call to each member of a group of two or
more. -/
def IR (U : V → X → ℝ) (ideal : V → X) (R : Finset V → X → ℝ) : Prop :=
  (∀ S x, 0 ≤ R S x) ∧ (∀ S, ∑ x, R S x = 1) ∧ (∀ j u, eu (R {j}) u = u (ideal j)) ∧
    ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (U m)) ≤ eu (R S) (U m)

/-- The behaviour in which every group of size `s` agrees on `M S` and every other group calls.
Below size `s` the outcome is the random ballot (the empty group, never reached, is given the
random ballot over everyone); from size `s` on it is the average of `M` over the subgroups of
size `s`. -/
noncomputable def layer [Fintype V] (ideal : V → X) (s : ℕ) (M : Finset V → X → ℝ) :
    Finset V → X → ℝ :=
  fun T => if T.card < s then rb ideal (if T = ∅ then univ else T) else avgP s M T

section Layer

variable [Fintype V] (ideal : V → X) (s : ℕ) (M : Finset V → X → ℝ)

omit [Fintype X] in
lemma layer_lt (T : Finset V) (hT : T.card < s) (hne : T.Nonempty) :
    layer ideal s M T = rb ideal T := by
  simp [layer, hT, hne.ne_empty]

omit [Fintype X] in
lemma layer_ge (T : Finset V) (hT : s ≤ T.card) : layer ideal s M T = avgP s M T := by
  simp [layer, not_lt.2 hT]

omit [Fintype X] in
/-- Every group of two or more calls, except that at size `s` the call is the random ballot. -/
lemma layer_call (T : Finset V) (hT : 2 ≤ T.card) :
    callLaw (layer ideal s M) T = if T.card = s then rb ideal T else layer ideal s M T := by
  funext x
  have hcard : ∀ k ∈ T, (T.erase k).card = T.card - 1 := fun k hk => Finset.card_erase_of_mem hk
  have hne : ∀ k ∈ T, (T.erase k).Nonempty := fun k hk =>
    Finset.card_pos.1 (by rw [hcard k hk]; omega)
  unfold callLaw
  rcases lt_or_ge T.card (s + 1) with h | h
  · -- at most size `s`: one removal later every group is below `s`
    rw [avg_congr T (g := fun k => rb ideal (T.erase k) x) fun k hk => by
      rw [layer_lt ideal s M _ (by rw [hcard k hk]; omega) (hne k hk)], rb_call ideal T hT x]
    split_ifs with he
    · rfl
    · rw [layer_lt ideal s M T (by omega) (Finset.card_pos.1 (by omega))]
  · simp only [show ¬ T.card = s by omega, ite_false]
    rw [layer_ge ideal s M T (by omega)]
    rw [avg_congr T (g := fun k => avgP s M (T.erase k) x) fun k hk => by
      rw [layer_ge ideal s M _ (by rw [hcard k hk]; omega)]]
    exact avgP_call s M T (by omega) x

omit [Fintype X] in
lemma layer_self (T : Finset V) (hT : T.card = s) : layer ideal s M T = M T := by
  rw [layer_ge ideal s M T hT.ge, ← hT, avgP_self]

/-- The layer is an individually rational behaviour when the agreements are lotteries that every
member weakly prefers to the random ballot. -/
lemma layer_IR [Nonempty V] (U : V → X → ℝ) (hs : 2 ≤ s) (hM0 : ∀ S : Finset V, S.card = s → ∀ x, 0 ≤ M S x)
    (hM1 : ∀ S : Finset V, S.card = s → ∑ x, M S x = 1)
    (hpref : ∀ S : Finset V, S.card = s → ∀ m ∈ S,
      avg S (fun k => U m (ideal k)) ≤ eu (M S) (U m)) :
    IR U ideal (layer ideal s M) := by
  refine ⟨fun T x => ?_, fun T => ?_, fun j u => ?_, fun T hT m hm => ?_⟩
  · unfold layer
    split_ifs with h
    · exact rb_nonneg ideal _ x
    · exact rb_nonneg ideal _ x
    · unfold avgP
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun S hS =>
        hM0 S (Finset.mem_powersetCard.1 hS).2 x)
  · unfold layer
    split_ifs with h h'
    · exact rb_sum ideal univ univ_nonempty
    · exact rb_sum ideal T (Finset.nonempty_iff_ne_empty.2 h')
    · unfold avgP
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun S hS =>
        hM1 S (Finset.mem_powersetCard.1 hS).2, Finset.sum_const, Finset.card_powersetCard,
        nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos (by omega)).ne')
  · rw [layer_lt ideal s M {j} (by simp; omega) (by simp), eu_rb, avg_singleton]
  · have hcall : avg T (fun k => eu (layer ideal s M (T.erase k)) (U m))
        = eu (callLaw (layer ideal s M) T) (U m) := (eu_avg T _ (U m)).symm
    rw [hcall, layer_call ideal s M T hT]
    split_ifs with h
    · rw [eu_rb, layer_self ideal s M T h]
      exact hpref T h m hm
    · exact le_rfl

/-- The value of the layer to a utility `u` at the whole group: the random ballot over everyone,
less the losses relative to their random ballots on the groups of size `s`, divided by their
number. -/
lemma eu_layer (hs : 1 ≤ s) (hsn : s ≤ Fintype.card V) (u : X → ℝ) :
    eu (layer ideal s M univ) u = avg univ (fun k => u (ideal k))
      - (∑ S ∈ (univ : Finset V).powersetCard s, (avg S (fun k => u (ideal k)) - eu (M S) u))
        / ((Fintype.card V).choose s : ℝ) := by
  have hC : ((Fintype.card V).choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsn).ne'
  have hrb := congrArg (fun L => eu L u)
    (avgP_rb ideal s hs (Fintype.card V - s) univ (by rw [Finset.card_univ]; omega))
  simp only [eu_avgP, eu_rb, Finset.card_univ] at hrb
  rw [layer_ge ideal s M univ (by rw [Finset.card_univ]; exact hsn), eu_avgP, Finset.card_univ,
    ← hrb, Finset.sum_sub_distrib]
  field_simp
  ring

end Layer

/-! ### Parts 2 and 3 -/

variable [Fintype V]

/-- **The criterion, part 3.** For a participant `j` and a size `s ≥ 2`, let every group of size
`s` without `j` choose a lottery `L S` that each of its members weakly prefers to its random
ballot. Then some individually rational behaviour, in which every group containing `j` calls,
gives `j` at the whole group the endowment less the sum of the losses `eu (L S) (U j)` relative
to the random ballots, divided by `C(n, s)`. -/
theorem part3 (U : V → X → ℝ) (ideal : V → X) (j : V) (s : ℕ) (hs : 2 ≤ s)
    (hsn : s ≤ Fintype.card V) (L : Finset V → X → ℝ)
    (hL0 : ∀ S : Finset V, S.card = s → j ∉ S → ∀ x, 0 ≤ L S x)
    (hL1 : ∀ S : Finset V, S.card = s → j ∉ S → ∑ x, L S x = 1)
    (hpref : ∀ S : Finset V, S.card = s → j ∉ S → ∀ m ∈ S,
      avg S (fun k => U m (ideal k)) ≤ eu (L S) (U m)) :
    ∃ R, IR U ideal R ∧ (∀ T : Finset V, j ∈ T → 2 ≤ T.card → R T = callLaw R T) ∧
      eu (R univ) (U j) = avg univ (fun k => U j (ideal k))
        - (∑ S ∈ (univ.powersetCard s).filter (fun S => j ∉ S),
            (avg S (fun k => U j (ideal k)) - eu (L S) (U j))) / ((Fintype.card V).choose s : ℝ) := by
  classical
  let M : Finset V → X → ℝ := fun S => if j ∈ S then rb ideal S else L S
  have : Nonempty V := ⟨j⟩
  have hSne : ∀ S : Finset V, S.card = s → S.Nonempty := fun S hS => Finset.card_pos.1 (by omega)
  refine ⟨layer ideal s M, layer_IR ideal s M U hs (fun S hS x => ?_) (fun S hS => ?_)
    (fun S hS m hm => ?_), fun T hj hT => ?_, ?_⟩
  · by_cases h : j ∈ S
    · simp only [M, h, ite_true]; exact rb_nonneg ideal S x
    · simp only [M, h, ite_false]; exact hL0 S hS h x
  · by_cases h : j ∈ S
    · simp only [M, h, ite_true]; exact rb_sum ideal S (hSne S hS)
    · simp only [M, h, ite_false]; exact hL1 S hS h
  · by_cases h : j ∈ S
    · simp only [M, h, ite_true, eu_rb]; exact le_rfl
    · simp only [M, h, ite_false]; exact hpref S hS h m hm
  · rw [layer_call ideal s M T hT]
    split_ifs with h
    · rw [layer_self ideal s M T h]; simp [M, hj]
    · rfl
  · rw [eu_layer ideal s M (by omega) hsn, Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : j ∈ S
    · simp [M, h, eu_rb]
    · simp [M, h]

/-- **The criterion, part 3, with the largest losses.** Let every group of size `s` without `j`
agree on a lottery worst for `j` among those its members accept (`exists_worst`); then some
individually rational behaviour, in which the groups containing `j` call, gives `j` the endowment
less the sum of the largest losses `δ(S, j)`, divided by `C(n, s)`. -/
theorem part3_max (U : V → X → ℝ) (ideal : V → X) (j : V) (s : ℕ) (hs : 2 ≤ s)
    (hsn : s ≤ Fintype.card V) :
    ∃ L : Finset V → X → ℝ,
      (∀ S : Finset V, S.card = s → j ∉ S → Acceptable U ideal S (L S) ∧
        ∀ L', Acceptable U ideal S L' → eu (L S) (U j) ≤ eu L' (U j)) ∧
      ∃ R, IR U ideal R ∧ (∀ T : Finset V, j ∈ T → 2 ≤ T.card → R T = callLaw R T) ∧
        eu (R univ) (U j) = avg univ (fun k => U j (ideal k))
          - (∑ S ∈ (univ.powersetCard s).filter (fun S => j ∉ S),
              (avg S (fun k => U j (ideal k)) - eu (L S) (U j)))
            / ((Fintype.card V).choose s : ℝ) := by
  classical
  have hw : ∀ S : Finset V, ∃ L, S.card = s → j ∉ S → Acceptable U ideal S L ∧
      ∀ L', Acceptable U ideal S L' → eu L (U j) ≤ eu L' (U j) := fun S => by
    by_cases hS : S.card = s
    · obtain ⟨L, hL⟩ := exists_worst U ideal S (Finset.card_pos.1 (by omega)) (U j)
      exact ⟨L, fun _ _ => hL⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose L hL using hw
  exact ⟨L, hL, part3 U ideal j s hs hsn L (fun S hS hj => (hL S hS hj).1.1)
    (fun S hS hj => (hL S hS hj).1.2.1) (fun S hS hj => (hL S hS hj).1.2.2)⟩

/-- **The criterion, part 2.** With finitely many participants and outcomes the following are
equivalent: (a) no group of two or more can harm an outsider at one step; (b) under every
individually rational behaviour, from every group, every participant's value is at least the
random ballot over the group; (c) under every individually rational behaviour in which the
groups containing `i` call, `i`'s value at the whole group is at least `i`'s endowment. -/
theorem part2 (U : V → X → ℝ) (ideal : V → X) :
    List.TFAE [
      ∀ S : Finset V, 2 ≤ S.card → ∀ j ∉ S, CannotHarm U ideal S (U j),
      ∀ R, IR U ideal R → ∀ S : Finset V, S.Nonempty → ∀ j,
        avg S (fun k => U j (ideal k)) ≤ eu (R S) (U j),
      ∀ R, IR U ideal R → ∀ i, (∀ T : Finset V, i ∈ T → 2 ≤ T.card → R T = callLaw R T) →
        avg univ (fun k => U i (ideal k)) ≤ eu (R univ) (U i)] := by
  tfae_have 1 → 2 := by
    intro ha R ⟨hR0, hR1, h1, hIR⟩
    suffices ∀ n : ℕ, ∀ S : Finset V, S.card = n + 1 → ∀ j,
        avg S (fun k => U j (ideal k)) ≤ eu (R S) (U j) from
      fun S hS => this (S.card - 1) S (by have := hS.card_pos; omega)
    intro n
    induction n with
    | zero =>
      intro S hS j
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
      simp [avg_singleton, h1]
    | succ n ih =>
      intro S hS
      have h2 : 2 ≤ S.card := by omega
      have hmem : ∀ m ∈ S, avg S (fun k => U m (ideal k)) ≤ eu (R S) (U m) := by
        intro m hm
        calc avg S (fun k => U m (ideal k))
            = avg S (fun k => avg (S.erase k) (fun l => U m (ideal l))) := (avg_erase S _ h2).symm
          _ ≤ avg S (fun k => eu (R (S.erase k)) (U m)) :=
              avg_mono S (fun k hk => ih (S.erase k)
                (by rw [Finset.card_erase_of_mem hk]; omega) m)
          _ ≤ eu (R S) (U m) := hIR S h2 m hm
      intro j
      by_cases hj : j ∈ S
      · exact hmem j hj
      · exact ha S h2 j hj (R S) (hR0 S) (hR1 S) hmem
  tfae_have 2 → 3 := fun hb R hR i _ => hb R hR univ ⟨i, Finset.mem_univ i⟩ i
  tfae_have 3 → 1 := by
    intro hc S hS j hj
    by_contra hn
    simp only [CannotHarm, not_forall, not_le] at hn
    obtain ⟨L, hL0, hL1, hpref, hlt⟩ := hn
    classical
    let L' : Finset V → X → ℝ := fun T => if T = S then L else rb ideal T
    have hsn : S.card ≤ Fintype.card V := Finset.card_le_univ S
    obtain ⟨R, hR, hcall, hval⟩ := part3 U ideal j S.card hS hsn L'
      (fun T hT _ x => by
        by_cases h : T = S
        · simp only [L', h, ite_true]; exact hL0 x
        · simp only [L', h, ite_false]; exact rb_nonneg ideal T x)
      (fun T hT _ => by
        by_cases h : T = S
        · simp only [L', h, ite_true]; exact hL1
        · simp only [L', h, ite_false]; exact rb_sum ideal T (Finset.card_pos.1 (by omega)))
      (fun T hT _ m hm => by
        by_cases h : T = S
        · subst h; simp only [L', ite_true]; exact hpref m hm
        · simp only [L', h, ite_false, eu_rb]; exact le_rfl)
    have hsum : ∑ T ∈ (univ.powersetCard S.card).filter (fun T => j ∉ T),
        (avg T (fun k => U j (ideal k)) - eu (L' T) (U j))
          = avg S (fun k => U j (ideal k)) - eu L (U j) := by
      rw [Finset.sum_eq_single S]
      · simp [L']
      · intro T _ hT; simp [L', hT, eu_rb]
      · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
          ⟨Finset.subset_univ S, rfl⟩, hj⟩) h
    have hC : (0 : ℝ) < ((Fintype.card V).choose S.card : ℝ) := by
      exact_mod_cast Nat.choose_pos hsn
    have := hc R hR j hcall
    rw [hval, hsum] at this
    have : 0 < (avg S (fun k => U j (ideal k)) - eu L (U j)) / ((Fintype.card V).choose S.card : ℝ) :=
      div_pos (by linarith) hC
    linarith
  tfae_finish

/-! ### Three participants under distance -/

/-- **Three participants under distance** (Section 3b, after the proposition on pairs). With three
participants, outcomes at points of a Euclidean space and losses proportional to distance, under
every individually rational behaviour every participant values the outcome from every group at
least as much as the random ballot over it; in particular `G_i = e_i`. By part 2: a group with an
outsider has at most two members, and a pair cannot harm anyone (`CorePairs.pair_no_harm`). -/
theorem three_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hV : Fintype.card V = 3) (pos : X → E) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (R : Finset V → X → ℝ)
    (hR : IR (fun m => CorePairs.distUtil (β m) (α m) (pos (ideal m)) pos) ideal R)
    (S : Finset V) (hS : S.Nonempty) (j : V) :
    avg S (fun k => CorePairs.distUtil (β j) (α j) (pos (ideal j)) pos (ideal k))
      ≤ eu (R S) (CorePairs.distUtil (β j) (α j) (pos (ideal j)) pos) := by
  set U : V → X → ℝ := fun m => CorePairs.distUtil (β m) (α m) (pos (ideal m)) pos
  have ha : ∀ S : Finset V, 2 ≤ S.card → ∀ j ∉ S, CannotHarm U ideal S (U j) := by
    intro S hS2 j hj L hL0 hL1 hpref
    have hle : S.card ≤ 2 := by
      have := Finset.card_le_card (show S ⊆ univ.erase j from fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hj (h ▸ hx), Finset.mem_univ x⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, hV] at this
      exact this
    obtain ⟨m₁, m₂, hm, rfl⟩ := Finset.card_eq_two.1 (show S.card = 2 by omega)
    exact CorePairs.pair_no_harm pos ideal α β hα m₁ m₂ hm L hL0 hL1 hpref
      (β j) (α j) (pos (ideal j)) (hα j).le
  have h12 := (part2 U ideal).out 1 2
  exact h12.1 ha R hR S hS j

end CoreCriterion
