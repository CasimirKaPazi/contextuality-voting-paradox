module

public import Mathlib

@[expose] public section

/-!
# The draw of CORE: martingale, floors and the mean rule

Statements from the working note *CORE and the Formal Results* (`notes/consent/core-connection.md`).

Participants form a type `V`; a stage of the removal process is the finite set `S` of participants
still in the draw. `avg S f` is the average of `f` over `S`, and the endowment of participant `i`
at `S` is the average of `i`'s utilities `U i j` for the ideals of the members `j` of `S`.

* **The fair call** (`avg_erase`, `fair_call`; Section 3). Averaging over the member removed by a
  call leaves the average unchanged: the endowments form a martingale along the removals. This is
  Theorem 1 of the CORE paper.
* **The participant left last is uniform** (`last_uniform`; Section 3). If `P S i` is defined by
  `P {j} i = [i = j]` and, for `|S| ≥ 2`, by averaging over the member removed, then
  `P S i = 1/|S|` for every member `i` of `S`.
* **Floors from stage-wise floors** (`floor`, `holding_ge_endowment`; Sections 3i and 3e). If a
  value assigned to each stage is the value of the ideal at a single member and is at least the
  average of its values one removal later, it is at least the endowment at every stage. With an
  excluded member keeping their veto over every later proposal, the value of the process has this
  property for every participant (*veto kept*, Section 3i).
* **The mean rule is safe** (`mean_erase`, `mean_safe`, `mean_rule_ge_endowment`; Section 3e).
  Ideals are points `p j` of a real vector space and `mean S p` is the mean of the ideals of the
  members. Averaging the means of the groups with one member removed gives the mean again. For
  every concave utility `f`, member or not, the mean of `S` is worth at least the call at `S`, and
  at least the endowment `avg S (f ∘ p)`.

* **The decomposition of holdings** (`holdings_decomposition`; Section 3a). For any values `h` on
  stages with `h {j} = u j`, the value at a stage `S` is the average of `u` over `S` plus the
  surpluses `h T − (call at T)` of the groups `T ⊆ S` of two or more, each divided by
  `C(|S|, |T|)`, the number of groups of that size. The step is a count: a group `T` is reached
  from `S` after one removal from exactly `|S| − |T|` of the sets `S ∖ {k}`, and
  `(|S| − |T|) · C(|S|, |T|) = |S| · C(|S| − 1, |T|)`.
  Two consequences (`holdings_ge_outside`, `outside_weight`): if every group containing a
  participant leaves that participant a non-negative surplus, the participant's shortfall below
  the endowment comes only from groups without them; and the groups of size `k < |S|` without a
  given member carry total weight `(|S| − k) / |S|`.

* **No harm on a line** (`random_ballot_floor`, `line_star`, `line_ge_endowment`; Section 3b).
  Outcomes form a finite type `X`, a lottery is a function `L : X → ℝ`, and `eu L u` is its
  expected utility. The lemma: if every utility `u` in a class lies above a non-negative
  combination of the members' utilities plus a constant, with equality at the members' ideals,
  and every group's outcome is worth at least its call to each member, then the outcome from
  every group `S` is worth at least the random ballot over `S` to every `u` in the class. On a
  line with losses proportional to distance the condition holds, for members whose ideals are
  outcomes and for any other utility `b − a |x − q|` with `a ≥ 0`, whether or not `q` is an
  outcome.

* **The mean of the peaks on a line** (`line_mean`; Section 3d). With the same lotteries and
  members, every group's outcome law puts all its mass between the lowest and the highest ideal of
  its members and has the mean of their ideals as its mean. The two members at the edges do the
  work: their distances add up to at least the length of the interval, with equality exactly
  when the mass stays inside it.
  The efficiency half (`line_ir_le_mean`, `line_efficient`): every lottery that each member
  weakly prefers to the call gives each member at most the value of the point at the mean, by
  Jensen's inequality, and the mixture of the member ideals next to the mean attains it for all
  members at once. So an agreement that is efficient for the members gives each of them exactly
  the value of the mean.
* **Safe agreements** (`safe_ge_endowment`, `safe_mean`, `safe_le_mean`; Section 3f). Outcomes are
  finitely many points `pos x` of a real vector space. If every group's outcome is worth at least
  its call to every concave utility, it is worth at least the random ballot to every concave
  utility; every linear functional takes the value it has at the mean of the members' ideals; and
  every concave utility weakly prefers that mean to the outcome.

* **The call as a game** (`accept_weakly_dominant`, `proposer_best`, `raiffa_ir`,
  `call_game_line`; Section 3g). A member's vote matters only when every other member accepts, so
  accepting exactly what is worth at least the call is weakly dominant. Against that rule a
  proposal is enacted exactly when every member weakly prefers it to the call, and a best
  acceptable lottery is the proposer's best reply. Averaging these over a uniformly drawn proposer,
  one Raiffa step, is individually rational at every group, so on a line with losses proportional
  to distance the call game leaves no one below their endowment.

The proposition on concave loss (Section 3b) is in `CoreConcave.lean`, the proposition on cautious
proposers (Section 3h) in `CoreCautious.lean`, the theorem on strategy-proof rules on the line
(Section 3h) in `CoreLine.lean` (and, through the characterisation of Ehlers, Peters and Storcken,
in `CoreRandomBallot.lean`), part 3 of safe agreements in `CoreStrassen.lean`, with Strassen's
theorem proved in `Strassen.lean`. Not formalised: the computations.
-/

open Finset

namespace CoreDraw

variable {V : Type*} [DecidableEq V]

/-! ### Averages over a stage -/

/-- The average of `f` over the finite set `S`. -/
noncomputable def avg (S : Finset V) (f : V → ℝ) : ℝ := ((S.card : ℝ))⁻¹ * ∑ j ∈ S, f j

omit [DecidableEq V] in
lemma avg_mono (S : Finset V) {f g : V → ℝ} (h : ∀ k ∈ S, f k ≤ g k) : avg S f ≤ avg S g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [DecidableEq V] in
lemma avg_neg (S : Finset V) (f : V → ℝ) : avg S (fun k => -f k) = -avg S f := by
  unfold avg
  rw [Finset.sum_neg_distrib, mul_neg]

omit [DecidableEq V] in
lemma avg_singleton (j : V) (f : V → ℝ) : avg {j} f = f j := by
  simp [avg]

/-- Each member is missing from exactly one of the sets `S.erase k`. -/
lemma sum_sum_erase (S : Finset V) (f : V → ℝ) :
    ∑ k ∈ S, ∑ j ∈ S.erase k, f j = ((S.card : ℝ) - 1) * ∑ j ∈ S, f j := by
  have h : ∀ k ∈ S, ∑ j ∈ S.erase k, f j = ∑ j ∈ S, f j - f k :=
    fun k hk => Finset.sum_erase_eq_sub hk
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The fair call.** Averaging over the member removed leaves the average unchanged. -/
lemma avg_erase (S : Finset V) (f : V → ℝ) (hS : 2 ≤ S.card) :
    avg S (fun k => avg (S.erase k) f) = avg S f := by
  have h1 : 1 ≤ S.card := by omega
  have hne : (S.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    intro h0
    linarith
  have hc : ∀ k ∈ S, ((S.erase k).card : ℝ)⁻¹ * ∑ j ∈ S.erase k, f j
      = ((S.card : ℝ) - 1)⁻¹ * ∑ j ∈ S.erase k, f j := by
    intro k hk
    rw [Finset.card_erase_of_mem hk, Nat.cast_sub h1, Nat.cast_one]
  unfold avg
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_sum_erase, inv_mul_cancel_left₀ hne]

/-! ### Floors from stage-wise floors -/

/-- Induction on the size of the stage, for `floor`. -/
theorem floor_aux (u : V → ℝ) (h : Finset V → ℝ) (h1 : ∀ j, h {j} = u j)
    (hstep : ∀ S : Finset V, 2 ≤ S.card → avg S (fun k => h (S.erase k)) ≤ h S) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n + 1 → avg S u ≤ h S := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hS' : S.card = 1 := by omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
    exact le_of_eq (by rw [avg_singleton, h1])
  | succ n ih =>
    intro S hS
    have h2 : 2 ≤ S.card := by omega
    have hk : ∀ k ∈ S, avg (S.erase k) u ≤ h (S.erase k) := by
      intro k hk
      apply ih
      have := Finset.card_erase_of_mem hk
      omega
    calc avg S u = avg S (fun k => avg (S.erase k) u) := (avg_erase S u h2).symm
      _ ≤ avg S (fun k => h (S.erase k)) := avg_mono S hk
      _ ≤ h S := hstep S h2

/-- **Floors from stage-wise floors.** A value on stages that equals `u j` at the single member `j`
and is at least its own average one removal later is at least the average of `u` at every
nonempty stage. -/
theorem floor (u : V → ℝ) (h : Finset V → ℝ) (h1 : ∀ j, h {j} = u j)
    (hstep : ∀ S : Finset V, 2 ≤ S.card → avg S (fun k => h (S.erase k)) ≤ h S)
    (S : Finset V) (hS : S.Nonempty) : avg S u ≤ h S :=
  floor_aux u h h1 hstep (S.card - 1) S (by have := hS.card_pos; omega)

/-- The same with equality: a value that equals its own average one removal later is the
average of `u`. -/
theorem eq_of_step (u : V → ℝ) (h : Finset V → ℝ) (h1 : ∀ j, h {j} = u j)
    (hstep : ∀ S : Finset V, 2 ≤ S.card → h S = avg S (fun k => h (S.erase k)))
    (S : Finset V) (hS : S.Nonempty) : h S = avg S u := by
  apply le_antisymm
  · have key : avg S (fun j => -u j) ≤ -h S :=
      floor (fun j => -u j) (fun T => -h T) (fun j => by simp [h1])
        (fun T hT => by
          show avg T (fun k => -h (T.erase k)) ≤ -h T
          exact le_of_eq (by rw [avg_neg, hstep T hT]))
        S hS
    rw [avg_neg] at key
    linarith
  · exact floor u h h1 (fun T hT => (hstep T hT).ge) S hS

/-! ### The draw -/

/-- **The participant left last is uniform.** -/
theorem last_uniform (P : Finset V → V → ℝ) (h1 : ∀ j i, P {j} i = if i = j then 1 else 0)
    (hstep : ∀ S : Finset V, 2 ≤ S.card → ∀ i, P S i = avg S (fun k => P (S.erase k) i))
    (S : Finset V) (hS : S.Nonempty) (i : V) (hi : i ∈ S) : P S i = ((S.card : ℝ))⁻¹ := by
  have key : P S i = avg S (fun j => if i = j then 1 else 0) :=
    eq_of_step _ (fun T => P T i) (fun j => h1 j i) (fun T hT => hstep T hT i) S hS
  rw [key]
  simp [avg, Finset.sum_ite_eq, hi]

/-- The endowment of participant `i` at the stage `S`: the average of `i`'s utilities `U i j` for
the ideals of the members `j` of `S`. -/
noncomputable def endowment (U : V → V → ℝ) (S : Finset V) (i : V) : ℝ := avg S (U i)

/-- **The fair call** (Theorem 1 of the CORE paper): the expected endowment after a call equals
the endowment before it. -/
theorem fair_call (U : V → V → ℝ) (S : Finset V) (hS : 2 ≤ S.card) (i : V) :
    avg S (fun k => endowment U (S.erase k) i) = endowment U S i :=
  avg_erase S (U i) hS

/-- **Veto kept.** Let `h S i` be the value to participant `i` of the process when `S` is the set
of members still in the draws. If a single member enacts their ideal, and at every larger stage
every participant gets at least their average value one exclusion later (as when every
participant, excluded or not, must accept every proposal), then every participant holds at least
their endowment at every stage. -/
theorem holding_ge_endowment (U : V → V → ℝ) (h : Finset V → V → ℝ)
    (h1 : ∀ j i, h {j} i = U i j)
    (hstep : ∀ S : Finset V, 2 ≤ S.card → ∀ i, avg S (fun k => h (S.erase k) i) ≤ h S i)
    (S : Finset V) (hS : S.Nonempty) (i : V) : endowment U S i ≤ h S i :=
  floor (U i) (fun T => h T i) (fun j => h1 j i) (fun T hT => hstep T hT i) S hS

/-! ### The decomposition of holdings -/

omit [DecidableEq V] in
lemma avg_congr (S : Finset V) {f g : V → ℝ} (h : ∀ k ∈ S, f k = g k) : avg S f = avg S g := by
  unfold avg
  rw [Finset.sum_congr rfl h]

omit [DecidableEq V] in
lemma avg_add (S : Finset V) (f g : V → ℝ) :
    avg S (fun k => f k + g k) = avg S f + avg S g := by
  unfold avg
  rw [Finset.sum_add_distrib, mul_add]

/-- The value of a call at `S`, given the values `h` one removal later. -/
noncomputable def callValue (h : Finset V → ℝ) (S : Finset V) : ℝ := avg S (fun k => h (S.erase k))

/-- The surplus of `S` over its own call. -/
noncomputable def surplus (h : Finset V → ℝ) (S : Finset V) : ℝ := h S - callValue h S

/-- The surpluses of the groups of two or more inside `S`, each divided by the number of groups of
its size. -/
noncomputable def surplusSum (h : Finset V → ℝ) (S : Finset V) : ℝ :=
  ∑ T ∈ S.powerset, if 2 ≤ T.card then surplus h T / (S.card.choose T.card : ℝ) else 0

/-- A group `T ⊆ S` lies inside `S ∖ {k}` for exactly the `|S| − |T|` members `k` outside `T`. -/
lemma sum_erase_powerset (S : Finset V) (F : Finset V → ℝ) :
    ∑ k ∈ S, ∑ T ∈ (S.erase k).powerset, F T
      = ∑ T ∈ S.powerset, ((S.card : ℝ) - T.card) * F T := by
  have hiff : ∀ k T, k ∈ S ∧ T ∈ (S.erase k).powerset ↔ k ∈ S \ T ∧ T ∈ S.powerset := by
    intro k T
    simp only [Finset.mem_powerset, Finset.mem_sdiff, Finset.subset_iff, Finset.mem_erase]
    constructor
    · rintro ⟨hk, hT⟩
      exact ⟨⟨hk, fun hkT => (hT hkT).1 rfl⟩, fun x hx => (hT hx).2⟩
    · rintro ⟨⟨hk, hkT⟩, hT⟩
      exact ⟨hk, fun x hx => ⟨fun hxk => hkT (hxk ▸ hx), hT hx⟩⟩
  rw [Finset.sum_comm' hiff]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hsub : T ⊆ S := Finset.mem_powerset.mp hT
  have := Finset.card_sdiff_add_card_eq_card hsub
  have h2 : (S \ T).card = S.card - T.card := by omega
  rw [h2, Nat.cast_sub (Finset.card_le_card hsub)]

lemma aux_div (x y z w : ℝ) (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (h : w * x = z * y) :
    x⁻¹ * y / w = 1 / z := by
  rw [div_eq_div_iff hw hz]
  calc x⁻¹ * y * z = x⁻¹ * (z * y) := by ring
    _ = x⁻¹ * (w * x) := by rw [h]
    _ = 1 * w := by rw [mul_comm w x, ← mul_assoc, inv_mul_cancel₀ hx]

/-- The weights: `(|S| − |T|) / (|S| · C(|S| − 1, |T|)) = 1 / C(|S|, |T|)` for `|T| < |S|`. -/
lemma term_eq (s t : ℕ) (a : ℝ) (ht : t < s) :
    ((s : ℝ))⁻¹ * ((s : ℝ) - t) * (a / ((s - 1).choose t : ℝ)) = a / (s.choose t : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e' : (m.choose t : ℝ) * ((m + 1 : ℕ) : ℝ) = ((m + 1).choose t : ℝ) * ((m + 1 - t : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq m t
  rw [Nat.cast_sub (show t ≤ m + 1 by omega)] at e'
  have hx : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hz : ((m + 1).choose t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (show t ≤ m + 1 by omega)).ne'
  have hw : (m.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (show t ≤ m by omega)).ne'
  calc ((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) - t) * (a / (m.choose t : ℝ))
      = (((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) - t) / (m.choose t : ℝ)) * a := by ring
    _ = (1 / ((m + 1).choose t : ℝ)) * a := by rw [aux_div _ _ _ _ hx hz hw e']
    _ = a / ((m + 1).choose t : ℝ) := by ring

/-- Induction on the size of the stage, for `holdings_decomposition`. -/
theorem holdings_decomposition_aux (u : V → ℝ) (h : Finset V → ℝ) (h1 : ∀ j, h {j} = u j) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n + 1 → h S = avg S u + surplusSum h S := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hS' : S.card = 1 := by omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
    have h0 : surplusSum h {j} = 0 := by
      unfold surplusSum
      apply Finset.sum_eq_zero
      intro T hT
      have hT1 : T.card ≤ 1 := by
        have := Finset.card_le_card (Finset.mem_powerset.mp hT)
        simpa using this
      rw [ite_eq_right (show ¬ 2 ≤ T.card by omega)]
    rw [h0, avg_singleton, h1, add_zero]
  | succ n ih =>
    intro S hS
    have h2 : 2 ≤ S.card := by omega
    -- the induction hypothesis for the groups with one member removed
    have hk : ∀ k ∈ S, h (S.erase k) = avg (S.erase k) u
        + ∑ T ∈ (S.erase k).powerset,
            if 2 ≤ T.card then surplus h T / ((S.card - 1).choose T.card : ℝ) else 0 := by
      intro k hk
      have hc : (S.erase k).card = S.card - 1 := Finset.card_erase_of_mem hk
      rw [ih (S.erase k) (by omega)]
      unfold surplusSum
      rw [hc]
    have hcall : h S = surplus h S + avg S (fun k => h (S.erase k)) := by
      unfold surplus callValue
      ring
    have hsum : avg S (fun k => h (S.erase k)) = avg S u + ((S.card : ℝ))⁻¹ *
        ∑ T ∈ S.powerset, ((S.card : ℝ) - T.card) *
          (if 2 ≤ T.card then surplus h T / ((S.card - 1).choose T.card : ℝ) else 0) := by
      rw [avg_congr S hk, avg_add, avg_erase S u h2, ← sum_erase_powerset]
      rfl
    have hterm : ∀ T ∈ S.powerset,
        (if 2 ≤ T.card then surplus h T / (S.card.choose T.card : ℝ) else 0)
          = ((S.card : ℝ))⁻¹ * (((S.card : ℝ) - T.card) *
              (if 2 ≤ T.card then surplus h T / ((S.card - 1).choose T.card : ℝ) else 0))
            + (if T = S then surplus h S else 0) := by
      intro T hT
      have hsub := Finset.mem_powerset.mp hT
      by_cases hTS : T = S
      · subst hTS
        simp [Nat.choose_self, h2]
      · have hlt : T.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS⟩)
        rw [ite_eq_right hTS, add_zero]
        split_ifs with h2T
        · rw [← mul_assoc]
          exact (term_eq S.card T.card (surplus h T) hlt).symm
        · simp
    rw [hcall, hsum]
    unfold surplusSum
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_powerset_self S)]
    ring

/-- **The decomposition of holdings** (Section 3a): the value at a nonempty stage is the average of
the values at the single members plus the surpluses of the groups of two or more inside it, each
divided by the number of groups of its size. With `h` the value of the process to one participant
and `u` that participant's utilities for the ideals, this is the endowment plus the weighted
surpluses. -/
theorem holdings_decomposition (u : V → ℝ) (h : Finset V → ℝ) (h1 : ∀ j, h {j} = u j)
    (S : Finset V) (hS : S.Nonempty) : h S = avg S u + surplusSum h S :=
  holdings_decomposition_aux u h h1 (S.card - 1) S (by have := hS.card_pos; omega)

/-- **Where the shifts come from** (Section 3a). If every group of two or more that contains `i`
leaves `i` a non-negative surplus over its call, as it does when `i` accepts only what is worth at
least a call, then `i`'s value at `S` is at least the average of `u` plus the weighted surpluses of
the groups without `i`. -/
theorem holdings_ge_outside (u : V → ℝ) (h : Finset V → ℝ) (h1 : ∀ j, h {j} = u j) (i : V)
    (hs : ∀ T : Finset V, i ∈ T → 2 ≤ T.card → 0 ≤ surplus h T) (S : Finset V)
    (hS : S.Nonempty) :
    avg S u + ∑ T ∈ S.powerset,
      (if 2 ≤ T.card ∧ i ∉ T then surplus h T / (S.card.choose T.card : ℝ) else 0) ≤ h S := by
  have hterm : ∀ T ∈ S.powerset,
      (if 2 ≤ T.card ∧ i ∉ T then surplus h T / (S.card.choose T.card : ℝ) else 0)
        ≤ (if 2 ≤ T.card then surplus h T / (S.card.choose T.card : ℝ) else 0) := by
    intro T _
    by_cases h2 : 2 ≤ T.card
    · by_cases hi : i ∈ T
      · rw [ite_eq_right (fun hc => hc.2 hi), ite_eq_left h2]
        exact div_nonneg (hs T hi h2) (Nat.cast_nonneg _)
      · exact le_of_eq (by rw [ite_eq_left ⟨h2, hi⟩, ite_eq_left h2])
    · exact le_of_eq (by rw [ite_eq_right (fun hc => h2 hc.1), ite_eq_right h2])
  have hsum := Finset.sum_le_sum hterm
  rw [holdings_decomposition u h h1 S hS]
  unfold surplusSum
  linarith

/-- **The weight of the groups without a member** (Section 3a): among the groups of size `k < |S|`
inside `S`, those without the member `i` carry total weight `(|S| − k) / |S|`, each group weighted
by `1 / C(|S|, k)`. It is the probability that `i` has been removed by the time `k` remain. -/
theorem outside_weight (S : Finset V) (i : V) (hi : i ∈ S) (k : ℕ) (hk : k < S.card) :
    ((S.powerset.filter (fun T => T.card = k ∧ i ∉ T)).card : ℝ) / (S.card.choose k : ℝ)
      = ((S.card : ℝ) - k) / S.card := by
  have hset : S.powerset.filter (fun T => T.card = k ∧ i ∉ T) = (S.erase i).powersetCard k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTS, hTk, hiT⟩
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun hxi => hiT ?_, hTS hx⟩, hTk⟩
      rw [← hxi]
      exact hx
    · rintro ⟨hT, hTk⟩
      exact ⟨fun x hx => (Finset.mem_erase.mp (hT hx)).2, hTk,
        fun hiT => (Finset.mem_erase.mp (hT hiT)).1 rfl⟩
  rw [hset, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
  have hc : (((S.card - 1).choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have key := term_eq S.card k (((S.card - 1).choose k : ℕ) : ℝ) hk
  rw [div_self hc, mul_one] at key
  rw [← key]
  ring

/-! ### The mean rule -/

section Mean

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The mean of the ideals `p j` of the members of `S`. -/
noncomputable def mean (S : Finset V) (p : V → E) : E := ((S.card : ℝ))⁻¹ • ∑ j ∈ S, p j

omit [DecidableEq V] in
lemma mean_singleton (j : V) (p : V → E) : mean {j} p = p j := by
  simp [mean]

lemma sum_sum_erase_vec (S : Finset V) (p : V → E) :
    ∑ k ∈ S, ∑ j ∈ S.erase k, p j = ((S.card : ℝ) - 1) • ∑ j ∈ S, p j := by
  have h : ∀ k ∈ S, ∑ j ∈ S.erase k, p j = ∑ j ∈ S, p j - p k :=
    fun k hk => Finset.sum_erase_eq_sub hk
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, sub_smul, one_smul,
    Nat.cast_smul_eq_nsmul]

/-- **The recursion of the mean rule.** The means of the groups with one member removed average to
the mean of the group. -/
lemma mean_erase (S : Finset V) (p : V → E) (hS : 2 ≤ S.card) :
    ((S.card : ℝ))⁻¹ • ∑ k ∈ S, mean (S.erase k) p = mean S p := by
  have h1 : 1 ≤ S.card := by omega
  have hne : (S.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    intro h0
    linarith
  have hc : ∀ k ∈ S, mean (S.erase k) p = ((S.card : ℝ) - 1)⁻¹ • ∑ j ∈ S.erase k, p j := by
    intro k hk
    unfold mean
    rw [Finset.card_erase_of_mem hk, Nat.cast_sub h1, Nat.cast_one]
  rw [Finset.sum_congr rfl hc, ← Finset.smul_sum, sum_sum_erase_vec, inv_smul_smul₀ hne]
  rfl

/-- **The mean is worth at least the call**, for every concave utility. -/
theorem mean_safe {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (S : Finset V) (p : V → E)
    (hS : 2 ≤ S.card) :
    avg S (fun k => f (mean (S.erase k) p)) ≤ f (mean S p) := by
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hw : ∑ _k ∈ S, ((S.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have key : ∑ k ∈ S, ((S.card : ℝ))⁻¹ • f (mean (S.erase k) p)
      ≤ f (∑ k ∈ S, ((S.card : ℝ))⁻¹ • mean (S.erase k) p) :=
    hf.le_map_sum (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hw (fun _ _ => Set.mem_univ _)
  have hrhs : ∑ k ∈ S, ((S.card : ℝ))⁻¹ • mean (S.erase k) p = mean S p := by
    rw [← Finset.smul_sum]
    exact mean_erase S p hS
  rw [hrhs] at key
  unfold avg
  rw [Finset.mul_sum]
  simpa only [smul_eq_mul] using key

/-- **The mean rule is safe** (Section 3e): for every concave utility `f`, the mean of the ideals
of the members of `S` is worth at least the endowment at `S`, the average of `f` over their
ideals. With `f` the utility of any participant, member of `S` or not. -/
theorem mean_rule_ge_endowment {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (p : V → E)
    (S : Finset V) (hS : S.Nonempty) : avg S (fun j => f (p j)) ≤ f (mean S p) :=
  floor (fun j => f (p j)) (fun T => f (mean T p)) (fun j => by simp [mean_singleton])
    (fun T hT => mean_safe hf T p hT) S hS

end Mean

/-! ### No harm on a line -/

omit [DecidableEq V] in
lemma avg_lin (S : Finset V) (hS : S.Nonempty) (T : Finset V) (a : V → ℝ) (g : V → V → ℝ)
    (c : ℝ) : avg S (fun k => ∑ m ∈ T, a m * g m k + c) = ∑ m ∈ T, a m * avg S (g m) + c := by
  unfold avg
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm, mul_add,
    Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.mul_sum]
    ring
  · rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

omit [DecidableEq V] in
lemma inv_card_mul (S : Finset V) (hS : S.Nonempty) (b : ℝ) :
    ((S.card : ℝ))⁻¹ * (S.card * b) = b := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

omit [DecidableEq V] in
lemma avg_const (S : Finset V) (hS : S.Nonempty) (c : ℝ) : avg S (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, nsmul_eq_mul, inv_card_mul S hS]

omit [DecidableEq V] in
lemma avg_ge_min (S : Finset V) (hS : S.Nonempty) (g : V → ℝ) (m : V) (hm : ∀ k ∈ S, g m ≤ g k) :
    g m ≤ avg S g :=
  calc g m = avg S (fun _ => g m) := (avg_const S hS _).symm
    _ ≤ avg S g := avg_mono S hm

omit [DecidableEq V] in
lemma avg_le_max (S : Finset V) (hS : S.Nonempty) (g : V → ℝ) (m : V) (hm : ∀ k ∈ S, g k ≤ g m) :
    avg S g ≤ g m :=
  calc avg S g ≤ avg S (fun _ => g m) := avg_mono S hm
    _ = g m := avg_const S hS _

omit [DecidableEq V] in
lemma avg_affine (S : Finset V) (hS : S.Nonempty) (b a : ℝ) (g : V → ℝ) :
    avg S (fun k => b - a * g k) = b - a * avg S g := by
  unfold avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_sub,
    inv_card_mul S hS]
  ring

omit [DecidableEq V] in
lemma avg_sub_const (S : Finset V) (hS : S.Nonempty) (g : V → ℝ) (c : ℝ) :
    avg S (fun k => g k - c) = avg S g - c := by
  unfold avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, inv_card_mul S hS]

omit [DecidableEq V] in
lemma avg_const_sub (S : Finset V) (hS : S.Nonempty) (g : V → ℝ) (c : ℝ) :
    avg S (fun k => c - g k) = c - avg S g := by
  unfold avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, inv_card_mul S hS]

lemma abs_tri (a b : ℝ) : |a + b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, neg_abs_le b], by linarith [le_abs_self a, le_abs_self b]⟩

/-- A point `p` between `q₁` and `q₂`: distance to `p` is at most the mixture of the distances to
`q₁` and `q₂` that has mean `p`, with equality outside the open interval between them. -/
lemma abs_le_mix (p q₁ q₂ : ℝ) (h1 : q₁ ≤ p) (h2 : p ≤ q₂) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ y : ℝ,
      |y - p| ≤ l * |y - q₁| + (1 - l) * |y - q₂| ∧
      ((y ≤ q₁ ∨ q₂ ≤ y) → |y - p| = l * |y - q₁| + (1 - l) * |y - q₂|) := by
  by_cases heq : q₁ = q₂
  · refine ⟨1, zero_le_one, le_rfl, fun y => ?_⟩
    have hp : p = q₁ := le_antisymm (heq ▸ h2) h1
    subst hp
    simp
  · have hd : 0 < q₂ - q₁ := by
      have := lt_of_le_of_ne (h1.trans h2) heq
      linarith
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (q₂ - p) / (q₂ - q₁) := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := by
      rw [hl]
      exact div_nonneg (by linarith) hd.le
    have hl1 : l ≤ 1 := by
      rw [hl, div_le_one hd]
      linarith
    have hl' : l * (q₂ - q₁) = q₂ - p := by
      rw [hl]
      field_simp [hd.ne']
    have hp : p = l * q₁ + (1 - l) * q₂ := by linear_combination hl'
    refine ⟨l, hl0, hl1, fun y => ⟨?_, ?_⟩⟩
    · have hy : y - p = l * (y - q₁) + (1 - l) * (y - q₂) := by
        rw [hp]
        ring
      rw [hy]
      calc |l * (y - q₁) + (1 - l) * (y - q₂)| ≤ |l * (y - q₁)| + |(1 - l) * (y - q₂)| :=
            abs_tri _ _
        _ = l * |y - q₁| + (1 - l) * |y - q₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l)]
    · rintro (hy | hy)
      · rw [abs_of_nonpos (by linarith : y - p ≤ 0), abs_of_nonpos (by linarith : y - q₁ ≤ 0),
          abs_of_nonpos (by linarith : y - q₂ ≤ 0), hp]
        ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ y - p), abs_of_nonneg (by linarith : 0 ≤ y - q₁),
          abs_of_nonneg (by linarith : 0 ≤ y - q₂), hp]
        ring

/-- A point `p` left of `q`: distance to `p` is at most the distance to `q` plus `q − p`, with
equality right of `q`. -/
lemma abs_le_edge (y p q : ℝ) (h : p ≤ q) :
    |y - p| ≤ |y - q| + (q - p) ∧ (q ≤ y → |y - p| = |y - q| + (q - p)) := by
  constructor
  · calc |y - p| = |(y - q) + (q - p)| := by congr 1; ring
      _ ≤ |y - q| + |q - p| := abs_tri _ _
      _ = |y - q| + (q - p) := by rw [abs_of_nonneg (by linarith : 0 ≤ q - p)]
  · intro hy
    rw [abs_of_nonneg (by linarith : 0 ≤ y - p), abs_of_nonneg (by linarith : 0 ≤ y - q)]
    ring

/-- The mirror of `abs_le_edge`: `p` right of `q`. -/
lemma abs_le_edge' (y p q : ℝ) (h : q ≤ p) :
    |y - p| ≤ |y - q| + (p - q) ∧ (y ≤ q → |y - p| = |y - q| + (p - q)) := by
  constructor
  · calc |y - p| = |(y - q) + (q - p)| := by congr 1; ring
      _ ≤ |y - q| + |q - p| := abs_tri _ _
      _ = |y - q| + (p - q) := by rw [abs_of_nonpos (by linarith : q - p ≤ 0)]; ring
  · intro hy
    rw [abs_of_nonpos (by linarith : y - p ≤ 0), abs_of_nonpos (by linarith : y - q ≤ 0)]
    ring

/-! ### The call as a game: votes -/

omit [DecidableEq V] in
/-- The result of a vote at `S`: the proposal (worth `a`) if every member accepts, the call
(worth `b`) otherwise. -/
noncomputable def outcome (S : Finset V) (votes : V → Bool) (a b : ℝ) : ℝ :=
  if ∀ k ∈ S, votes k = true then a else b

/-- **Accepting what is worth the call is weakly dominant** (Section 3g, part 1). Whatever the
other members vote, member `m` does at least as well by accepting exactly when the proposal is
worth at least the call (`b ≤ a`) as by any other vote. -/
theorem accept_weakly_dominant (S : Finset V) (m : V) (hm : m ∈ S) (a b : ℝ) (w : V → Bool)
    (v : Bool) :
    outcome S (Function.update w m v) a b ≤ outcome S (Function.update w m (decide (b ≤ a))) a b := by
  unfold outcome
  by_cases hO : ∀ k ∈ S, k ≠ m → w k = true
  · -- every other member accepts: m's vote decides
    have key : ∀ v' : Bool, (∀ k ∈ S, Function.update w m v' k = true) ↔ v' = true := by
      intro v'
      constructor
      · intro h
        simpa using h m hm
      · intro hv k hk
        by_cases hkm : k = m
        · subst hkm
          simp [hv]
        · rw [Function.update_apply, ite_eq_right hkm]
          exact hO k hk hkm
    have hL : (if ∀ k ∈ S, Function.update w m v k = true then a else b) ≤ max a b := by
      split_ifs <;> simp
    have hR : (if ∀ k ∈ S, Function.update w m (decide (b ≤ a)) k = true then a else b)
        = max a b := by
      by_cases hab : b ≤ a
      · rw [ite_eq_left ((key _).mpr (by simp [hab])), max_eq_left hab]
      · rw [ite_eq_right (fun h => by have := (key _).mp h; simp [hab] at this),
          max_eq_right (le_of_lt (not_le.mp hab))]
    linarith
  · -- another member calls: m's vote does not matter
    have hno : ∀ v' : Bool, ¬ (∀ k ∈ S, Function.update w m v' k = true) := by
      intro v' h
      apply hO
      intro k hk hkm
      have := h k hk
      rwa [Function.update_apply, ite_eq_right hkm] at this
    exact le_of_eq (by rw [ite_eq_right (hno v), ite_eq_right (hno _)])

section Line

variable {X : Type*}

/-- Utility with loss proportional to distance on a line: `b − a |pos x − q|`. -/
noncomputable def lineUtil (b a q : ℝ) (pos : X → ℝ) (x : X) : ℝ := b - a * |pos x - q|

/-- Condition (∗) from a mixture of two members' distances (possibly the same member). -/
lemma star_of_mix (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (b a q : ℝ) (ha : 0 ≤ a) (S : Finset V) (m1 m2 : V) (hm1 : m1 ∈ S) (hm2 : m2 ∈ S)
    (l d : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hle : ∀ y : ℝ, |y - q| ≤ l * |y - pos (ideal m1)| + (1 - l) * |y - pos (ideal m2)| + d)
    (heq : ∀ k ∈ S, |pos (ideal k) - q| = l * |pos (ideal k) - pos (ideal m1)|
      + (1 - l) * |pos (ideal k) - pos (ideal m2)| + d) :
    ∃ w : V → ℝ, ∃ c : ℝ, (∀ m ∈ S, 0 ≤ w m) ∧
      (∀ x, ∑ m ∈ S, w m * lineUtil (β m) (α m) (pos (ideal m)) pos x + c
        ≤ lineUtil b a q pos x) ∧
      (∀ k ∈ S, lineUtil b a q pos (ideal k)
        = ∑ m ∈ S, w m * lineUtil (β m) (α m) (pos (ideal m)) pos (ideal k) + c) := by
  obtain ⟨w, hw⟩ : ∃ w : V → ℝ, w = fun m =>
      (if m = m1 then a * l / α m1 else 0) + (if m = m2 then a * (1 - l) / α m2 else 0) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      c = b - a * d - a * l * β m1 / α m1 - a * (1 - l) * β m2 / α m2 := ⟨_, rfl⟩
  have key : ∀ x, ∑ m ∈ S, w m * lineUtil (β m) (α m) (pos (ideal m)) pos x + c
      = b - a * (l * |pos x - pos (ideal m1)| + (1 - l) * |pos x - pos (ideal m2)| + d) := by
    intro x
    have k1 : a * l / α m1 * α m1 = a * l := by field_simp [(hα m1).ne']
    have k2 : a * (1 - l) / α m2 * α m2 = a * (1 - l) := by field_simp [(hα m2).ne']
    simp only [hw, hc, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      hm1, hm2, ↓reduceIte, lineUtil]
    linear_combination (-|pos x - pos (ideal m1)|) * k1 + (-|pos x - pos (ideal m2)|) * k2
  refine ⟨w, c, ?_, ?_, ?_⟩
  · intro m _
    simp only [hw]
    apply add_nonneg
    · split_ifs
      · exact div_nonneg (mul_nonneg ha hl0) (hα m1).le
      · exact le_refl 0
    · split_ifs
      · exact div_nonneg (mul_nonneg ha (by linarith)) (hα m2).le
      · exact le_refl 0
  · intro x
    rw [key x]
    simp only [lineUtil]
    have := mul_le_mul_of_nonneg_left (hle (pos x)) ha
    linarith
  · intro k hk
    rw [key (ideal k)]
    simp only [lineUtil]
    rw [heq k hk]

/-- **Condition (∗) on a line** (Section 3b): every utility `b − a |x − q|` with `a ≥ 0` lies above
a non-negative combination of the members' utilities plus a constant, with equality at the
members' ideals. The members to combine are the nearest on each side of `q`, or the outermost
member when `q` lies beyond all of them. -/
lemma line_star (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (b a q : ℝ) (ha : 0 ≤ a) (S : Finset V) (hS : S.Nonempty) :
    ∃ w : V → ℝ, ∃ c : ℝ, (∀ m ∈ S, 0 ≤ w m) ∧
      (∀ x, ∑ m ∈ S, w m * lineUtil (β m) (α m) (pos (ideal m)) pos x + c
        ≤ lineUtil b a q pos x) ∧
      (∀ k ∈ S, lineUtil b a q pos (ideal k)
        = ∑ m ∈ S, w m * lineUtil (β m) (α m) (pos (ideal m)) pos (ideal k) + c) := by
  by_cases hL : (S.filter (fun m => pos (ideal m) ≤ q)).Nonempty
  · by_cases hG : (S.filter (fun m => q ≤ pos (ideal m))).Nonempty
    · -- members on both sides of `q`: the nearest on each side
      obtain ⟨m1, hm1, hmax⟩ := Finset.exists_max_image _ (fun m => pos (ideal m)) hL
      obtain ⟨m2, hm2, hmin⟩ := Finset.exists_min_image _ (fun m => pos (ideal m)) hG
      rw [Finset.mem_filter] at hm1 hm2
      obtain ⟨l, hl0, hl1, hmix⟩ := abs_le_mix q (pos (ideal m1)) (pos (ideal m2)) hm1.2 hm2.2
      refine star_of_mix pos ideal α β hα b a q ha S m1 m2 hm1.1 hm2.1 l 0 hl0 hl1 ?_ ?_
      · intro y
        rw [add_zero]
        exact (hmix y).1
      · intro k hk
        rw [add_zero]
        apply (hmix _).2
        by_cases hkq : pos (ideal k) ≤ q
        · left
          exact hmax k (Finset.mem_filter.mpr ⟨hk, hkq⟩)
        · right
          exact hmin k (Finset.mem_filter.mpr ⟨hk, (not_le.mp hkq).le⟩)
    · -- every member left of `q`: the rightmost member
      obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image S (fun m => pos (ideal m)) hS
      have hq0 : pos (ideal m0) ≤ q := by
        by_contra h
        exact hG ⟨m0, Finset.mem_filter.mpr ⟨hm0, (not_le.mp h).le⟩⟩
      refine star_of_mix pos ideal α β hα b a q ha S m0 m0 hm0 hm0 1 (q - pos (ideal m0))
        zero_le_one le_rfl ?_ ?_
      · intro y
        have := (abs_le_edge' y q (pos (ideal m0)) hq0).1
        simp only [one_mul, sub_self, zero_mul, add_zero]
        linarith
      · intro k hk
        simp only [one_mul, sub_self, zero_mul, add_zero]
        exact (abs_le_edge' _ q _ hq0).2 (hmax k hk)
  · -- every member right of `q`: the leftmost member
    obtain ⟨m0, hm0, hmin⟩ := Finset.exists_min_image S (fun m => pos (ideal m)) hS
    have hq0 : q ≤ pos (ideal m0) := by
      by_contra h
      exact hL ⟨m0, Finset.mem_filter.mpr ⟨hm0, (not_le.mp h).le⟩⟩
    refine star_of_mix pos ideal α β hα b a q ha S m0 m0 hm0 hm0 1 (pos (ideal m0) - q)
      zero_le_one le_rfl ?_ ?_
    · intro y
      have := (abs_le_edge y q (pos (ideal m0)) hq0).1
      simp only [one_mul, sub_self, zero_mul, add_zero]
      linarith
    · intro k hk
      simp only [one_mul, sub_self, zero_mul, add_zero]
      exact (abs_le_edge _ q _ hq0).2 (hmin k hk)

end Line

section Lotteries

variable {X : Type*} [Fintype X]

/-- The expected utility of a lottery `L` on the finite set of outcomes. -/
noncomputable def eu (L : X → ℝ) (u : X → ℝ) : ℝ := ∑ x, L x * u x

lemma eu_mono (L : X → ℝ) (hL : ∀ x, 0 ≤ L x) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    eu L f ≤ eu L g := by
  unfold eu
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hL x)

omit [DecidableEq V] in
lemma eu_lin (L : X → ℝ) (hL : ∑ x, L x = 1) (S : Finset V) (w : V → ℝ) (U : V → X → ℝ)
    (c : ℝ) : eu L (fun x => ∑ m ∈ S, w m * U m x + c) = ∑ m ∈ S, w m * eu L (U m) + c := by
  unfold eu
  have h1 : ∑ x, L x * ∑ m ∈ S, w m * U m x = ∑ m ∈ S, w m * ∑ x, L x * U m x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro _ _
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have h2 : ∑ x, L x * c = c := by rw [← Finset.sum_mul, hL, one_mul]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, h1, h2]

/-- **The lemma behind the theorem for one dimension** (Section 3b). `R S` is the outcome law from
the group `S`; a call at `S` is worth the average of the values of `R (S ∖ {k})`, so `hIR` says
that every group's outcome, agreed or called, is worth at least its call to each member. If every
utility in the class `C` satisfies condition (∗), and the members' own utilities belong to `C`,
then the outcome from every group is worth at least the random ballot over its members to every
utility in `C`, member or not. -/
theorem random_ballot_floor (U : V → X → ℝ) (ideal : V → X) (R : Finset V → X → ℝ)
    (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (U m)) ≤ eu (R S) (U m))
    (C : Set (X → ℝ)) (hU : ∀ m, U m ∈ C)
    (hstar : ∀ u ∈ C, ∀ S : Finset V, S.Nonempty → ∃ w : V → ℝ, ∃ c : ℝ,
      (∀ m ∈ S, 0 ≤ w m) ∧ (∀ x, ∑ m ∈ S, w m * U m x + c ≤ u x) ∧
      (∀ k ∈ S, u (ideal k) = ∑ m ∈ S, w m * U m (ideal k) + c)) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n + 1 → ∀ u ∈ C,
      avg S (fun k => u (ideal k)) ≤ eu (R S) u := by
  intro n
  induction n with
  | zero =>
    intro S hS u _
    have hS' : S.card = 1 := by omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
    simp [avg_singleton, h1]
  | succ n ih =>
    intro S hS
    have h2 : 2 ≤ S.card := by omega
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- the members: individual rationality and the induction hypothesis
    have hmem : ∀ m ∈ S, avg S (fun k => U m (ideal k)) ≤ eu (R S) (U m) := by
      intro m hm
      calc avg S (fun k => U m (ideal k))
          = avg S (fun k => avg (S.erase k) (fun l => U m (ideal l))) :=
            (avg_erase S _ h2).symm
        _ ≤ avg S (fun k => eu (R (S.erase k)) (U m)) :=
            avg_mono S (fun k hk => ih (S.erase k)
              (by rw [Finset.card_erase_of_mem hk]; omega) (U m) (hU m))
        _ ≤ eu (R S) (U m) := hIR S h2 m hm
    -- everyone: condition (∗)
    intro u hu
    obtain ⟨w, c, hw, hle, heq⟩ := hstar u hu S hne
    have hs : ∑ m ∈ S, w m * avg S (fun k => U m (ideal k))
        ≤ ∑ m ∈ S, w m * eu (R S) (U m) :=
      Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hmem m hm) (hw m hm)
    calc avg S (fun k => u (ideal k))
        = avg S (fun k => ∑ m ∈ S, w m * U m (ideal k) + c) := avg_congr S heq
      _ = ∑ m ∈ S, w m * avg S (fun k => U m (ideal k)) + c :=
          avg_lin S hne S w (fun m k => U m (ideal k)) c
      _ ≤ ∑ m ∈ S, w m * eu (R S) (U m) + c := by linarith
      _ = eu (R S) (fun x => ∑ m ∈ S, w m * U m x + c) :=
          (eu_lin (R S) (hR1 S) S w U c).symm
      _ ≤ eu (R S) u := eu_mono (R S) (hR0 S) hle

/-- **The theorem for one dimension** (Section 3b). Outcomes are finitely many points `pos x` of a
line, member `m` has utility `β m − α m |pos x − pos (ideal m)|` with `α m > 0`, and every group's
outcome law `R S` is worth at least its call to each member. Then, to every utility
`b − a |pos x − q|` with `a ≥ 0`, the outcome from every group `S` is worth at least the random
ballot over `S`: no one, member or not, falls below their endowment at any stage. -/
theorem line_ge_endowment (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu (R S) (lineUtil (β m) (α m) (pos (ideal m)) pos))
    (b a q : ℝ) (ha : 0 ≤ a) (S : Finset V) (hS : S.Nonempty) :
    avg S (fun k => lineUtil b a q pos (ideal k)) ≤ eu (R S) (lineUtil b a q pos) :=
  random_ballot_floor (fun m => lineUtil (β m) (α m) (pos (ideal m)) pos) ideal R hR0 hR1 h1 hIR
    {u | ∃ b a q : ℝ, 0 ≤ a ∧ u = lineUtil b a q pos}
    (fun m => ⟨β m, α m, pos (ideal m), (hα m).le, rfl⟩)
    (fun u hu S hS => by
      obtain ⟨b', a', q', ha', rfl⟩ := hu
      exact line_star pos ideal α β hα b' a' q' ha' S hS)
    (S.card - 1) S (by have := hS.card_pos; omega) (lineUtil b a q pos)
    ⟨b, a, q, ha, rfl⟩


/-! ### The mean of the peaks on a line -/

lemma eu_congr_supp (L : X → ℝ) {f g : X → ℝ} (h : ∀ x, L x ≠ 0 → f x = g x) :
    eu L f = eu L g := by
  unfold eu
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : L x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [h x hx]

lemma eu_sub_const (L : X → ℝ) (hL : ∑ x, L x = 1) (f : X → ℝ) (c : ℝ) :
    eu L (fun x => f x - c) = eu L f - c := by
  unfold eu
  have h : ∑ x, L x * (f x - c) = ∑ x, L x * f x - (∑ x, L x) * c := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, hL, one_mul]

lemma eu_const_sub (L : X → ℝ) (hL : ∑ x, L x = 1) (f : X → ℝ) (c : ℝ) :
    eu L (fun x => c - f x) = c - eu L f := by
  unfold eu
  have h : ∑ x, L x * (c - f x) = (∑ x, L x) * c - ∑ x, L x * f x := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, hL, one_mul]

lemma eu_add_sub (L : X → ℝ) (hL : ∑ x, L x = 1) (f g : X → ℝ) (c : ℝ) :
    eu L (fun x => f x + g x - c) = eu L f + eu L g - c := by
  unfold eu
  have h : ∑ x, L x * (f x + g x - c) = ∑ x, L x * f x + ∑ x, L x * g x - (∑ x, L x) * c := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, hL, one_mul]

lemma eu_line (L : X → ℝ) (hL : ∑ x, L x = 1) (b a q : ℝ) (pos : X → ℝ) :
    eu L (lineUtil b a q pos) = b - a * eu L (fun x => |pos x - q|) := by
  unfold eu lineUtil
  have h : ∑ x, L x * (b - a * |pos x - q|) = (∑ x, L x) * b - a * ∑ x, L x * |pos x - q| := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, hL, one_mul]

/-- A non-negative function with expectation at most zero vanishes wherever the lottery has
mass. -/
lemma eu_eq_zero_of_nonneg (L : X → ℝ) (hL : ∀ x, 0 ≤ L x) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : eu L g ≤ 0) : ∀ x, L x ≠ 0 → g x = 0 := by
  intro x hx
  unfold eu at h
  have hn : ∀ y ∈ (Finset.univ : Finset X), 0 ≤ L y * g y := fun y _ => mul_nonneg (hL y) (hg y)
  have hsum : ∑ y, L y * g y = 0 := le_antisymm h (Finset.sum_nonneg hn)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum x (Finset.mem_univ x)
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd h0 hx
  · exact h0

/-- Induction on the size of the group, for `line_mean`. -/
theorem line_mean_aux [DecidableEq X] (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ)
    (hα : ∀ m, 0 < α m) (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x)
    (hR1 : ∀ S, ∑ x, R S x = 1) (hδ : ∀ j x, R {j} x = if x = ideal j then 1 else 0)
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu (R S) (lineUtil (β m) (α m) (pos (ideal m)) pos)) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n + 1 →
      (∀ x, R S x ≠ 0 → ∃ m1 ∈ S, ∃ m2 ∈ S, pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2)) ∧
      eu (R S) pos = avg S (fun k => pos (ideal k)) := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hS' : S.card = 1 := by omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hδ] at hx
      split_ifs at hx with hxj
      · subst hxj
        exact ⟨j, Finset.mem_singleton_self j, j, Finset.mem_singleton_self j, le_rfl, le_rfl⟩
      · exact absurd rfl hx
    · rw [avg_singleton]
      unfold eu
      simp [hδ]
  | succ n ih =>
    intro S hS
    have h2 : 2 ≤ S.card := by omega
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- the members at the two edges
    obtain ⟨m1, hm1, hmin⟩ := Finset.exists_min_image S (fun m => pos (ideal m)) hne
    obtain ⟨m2, hm2, hmax⟩ := Finset.exists_max_image S (fun m => pos (ideal m)) hne
    have ihk : ∀ k ∈ S, (∀ x, R (S.erase k) x ≠ 0 → ∃ a ∈ S.erase k, ∃ b ∈ S.erase k,
        pos (ideal a) ≤ pos x ∧ pos x ≤ pos (ideal b)) ∧
        eu (R (S.erase k)) pos = avg (S.erase k) (fun l => pos (ideal l)) := by
      intro k hk
      exact ih (S.erase k) (by rw [Finset.card_erase_of_mem hk]; omega)
    have hin : ∀ k ∈ S, ∀ x, R (S.erase k) x ≠ 0 →
        pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2) := by
      intro k hk x hx
      obtain ⟨a, ha, b, hb, hax, hxb⟩ := (ihk k hk).1 x hx
      exact ⟨(hmin a (Finset.mem_of_mem_erase ha)).trans hax,
        hxb.trans (hmax b (Finset.mem_of_mem_erase hb))⟩
    -- the call, measured by the distances from the two edges
    have hk1 : ∀ k ∈ S, eu (R (S.erase k)) (fun x => |pos x - pos (ideal m1)|)
        = avg (S.erase k) (fun l => pos (ideal l)) - pos (ideal m1) := by
      intro k hk
      rw [eu_congr_supp (R (S.erase k)) (f := fun x => |pos x - pos (ideal m1)|)
        (g := fun x => pos x - pos (ideal m1))
        (fun x hx => abs_of_nonneg (show 0 ≤ pos x - pos (ideal m1) by
          linarith [(hin k hk x hx).1])),
        eu_sub_const _ (hR1 _) pos (pos (ideal m1)), (ihk k hk).2]
    have hk2 : ∀ k ∈ S, eu (R (S.erase k)) (fun x => |pos x - pos (ideal m2)|)
        = pos (ideal m2) - avg (S.erase k) (fun l => pos (ideal l)) := by
      intro k hk
      rw [eu_congr_supp (R (S.erase k)) (f := fun x => |pos x - pos (ideal m2)|)
        (g := fun x => pos (ideal m2) - pos x)
        (fun x hx => (abs_of_nonpos (show pos x - pos (ideal m2) ≤ 0 by
          linarith [(hin k hk x hx).2])).trans (neg_sub _ _)),
        eu_const_sub _ (hR1 _) pos (pos (ideal m2)), (ihk k hk).2]
    have hc1 : avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m1)|))
        = avg S (fun k => pos (ideal k)) - pos (ideal m1) := by
      rw [avg_congr S hk1, avg_sub_const S hne, avg_erase S _ h2]
    have hc2 : avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m2)|))
        = pos (ideal m2) - avg S (fun k => pos (ideal k)) := by
      rw [avg_congr S hk2, avg_const_sub S hne, avg_erase S _ h2]
    -- individual rationality: no member's expected distance exceeds the call's
    have hd : ∀ m ∈ S, eu (R S) (fun x => |pos x - pos (ideal m)|)
        ≤ avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m)|)) := by
      intro m hm
      have h := hIR S h2 m hm
      rw [eu_line _ (hR1 S), avg_congr S (fun k _ => eu_line (R (S.erase k)) (hR1 _) (β m) (α m)
        (pos (ideal m)) pos), avg_affine S hne] at h
      have h' : α m * eu (R S) (fun x => |pos x - pos (ideal m)|)
          ≤ α m * avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m)|)) := by
        linarith
      exact le_of_mul_le_mul_left h' (hα m)
    have H1 := hd m1 hm1
    rw [hc1] at H1
    have H2 := hd m2 hm2
    rw [hc2] at H2
    -- the mass stays between the edges
    have hg : ∀ x, 0 ≤ |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
        - (pos (ideal m2) - pos (ideal m1)) := fun x => by
      linarith [le_abs_self (pos x - pos (ideal m1)), neg_abs_le (pos x - pos (ideal m2))]
    have hz := eu_eq_zero_of_nonneg (R S) (hR0 S)
      (fun x => |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
        - (pos (ideal m2) - pos (ideal m1))) hg
      (by rw [eu_add_sub _ (hR1 S)]; linarith)
    have hsupp : ∀ x, R S x ≠ 0 → pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2) := by
      intro x hx
      have hzx : |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
          - (pos (ideal m2) - pos (ideal m1)) = 0 := hz x hx
      constructor
      · linarith [neg_abs_le (pos x - pos (ideal m1)), neg_abs_le (pos x - pos (ideal m2))]
      · linarith [le_abs_self (pos x - pos (ideal m1)), le_abs_self (pos x - pos (ideal m2))]
    -- inside the interval the distances are linear, and the mean is pinned
    have e1 : eu (R S) (fun x => |pos x - pos (ideal m1)|) = eu (R S) pos - pos (ideal m1) := by
      rw [eu_congr_supp (R S) (f := fun x => |pos x - pos (ideal m1)|)
        (g := fun x => pos x - pos (ideal m1))
        (fun x hx => abs_of_nonneg (show 0 ≤ pos x - pos (ideal m1) by
          linarith [(hsupp x hx).1])),
        eu_sub_const _ (hR1 S) pos (pos (ideal m1))]
    have e2 : eu (R S) (fun x => |pos x - pos (ideal m2)|) = pos (ideal m2) - eu (R S) pos := by
      rw [eu_congr_supp (R S) (f := fun x => |pos x - pos (ideal m2)|)
        (g := fun x => pos (ideal m2) - pos x)
        (fun x hx => (abs_of_nonpos (show pos x - pos (ideal m2) ≤ 0 by
          linarith [(hsupp x hx).2])).trans (neg_sub _ _)),
        eu_const_sub _ (hR1 S) pos (pos (ideal m2))]
    refine ⟨fun x hx => ⟨m1, hm1, m2, hm2, hsupp x hx⟩, ?_⟩
    rw [e1] at H1
    rw [e2] at H2
    linarith

/-- **The mean of the peaks** (Section 3d). On a line with losses proportional to distance, if
every group's outcome is worth at least its call to each member, then the outcome law from every
group puts all its mass between the lowest and the highest ideal of its members, and its mean is
the mean of their ideals. -/
theorem line_mean [DecidableEq X] (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ)
    (hα : ∀ m, 0 < α m) (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x)
    (hR1 : ∀ S, ∑ x, R S x = 1) (hδ : ∀ j x, R {j} x = if x = ideal j then 1 else 0)
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu (R S) (lineUtil (β m) (α m) (pos (ideal m)) pos))
    (S : Finset V) (hS : S.Nonempty) :
    (∀ x, R S x ≠ 0 → ∃ m1 ∈ S, ∃ m2 ∈ S, pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2)) ∧
      eu (R S) pos = avg S (fun k => pos (ideal k)) :=
  line_mean_aux pos ideal α β hα R hR0 hR1 hδ hIR (S.card - 1) S (by have := hS.card_pos; omega)


/-! ### Efficiency on a line -/

lemma mix_exists (μ a c : ℝ) (h1 : a ≤ μ) (h2 : μ ≤ c) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ μ = l * a + (1 - l) * c := by
  by_cases hac : a = c
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have hμ : μ = a := le_antisymm (hac ▸ h2) h1
    rw [hμ]
    ring
  · have hd : 0 < c - a := by
      have := lt_of_le_of_ne (h1.trans h2) hac
      linarith
    have hl' : (c - μ) / (c - a) * (c - a) = c - μ := by field_simp [hd.ne']
    refine ⟨(c - μ) / (c - a), div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · rw [div_le_one hd]
      linarith
    · linear_combination hl'

/-- Jensen's inequality for the distance from a point. -/
lemma jensen_abs (L : X → ℝ) (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1) (pos : X → ℝ) (p : ℝ) :
    |eu L pos - p| ≤ eu L (fun x => |pos x - p|) := by
  rw [← eu_sub_const L hL1 pos p]
  unfold eu
  calc |∑ x, L x * (pos x - p)| ≤ ∑ x, |L x * (pos x - p)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, L x * |pos x - p| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (hL0 x)]

lemma eu_two [DecidableEq X] (lo hi : X) (l : ℝ) (f : X → ℝ) :
    eu (fun x => (if x = lo then l else 0) + (if x = hi then 1 - l else 0)) f
      = l * f lo + (1 - l) * f hi := by
  unfold eu
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma sum_two [DecidableEq X] (lo hi : X) (l : ℝ) :
    ∑ x, ((if x = lo then l else 0) + (if x = hi then 1 - l else 0)) = 1 := by
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **Individually rational lotteries on a line** (Section 3d). On a line with losses proportional
to distance, every lottery `L` that each member of `S` weakly prefers to the call stays between
the lowest and the highest ideal of the members, has the mean of their ideals as its mean, and
gives each member at most the value of the point at that mean. -/
theorem line_ir_le_mean [DecidableEq X] (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ)
    (hα : ∀ m, 0 < α m) (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x)
    (hR1 : ∀ S, ∑ x, R S x = 1) (hδ : ∀ j x, R {j} x = if x = ideal j then 1 else 0)
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu (R S) (lineUtil (β m) (α m) (pos (ideal m)) pos))
    (S : Finset V) (h2 : 2 ≤ S.card) (L : X → ℝ) (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hLir : ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu L (lineUtil (β m) (α m) (pos (ideal m)) pos)) :
    (∀ x, L x ≠ 0 → ∃ m1 ∈ S, ∃ m2 ∈ S, pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2)) ∧
      eu L pos = avg S (fun k => pos (ideal k)) ∧
      ∀ m ∈ S, eu L (lineUtil (β m) (α m) (pos (ideal m)) pos)
        ≤ β m - α m * |avg S (fun k => pos (ideal k)) - pos (ideal m)| := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨m1, hm1, hmin⟩ := Finset.exists_min_image S (fun m => pos (ideal m)) hne
  obtain ⟨m2, hm2, hmax⟩ := Finset.exists_max_image S (fun m => pos (ideal m)) hne
  have ihk : ∀ k ∈ S, (∀ x, R (S.erase k) x ≠ 0 → ∃ a ∈ S.erase k, ∃ b ∈ S.erase k,
      pos (ideal a) ≤ pos x ∧ pos x ≤ pos (ideal b)) ∧
      eu (R (S.erase k)) pos = avg (S.erase k) (fun l => pos (ideal l)) := by
    intro k hk
    exact line_mean pos ideal α β hα R hR0 hR1 hδ hIR (S.erase k)
      (by rw [← Finset.card_pos, Finset.card_erase_of_mem hk]; omega)
  have hin : ∀ k ∈ S, ∀ x, R (S.erase k) x ≠ 0 →
      pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2) := by
    intro k hk x hx
    obtain ⟨a, ha, b, hb, hax, hxb⟩ := (ihk k hk).1 x hx
    exact ⟨(hmin a (Finset.mem_of_mem_erase ha)).trans hax,
      hxb.trans (hmax b (Finset.mem_of_mem_erase hb))⟩
  have hk1 : ∀ k ∈ S, eu (R (S.erase k)) (fun x => |pos x - pos (ideal m1)|)
      = avg (S.erase k) (fun l => pos (ideal l)) - pos (ideal m1) := by
    intro k hk
    rw [eu_congr_supp (R (S.erase k)) (f := fun x => |pos x - pos (ideal m1)|)
      (g := fun x => pos x - pos (ideal m1))
      (fun x hx => abs_of_nonneg (show 0 ≤ pos x - pos (ideal m1) by
        linarith [(hin k hk x hx).1])),
      eu_sub_const _ (hR1 _) pos (pos (ideal m1)), (ihk k hk).2]
  have hk2 : ∀ k ∈ S, eu (R (S.erase k)) (fun x => |pos x - pos (ideal m2)|)
      = pos (ideal m2) - avg (S.erase k) (fun l => pos (ideal l)) := by
    intro k hk
    rw [eu_congr_supp (R (S.erase k)) (f := fun x => |pos x - pos (ideal m2)|)
      (g := fun x => pos (ideal m2) - pos x)
      (fun x hx => (abs_of_nonpos (show pos x - pos (ideal m2) ≤ 0 by
        linarith [(hin k hk x hx).2])).trans (neg_sub _ _)),
      eu_const_sub _ (hR1 _) pos (pos (ideal m2)), (ihk k hk).2]
  have hc1 : avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m1)|))
      = avg S (fun k => pos (ideal k)) - pos (ideal m1) := by
    rw [avg_congr S hk1, avg_sub_const S hne, avg_erase S _ h2]
  have hc2 : avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m2)|))
      = pos (ideal m2) - avg S (fun k => pos (ideal k)) := by
    rw [avg_congr S hk2, avg_const_sub S hne, avg_erase S _ h2]
  have hd : ∀ m ∈ S, eu L (fun x => |pos x - pos (ideal m)|)
      ≤ avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m)|)) := by
    intro m hm
    have h := hLir m hm
    rw [eu_line _ hL1, avg_congr S (fun k _ => eu_line (R (S.erase k)) (hR1 _) (β m) (α m)
      (pos (ideal m)) pos), avg_affine S hne] at h
    have h' : α m * eu L (fun x => |pos x - pos (ideal m)|)
        ≤ α m * avg S (fun k => eu (R (S.erase k)) (fun x => |pos x - pos (ideal m)|)) := by
      linarith
    exact le_of_mul_le_mul_left h' (hα m)
  have H1 := hd m1 hm1
  rw [hc1] at H1
  have H2 := hd m2 hm2
  rw [hc2] at H2
  have hg : ∀ x, 0 ≤ |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
      - (pos (ideal m2) - pos (ideal m1)) := fun x => by
    linarith [le_abs_self (pos x - pos (ideal m1)), neg_abs_le (pos x - pos (ideal m2))]
  have hz := eu_eq_zero_of_nonneg L hL0
    (fun x => |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
      - (pos (ideal m2) - pos (ideal m1))) hg
    (by rw [eu_add_sub _ hL1]; linarith)
  have hsupp : ∀ x, L x ≠ 0 → pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2) := by
    intro x hx
    have hzx : |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
        - (pos (ideal m2) - pos (ideal m1)) = 0 := hz x hx
    constructor
    · linarith [neg_abs_le (pos x - pos (ideal m1)), neg_abs_le (pos x - pos (ideal m2))]
    · linarith [le_abs_self (pos x - pos (ideal m1)), le_abs_self (pos x - pos (ideal m2))]
  have e1 : eu L (fun x => |pos x - pos (ideal m1)|) = eu L pos - pos (ideal m1) := by
    rw [eu_congr_supp L (f := fun x => |pos x - pos (ideal m1)|)
      (g := fun x => pos x - pos (ideal m1))
      (fun x hx => abs_of_nonneg (show 0 ≤ pos x - pos (ideal m1) by
        linarith [(hsupp x hx).1])),
      eu_sub_const _ hL1 pos (pos (ideal m1))]
  have e2 : eu L (fun x => |pos x - pos (ideal m2)|) = pos (ideal m2) - eu L pos := by
    rw [eu_congr_supp L (f := fun x => |pos x - pos (ideal m2)|)
      (g := fun x => pos (ideal m2) - pos x)
      (fun x hx => (abs_of_nonpos (show pos x - pos (ideal m2) ≤ 0 by
        linarith [(hsupp x hx).2])).trans (neg_sub _ _)),
      eu_const_sub _ hL1 pos (pos (ideal m2))]
  rw [e1] at H1
  rw [e2] at H2
  have hmean : eu L pos = avg S (fun k => pos (ideal k)) := by linarith
  refine ⟨fun x hx => ⟨m1, hm1, m2, hm2, hsupp x hx⟩, hmean, ?_⟩
  intro m _
  rw [eu_line _ hL1]
  have hj := jensen_abs L hL0 hL1 pos (pos (ideal m))
  rw [hmean] at hj
  have := mul_le_mul_of_nonneg_left hj (hα m).le
  linarith

/-- **Efficient agreements on a line** (Section 3d). If a lottery `L` that each member of `S` weakly
prefers to the call cannot be improved for the members, in the sense that every individually
rational lottery weakly better for every member is no better for any, then `L` gives every member
exactly the value of the point at the mean of the members' ideals. The improvement used is the
mixture of the two member ideals next to the mean that has the mean as its mean. -/
theorem line_efficient [DecidableEq X] (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ)
    (hα : ∀ m, 0 < α m) (R : Finset V → X → ℝ) (hR0 : ∀ S x, 0 ≤ R S x)
    (hR1 : ∀ S, ∑ x, R S x = 1) (hδ : ∀ j x, R {j} x = if x = ideal j then 1 else 0)
    (hIR : ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu (R S) (lineUtil (β m) (α m) (pos (ideal m)) pos))
    (S : Finset V) (h2 : 2 ≤ S.card) (L : X → ℝ) (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hLir : ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu L (lineUtil (β m) (α m) (pos (ideal m)) pos))
    (heff : ∀ L' : X → ℝ, (∀ x, 0 ≤ L' x) → ∑ x, L' x = 1 →
      (∀ m ∈ S,
        avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
          ≤ eu L' (lineUtil (β m) (α m) (pos (ideal m)) pos)) →
      (∀ m ∈ S, eu L (lineUtil (β m) (α m) (pos (ideal m)) pos)
        ≤ eu L' (lineUtil (β m) (α m) (pos (ideal m)) pos)) →
      ∀ m ∈ S, eu L' (lineUtil (β m) (α m) (pos (ideal m)) pos)
        ≤ eu L (lineUtil (β m) (α m) (pos (ideal m)) pos)) :
    ∀ m ∈ S, eu L (lineUtil (β m) (α m) (pos (ideal m)) pos)
      = β m - α m * |avg S (fun k => pos (ideal k)) - pos (ideal m)| := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨_, _, hbound⟩ :=
    line_ir_le_mean pos ideal α β hα R hR0 hR1 hδ hIR S h2 L hL0 hL1 hLir
  -- the member ideals next to the mean
  obtain ⟨m1, hm1, hmin⟩ := Finset.exists_min_image S (fun m => pos (ideal m)) hne
  obtain ⟨m2, hm2, hmax⟩ := Finset.exists_max_image S (fun m => pos (ideal m)) hne
  have hμ1 : pos (ideal m1) ≤ avg S (fun k => pos (ideal k)) :=
    avg_ge_min S hne (fun k => pos (ideal k)) m1 hmin
  have hμ2 : avg S (fun k => pos (ideal k)) ≤ pos (ideal m2) :=
    avg_le_max S hne (fun k => pos (ideal k)) m2 hmax
  have hLo : (S.filter (fun m => pos (ideal m) ≤ avg S (fun k => pos (ideal k)))).Nonempty :=
    ⟨m1, Finset.mem_filter.mpr ⟨hm1, hμ1⟩⟩
  have hHi : (S.filter (fun m => avg S (fun k => pos (ideal k)) ≤ pos (ideal m))).Nonempty :=
    ⟨m2, Finset.mem_filter.mpr ⟨hm2, hμ2⟩⟩
  obtain ⟨lo, hlo, hlomax⟩ := Finset.exists_max_image _ (fun m => pos (ideal m)) hLo
  obtain ⟨hi, hhi, himin⟩ := Finset.exists_min_image _ (fun m => pos (ideal m)) hHi
  rw [Finset.mem_filter] at hlo hhi
  obtain ⟨l, hl0, hl1, hμl⟩ := mix_exists _ _ _ hlo.2 hhi.2
  -- the mixture of the two
  obtain ⟨M, hM⟩ : ∃ M : X → ℝ,
      M = fun x => (if x = ideal lo then l else 0) + (if x = ideal hi then 1 - l else 0) :=
    ⟨_, rfl⟩
  have hM0 : ∀ x, 0 ≤ M x := by
    intro x
    simp only [hM]
    apply add_nonneg <;> split_ifs <;> linarith
  have hM1 : ∑ x, M x = 1 := by
    rw [hM]
    exact sum_two (ideal lo) (ideal hi) l
  have hMv : ∀ f : X → ℝ, eu M f = l * f (ideal lo) + (1 - l) * f (ideal hi) := by
    intro f
    rw [hM]
    exact eu_two (ideal lo) (ideal hi) l f
  -- it gives every member the value of the mean
  have hMm : ∀ m ∈ S, eu M (lineUtil (β m) (α m) (pos (ideal m)) pos)
      = β m - α m * |avg S (fun k => pos (ideal k)) - pos (ideal m)| := by
    intro m hm
    rw [hMv]
    simp only [lineUtil]
    by_cases hside : pos (ideal m) ≤ avg S (fun k => pos (ideal k))
    · have hmlo : pos (ideal m) ≤ pos (ideal lo) :=
        hlomax m (Finset.mem_filter.mpr ⟨hm, hside⟩)
      rw [abs_of_nonneg (by linarith [hlo.2, hhi.2] : 0 ≤ pos (ideal lo) - pos (ideal m)),
        abs_of_nonneg (by linarith [hlo.2, hhi.2] : 0 ≤ pos (ideal hi) - pos (ideal m)),
        abs_of_nonneg (by linarith [hlo.2, hhi.2] : 0 ≤ avg S (fun k => pos (ideal k)) - pos (ideal m)), hμl]
      ring
    · have hmhi : pos (ideal hi) ≤ pos (ideal m) :=
        himin m (Finset.mem_filter.mpr ⟨hm, (not_le.mp hside).le⟩)
      rw [abs_of_nonpos (by linarith [hlo.2, hhi.2] : pos (ideal lo) - pos (ideal m) ≤ 0),
        abs_of_nonpos (by linarith [hlo.2, hhi.2] : pos (ideal hi) - pos (ideal m) ≤ 0),
        abs_of_nonpos (by linarith [hlo.2, hhi.2] : avg S (fun k => pos (ideal k)) - pos (ideal m) ≤ 0), hμl]
      ring
  have hML : ∀ m ∈ S, eu L (lineUtil (β m) (α m) (pos (ideal m)) pos)
      ≤ eu M (lineUtil (β m) (α m) (pos (ideal m)) pos) :=
    fun m hm => (hbound m hm).trans (hMm m hm).ge
  have hMir : ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (lineUtil (β m) (α m) (pos (ideal m)) pos))
        ≤ eu M (lineUtil (β m) (α m) (pos (ideal m)) pos) :=
    fun m hm => (hLir m hm).trans (hML m hm)
  intro m hm
  exact le_antisymm (hbound m hm)
    ((hMm m hm).symm.le.trans (heff M hM0 hM1 hMir hML m hm))

/-! ### The call as a game: proposals -/

/-- The lottery of a call at `S`: the average of the outcome laws one removal later. -/
noncomputable def callLaw (R : Finset V → X → ℝ) (S : Finset V) : X → ℝ :=
  fun x => avg S (fun k => R (S.erase k) x)

omit [DecidableEq V] in
lemma eu_avg (S : Finset V) (P : V → X → ℝ) (u : X → ℝ) :
    eu (fun x => avg S (fun k => P k x)) u = avg S (fun k => eu (P k) u) := by
  unfold eu avg
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

omit [DecidableEq V] in
/-- **The proposer's best reply** (Section 3g, part 2). Against the acceptance rule of
`accept_weakly_dominant`, a proposal `L'` is enacted exactly when every member weakly prefers it
to the call `C`, and otherwise the call follows. A lottery `Pk` that is best for the proposer `k`
among the acceptable lotteries does at least as well for `k` as any proposal. -/
theorem proposer_best (S : Finset V) (k : V) (U : V → X → ℝ) (C Pk : X → ℝ)
    (hbest : ∀ L : X → ℝ, (∀ x, 0 ≤ L x) → ∑ x, L x = 1 →
      (∀ m ∈ S, eu C (U m) ≤ eu L (U m)) → eu L (U k) ≤ eu Pk (U k))
    (hC0 : ∀ x, 0 ≤ C x) (hC1 : ∑ x, C x = 1)
    (L' : X → ℝ) (hL0 : ∀ x, 0 ≤ L' x) (hL1 : ∑ x, L' x = 1) :
    eu (if ∀ m ∈ S, eu C (U m) ≤ eu L' (U m) then L' else C) (U k) ≤ eu Pk (U k) := by
  split_ifs with h
  · exact hbest L' hL0 hL1 h
  · exact hbest C hC0 hC1 (fun _ _ => le_refl _)

/-- **One Raiffa step is individually rational** (Section 3g). If at every group of two or more
the outcome law is the average, over a uniformly drawn proposer `k`, of proposals `P S k` that
every member weakly prefers to the call, then every member weakly prefers the outcome to the
call. -/
theorem raiffa_ir (U : V → X → ℝ) (R : Finset V → X → ℝ) (P : Finset V → V → X → ℝ)
    (hR : ∀ S : Finset V, 2 ≤ S.card → R S = fun x => avg S (fun k => P S k x))
    (hacc : ∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ m ∈ S,
      eu (callLaw R S) (U m) ≤ eu (P S k) (U m)) :
    ∀ S : Finset V, 2 ≤ S.card → ∀ m ∈ S,
      avg S (fun k => eu (R (S.erase k)) (U m)) ≤ eu (R S) (U m) := by
  intro S hS m hm
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcall : eu (callLaw R S) (U m) = avg S (fun k => eu (R (S.erase k)) (U m)) :=
    eu_avg S (fun k => R (S.erase k)) (U m)
  rw [hR S hS, eu_avg, ← hcall]
  calc eu (callLaw R S) (U m) = avg S (fun _ => eu (callLaw R S) (U m)) :=
        (avg_const S hne _).symm
    _ ≤ avg S (fun k => eu (P S k) (U m)) := avg_mono S (fun k hk => hacc S hS k hk m hm)

/-- **The call game harms no one on a line** (Sections 3g and 3b). With losses proportional to
distance, if every group's outcome is one Raiffa step over proposals that every member weakly
prefers to the call, then to every utility `b − a |pos x − q|` with `a ≥ 0` the outcome from
every group is worth at least the random ballot over its members. -/
theorem call_game_line (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ) (hα : ∀ m, 0 < α m)
    (R : Finset V → X → ℝ) (P : Finset V → V → X → ℝ)
    (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hR : ∀ S : Finset V, 2 ≤ S.card → R S = fun x => avg S (fun k => P S k x))
    (hacc : ∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ m ∈ S,
      eu (callLaw R S) (lineUtil (β m) (α m) (pos (ideal m)) pos)
        ≤ eu (P S k) (lineUtil (β m) (α m) (pos (ideal m)) pos))
    (b a q : ℝ) (ha : 0 ≤ a) (S : Finset V) (hS : S.Nonempty) :
    avg S (fun k => lineUtil b a q pos (ideal k)) ≤ eu (R S) (lineUtil b a q pos) :=
  line_ge_endowment pos ideal α β hα R hR0 hR1 h1
    (raiffa_ir (fun m => lineUtil (β m) (α m) (pos (ideal m)) pos) R P hR hacc) b a q ha S hS

end Lotteries

/-! ### Safe agreements -/

section Safe

variable {X : Type*} [Fintype X] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Safe agreements leave everyone at least the endowment** (Section 3f, part 1). Outcomes are
finitely many points `pos x` of a real vector space. If every group's outcome is worth at least
its call to every concave utility, then to every concave utility it is worth at least the random
ballot over the group's members. -/
theorem safe_ge_endowment (pos : X → E) (ideal : V → X) (R : Finset V → X → ℝ)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hsafe : ∀ f : E → ℝ, ConcaveOn ℝ Set.univ f → ∀ S : Finset V, 2 ≤ S.card →
      avg S (fun k => eu (R (S.erase k)) (fun x => f (pos x))) ≤ eu (R S) (fun x => f (pos x)))
    {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (S : Finset V) (hS : S.Nonempty) :
    avg S (fun k => f (pos (ideal k))) ≤ eu (R S) (fun x => f (pos x)) :=
  floor (fun k => f (pos (ideal k))) (fun T => eu (R T) (fun x => f (pos x)))
    (fun j => h1 j _) (hsafe f hf) S hS

/-- **Safe agreements have the mean of the ideals as their mean** (Section 3f, part 2): every
linear functional, being concave together with its negative, takes on the outcome the value it
has at the mean of the members' ideals. -/
theorem safe_mean (pos : X → E) (ideal : V → X) (R : Finset V → X → ℝ)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hsafe : ∀ f : E → ℝ, ConcaveOn ℝ Set.univ f → ∀ S : Finset V, 2 ≤ S.card →
      avg S (fun k => eu (R (S.erase k)) (fun x => f (pos x))) ≤ eu (R S) (fun x => f (pos x)))
    (ℓ : E →ₗ[ℝ] ℝ) (S : Finset V) (hS : S.Nonempty) :
    eu (R S) (fun x => ℓ (pos x)) = ℓ (mean S (fun k => pos (ideal k))) := by
  have hle := safe_ge_endowment pos ideal R h1 hsafe (ℓ.concaveOn convex_univ) S hS
  have hge := safe_ge_endowment pos ideal R h1 hsafe ((-ℓ).concaveOn convex_univ) S hS
  have hmean : avg S (fun k => ℓ (pos (ideal k))) = ℓ (mean S (fun k => pos (ideal k))) := by
    unfold avg mean
    rw [map_smul, map_sum, smul_eq_mul]
  simp only [LinearMap.neg_apply] at hge
  rw [avg_neg] at hge
  have e : eu (R S) (fun x => -ℓ (pos x)) = -eu (R S) (fun x => ℓ (pos x)) := by
    unfold eu
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e] at hge
  rw [← hmean]
  linarith

/-- **The mean is the least risky safe agreement** (Section 3f, part 2): every concave utility
weakly prefers the mean of the members' ideals to the outcome of any safe behaviour. -/
theorem safe_le_mean (pos : X → E) (ideal : V → X) (R : Finset V → X → ℝ)
    (hR0 : ∀ S x, 0 ≤ R S x) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h1 : ∀ j u, eu (R {j}) u = u (ideal j))
    (hsafe : ∀ f : E → ℝ, ConcaveOn ℝ Set.univ f → ∀ S : Finset V, 2 ≤ S.card →
      avg S (fun k => eu (R (S.erase k)) (fun x => f (pos x))) ≤ eu (R S) (fun x => f (pos x)))
    {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (S : Finset V) (hS : S.Nonempty) :
    eu (R S) (fun x => f (pos x)) ≤ f (mean S (fun k => pos (ideal k))) := by
  have hJ : ∑ x, R S x • f (pos x) ≤ f (∑ x, R S x • pos x) :=
    hf.le_map_sum (fun x _ => hR0 S x) (hR1 S) (fun _ _ => Set.mem_univ _)
  have hm : ∑ x, R S x • pos x = mean S (fun k => pos (ideal k)) := by
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff (R := ℝ) (v := _)).mp
    intro φ
    rw [map_sub, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← safe_mean pos ideal R h1 hsafe φ S hS]
    unfold eu
    exact sub_self _
  unfold eu
  simpa only [smul_eq_mul, hm] using hJ

end Safe

end CoreDraw
