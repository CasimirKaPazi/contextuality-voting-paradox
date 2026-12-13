/-
  *Strategy and the Maximal Lottery*
  (`notes/alignment/strategy-and-maximal-lotteries.md`): Propositions 1 and 2,
  the example after them (Section 3), and Proposition 3 (Section 6).

  Setting. Voters form a finite set V, `r v x` is the rank of candidate x with
  voter v, smaller is better, and different candidates have different ranks.
  `mg r x y` is the margin of x over y. A history gives every poll (L, R) with
  L ≠ R a frequency (`IsHistory`). Voters answer by the leader rule
  (`Approves`), which is an assumption on their behaviour, as in the note.

  * `prop1`: the expected score of x is n/2 + (g_x + h_x)/2.
  * `prop2_many`: for a maximal lottery q (`ClonesMaximal.IsMaxL`) with more than
    one candidate in its support there is a history with leaders q and h_x = 0
    for every x, and with every such history the candidates in the support have
    score n/2 and all others at most n/2.
  * `prop2_single`: if q is a single candidate, no score is higher than that
    candidate's, whoever the challengers are. With margins of 0, which need an
    even number of voters, another candidate can have the same score.
  * `converse_fails`: the profile 7 ABC, 6 BCA, 5 CAB and the frequencies of the
    note give all candidates the score 9, and the leaders' lottery is not
    maximal.
  * `prop3_bound`, `prop3`: if no voter approves the least preferred candidate,
    a tally is at most the number who do not rank the candidate last. If every
    voter approves some candidate, one ranked last by more than the fraction
    1 − 1/m does not have the highest tally. The note asks that voters approve
    their favourite; a ballot that is not empty is enough.

  Not here: the convergence, which is computed and not proved in the note.
-/

module

public import Mathlib
public import Symmetry.ClonesMaximal

@[expose] public section

open Finset ClonesMaximal

namespace StrategyLottery

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

/-! ### The model -/

/-- The number who prefer x to y minus the number who prefer y to x; `r v x` is
    the rank of x with voter v, smaller is better. -/
def mg (r : V → C → ℕ) (x y : C) : ℤ :=
  (univ.filter fun v => r v x < r v y).card - (univ.filter fun v => r v y < r v x).card

/-- The leader rule: at the poll (L, R) voter v approves the candidates preferred
    to L, and L itself if L is preferred to R. -/
def Approves (r : V → C → ℕ) (L R : C) (v : V) (x : C) : Prop :=
  if x = L then r v L < r v R else r v x < r v L

instance (r : V → C → ℕ) (L R : C) (v : V) (x : C) : Decidable (Approves r L R v x) := by
  unfold Approves; infer_instance

/-- The expected score of x when each voter recalls a poll with frequencies π. -/
noncomputable def score (r : V → C → ℕ) (π : C → C → ℝ) (x : C) : ℝ :=
  ∑ L, ∑ R, π L R * ((univ.filter fun v => Approves r L R v x).card : ℝ)

/-- The frequency with which L has led. -/
def lead (π : C → C → ℝ) (L : C) : ℝ := ∑ R, π L R

/-- The margin of x against the lottery q. -/
def gg (r : V → C → ℕ) (q : C → ℝ) (x : C) : ℝ := ∑ L, q L * (mg r x L : ℝ)

/-- The margin of x against its own challengers. -/
def hh (r : V → C → ℕ) (π : C → C → ℝ) (x : C) : ℝ := ∑ R, π x R * (mg r x R : ℝ)

/-- Frequencies of polls: not negative, adding up to one, leader and challenger
    different. -/
structure IsHistory (π : C → C → ℝ) : Prop where
  nonneg : ∀ L R, 0 ≤ π L R
  diag : ∀ L, π L L = 0
  total : ∑ L, ∑ R, π L R = 1

omit [Fintype C] [DecidableEq C] in
lemma mg_self (r : V → C → ℕ) (x : C) : mg r x x = 0 := by simp [mg]

omit [Fintype C] [DecidableEq C] in
lemma mg_anti (r : V → C → ℕ) (x y : C) : mg r x y = - mg r y x := by simp [mg]

omit [Fintype C] [DecidableEq C] in
lemma count {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {x y : C} (h : x ≠ y) :
    ((univ.filter fun v => r v x < r v y).card : ℝ) = (Fintype.card V + mg r x y) / 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => r v x < r v y)
  have h2 : (univ.filter fun v => ¬ r v x < r v y) = univ.filter fun v => r v y < r v x :=
    Finset.filter_congr fun v _ => by
      have : r v x ≠ r v y := fun e => h (hr v e)
      omega
  rw [h2, card_univ] at h1
  have h3 : ((univ.filter fun v => r v x < r v y).card : ℝ) +
      (univ.filter fun v => r v y < r v x).card = Fintype.card V := by exact_mod_cast h1
  unfold mg
  push_cast
  linarith

/-! ### Proposition 1 -/

/-- **Proposition 1 (scores).** The expected score of x is n/2 + (g_x + h_x)/2. -/
theorem prop1 {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {π : C → C → ℝ}
    (hπ : IsHistory π) (x : C) :
    score r π x = (Fintype.card V : ℝ) / 2 + (gg r (lead π) x + hh r π x) / 2 := by
  have hterm : ∀ L R, π L R * ((univ.filter fun v => Approves r L R v x).card : ℝ) =
      π L R * (Fintype.card V : ℝ) / 2 + π L R * (mg r x L : ℝ) / 2 +
        (if L = x then π x R * (mg r x R : ℝ) / 2 else 0) := fun L R => by
    by_cases hL : L = x
    · subst hL
      by_cases hR : R = L
      · subst hR; simp [hπ.diag]
      · simp only [Approves, ite_true]
        rw [count hr (Ne.symm hR), mg_self]
        push_cast; ring
    · simp only [Approves, Ne.symm hL, hL, ite_false]
      rw [count hr (Ne.symm hL)]
      ring
  unfold score
  simp only [hterm, Finset.sum_add_distrib]
  have e1 : ∑ L, ∑ R, π L R * (Fintype.card V : ℝ) / 2 = (Fintype.card V : ℝ) / 2 := by
    simp only [← Finset.sum_div, ← Finset.sum_mul, hπ.total, one_mul]
  have e2 : ∑ L, ∑ R, π L R * (mg r x L : ℝ) / 2 = gg r (lead π) x / 2 := by
    simp only [← Finset.sum_div, ← Finset.sum_mul, gg, lead]
  have e3 : ∑ L, ∑ R, (if L = x then π x R * (mg r x R : ℝ) / 2 else 0) = hh r π x / 2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.sum_div, hh]
  rw [e1, e2, e3]
  ring

/-! ### Proposition 2 -/

omit [Fintype C] [DecidableEq C] in
lemma skew (r : V → C → ℕ) : Skew fun x y => (mg r x y : ℝ) := fun x y => by
  simp only
  rw [mg_anti r x y]; push_cast; ring

omit [DecidableEq C] in
lemma gg_eq (r : V → C → ℕ) (q : C → ℝ) (x : C) :
    gg r q x = - ∑ L, q L * (mg r L x : ℝ) := by
  unfold gg
  rw [← Finset.sum_neg_distrib]
  exact sum_congr rfl fun L _ => by rw [mg_anti r x L]; push_cast; ring

omit [DecidableEq C] in
/-- For a maximal lottery no candidate has a positive margin against it. -/
lemma gg_nonpos {r : V → C → ℕ} {q : C → ℝ} (hq : IsMaxL (fun x y => (mg r x y : ℝ)) q) (x : C) :
    gg r q x ≤ 0 := by
  rw [gg_eq]; linarith [hq.2.2 x]

omit [DecidableEq C] in
lemma gg_zero {r : V → C → ℕ} {q : C → ℝ} (hq : IsMaxL (fun x y => (mg r x y : ℝ)) q) {x : C}
    (hx : 0 < q x) : gg r q x = 0 := by
  rw [gg_eq, zero_of_pos (skew r) hq hx, neg_zero]

lemma pos_of_mul_pos_left' {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  by_contra hb
  exact absurd (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.mp hb)) (not_le.mpr h)

/-- Challengers against which x has margin 0 on average. -/
lemma exists_challengers {r : V → C → ℕ} {q : C → ℝ}
    (hq : IsMaxL (fun x y => (mg r x y : ℝ)) q) {x y : C} (hx : 0 < q x) (hy : 0 < q y)
    (hxy : y ≠ x) : ∃ ρ : C → ℝ, (∀ R, 0 ≤ ρ R) ∧ ρ x = 0 ∧ ∑ R, ρ R = 1 ∧
      ∑ R, ρ R * (mg r x R : ℝ) = 0 := by
  have hz := gg_zero hq hx
  unfold gg at hz
  by_cases h : ∃ L ∈ univ, q L * (mg r x L : ℝ) ≠ 0
  · obtain ⟨p, -, hp⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hz h
    obtain ⟨z, -, hn⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (fun L => -(q L * (mg r x L : ℝ))) (by rw [Finset.sum_neg_distrib, hz, neg_zero])
      (h.imp fun L hL => ⟨hL.1, neg_ne_zero.mpr hL.2⟩)
    have hp' : 0 < (mg r x p : ℝ) := pos_of_mul_pos_left' hp (hq.1 p)
    have hn' : 0 < -(mg r x z : ℝ) := by
      have : 0 < q z * -(mg r x z : ℝ) := by linarith
      exact pos_of_mul_pos_left' this (hq.1 z)
    set a : ℝ := (mg r x p : ℝ)
    set b : ℝ := -(mg r x z : ℝ)
    have hpx : p ≠ x := fun e => by
      have : a = 0 := by simp [a, e, mg_self]
      linarith
    have hzx : z ≠ x := fun e => by
      have : b = 0 := by simp [b, e, mg_self]
      linarith
    have hab : 0 < a + b := by linarith
    refine ⟨fun R => (if R = p then b / (a + b) else 0) + (if R = z then a / (a + b) else 0),
      fun R => ?_, ?_, ?_, ?_⟩
    · have : 0 ≤ b / (a + b) := by positivity
      have : 0 ≤ a / (a + b) := by positivity
      simp only
      split_ifs <;> linarith
    · simp [Ne.symm hpx, Ne.symm hzx]
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      field_simp; ring
    · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ,
        ite_true]
      have ez : (mg r x z : ℝ) = -b := by simp [b]
      rw [ez]
      show b / (a + b) * a + a / (a + b) * -b = 0
      ring
  · push Not at h
    have h0 : (mg r x y : ℝ) = 0 := (mul_eq_zero.mp (h y (mem_univ y))).resolve_left hy.ne'
    refine ⟨fun R => if R = y then 1 else 0, fun R => by simp only; split_ifs <;> norm_num,
      by simp [Ne.symm hxy], by simp, by simp [h0]⟩

/-- **Proposition 2, more than one candidate in the support.** Challengers can be
    assigned so that every h_x is 0; and with every such history the candidates
    in the support have score n/2 and all others at most n/2. -/
theorem prop2_many {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {q : C → ℝ}
    (hq : IsMaxL (fun x y => (mg r x y : ℝ)) q) (hs : ∃ x y, x ≠ y ∧ 0 < q x ∧ 0 < q y) :
    (∃ π, IsHistory π ∧ lead π = q ∧ ∀ x, hh r π x = 0) ∧
    ∀ π, IsHistory π → lead π = q → (∀ x, hh r π x = 0) →
      (∀ x, 0 < q x → score r π x = (Fintype.card V : ℝ) / 2) ∧
      ∀ x, score r π x ≤ (Fintype.card V : ℝ) / 2 := by
  constructor
  · have hex : ∀ x, ∃ ρ : C → ℝ, 0 < q x → (∀ R, 0 ≤ ρ R) ∧ ρ x = 0 ∧ ∑ R, ρ R = 1 ∧
        ∑ R, ρ R * (mg r x R : ℝ) = 0 := fun x => by
      by_cases hx : 0 < q x
      · obtain ⟨a, b, hab, ha, hb⟩ := hs
        by_cases hax : a = x
        · obtain ⟨ρ, h⟩ := exists_challengers hq hx hb (fun e => hab (hax.trans e.symm))
          exact ⟨ρ, fun _ => h⟩
        · obtain ⟨ρ, h⟩ := exists_challengers hq hx ha hax
          exact ⟨ρ, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose ρ hρ using hex
    have hz : ∀ x, ¬ 0 < q x → q x = 0 := fun x h => le_antisymm (not_lt.mp h) (hq.1 x)
    have hl : lead (fun x R => q x * ρ x R) = q := by
      funext x
      simp only [lead, ← Finset.mul_sum]
      by_cases hx : 0 < q x
      · rw [(hρ x hx).2.2.1, mul_one]
      · rw [hz x hx, zero_mul]
    refine ⟨fun x R => q x * ρ x R, ⟨fun x R => ?_, fun x => ?_, ?_⟩, hl, fun x => ?_⟩
    · by_cases hx : 0 < q x
      · exact mul_nonneg hx.le ((hρ x hx).1 R)
      · simp [hz x hx]
    · by_cases hx : 0 < q x
      · simp [(hρ x hx).2.1]
      · simp [hz x hx]
    · calc ∑ L, ∑ R, q L * ρ L R = ∑ L, lead (fun x R => q x * ρ x R) L := rfl
        _ = 1 := by rw [hl, hq.2.1]
    · simp only [hh, mul_assoc, ← Finset.mul_sum]
      by_cases hx : 0 < q x
      · rw [(hρ x hx).2.2.2, mul_zero]
      · rw [hz x hx, zero_mul]
  · intro π hπ hl hh0
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [prop1 hr hπ, hl, hh0, gg_zero hq hx]; ring
    · rw [prop1 hr hπ, hl, hh0]; linarith [gg_nonpos hq x]

/-- **Proposition 2, a single candidate.** If the maximal lottery is the candidate
    x, then x has the highest score whoever the challengers are; others can have
    the same score only where margins are 0. -/
theorem prop2_single {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v)) {x : C}
    (hq : IsMaxL (fun x y => (mg r x y : ℝ)) (Pi.single x 1)) {π : C → C → ℝ}
    (hπ : IsHistory π) (hl : lead π = Pi.single x 1) (y : C) : score r π y ≤ score r π x := by
  have hm : ∀ z, 0 ≤ (mg r x z : ℝ) := fun z => by
    simpa [Pi.single_apply] using hq.2.2 z
  have h1 : 0 ≤ hh r π x := Finset.sum_nonneg fun R _ => mul_nonneg (hπ.nonneg x R) (hm R)
  by_cases hyx : y = x
  · rw [hyx]
  · have h2 : ∀ R, π y R = 0 := fun R => by
      have h3 : ∑ R, π y R = 0 := by
        have := congr_fun hl y
        rwa [Pi.single_eq_of_ne hyx] at this
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => hπ.nonneg y R).mp h3 R (mem_univ R)
    have h4 : hh r π y = 0 := by simp [hh, h2]
    rw [prop1 hr hπ, prop1 hr hπ, hl, h4, gg_zero hq (x := x) (by simp)]
    linarith [gg_nonpos hq y]

/-! ### The converse fails -/

/-- 7 voters rank ABC, 6 rank BCA, 5 rank CAB. -/
def r765 (v : Fin 18) : Fin 3 → ℕ :=
  if v.val < 7 then ![0, 1, 2] else if v.val < 13 then ![2, 0, 1] else ![1, 2, 0]

lemma mg765 : (fun x y => mg r765 x y) = ![![0, 6, -4], ![-6, 0, 8], ![4, -8, 0]] := by
  decide +kernel

/-- The frequencies of the polls. -/
noncomputable def π765 : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1 / 5, 3 / 10], ![1 / 14, 0, 9 / 70], ![1 / 6, 2 / 15, 0]]

/-- **The converse fails.** With these frequencies all scores are equal to n/2 = 9,
    and the leaders' lottery (0.5, 0.2, 0.3) is not maximal. -/
theorem converse_fails : IsHistory π765 ∧ lead π765 = ![1 / 2, 1 / 5, 3 / 10] ∧
    (∀ x, score r765 π765 x = 9) ∧
    ¬ IsMaxL (fun x y => (mg r765 x y : ℝ)) (lead π765) := by
  have hm : ∀ x y, mg r765 x y = (![![0, 6, -4], ![-6, 0, 8], ![4, -8, 0]] : Fin 3 → Fin 3 → ℤ) x y :=
    fun x y => congr_fun (congr_fun mg765 x) y
  have hl : lead π765 = ![1 / 2, 1 / 5, 3 / 10] := by
    funext x
    fin_cases x <;> simp [lead, π765, Fin.sum_univ_three] <;> norm_num
  have hh0 : IsHistory π765 := by
    refine ⟨fun L R => ?_, fun L => ?_, ?_⟩
    · fin_cases L <;> fin_cases R <;> simp [π765] <;> norm_num
    · fin_cases L <;> simp [π765]
    · simp [π765, Fin.sum_univ_three]; norm_num
  have hr : ∀ v, Function.Injective (r765 v) := by decide +kernel
  refine ⟨hh0, hl, fun x => ?_, fun h => ?_⟩
  · rw [prop1 hr hh0, hl]
    simp only [gg, hh, hm, Fin.sum_univ_three]
    fin_cases x <;> simp [π765] <;> norm_num
  · have := h.2.2 2
    rw [hl] at this
    simp only [hm, Fin.sum_univ_three] at this
    simp at this
    norm_num at this

/-! ### Proposition 3: no dark horse -/

/-- The number of approvals of x. -/
def tally (b : V → Finset C) (x : C) : ℕ := (univ.filter fun v => x ∈ b v).card

omit [Fintype C] in
/-- **Proposition 3, the bound.** If no voter approves the least preferred
    candidate, x has at most the approvals of those who do not rank x last. -/
theorem prop3_bound {b : V → Finset C} {last : V → C} (hb : ∀ v, last v ∉ b v) (x : C) :
    tally b x + (univ.filter fun v => last v = x).card ≤ Fintype.card V := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => last v = x)
  have h2 : tally b x ≤ (univ.filter fun v => ¬ last v = x).card :=
    Finset.card_le_card fun v hv => by
      simp only [Finset.mem_filter, mem_univ, true_and] at hv ⊢
      rintro rfl
      exact hb v hv
  rw [card_univ] at h
  omega

/-- **Proposition 3, no dark horse.** If moreover every voter approves some
    candidate, for instance the favourite, a candidate ranked last by more than
    the fraction 1 − 1/m of the voters does not have the highest tally. -/
theorem prop3 {b : V → Finset C} {last : V → C} (hb : ∀ v, last v ∉ b v)
    (hf : ∀ v, (b v).Nonempty) {x : C}
    (hx : (Fintype.card C - 1) * Fintype.card V <
      Fintype.card C * (univ.filter fun v => last v = x).card) : ∃ y, tally b x < tally b y := by
  by_contra h
  push Not at h
  have h1 : Fintype.card V ≤ ∑ y, tally b y := by
    have e : ∑ y, tally b y = ∑ v, (b v).card := by
      simp only [tally, Finset.card_filter]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun v _ => by simp
    rw [e, ← card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v _ => Finset.card_pos.mpr (hf v)
  have h2 : ∑ y, tally b y ≤ Fintype.card C * tally b x := by
    rw [← card_univ, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ => h y
  have h3 := Nat.mul_le_mul_left (Fintype.card C) (prop3_bound hb x)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card C = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  rw [hm] at hx h2 h3
  simp only [Nat.add_sub_cancel] at hx
  nlinarith

end StrategyLottery
