module

public import Mathlib
public import Alignment.StrategyLottery

@[expose] public section

/-!
# The leader rule without its assumptions

*The Leader Rule without Its Assumptions* (`notes/alignment/leader-rule-without-its-assumptions.md`),
Propositions 1 to 3 and the example after Proposition 1, in the model of `StrategyLottery.lean`:
voters with strict rankings `r v`, margins `mg`, and the leader rule `Approves`.

* `next_leader`: **Proposition 1 (latest poll only)**. With no margin zero between different
  candidates (an odd number of voters), a candidate other than the leader with the highest tally
  at the poll (L, R) beats L, by the largest margin of any candidate against L. So a Condorcet
  winner that leads keeps the lead (`condorcet_keeps`), and a dominant set, such as the top
  cycle, is not left once one of its members leads (`dominant_kept`).
* `example15`: the example of fifteen voters. S is the Condorcet winner, and at every poll led by
  A, B or C one candidate has the highest tally, with no tie, and it is the leader or the next of
  A, C, B; so from such a poll S never leads. Checked by `decide`.
* `independent_challenger`: **Proposition 2**, in the limit the note takes: if only L leads, with
  the challengers in any proportions, L has a higher score than x exactly when its average
  margin against the challengers exceeds `m_xL`. From `StrategyLottery.prop1`.
* `dominated_W`, `dominated_F`, `dominated_tally`: **Proposition 3**. If every voter prefers y to
  x, then at every poll x has at most the approvals of y, under the answer with weight `w` on the
  challenger (`ApprovesW`, the leader rule for `w = 0`, `approves_eq_W`) and under the less liked
  front-runner (`ApprovesF`); and so for the expected scores under any frequencies of polls.

Differences from the note. Proposition 3 holds for every weight `w ≥ 0`, not only the two of the
note. The remark after Proposition 1 that the polls that recur depend on the margins only through
their order is not formalised. The example's "the leaders go round A, C, B" is checked as stated
above: a leader may keep the lead for a round (at the poll (B, C), B has 11 approvals and A 10),
and the next leader is never S.
-/

open Finset StrategyLottery

namespace LeaderVariants

variable {V C : Type*} [Fintype V] [DecidableEq C]

/-- The tally of x at the poll (L, R) when every voter answers it by the leader rule. -/
def tally (r : V → C → ℕ) (L R x : C) : ℕ := (univ.filter fun v => Approves r L R v x).card

lemma tally_leader (r : V → C → ℕ) (L R : C) :
    tally r L R L = (univ.filter fun v => r v L < r v R).card := by
  unfold tally Approves; simp

lemma tally_other (r : V → C → ℕ) (L R x : C) (h : x ≠ L) :
    tally r L R x = (univ.filter fun v => r v x < r v L).card := by
  unfold tally Approves; simp [h]

/-! ### Proposition 1: the latest poll only -/

/-- **Proposition 1 (latest poll only).** With strict rankings and no margin zero between
different candidates (an odd number of voters), a candidate other than the leader that has the
highest tally at the poll (L, R) beats L, and by the largest margin of all candidates against L. -/
theorem next_leader {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v))
    (hodd : ∀ x y, x ≠ y → mg r x y ≠ 0) {L R : C} (hLR : L ≠ R) {y : C} (hyL : y ≠ L)
    (hy : ∀ x, tally r L R x ≤ tally r L R y) :
    0 < mg r y L ∧ ∀ x, x ≠ L → mg r x L ≤ mg r y L := by
  have hty : (tally r L R y : ℝ) = (Fintype.card V + mg r y L) / 2 := by
    rw [tally_other r L R y hyL, count hr hyL]
  refine ⟨?_, fun x hx => ?_⟩
  · by_contra hneg
    have hlt : mg r y L < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hodd y L hyL)
    rcases lt_or_gt_of_ne (hodd L R hLR) with h | h
    · -- R beats L, and R's tally is above half
      have hR := hy R
      have : (tally r L R R : ℝ) = (Fintype.card V + mg r R L) / 2 := by
        rw [tally_other r L R R (Ne.symm hLR), count hr (Ne.symm hLR)]
      have hRL : mg r R L = - mg r L R := mg_anti r R L
      have : (tally r L R R : ℝ) ≤ tally r L R y := by exact_mod_cast hR
      have : ((mg r R L : ℤ) : ℝ) > 0 := by rw [hRL]; push_cast; exact_mod_cast neg_pos.2 h
      have : ((mg r y L : ℤ) : ℝ) < 0 := by exact_mod_cast hlt
      linarith
    · have hL := hy L
      have : (tally r L R L : ℝ) = (Fintype.card V + mg r L R) / 2 := by
        rw [tally_leader, count hr hLR]
      have : (tally r L R L : ℝ) ≤ tally r L R y := by exact_mod_cast hL
      have : ((mg r L R : ℤ) : ℝ) > 0 := by exact_mod_cast h
      have : ((mg r y L : ℤ) : ℝ) < 0 := by exact_mod_cast hlt
      linarith
  · have htx : (tally r L R x : ℝ) = (Fintype.card V + mg r x L) / 2 := by
      rw [tally_other r L R x hx, count hr hx]
    have : (tally r L R x : ℝ) ≤ tally r L R y := by exact_mod_cast hy x
    have : ((mg r x L : ℤ) : ℝ) ≤ mg r y L := by linarith
    exact_mod_cast this

/-- A Condorcet winner that leads keeps the lead. -/
theorem condorcet_keeps {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v))
    (hodd : ∀ x y, x ≠ y → mg r x y ≠ 0) {L R : C} (hLR : L ≠ R)
    (hcw : ∀ x, x ≠ L → 0 < mg r L x) {y : C} (hy : ∀ x, tally r L R x ≤ tally r L R y) :
    y = L := by
  by_contra hyL
  have h1 := (next_leader hr hodd hLR hyL hy).1
  have h2 := hcw y hyL
  rw [mg_anti] at h1; omega

/-- A dominant set (every member beats every other candidate), such as the top cycle, is not
left once one of its members leads. -/
theorem dominant_kept {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v))
    (hodd : ∀ x y, x ≠ y → mg r x y ≠ 0) (D : Set C)
    (hD : ∀ a ∈ D, ∀ b ∉ D, 0 < mg r a b) {L R : C} (hLR : L ≠ R) (hL : L ∈ D) {y : C}
    (hy : ∀ x, tally r L R x ≤ tally r L R y) : y ∈ D := by
  by_contra hyD
  have hyL : y ≠ L := fun h => hyD (h ▸ hL)
  have h1 := (next_leader hr hodd hLR hyL hy).1
  have h2 := hD L hL y hyD
  rw [mg_anti] at h1; omega

/-! ### The example: a Condorcet winner that never leads -/

/-- Fifteen voters over A, S, B, C (encoded 0, 1, 2, 3): 4 ASBC, 1 ABSC, 1 ABCS, 5 BSCA, 3 CSAB,
1 CASB. Each voter's ranking as a list, best first. -/
def ex15 (v : Fin 15) : List (Fin 4) :=
  if v.val < 4 then [0, 1, 2, 3]
  else if v.val < 5 then [0, 2, 1, 3]
  else if v.val < 6 then [0, 2, 3, 1]
  else if v.val < 11 then [2, 1, 3, 0]
  else if v.val < 14 then [3, 1, 0, 2]
  else [3, 0, 1, 2]

/-- The rank of each candidate with each voter. -/
def rk15 (v : Fin 15) (x : Fin 4) : ℕ := (ex15 v).idxOf x

/-- The leader that follows: A → C → B → A. -/
def next15 (L : Fin 4) : Fin 4 := if L = 0 then 3 else if L = 3 then 2 else 0

/-- **The example after Proposition 1.** S is the Condorcet winner, and at every poll led by A,
B or C one candidate has the highest tally, with no tie: the leader itself or the next of A, C, B.
So from such a poll S never leads. -/
theorem example15 :
    (∀ x, x ≠ 1 → 0 < mg rk15 1 x) ∧
    ∀ L R : Fin 4, L ≠ 1 → L ≠ R → ∃ y, (y = L ∨ y = next15 L) ∧
      ∀ x, x ≠ y → tally rk15 L R x < tally rk15 L R y := by
  decide

/-! ### Proposition 2: an independent challenger -/

/-- **Proposition 2 (an independent challenger)**, in the limit in which L leads always: if only
L leads, with the challengers in any proportions, then a candidate x other than L has the score
n/2 + m_xL/2 and L the score n/2 plus half its average margin against the challengers. So L has a
higher score than x exactly when that average exceeds m_xL. -/
theorem independent_challenger [Fintype C] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v))
    {π : C → C → ℝ} (hπ : IsHistory π) {L : C} (honly : ∀ L', L' ≠ L → ∀ R, π L' R = 0)
    {x : C} (hx : x ≠ L) :
    score r π x < score r π L ↔ (mg r x L : ℝ) < hh r π L := by
  have hlead : lead π = fun L' => if L' = L then 1 else 0 := by
    funext L'
    by_cases h : L' = L
    · subst h
      have := hπ.total
      rw [Finset.sum_eq_single L' (fun b _ hb => by simp [honly b hb]) (by simp)] at this
      simp [lead, this]
    · simp [lead, h, honly L' h]
  have hhx : hh r π x = 0 := by simp [hh, honly x hx]
  rw [prop1 hr hπ, prop1 hr hπ, hhx, hlead]
  simp only [gg, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, mg_self,
    Int.cast_zero, zero_add, add_zero]
  constructor <;> intro h <;> linarith

/-! ### Proposition 3: what holds throughout -/

/-- Answering the poll (L, R) with weight `w` on the challenger: the leader is approved by a voter
who prefers it to the challenger, another candidate by one who prefers it to the mixture of leader
and challenger with weight `w` on the challenger. With `w = 0` this is the leader rule. -/
def ApprovesW (u : V → C → ℝ) (w : ℝ) (L R : C) (v : V) (x : C) : Prop :=
  if x = L then u v R < u v L else (1 - w) * u v L + w * u v R < u v x

noncomputable instance (u : V → C → ℝ) (w : ℝ) (L R : C) (v : V) (x : C) :
    Decidable (ApprovesW u w L R v x) := by
  unfold ApprovesW; infer_instance

/-- The less liked front-runner: a voter approves every candidate she prefers to the front-runner
she likes less. -/
def ApprovesF (u : V → C → ℝ) (L R : C) (v : V) (x : C) : Prop :=
  (if u v L < u v R then u v L else u v R) < u v x

noncomputable instance (u : V → C → ℝ) (L R : C) (v : V) (x : C) :
    Decidable (ApprovesF u L R v x) := by
  unfold ApprovesF; infer_instance

omit [Fintype V] in
lemma approvesW_mono {u : V → C → ℝ} {w : ℝ} (hw0 : 0 ≤ w) {x y : C} (hxy : x ≠ y)
    {v : V} (hv : u v x < u v y) {L R : C} (h : ApprovesW u w L R v x) : ApprovesW u w L R v y := by
  unfold ApprovesW at *
  by_cases hxL : x = L
  · subst hxL
    simp only [ite_true] at h
    simp only [Ne.symm hxy, ite_false]
    nlinarith
  · simp only [hxL, ite_false] at h
    by_cases hyL : y = L
    · subst hyL
      simp only [ite_true]
      by_contra hc
      push Not at hc
      nlinarith
    · simp only [hyL, ite_false]; linarith

omit [Fintype V] in
omit [DecidableEq C] in
lemma approvesF_mono {u : V → C → ℝ} {x y : C} {v : V} (hv : u v x < u v y) {L R : C}
    (h : ApprovesF u L R v x) : ApprovesF u L R v y := by
  unfold ApprovesF at *; linarith

/-- **Proposition 3 (what holds throughout).** Let every voter prefer y to x. Then at every poll,
under the answer with any weight `w ≥ 0` (the leader rule for `w = 0`), x has at most the
approvals of y; and so for the expected scores under any frequencies of polls, whatever the
memory and the choice of challenger. -/
theorem dominated_W [Fintype C] {u : V → C → ℝ} {w : ℝ} (hw0 : 0 ≤ w) {x y : C}
    (hxy : x ≠ y) (hv : ∀ v, u v x < u v y) (π : C → C → ℝ) (hπ : ∀ L R, 0 ≤ π L R) :
    (∀ L R, (univ.filter fun v => ApprovesW u w L R v x).card ≤
      (univ.filter fun v => ApprovesW u w L R v y).card) ∧
    ∑ L, ∑ R, π L R * ((univ.filter fun v => ApprovesW u w L R v x).card : ℝ) ≤
      ∑ L, ∑ R, π L R * ((univ.filter fun v => ApprovesW u w L R v y).card : ℝ) := by
  classical
  have h1 : ∀ L R, (univ.filter fun v => ApprovesW u w L R v x).card ≤
      (univ.filter fun v => ApprovesW u w L R v y).card := fun L R =>
    card_le_card fun v hvx => by
      simp only [mem_filter, mem_univ, true_and] at hvx ⊢
      exact approvesW_mono hw0 hxy (hv v) hvx
  exact ⟨h1, sum_le_sum fun L _ => sum_le_sum fun R _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h1 L R) (hπ L R)⟩

omit [DecidableEq C] in
/-- Proposition 3 for the less liked front-runner. -/
theorem dominated_F [Fintype C] {u : V → C → ℝ} {x y : C} (hv : ∀ v, u v x < u v y)
    (π : C → C → ℝ) (hπ : ∀ L R, 0 ≤ π L R) :
    (∀ L R, (univ.filter fun v => ApprovesF u L R v x).card ≤
      (univ.filter fun v => ApprovesF u L R v y).card) ∧
    ∑ L, ∑ R, π L R * ((univ.filter fun v => ApprovesF u L R v x).card : ℝ) ≤
      ∑ L, ∑ R, π L R * ((univ.filter fun v => ApprovesF u L R v y).card : ℝ) := by
  classical
  have h1 : ∀ L R, (univ.filter fun v => ApprovesF u L R v x).card ≤
      (univ.filter fun v => ApprovesF u L R v y).card := fun L R =>
    card_le_card fun v hvx => by
      simp only [mem_filter, mem_univ, true_and] at hvx ⊢
      exact approvesF_mono (hv v) hvx
  exact ⟨h1, sum_le_sum fun L _ => sum_le_sum fun R _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h1 L R) (hπ L R)⟩

omit [Fintype V] in
/-- The leader rule of `StrategyLottery.lean` is the answer with weight 0 for the utilities given
by the ranks. -/
lemma approves_eq_W (r : V → C → ℕ) (L R : C) (v : V) (x : C) :
    Approves r L R v x ↔ ApprovesW (fun v x => -(r v x : ℝ)) 0 L R v x := by
  unfold Approves ApprovesW
  split_ifs <;> simp

/-- Proposition 3 for the leader rule with ranks: at every poll, a candidate ranked below y by
every voter has at most the tally of y. -/
theorem dominated_tally {r : V → C → ℕ} {x y : C} (hxy : x ≠ y) (hv : ∀ v, r v y < r v x)
    (L R : C) : tally r L R x ≤ tally r L R y := by
  classical
  unfold tally
  exact card_le_card fun v hvx => by
    simp only [mem_filter, mem_univ, true_and, approves_eq_W] at hvx ⊢
    exact approvesW_mono le_rfl hxy (by simpa using hv v) hvx

end LeaderVariants
