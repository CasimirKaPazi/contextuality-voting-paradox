/-
  Instant runoff with three candidates, from ballots as rankings (*What Decides the Loss:
  Plurality and Instant Runoff*, `notes/strategy/strategic-information/loss-by-method.md`,
  Section 2, Lemma 3 and Proposition 4), in the encoding of `OneRescue.lean`.

  The candidates are `L = 0`, `R = 1`, `b = 2`. The poll has `b` eliminated and `L` beating `R`
  in the final, and the voters expect `b` to win both its finals. The events (`ev3`) are the ties
  for elimination of `b` with `L` and with `R` (weights `eb`, `er`), of `L` with `R` (weight
  `eLR`, after which `b` wins either way), and the tied finals of `b` with `L`, of `b` with `R`
  and of `L` with `R` (`fl`, `fr`, `fm`), each with the winner either way.

  * `value_rk`: the value of each of the six ballots, as rankings (`rk`), in these events is the
    entry of the table `LossByMethod.value`, which is thereby derived and not assumed. The tie
    of `L` and `R` for elimination contributes nothing.
  * `value_of_strict`: every strict ranking has the value of the ballot of its order
    (`ballotOf`), with the same first place.
  * `irv_L_rank`, `irv_R_rank` (Lemma 3): for a voter with a best strict ranking.
  * `irv_loss_rank` (Proposition 4): the loss of `L` against `b`, for voters with best strict
    rankings, with the shares of first places read off the rankings; the hypotheses on the poll
    are that `b` has the fewest first places and that at most half of the voters rank `R`
    above `L`, from which `t_R ≤ 1/2` follows.
  * `rescue_ev3`: the events satisfy `OneRescue.Rescue` with `b` rescued from the first round, so
    that Proposition 6 applies to them as well.

  Not here: that the events and their weights are those of instant runoff with an electorate and
  a model of errors; they are given, as in the note.
-/

module

public import Strategy.OneRescue

@[expose] public section

open Finset Classical OneRescue

namespace RunoffThree

/-- The events of instant runoff with three candidates, `L = 0`, `R = 1`, `b = 2`. -/
def ev3 (eb er fl fr fm eLR : ℝ) : Fin 6 → Event (Fin 3) :=
  ![⟨univ, 2, 0, 2, 0, eb⟩, ⟨univ, 2, 1, 2, 0, er⟩, ⟨{2, 0}, 2, 0, 2, 0, fl⟩,
    ⟨{2, 1}, 2, 1, 2, 1, fr⟩, ⟨{0, 1}, 0, 1, 0, 1, fm⟩, ⟨univ, 0, 1, 2, 2, eLR⟩]

open LossByMethod.Ballot

/-- The six ballots as rankings, lower numbers first. -/
def rk : LossByMethod.Ballot → Fin 3 → ℕ
  | LRb => ![0, 1, 2]
  | LbR => ![0, 2, 1]
  | RLb => ![1, 0, 2]
  | RbL => ![2, 0, 1]
  | bLR => ![1, 2, 0]
  | bRL => ![2, 1, 0]

lemma rk_injective (c : LossByMethod.Ballot) : Function.Injective (rk c) := by
  cases c <;> decide

/-- The utilities as a function on the candidates. -/
def uv (uL uR ub : ℝ) : Fin 3 → ℝ := ![uL, uR, ub]

lemma supports_iff (r : Fin 3 → ℕ) (S : Finset (Fin 3)) (c : Fin 3) :
    supports r S c ↔ c ∈ S ∧ ∀ z ∈ S, r c ≤ r z := Iff.rfl

/-- The value of a ranking depends only on the order of the three candidates. -/
lemma value_congr {eb er fl fr fm eLR : ℝ} {u : Fin 3 → ℝ} {r r' : Fin 3 → ℕ}
    (h : ∀ i j, r i ≤ r j ↔ r' i ≤ r' j) :
    OneRescue.value (ev3 eb er fl fr fm eLR) u r = OneRescue.value (ev3 eb er fl fr fm eLR) u r' := by
  have hs : ∀ S c, supports r S c ↔ supports r' S c := fun S c => by
    simp only [supports_iff, h]
  simp only [OneRescue.value, OneRescue.val, hs]

/-- **The table of `LossByMethod`, derived.** The value of each ballot in the events of instant
runoff is the entry of `LossByMethod.value`. -/
theorem value_rk (eb er fl fr fm eLR uL uR ub : ℝ) (c : LossByMethod.Ballot) :
    OneRescue.value (ev3 eb er fl fr fm eLR) (uv uL uR ub) (rk c) =
      LossByMethod.value eb er fl fr fm uL uR ub c := by
  cases c <;>
    simp [OneRescue.value, OneRescue.val, supports, ev3, rk, uv, Fin.sum_univ_six, LossByMethod.value,
      Fin.forall_fin_succ] <;> ring

/-- The ballot of the order of a strict ranking. -/
noncomputable def ballotOf (r : Fin 3 → ℕ) : LossByMethod.Ballot :=
  if r 0 < r 1 then (if r 1 < r 2 then LRb else if r 0 < r 2 then LbR else bLR)
  else (if r 0 < r 2 then RLb else if r 1 < r 2 then RbL else bRL)

/-- A strict ranking has the order of its ballot. -/
theorem order_ballotOf {r : Fin 3 → ℕ} (hr : Function.Injective r) (i j : Fin 3) :
    r i ≤ r j ↔ rk (ballotOf r) i ≤ rk (ballotOf r) j := by
  have h01 : r 0 ≠ r 1 := fun e => absurd (hr e) (by decide)
  have h02 : r 0 ≠ r 2 := fun e => absurd (hr e) (by decide)
  have h12 : r 1 ≠ r 2 := fun e => absurd (hr e) (by decide)
  unfold ballotOf
  fin_cases i <;> fin_cases j <;>
    by_cases a : r 0 < r 1 <;> by_cases b : r 1 < r 2 <;> by_cases c : r 0 < r 2 <;>
    simp only [a, b, c, ite_true, ite_false, rk] <;> simp <;> omega

theorem value_of_strict {eb er fl fr fm eLR : ℝ} (u : Fin 3 → ℝ) {r : Fin 3 → ℕ}
    (hr : Function.Injective r) :
    OneRescue.value (ev3 eb er fl fr fm eLR) u r = OneRescue.value (ev3 eb er fl fr fm eLR) u (rk (ballotOf r)) :=
  value_congr (order_ballotOf hr)

/-- `L` is first on a strict ranking. -/
def FirstIs (r : Fin 3 → ℕ) (x : Fin 3) : Prop := ∀ z, r x ≤ r z

instance (r : Fin 3 → ℕ) (x : Fin 3) : Decidable (FirstIs r x) := by
  unfold FirstIs; infer_instance

lemma first_rk (c : LossByMethod.Ballot) (x : Fin 3) : FirstIs (rk c) x ↔ LossByMethod.first c = x := by
  cases c <;> fin_cases x <;> decide

lemma firstIs_iff {r : Fin 3 → ℕ} (hr : Function.Injective r) (x : Fin 3) :
    FirstIs r x ↔ LossByMethod.first (ballotOf r) = x := by
  rw [← first_rk]
  simp only [FirstIs, order_ballotOf hr]

theorem first_ballotOf {r : Fin 3 → ℕ} (hr : Function.Injective r) {x : Fin 3}
    (h : FirstIs r x) : LossByMethod.first (ballotOf r) = x := (firstIs_iff hr x).mp h

/-- A best strict ranking is best among the six ballots. -/
lemma best_ballots {eb er fl fr fm eLR uL uR ub : ℝ} {r : Fin 3 → ℕ}
    (hbest : ∀ r', Function.Injective r' →
      OneRescue.value (ev3 eb er fl fr fm eLR) (uv uL uR ub) r' ≤ OneRescue.value (ev3 eb er fl fr fm eLR) (uv uL uR ub) r)
    (hr : Function.Injective r) (d : LossByMethod.Ballot) :
    LossByMethod.value eb er fl fr fm uL uR ub d ≤ LossByMethod.value eb er fl fr fm uL uR ub (ballotOf r) := by
  rw [← value_rk, ← value_rk, ← value_of_strict _ hr]
  exact hbest _ (rk_injective d)

/-- **Lemma 3 (1), for rankings.** A voter whose best strict ranking puts `L` first does not prefer
`b` to `L`. -/
theorem irv_L_rank {eb er fl fr fm eLR uL uR ub : ℝ} (hb : 0 ≤ eb) (he : 0 < eb + er)
    (hl : 0 ≤ fl) (hf : 0 ≤ fr) (hm0 : 0 ≤ fm) (hm : er < eb + 2 * fm) {r : Fin 3 → ℕ}
    (hr : Function.Injective r) (h0 : FirstIs r 0)
    (hbest : ∀ r', Function.Injective r' →
      OneRescue.value (ev3 eb er fl fr fm eLR) (uv uL uR ub) r' ≤ OneRescue.value (ev3 eb er fl fr fm eLR) (uv uL uR ub) r) :
    ub ≤ uL :=
  LossByMethod.irv_L hb he hl hf hm0 hm (first_ballotOf hr h0) (best_ballots hbest hr)

/-- **Lemma 3 (2), for rankings.** A voter whose best strict ranking puts `R` first prefers `b` to
`L` by at most `fr / (er + eb / 2 + fr)`. -/
theorem irv_R_rank {eb er fl fr fm eLR uL uR ub : ℝ} (hr0 : 0 ≤ er) (he : 0 < eb + er)
    (hl : 0 ≤ fl) (hf : 0 ≤ fr) (L0 : 0 ≤ uL) (R1 : uR ≤ 1) {r : Fin 3 → ℕ}
    (hr : Function.Injective r) (h1 : FirstIs r 1)
    (hbest : ∀ r', Function.Injective r' →
      OneRescue.value (ev3 eb er fl fr fm eLR) (uv uL uR ub) r' ≤ OneRescue.value (ev3 eb er fl fr fm eLR) (uv uL uR ub) r) :
    ub - uL ≤ fr / (er + eb / 2 + fr) :=
  LossByMethod.irv_R hr0 he hl hf L0 R1 (first_ballotOf hr h1) (best_ballots hbest hr)

/-- The candidate first on a strict ranking. -/
noncomputable def firstOf (r : Fin 3 → ℕ) : Fin 3 := LossByMethod.first (ballotOf r)

/-- **Proposition 4, for rankings.** Voters `i` with weights `w i` of sum one, utilities in `[0, 1]`
and best strict rankings `r i`. If `b` has the fewest first places and at most half of the voters
rank `R` above `L`, then `L` loses at most `max (1/4 + ψ/2) (1/3 + ψ/3)` against `b`, with
`ψ = fr / (er + eb / 2 + fr)`. -/
theorem irv_loss_rank {I : Type*} [Fintype I] {eb er fl fr fm eLR : ℝ} (hb : 0 ≤ eb)
    (hr0 : 0 ≤ er) (he : 0 < eb + er) (hl : 0 ≤ fl) (hf : 0 ≤ fr) (hm0 : 0 ≤ fm)
    (hm : er < eb + 2 * fm) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {uL uR ub : I → ℝ} (L0 : ∀ i, 0 ≤ uL i) (R1 : ∀ i, uR i ≤ 1) (b1 : ∀ i, ub i ≤ 1)
    {r : I → Fin 3 → ℕ} (hr : ∀ i, Function.Injective (r i))
    (hbest : ∀ i r', Function.Injective r' →
      OneRescue.value (ev3 eb er fl fr fm eLR) (uv (uL i) (uR i) (ub i)) r' ≤
        OneRescue.value (ev3 eb er fl fr fm eLR) (uv (uL i) (uR i) (ub i)) (r i))
    (hbL : ∑ i, w i * (if firstOf (r i) = 2 then 1 else 0) ≤
      ∑ i, w i * (if firstOf (r i) = 0 then 1 else 0))
    (hbR : ∑ i, w i * (if firstOf (r i) = 2 then 1 else 0) ≤
      ∑ i, w i * (if firstOf (r i) = 1 then 1 else 0))
    (hfin : ∑ i, w i * (if r i 1 < r i 0 then 1 else 0) ≤ 1 / 2) :
    ∑ i, w i * (ub i - uL i) ≤
      max (1 / 4 + fr / (er + eb / 2 + fr) / 2) (1 / 3 + fr / (er + eb / 2 + fr) / 3) := by
  have hpos : 0 < er + eb / 2 + fr := by linarith
  have hfirst : ∀ i, FirstIs (r i) (firstOf (r i)) := fun i => (firstIs_iff (hr i) _).mpr rfl
  -- those who put `R` first rank `R` above `L`
  have htR : ∑ i, w i * (if firstOf (r i) = 1 then 1 else 0) ≤ 1 / 2 := by
    refine le_trans (sum_le_sum fun i _ => ?_) hfin
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    by_cases h : firstOf (r i) = 1
    · have := hfirst i 0
      rw [h] at this
      have h01 : r i 1 ≠ r i 0 := fun e => absurd (hr i e) (by decide)
      have : r i 1 < r i 0 := lt_of_le_of_ne this h01
      simp [h, this]
    · simp only [h, ite_false]; split_ifs <;> norm_num
  refine LossByMethod.irv_loss hw hw1 L0 b1 (by positivity) (v := fun i => firstOf (r i))
    (fun i h => irv_L_rank hb he hl hf hm0 hm (hr i) (h ▸ hfirst i) (hbest i))
    (fun i h => irv_R_rank hr0 he hl hf (L0 i) (R1 i) (hr i) (h ▸ hfirst i) (hbest i))
    (t := fun x => ∑ i, w i * (if firstOf (r i) = x then 1 else 0)) (fun x => rfl) hbL hbR htR

/-- The events satisfy what Proposition 6 assumes, with `b` rescued from the first round and `L`
winning if `b` goes out first. -/
theorem rescue_ev3 {eb er fl fr fm eLR : ℝ} (h0 : 0 ≤ eb) (h1 : 0 ≤ er) (h2 : 0 ≤ fl)
    (h3 : 0 ≤ fr) (h4 : 0 ≤ fm) (h5 : 0 ≤ eLR) : Rescue (ev3 eb er fl fr fm eLR) 2 0 where
  wpos i := by fin_cases i <;> simpa [ev3]
  xin i := by fin_cases i <;> simp [ev3]
  yin i := by fin_cases i <;> simp [ev3]
  yb i := by fin_cases i <;> simp [ev3]
  stays i := by fin_cases i <;> simp [ev3]
  first i := by
    have : ({2, 1} : Finset (Fin 3)) ≠ univ := by decide
    fin_cases i <;> simp [ev3, this]
  safe i := by fin_cases i <;> simp [ev3]

end RunoffThree
