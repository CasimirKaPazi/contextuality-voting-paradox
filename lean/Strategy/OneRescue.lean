module

public import Strategy.LossByMethod

@[expose] public section

/-!
# One rescue under instant runoff: which events a first place changes

Proposition 6 of *What Decides the Loss: Plurality and Instant Runoff*
(`notes/strategy/strategic-information/loss-by-method.md`, Section 2a), for any number of candidates.

A ballot is a ranking `r : C → ℕ`, lower numbers first. Part 1 holds also for rankings that are not
strict; in parts 2 to 4 the ballots are strict and are best among the strict ones. An event is a tie of
two candidates `x`, `y` among the candidates `S` still present, for last place or in a final, with a
weight and with the winner `ox` if `x` stays and `oy` if `y` stays. A ballot counts for a candidate
whom it ranks first among those present, and its value in the event is the weight times the
difference of the two outcomes, with the sign of the side it counts for. The value of a ballot is
the sum over the events.

`Rescue ev b L` says what the proposition assumes of the candidate `b`: a tie of `b` is listed with
`b` as `x`; if `b` stays in a tie it wins; if it goes out in the first round, `L` wins; and where
`b` is present and not in the tie, the winner is the same either way.

* `toFirst_injective`, `supports_toFirst_self`, `supports_toFirst_other`, `supports_toFirst_absent`: what the ballot with
  `b` moved to the first place counts for.
* `event_change`: the change in one event.
* `first_place_change` (part 1): for a ballot that does not have `b` first, and a voter who does not
  prefer `L` to `b`, the value rises by at least `E (u b - u L) - 2 G (M - u b)`.
* `best_puts_first` (part 2), `not_first_prefers_little` (part 3), `one_rescue` (part 4).

Mismatch with the note as first written: part 1 was stated for every ballot and every voter. It
fails for a ballot that has `b` first already (the change is zero) and for a voter who prefers `L`
to `b` (the change in the first round can be twice the weight times a negative number). Parts 2 to
4 need it only as it is stated here.

In part 4 `one_rescue` takes as a hypothesis that at most `1 / m` of the voters have `b` first.
The count that gives it is `firstShare_le`: with strict ballots each voter has exactly one first
place, so the shares of first places (`firstShare`) add up to one (`firstShare_sum`), and the
fewest of the `m = |C|` shares is at most `1 / m`. `one_rescue_fewest` is part 4 with "b has the
fewest first places" in place of the hypothesis. The voters are weighted by shares `p` of sum one,
which covers a finite electorate counted with equal weights.
-/

namespace OneRescue

open Finset Classical

variable {C ι V : Type*} [Fintype C] [Fintype ι] [Fintype V]

/-- A tie of `x` and `y` among the candidates `S`, with the winners either way and a weight. -/
structure Event (C : Type*) where
  S : Finset C
  x : C
  y : C
  ox : C
  oy : C
  w : ℝ

/-- The ballot `r` counts for `c` among `S`. -/
def supports (r : C → ℕ) (S : Finset C) (c : C) : Prop := c ∈ S ∧ ∀ z ∈ S, r c ≤ r z

/-- The value of the ballot `r` in one event. -/
noncomputable def val (u : C → ℝ) (r : C → ℕ) (e : Event C) : ℝ :=
  e.w * ((if supports r e.S e.x then (1 : ℝ) else 0) - (if supports r e.S e.y then (1 : ℝ) else 0))
    * (u e.ox - u e.oy)

/-- The value of a ballot. -/
noncomputable def value (ev : ι → Event C) (u : C → ℝ) (r : C → ℕ) : ℝ := ∑ i, val u r (ev i)

/-- The ballot with `b` moved to the first place. -/
noncomputable def toFirst (b : C) (r : C → ℕ) : C → ℕ := fun c => if c = b then 0 else r c + 1

/-- What Proposition 6 assumes of `b`. -/
structure Rescue (ev : ι → Event C) (b L : C) : Prop where
  wpos : ∀ i, 0 ≤ (ev i).w
  xin : ∀ i, (ev i).x ∈ (ev i).S
  yin : ∀ i, (ev i).y ∈ (ev i).S
  yb : ∀ i, (ev i).y ≠ b
  stays : ∀ i, (ev i).x = b → (ev i).ox = b
  first : ∀ i, (ev i).x = b → (ev i).S = univ → (ev i).oy = L
  safe : ∀ i, b ∈ (ev i).S → (ev i).x ≠ b → (ev i).ox = (ev i).oy

/-- The weight of the ties of `b` in the first round. -/
noncomputable def E (ev : ι → Event C) (b : C) : ℝ :=
  ∑ i, if (ev i).x = b ∧ (ev i).S = univ then (ev i).w else 0

/-- The weight of the later ties and finals of `b`. -/
noncomputable def G (ev : ι → Event C) (b : C) : ℝ :=
  ∑ i, if (ev i).x = b ∧ (ev i).S ≠ univ then (ev i).w else 0

omit [Fintype C] in
theorem supports_toFirst_self {b : C} (r : C → ℕ) {S : Finset C} (hb : b ∈ S) :
    supports (toFirst b r) S b := ⟨hb, fun z _ => by simp [toFirst]⟩

omit [Fintype C] in
theorem supports_toFirst_other {b c : C} (r : C → ℕ) {S : Finset C} (hb : b ∈ S) (hc : c ≠ b) :
    ¬ supports (toFirst b r) S c := by
  rintro ⟨_, h⟩
  have := h b hb
  simp [toFirst, hc] at this

omit [Fintype C] in
theorem supports_toFirst_absent {b : C} (r : C → ℕ) {S : Finset C} (hb : b ∉ S) (c : C) :
    supports (toFirst b r) S c ↔ supports r S c := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun z hz => ?_⟩
    have := h z hz
    simpa [toFirst, ne_of_mem_of_not_mem hc hb, ne_of_mem_of_not_mem hz hb] using this
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun z hz => ?_⟩
    have := h z hz
    simpa [toFirst, ne_of_mem_of_not_mem hc hb, ne_of_mem_of_not_mem hz hb] using this

omit [Fintype C] in
/-- Moving `b` to the first place keeps a ballot strict. -/
theorem toFirst_injective (b : C) {r : C → ℕ} (hr : Function.Injective r) :
    Function.Injective (toFirst b r) := by
  intro c c' h
  by_cases hc : c = b <;> by_cases hc' : c' = b <;> simp [toFirst, hc, hc'] at h
  · rw [hc, hc']
  · exact hr h

omit [Fintype ι] in
/-- The change in one event when `b` is moved to the first place. -/
theorem event_change {ev : ι → Event C} {b L : C} (h : Rescue ev b L) {u : C → ℝ} {M : ℝ}
    (hM : ∀ c, u c ≤ M) (hd : u L ≤ u b) {r : C → ℕ} (hr : ∃ z, r z < r b) (i : ι) :
    (if (ev i).x = b ∧ (ev i).S = univ then (ev i).w * (u b - u L) else 0)
      - (if (ev i).x = b ∧ (ev i).S ≠ univ then 2 * (ev i).w * (M - u b) else 0)
      ≤ val u (toFirst b r) (ev i) - val u r (ev i) := by
  have hw := h.wpos i
  by_cases hb : b ∈ (ev i).S
  · by_cases hx : (ev i).x = b
    · have hnx : supports (toFirst b r) (ev i).S (ev i).x := by
        rw [hx]; exact supports_toFirst_self r hb
      have hny : ¬ supports (toFirst b r) (ev i).S (ev i).y := supports_toFirst_other r hb (h.yb i)
      have hc0 : (0 : ℝ) ≤ if supports r (ev i).S (ev i).y then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      have hc1 : (if supports r (ev i).S (ev i).y then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have ha0 : (0 : ℝ) ≤ if supports r (ev i).S (ev i).x then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      have ha1 : (if supports r (ev i).S (ev i).x then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      simp only [val, ite_eq_left hnx, ite_eq_right hny, h.stays i hx]
      by_cases hS : (ev i).S = univ
      · have hax : ¬ supports r (ev i).S (ev i).x := by
          rintro ⟨_, hmin⟩
          obtain ⟨z, hz⟩ := hr
          have := hmin z (by rw [hS]; exact mem_univ z)
          rw [hx] at this
          omega
        have e2 : ¬ ((ev i).x = b ∧ (ev i).S ≠ univ) := by tauto
        simp only [ite_eq_left (show (ev i).x = b ∧ (ev i).S = univ from ⟨hx, hS⟩), ite_eq_right e2, ite_eq_right hax,
          h.first i hx hS]
        have := mul_nonneg (mul_nonneg hw hc0) (sub_nonneg.mpr hd)
        nlinarith
      · have e1 : ¬ ((ev i).x = b ∧ (ev i).S = univ) := by tauto
        simp only [ite_eq_right e1, ite_eq_left (show (ev i).x = b ∧ (ev i).S ≠ univ from ⟨hx, hS⟩)]
        set a := if supports r (ev i).S (ev i).x then (1 : ℝ) else 0
        set c := if supports r (ev i).S (ev i).y then (1 : ℝ) else 0
        have hk0 : 0 ≤ (ev i).w * (1 - a + c) := mul_nonneg hw (by linarith)
        have hs : 0 ≤ M - u b := sub_nonneg.mpr (hM b)
        have h1 : (ev i).w * (1 - a + c) * (u b - M) ≤ (ev i).w * (1 - a + c) * (u b - u (ev i).oy) :=
          mul_le_mul_of_nonneg_left (by linarith [hM (ev i).oy]) hk0
        have h2 : (ev i).w * (1 - a + c) * (M - u b) ≤ (ev i).w * 2 * (M - u b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hw) hs
        nlinarith
    · have hnx : ¬ supports (toFirst b r) (ev i).S (ev i).x := supports_toFirst_other r hb hx
      have hny : ¬ supports (toFirst b r) (ev i).S (ev i).y := supports_toFirst_other r hb (h.yb i)
      simp [val, hnx, hny, h.safe i hb hx, hx]
  · have hx : (ev i).x ≠ b := fun e => hb (e ▸ h.xin i)
    simp [val, supports_toFirst_absent r hb, hx]

/-- **Proposition 6, part 1.** -/
theorem first_place_change {ev : ι → Event C} {b L : C} (h : Rescue ev b L) {u : C → ℝ} {M : ℝ}
    (hM : ∀ c, u c ≤ M) (hd : u L ≤ u b) {r : C → ℕ} (hr : ∃ z, r z < r b) :
    E ev b * (u b - u L) - 2 * G ev b * (M - u b)
      ≤ value ev u (toFirst b r) - value ev u r := by
  have h1 : E ev b * (u b - u L) - 2 * G ev b * (M - u b)
      = ∑ i, ((if (ev i).x = b ∧ (ev i).S = univ then (ev i).w * (u b - u L) else 0)
        - (if (ev i).x = b ∧ (ev i).S ≠ univ then 2 * (ev i).w * (M - u b) else 0)) := by
    rw [sum_sub_distrib, E, G, sum_mul, mul_sum, sum_mul]
    congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> split_ifs <;> ring
  rw [h1, value, value, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => event_change h hM hd hr i

/-- **Proposition 6, part 2.** A voter who likes no candidate better than `b`, and `b` better than
`L`, has `b` first on every best ballot. -/
theorem best_puts_first {ev : ι → Event C} {b L : C} (h : Rescue ev b L) {u : C → ℝ}
    (hE : 0 < E ev b) (hM : ∀ c, u c ≤ u b) (hd : u L < u b) {r : C → ℕ}
    (hinj : Function.Injective r)
    (hbest : ∀ r', Function.Injective r' → value ev u r' ≤ value ev u r) : ∀ z, r b ≤ r z := by
  by_contra hr
  push Not at hr
  have := first_place_change h hM hd.le hr
  have := hbest (toFirst b r) (toFirst_injective b hinj)
  nlinarith [mul_pos hE (sub_pos.mpr hd)]

/-- **Proposition 6, part 3.** A voter whose best ballot does not have `b` first prefers `b` to `L`
by at most `φ / (1 + φ)` with `φ = 2 G / E`. -/
theorem not_first_prefers_little {ev : ι → Event C} {b L : C} (h : Rescue ev b L) {u : C → ℝ}
    (hE : 0 < E ev b) (h0 : ∀ c, 0 ≤ u c) (h1 : ∀ c, u c ≤ 1) {r : C → ℕ}
    (hinj : Function.Injective r)
    (hbest : ∀ r', Function.Injective r' → value ev u r' ≤ value ev u r) (hr : ∃ z, r z < r b) :
    u b - u L ≤ (2 * G ev b / E ev b) / (1 + 2 * G ev b / E ev b) := by
  have hG : 0 ≤ G ev b := sum_nonneg fun i _ => by split_ifs <;> [exact h.wpos i; exact le_rfl]
  by_cases hd : u L ≤ u b
  · have h2 := first_place_change h h1 hd hr
    have h3 := hbest (toFirst b r) (toFirst_injective b hinj)
    refine LossByMethod.one_rescue_voter hE hG ?_
    have : 2 * G ev b * (1 - u b) ≤ 2 * G ev b * (1 - (u b - u L)) :=
      mul_le_mul_of_nonneg_left (by linarith [h0 L]) (by linarith)
    linarith
  · have : 0 ≤ (2 * G ev b / E ev b) / (1 + 2 * G ev b / E ev b) := by positivity
    linarith

/-- **Proposition 6, part 4.** Voters `v` with weights `p v` of sum one, each with a best ballot.
If at most `1 / m` of them have `b` first, `L` loses at most `1 / m + (1 - 1 / m) ψ` against `b`. -/
theorem one_rescue {ev : ι → Event C} {b L : C} (h : Rescue ev b L) (hE : 0 < E ev b)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (u : V → C → ℝ)
    (h0 : ∀ v c, 0 ≤ u v c) (h1 : ∀ v c, u v c ≤ 1) (r : V → C → ℕ)
    (hinj : ∀ v, Function.Injective (r v))
    (hbest : ∀ v r', Function.Injective r' → value ev (u v) r' ≤ value ev (u v) (r v)) (m : ℝ)
    (hm : ∑ v, (if ∀ z, r v b ≤ r v z then p v else 0) ≤ 1 / m) :
    ∑ v, p v * (u v b - u v L)
      ≤ 1 / m + (1 - 1 / m) * ((2 * G ev b / E ev b) / (1 + 2 * G ev b / E ev b)) := by
  have hG : 0 ≤ G ev b := sum_nonneg fun i _ => by split_ifs <;> [exact h.wpos i; exact le_rfl]
  set ψ := (2 * G ev b / E ev b) / (1 + 2 * G ev b / E ev b) with hψ
  have hψ0 : 0 ≤ ψ := by positivity
  have hψ1 : ψ ≤ 1 := by
    rw [hψ, div_le_one (by positivity)]; linarith
  set t := ∑ v, (if ∀ z, r v b ≤ r v z then p v else 0) with ht
  have key : ∀ v, p v * (u v b - u v L)
      ≤ (if ∀ z, r v b ≤ r v z then p v else 0) + (p v - if ∀ z, r v b ≤ r v z then p v else 0) * ψ := by
    intro v
    by_cases hv : ∀ z, r v b ≤ r v z
    · simp only [ite_eq_left hv]
      nlinarith [hp v, h0 v L, h1 v b]
    · simp only [ite_eq_right hv]
      push Not at hv
      have := not_first_prefers_little h hE (h0 v) (h1 v) (hinj v) (hbest v) hv
      nlinarith [hp v]
  have hsum : ∑ v, p v * (u v b - u v L) ≤ t + (1 - t) * ψ := by
    refine (sum_le_sum fun v _ => key v).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hp1]
  exact hsum.trans (LossByMethod.one_rescue_loss hm hψ1)

/-! ### The count: the fewest first places -/

/-- The share of the voters whose ballot has `c` first. -/
noncomputable def firstShare (p : V → ℝ) (r : V → C → ℕ) (c : C) : ℝ :=
  ∑ v, if ∀ z, r v c ≤ r v z then p v else 0

/-- With strict ballots every voter has exactly one candidate first, so the shares of first places
add up to one. -/
lemma firstShare_sum (p : V → ℝ) (hp1 : ∑ v, p v = 1) (r : V → C → ℕ)
    (hinj : ∀ v, Function.Injective (r v)) (b : C) : ∑ c, firstShare p r c = 1 := by
  unfold firstShare
  rw [sum_comm, ← hp1]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨c₀, -, hc₀⟩ := exists_min_image univ (r v) ⟨b, mem_univ b⟩
  rw [Fintype.sum_eq_single c₀]
  · rw [ite_eq_left fun z => hc₀ z (mem_univ z)]
  · intro c hc
    refine ite_eq_right ?_
    intro hmin
    exact hc (hinj v (le_antisymm (hmin c₀) (hc₀ c (mem_univ c))))

/-- **The count.** If `b` has the fewest first places among the `m = |C|` candidates, at most
`1 / m` of the voters put `b` first. -/
theorem firstShare_le (p : V → ℝ) (hp1 : ∑ v, p v = 1) (r : V → C → ℕ)
    (hinj : ∀ v, Function.Injective (r v)) {b : C} (hfew : ∀ c, firstShare p r b ≤ firstShare p r c) :
    firstShare p r b ≤ 1 / (Fintype.card C : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card C := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨b⟩
  have h := sum_le_sum fun c (_ : c ∈ (univ : Finset C)) => hfew c
  rw [firstShare_sum p hp1 r hinj b, sum_const, card_univ, nsmul_eq_mul] at h
  rw [le_div_iff₀ hpos]
  linarith

/-- **Proposition 6, part 4, with the count.** If `b` has the fewest first places among the
`m = |C|` candidates, `L` loses at most `1 / m + (1 - 1 / m) ψ` against `b`. -/
theorem one_rescue_fewest {ev : ι → Event C} {b L : C} (h : Rescue ev b L) (hE : 0 < E ev b)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (u : V → C → ℝ)
    (h0 : ∀ v c, 0 ≤ u v c) (h1 : ∀ v c, u v c ≤ 1) (r : V → C → ℕ)
    (hinj : ∀ v, Function.Injective (r v))
    (hbest : ∀ v r', Function.Injective r' → value ev (u v) r' ≤ value ev (u v) (r v))
    (hfew : ∀ c, firstShare p r b ≤ firstShare p r c) :
    ∑ v, p v * (u v b - u v L)
      ≤ 1 / (Fintype.card C : ℝ) + (1 - 1 / (Fintype.card C : ℝ)) *
        ((2 * G ev b / E ev b) / (1 + 2 * G ev b / E ev b)) :=
  one_rescue h hE p hp hp1 u h0 h1 r hinj hbest _ (firstShare_le p hp1 r hinj hfew)

end OneRescue
