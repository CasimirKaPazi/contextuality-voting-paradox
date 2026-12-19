module

public import Mathlib

@[expose] public section

/-!
# Ties of three or more in approval voting

The statements of *Ties of Three* (`notes/strategy/strategic-information/ties-of-three.md`).

* `join_tie`: a voter whose approved candidates `S` are all tied on top and who approves `x`, tied
  with them, as well, gains `(u x - mean of S) / (|S| + 1)`.
* `leader_weight_half`, `leader_weight_lt`: in Proposition 1 the leader's weight in the cut for a
  third candidate is at least one half, and less than one.
* `loss_mean` (Proposition 3): if nobody approves both of the two first, and whoever does not approve
  `b` values it at most at a mean of the candidates ahead in which the leader `a` has the weight `κ`,
  the leader loses at most `1 - κ/2` against `b`.
* `cycle_low`, `cycle_high`, `cycle_rests` (Proposition 4): a majority cycle of three camps under the
  rule of the mean: the polls at rest; at least one if no middle candidate reaches the cut, none if
  all do. Here the tallies of each poll are written down (`RestA`, `RestB`, `RestC`).
* `no_rest` (Proposition 5): an electorate with a Condorcet winner in which no poll is at rest.

The replies of voters, with the tallies derived from them (section "Replies of voters"): a voter
is given by her utilities `u : Fin 3 → ℝ` and a weight; `Approves` is the rule of the mean (the
better of the two first, and the last if it is above the mean of the two others), `tally` the
weight of the voters who approve a candidate, and `Rests` that the replies keep the order of the
poll. For a cycle of three camps of any weights, with any shares of each camp liking its middle
candidate better than the mean:

* `cycle_tallies`: the nine tallies, from the replies;
* `cycle_rest_iff`: the polls (a, b, c), (b, c, a), (c, a, b) rest exactly when `RestA`, `RestB`,
  `RestC` hold, so that these definitions are the replies' tallies;
* `cycle_rest_only`: in a majority cycle no other order rests;
* `cycle_rest_two`: not all three rest; this needs only weights that are not negative, not the
  condition on the middle candidates under which the note states it;
* `cycle_rest_some`: Proposition 4 (1), some poll rests if no voter likes her middle candidate
  better than the mean, unless the camps are equal.
-/

namespace TiesOfThree

open Finset

/-- The gain from joining a tie. -/
theorem join_tie {X : Type*} [DecidableEq X] (u : X → ℝ) {S : Finset X} {x : X} (hS : S.Nonempty)
    (hx : x ∉ S) :
    (∑ y ∈ insert x S, u y) / (insert x S).card - (∑ y ∈ S, u y) / S.card
      = (u x - (∑ y ∈ S, u y) / S.card) / (S.card + 1) := by
  have h : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [sum_insert hx, card_insert_of_notMem hx]
  push_cast
  field_simp
  ring

/-- The weight of the leader before normalisation, `r` and `s` the rates of the leader and of the
second; the weight of the second is `weight s r`. -/
noncomputable def weight (r s : ℝ) : ℝ := 1 / 6 + r * s / 3 + s * (1 + r * s) / (2 * (1 - s))

theorem weight_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) : 0 < weight r s := by
  have : 0 < 1 - s := by linarith
  unfold weight
  positivity

/-- The leader, who has the smaller rate, has at least the weight of the second. -/
theorem leader_weight_half {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs1 : s < 1) :
    weight s r ≤ weight r s := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < 1 - r := by linarith
  have hs : 0 < s := by linarith
  have h3 : r * (1 + s * r) / (2 * (1 - r)) ≤ s * (1 + r * s) / (2 * (1 - s)) := by
    rw [mul_comm s r]
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hrs (by positivity))
      (by positivity) (by linarith)
  unfold weight
  rw [mul_comm s r] at *
  linarith

theorem leader_weight_lt {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1) :
    weight r s / (weight r s + weight s r) < 1 := by
  have := weight_pos hr hs hs1
  have := weight_pos hs hr hr1
  rw [div_lt_one (by linarith)]
  linarith

/-- One or zero. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- **Proposition 3.** -/
theorem loss_mean {I X : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {u : I → X → ℝ} (h0 : ∀ i x, 0 ≤ u i x) (h1 : ∀ i x, u i x ≤ 1) {app : I → X → Bool}
    {a r b : X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hone : ∀ i, ¬(app i a = true ∧ app i r = true))
    (hcut : ∀ i, app i b = false → u i b ≤ κ * u i a + (1 - κ))
    (ha : ∑ i, w i * ind (app i b) ≤ ∑ i, w i * ind (app i a))
    (hr : ∑ i, w i * ind (app i b) ≤ ∑ i, w i * ind (app i r)) :
    ∑ i, w i * (u i b - u i a) ≤ 1 - κ / 2 := by
  have key : ∀ i, w i * (u i b - u i a)
      ≤ w i * (1 - κ / 2) - κ / 2 * (w i * ind (app i a) + w i * ind (app i r)
          - 2 * (w i * ind (app i b))) := fun i => by
    have e : w i * (1 - κ / 2) - κ / 2 * (w i * ind (app i a) + w i * ind (app i r)
          - 2 * (w i * ind (app i b)))
        = w i * (1 - κ / 2 - κ / 2 * (ind (app i a) + ind (app i r) - 2 * ind (app i b))) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have a0 := h0 i a; have a1 := h1 i a; have b1 := h1 i b
    have hc := hcut i
    have ho := hone i
    cases hA : app i a <;> cases hR : app i r <;> cases hB : app i b <;>
      simp only [hA, hR, hB, ind, ite_true, Bool.false_eq_true, ite_false, true_implies, and_self,
        not_true_eq_false, reduceCtorEq, false_implies] at * <;> nlinarith
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [sum_sub_distrib, ← sum_mul, hw1, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  nlinarith

/-! ### A cycle of three camps

The camps `abc`, `bca`, `cab` have the weights `α`, `β`, `γ`; `p`, `q`, `s` are the shares of each
camp whose middle candidate (`b`, `c`, `a`) is better for them than the mean of the other two. The
poll with leader `x`, second `y` and third `z` gives `x` the voters who prefer it to `y`, `y` the
others, and `z` its own camp and the share of the camp in which it is in the middle. -/

/-- The poll (a, b, c) is at rest. -/
def RestA (α β γ q : ℝ) : Prop := β < α + γ ∧ γ + q * β < β
/-- The poll (b, c, a) is at rest. -/
def RestB (α β γ s : ℝ) : Prop := γ < α + β ∧ α + s * γ < γ
/-- The poll (c, a, b) is at rest. -/
def RestC (α β γ p : ℝ) : Prop := α < β + γ ∧ β + p * α < α

/-- **Proposition 4.** With a majority cycle, a poll rests exactly when the camp of the third is
smaller than the part of the second's camp that does not approve it. -/
theorem cycle_rests {α β γ q : ℝ} (hβ : β < α + γ) : RestA α β γ q ↔ γ < β * (1 - q) := by
  unfold RestA
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨hβ, by linarith⟩

/-- If no middle candidate reaches the cut, some poll is at rest, unless the camps are equal. -/
theorem cycle_low {α β γ : ℝ} (h1 : β < α + γ) (h2 : γ < α + β) (h3 : α < β + γ)
    (hne : ¬(α = β ∧ β = γ)) : RestA α β γ 0 ∨ RestB α β γ 0 ∨ RestC α β γ 0 := by
  unfold RestA RestB RestC
  by_contra h
  simp only [zero_mul, add_zero, h1, h2, h3, true_and, not_or, not_lt] at h
  obtain ⟨x, y, z⟩ := h
  exact hne ⟨by linarith, by linarith⟩

/-- If every middle candidate reaches the cut, no poll is at rest. -/
theorem cycle_high {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ¬RestA α β γ 1 ∧ ¬RestB α β γ 1 ∧ ¬RestC α β γ 1 := by
  unfold RestA RestB RestC
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨-, h⟩ <;> linarith

/-! ### A Condorcet winner and no poll at rest -/

/-- Four camps of weights 3, 3, 2, 2; utilities in tenths for the candidates `c = 0`, `z = 1`,
`r = 2`. -/
def wt : Fin 4 → ℕ := ![3, 3, 2, 2]
/-- The utilities. -/
def ut : Fin 4 → Fin 3 → ℕ := ![![10, 9, 0], ![10, 0, 9], ![0, 10, 6], ![0, 6, 10]]

/-- Votes for `x` against `y`. -/
def versus (x y : Fin 3) : ℕ := ∑ i, if ut i y < ut i x then wt i else 0
/-- Votes for a third candidate `z` behind `x` and `y`. -/
def third (x y z : Fin 3) : ℕ := ∑ i, if ut i x + ut i y < 2 * ut i z then wt i else 0

/-- **Proposition 5.** `c` beats both others, and no order of the three candidates is reproduced by
the replies to it. -/
theorem no_rest : (∀ y, y ≠ 0 → versus y 0 < versus 0 y) ∧
    ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      ¬(versus y x < versus x y ∧ third x y z < versus y x) := by
  decide

/-! ### Replies of voters under the rule of the mean

A voter is given by her utilities `u : Fin 3 → ℝ`. In a poll with `z` last she approves the better
of the two first, and `z` if she likes it better than the mean of the two others (`Approves`). The
tally of `x` is the weight of the voters who approve it (`tally`), and a poll with leader `x`, second
`y` and last `z` rests when the replies keep this order (`Rests`). -/

/-- The candidate other than `x` and `z`, for `x ≠ z`. -/
def oth (x z : Fin 3) : Fin 3 := ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]] x z
/-- The two candidates other than `z`. -/
def o1 (z : Fin 3) : Fin 3 := ![1, 0, 0] z
/-- The two candidates other than `z`. -/
def o2 (z : Fin 3) : Fin 3 := ![2, 2, 1] z

/-- `z` is first for the voter. -/
def Top (u : Fin 3 → ℝ) (z : Fin 3) : Prop := u (o1 z) < u z ∧ u (o2 z) < u z
/-- `z` is last for the voter. -/
def Bot (u : Fin 3 → ℝ) (z : Fin 3) : Prop := u z < u (o1 z) ∧ u z < u (o2 z)
/-- `z` is in the middle for the voter. -/
def Mid (u : Fin 3 → ℝ) (z : Fin 3) : Prop := ¬Top u z ∧ ¬Bot u z
/-- The voter likes `z` better than the mean of the two others. -/
def Above (u : Fin 3 → ℝ) (z : Fin 3) : Prop := u (o1 z) + u (o2 z) < 2 * u z

/-- The rule of the mean: with `z` last, `x` is approved. -/
def Approves (u : Fin 3 → ℝ) (z x : Fin 3) : Prop :=
  if x = z then Above u z else u (oth x z) < u x

section Replies

open Classical

variable {V : Type*} [Fintype V]

/-- The weight of the voters for whom `P` holds. -/
noncomputable def share (p : V → ℝ) (u : V → Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) : ℝ :=
  ∑ v, if P (u v) then p v else 0

/-- The tally of `x` in the replies to a poll with `z` last. -/
noncomputable def tally (p : V → ℝ) (u : V → Fin 3 → ℝ) (z x : Fin 3) : ℝ :=
  share p u (fun w => Approves w z x)

/-- The poll with leader `x`, second `y` and last `z` rests: the replies keep the order. -/
def Rests (p : V → ℝ) (u : V → Fin 3 → ℝ) (x y z : Fin 3) : Prop :=
  tally p u z y < tally p u z x ∧ tally p u z z < tally p u z y

lemma share_add (p : V → ℝ) (u : V → Fin 3 → ℝ) {P Q R : (Fin 3 → ℝ) → Prop}
    (h : ∀ v, (if P (u v) then p v else 0) = (if Q (u v) then p v else 0) +
      (if R (u v) then p v else 0)) : share p u P = share p u Q + share p u R := by
  classical
  unfold share
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => by convert h v

lemma share_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (u : V → Fin 3 → ℝ)
    (P : (Fin 3 → ℝ) → Prop) : 0 ≤ share p u P := by
  classical
  exact sum_nonneg fun v _ => by split_ifs <;> simp [hp v]

/-! ### The replies in a cycle of three camps -/

/-- The camps of the cycle: a > b > c, b > c > a, c > a > b. -/
def ABC (u : Fin 3 → ℝ) : Prop := u 1 < u 0 ∧ u 2 < u 1
def BCA (u : Fin 3 → ℝ) : Prop := u 2 < u 1 ∧ u 0 < u 2
def CAB (u : Fin 3 → ℝ) : Prop := u 0 < u 2 ∧ u 1 < u 0

variable (p : V → ℝ) (u : V → Fin 3 → ℝ)

/-- The weight of the camp a > b > c. -/
noncomputable def wA : ℝ := share p u ABC
/-- The weight of the camp b > c > a. -/
noncomputable def wB : ℝ := share p u BCA
/-- The weight of the camp c > a > b. -/
noncomputable def wC : ℝ := share p u CAB
/-- The voters of the camp a > b > c who like their middle candidate `b` better than the mean. -/
noncomputable def mA : ℝ := share p u fun w => ABC w ∧ Above w 1
/-- The voters of the camp b > c > a who like their middle candidate `c` better than the mean. -/
noncomputable def mB : ℝ := share p u fun w => BCA w ∧ Above w 2
/-- The voters of the camp c > a > b who like their middle candidate `a` better than the mean. -/
noncomputable def mC : ℝ := share p u fun w => CAB w ∧ Above w 0

/-- A sum of three shares. -/
lemma share_add3 {P Q R S : (Fin 3 → ℝ) → Prop}
    (h : ∀ v, (if P (u v) then p v else 0) = (if Q (u v) then p v else 0) +
      ((if R (u v) then p v else 0) + (if S (u v) then p v else 0))) :
    share p u P = share p u Q + (share p u R + share p u S) := by
  unfold share
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => h v

/-- The tallies of the replies in a cycle of three camps: each candidate among the two first gets
the camps that prefer it to the other, the last its own camp and the part of the camp in which it
is in the middle that likes it better than the mean. -/
theorem cycle_tallies (hc : ∀ v, ABC (u v) ∨ BCA (u v) ∨ CAB (u v)) :
    tally p u 2 0 = wA p u + (0 + wC p u) ∧ tally p u 2 1 = 0 + (wB p u + 0) ∧
    tally p u 2 2 = 0 + (mB p u + wC p u) ∧
    tally p u 0 1 = wA p u + (wB p u + 0) ∧ tally p u 0 2 = 0 + (0 + wC p u) ∧
    tally p u 0 0 = wA p u + (0 + mC p u) ∧
    tally p u 1 0 = wA p u + (0 + 0) ∧ tally p u 1 2 = 0 + (wB p u + wC p u) ∧
    tally p u 1 1 = mA p u + (wB p u + 0) := by
  have z : share p u (fun _ => False) = 0 := by simp [share]
  rw [← z]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine share_add3 p u fun v => ?_
    rcases hc v with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have h3 := h2.trans h1 <;>
      simp only [Approves, Above, oth, o1, o2, ABC, BCA, CAB, h1, h2, h3, lt_asymm h1,
        lt_asymm h2, lt_asymm h3, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, reduceIte, and_true, and_false, true_and, false_and, zero_add,
        add_zero, Fin.reduceEq] <;>
      split_ifs <;> first | rfl | (exfalso; linarith)

/-- **Proposition 4, from the replies.** In a cycle of three camps of weights `α`, `β`, `γ`, in which
the shares `p`, `q`, `s` of the camps `abc`, `bca`, `cab` like their middle candidate better than
the mean, the poll (a, b, c) rests exactly when `RestA` holds, (b, c, a) when `RestB` holds, and
(c, a, b) when `RestC` holds. -/
theorem cycle_rest_iff (hc : ∀ v, ABC (u v) ∨ BCA (u v) ∨ CAB (u v)) {q s r : ℝ}
    (hq : mB p u = q * wB p u) (hs : mC p u = s * wC p u) (hr : mA p u = r * wA p u) :
    (Rests p u 0 1 2 ↔ RestA (wA p u) (wB p u) (wC p u) q) ∧
    (Rests p u 1 2 0 ↔ RestB (wA p u) (wB p u) (wC p u) s) ∧
    (Rests p u 2 0 1 ↔ RestC (wA p u) (wB p u) (wC p u) r) := by
  obtain ⟨t20, t21, t22, t01, t02, t00, t10, t12, t11⟩ := cycle_tallies p u hc
  simp only [Rests, RestA, RestB, RestC, t20, t21, t22, t01, t02, t00, t10, t12, t11, hq, hs, hr]
  refine ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩,
    ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩,
    ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩⟩

/-- **Proposition 4, no other order rests.** In a majority cycle (a beats b, b beats c, c beats
a), a poll that rests is (a, b, c), (b, c, a) or (c, a, b). -/
theorem cycle_rest_only (hc : ∀ v, ABC (u v) ∨ BCA (u v) ∨ CAB (u v))
    (h1 : wB p u < wA p u + wC p u) (h2 : wC p u < wA p u + wB p u)
    (h3 : wA p u < wB p u + wC p u) {x y z : Fin 3} (h : Rests p u x y z) :
    (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) := by
  obtain ⟨t20, t21, t22, t01, t02, t00, t10, t12, t11⟩ := cycle_tallies p u hc
  obtain ⟨e1, e2⟩ := h
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [t20, t21, t22, t01, t02, t00, t10, t12, t11, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] at e1 e2 ⊢ <;>
    first | decide | (exfalso; linarith)

/-- **Proposition 4, at most two rest.** With nonnegative weights, not all three polls rest. -/
theorem cycle_rest_two (hp : ∀ v, 0 ≤ p v) (hc : ∀ v, ABC (u v) ∨ BCA (u v) ∨ CAB (u v)) :
    ¬(Rests p u 0 1 2 ∧ Rests p u 1 2 0 ∧ Rests p u 2 0 1) := by
  obtain ⟨t20, t21, t22, t01, t02, t00, t10, t12, t11⟩ := cycle_tallies p u hc
  rintro ⟨⟨-, a⟩, ⟨-, b⟩, ⟨-, c⟩⟩
  simp only [t21, t22, t02, t00, t10, t11] at a b c
  have : 0 ≤ mA p u := share_nonneg hp u _
  have : 0 ≤ mB p u := share_nonneg hp u _
  have : 0 ≤ mC p u := share_nonneg hp u _
  linarith

/-- **Proposition 4 (1), from the replies.** If no voter likes her middle candidate better than
the mean, some poll rests, unless the camps are equal. -/
theorem cycle_rest_some (hc : ∀ v, ABC (u v) ∨ BCA (u v) ∨ CAB (u v))
    (hmid : ∀ v z, Mid (u v) z → ¬Above (u v) z)
    (h1 : wB p u < wA p u + wC p u) (h2 : wC p u < wA p u + wB p u)
    (h3 : wA p u < wB p u + wC p u) (hne : ¬(wA p u = wB p u ∧ wB p u = wC p u)) :
    Rests p u 0 1 2 ∨ Rests p u 1 2 0 ∨ Rests p u 2 0 1 := by
  have h0 : ∀ (P : (Fin 3 → ℝ) → Prop) (z : Fin 3), (∀ w, P w → Mid w z) →
      share p u (fun w => P w ∧ Above w z) = 0 := by
    intro P z hP
    refine sum_eq_zero fun v _ => ite_eq_right fun h => hmid v z (hP _ h.1) h.2
  have mid : ∀ (w : Fin 3 → ℝ) (z : Fin 3), (∃ a b, a ≠ z ∧ b ≠ z ∧ w a < w z ∧ w z < w b) →
      Mid w z := by
    rintro w z ⟨a, b, ha, hb, h1, h2⟩
    refine ⟨fun ⟨t1, t2⟩ => ?_, fun ⟨t1, t2⟩ => ?_⟩ <;> fin_cases z <;> fin_cases b <;>
      fin_cases a <;> simp [o1, o2] at * <;> linarith
  have qB : mB p u = 0 * wB p u := by
    rw [zero_mul]; exact h0 _ 2 fun w h => mid w 2 ⟨0, 1, by decide, by decide, h.2, h.1⟩
  have sC : mC p u = 0 * wC p u := by
    rw [zero_mul]; exact h0 _ 0 fun w h => mid w 0 ⟨1, 2, by decide, by decide, h.2, h.1⟩
  have rA : mA p u = 0 * wA p u := by
    rw [zero_mul]; exact h0 _ 1 fun w h => mid w 1 ⟨2, 0, by decide, by decide, h.2, h.1⟩
  obtain ⟨eA, eB, eC⟩ := cycle_rest_iff p u hc qB sC rA
  rw [eA, eB, eC]
  exact cycle_low h1 h2 h3 hne

end Replies

end TiesOfThree
