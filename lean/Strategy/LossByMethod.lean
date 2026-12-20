module

public import Mathlib

@[expose] public section

/-!
# What a leader can lose under plurality and instant runoff

The statements of *What Decides the Loss: Plurality and Instant Runoff*
(`notes/strategy/strategic-information/loss-by-method.md`). Voters `i` have weights `w i` with sum one and
utilities `u i x` between 0 and 1.

* `plurality_voter`, `plurality_loss` (Proposition 1): under plurality with tie weights `P`, if the
  ties of `b` with any third candidate are no likelier than those of `a`, a voter who votes for `a`
  has `(S b + P a b) * u b ≤ (S a + P a b) * u a`, with `S x` the sum of the ties of `x`; so `a` loses at
  most one less its tally times the ratio `ρ` of the two stakes.
* `plurality_trap`, `plurality_trap_other`, `plurality_trap_loss` (Proposition 2): two camps of any
  shares whose common favourite `b` gets no vote, and what the leader loses. `honest_start`: with
  a favourite of its own in every camp, the leader of the honest poll loses nearly one less the
  share of its camp.
* `irv_L`, `irv_R` (Lemma 3): under instant runoff with three candidates, where `L` is expected to
  beat `R` and `b` to beat both: who puts `L` first does not prefer `b` to `L`, if the final of `L`
  and `R` is tied often enough; who puts `R` first prefers `b` to `L` by at most `ψ = φ / (1 + φ)`.
  The table `value` of what each of the six ballots does in each tie is a definition here; it is
  derived from ballots as rankings in `RunoffThree.lean` (`value_rk`), where Lemma 3 and
  Proposition 4 are restated for best strict rankings.
* `irv_loss`, `irv_three_quarters`, `irv_half` (Proposition 4): the bound on the loss of `L`
  against `b`, its value for any ties, and one half if `φ ≤ 1`.
* `irv_four_L` (Proposition 5): with four candidates and `b` expected to be last twice, the gain
  of the ballot L, b, x, y over b, L, x, y, as a formula; that these are the events is in the script.
* `one_rescue_voter`, `one_rescue_loss` (Proposition 6): one rescue in the first round, for any
  number of candidates, as arithmetic.
-/

namespace LossByMethod

open Finset

variable {I X : Type*} [Fintype I] [Fintype X]

/-! ### Plurality -/

/-- What a vote for `y` gains. -/
def gain (P : X → X → ℝ) (u : X → ℝ) (y : X) : ℝ := ∑ z, P y z * (u y - u z)

/-- The stake of `x`: the sum of its ties. -/
def stake (P : X → X → ℝ) (x : X) : ℝ := ∑ z, P x z

theorem gain_eq (P : X → X → ℝ) (u : X → ℝ) (y : X) :
    gain P u y = stake P y * u y - ∑ z, P y z * u z := by
  simp only [gain, stake, mul_sub, sum_sub_distrib, sum_mul]

/-- A voter for `a`. -/
theorem plurality_voter [DecidableEq X] {P : X → X → ℝ} (hs : ∀ x y, P x y = P y x)
    (hd : ∀ x, P x x = 0) {a b : X} (hab : a ≠ b) (hord : ∀ z, z ≠ a → z ≠ b → P b z ≤ P a z)
    {u : X → ℝ} (h0 : ∀ x, 0 ≤ u x) (hv : gain P u b ≤ gain P u a) :
    (stake P b + P a b) * u b ≤ (stake P a + P a b) * u a := by
  rw [gain_eq, gain_eq] at hv
  have key : ∑ z, (P b z - P a z) * u z ≤ P a b * u a - P a b * u b := by
    have hle : ∀ z, (P b z - P a z) * u z
        ≤ (if z = a then P a b * u a else 0) + (if z = b then -(P a b * u b) else 0) := fun z => by
      by_cases h1 : z = a
      · subst h1; simp [hab, hd, hs b z]
      · by_cases h2 : z = b
        · subst h2; simp [h1, hd]
        · simp only [h1, h2, ite_false, add_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hord z h1 h2]) (h0 z)
    refine (sum_le_sum fun z _ => hle z).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_ite_eq' univ a, sum_ite_eq' univ b]
    simp; ring
  simp only [sub_mul, sum_sub_distrib] at key
  nlinarith

/-- **Proposition 1.** `va` marks the voters of `a`. -/
theorem plurality_loss {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {ua ub : I → ℝ}
    (a0 : ∀ i, 0 ≤ ua i) (b1 : ∀ i, ub i ≤ 1) {va : I → Bool} {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (hv : ∀ i, va i = true → ρ * ub i ≤ ua i) :
    ∑ i, w i * (ub i - ua i) ≤ 1 - (∑ i, w i * (if va i then 1 else 0)) * ρ := by
  have : ∀ i, w i * (ub i - ua i) ≤ w i - w i * (if va i then 1 else 0) * ρ := fun i => by
    have hi := hw i; have := a0 i; have := b1 i
    cases h : va i
    · simp; nlinarith
    · have := hv i h
      simp only [ite_true, mul_one]
      have h2 : ub i - ua i ≤ 1 - ρ := by nlinarith
      nlinarith
  refine (sum_le_sum fun i _ => this i).trans ?_
  rw [sum_sub_distrib, hw1, ← sum_mul]

/-- **Proposition 2.** Candidates `a = 0`, `r = 1`, `b = 2`; a voter with `(h, 0, 1)` votes for `a` and
not for `b` as soon as `h ≤ 1` exceeds the ratio of the stakes; the other camp is the mirror image. -/
theorem plurality_trap {p q s h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hs : 0 ≤ s) (h0 : 0 < h)
    (h1 : h ≤ 1)
    (hh : 2 * q + s < h * (p + 2 * q)) :
    let P : Fin 3 → Fin 3 → ℝ := ![![0, p, q], ![p, 0, s], ![q, s, 0]]
    gain P ![h, 0, 1] 2 < gain P ![h, 0, 1] 0 ∧ gain P ![h, 0, 1] 1 < gain P ![h, 0, 1] 2 := by
  intro P
  simp only [gain, P, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · nlinarith
  · nlinarith [mul_pos hp h0, mul_nonneg hq (sub_nonneg.2 h1)]

/-- **Proposition 2, the other camp.** It values r at h and b at 1, and votes for r and not for b as soon
as h exceeds the same quotient of stakes taken for r. -/
theorem plurality_trap_other {p q s h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hs : 0 ≤ s) (h0 : 0 < h)
    (h1 : h ≤ 1) (hh : 2 * s + q < h * (p + 2 * s)) :
    let P : Fin 3 → Fin 3 → ℝ := ![![0, p, q], ![p, 0, s], ![q, s, 0]]
    gain P ![0, h, 1] 2 < gain P ![0, h, 1] 1 ∧ gain P ![0, h, 1] 0 < gain P ![0, h, 1] 2 := by
  intro P
  simp only [gain, P, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · nlinarith
  · nlinarith [mul_pos hp h0]

/-- **Proposition 2, the loss.** With the camp of a of share t, the leader a loses 1 − th per voter
against b, which is 1 − h/2 for a camp of one half, and nearly that for one of nearly one half. -/
theorem plurality_trap_loss (t h : ℝ) :
    t * (1 - h) + (1 - t) * (1 - 0) = 1 - t * h ∧ 1 - t * h - (1 - h / 2) = (1 / 2 - t) * h :=
  ⟨by ring, by ring⟩

/-- **The honest start.** Camps j with shares w j, each with a candidate of its own at 1; all value b at
1 − δ and the candidates of the others at most at ε. The candidate of camp j loses at least
1 − δ − ε − w j per voter against b: with k camps of nearly equal size, nearly 1 − 1/k. -/
theorem honest_start {J : Type*} [Fintype J] [DecidableEq J] {w : J → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {δ ε : ℝ} (hε : 0 ≤ ε) {u : J → J → ℝ} (hown : ∀ i, u i i = 1)
    (hoth : ∀ i j, i ≠ j → u i j ≤ ε) (j : J) :
    1 - δ - ε - w j ≤ ∑ i, w i * ((1 - δ) - u i j) := by
  have h : ∀ i, w i * (1 - δ - ε) - (if i = j then w i else 0) ≤ w i * ((1 - δ) - u i j) := by
    intro i
    by_cases hij : i = j
    · subst hij
      rw [hown, ite_eq_left rfl]
      nlinarith [mul_nonneg (hw i) hε]
    · rw [ite_eq_right hij, sub_zero]
      exact mul_le_mul_of_nonneg_left (by linarith [hoth i j hij]) (hw i)
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [sum_sub_distrib, ← sum_mul, hw1, sum_ite_eq' univ j] at h2
  simp only [mem_univ, ite_true] at h2
  linarith

/-! ### Instant runoff

`eb`, `er` are the weights of the ties for elimination of `b` with `L` and of `b` with `R`; `fl`, `fr`
those of a tied final of `b` with `L` and with `R`; `fm` that of `L` with `R`. The winners expected are `b`
in both its finals and `L` against `R`. So a tie of `L` and `R` for elimination changes nothing. -/

/-- The six ballots. -/
inductive Ballot | LRb | LbR | RLb | RbL | bLR | bRL

open Ballot

/-- The value of a ballot. In each tie the ballot moves the outcome by one half towards the candidate
it supports; the common factor one half is left out. -/
def value (eb er fl fr fm uL uR ub : ℝ) : Ballot → ℝ
  | LRb => eb * (uL - ub) + fm * (uL - uR) + fl * (uL - ub) + fr * (uR - ub)
  | LbR => eb * (uL - ub) + fm * (uL - uR) + fl * (uL - ub) + fr * (ub - uR)
  | RLb => er * (uL - ub) + fm * (uR - uL) + fl * (uL - ub) + fr * (uR - ub)
  | RbL => er * (uL - ub) + fm * (uR - uL) + fl * (ub - uL) + fr * (uR - ub)
  | bLR => (eb + er) * (ub - uL) + fm * (uL - uR) + fl * (ub - uL) + fr * (ub - uR)
  | bRL => (eb + er) * (ub - uL) + fm * (uR - uL) + fl * (ub - uL) + fr * (ub - uR)

/-- The first place of a ballot: `0` for `L`, `1` for `R`, `2` for `b`. -/
def first : Ballot → Fin 3
  | LRb | LbR => 0
  | RLb | RbL => 1
  | bLR | bRL => 2

variable {eb er fl fr fm uL uR ub : ℝ}

/-- **Lemma 3 (a).** The condition `hm` says that the final of `L` and `R` is tied often enough. Without it
a voter may put `L` first only to keep the first place from `R`. -/
theorem irv_L (hb : 0 ≤ eb) (he : 0 < eb + er) (hl : 0 ≤ fl) (hf : 0 ≤ fr)
    (hm0 : 0 ≤ fm) (hm : er < eb + 2 * fm) {c : Ballot} (hc : first c = 0)
    (hbest : ∀ d, value eb er fl fr fm uL uR ub d ≤ value eb er fl fr fm uL uR ub c) : ub ≤ uL := by
  by_contra h
  push Not at h
  have h1 := hbest bLR
  have h2 := hbest RLb
  have p1 : 0 < (eb + er) * (ub - uL) := mul_pos he (by linarith)
  have p2 : 0 ≤ eb * (ub - uL) := mul_nonneg hb (by linarith)
  have p3 : 0 ≤ fl * (ub - uL) := mul_nonneg hl (by linarith)
  cases c <;> simp only [first, Fin.reduceEq, value] at hc h1 h2
  · rcases le_total uL uR with h3 | h3
    · have q1 : fm * (ub - uL) ≤ fm * (uR - uL) ∨ uR < ub := by
        rcases le_or_gt ub uR with h4 | h4
        · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) hm0)
        · exact Or.inr h4
      rcases q1 with q1 | q1
      · have q2 : 0 < (eb + 2 * fm - er) * (ub - uL) := mul_pos (by linarith) (by linarith)
        nlinarith
      · have : 0 ≤ fr * (ub - uR) := mul_nonneg hf (by linarith)
        nlinarith
    · have : 0 ≤ fr * (ub - uR) := mul_nonneg hf (by linarith)
      nlinarith
  · nlinarith

/-- **Lemma 3 (b).** `fr / (er + eb / 2)` is the ratio `φ`, and the bound is `φ / (1 + φ)`. -/
theorem irv_R (hr : 0 ≤ er) (he : 0 < eb + er) (hl : 0 ≤ fl) (hf : 0 ≤ fr)
    (L0 : 0 ≤ uL) (R1 : uR ≤ 1) {c : Ballot} (hc : first c = 1)
    (hbest : ∀ d, value eb er fl fr fm uL uR ub d ≤ value eb er fl fr fm uL uR ub c) :
    ub - uL ≤ fr / (er + eb / 2 + fr) := by
  have hpos : 0 < er + eb / 2 + fr := by linarith
  rw [le_div_iff₀ hpos]
  have h1 := hbest bRL
  rcases le_total ub uL with h | h
  · have : (ub - uL) * (er + eb / 2 + fr) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    linarith
  · have p1 : 0 ≤ fl * (ub - uL) := mul_nonneg hl (by linarith)
    have p2 : fr * (uR - ub) ≤ fr * (1 - (ub - uL)) := mul_le_mul_of_nonneg_left (by linarith) hf
    cases c <;> simp only [first, Fin.reduceEq, value] at hc h1 <;> nlinarith

/-- **Proposition 4.** `t x` are the shares of first places. The final has at least half of the voters
for `L` against `R`, so those who put `R` first are at most half. -/
theorem irv_loss {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {v : I → Fin 3}
    {uL ub : I → ℝ} (L0 : ∀ i, 0 ≤ uL i) (b1 : ∀ i, ub i ≤ 1) {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hL : ∀ i, v i = 0 → ub i ≤ uL i) (hR : ∀ i, v i = 1 → ub i - uL i ≤ ψ)
    {t : Fin 3 → ℝ} (ht : ∀ x, t x = ∑ i, w i * (if v i = x then 1 else 0))
    (hbL : t 2 ≤ t 0) (hbR : t 2 ≤ t 1) (hfin : t 1 ≤ 1 / 2) :
    ∑ i, w i * (ub i - uL i) ≤ max (1 / 4 + ψ / 2) (1 / 3 + ψ / 3) := by
  have hsum : t 0 + t 1 + t 2 = 1 := by
    rw [ht, ht, ht, ← sum_add_distrib, ← sum_add_distrib]
    refine Eq.trans ?_ hw1
    refine sum_congr rfl fun i _ => ?_
    have : v i = 0 ∨ v i = 1 ∨ v i = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have h1 : ∑ i, w i * (ub i - uL i) ≤ t 2 + ψ * t 1 := by
    rw [ht, ht, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := hw i
    have : v i = 0 ∨ v i = 1 ∨ v i = 2 := by omega
    rcases this with h | h | h
    · have := hL i h; simp [h]; nlinarith
    · have := hR i h; simp [h]; nlinarith
    · have := L0 i; have := b1 i; simp [h]; nlinarith
  refine h1.trans ?_
  rcases le_total (t 2) (1 / 4) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith
  · rcases le_total ψ (1 / 2) with h3 | h3
    · refine le_trans ?_ (le_max_right _ _)
      have : t 2 ≤ 1 / 3 := by linarith
      nlinarith
    · refine le_trans ?_ (le_max_left _ _)
      nlinarith

/-- For any ties the bound is at most three quarters. -/
theorem irv_three_quarters {ψ : ℝ} (h : ψ ≤ 1) : max (1 / 4 + ψ / 2) (1 / 3 + ψ / 3) ≤ (3 / 4 : ℝ) :=
  max_le (by linarith) (by linarith)

/-- If the final of `b` and `R` is no likelier to be tied than the eliminations together, with that of
`b` and `L` counted by half, then `ψ ≤ 1/2`, and the bound is one half. -/
theorem irv_half {ψ : ℝ} (h : ψ ≤ 1 / 2) : max (1 / 4 + ψ / 2) (1 / 3 + ψ / 3) ≤ (1 / 2 : ℝ) :=
  max_le (by linarith) (by linarith)

/-- **Four candidates, `b` expected to be last twice** (Proposition 5). The ballot L, b, x, y gains
over b, L, x, y exactly `(2 e_bL + e_LR + e_Ld) (u_L − u_R)`: in the ties of `L` for last place in
the first round, where `L` going out lets `R` win. The utility of `b` does not enter. -/
theorem irv_four_L {ebL eLR eLd uL uR : ℝ} (h1 : 0 < ebL) (h2 : 0 ≤ eLR) (h3 : 0 ≤ eLd)
    (h : uR < uL) : 0 < (2 * ebL + eLR + eLd) * (uL - uR) := by
  have : 0 < 2 * ebL + eLR + eLd := by linarith
  have : 0 < uL - uR := by linarith
  positivity

/-- **One rescue in the first round, any number of candidates** (Proposition 6). Moving `b` to
the first place gains at least `E d` in the first round and loses at most `2 G (1 - d)` later.
A voter who does not do so prefers `b` to `L` by at most `φ / (1 + φ)` with `φ = 2 G / E`. -/
theorem one_rescue_voter {E G d : ℝ} (hE : 0 < E) (hG : 0 ≤ G) (h : E * d ≤ 2 * G * (1 - d)) :
    d ≤ (2 * G / E) / (1 + 2 * G / E) := by
  have h1 : 0 < 1 + 2 * G / E := by positivity
  rw [le_div_iff₀ h1]
  have h2 : d * (1 + 2 * G / E) = (E * d + 2 * G * d) / E := by field_simp
  rw [h2, div_le_div_iff_of_pos_right hE]
  linarith

/-- **Proposition 6**, the loss. If a share `t` of at most `1 / m` puts `b` first and the others
prefer `b` to `L` by at most `ψ ≤ 1`, the loss is at most `1 / m + (1 - 1 / m) ψ`. -/
theorem one_rescue_loss {t ψ m : ℝ} (ht : t ≤ 1 / m) (hψ : ψ ≤ 1) :
    t + (1 - t) * ψ ≤ 1 / m + (1 - 1 / m) * ψ := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hψ)]

end LossByMethod
