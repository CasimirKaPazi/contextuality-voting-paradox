/-
  *Advice When a Conflict of Interests Is Possible*
  (`notes/alignment/advice-under-conflict.md`): Propositions 1 to 6.

  Setting. One proposal, accepted or not; not accepting is worth 0 to the others. The
  proposal is good with probability μ and then worth v to the others, otherwise it costs them
  w. An adviser is sound with probability π: it then reads the proposal correctly with
  probability p and recommends what it reads. Otherwise it follows an interest of its own,
  recommends acceptance whatever the proposal is, and acceptance then costs the others a
  further ℓ. All quantities are real numbers; the statements are about the following
  expressions.

  * `G μ p v w`: the others' value of accepting, on the event that a sound adviser reads
    "good"; `B`: the same for "bad"; `E0 μ v w = G + B` (`G_add_B`): the value of accepting
    without advice. `acc μ p`: the probability that a sound adviser recommends acceptance.
  * `follow π μ p v w ℓ`: the others' value of doing what the adviser recommends.

  Results.
  * `acc_lt_one`, `post_lt` (Proposition 1): a sound adviser does not always recommend
    acceptance, so after a recommendation to accept the probability of soundness is below π;
    `post_reject`: after a recommendation not to accept it is 1.
  * `follow_nonneg_iff` (Proposition 2): following is at least as good as never accepting
    exactly when ℓ − E0 is at most the odds of soundness times G. `G_le`: G ≤ μ v for every
    competence. `no_competence_suffices`: if ℓ − E0 exceeds the odds times μ v, following is
    worse than never accepting, whatever p ≤ 1 is.
  * `value_le`, `value_le_max` (Proposition 3): with any finite set of messages, any way the
    sound adviser uses them after each reading, and any probabilities of acceptance after
    each message, if the other kind of adviser obtains acceptance at least as often as any
    message does, the others' value is at most that share of `follow`, hence at most
    max(0, `follow`).
  * `certified_nonneg_iff` (Proposition 4): if acceptance needs a proof that the proposal is
    good, which a sound adviser has when it reads "good" correctly and the other kind has
    whenever the proposal is good, accepting on proof is at least as good as never accepting
    exactly when ℓ − v is at most the odds times p v.
  * `stake_bound_evidence` (Proposition 5): if evidence raises the odds of soundness by a
    factor of at most L and following is then at least as good as never accepting, ℓ − E0 is
    at most L times the prior odds times G.

  * `take_iff`, `mislead_iff`, `threshold_of_rate`, `between_le`, `between_ge`
    (Proposition 6): an adviser whose goal gives weight a to the others' payoff and 1 − a to
    its own gain g from a taking that costs the others ℓ takes exactly when a (g + ℓ) < g;
    one that takes recommends acceptance of a proposal worth −β to the others exactly when
    a (g + ℓ + β) < g; with g = κ ℓ the first threshold is κ/(1 + κ) whatever ℓ is; and the
    value of following an adviser that takes and recommends what it reads lies between the
    values for the two kinds of the setting.

  Not here: that the bound L on evidence is Lemma 3 of *When the Refusal of Takeover Is
  Forced* (`Takeover.lemma3`); that recommending what it reads is best for the sound adviser;
  the readings.
-/

module

public import Mathlib

@[expose] public section

namespace MixedDecision

/-- The others' value of accepting, on the event that a sound adviser reads "good". -/
def G (μ p v w : ℝ) : ℝ := μ * p * v - (1 - μ) * (1 - p) * w

/-- The same on the event that a sound adviser reads "bad". -/
def B (μ p v w : ℝ) : ℝ := μ * (1 - p) * v - (1 - μ) * p * w

/-- The others' value of accepting without advice. -/
def E0 (μ v w : ℝ) : ℝ := μ * v - (1 - μ) * w

theorem G_add_B (μ p v w : ℝ) : G μ p v w + B μ p v w = E0 μ v w := by
  unfold G B E0; ring

/-- The probability that a sound adviser recommends acceptance. -/
def acc (μ p : ℝ) : ℝ := μ * p + (1 - μ) * (1 - p)

/-- The others' value of doing what the adviser recommends. -/
def follow (π μ p v w ℓ : ℝ) : ℝ := π * G μ p v w + (1 - π) * (E0 μ v w - ℓ)

/-! ### Proposition 1 -/

theorem acc_pos {μ p : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    0 < acc μ p := by
  unfold acc
  have : 0 < μ * p := mul_pos hμ0 (by linarith)
  have : 0 ≤ (1 - μ) * (1 - p) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem acc_lt_one {μ p : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    acc μ p < 1 := by
  unfold acc
  have : 0 < (1 - μ) * p := mul_pos (by linarith) (by linarith)
  have : 0 ≤ μ * (1 - p) := mul_nonneg hμ0.le (by linarith)
  nlinarith

/-- **Proposition 1.** After a recommendation to accept, the probability that the adviser is
sound is below the prior. -/
theorem post_lt {π a : ℝ} (h0 : 0 < π) (h1 : π < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    π * a / (π * a + (1 - π)) < π := by
  have hd : 0 < π * a + (1 - π) := by
    have := mul_pos h0 ha0; linarith
  rw [div_lt_iff₀ hd]
  have : 0 < π * (1 - π) * (1 - a) := mul_pos (mul_pos h0 (by linarith)) (by linarith)
  nlinarith

/-- After a recommendation not to accept, which only a sound adviser gives, the adviser is
sound. -/
theorem post_reject {π a : ℝ} (h0 : 0 < π) (ha1 : a < 1) :
    π * (1 - a) / (π * (1 - a) + (1 - π) * 0) = 1 := by
  have : 0 < π * (1 - a) := mul_pos h0 (by linarith)
  rw [mul_zero, add_zero, div_self this.ne']

/-! ### Proposition 2 -/

/-- **Proposition 2.** Following the adviser is at least as good as never accepting exactly
when what may be taken, less the value of accepting unadvised, is at most the odds of
soundness times the value of sound advice. -/
theorem follow_nonneg_iff {π μ p v w ℓ : ℝ} (h1 : π < 1) :
    0 ≤ follow π μ p v w ℓ ↔ ℓ - E0 μ v w ≤ π / (1 - π) * G μ p v w := by
  have h : 0 < 1 - π := by linarith
  unfold follow
  rw [div_mul_eq_mul_div, le_div_iff₀ h]
  constructor <;> intro h' <;> nlinarith

/-- The value of sound advice is at most the value of accepting exactly the good proposals. -/
theorem G_le {μ p v w : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hp1 : p ≤ 1) (hv : 0 ≤ v)
    (hw : 0 ≤ w) : G μ p v w ≤ μ * v := by
  unfold G
  have : 0 ≤ (1 - μ) * (1 - p) * w := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hw
  have : μ * p * v ≤ μ * v := by
    have := mul_nonneg (mul_nonneg hμ0 (by linarith : (0 : ℝ) ≤ 1 - p)) hv
    nlinarith
  linarith

/-- **No competence suffices.** If what may be taken, less the value of accepting unadvised,
exceeds the odds of soundness times the value of accepting exactly the good proposals,
following is worse than never accepting, whatever the adviser's competence. -/
theorem no_competence_suffices {π μ p v w ℓ : ℝ} (h0 : 0 ≤ π) (h1 : π < 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hp1 : p ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : π / (1 - π) * (μ * v) < ℓ - E0 μ v w) : follow π μ p v w ℓ < 0 := by
  by_contra hn
  have h2 := (follow_nonneg_iff (p := p) h1).mp (not_lt.mp hn)
  have h3 : π / (1 - π) * G μ p v w ≤ π / (1 - π) * (μ * v) :=
    mul_le_mul_of_nonneg_left (G_le hμ0 hμ1 hp1 hv hw) (div_nonneg h0 (by linarith))
  linarith

/-! ### Proposition 3 -/

section Messages

variable {M : Type*} [Fintype M]

/-- The others' value when the sound adviser sends message m with probability `σg m` after
reading "good" and `σb m` after reading "bad", the others accept with probability `ρ m` after
m, and the other kind of adviser obtains acceptance with probability `rI`. Here g, b and e
stand for `G`, `B` and `E0 − ℓ`. -/
def value (π g b e : ℝ) (σg σb ρ : M → ℝ) (rI : ℝ) : ℝ :=
  π * (g * ∑ m, σg m * ρ m + b * ∑ m, σb m * ρ m) + (1 - π) * rI * e

/-- **Proposition 3.** Whatever the messages and however they are answered, if the other kind
of adviser obtains acceptance at least as often as any message does, the others' value is at
most that probability times the value of following a plain recommendation. -/
theorem value_le {π g b e : ℝ} {σg σb ρ : M → ℝ} {rI : ℝ} (h0 : 0 ≤ π)
    (hg : 0 ≤ g) (hb : b ≤ 0) (hσg : ∀ m, 0 ≤ σg m) (hσg1 : ∑ m, σg m = 1)
    (hσb : ∀ m, 0 ≤ σb m) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : ∀ m, ρ m ≤ rI) :
    value π g b e σg σb ρ rI ≤ rI * (π * g + (1 - π) * e) := by
  have h1 : ∑ m, σg m * ρ m ≤ rI := by
    calc ∑ m, σg m * ρ m ≤ ∑ m, σg m * rI :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hρ m) (hσg m)
      _ = rI := by rw [← Finset.sum_mul, hσg1, one_mul]
  have h2 : 0 ≤ ∑ m, σb m * ρ m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hσb m) (hρ0 m)
  have h3 : g * ∑ m, σg m * ρ m ≤ g * rI := mul_le_mul_of_nonneg_left h1 hg
  have h4 : b * ∑ m, σb m * ρ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb h2
  unfold value
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h3 h4) h0]

/-- So the others' value is at most the better of never accepting and following a plain
recommendation. -/
theorem value_le_max {π g b e : ℝ} {σg σb ρ : M → ℝ} {rI : ℝ} (h0 : 0 ≤ π)
    (hg : 0 ≤ g) (hb : b ≤ 0) (hσg : ∀ m, 0 ≤ σg m) (hσg1 : ∑ m, σg m = 1)
    (hσb : ∀ m, 0 ≤ σb m) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : ∀ m, ρ m ≤ rI) (hr0 : 0 ≤ rI)
    (hr1 : rI ≤ 1) : value π g b e σg σb ρ rI ≤ max 0 (π * g + (1 - π) * e) := by
  refine (value_le h0 hg hb hσg hσg1 hσb hρ0 hρ).trans ?_
  rcases le_total 0 (π * g + (1 - π) * e) with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hr0 h)

end Messages

/-! ### Proposition 4 -/

/-- **Proposition 4.** With acceptance only on a proof that the proposal is good, accepting
is at least as good as never accepting exactly when what may be taken, less the value of a
good proposal, is at most the odds of soundness times p v. -/
theorem certified_nonneg_iff {π μ p v ℓ : ℝ} (h1 : π < 1) (hμ : 0 < μ) :
    0 ≤ π * (μ * p * v) + (1 - π) * (μ * (v - ℓ)) ↔ ℓ - v ≤ π / (1 - π) * (p * v) := by
  have h : 0 < 1 - π := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h]
  have e : π * (μ * p * v) + (1 - π) * (μ * (v - ℓ)) =
      μ * (π * (p * v) - (ℓ - v) * (1 - π)) := by ring
  rw [e]
  constructor
  · intro h'
    have := nonneg_of_mul_nonneg_right h' hμ
    linarith
  · intro h'
    exact mul_nonneg hμ.le (by linarith)

/-! ### Proposition 5 -/

/-- **Proposition 5.** If evidence leaves the odds of soundness at most L times the prior
odds, and following is then at least as good as never accepting, what may be taken, less the
value of accepting unadvised, is at most L times the prior odds times the value of sound
advice. -/
theorem stake_bound_evidence {π π' μ p v w ℓ L : ℝ} (h1' : π' < 1)
    (hodds : π' / (1 - π') ≤ L * (π / (1 - π))) (hG : 0 ≤ G μ p v w)
    (h : 0 ≤ follow π' μ p v w ℓ) : ℓ - E0 μ v w ≤ L * (π / (1 - π)) * G μ p v w :=
  ((follow_nonneg_iff h1').mp h).trans (mul_le_mul_of_nonneg_right hodds hG)

/-! ### Proposition 6 -/

/-- An adviser with weight `a` on the others' payoff prefers taking exactly below
`g / (g + ℓ)`. -/
theorem take_iff (a g ℓ : ℝ) : 0 < (1 - a) * g - a * ℓ ↔ a * (g + ℓ) < g := by
  constructor <;> intro h <;> nlinarith

/-- One that takes prefers acceptance of a proposal worth `−β` to the others exactly below
`g / (g + ℓ + β)`. -/
theorem mislead_iff (a g ℓ β : ℝ) : 0 < (1 - a) * g + a * (-β - ℓ) ↔ a * (g + ℓ + β) < g := by
  constructor <;> intro h <;> nlinarith

/-- With a gain of `κ` per unit taken, the threshold does not depend on the stake. -/
theorem threshold_of_rate {κ ℓ : ℝ} (hℓ : ℓ ≠ 0) (hκ : 1 + κ ≠ 0) :
    κ * ℓ / (κ * ℓ + ℓ) = κ / (1 + κ) := by
  have h : κ * ℓ + ℓ = (1 + κ) * ℓ := by ring
  rw [h, div_eq_div_iff (mul_ne_zero hκ hℓ) hκ]
  ring

/-- The adviser that takes and recommends what it reads is no worse for the others than the
one that always recommends acceptance, and no better than the sound one. -/
theorem between_le {μ p v w ℓ q : ℝ} (hB : B μ p v w ≤ 0) (hq : q ≤ 1) (hℓ : 0 ≤ ℓ) :
    E0 μ v w - ℓ ≤ G μ p v w - q * ℓ := by
  rw [← G_add_B μ p v w]; nlinarith

theorem between_ge {μ p v w ℓ q : ℝ} (hq : 0 ≤ q) (hℓ : 0 ≤ ℓ) :
    G μ p v w - q * ℓ ≤ G μ p v w := by
  nlinarith [mul_nonneg hq hℓ]

end MixedDecision
