module

public import Mathlib

@[expose] public section

/-!
# The prisoner's dilemma as a vote

*When the Refusal of Takeover Is Forced* (`notes/alignment/refusing-takeover.md`, Section 5),
Proposition 8. Two sides, a larger with share `p` of the voters and a smaller with `1 − p`, each
acting as one, cooperate or defect. The four outcomes (`Out`) are mutual cooperation `cc`, the
larger side defecting on the smaller `dc`, the smaller defecting on the larger `cd`, and mutual
defection `dd`. With the payoffs T > R > P > S and 2R > T + S of the dilemma, the larger side
values them `uL` and the smaller `uS`. A lottery is a weight on each outcome (`Lot`), valued by
expectation (`valL`, `valS`). The random ballot draws each side's favourite with its share
(`rb`).

* `majority_dc`: **(1)** every outcome other than `dc` is worse for the larger side, a majority,
  and `dc` gives the smaller side S, its worst.
* `rb_smaller`, `rb_improvable`: **(2)** under the random ballot the smaller side receives
  pS + (1 − p)T, more than S; and moving weight δ from each side's defection to mutual
  cooperation improves the random ballot for both sides by δ(2R − T − S).
* `cc_acceptable`: **(3)** mutual cooperation for certain is at least as good for both sides as
  the random ballot exactly when p ≤ (R − S)/(T − S), and for sides of equal size exactly when
  2R ≥ T + S.
* `mix_improves`, `dd_improvable`: **(4)** for every share of the larger side below one, a
  mixture of mutual cooperation and the larger side's defection is strictly better for both than
  the random ballot; and a lottery with weight on mutual defection is improved for both by moving
  that weight to mutual cooperation, so no lottery that cannot be improved has any.

The note's proof goes through the plane of the two sides' payoffs; the exchange of weights here
makes the improvement explicit, and with δ = 1 − p it is the mixture of item 4.
-/

namespace DilemmaVote

/-- The four outcomes. -/
inductive Out | cc | dc | cd | dd
  deriving DecidableEq

open Out

/-- The payoffs of the dilemma: T > R > P > S and 2R > T + S. -/
structure Pay where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ
  hTR : R < T
  hRP : P < R
  hPS : S < P
  h2 : T + S < 2 * R

variable (π : Pay)

/-- The larger side's payoffs. -/
def uL : Out → ℝ
  | cc => π.R | dc => π.T | cd => π.S | dd => π.P

/-- The smaller side's payoffs. -/
def uS : Out → ℝ
  | cc => π.R | dc => π.S | cd => π.T | dd => π.P

/-- A lottery over the four outcomes. -/
def Lot (q : Out → ℝ) : Prop :=
  0 ≤ q cc ∧ 0 ≤ q dc ∧ 0 ≤ q cd ∧ 0 ≤ q dd ∧ q cc + q dc + q cd + q dd = 1

/-- Expected payoffs. -/
def valL (q : Out → ℝ) : ℝ := q cc * π.R + q dc * π.T + q cd * π.S + q dd * π.P
def valS (q : Out → ℝ) : ℝ := q cc * π.R + q dc * π.S + q cd * π.T + q dd * π.P

/-- The random ballot: the larger side's favourite `dc` with its share p, the smaller side's
`cd` with 1 − p. -/
def rb (p : ℝ) : Out → ℝ
  | cc => 0 | dc => p | cd => 1 - p | dd => 0

/-- **Proposition 8 (1).** For the larger side `dc` is better than every other outcome, so it is
elected by majority whatever the payoffs; it gives the smaller side S, its worst. -/
theorem majority_dc (o : Out) (ho : o ≠ dc) : uL π o < uL π dc ∧ uS π dc ≤ uS π o := by
  have := π.hTR; have := π.hRP; have := π.hPS
  cases o with
  | dc => exact absurd rfl ho
  | _ => constructor <;> simp only [uL, uS] <;> linarith

/-- **Proposition 8 (2)**, the value: under the random ballot the smaller side receives
pS + (1 − p)T, which is more than S when p < 1. -/
theorem rb_smaller (p : ℝ) (hp : p < 1) :
    valS π (rb p) = p * π.S + (1 - p) * π.T ∧ π.S < valS π (rb p) := by
  have := π.hTR; have := π.hRP; have := π.hPS
  refine ⟨by simp [valS, rb], ?_⟩
  simp only [valS, rb]; nlinarith

/-- Moving weight δ from each side's defection to mutual cooperation. -/
def shift (p δ : ℝ) : Out → ℝ
  | cc => 2 * δ | dc => p - δ | cd => 1 - p - δ | dd => 0

lemma shift_lot {p δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ p) (h2 : δ ≤ 1 - p) : Lot (shift p δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [shift] <;> linarith

/-- **Proposition 8 (2)**, the improvement: the exchange raises both sides' values by
δ(2R − T − S) > 0. So for every share strictly between 0 and 1 the random ballot can be improved
for both sides at once. -/
theorem rb_improvable {p δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ p) (h2 : δ ≤ 1 - p) :
    Lot (shift p δ) ∧ valL π (shift p δ) = valL π (rb p) + δ * (2 * π.R - π.T - π.S) ∧
      valS π (shift p δ) = valS π (rb p) + δ * (2 * π.R - π.T - π.S) ∧
      valL π (rb p) < valL π (shift p δ) ∧ valS π (rb p) < valS π (shift p δ) := by
  have hpos : 0 < δ * (2 * π.R - π.T - π.S) := mul_pos h0 (by linarith [π.h2])
  have eL : valL π (shift p δ) = valL π (rb p) + δ * (2 * π.R - π.T - π.S) := by
    simp [valL, shift, rb]; ring
  have eS : valS π (shift p δ) = valS π (rb p) + δ * (2 * π.R - π.T - π.S) := by
    simp [valS, shift, rb]; ring
  exact ⟨shift_lot h0 h1 h2, eL, eS, by linarith, by linarith⟩

/-- **Proposition 8 (3).** For the larger side (p ≥ 1/2), mutual cooperation for certain is at
least as good for both sides as the random ballot exactly when p ≤ (R − S)/(T − S). -/
theorem cc_acceptable {p : ℝ} (hp : 1 / 2 ≤ p) :
    (valL π (rb p) ≤ π.R ∧ valS π (rb p) ≤ π.R) ↔ p ≤ (π.R - π.S) / (π.T - π.S) := by
  have hTS : 0 < π.T - π.S := by linarith [π.hTR, π.hRP, π.hPS]
  rw [le_div_iff₀ hTS]
  simp only [valL, valS, rb]
  constructor
  · rintro ⟨h, -⟩; nlinarith
  · intro h; constructor <;> nlinarith

/-- For sides of equal size the condition of (3) is the condition 2R ≥ T + S of the dilemma. -/
theorem cc_acceptable_half :
    (valL π (rb (1 / 2)) ≤ π.R ∧ valS π (rb (1 / 2)) ≤ π.R) ↔ π.T + π.S ≤ 2 * π.R := by
  simp only [valL, valS, rb]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; constructor <;> linarith

/-- **Proposition 8 (4)**, the mixture: for 1/2 ≤ p < 1 the lottery with weight 2(1 − p) on mutual
cooperation and 2p − 1 on the larger side's defection is strictly better for both sides than the
random ballot. -/
theorem mix_improves {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    shift p (1 - p) = (fun o => match o with
      | cc => 2 * (1 - p) | dc => 2 * p - 1 | cd => 0 | dd => 0) ∧
    Lot (shift p (1 - p)) ∧ valL π (rb p) < valL π (shift p (1 - p)) ∧
      valS π (rb p) < valS π (shift p (1 - p)) := by
  obtain ⟨hl, -, -, h1, h2⟩ := rb_improvable π (p := p) (δ := 1 - p) (by linarith) (by linarith)
    le_rfl
  refine ⟨funext fun o => ?_, hl, h1, h2⟩
  cases o <;> simp [shift]; ring

/-- **Proposition 8 (4)**, mutual defection: a lottery with weight on mutual defection is strictly
improved for both sides by moving that weight to mutual cooperation. -/
theorem dd_improvable {q : Out → ℝ} (hq : Lot q) (hdd : 0 < q dd) :
    let q' : Out → ℝ := fun o => match o with
      | cc => q cc + q dd | dc => q dc | cd => q cd | dd => 0
    Lot q' ∧ valL π q < valL π q' ∧ valS π q < valS π q' := by
  intro q'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have hRP := π.hRP
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [q', valL, valS] <;> nlinarith

end DilemmaVote
