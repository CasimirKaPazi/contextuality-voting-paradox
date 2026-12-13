/-
  Proposition 2d of *Cooperation and Regard*
  (`notes/alignment/cooperation-and-regard.md`, Section 3.1d): programs that may draw at
  random, and the program that cooperates outright with a small probability and otherwise runs
  its opponent and copies it (the ε-grounded Fair Bot of Oesterheld).

  Setting. Programs are known only through a table `c`, where `c p q` is the probability that
  p, reading q, ends with C. Two programs play with independent draws, so that p is exploited
  by q with probability c p q · (1 − c q p). `Grounded c ε g`: for every opponent q,
  c g q = ε + (1 − ε) · c q g, which is what running an independent copy of q gives.
  `Reverses c r p`: c r p = 1 − c p r.

  * `Grounded.sub`, `Grounded.ge`, `Grounded.le_add`: a grounded program cooperates at least
    as often as its opponent does with it, and at most ε more often.
  * `Grounded.exploited_sub`: the probability that it is exploited exceeds the probability
    that it exploits by ε (1 − c q g), which is at most ε.
  * `Grounded.of_one`, `Grounded.of_zero`: against an opponent that cooperates for certain it
    cooperates for certain; against one that never does it cooperates with probability ε.
  * `Grounded.self`, `Grounded.mutual`: two grounded programs, not both with ε = 0, cooperate
    with each other with probability 1.
  * `approx`, `approx_even`, `approx_odd`, `tendsto_approx_even`, `tendsto_approx_odd`: the
    same from below. The probability that the play of two grounded programs has ended with C
    within n nested runs is 1 − ((1 − ε₁)(1 − ε₂))^m at n = 2m, and tends to 1; with
    ε₁ = ε₂ = 0 it stays 0.
  * `Grounded.vs_reverser`: against the opponent that reverses it, a grounded program
    cooperates with probability 1 / (2 − ε).
  * `unequal_vs_reverser`: any program and an opponent that reverses it end in an unequal
    outcome with probability at least 1/2.

  Not here: a model of programs that draw at random, from which the table would be derived;
  the table and the equation of a grounded program are the starting point.
-/

module

public import Mathlib

@[expose] public section

namespace GroundedCooperation

open Filter Topology

variable {P : Type} (c : P → P → ℝ)

/-- g cooperates with probability ε outright and otherwise copies an independent run of its
opponent. -/
def Grounded (ε : ℝ) (g : P) : Prop := ∀ q, c g q = ε + (1 - ε) * c q g

/-- r answers p with the opposite of an independent run of p. -/
def Reverses (r p : P) : Prop := c r p = 1 - c p r

variable {c} {ε ε₁ ε₂ : ℝ} {g g₁ g₂ : P}

theorem Grounded.sub (h : Grounded c ε g) (q : P) : c g q - c q g = ε * (1 - c q g) := by
  rw [h q]; ring

theorem Grounded.ge (h : Grounded c ε g) (hε : 0 ≤ ε) {q : P} (hq : c q g ≤ 1) :
    c q g ≤ c g q := by
  have := h.sub q
  nlinarith [mul_nonneg hε (sub_nonneg.2 hq)]

theorem Grounded.le_add (h : Grounded c ε g) (hε : 0 ≤ ε) {q : P} (hq : 0 ≤ c q g) :
    c g q ≤ c q g + ε := by
  have := h.sub q
  nlinarith [mul_nonneg hε hq]

/-- Exploited minus exploiting. -/
theorem Grounded.exploited_sub (h : Grounded c ε g) (q : P) :
    c g q * (1 - c q g) - (1 - c g q) * c q g = ε * (1 - c q g) := by
  rw [h q]; ring

theorem Grounded.of_one (h : Grounded c ε g) {q : P} (hq : c q g = 1) : c g q = 1 := by
  rw [h q, hq]; ring

theorem Grounded.of_zero (h : Grounded c ε g) {q : P} (hq : c q g = 0) : c g q = ε := by
  rw [h q, hq]; ring

/-- Two grounded programs, not both with ε = 0, cooperate with probability 1. -/
theorem Grounded.mutual (h₁ : Grounded c ε₁ g₁) (h₂ : Grounded c ε₂ g₂) (h0₁ : 0 ≤ ε₁)
    (h1₁ : ε₁ ≤ 1) (h0₂ : 0 ≤ ε₂) (h1₂ : ε₂ ≤ 1) (hpos : 0 < ε₁ ∨ 0 < ε₂) :
    c g₁ g₂ = 1 ∧ c g₂ g₁ = 1 := by
  have e₁ := h₁ g₂
  have e₂ := h₂ g₁
  have hk : 0 < ε₁ + ε₂ - ε₁ * ε₂ := by
    rcases hpos with h | h <;> nlinarith
  have hx : (1 - c g₁ g₂) * (ε₁ + ε₂ - ε₁ * ε₂) = 0 := by
    rw [e₁, e₂] at *
    nlinarith
  have hx1 : c g₁ g₂ = 1 := by
    rcases mul_eq_zero.1 hx with h | h
    · linarith
    · exact absurd h hk.ne'
  refine ⟨hx1, ?_⟩
  rw [e₂, hx1]; ring

theorem Grounded.self (h : Grounded c ε g) (h0 : 0 < ε) (h1 : ε ≤ 1) : c g g = 1 :=
  (h.mutual h h0.le h1 h0.le h1 (Or.inl h0)).1

/-- Against the opponent that reverses it. -/
theorem Grounded.vs_reverser (h : Grounded c ε g) (hε : ε ≠ 2) {r : P} (hr : Reverses c r g) :
    c g r = 1 / (2 - ε) := by
  have e := h r
  rw [hr] at e
  have h2 : (2 - ε) ≠ 0 := fun h => hε (by linarith)
  field_simp
  linarith

/-- Any program and an opponent that reverses it end in an unequal outcome with probability at
least 1/2: exploited with probability x², exploiting with probability (1 − x)². -/
theorem unequal_vs_reverser {p r : P} (hr : Reverses c r p) :
    1 / 2 ≤ c p r * (1 - c r p) + (1 - c p r) * c r p := by
  rw [hr]
  nlinarith [sq_nonneg (2 * c p r - 1)]

/-! ### From below: nested runs -/

/-- The probabilities that the two programs have ended with C within n nested runs. -/
noncomputable def approx (ε₁ ε₂ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 => (ε₁ + (1 - ε₁) * (approx ε₁ ε₂ n).2, ε₂ + (1 - ε₂) * (approx ε₁ ε₂ n).1)

theorem approx_even (ε₁ ε₂ : ℝ) (m : ℕ) :
    approx ε₁ ε₂ (2 * m) =
      (1 - ((1 - ε₁) * (1 - ε₂)) ^ m, 1 - ((1 - ε₁) * (1 - ε₂)) ^ m) := by
  induction m with
  | zero => simp [approx]
  | succ m ih =>
    have : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [this, approx, approx, ih]
    ext <;> simp <;> ring

theorem approx_odd (ε₁ ε₂ : ℝ) (m : ℕ) :
    approx ε₁ ε₂ (2 * m + 1) =
      (1 - (1 - ε₁) * ((1 - ε₁) * (1 - ε₂)) ^ m, 1 - (1 - ε₂) * ((1 - ε₁) * (1 - ε₂)) ^ m) := by
  rw [approx, approx_even]
  ext <;> simp <;> ring

lemma ratio_lt_one (h0₁ : 0 ≤ ε₁) (h1₁ : ε₁ ≤ 1) (h0₂ : 0 ≤ ε₂) (h1₂ : ε₂ ≤ 1)
    (hpos : 0 < ε₁ ∨ 0 < ε₂) : 0 ≤ (1 - ε₁) * (1 - ε₂) ∧ (1 - ε₁) * (1 - ε₂) < 1 := by
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  rcases hpos with h | h <;> nlinarith

theorem tendsto_approx_even (h0₁ : 0 ≤ ε₁) (h1₁ : ε₁ ≤ 1) (h0₂ : 0 ≤ ε₂) (h1₂ : ε₂ ≤ 1)
    (hpos : 0 < ε₁ ∨ 0 < ε₂) :
    Tendsto (fun m => approx ε₁ ε₂ (2 * m)) atTop (𝓝 (1, 1)) := by
  obtain ⟨hr0, hr1⟩ := ratio_lt_one h0₁ h1₁ h0₂ h1₂ hpos
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  simp_rw [approx_even]
  have h := (hr.const_sub 1)
  simp only [sub_zero] at h
  exact h.prodMk_nhds h

theorem tendsto_approx_odd (h0₁ : 0 ≤ ε₁) (h1₁ : ε₁ ≤ 1) (h0₂ : 0 ≤ ε₂) (h1₂ : ε₂ ≤ 1)
    (hpos : 0 < ε₁ ∨ 0 < ε₂) :
    Tendsto (fun m => approx ε₁ ε₂ (2 * m + 1)) atTop (𝓝 (1, 1)) := by
  obtain ⟨hr0, hr1⟩ := ratio_lt_one h0₁ h1₁ h0₂ h1₂ hpos
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  simp_rw [approx_odd]
  have ha := ((hr.const_mul (1 - ε₁)).const_sub 1)
  have hb := ((hr.const_mul (1 - ε₂)).const_sub 1)
  simp only [mul_zero, sub_zero] at ha hb
  exact ha.prodMk_nhds hb

/-- With ε₁ = ε₂ = 0 the nested runs never end. -/
theorem approx_zero (n : ℕ) : approx 0 0 n = (0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [approx, ih]; simp

end GroundedCooperation
