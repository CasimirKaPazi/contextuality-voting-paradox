/-
  What a stated position can do: *CORE and the Formal Results* (`notes/consent/core-connection.md`,
  Section 3h), the last three propositions.

  In the fallback a member k of S is drawn uniformly and enacts `e k`. A threat binds member i to x in the
  place of their ideal (`Function.update e i x`); a lie that is believed changes only what the others expect.

  * `share`, `share_own`, `share_floor`: **a share of the fallback**. The false position changes the value of
    the fallback by 1/|S| of the difference, for i downwards; and a proposal that a member accepts against
    the fallback as they see it leaves them at most 1/|S| of their range of utility below the true one.
  * `line_low`, `line_high`, `line_truth`, `line_threat`, `line_lie`: **the line**, with losses
    proportional to distance and i at the right end. Among lotteries between the outermost ideals those that
    every member accepts have their mean at μ, in [μ − d, μ + d] under a threat and in [μ, μ + d] under a lie
    that is believed, with d = (x − p_i)/|S|. Only the two members at the ends are used.
  * `binding_iff`, `binding_mean`, `binding_cost`, `plain_cost`: **declarations that bind**, with squared
    distance. The declarations are an equilibrium exactly when x_i = μ + (p_i − μ)/ε; their mean is μ, and
    the expected loss is (μ − p_i)² + σ²/ε, against (μ − p_i)² + σ² under the random ballot.

  Not here: that the ranges of the proposition on the line are filled, which the note has by computation.
-/
module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset CoreDraw

namespace FalsePositions

variable {V : Type*} [DecidableEq V]

/-! ### A share of the fallback -/

lemma sum_update {Y : Type*} {S : Finset V} {i : V} (hi : i ∈ S) (e : V → Y) (x : Y) (u : Y → ℝ) :
    ∑ k ∈ S, u (Function.update e i x k) = ∑ k ∈ S, u (e k) + (u x - u (e i)) := by
  rw [← add_sum_erase S _ hi, ← add_sum_erase S (fun k => u (e k)) hi, Function.update_self,
    sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
  ring

variable {Y : Type*} {S : Finset V} {i : V}

/-- **The change of the fallback** by what member i would enact. -/
theorem share (hi : i ∈ S) (e : V → Y) (x : Y) (u : Y → ℝ) :
    avg S (fun k => u (Function.update e i x k)) - avg S (fun k => u (e k)) =
      (u x - u (e i)) / S.card := by
  unfold avg
  rw [sum_update hi]
  ring

/-- A threat lowers the threatener's own fallback. -/
theorem share_own (hi : i ∈ S) (e : V → Y) (x : Y) {u : Y → ℝ} (hmax : ∀ y, u y ≤ u (e i)) :
    avg S (fun k => u (Function.update e i x k)) ≤ avg S fun k => u (e k) := by
  have h1 := share hi e x u
  have h2 : (u x - u (e i)) / S.card ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hmax x]) (Nat.cast_nonneg _)
  linarith

/-- A member who gets at least the fallback as they see it is at most a 1/|S| share of their range below the
true fallback. -/
theorem share_floor (hi : i ∈ S) (e : V → Y) (x : Y) {u : Y → ℝ} {W v : ℝ}
    (hW : ∀ y z, u y - u z ≤ W) (hv : avg S (fun k => u (Function.update e i x k)) ≤ v) :
    avg S (fun k => u (e k)) - W / S.card ≤ v := by
  have h1 := share hi e x u
  have h2 : (u (e i) - u x) / S.card ≤ W / S.card :=
    div_le_div_of_nonneg_right (hW _ _) (Nat.cast_nonneg _)
  have h3 : (u x - u (e i)) / S.card = -((u (e i) - u x) / S.card) := by ring
  linarith

/-! ### The line -/

variable {X : Type*} [Fintype X] {q : V → ℝ} {pos L : X → ℝ} {l : V} {x : ℝ}

/-- The leftmost member accepts only means up to μ + d. -/
theorem line_low (hi : i ∈ S) (hl : l ∈ S) (hlo : ∀ k ∈ S, q l ≤ q k) (hx : q i ≤ x)
    (hL1 : ∑ y, L y = 1) (hin : ∀ y, L y ≠ 0 → q l ≤ pos y)
    (hacc : eu L (fun y => |pos y - q l|) ≤ avg S fun k => |Function.update q i x k - q l|) :
    eu L pos ≤ avg S q + (x - q i) / S.card := by
  have hS : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨l, hl⟩).ne'
  rw [eu_congr_supp L (g := fun y => pos y - q l)
    (fun y hy => abs_of_nonneg (by linarith [hin y hy])), eu_sub_const L hL1] at hacc
  have e : avg S (fun k => |Function.update q i x k - q l|) =
      avg S (fun k => Function.update q i x k) - q l := by
    unfold avg
    rw [sum_congr rfl fun k hk => abs_of_nonneg (?_ : 0 ≤ Function.update q i x k - q l),
      sum_sub_distrib, sum_const, nsmul_eq_mul]
    · field_simp
    · rcases eq_or_ne k i with rfl | hk'
      · rw [Function.update_self]; linarith [hlo k hi]
      · rw [Function.update_of_ne hk']; linarith [hlo k hk]
  have := share hi q x id
  simp only [id] at this
  rw [e] at hacc
  change _ - avg S q = _ at this
  linarith

/-- The rightmost member accepts only means from μ − (z − p_i)/|S| on, if they are bound to z. -/
theorem line_high (hi : i ∈ S) (hhi : ∀ k ∈ S, q k ≤ q i) (hx : q i ≤ x)
    (hL1 : ∑ y, L y = 1) (hin : ∀ y, L y ≠ 0 → pos y ≤ q i)
    (hacc : eu L (fun y => |pos y - q i|) ≤ avg S fun k => |Function.update q i x k - q i|) :
    avg S q - (x - q i) / S.card ≤ eu L pos := by
  have hS : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨i, hi⟩).ne'
  rw [eu_congr_supp L (g := fun y => q i - pos y)
    (fun y hy => by rw [abs_of_nonpos (by linarith [hin y hy])]; ring), eu_const_sub L hL1] at hacc
  have e : avg S (fun k => |Function.update q i x k - q i|) =
      q i - avg S q + (x - q i) / S.card := by
    unfold avg
    rw [sum_update hi q x fun z => |z - q i|,
      sum_congr rfl fun k hk => (by rw [abs_of_nonpos (by linarith [hhi k hk])]; ring :
        |q k - q i| = q i - q k), sum_sub_distrib, sum_const, nsmul_eq_mul, sub_self, abs_zero,
      sub_zero, abs_of_nonneg (sub_nonneg.2 hx)]
    field_simp
  rw [e] at hacc
  linarith

section
variable (hi : i ∈ S) (hl : l ∈ S) (hlo : ∀ k ∈ S, q l ≤ q k) (hhi : ∀ k ∈ S, q k ≤ q i)
  (hL1 : ∑ y, L y = 1) (hin : ∀ y, L y ≠ 0 → q l ≤ pos y ∧ pos y ≤ q i)
include hi hl hlo hhi hL1 hin

/-- **Everyone tells the truth**: the mean is μ. -/
theorem line_truth (hacc : ∀ m ∈ S, eu L (fun y => |pos y - q m|) ≤ avg S fun k => |q k - q m|) :
    eu L pos = avg S q := by
  have h1 := line_low hi hl hlo le_rfl hL1 (fun y hy => (hin y hy).1)
    (by rw [Function.update_eq_self]; exact hacc l hl)
  have h2 := line_high hi hhi le_rfl hL1 (fun y hy => (hin y hy).2)
    (by rw [Function.update_eq_self]; exact hacc i hi)
  rw [sub_self, zero_div] at h1 h2
  linarith

/-- **A threat**: everyone's fallback has x in the place of i's ideal. -/
theorem line_threat (hx : q i ≤ x) (hacc : ∀ m ∈ S,
    eu L (fun y => |pos y - q m|) ≤ avg S fun k => |Function.update q i x k - q m|) :
    avg S q - (x - q i) / S.card ≤ eu L pos ∧ eu L pos ≤ avg S q + (x - q i) / S.card :=
  ⟨line_high hi hhi hx hL1 (fun y hy => (hin y hy).2) (hacc i hi),
    line_low hi hl hlo hx hL1 (fun y hy => (hin y hy).1) (hacc l hl)⟩

/-- **A lie that is believed**: the others' fallback has x in the place of i's ideal, i's own does not. -/
theorem line_lie (hli : l ≠ i) (hx : q i ≤ x) (hown : eu L (fun y => |pos y - q i|) ≤
      avg S fun k => |q k - q i|)
    (hacc : ∀ m ∈ S, m ≠ i →
      eu L (fun y => |pos y - q m|) ≤ avg S fun k => |Function.update q i x k - q m|) :
    avg S q ≤ eu L pos ∧ eu L pos ≤ avg S q + (x - q i) / S.card := by
  have h2 := line_high hi hhi le_rfl hL1 (fun y hy => (hin y hy).2)
    (by rw [Function.update_eq_self]; exact hown)
  rw [sub_self, zero_div, sub_zero] at h2
  exact ⟨h2, line_low hi hl hlo hx hL1 (fun y hy => (hin y hy).1) (hacc l hl hli)⟩

end

/-! ### Declarations that bind -/

variable [Fintype V]

/-- The mean of a list of points. -/
noncomputable def mid (p : V → ℝ) : ℝ := (∑ j, p j) / Fintype.card V

/-- The expected loss of member i: with probability ε a uniformly drawn declaration is enacted, otherwise the
mean of the declarations. -/
noncomputable def cost (ε : ℝ) (p x : V → ℝ) (i : V) : ℝ :=
  (1 - ε) * (mid x - p i) ^ 2 + ε * ((∑ j, (x j - p i) ^ 2) / Fintype.card V)

/-- Nobody gains by another declaration. -/
def Equilibrium (ε : ℝ) (p x : V → ℝ) : Prop :=
  ∀ i y, cost ε p x i ≤ cost ε p (Function.update x i y) i

/-- The variance. -/
noncomputable def var (p : V → ℝ) : ℝ := (∑ j, (p j - mid p) ^ 2) / Fintype.card V

omit [DecidableEq V] in
lemma card_ne [Nonempty V] : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

lemma cost_move [Nonempty V] (ε : ℝ) (p x : V → ℝ) (i : V) (t : ℝ) :
    cost ε p (Function.update x i (x i + t)) i - cost ε p x i =
      2 / Fintype.card V * ((1 - ε) * (mid x - p i) + ε * (x i - p i)) * t +
        ((1 - ε) / Fintype.card V ^ 2 + ε / Fintype.card V) * t ^ 2 := by
  have hn := card_ne (V := V)
  have h1 := sum_update (mem_univ i) x (x i + t) id
  have h2 := sum_update (mem_univ i) x (x i + t) fun z => (z - p i) ^ 2
  simp only [id] at h1
  unfold cost mid
  rw [h1, h2]
  field_simp
  ring

/-- **The only equilibrium**: the ideals stretched about their mean by 1/ε. -/
theorem binding_iff [Nonempty V] {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (p x : V → ℝ) :
    Equilibrium ε p x ↔ ∀ i, x i = mid p + (p i - mid p) / ε := by
  have hn := card_ne (V := V)
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc : 0 < (1 - ε) / (Fintype.card V : ℝ) ^ 2 + ε / Fintype.card V :=
    add_pos_of_nonneg_of_pos (div_nonneg (by linarith) (by positivity)) (by positivity)
  -- the first-order condition
  have foc : Equilibrium ε p x ↔ ∀ i, (1 - ε) * (mid x - p i) + ε * (x i - p i) = 0 := by
    constructor
    · intro h i
      set g := (1 - ε) * (mid x - p i) + ε * (x i - p i) with hg
      set c := (1 - ε) / (Fintype.card V : ℝ) ^ 2 + ε / Fintype.card V with hcdef
      have key := cost_move ε p x i (-(g / (Fintype.card V * c)))
      rw [← hg, ← hcdef] at key
      have h2 := h i (x i + -(g / (Fintype.card V * c)))
      have e : 2 / (Fintype.card V : ℝ) * g * -(g / (Fintype.card V * c)) +
          c * (-(g / (Fintype.card V * c))) ^ 2 = -(g ^ 2 / ((Fintype.card V : ℝ) ^ 2 * c)) := by
        field_simp
        ring
      rw [e] at key
      have h3 : g ^ 2 / ((Fintype.card V : ℝ) ^ 2 * c) ≤ 0 := by linarith
      have h4 : 0 < (Fintype.card V : ℝ) ^ 2 * c := by positivity
      have h5 : g ^ 2 ≤ 0 := by
        by_contra hlt
        exact absurd (div_pos (not_le.1 hlt) h4) (not_lt.2 h3)
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg g))
    · intro h i y
      have key := cost_move ε p x i (y - x i)
      rw [h i, add_sub_cancel] at key
      have := mul_nonneg hc.le (sq_nonneg (y - x i))
      linarith
  have hsum : ∀ z : V → ℝ, ∑ j, z j = Fintype.card V * mid z := fun z => by
    unfold mid; field_simp
  rw [foc]
  constructor
  · intro h i
    have hm : mid x = mid p := by
      have h2 : ∑ i, ((1 - ε) * (mid x - p i) + ε * (x i - p i)) = 0 :=
        sum_eq_zero fun i _ => h i
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const,
        card_univ, nsmul_eq_mul, hsum, hsum] at h2
      have h3 : (Fintype.card V : ℝ) * (mid x - mid p) = 0 := by linarith
      linarith [(mul_eq_zero.1 h3).resolve_left hn]
    have := h i
    rw [hm] at this
    field_simp
    linarith
  · intro h i
    have hm : mid x = mid p := by
      have h2 : ∑ i, x i = ∑ i, (mid p + (p i - mid p) / ε) := sum_congr rfl fun i _ => h i
      rw [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsum p,
        hsum x, sub_self, zero_div, add_zero] at h2
      exact mul_left_cancel₀ hn h2
    rw [hm, h i]
    field_simp
    ring

omit [DecidableEq V] in
/-- The mean of the declarations in the equilibrium is the true mean. -/
theorem binding_mean [Nonempty V] {ε : ℝ} {p x : V → ℝ}
    (h : ∀ i, x i = mid p + (p i - mid p) / ε) : mid x = mid p := by
  have hn := card_ne (V := V)
  have hsum : ∑ j, p j = Fintype.card V * mid p := by unfold mid; field_simp
  have h2 : ∑ i, x i = Fintype.card V * mid p := by
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, hsum, sub_self, zero_div, add_zero]
  change (∑ j, x j) / _ = _
  rw [h2]
  field_simp

omit [DecidableEq V] in
/-- The squared distances to points around μ, stretched by s. -/
lemma spread [Nonempty V] (p : V → ℝ) (s z : ℝ) :
    (∑ j, (mid p + (p j - mid p) * s - z) ^ 2) / Fintype.card V =
      (mid p - z) ^ 2 + s ^ 2 * var p := by
  have hn := card_ne (V := V)
  have hsum : ∑ j, (p j - mid p) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold mid
    field_simp
    ring
  have e : ∑ j, (mid p + (p j - mid p) * s - z) ^ 2 =
      Fintype.card V * (mid p - z) ^ 2 + 2 * (mid p - z) * s * ∑ j, (p j - mid p) +
        s ^ 2 * ∑ j, (p j - mid p) ^ 2 := by
    rw [mul_sum, mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, hsum]
  unfold var
  field_simp
  ring

omit [DecidableEq V] in
/-- **What the binding declarations cost.** -/
theorem binding_cost [Nonempty V] {ε : ℝ} (h0 : 0 < ε) {p x : V → ℝ}
    (h : ∀ i, x i = mid p + (p i - mid p) / ε) (i : V) :
    cost ε p x i = (mid p - p i) ^ 2 + var p / ε := by
  have e : ∑ j, (x j - p i) ^ 2 = ∑ j, (mid p + (p j - mid p) * ε⁻¹ - p i) ^ 2 :=
    sum_congr rfl fun j _ => by rw [h j, div_eq_mul_inv]
  unfold cost
  rw [binding_mean h, e, spread]
  field_simp
  ring

omit [DecidableEq V] in
/-- What the random ballot over the true ideals costs. -/
theorem plain_cost [Nonempty V] (p : V → ℝ) (i : V) :
    (∑ j, (p j - p i) ^ 2) / Fintype.card V = (mid p - p i) ^ 2 + var p := by
  have := spread p 1 (p i)
  simpa using this

end FalsePositions
