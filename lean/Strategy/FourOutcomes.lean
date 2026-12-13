/-
  Theorem A′ of the working note *A tight form without a rational diagonal*
  (`notes/strategy/tight-form-without-rational-diagonal.md`, Section 5b; cited in *Walls and Strategy*,
  "More outcomes"): with four outcomes and no common veto some player has a rational diagonal.
  In the frame of `TwoPlayer.lean`, rows are player 1's strategies, and the sets of strategies
  need not be finite.

  * `row_fav`, `col_fav`: a strict Nash line, with y the opponent's favourite in it, lies below y
    for the opponent, holds y, and every crossing line through a y-cell holds nothing the player
    prefers to y. This is "not refuted" in the words of the note.
  * `core`: on outcomes `Fin 4`, with t, u, v, w as 0, 1, 2, 3, if no column is constant, no row
    is constant t and t occurs, then one of the seven configurations works: no line is a strict
    Nash strategy under its pair of orders. Player 1 is i, with (t, v, u, w) or (t, w, u, v)
    against the reverse (`u1`, `v1`, `u2`, `v2`); player 2 is o, with (u, v, t, w) and
    (u, w, t, v) against the rotation (`u3`, `v3`, `u4`, `v4`), (u, w, v, t) against the reverse
    (`u5`, `v5`), and (v, t, w, u) and (w, t, v, u) against the rotation (`u6`, `v6`, `u7`, `v7`).
    The proof is the note's: the cases (1a) to (7u) of the witness lines, and Steps 1 to 3, each
    a look at the cell where a witness row and a witness column meet.
  * `thmA'`: **Theorem A′** for any type of outcomes with four distinct outcomes t, u, v, w, by
    labelling them 0 to 3 (`lab`): if player 2 forces no outcome, player 1 does not force t, and t
    occurs, some player has a rational diagonal.
  * `veto_of_no_diagonal`: **the corollary**: a non-dictatorial form with four outcomes, all
    occurring, without a rational diagonal for either player has a common veto.

  Remark. Of the four outcomes only t needs to occur in Theorem A′; the note asks that all
  four do. Not here: the statement for five outcomes, which is computed only.
-/

module

public import Strategy.TwoPlayer

@[expose] public section

open Finset NonTight TwoPlayer

namespace FourOutcomes

variable {A B : Type}

/-! ### Favourites of a line that is not refuted -/

/-- A strict Nash row: with y the opponent's favourite in it, the row lies below y for the
opponent, holds y, and every column through a y-cell holds nothing the player prefers to y. -/
lemma row_fav (g : A → B → Fin 4) (u v : Fin 4 → ℕ) {r : A} [Nonempty B]
    (h : StrictNash1 g u v r) :
    ∃ y, (∃ s, g r s = y) ∧ (∀ s, v (g r s) ≤ v y) ∧
      ∀ s, g r s = y → ∀ r', u (g r' s) ≤ u y := by
  classical
  obtain ⟨y, hy, hmax⟩ := exists_max_image (univ.filter fun x => ∃ s, g r s = x) v
    ⟨g r (Classical.arbitrary B), by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hy hmax
  refine ⟨y, hy, fun s => hmax _ ⟨s, rfl⟩, fun s hs r' => ?_⟩
  have hbr : BR2 g v r s := fun s' => by rw [hs]; exact hmax _ ⟨s', rfl⟩
  have := h s hbr r'
  rwa [hs] at this

/-- The same for a strict Nash column. -/
lemma col_fav (g : A → B → Fin 4) (u v : Fin 4 → ℕ) {s : B} [Nonempty A]
    (h : StrictNash2 g u v s) :
    ∃ x, (∃ r, g r s = x) ∧ (∀ r, u (g r s) ≤ u x) ∧
      ∀ r, g r s = x → ∀ s', v (g r s') ≤ v x := by
  classical
  obtain ⟨x, hx, hmax⟩ := exists_max_image (univ.filter fun y => ∃ r, g r s = y) u
    ⟨g (Classical.arbitrary A) s, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hx hmax
  refine ⟨x, hx, fun r => hmax _ ⟨r, rfl⟩, fun r hr s' => ?_⟩
  have hbr : BR1 g u r s := fun r' => by rw [hr]; exact hmax _ ⟨r', rfl⟩
  have := h r hbr s'
  rwa [hr] at this

/-! ### The seven configurations, with t, u, v, w as 0, 1, 2, 3 -/

/-- i with (t, v, u, w), against the reverse. -/
def u1 : Fin 4 → ℕ := ![3, 1, 2, 0]
def v1 : Fin 4 → ℕ := ![0, 2, 1, 3]
/-- i with (t, w, u, v), against the reverse. -/
def u2 : Fin 4 → ℕ := ![3, 1, 0, 2]
def v2 : Fin 4 → ℕ := ![0, 2, 3, 1]
/-- o with (u, v, t, w), against the rotation. -/
def u3 : Fin 4 → ℕ := ![2, 0, 3, 1]
def v3 : Fin 4 → ℕ := ![1, 3, 2, 0]
/-- o with (u, w, t, v), against the rotation. -/
def u4 : Fin 4 → ℕ := ![2, 0, 1, 3]
def v4 : Fin 4 → ℕ := ![1, 3, 0, 2]
/-- o with (u, w, v, t), against the reverse. -/
def u5 : Fin 4 → ℕ := ![3, 0, 2, 1]
def v5 : Fin 4 → ℕ := ![0, 3, 1, 2]
/-- o with (v, t, w, u), against the rotation. -/
def u6 : Fin 4 → ℕ := ![3, 1, 0, 2]
def v6 : Fin 4 → ℕ := ![2, 0, 3, 1]
/-- o with (w, t, v, u), against the rotation. -/
def u7 : Fin 4 → ℕ := ![3, 1, 2, 0]
def v7 : Fin 4 → ℕ := ![2, 0, 1, 3]

lemma fin4 (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp

theorem core (g : A → B → Fin 4) (h2 : ∀ x s, ∃ r, g r s ≠ x) (h1t : ∀ r, ∃ s, g r s ≠ 0)
    (ht : ∃ r s, g r s = 0) :
    (∀ r, ¬ StrictNash1 g u1 v1 r) ∨ (∀ r, ¬ StrictNash1 g u2 v2 r) ∨
      (∀ s, ¬ StrictNash2 g u3 v3 s) ∨ (∀ s, ¬ StrictNash2 g u4 v4 s) ∨
      (∀ s, ¬ StrictNash2 g u5 v5 s) ∨ (∀ s, ¬ StrictNash2 g u6 v6 s) ∨
      (∀ s, ¬ StrictNash2 g u7 v7 s) := by
  obtain ⟨R0, S0, h0⟩ := ht
  have : Nonempty A := ⟨R0⟩
  have : Nonempty B := ⟨S0⟩
  by_contra hc
  simp only [not_or, not_forall, not_not] at hc
  obtain ⟨⟨r1, w1⟩, ⟨r2, w2⟩, ⟨s3, w3⟩, ⟨s4, w4⟩, ⟨s5, w5⟩, ⟨s6, w6⟩, ⟨s7, w7⟩⟩ := hc
  obtain ⟨y1, hold1, in1, res1⟩ := row_fav g u1 v1 w1
  obtain ⟨y2, hold2, in2, res2⟩ := row_fav g u2 v2 w2
  obtain ⟨x3, hold3, in3, res3⟩ := col_fav g u3 v3 w3
  obtain ⟨x4, hold4, in4, res4⟩ := col_fav g u4 v4 w4
  obtain ⟨x5, hold5, in5, res5⟩ := col_fav g u5 v5 w5
  obtain ⟨x6, hold6, in6, res6⟩ := col_fav g u6 v6 w6
  obtain ⟨x7, hold7, in7, res7⟩ := col_fav g u7 v7 w7
  have D1 : y1 = 1 ∨ y1 = 2 := by
    fin_cases y1
    · exfalso
      obtain ⟨s, hs⟩ := h1t r1
      have := in1 s
      revert hs this
      generalize g r1 s = c
      fin_cases c <;> simp [v1]
    · simp
    · simp
    · exfalso
      obtain ⟨s, hs⟩ := hold1
      obtain ⟨r, hr⟩ := h2 3 s
      have := res1 s hs r
      revert hr this
      generalize g r s = c
      fin_cases c <;> simp [u1]
  -- a column whose cells all have the least utility for the player is constant
  have colConst : ∀ (uu : Fin 4 → ℕ) (s : B) (x : Fin 4), (∀ z, uu z ≤ uu x → z = x) →
      ¬ ∀ r, uu (g r s) ≤ uu x := by
    intro uu s x hx hall
    obtain ⟨r, hr⟩ := h2 x s
    exact hr (hx _ (hall r))
  have rowConst : ∀ (vv : Fin 4 → ℕ) (r : A) (x : Fin 4), (∀ z, vv z ≤ vv x → z = x) →
      (∃ s, g r s ≠ x) → ¬ ∀ s, vv (g r s) ≤ vv x := by
    intro vv r x hx ⟨s, hs⟩ hall
    exact hs (hx _ (hall s))
  have D2 : y2 = 1 ∨ y2 = 3 := by
    fin_cases y2
    · exact absurd in2 (rowConst v2 r2 0 (by decide) (h1t r2))
    · simp
    · obtain ⟨s, hs⟩ := hold2
      exact absurd (res2 s hs) (colConst u2 s 2 (by decide))
    · simp
  have D3 : x3 = 0 ∨ x3 = 2 ∨ x3 = 3 := by
    fin_cases x3
    · simp
    · exact absurd in3 (colConst u3 s3 1 (by decide))
    · simp
    · simp
  have D4 : x4 = 0 ∨ x4 = 2 ∨ x4 = 3 := by
    fin_cases x4
    · simp
    · exact absurd in4 (colConst u4 s4 1 (by decide))
    · simp
    · simp
  have D5 : x5 = 2 ∨ x5 = 3 := by
    fin_cases x5
    · obtain ⟨r, hr⟩ := hold5
      exact absurd (res5 r hr) (rowConst v5 r 0 (by decide) (h1t r))
    · exact absurd in5 (colConst u5 s5 1 (by decide))
    · simp
    · simp
  have D6 : x6 = 0 ∨ x6 = 1 ∨ x6 = 3 := by
    fin_cases x6
    · simp
    · simp
    · exact absurd in6 (colConst u6 s6 2 (by decide))
    · simp
  have D7 : x7 = 0 ∨ x7 = 1 ∨ x7 = 2 := by
    fin_cases x7
    · simp
    · simp
    · simp
    · exact absurd in7 (colConst u7 s7 3 (by decide))
  -- a line holding z, all of whose cells are worth at most k with z worth more, is impossible
  have holdsRow : ∀ (vv : Fin 4 → ℕ) (r : A) (z : Fin 4) (k : ℕ), (∃ s, g r s = z) →
      k < vv z → ¬ ∀ s, vv (g r s) ≤ k := by
    intro vv r z k ⟨s, hs⟩ hk hall
    have := hall s
    rw [hs] at this
    omega
  have holdsCol : ∀ (uu : Fin 4 → ℕ) (s : B) (z : Fin 4) (k : ℕ), (∃ r, g r s = z) →
      k < uu z → ¬ ∀ r, uu (g r s) ≤ k := by
    intro uu s z k ⟨r, hr⟩ hk hall
    have := hall r
    rw [hr] at this
    omega
  -- Step 1, second half: (7t) and (2b) exclude each other
  have step1b : x7 = 0 → y2 = 3 → False := by
    rintro rfl rfl
    have a := in2 s7
    rcases fin4 (g r2 s7) with hc | hc | hc | hc <;> rw [hc] at a <;> simp [v2] at a
    · exact holdsRow v7 r2 3 _ hold2 (by simp [v7]) (res7 r2 hc)
    · exact holdsCol u2 s7 0 _ hold7 (by simp [u2]) (res2 s7 hc)
  rcases D1 with rfl | rfl
  · -- Step 3: (1a) fails
    have E1a : ∃ s, g r1 s ≠ 1 := by
      by_contra hno
      push Not at hno
      have := res1 S0 (hno S0) R0
      rw [h0] at this
      simp [u1] at this
    -- the cell of r1 and s5 is u, and s5 is in (5w)
    have hx5 : x5 = 3 ∧ ∀ r, u1 (g r s5) ≤ u1 1 := by
      have a := in1 s5
      have b := in5 r1
      rcases D5 with rfl | rfl
      · rcases fin4 (g r1 s5) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v1, u5] at a b
        · exact absurd (res1 s5 hc) (holdsCol u1 s5 2 _ hold5 (by simp [u1]))
        · exact absurd (res5 r1 hc) (holdsRow v5 r1 1 _ hold1 (by simp [v5]))
      · rcases fin4 (g r1 s5) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v1, u5] at a b
        exact ⟨rfl, res1 s5 hc⟩
    obtain ⟨rfl, S5⟩ := hx5
    -- (2a) fails
    have hy2 : y2 = 3 := by
      rcases D2 with rfl | rfl
      · exfalso
        have a := in2 s5
        have b := in5 r2
        rcases fin4 (g r2 s5) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v2, u5] at a b
        · -- the cell is u: s5 lies inside {u, v} and inside {u, w}, so it is constant u
          have hs := res2 s5 hc
          obtain ⟨r, hr⟩ := h2 1 s5
          have e1 := hs r
          have e2 := S5 r
          rcases fin4 (g r s5) with hd | hd | hd | hd <;> rw [hd] at e1 e2 hr <;>
            simp [u1, u2] at e1 e2 hr
        · exact holdsRow v5 r2 1 _ hold2 (by simp [v5]) (res5 r2 hc)
      · rfl
    subst hy2
    have E2b : ∃ s, g r2 s = 0 := by
      by_contra hno
      push Not at hno
      have a := in2 S0
      rcases fin4 (g r2 S0) with hc | hc | hc | hc <;> rw [hc] at a <;> simp [v2] at a
      · exact hno S0 hc
      · have := res2 S0 hc R0
        rw [h0] at this
        simp [u2] at this
    -- s7 is in (7v), and r1 lies inside {u, v}
    have R17 : ∀ s, v7 (g r1 s) ≤ v7 2 := by
      rcases D7 with h | rfl | rfl
      · exact absurd rfl (step1b h)
      · exfalso
        have a := in1 s7
        have b := in7 r1
        rcases fin4 (g r1 s7) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v1, u7] at a b
        exact rowConst v7 r1 1 (by decide) E1a (res7 r1 hc)
      · have a := in1 s7
        have b := in7 r1
        rcases fin4 (g r1 s7) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v1, u7] at a b
        · exact absurd (res1 s7 hc) (holdsCol u1 s7 2 _ hold7 (by simp [u1]))
        · exact res7 r1 hc
    -- s3 in each of its three cases
    rcases D3 with rfl | rfl | rfl
    · have a := R17 s3
      have b := in3 r1
      rcases fin4 (g r1 s3) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v7, u3] at a b
      exact holdsCol u1 s3 0 _ hold3 (by simp [u1]) (res1 s3 hc)
    · have a := R17 s3
      rcases fin4 (g r1 s3) with hc | hc | hc | hc <;> rw [hc] at a <;> simp [v7] at a
      · exact holdsCol u1 s3 2 _ hold3 (by simp [u1]) (res1 s3 hc)
      · exact holdsRow v3 r1 1 _ hold1 (by simp [v3]) (res3 r1 hc)
    · have a := in2 s3
      have b := in3 r2
      rcases fin4 (g r2 s3) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v2, u3] at a b
      exact holdsRow v3 r2 0 _ E2b (by simp [v3]) (res3 r2 hc)
  · -- (1b): r1 lies inside {t, v} and holds t
    have E1b : ∃ s, g r1 s = 0 := by
      by_contra hno
      push Not at hno
      have a := in1 S0
      rcases fin4 (g r1 S0) with hc | hc | hc | hc <;> rw [hc] at a <;> simp [v1] at a
      · exact hno S0 hc
      · have := res1 S0 hc R0
        rw [h0] at this
        simp [u1] at this
    -- Step 1: s7 is in (7t), so (2b) fails
    have hx7 : x7 = 0 := by
      rcases D7 with h | rfl | rfl
      · exact h
      · exfalso
        have a := in1 s7
        have b := in7 r1
        rcases fin4 (g r1 s7) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v1, u7] at a b
      · exfalso
        have a := in1 s7
        have b := in7 r1
        rcases fin4 (g r1 s7) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v1, u7] at a b
        exact holdsRow v7 r1 0 _ E1b (by simp [v7]) (res7 r1 hc)
    have hy2 : y2 = 1 := D2.resolve_right (step1b hx7)
    subst hy2
    -- Step 2: (1b) excludes (2a)
    have E2a : ∃ s, g r2 s ≠ 1 := by
      by_contra hno
      push Not at hno
      have := res2 S0 (hno S0) R0
      rw [h0] at this
      simp [u2] at this
    have hx6 : x6 ≠ 0 := by
      rintro rfl
      have a := in1 s6
      rcases fin4 (g r1 s6) with hc | hc | hc | hc <;> rw [hc] at a <;> simp [v1] at a
      · exact holdsRow v6 r1 2 _ hold1 (by simp [v6]) (res6 r1 hc)
      · exact holdsCol u1 s6 0 _ hold6 (by simp [u1]) (res1 s6 hc)
    have hx4 : x4 ≠ 2 := by
      rintro rfl
      have a := in1 s4
      have b := in4 r1
      rcases fin4 (g r1 s4) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v1, u4] at a b
      exact holdsRow v4 r1 0 _ E1b (by simp [v4]) (res4 r1 hc)
    -- s6 is in (6w), and r2 lies inside {u, w}
    have R26 : ∀ s, v6 (g r2 s) ≤ v6 3 := by
      rcases D6 with h | rfl | rfl
      · exact absurd h hx6
      · exfalso
        have a := in2 s6
        have b := in6 r2
        rcases fin4 (g r2 s6) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v2, u6] at a b
        exact rowConst v6 r2 1 (by decide) E2a (res6 r2 hc)
      · have a := in2 s6
        have b := in6 r2
        rcases fin4 (g r2 s6) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v2, u6] at a b
        · exact absurd (res2 s6 hc) (holdsCol u2 s6 3 _ hold6 (by simp [u2]))
        · exact res6 r2 hc
    rcases D4 with rfl | h | rfl
    · have a := R26 s4
      have b := in4 r2
      rcases fin4 (g r2 s4) with hc | hc | hc | hc <;> rw [hc] at a b <;> simp [v6, u4] at a b
      exact holdsCol u2 s4 0 _ hold4 (by simp [u2]) (res2 s4 hc)
    · exact hx4 h
    · have a := R26 s4
      rcases fin4 (g r2 s4) with hc | hc | hc | hc <;> rw [hc] at a <;> simp [v6] at a
      · exact holdsCol u2 s4 3 _ hold4 (by simp [u2]) (res2 s4 hc)
      · exact holdsRow v4 r2 1 _ hold2 (by simp [v4]) (res4 r2 hc)


/-! ### Theorem A′ for any outcomes -/

section General

variable {X : Type} [DecidableEq X]

/-- The labels 0, 1, 2, 3 of the outcomes t, u, v, w. -/
def lab (t u v : X) (x : X) : Fin 4 := if x = t then 0 else if x = u then 1 else if x = v then 2 else 3

omit [DecidableEq X] in
/-- Player 1 has a rational diagonal when, under orders read through the labels, no row is a
strict Nash strategy. -/
lemma rd1_of {g : A → B → X} {e : X → Fin 4} (he : Function.Injective e) {uu vv : Fin 4 → ℕ}
    (hu : Function.Injective uu) (hv : Function.Injective vv)
    (h : ∀ r, ¬ StrictNash1 (fun a b => e (g a b)) uu vv r) : RationalDiagonal1 g := by
  refine ⟨uu ∘ e, vv ∘ e, fun x y hxy => he (hu hxy), fun x y hxy => he (hv hxy), fun a => ?_⟩
  have := h a
  unfold StrictNash1 at this
  push Not at this
  exact this

omit [DecidableEq X] in
lemma rd2_of {g : A → B → X} {e : X → Fin 4} (he : Function.Injective e) {uu vv : Fin 4 → ℕ}
    (hu : Function.Injective uu) (hv : Function.Injective vv)
    (h : ∀ s, ¬ StrictNash2 (fun a b => e (g a b)) uu vv s) : RationalDiagonal2 g := by
  refine ⟨uu ∘ e, vv ∘ e, fun x y hxy => he (hu hxy), fun x y hxy => he (hv hxy), fun b => ?_⟩
  have := h b
  unfold StrictNash2 at this
  push Not at this
  exact this

/-- **Theorem A′.** Let a form have four outcomes t, u, v, w, with t occurring. Let player 2
force no outcome and player 1 not force t. Then one of the seven configurations of `core` works,
so some player has a rational diagonal. -/
theorem thmA' {g : A → B → X} {t u v w : X} (htu : t ≠ u) (htv : t ≠ v) (htw : t ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hcov : ∀ x, x = t ∨ x = u ∨ x = v ∨ x = w)
    (ht : ∃ r s, g r s = t) (h2 : ∀ x, ¬ ∃ s, ∀ r, g r s = x) (h1t : ¬ ∃ r, ∀ s, g r s = t) :
    RationalDiagonal1 g ∨ RationalDiagonal2 g := by
  set e := lab t u v with he_def
  have hval : e t = 0 ∧ e u = 1 ∧ e v = 2 ∧ e w = 3 := by
    simp [e, lab, htu.symm, htv.symm, htw.symm, huv.symm, huw.symm, hvw.symm]
  have hsurj : ∀ c : Fin 4, ∃ x, e x = c := fun c => by
    fin_cases c
    · exact ⟨t, hval.1⟩
    · exact ⟨u, hval.2.1⟩
    · exact ⟨v, hval.2.2.1⟩
    · exact ⟨w, hval.2.2.2⟩
  have he : Function.Injective e := by
    intro x y hxy
    obtain ⟨e0, e1, e2, e3⟩ := hval
    rcases hcov x with hx | hx | hx | hx <;> rcases hcov y with hy | hy | hy | hy <;>
      rw [hx, hy] at hxy ⊢ <;> simp [e0, e1, e2, e3] at hxy ⊢
  have h2' : ∀ c s, ∃ r, e (g r s) ≠ c := by
    intro c s
    obtain ⟨x, rfl⟩ := hsurj c
    by_contra hno
    push Not at hno
    exact h2 x ⟨s, fun r => he (hno r)⟩
  have h1t' : ∀ r, ∃ s, e (g r s) ≠ 0 := by
    intro r
    by_contra hno
    push Not at hno
    exact h1t ⟨r, fun s => he ((hno s).trans hval.1.symm)⟩
  have ht' : ∃ r s, e (g r s) = 0 := by
    obtain ⟨r, s, hrs⟩ := ht
    exact ⟨r, s, by rw [hrs, hval.1]⟩
  have i1 : Function.Injective u1 := by decide
  have i2 : Function.Injective u2 := by decide
  have i3 : Function.Injective u3 := by decide
  have i4 : Function.Injective u4 := by decide
  have i5 : Function.Injective u5 := by decide
  have i6 : Function.Injective u6 := by decide
  have i7 : Function.Injective u7 := by decide
  have j1 : Function.Injective v1 := by decide
  have j2 : Function.Injective v2 := by decide
  have j3 : Function.Injective v3 := by decide
  have j4 : Function.Injective v4 := by decide
  have j5 : Function.Injective v5 := by decide
  have j6 : Function.Injective v6 := by decide
  have j7 : Function.Injective v7 := by decide
  rcases core (fun a b => e (g a b)) h2' h1t' ht' with h | h | h | h | h | h | h
  · exact Or.inl (rd1_of he i1 j1 h)
  · exact Or.inl (rd1_of he i2 j2 h)
  · exact Or.inr (rd2_of he i3 j3 h)
  · exact Or.inr (rd2_of he i4 j4 h)
  · exact Or.inr (rd2_of he i5 j5 h)
  · exact Or.inr (rd2_of he i6 j6 h)
  · exact Or.inr (rd2_of he i7 j7 h)

/-- **The corollary for four outcomes**: a non-dictatorial form with four outcomes, all
occurring, and no common veto admits a rational diagonal for some player. -/
theorem veto_of_no_diagonal {g : A → B → X} {a b c d : X} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) (honto : ∀ x, ∃ r s, g r s = x)
    (hnd1 : ¬ ∀ x, ∃ r, ∀ s, g r s = x) (hnd2 : ¬ ∀ x, ∃ s, ∀ r, g r s = x)
    (h1 : ¬ RationalDiagonal1 g) (h2 : ¬ RationalDiagonal2 g) :
    ∃ x, (∃ r, ∀ s, g r s = x) ∧ ∃ s, ∀ r, g r s = x := by
  by_contra hveto
  have others : ∀ t : X, ∃ u v w : X, t ≠ u ∧ t ≠ v ∧ t ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ∀ x, x = t ∨ x = u ∨ x = v ∨ x = w := by
    intro t
    rcases hcov t with rfl | rfl | rfl | rfl
    · exact ⟨b, c, d, hab, hac, had, hbc, hbd, hcd, hcov⟩
    · exact ⟨a, c, d, hab.symm, hbc, hbd, hac, had, hcd, fun x => by
        rcases hcov x with e | e | e | e <;> tauto⟩
    · exact ⟨a, b, d, hac.symm, hbc.symm, hcd, hab, had, hbd, fun x => by
        rcases hcov x with e | e | e | e <;> tauto⟩
    · exact ⟨a, b, c, had.symm, hbd.symm, hcd.symm, hab, hac, hbc, fun x => by
        rcases hcov x with e | e | e | e <;> tauto⟩
  by_cases hf2 : ∀ x, ¬ ∃ s, ∀ r, g r s = x
  · push Not at hnd1
    obtain ⟨t, ht⟩ := hnd1
    obtain ⟨u, v, w, h1', h2', h3', h4', h5', h6', hc⟩ := others t
    rcases thmA' h1' h2' h3' h4' h5' h6' hc (honto t) hf2 (by push Not; exact ht) with h | h
    · exact h1 h
    · exact h2 h
  · -- player 2 forces some x, so player 1 forces nothing: exchange the players
    push Not at hf2
    obtain ⟨x, s, hs⟩ := hf2
    have hf1 : ∀ y, ¬ ∃ r, ∀ s, g r s = y := by
      rintro y ⟨r, hr⟩
      have hxy : x = y := (hs r).symm.trans (hr s)
      subst hxy
      exact hveto ⟨x, ⟨r, hr⟩, ⟨s, hs⟩⟩
    push Not at hnd2
    obtain ⟨t, ht⟩ := hnd2
    obtain ⟨u, v, w, h1', h2', h3', h4', h5', h6', hc⟩ := others t
    obtain ⟨r0, s0, e0⟩ := honto t
    rcases thmA' (g := transpose g) h1' h2' h3' h4' h5' h6' hc ⟨s0, r0, e0⟩ hf1
      (by push Not; exact ht) with h | h
    · exact h2 ((rd2_iff g).mpr h)
    · exact h1 ((rd2_iff (transpose g)).mp h)

end General

end FourOutcomes
