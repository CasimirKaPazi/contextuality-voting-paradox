module

public import Mathlib

@[expose] public section

/-!
# Arrow's scenario with the voters treated alike, from the profiles

Proposition 19 (a) of *More than Loops* (`notes/loops/more-than-loops.md`). `MoreThanLoops.alike_two`
and `alike_three` start from the bounds of certain profiles; here the bounds are those of all profiles
of rankings, and the profiles that decide are given.

The three alternatives are `0, 1, 2`, and the pairs are taken round the loop, `i` against `i + 1`. A
profile gives every voter a ranking (`r v i` is the place of `i`), and `cnt r i` is the number of
voters who rank `i` above `i + 1`. The result on a pair depends only on that number: `val i k` is the
value for `i` against `i + 1` if `k` voters rank it so, one if all do and minus one if nobody does. The
bound of a profile is that the three values add up to between minus one and one (`Alike`).

* `exists_ranking`, `exists_profile`: every pattern of answers round the loop that is not constant is
  that of a ranking, so every profile of such patterns is one of rankings.
* `two_alike`: for two voters the value of a split vote is zero on every pair.
* `three_alike`: for three voters the value of two against one is the same `s` on every pair, with
  `0 ≤ s ≤ 1 / 3`, and that of one against two is `-s`.
* `no_whole_two`, `no_whole_three`: so no rule with the values one and minus one meets the bounds.

That every value lies between minus one and one, which the note assumes, is not used.
-/

namespace ArrowAlike

open Finset

variable {n : ℕ}

/-- The number of voters who rank `i` above `i + 1`. -/
def cnt (r : Fin n → Equiv.Perm (Fin 3)) (i : Fin 3) : ℕ := #{v | r v i < r v (i + 1)}

/-- Values that depend on the numbers only and meet the bounds of all profiles of `n` voters. -/
structure Alike (n : ℕ) (val : Fin 3 → ℕ → ℝ) : Prop where
  all : ∀ i, val i n = 1
  none : ∀ i, val i 0 = -1
  le : ∀ r : Fin n → Equiv.Perm (Fin 3), ∑ i, val i (cnt r i) ≤ 1
  ge : ∀ r : Fin n → Equiv.Perm (Fin 3), -1 ≤ ∑ i, val i (cnt r i)

/-- Every pattern of answers round the loop that is not constant is that of a ranking. -/
theorem exists_ranking : ∀ p : Fin 3 → Bool, ¬(p 0 = p 1 ∧ p 1 = p 2) →
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, decide (σ i < σ (i + 1)) = p i := by decide

theorem exists_profile (p : Fin n → Fin 3 → Bool) (hp : ∀ v, ¬(p v 0 = p v 1 ∧ p v 1 = p v 2)) :
    ∃ r : Fin n → Equiv.Perm (Fin 3), ∀ i, cnt r i = #{v | p v i = true} := by
  choose r hr using fun v => exists_ranking (p v) (hp v)
  refine ⟨r, fun i => ?_⟩
  unfold cnt
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, ← hr v i, decide_eq_true_eq]

/-- The bounds of a profile given by its patterns. -/
lemma bounds {val : Fin 3 → ℕ → ℝ} (h : Alike n val) (p : Fin n → Fin 3 → Bool)
    (hp : ∀ v, ¬(p v 0 = p v 1 ∧ p v 1 = p v 2)) {a b c : ℕ} (ha : #{v | p v 0 = true} = a)
    (hb : #{v | p v 1 = true} = b) (hc : #{v | p v 2 = true} = c) :
    -1 ≤ val 0 a + val 1 b + val 2 c ∧ val 0 a + val 1 b + val 2 c ≤ 1 := by
  obtain ⟨r, hr⟩ := exists_profile p hp
  have h1 := h.ge r
  have h2 := h.le r
  rw [Fin.sum_univ_three, hr, hr, hr, ha, hb, hc] at h1 h2
  exact ⟨h1, h2⟩

/-- **Proposition 19 (a), two voters.** -/
theorem two_alike {val : Fin 3 → ℕ → ℝ} (h : Alike 2 val) : ∀ i, val i 1 = 0 := by
  have t := h.all
  have z := h.none
  have a1 := (bounds h ![![true, true, false], ![false, true, true]] (by decide)
    (a := 1) (b := 2) (c := 1) (by decide) (by decide) (by decide)).2
  have a2 := (bounds h ![![true, false, false], ![false, false, true]] (by decide)
    (a := 1) (b := 0) (c := 1) (by decide) (by decide) (by decide)).1
  have b1 := (bounds h ![![true, true, false], ![true, false, true]] (by decide)
    (a := 2) (b := 1) (c := 1) (by decide) (by decide) (by decide)).2
  have b2 := (bounds h ![![false, true, false], ![false, false, true]] (by decide)
    (a := 0) (b := 1) (c := 1) (by decide) (by decide) (by decide)).1
  have c1 := (bounds h ![![true, false, true], ![false, true, true]] (by decide)
    (a := 1) (b := 1) (c := 2) (by decide) (by decide) (by decide)).2
  have c2 := (bounds h ![![true, false, false], ![false, true, false]] (by decide)
    (a := 1) (b := 1) (c := 0) (by decide) (by decide) (by decide)).1
  rw [t] at a1 b1 c1
  rw [z] at a2 b2 c2
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- **Proposition 19 (a), three voters.** -/
theorem three_alike {val : Fin 3 → ℕ → ℝ} (h : Alike 3 val) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 3 ∧ ∀ i, val i 2 = s ∧ val i 1 = -s := by
  have t := h.all
  have z := h.none
  -- two voters for one pair and one for another, with the third pair settled either way
  have a1 := (bounds h ![![true, false, true], ![true, false, true], ![false, true, true]]
    (by decide) (a := 2) (b := 1) (c := 3) (by decide) (by decide) (by decide)).2
  have a2 := (bounds h ![![true, false, false], ![true, false, false], ![false, true, false]]
    (by decide) (a := 2) (b := 1) (c := 0) (by decide) (by decide) (by decide)).1
  have b1 := (bounds h ![![false, true, true], ![false, true, true], ![true, false, true]]
    (by decide) (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)).2
  have b2 := (bounds h ![![false, true, false], ![false, true, false], ![true, false, false]]
    (by decide) (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)).1
  have c1 := (bounds h ![![true, true, false], ![true, true, false], ![true, false, true]]
    (by decide) (a := 3) (b := 2) (c := 1) (by decide) (by decide) (by decide)).2
  have c2 := (bounds h ![![false, true, false], ![false, true, false], ![false, false, true]]
    (by decide) (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)).1
  have d1 := (bounds h ![![true, false, true], ![true, false, true], ![true, true, false]]
    (by decide) (a := 3) (b := 1) (c := 2) (by decide) (by decide) (by decide)).2
  have d2 := (bounds h ![![false, false, true], ![false, false, true], ![false, true, false]]
    (by decide) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)).1
  have e1 := (bounds h ![![true, true, false], ![true, true, false], ![false, true, true]]
    (by decide) (a := 2) (b := 3) (c := 1) (by decide) (by decide) (by decide)).2
  have e2 := (bounds h ![![true, false, false], ![true, false, false], ![false, false, true]]
    (by decide) (a := 2) (b := 0) (c := 1) (by decide) (by decide) (by decide)).1
  -- the cycle, and one voter each for two pairs with the third settled
  have f1 := (bounds h ![![true, true, false], ![false, true, true], ![true, false, true]]
    (by decide) (a := 2) (b := 2) (c := 2) (by decide) (by decide) (by decide)).2
  have g1 := (bounds h ![![true, false, true], ![false, true, true], ![false, false, true]]
    (by decide) (a := 1) (b := 1) (c := 3) (by decide) (by decide) (by decide)).2
  rw [t] at a1 b1 c1 d1 e1 g1
  rw [z] at a2 b2 c2 d2 e2
  refine ⟨val 0 2, by linarith, by linarith, fun i => ?_⟩
  have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi i with rfl | rfl | rfl
  · exact ⟨rfl, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- No rule for two voters has the values one and minus one only. -/
theorem no_whole_two {val : Fin 3 → ℕ → ℝ} (h : Alike 2 val) :
    ¬∀ i k, val i k = 1 ∨ val i k = -1 := fun hw => by
  have := two_alike h 0
  rcases hw 0 1 with h1 | h1 <;> linarith

/-- No rule for three voters has the values one and minus one only. -/
theorem no_whole_three {val : Fin 3 → ℕ → ℝ} (h : Alike 3 val) :
    ¬∀ i k, val i k = 1 ∨ val i k = -1 := fun hw => by
  obtain ⟨s, h0, h1, hs⟩ := three_alike h
  have := (hs 0).1
  rcases hw 0 2 with h2 | h2 <;> linarith

end ArrowAlike
