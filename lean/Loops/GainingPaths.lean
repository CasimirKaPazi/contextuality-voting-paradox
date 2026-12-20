/-
  Changes that cannot go around: *Flat Squares: What a Product of Loops Keeps* (`notes/loops/flat-squares.md`,
  Section 5, Proposition 5), for any path of single changes and any number of participants.

  A square is a profile with a change of one participant and a change of another; its sum adds up the gains around
  it (`gameSq` in `Loops/FlatSquares.lean` for two participants, `square` here). κ bounds the size of these sums.

  * `two_no_return`: Proposition 5 (a). In a game of two participants a path of changes that each gain at least g,
    with 0 < g and κ ≤ 2g, does not return. So a closed path has a change that gains less than κ/2.
    `two_ends`: with finitely many profiles play by such changes ends.
  * `phi_step`: for n participants, a change of one of them that gains d raises the function φ of the note by at
    least d − (n − 1)κ.
  * `many_no_return`, `many_ends`: Proposition 5 (b). Changes that each gain more than (n − 1)κ do not return, and
    with finitely many profiles they end.

  The proof of (a) does not first reduce the path to an alternating one. With the start (a₀, b₀), let D(a, b) be
  the gain of the first from a₀ to a at b₀ plus the gain of the second from b₀ to b at a. A change of the second
  moves D by its gain. Changes of the first that follow one another are one change, and move D by its gain up to
  one square, exactly so at b₀. So D ≥ g after every change of the second, and D > 0 whenever the path is at b₀.
-/
module

public import Mathlib
public import Loops.FlatSquares

@[expose] public section

open Finset Function

namespace GainingPaths

/-! ### Two participants -/

section Two

variable {A B : Type*} {u₁ u₂ : A → B → ℝ} {κ g : ℝ}

/-- A change of one participant who gains at least g. -/
def Step (u₁ u₂ : A → B → ℝ) (g : ℝ) (s t : A × B) : Prop :=
  (t.2 = s.2 ∧ g ≤ u₁ t.1 s.2 - u₁ s.1 s.2) ∨ (t.1 = s.1 ∧ g ≤ u₂ s.1 t.2 - u₂ s.1 s.2)

/-- The gain of the first at b₀ and then of the second. -/
def D (u₁ u₂ : A → B → ℝ) (a₀ : A) (b₀ : B) (a : A) (b : B) : ℝ :=
  (u₁ a b₀ - u₁ a₀ b₀) + (u₂ a b - u₂ a b₀)

/-- After a change of the second D is at least g; after one of the first, the changes of the first that have
just followed one another gain at least g together, and they began at the start or where D was at least g. -/
def Inv (u₁ u₂ : A → B → ℝ) (g : ℝ) (a₀ : A) (b₀ : B) (s : A × B) : Prop :=
  g ≤ D u₁ u₂ a₀ b₀ s.1 s.2 ∨ ∃ a₁, g ≤ u₁ s.1 s.2 - u₁ a₁ s.2 ∧
    (g ≤ D u₁ u₂ a₀ b₀ a₁ s.2 ∨ (s.2 = b₀ ∧ a₁ = a₀))

lemma inv_step (hg : 0 < g) (hκ : ∀ a a' b b', |FlatSquares.gameSq u₁ u₂ a a' b b'| ≤ κ)
    (hgκ : κ ≤ 2 * g) {a₀ : A} {b₀ : B} {s t : A × B} (hs : Inv u₁ u₂ g a₀ b₀ s)
    (h : Step u₁ u₂ g s t) : Inv u₁ u₂ g a₀ b₀ t := by
  obtain ⟨a, b⟩ := s
  obtain ⟨a', b'⟩ := t
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> subst h1
  · rcases hs with hs | ⟨a₁, h3, h4⟩
    · exact Or.inr ⟨a, h2, Or.inl hs⟩
    · refine Or.inr ⟨a₁, ?_, h4⟩
      dsimp only at h3 ⊢; linarith
  · left
    have e : D u₁ u₂ a₀ b₀ a' b' = D u₁ u₂ a₀ b₀ a' b + (u₂ a' b' - u₂ a' b) := by unfold D; ring
    dsimp only
    rw [e]
    rcases hs with hs | ⟨a₁, h3, h4 | ⟨h4, h5⟩⟩
    · dsimp only at hs; linarith
    · have h6 := (abs_le.1 (hκ a₁ a' b₀ b)).1
      have h7 := (abs_le.1 (hκ a₁ a' b₀ b)).2
      unfold FlatSquares.gameSq at h6 h7
      unfold D at h4 ⊢
      dsimp only at h3 h4
      linarith
    · dsimp only at h3 h4
      subst h4; subst h5
      unfold D; linarith

/-- **Proposition 5 (a)**: changes that each gain at least g ≥ κ/2 do not return. -/
theorem two_no_return (hg : 0 < g) (hκ : ∀ a a' b b', |FlatSquares.gameSq u₁ u₂ a a' b b'| ≤ κ)
    (hgκ : κ ≤ 2 * g) (s : A × B) : ¬ Relation.TransGen (Step u₁ u₂ g) s s := by
  intro h
  have key : ∀ t, Relation.TransGen (Step u₁ u₂ g) s t → Inv u₁ u₂ g s.1 s.2 t := by
    intro t ht
    induction ht with
    | single h1 =>
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨s.1, by rw [h1]; exact h2, Or.inr ⟨h1, rfl⟩⟩
      · left; unfold D; rw [h1]; linarith
    | tail _ h1 ih => exact inv_step hg hκ hgκ ih h1
  rcases key s h with h1 | ⟨a₁, h1, h2 | ⟨-, h2⟩⟩
  · unfold D at h1; linarith
  · unfold D at h2; linarith
  · rw [h2] at h1; linarith

end Two

/-- A relation that does not return leads nowhere for ever on a finite set. -/
lemma ends {P : Type*} [Finite P] {r : P → P → Prop} (h : ∀ s, ¬ Relation.TransGen r s s) :
    ¬ ∃ f : ℕ → P, ∀ k, r (f k) (f (k + 1)) := by
  rintro ⟨f, hf⟩
  have lt : ∀ i j, i < j → Relation.TransGen r (f i) (f j) := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact .single (hf i)
    | succ j _ ih => exact ih.tail (hf j)
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with h1 | h1
  · have := lt i j h1; rw [← e] at this; exact h _ this
  · have := lt j i h1; rw [e] at this; exact h _ this

/-- Play by changes that each gain at least κ/2 ends. -/
theorem two_ends {A B : Type*} [Finite A] [Finite B] {u₁ u₂ : A → B → ℝ} {κ g : ℝ} (hg : 0 < g)
    (hκ : ∀ a a' b b', |FlatSquares.gameSq u₁ u₂ a a' b b'| ≤ κ) (hgκ : κ ≤ 2 * g) :
    ¬ ∃ f : ℕ → A × B, ∀ k, Step u₁ u₂ g (f k) (f (k + 1)) :=
  ends (two_no_return hg hκ hgκ)

/-! ### Any number of participants -/

section Many

variable {n : ℕ} {V : Fin n → Type*} (u : Fin n → (∀ i, V i) → ℝ)

/-- What i gains by the change to v. -/
def gain (i : Fin n) (s : ∀ i, V i) (v : V i) : ℝ := u i (update s i v) - u i s

/-- The sum of the gains around the square of a change of i to v and a change of j to w. -/
def square (i j : Fin n) (s : ∀ i, V i) (v : V i) (w : V j) : ℝ :=
  gain u i s v + gain u j (update s i v) w - gain u i (update s j w) v - gain u j s w

/-- The first k participants as in s, the others as in o. -/
def mix (o s : ∀ i, V i) (k : ℕ) : ∀ i, V i := fun i => if i.val < k then s i else o i

/-- The gains of the first k participants on the way from o to s, one after the other. -/
def phi (o s : ∀ i, V i) : ℕ → ℝ
  | 0 => 0
  | k + 1 => phi o s k + if h : k < n then u ⟨k, h⟩ (mix o s (k + 1)) - u ⟨k, h⟩ (mix o s k) else 0

variable {u}

lemma mix_update_le (o s : ∀ i, V i) (i : Fin n) (v : V i) {k : ℕ} (hk : k ≤ i.val) :
    mix o (update s i v) k = mix o s k := by
  funext j
  unfold mix
  split_ifs with h
  · exact update_of_ne (fun e => by rw [e] at h; omega) _ _
  · rfl

lemma mix_update_lt (o s : ∀ i, V i) (i : Fin n) (v : V i) {k : ℕ} (hk : i.val < k) :
    mix o (update s i v) k = update (mix o s k) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [mix, hk]
  · rw [update_of_ne hj]
    unfold mix
    rw [update_of_ne hj]

lemma mix_succ (o s : ∀ i, V i) (j : Fin n) : mix o s (j.val + 1) = update (mix o s j.val) j (s j) := by
  funext l
  by_cases hl : l = j
  · subst hl; simp [mix]
  · rw [update_of_ne hl]
    have : l.val ≠ j.val := fun e => hl (Fin.ext e)
    unfold mix
    by_cases h : l.val < j.val
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma mix_all (o s : ∀ i, V i) : mix o s n = s := by
  funext i; simp [mix]

/-- A change of i moves φ by its gain, up to one square for every later participant. -/
lemma phi_partial {κ : ℝ} (hκ : ∀ i j, i ≠ j → ∀ s v w, |square u i j s v w| ≤ κ) (o s : ∀ i, V i)
    (i : Fin n) (v : V i) (k : ℕ) (hk : k ≤ n) :
    (k ≤ i.val → phi u o (update s i v) k = phi u o s k) ∧
      (i.val < k → gain u i (mix o s k) v - ((k : ℝ) - 1 - i.val) * κ ≤
        phi u o (update s i v) k - phi u o s k) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have hkn : k < n := hk
    obtain ⟨ih1, ih2⟩ := ih hkn.le
    simp only [phi, dite_eq_left hkn]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ih1 (by omega), mix_update_le _ _ _ _ h, mix_update_le _ _ _ _ (by omega)]
    · rcases Nat.lt_or_ge i.val k with h1 | h1
      · have h2 := ih2 h1
        rw [mix_update_lt _ _ _ _ h, mix_update_lt _ _ _ _ h1]
        have hne : i ≠ ⟨k, hkn⟩ := fun e => by rw [e] at h1; exact absurd h1 (lt_irrefl k)
        have e := mix_succ o s ⟨k, hkn⟩
        dsimp only at e
        have h3 := (abs_le.1 (hκ i ⟨k, hkn⟩ hne (mix o s k) v (s ⟨k, hkn⟩))).1
        unfold square at h3
        rw [← e] at h3
        have h4 : gain u ⟨k, hkn⟩ (update (mix o s k) i v) (s ⟨k, hkn⟩) =
            u ⟨k, hkn⟩ (update (mix o s (k + 1)) i v) - u ⟨k, hkn⟩ (update (mix o s k) i v) := by
          unfold gain; rw [e, update_comm hne]
        have h5 : gain u ⟨k, hkn⟩ (mix o s k) (s ⟨k, hkn⟩) =
            u ⟨k, hkn⟩ (mix o s (k + 1)) - u ⟨k, hkn⟩ (mix o s k) := by
          unfold gain; rw [e]
        rw [h4, h5] at h3
        push_cast
        linarith
      · have hki : k = i.val := by omega
        subst hki
        rw [ih1 le_rfl, mix_update_le _ _ _ _ le_rfl, mix_update_lt _ _ _ _ h]
        unfold gain
        push_cast
        linarith

/-- **The function φ of the note**: a change of i raises it by its gain less at most (n − 1)κ. -/
theorem phi_step {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ i j, i ≠ j → ∀ s v w, |square u i j s v w| ≤ κ)
    (o s : ∀ i, V i) (i : Fin n) (v : V i) :
    gain u i s v - ((n : ℝ) - 1) * κ ≤ phi u o (update s i v) n - phi u o s n := by
  have h := (phi_partial hκ o s i v n le_rfl).2 i.isLt
  rw [mix_all] at h
  have : 0 ≤ (i.val : ℝ) * κ := by positivity
  linarith

/-- **Proposition 5 (b)**: changes that each gain more than (n − 1)κ do not return. -/
theorem many_no_return {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ i j, i ≠ j → ∀ s v w, |square u i j s v w| ≤ κ)
    (s : ∀ i, V i) :
    ¬ Relation.TransGen (fun s t => ∃ i v, t = update s i v ∧ ((n : ℝ) - 1) * κ < gain u i s v) s s := by
  intro h
  have key : ∀ t, Relation.TransGen
      (fun s t => ∃ i v, t = update s i v ∧ ((n : ℝ) - 1) * κ < gain u i s v) s t →
      phi u s s n < phi u s t n := by
    intro t ht
    induction ht with
    | single h1 =>
      obtain ⟨i, v, rfl, h2⟩ := h1
      linarith [phi_step hκ0 hκ s s i v]
    | @tail b _ _ h1 ih =>
      obtain ⟨i, v, rfl, h2⟩ := h1
      exact ih.trans (by linarith [phi_step hκ0 hκ s b i v])
  exact lt_irrefl _ (key s h)

/-- With finitely many profiles play by such changes ends. -/
theorem many_ends [∀ i, Finite (V i)] {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ i j, i ≠ j → ∀ s v w, |square u i j s v w| ≤ κ) :
    ¬ ∃ f : ℕ → ∀ i, V i, ∀ k, ∃ i v, f (k + 1) = update (f k) i v ∧
      ((n : ℝ) - 1) * κ < gain u i (f k) v :=
  ends (many_no_return hκ0 hκ)

end Many

end GainingPaths
