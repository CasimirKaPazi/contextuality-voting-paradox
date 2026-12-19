/-
  *Flat Squares: What a Product of Loops Keeps* (`notes/loops/flat-squares.md`), Section 5,
  Proposition 5 (a) and (b) for two participants, and Section 4, Proposition 4 (d), the
  bounds.

  Games of two participants with payoffs `u₁ u₂ : A → B → G` (from item 1 on with `G = ℝ`),
  the sums around squares `gameSq` of `Loops.FlatSquares`. A profile is a pair `(a, b)`, a path
  of profiles a list, and `walk` of `Loops.FlatSquares` sums over its consecutive pairs. A
  single change is a step `p → q` with `p.2 = q.2` (the first participant changes) or
  `p.1 = q.1` (the second does), `Single`; `stepGain` is the gain of the participant who
  changes, the first if `p.2 = q.2` and the second otherwise (where both coordinates agree
  the step does nothing and both readings give zero). The bound on the squares enters as a
  number `κ` with `|gameSq u₁ u₂ a a' b b'| ≤ κ` for all squares, not as a supremum.

  **Proposition 5 for two participants, with a function φ** (the case n = 2 of (b)). Fix
  `a₀`, `b₀` and let `phi a b = (u₁ a b₀ − u₁ a₀ b₀) + (u₂ a b − u₂ a b₀)`, the sum of the gains
  along the way from `(a₀, b₀)` that changes the first choice and then the second.
  * `gain₂_eq`: a change of the second participant gains exactly the change of `phi`.
  * `gain₁_eq`: a change `(a, b) → (a', b)` of the first gains the change of `phi` plus the
    square sum `gameSq u₁ u₂ a a' b b₀`, the square (a, b) → (a′, b) → (a′, b₀) → (a, b₀) →
    (a, b) that carries the change back to the context `b₀`.
  * `stepGain_sub_phi_le`: on a single change, gain and change of `phi` differ by at most `κ`.
  * `phi_lt_of_improves`, `not_closed_improving`: a path of single changes each gaining more
    than `κ` strictly raises `phi`, so no such path with at least one step returns to its
    start (`p :: (γ ++ [p])`, any `γ`). `improving_ends`: in a finite game, play by such
    changes ends, i.e. a path of them has no repeated profile and so at most `|A| |B|`
    profiles.

  **Proposition 5 (a), the sharper constant.** The alternating closed path through
  `a 0, …, a n` and `b 0, …, b n` (k = n + 1 pairs, 2k changes) is `altPath a b n`:
  (a₀, b₀) → (a₁, b₀) → (a₁, b₁) → … → (aₙ, bₙ) → (a₀, bₙ) → (a₀, b₀).
  * `walk_altPath`: its sum of gains is the sum of the k − 1 square sums
    `gameSq u₁ u₂ (a 0) (a (j+1)) (b j) (b (j+1))`, `j < n`, over any commutative group. These
    are the squares that the induction of the note removes one after the other; the identity
    is proved by that induction on `n`.
  * `two_mul_le_of_alt`: if every change of the path gains at least `g`, then
    `2 (n + 1) g ≤ n κ`.
  * `not_all_half_of_alt`: with `κ > 0`, not every change of the path gains `κ / 2` or more.
  The reduction of the note from any closed path of single changes to an alternating one
  (merging changes of the same participant that follow one another, dropping changes that do
  nothing) is not here; the statement is for alternating paths.

  **Proposition 4 (d), the bounds.** A finite type `V`, a lottery `π` (nonnegative, summing to
  one), maps `m n : V → V`, `f₁`, `f₂`, `f` the weights of the fixed points of `m`, of `n`
  and of both (`fixWeight`).
  * `fixWeight_lower`: `f₁ + f₂ − 1 ≤ f`; `fixWeight_le_left`, `fixWeight_le_right`:
    `f ≤ f₁`, `f ≤ f₂`; `fixWeight_sum_le_one`: without a common fixed point `f₁ + f₂ ≤ 1`.
  Only the bounds for the weight of an intersection are here: that these weights are the
  noncontextual fractions of the product and of each loop (the first part of the proof of
  (d)) is not, nor that the bounds are reached, nor (a), (b), (c), (e).
-/
module

public import Mathlib
public import Loops.FlatSquares

@[expose] public section

namespace FlatSquaresBound

open FlatSquares

variable {A B G : Type*} [AddCommGroup G]

/-! ### Single changes and their gains -/

/-- A single change: one of the two participants keeps the choice. -/
def Single (p q : A × B) : Prop := p.2 = q.2 ∨ p.1 = q.1

open Classical in
/-- The gain of the participant who changes at the step `p → q`: the first if the second
choice stays, the second otherwise. -/
noncomputable def stepGain (u₁ u₂ : A → B → G) (p q : A × B) : G :=
  if p.2 = q.2 then u₁ q.1 q.2 - u₁ p.1 p.2 else u₂ q.1 q.2 - u₂ p.1 p.2

lemma stepGain_fst (u₁ u₂ : A → B → G) (a a' : A) (b : B) :
    stepGain u₁ u₂ (a, b) (a', b) = u₁ a' b - u₁ a b := by
  simp [stepGain]

lemma stepGain_snd (u₁ u₂ : A → B → G) (a : A) (b b' : B) :
    stepGain u₁ u₂ (a, b) (a, b') = u₂ a b' - u₂ a b := by
  by_cases h : b = b'
  · subst h; simp [stepGain]
  · simp [stepGain, h]

/-! ### Proposition 5 with a function φ -/

/-- The sum of the gains along the way from `(a₀, b₀)` to `(a, b)` that changes the first
choice and then the second. -/
def phi (u₁ u₂ : A → B → G) (a₀ : A) (b₀ : B) (a : A) (b : B) : G :=
  (u₁ a b₀ - u₁ a₀ b₀) + (u₂ a b - u₂ a b₀)

/-- A change of the second participant gains exactly the change of `phi`. -/
theorem gain₂_eq (u₁ u₂ : A → B → G) (a₀ : A) (b₀ : B) (a : A) (b b' : B) :
    u₂ a b' - u₂ a b = phi u₁ u₂ a₀ b₀ a b' - phi u₁ u₂ a₀ b₀ a b := by
  simp only [phi]; abel

/-- A change of the first participant gains the change of `phi` plus the sum around the
square that carries it to the context `b₀`. -/
theorem gain₁_eq (u₁ u₂ : A → B → G) (a₀ : A) (b₀ : B) (a a' : A) (b : B) :
    u₁ a' b - u₁ a b =
      (phi u₁ u₂ a₀ b₀ a' b - phi u₁ u₂ a₀ b₀ a b) + gameSq u₁ u₂ a a' b b₀ := by
  simp only [phi, gameSq]; abel

/-- On a single change the gain and the change of `phi` differ by at most `κ`. -/
theorem stepGain_sub_phi_le (u₁ u₂ : A → B → ℝ) (κ : ℝ)
    (hκ : ∀ a a' b b', |gameSq u₁ u₂ a a' b b'| ≤ κ) (a₀ : A) (b₀ : B) {p q : A × B}
    (h : Single p q) :
    |stepGain u₁ u₂ p q - (phi u₁ u₂ a₀ b₀ q.1 q.2 - phi u₁ u₂ a₀ b₀ p.1 p.2)| ≤ κ := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  rcases h with h | h
  · simp only at h; subst h
    rw [stepGain_fst, gain₁_eq u₁ u₂ a₀ b₀, add_sub_cancel_left]
    exact hκ _ _ _ _
  · simp only at h; subst h
    rw [stepGain_snd, gain₂_eq u₁ u₂ a₀ b₀, sub_self, abs_zero]
    exact le_trans (abs_nonneg _) (hκ a a b b)

/-- A single change that gains more than `κ`. -/
def Improves (u₁ u₂ : A → B → ℝ) (κ : ℝ) (p q : A × B) : Prop :=
  Single p q ∧ κ < stepGain u₁ u₂ p q

/-- A change that gains more than `κ` strictly raises `phi`. -/
theorem phi_lt_of_improves (u₁ u₂ : A → B → ℝ) (κ : ℝ)
    (hκ : ∀ a a' b b', |gameSq u₁ u₂ a a' b b'| ≤ κ) (a₀ : A) (b₀ : B) {p q : A × B}
    (h : Improves u₁ u₂ κ p q) :
    phi u₁ u₂ a₀ b₀ p.1 p.2 < phi u₁ u₂ a₀ b₀ q.1 q.2 := by
  have := (abs_le.mp (stepGain_sub_phi_le u₁ u₂ κ hκ a₀ b₀ h.1)).2
  linarith [h.2]

lemma lt_last_of_isChain {α : Type*} (R : α → α → Prop) (φ : α → ℝ)
    (hR : ∀ x y, R x y → φ x < φ y) :
    ∀ (x : α) (l : List α) (y : α), (x :: (l ++ [y])).IsChain R → φ x < φ y
  | x, [], y, h => hR x y (List.isChain_pair.mp h)
  | x, z :: l, y, h => by
    rw [List.cons_append, List.isChain_cons_cons] at h
    exact (hR x z h.1).trans (lt_last_of_isChain R φ hR z l y h.2)

/-- **Proposition 5, two participants, with `phi`**: a path of single changes each gaining
more than `κ` cannot return to its start. -/
theorem not_closed_improving (u₁ u₂ : A → B → ℝ) (κ : ℝ)
    (hκ : ∀ a a' b b', |gameSq u₁ u₂ a a' b b'| ≤ κ) (p : A × B) (γ : List (A × B)) :
    ¬ (p :: (γ ++ [p])).IsChain (Improves u₁ u₂ κ) := by
  intro h
  have := lt_last_of_isChain _ (fun q => phi u₁ u₂ p.1 p.2 q.1 q.2)
    (fun x y hxy => phi_lt_of_improves u₁ u₂ κ hκ p.1 p.2 hxy) p γ p h
  exact lt_irrefl _ this

/-- So play by such changes ends: a path of them visits no profile twice, hence in a finite
game has at most `|A| |B|` profiles. -/
theorem improving_ends [Fintype A] [Fintype B] (u₁ u₂ : A → B → ℝ) (κ : ℝ)
    (hκ : ∀ a a' b b', |gameSq u₁ u₂ a a' b b'| ≤ κ) (l : List (A × B))
    (hl : l.IsChain (Improves u₁ u₂ κ)) : l.Nodup ∧ l.length ≤ Fintype.card A * Fintype.card B := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · cases l with
    | nil => simp
    | cons x _ => exact isEmptyElim x.1
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · cases l with
    | nil => simp
    | cons x _ => exact isEmptyElim x.2
  have hs : l.Pairwise (fun p q => phi u₁ u₂ a₀ b₀ p.1 p.2 < phi u₁ u₂ a₀ b₀ q.1 q.2) := by
    have hc : l.IsChain (fun p q => phi u₁ u₂ a₀ b₀ p.1 p.2 < phi u₁ u₂ a₀ b₀ q.1 q.2) :=
      hl.imp fun x y h => phi_lt_of_improves u₁ u₂ κ hκ a₀ b₀ h
    exact List.isChain_iff_pairwise.mp hc
  have hn : l.Nodup := hs.imp fun {_ _} h e => by subst e; exact lt_irrefl _ h
  refine ⟨hn, ?_⟩
  have := hn.length_le_card
  simpa [Fintype.card_prod] using this

/-! ### Proposition 5 (a): the alternating closed path -/

/-- The open alternating path (a₀, b₀) → (a₁, b₀) → (a₁, b₁) → … → (aₙ, bₙ). -/
def altOpen (a : ℕ → A) (b : ℕ → B) : ℕ → List (A × B)
  | 0 => [(a 0, b 0)]
  | n + 1 => altOpen a b n ++ [(a (n + 1), b n), (a (n + 1), b (n + 1))]

/-- The closed alternating path with `n + 1` pairs, closed by (aₙ, bₙ) → (a₀, bₙ) → (a₀, b₀). -/
def altPath (a : ℕ → A) (b : ℕ → B) (n : ℕ) : List (A × B) :=
  altOpen a b n ++ [(a 0, b n), (a 0, b 0)]

lemma altOpen_eq (a : ℕ → A) (b : ℕ → B) (n : ℕ) :
    ∃ l, altOpen a b n = l ++ [(a n, b n)] := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n => exact ⟨altOpen a b n ++ [(a (n + 1), b n)], by simp [altOpen]⟩

lemma walk_snoc {α : Type*} (g : α → α → G) :
    ∀ (l : List α) (x y : α), walk g ((l ++ [x]) ++ [y]) = walk g (l ++ [x]) + g x y
  | [], x, y => by simp [walk]
  | [z], x, y => by simp [walk]
  | z :: w :: l, x, y => by
    have := walk_snoc g (w :: l) x y
    simp only [List.cons_append] at this ⊢
    simp only [walk]; rw [this, add_assoc]

lemma walk_altOpen_succ (g : A × B → A × B → G) (a : ℕ → A) (b : ℕ → B) (n : ℕ) :
    walk g (altOpen a b (n + 1)) = walk g (altOpen a b n)
      + g (a n, b n) (a (n + 1), b n) + g (a (n + 1), b n) (a (n + 1), b (n + 1)) := by
  obtain ⟨l, hl⟩ := altOpen_eq a b n
  have e : altOpen a b (n + 1) =
      ((l ++ [(a n, b n)]) ++ [(a (n + 1), b n)]) ++ [(a (n + 1), b (n + 1))] := by
    simp [altOpen, hl]
  rw [e, walk_snoc, walk_snoc, hl]

lemma walk_altPath_eq (g : A × B → A × B → G) (a : ℕ → A) (b : ℕ → B) (n : ℕ) :
    walk g (altPath a b n) = walk g (altOpen a b n)
      + g (a n, b n) (a 0, b n) + g (a 0, b n) (a 0, b 0) := by
  obtain ⟨l, hl⟩ := altOpen_eq a b n
  have e : altPath a b n = ((l ++ [(a n, b n)]) ++ [(a 0, b n)]) ++ [(a 0, b 0)] := by
    simp [altPath, hl]
  rw [e, walk_snoc, walk_snoc, hl]

/-- **Proposition 5 (a), the identity**: the sum of the gains around the alternating closed
path with `n + 1` pairs is the sum of `n` square sums. -/
theorem walk_altPath (u₁ u₂ : A → B → G) (a : ℕ → A) (b : ℕ → B) (n : ℕ) :
    walk (stepGain u₁ u₂) (altPath a b n) =
      ∑ j ∈ Finset.range n, gameSq u₁ u₂ (a 0) (a (j + 1)) (b j) (b (j + 1)) := by
  induction n with
  | zero =>
    simp [altPath, altOpen, walk, stepGain_fst]
  | succ n ih =>
    rw [walk_altPath_eq, walk_altOpen_succ, Finset.sum_range_succ, ← ih, walk_altPath_eq]
    simp only [stepGain_fst, stepGain_snd, gameSq]
    abel

lemma length_altOpen (a : ℕ → A) (b : ℕ → B) (n : ℕ) : (altOpen a b n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [altOpen, ih]; ring

lemma length_altPath (a : ℕ → A) (b : ℕ → B) (n : ℕ) : (altPath a b n).length = 2 * n + 3 := by
  simp [altPath, length_altOpen]

lemma walk_ge {α : Type*} (h : α → α → ℝ) (g : ℝ) :
    ∀ l : List α, l ≠ [] → l.IsChain (fun p q => g ≤ h p q) →
      ((l.length : ℝ) - 1) * g ≤ walk h l
  | [], h0, _ => absurd rfl h0
  | [_], _, _ => by simp [walk]
  | x :: y :: l, _, hc => by
    rw [List.isChain_cons_cons] at hc
    have := walk_ge h g (y :: l) (List.cons_ne_nil _ _) hc.2
    simp only [walk, List.length_cons, Nat.cast_add, Nat.cast_one] at this ⊢
    nlinarith [hc.1]

/-- **Proposition 5 (a)**: if every change of the alternating closed path with `n + 1` pairs
gains at least `g`, then `2 (n + 1) g ≤ n κ`. -/
theorem two_mul_le_of_alt (u₁ u₂ : A → B → ℝ) (κ : ℝ)
    (hκ : ∀ a a' b b', |gameSq u₁ u₂ a a' b b'| ≤ κ) (a : ℕ → A) (b : ℕ → B) (n : ℕ) (g : ℝ)
    (hg : (altPath a b n).IsChain (fun p q => g ≤ stepGain u₁ u₂ p q)) :
    2 * ((n : ℝ) + 1) * g ≤ n * κ := by
  have h1 := walk_ge (stepGain u₁ u₂) g _ (by simp [altPath]) hg
  rw [length_altPath, walk_altPath] at h1
  have h2 : ∑ j ∈ Finset.range n, gameSq u₁ u₂ (a 0) (a (j + 1)) (b j) (b (j + 1)) ≤
      ∑ _j ∈ Finset.range n, κ :=
    Finset.sum_le_sum fun j _ => (abs_le.mp (hκ _ _ _ _)).2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h1
  linarith

/-- **Proposition 5 (a)**: with `κ > 0`, some change of the alternating closed path gains less
than `κ / 2`. -/
theorem not_all_half_of_alt (u₁ u₂ : A → B → ℝ) (κ : ℝ)
    (hκ : ∀ a a' b b', |gameSq u₁ u₂ a a' b b'| ≤ κ) (hpos : 0 < κ) (a : ℕ → A) (b : ℕ → B)
    (n : ℕ) : ¬ (altPath a b n).IsChain (fun p q => κ / 2 ≤ stepGain u₁ u₂ p q) := by
  intro h
  have := two_mul_le_of_alt u₁ u₂ κ hκ a b n (κ / 2) h
  nlinarith

/-! ### Proposition 4 (d): the bounds -/

section Fix

variable {V : Type*} [Fintype V]

/-- The weight under `π` of the values with property `P`. -/
noncomputable def fixWeight (π : V → ℝ) (P : V → Prop) : ℝ :=
  open Classical in ∑ x, if P x then π x else 0

variable (π : V → ℝ) (m n : V → V)

/-- `f₁ + f₂ − 1 ≤ f`. -/
theorem fixWeight_lower (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) :
    fixWeight π (fun x => m x = x) + fixWeight π (fun x => n x = x) - 1 ≤
      fixWeight π (fun x => m x = x ∧ n x = x) := by
  classical
  have : fixWeight π (fun x => m x = x) + fixWeight π (fun x => n x = x)
      - fixWeight π (fun x => m x = x ∧ n x = x) ≤ ∑ x, π x := by
    simp only [fixWeight, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := hπ x
    split_ifs <;> simp_all
  linarith

/-- `f ≤ f₁`. -/
theorem fixWeight_le_left (hπ : ∀ x, 0 ≤ π x) :
    fixWeight π (fun x => m x = x ∧ n x = x) ≤ fixWeight π (fun x => m x = x) := by
  classical
  simp only [fixWeight]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hπ x
  split_ifs <;> simp_all

/-- `f ≤ f₂`. -/
theorem fixWeight_le_right (hπ : ∀ x, 0 ≤ π x) :
    fixWeight π (fun x => m x = x ∧ n x = x) ≤ fixWeight π (fun x => n x = x) := by
  classical
  simp only [fixWeight]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hπ x
  split_ifs <;> simp_all

/-- Without a common fixed point, `f₁ + f₂ ≤ 1`. -/
theorem fixWeight_sum_le_one (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1)
    (hno : ∀ x, ¬ (m x = x ∧ n x = x)) :
    fixWeight π (fun x => m x = x) + fixWeight π (fun x => n x = x) ≤ 1 := by
  have h0 : fixWeight π (fun x => m x = x ∧ n x = x) = 0 := by
    classical
    simp only [fixWeight]
    exact Finset.sum_eq_zero fun x _ => by split_ifs with h; exacts [absurd h (hno x), rfl]
  linarith [fixWeight_lower π m n hπ h1]

end Fix

end FlatSquaresBound
