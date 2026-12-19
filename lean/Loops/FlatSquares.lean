/-
  *Flat Squares: What a Product of Loops Keeps* (`notes/loops/flat-squares.md`), Sections 1
  and 2, for two factors; and *The Three Parts of a Game*
  (`notes/alignment/three-parts-of-a-game.md`), Section 6, Proposition 8 (b).

  Two factors, points `a : A` and `b : B` (any types), numbers in an additive commutative
  group `G`. A step of the first factor from `a` to `a'` in the context `b` carries
  `f₁ a a' b`, a step of the second from `b` to `b'` in the context `a` carries `f₂ b b' a`.
  The step back is not assumed to carry the negative: the square sum is written with the two
  backward steps as negatives,

    `sq f₁ f₂ a a' b b' = f₁ a a' b + f₂ b b' a' − f₁ a a' b' − f₂ b b' a`,

  the sum over (a, b) → (a′, b) → (a′, b′) → (a, b′) → (a, b) of the note. A path in one
  factor is a list of points, `walk g l` the sum of `g` over its consecutive pairs, and the
  closed path through `a₀` and then the points of `γ` is `loop a₀ γ = a₀ :: γ ++ [a₀]`;
  `total f₁ a₀ γ b` is its total in the context `b`.

  * `strip`: **Proposition 1**. `total f₁ a₀ γ b − total f₁ a₀ γ b'` is the sum of the square
    sums over the steps of the loop and the step `b → b'`. It is an identity: no edges, no
    antisymmetry.
  * `total_eq_of_flat`: **Proposition 2 (a)** relative to graphs. Edges are relations `R₁` on
    `A` and `R₂` on `B`; if the squares made of an `R₁`-edge and an `R₂`-edge are flat, the
    total of a loop along `R₁`-edges is the same in any two contexts joined by a path of
    `R₂`-edges (`Relation.ReflTransGen R₂`). `total_const_of_flat`: with every pair an edge,
    the total does not depend on the context at all.
  * `exists_potential_iff`: **Proposition 2 (c)** for two factors with every pair an edge, in
    the form needed for games. The steps are differences of one function on the places,
    `f₁ a a' b = φ a' b − φ a b` and `f₂ b b' a = φ a b' − φ a b`, exactly when the squares
    are flat and within each factor the steps add up (`f₁ a a' b + f₁ a' a'' b = f₁ a a'' b`,
    likewise `f₂`). Additivity is the form taken here of "the total of every closed path in
    every factor is zero" when every pair is an edge (it says that the triangles have total
    zero, which with every pair an edge is equivalent); the general statement (c) for paths
    in connected graphs is not here.
  * `game_potential_iff`: the case of games of two participants, the criterion of Monderer
    and Shapley. With payoffs `u₁ u₂ : A → B → G` and the gains of single changes as steps,
    the game has a potential exactly when every sum around a square (`gameSq`) is zero.

  Proposition 8 (b) of *The Three Parts of a Game*: finite `A` and `B`, real payoffs, and a
  standpoint `μ` on `A`, `ν` on `B`, each summing to one (positivity is not used). `Ahat` and
  `Bhat` are the payoffs less the parts without strategic effect, and
  `F a b = −½ Σ_{a′, b′} μ a′ ν b′ K(a, a′; b, b′)` with `K = gameSq`.

  * `F_eq`: F is ½(Â − Σ_{b′} ν(b′) Â(a, b′) − B̂ + Σ_{a′} μ(a′) B̂(a′, b)), the computation in
    the proof of the note.
  * `F_mean_left`, `F_mean_right`: F has mean zero over `a` under `μ` and over `b` under `ν`.
  * `rest_potential`: the game (Â − F, B̂ + F) has the potential
    φ = ½(Â + B̂) + ½ Σ_{b′} ν(b′) Â(a, b′) + ½ Σ_{a′} μ(a′) B̂(a′, b) of the note, exactly
    (the terms that depend on the other's choice alone, which the note allows, are not
    needed for the gains).
  So (F, −F) is a part that adds up to zero, against the standpoint pays every choice alike
  (its means vanish), and leaves a game with a potential. That this is *the* harmonic part,
  i.e. the uniqueness of the division, is not here, nor are (a), (c), (d), (e) of
  Proposition 8 and the case of three or more participants.

  The games of `Alignment.GameParts` give all sides one set of options; here the two
  participants have choices of different types, so the encoding is a separate one.
-/
module

public import Mathlib

@[expose] public section

namespace FlatSquares

variable {A B G : Type*} [AddCommGroup G]

/-! ### Paths, loops and squares -/

/-- The sum of `g` over the consecutive pairs of a list of points. -/
def walk (g : A → A → G) : List A → G
  | a :: a' :: l => g a a' + walk g (a' :: l)
  | _ => 0

/-- The closed path that starts at `a₀`, passes through the points of `γ` and returns. -/
def loop (a₀ : A) (γ : List A) : List A := a₀ :: (γ ++ [a₀])

/-- The total of the closed path `loop a₀ γ` of the first factor in the context `b`. -/
def total (f₁ : A → A → B → G) (a₀ : A) (γ : List A) (b : B) : G :=
  walk (fun a a' => f₁ a a' b) (loop a₀ γ)

/-- The sum around the square (a, b) → (a′, b) → (a′, b′) → (a, b′) → (a, b), the two steps
back counted as negatives of the steps forward. -/
def sq (f₁ : A → A → B → G) (f₂ : B → B → A → G) (a a' : A) (b b' : B) : G :=
  f₁ a a' b + f₂ b b' a' - f₁ a a' b' - f₂ b b' a

lemma walk_add (g h : A → A → G) (l : List A) :
    walk (fun a a' => g a a' + h a a') l = walk g l + walk h l := by
  induction l with
  | nil => simp [walk]
  | cons x l ih =>
    cases l with
    | nil => simp [walk]
    | cons y l => simp only [walk] at ih ⊢; rw [ih]; abel

lemma walk_sub (g h : A → A → G) (l : List A) :
    walk (fun a a' => g a a' - h a a') l = walk g l - walk h l := by
  induction l with
  | nil => simp [walk]
  | cons x l ih =>
    cases l with
    | nil => simp [walk]
    | cons y l => simp only [walk] at ih ⊢; rw [ih]; abel

/-- Differences telescope along a path. -/
lemma walk_diff (h : A → G) (x : A) (l : List A) (y : A) :
    walk (fun a a' => h a' - h a) (x :: (l ++ [y])) = h y - h x := by
  induction l generalizing x with
  | nil => simp [walk]
  | cons z l ih =>
    simp only [List.cons_append, walk] at ih ⊢
    rw [ih]; abel

/-- Differences add up to zero around a loop. -/
lemma walk_diff_loop (h : A → G) (a₀ : A) (γ : List A) :
    walk (fun a a' => h a' - h a) (loop a₀ γ) = 0 := by
  simp [loop, walk_diff]

/-- **Proposition 1 (the strip).** The change of the total of a loop of the first factor when
the context moves from `b` to `b'` is the sum of the square sums along the loop. -/
theorem strip (f₁ : A → A → B → G) (f₂ : B → B → A → G) (a₀ : A) (γ : List A) (b b' : B) :
    total f₁ a₀ γ b - total f₁ a₀ γ b' =
      walk (fun a a' => sq f₁ f₂ a a' b b') (loop a₀ γ) := by
  have e : (fun a a' => sq f₁ f₂ a a' b b') =
      fun a a' => (f₁ a a' b - f₁ a a' b') + (f₂ b b' a' - f₂ b b' a) := by
    funext a a'; simp only [sq]; abel
  rw [e, walk_add, walk_sub, walk_diff_loop, add_zero]
  rfl

/-- A walk along edges on which `g` vanishes has sum zero. -/
lemma walk_eq_zero (R : A → A → Prop) (g : A → A → G) (hg : ∀ a a', R a a' → g a a' = 0)
    (l : List A) (hl : l.IsChain R) : walk g l = 0 := by
  induction l with
  | nil => simp [walk]
  | cons x l ih =>
    cases l with
    | nil => simp [walk]
    | cons y l =>
      rw [List.isChain_cons_cons] at hl
      simp only [walk]; rw [hg x y hl.1, ih hl.2, add_zero]

/-- **Proposition 2 (a)**, relative to graphs: with the squares made of an `R₁`-edge and an
`R₂`-edge flat, the total of a loop along `R₁`-edges is the same in any two contexts joined by
a path of `R₂`-edges. -/
theorem total_eq_of_flat (R₁ : A → A → Prop) (R₂ : B → B → Prop)
    (f₁ : A → A → B → G) (f₂ : B → B → A → G)
    (flat : ∀ a a' b b', R₁ a a' → R₂ b b' → sq f₁ f₂ a a' b b' = 0)
    (a₀ : A) (γ : List A) (hγ : (loop a₀ γ).IsChain R₁) {b b' : B}
    (hb : Relation.ReflTransGen R₂ b b') : total f₁ a₀ γ b = total f₁ a₀ γ b' := by
  induction hb with
  | refl => rfl
  | tail _ hcd ih =>
    rw [ih, ← sub_eq_zero, strip f₁ f₂]
    exact walk_eq_zero R₁ _ (fun a a' h => flat a a' _ _ h hcd) _ hγ

lemma isChain_true : ∀ l : List A, l.IsChain (fun _ _ => True)
  | [] => List.isChain_nil
  | [_] => List.isChain_singleton _
  | _ :: _ :: l => List.isChain_cons_cons.mpr ⟨trivial, isChain_true (_ :: l)⟩

/-- **Proposition 2 (a)** with every pair an edge: the total does not depend on the context. -/
theorem total_const_of_flat (f₁ : A → A → B → G) (f₂ : B → B → A → G)
    (flat : ∀ a a' b b', sq f₁ f₂ a a' b b' = 0) (a₀ : A) (γ : List A) (b b' : B) :
    total f₁ a₀ γ b = total f₁ a₀ γ b' := by
  rw [← sub_eq_zero, strip f₁ f₂]
  exact walk_eq_zero (fun _ _ => True) _ (fun a a' _ => flat a a' b b') _
    (isChain_true _)

/-! ### Potentials -/

/-- `φ` is a potential of the steps: every step is the change of `φ`. -/
def IsPotential (f₁ : A → A → B → G) (f₂ : B → B → A → G) (φ : A → B → G) : Prop :=
  (∀ a a' b, f₁ a a' b = φ a' b - φ a b) ∧ (∀ b b' a, f₂ b b' a = φ a b' - φ a b)

/-- **Proposition 2 (c)** for two factors with every pair an edge: the steps have a potential
exactly when the squares are flat and the steps add up within each factor. -/
theorem exists_potential_iff (f₁ : A → A → B → G) (f₂ : B → B → A → G) :
    (∃ φ, IsPotential f₁ f₂ φ) ↔
      (∀ a a' b b', sq f₁ f₂ a a' b b' = 0) ∧
      (∀ a a' a'' b, f₁ a a' b + f₁ a' a'' b = f₁ a a'' b) ∧
      (∀ b b' b'' a, f₂ b b' a + f₂ b' b'' a = f₂ b b'' a) := by
  constructor
  · rintro ⟨φ, h₁, h₂⟩
    refine ⟨fun a a' b b' => ?_, fun a a' a'' b => ?_, fun b b' b'' a => ?_⟩
    · simp only [sq, h₁, h₂]; abel
    · simp only [h₁]; abel
    · simp only [h₂]; abel
  · rintro ⟨flat, add₁, add₂⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
    · exact ⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun _ _ a => isEmptyElim a⟩
    rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
    · exact ⟨fun _ b => isEmptyElim b, fun _ _ b => isEmptyElim b, fun b => isEmptyElim b⟩
    refine ⟨fun a b => f₁ a₀ a b₀ + f₂ b₀ b a, fun a a' b => ?_, fun b b' a => ?_⟩
    · have h1 := add₁ a₀ a a' b₀
      have h2 := flat a a' b₀ b
      simp only [sq] at h2
      show f₁ a a' b = (f₁ a₀ a' b₀ + f₂ b₀ b a') - (f₁ a₀ a b₀ + f₂ b₀ b a)
      rw [← h1]
      calc f₁ a a' b = f₁ a a' b + (f₁ a a' b₀ + f₂ b₀ b a' - f₁ a a' b - f₂ b₀ b a) := by
            rw [h2, add_zero]
        _ = _ := by abel
    · show f₂ b b' a = (f₁ a₀ a b₀ + f₂ b₀ b' a) - (f₁ a₀ a b₀ + f₂ b₀ b a)
      rw [← add₂ b₀ b b' a]; abel

/-- The sum around a square of a game of two participants with payoffs `u₁`, `u₂`: the gains
of the four single changes (a, b) → (a′, b) → (a′, b′) → (a, b′) → (a, b), each counted for the
participant who changes. -/
def gameSq (u₁ u₂ : A → B → G) (a a' : A) (b b' : B) : G :=
  (u₁ a' b - u₁ a b) + (u₂ a' b' - u₂ a' b) + (u₁ a b' - u₁ a' b') + (u₂ a b - u₂ a b')

/-- `φ` is a potential of the game: a single change changes the payoff of the participant who
changes and `φ` by the same amount. -/
def IsGamePotential (u₁ u₂ : A → B → G) (φ : A → B → G) : Prop :=
  (∀ a a' b, u₁ a' b - u₁ a b = φ a' b - φ a b) ∧ (∀ a b b', u₂ a b' - u₂ a b = φ a b' - φ a b)

lemma gameSq_eq_sq (u₁ u₂ : A → B → G) (a a' : A) (b b' : B) :
    gameSq u₁ u₂ a a' b b' =
      sq (fun a a' b => u₁ a' b - u₁ a b) (fun b b' a => u₂ a b' - u₂ a b) a a' b b' := by
  simp only [gameSq, sq]; abel

/-- Games of two participants (Monderer and Shapley): a potential exists exactly when every
sum around a square vanishes. -/
theorem game_potential_iff (u₁ u₂ : A → B → G) :
    (∃ φ, IsGamePotential u₁ u₂ φ) ↔ ∀ a a' b b', gameSq u₁ u₂ a a' b b' = 0 := by
  have := exists_potential_iff (fun a a' b => u₁ a' b - u₁ a b) (fun b b' a => u₂ a b' - u₂ a b)
  simp only [gameSq_eq_sq]
  refine ⟨fun ⟨φ, h⟩ => (this.mp ⟨φ, h.1, fun b b' a => h.2 a b b'⟩).1, fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := this.mpr ⟨h, fun _ _ _ _ => by abel, fun _ _ _ _ => by abel⟩
  exact ⟨φ, hφ.1, fun a b b' => hφ.2 b b' a⟩

/-! ### Proposition 8 (b) of *The Three Parts of a Game* -/

section Standpoint

variable [Fintype A] [Fintype B]

/-- The first payoff less its part without strategic effect from the standpoint `μ`. -/
noncomputable def Ahat (μ : A → ℝ) (u₁ : A → B → ℝ) (a : A) (b : B) : ℝ :=
  u₁ a b - ∑ a', μ a' * u₁ a' b

/-- The second payoff less its part without strategic effect from the standpoint `ν`. -/
noncomputable def Bhat (ν : B → ℝ) (u₂ : A → B → ℝ) (a : A) (b : B) : ℝ :=
  u₂ a b - ∑ b', ν b' * u₂ a b'

/-- Minus one half of the mean of the sums around the squares through `(a, b)`, the opposite
corner drawn from the standpoint. -/
noncomputable def F (μ : A → ℝ) (ν : B → ℝ) (u₁ u₂ : A → B → ℝ) (a : A) (b : B) : ℝ :=
  -(1 / 2) * ∑ a', ∑ b', μ a' * ν b' * gameSq u₁ u₂ a a' b b'

variable {μ : A → ℝ} {ν : B → ℝ}

/-- **Proposition 8 (b)**, the computation: `F` in terms of `Â` and `B̂`. -/
theorem F_eq (hμ : ∑ a, μ a = 1) (hν : ∑ b, ν b = 1) (u₁ u₂ : A → B → ℝ) (a : A) (b : B) :
    F μ ν u₁ u₂ a b = (1 / 2) * (Ahat μ u₁ a b - ∑ b', ν b' * Ahat μ u₁ a b'
      - Bhat ν u₂ a b + ∑ a', μ a' * Bhat ν u₂ a' b) := by
  have e : ∀ g : A → B → ℝ, ∑ a', ∑ b', μ a' * ν b' * g a' b' =
      ∑ b', ν b' * ∑ a', μ a' * g a' b' := by
    intro g; rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e1 : ∀ x : B → ℝ, ∑ a', ∑ b', μ a' * ν b' * x b = x b := by
    intro x; simp only [← Finset.sum_mul, ← Finset.mul_sum, hμ, hν, mul_one, one_mul]
  have e2 : ∀ x : A → ℝ, ∑ a', ∑ b', μ a' * ν b' * x a = x a := by
    intro x; simp only [← Finset.sum_mul, ← Finset.mul_sum, hμ, hν, mul_one, one_mul]
  have e3 : ∀ x : A → B → ℝ, ∑ a', ∑ b', μ a' * ν b' * x a' b = ∑ a', μ a' * x a' b := by
    intro x; refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hν, mul_one]
  have e4 : ∀ x : A → B → ℝ, ∑ a', ∑ b', μ a' * ν b' * x a b' = ∑ b', ν b' * x a b' := by
    intro x; rw [e]; refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_mul, hμ, one_mul]
  have hK : ∀ a' b', μ a' * ν b' * gameSq u₁ u₂ a a' b b' =
      μ a' * ν b' * u₁ a' b - μ a' * ν b' * u₁ a b + μ a' * ν b' * u₂ a' b'
      - μ a' * ν b' * u₂ a' b + μ a' * ν b' * u₁ a b' - μ a' * ν b' * u₁ a' b'
      + μ a' * ν b' * u₂ a b - μ a' * ν b' * u₂ a b' := by
    intro a' b'; simp only [gameSq]; ring
  simp only [F, hK, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e3 (fun a' b => u₁ a' b), e3 (fun a' b => u₂ a' b), e4 (fun a b' => u₁ a b'),
    e4 (fun a b' => u₂ a b'), e1 (fun b => u₁ a b), e2 (fun a => u₂ a b),
    e (fun a' b' => u₂ a' b'), e (fun a' b' => u₁ a' b')]
  have e' : ∑ a', μ a' * ∑ b', ν b' * u₂ a' b' = ∑ b', ν b' * ∑ a', μ a' * u₂ a' b' := by
    rw [← e]; simp only [Finset.mul_sum, mul_assoc]
  simp only [Ahat, Bhat, mul_sub, Finset.sum_sub_distrib]
  rw [e']
  ring

omit [Fintype B] in
lemma sum_Ahat (hμ : ∑ a, μ a = 1) (u₁ : A → B → ℝ) (b : B) :
    ∑ a, μ a * Ahat μ u₁ a b = 0 := by
  simp only [Ahat, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, sub_self]

omit [Fintype A] in
lemma sum_Bhat (hν : ∑ b, ν b = 1) (u₂ : A → B → ℝ) (a : A) :
    ∑ b, ν b * Bhat ν u₂ a b = 0 := by
  simp only [Bhat, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν, one_mul, sub_self]

/-- **Proposition 8 (b)**: `F` has mean zero over the first participant's choices. -/
theorem F_mean_left (hμ : ∑ a, μ a = 1) (hν : ∑ b, ν b = 1) (u₁ u₂ : A → B → ℝ) (b : B) :
    ∑ a, μ a * F μ ν u₁ u₂ a b = 0 := by
  simp only [F_eq hμ hν, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hμ, one_mul]
  have h0 : ∑ a, μ a * ∑ b', ν b' * Ahat μ u₁ a b' = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [← mul_zero (ν b'), ← sum_Ahat hμ u₁ b', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_left_comm (μ _) (1 / 2 : ℝ), ← Finset.mul_sum, sum_Ahat hμ, h0]
  ring

/-- **Proposition 8 (b)**: `F` has mean zero over the second participant's choices. -/
theorem F_mean_right (hμ : ∑ a, μ a = 1) (hν : ∑ b, ν b = 1) (u₁ u₂ : A → B → ℝ) (a : A) :
    ∑ b, ν b * F μ ν u₁ u₂ a b = 0 := by
  simp only [F_eq hμ hν, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hν, one_mul]
  have h0 : ∑ b, ν b * ∑ a', μ a' * Bhat ν u₂ a' b = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [← mul_zero (μ a'), ← sum_Bhat hν u₂ a', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_left_comm (ν _) (1 / 2 : ℝ), ← Finset.mul_sum, sum_Bhat hν, h0]
  ring

/-- **Proposition 8 (b)**: the rest (Â − F, B̂ + F) has the potential of the note. -/
theorem rest_potential (hμ : ∑ a, μ a = 1) (hν : ∑ b, ν b = 1) (u₁ u₂ : A → B → ℝ) :
    IsGamePotential (fun a b => Ahat μ u₁ a b - F μ ν u₁ u₂ a b)
      (fun a b => Bhat ν u₂ a b + F μ ν u₁ u₂ a b)
      (fun a b => (1 / 2) * (Ahat μ u₁ a b + Bhat ν u₂ a b)
        + (1 / 2) * ∑ b', ν b' * Ahat μ u₁ a b' + (1 / 2) * ∑ a', μ a' * Bhat ν u₂ a' b) := by
  refine ⟨fun a a' b => ?_, fun a b b' => ?_⟩ <;> simp only [F_eq hμ hν] <;> ring

end Standpoint

end FlatSquares
