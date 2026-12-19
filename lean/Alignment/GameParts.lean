/-
  *The Three Parts of a Game* (`notes/alignment/three-parts-of-a-game.md`), Propositions 1,
  2, 5, 6 (a) and (c) and 7.

  The game of majority margins. Two players each name a candidate; the first is paid `m i j`,
  the second `m j i`, where `m` is antisymmetric. `borda m i` is the mean margin of `i`, and
  `cyc m i j = m i j − (borda m i − borda m j)` the cyclic part of the margins.

  * `normalised_eq`: the first player's payoff with its average over her own choices removed,
    `m i j + borda m j`, is `borda m i + cyc m i j`.
  * `borda_potential`: the game in which each player is paid the Borda score of her own
    candidate has the potential `borda m i + borda m j`: a change by one player changes her
    payoff and the potential by the same amount.
  * `cyc_antisymm`, `cyc_row_sum`: the cyclic part is antisymmetric with rows summing to zero.
    `cyc_harmonic`: so the game of the cyclic part is harmonic, in the sense that at every
    pair the gains of all unilateral changes add up to zero. `cyc_uniform`: against a
    uniformly drawn candidate every candidate is paid zero in it, so the uniform lottery is an
    equilibrium.
  * `separable_potential`: a game in which every player's payoff is a term that depends on her
    own choice plus a term that depends on the others' alone (as under the random ballot) has
    the sum of the own terms as a potential.

  Games among any number of sides `S` choosing options in `O` (`Game`, with `IsPotential` and
  `NoEffect` for a game without strategic effect):

  * `ballot_separable`, `ballot_potential`: **Proposition 2** for any number of sides. Under the
    random ballot (`ballot w u`) a side's payoff is her share times the utility of what she
    names plus a term without strategic effect, and the game has the sum of the own terms as a
    potential.
  * `common_potential`: **Proposition 6 (a)**, the half not in `harmonic_scales`: a game in
    which all are paid the same function is a potential game. `openFuture_split`: the game with
    openness θ (`openFuture`) is (1 − θ) times the game plus such a game; `openFuture_one`,
    `openFuture_one_rest`: at θ = 1 the mean is a potential and a profile that maximises the
    total is at rest. That the harmonic part is (1 − θ) times that of the game follows from the
    linearity and uniqueness of the decomposition, which is cited.
  * Floors (**Proposition 5**). `Secures g i v`: a lottery over her own choices gives side `i`
    at least `v` against every profile of the others; `IsFloor g i v`: she secures `v` and the
    others can hold every lottery of hers to `v` (the max-min; unique by `IsFloor.unique`).
    `still g i a` is the part without strategic effect, her payoff when she draws her own
    choice uniformly. (a) `secures_still`, `floor_ge_still`: the floor is at least every lower
    bound of that part, so at least its least value. (b) `ballot_floor`: under the random ballot
    the floor is `w i · best + (1 − w i) · worst`; `ballot_still`: the least value of the part
    without strategic effect is `w i · mean + (1 − w i) · worst`, attained where the others all
    name her worst. (c) For any plurality rule (`IsPlurality`: the outcome has the largest total
    share, ties broken in any way) and any number of sides, `plurality_majority`: an option of
    more than half the share wins; `plurality_floor`, `plurality_still`: a side with less than
    half the share has her worst outcome as floor and as least value of the part without
    strategic effect; `half_of_two`: a side outnumbered by two others has less than half, so
    with three sides of which any two outnumber the third this holds for every side. The
    general form (any number of sides, a share below one half) is wider than the note's.
  * **Proposition 7 (b)**: `large_accepts_iff`, the larger side accepts the lottery exactly
    when d ≥ (p − b)/(1 − b); `small_accepts_iff'`, the smaller exactly when
    d ≤ 1 − (1 − p)/b; `range_nonempty`, for 0 < b < 1 and p ≤ 1 the lower end is at most the
    upper exactly when b ≥ 1/2 or p = 1, and the upper end is below one for p < 1; `half_iff`,
    b ≥ 1/2 is 2R ≥ T + S.

  * `regard_cooperate_iff`: in the prisoner's dilemma with weight θ on the mean payoff of the
    two, cooperating against a cooperator is at least as good as defecting exactly when
    θ (T − S) ≥ 2 (T − R). `veil_iff`: at θ = 1 this is 2R ≥ T + S.
  * `sides_cooperate_iff`: for a side of share p with positions drawn by size, cooperating
    against a cooperator is at least as good as defecting exactly when
    θ (1 − p) (T − S) ≥ T − R. `small_accepts_iff`: the smaller side accepts the lottery that
    lets the larger side defect with probability d, in place of the random ballot, exactly
    when d (R − S) ≤ R − (p S + (1 − p) T).
  * `harmonic_scales`: if the gains of all unilateral changes add up to zero in a game, they
    still do after every payoff is multiplied by a constant; and adding to every player the
    same payoff adds, at each profile, gains that are differences of one function. Stated for
    the sums at one profile of a game of two players.

  Not here: the decomposition of games in general and its uniqueness (Candogan, Menache,
  Ozdaglar and Parrilo 2011), from which it follows that these are the potential and the
  harmonic part; the note cites it and checks it by computation.
-/

module

public import Mathlib

@[expose] public section

namespace GameParts

open Finset

variable {C : Type*} [Fintype C]

/-- The mean margin of a candidate. -/
noncomputable def borda (m : C → C → ℝ) (i : C) : ℝ := (∑ j, m i j) / Fintype.card C

/-- The cyclic part of the margins. -/
noncomputable def cyc (m : C → C → ℝ) (i j : C) : ℝ := m i j - (borda m i - borda m j)

theorem normalised_eq (m : C → C → ℝ) (i j : C) :
    m i j + borda m j = borda m i + cyc m i j := by
  unfold cyc; ring

/-- Paying each player the Borda score of her own candidate is a potential game. -/
theorem borda_potential (m : C → C → ℝ) (i i' j : C) :
    borda m i' - borda m i = (borda m i' + borda m j) - (borda m i + borda m j) := by ring

theorem cyc_antisymm (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i j : C) :
    cyc m j i = -cyc m i j := by
  unfold cyc; rw [hm i j]; ring

theorem sum_borda [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) :
    ∑ i, borda m i = 0 := by
  unfold borda
  rw [← Finset.sum_div]
  have h : ∑ i, ∑ j, m i j = 0 := by
    have h1 : ∑ i, ∑ j, m i j = ∑ i, ∑ j, m j i := Finset.sum_comm
    have h2 : ∑ i, ∑ j, m j i = -∑ i, ∑ j, m i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hm i j
    linarith
  rw [h, zero_div]

theorem cyc_row_sum [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i : C) :
    ∑ j, cyc m i j = 0 := by
  unfold cyc
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, sum_borda m hm]
  have hc : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ∑ j, m i j = Fintype.card C * borda m i := by unfold borda; field_simp
  rw [this, Finset.card_univ]
  simp

/-- Against a uniformly drawn candidate, every candidate is paid zero in the cyclic game. -/
theorem cyc_uniform [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i : C) :
    (∑ j, cyc m i j) / Fintype.card C = 0 := by
  rw [cyc_row_sum m hm, zero_div]

/-- The game of the cyclic part is harmonic: at every pair, the gains of all unilateral
changes of the first player and of the second add up to zero. -/
theorem cyc_harmonic [Nonempty C] (m : C → C → ℝ) (hm : ∀ i j, m j i = -m i j) (i j : C) :
    (∑ i', (cyc m i j - cyc m i' j)) + ∑ j', (cyc m j i - cyc m j' i) = 0 := by
  have h1 : ∑ i', cyc m i' j = 0 := by
    have : ∑ i', cyc m i' j = -∑ i', cyc m j i' := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i' _ => cyc_antisymm m hm j i'
    rw [this, cyc_row_sum m hm, neg_zero]
  have h2 : ∑ j', cyc m j' i = 0 := by
    have : ∑ j', cyc m j' i = -∑ j', cyc m i j' := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j' _ => cyc_antisymm m hm i j'
    rw [this, cyc_row_sum m hm, neg_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, Finset.sum_const,
    Finset.sum_const, cyc_antisymm m hm i j]
  simp

/-- A payoff that is an own term plus a term of the others' choices alone: the sum of the own
terms is a potential. Stated for two players. -/
theorem separable_potential {A B : Type*} (f : A → ℝ) (g : B → ℝ) (e₁ : B → ℝ) (e₂ : A → ℝ)
    (a a' : A) (b b' : B) :
    ((f a' + e₁ b) - (f a + e₁ b) = (f a' + g b) - (f a + g b)) ∧
      ((g b' + e₂ a) - (g b + e₂ a) = (f a + g b') - (f a + g b)) := by
  constructor <;> ring

/-- The prisoner's dilemma with weight θ on the mean payoff: cooperating against a cooperator
pays `R`, defecting pays `(1 − θ) T + θ (T + S)/2`. -/
theorem regard_cooperate_iff (T R S θ : ℝ) :
    (1 - θ) * T + θ * ((T + S) / 2) ≤ R ↔ 2 * (T - R) ≤ θ * (T - S) := by
  constructor <;> intro h <;> nlinarith

theorem veil_iff (T R S : ℝ) :
    (1 - 1) * T + 1 * ((T + S) / 2) ≤ R ↔ T + S ≤ 2 * R := by
  constructor <;> intro h <;> linarith

theorem sides_cooperate_iff (T R S θ p : ℝ) :
    (1 - θ) * T + θ * (p * T + (1 - p) * S) ≤ R ↔ T - R ≤ θ * (1 - p) * (T - S) := by
  constructor <;> intro h <;> nlinarith

theorem small_accepts_iff (T R S p d : ℝ) :
    p * S + (1 - p) * T ≤ (1 - d) * R + d * S ↔ d * (R - S) ≤ R - (p * S + (1 - p) * T) := by
  constructor <;> intro h <;> nlinarith

/-- Scaling keeps the harmonic condition, and a common payoff contributes only differences of
one function. For two players at one profile. -/
theorem harmonic_scales {A B : Type*} [Fintype A] [Fintype B] (u₁ u₂ : A → B → ℝ) (a : A) (b : B)
    (k : ℝ) (h : (∑ a', (u₁ a b - u₁ a' b)) + ∑ b', (u₂ a b - u₂ a b') = 0) :
    (∑ a', (k * u₁ a b - k * u₁ a' b)) + ∑ b', (k * u₂ a b - k * u₂ a b') = 0 := by
  have h1 : ∑ a', (k * u₁ a b - k * u₁ a' b) = k * ∑ a', (u₁ a b - u₁ a' b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ b', (k * u₂ a b - k * u₂ a b') = k * ∑ b', (u₂ a b - u₂ a b') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, ← mul_add, h, mul_zero]

/-! ### Games among any number of sides

A game among sides `S` that each choose an option in `O` is a payoff for each side at each
profile `a : S → O`. -/

section Sides

variable {S O : Type*} [DecidableEq S]

/-- A game: the payoff of every side at every profile. -/
abbrev Game (S O : Type*) := (S → O) → S → ℝ

/-- `φ` is a potential of the game: a change of choice by one side changes her payoff by as
much as `φ`. -/
def IsPotential (g : Game S O) (φ : (S → O) → ℝ) : Prop :=
  ∀ a i o, g (Function.update a i o) i - g a i = φ (Function.update a i o) - φ a

/-- Without strategic effect: no side can change her own payoff. -/
def NoEffect (g : Game S O) : Prop := ∀ a i o, g (Function.update a i o) i = g a i

/-- **Proposition 6 (a), the other half.** A game in which all are paid the same function is a
potential game, with that function as potential. -/
theorem common_potential (F : (S → O) → ℝ) : IsPotential (fun a (_ : S) => F a) F :=
  fun _ _ _ => rfl

theorem IsPotential.add {g h : Game S O} {φ ψ : (S → O) → ℝ} (hg : IsPotential g φ)
    (hh : IsPotential h ψ) : IsPotential (fun a i => g a i + h a i) (fun a => φ a + ψ a) := by
  intro a i o; have := hg a i o; have := hh a i o; linarith

theorem IsPotential.smul {g : Game S O} {φ : (S → O) → ℝ} (k : ℝ) (hg : IsPotential g φ) :
    IsPotential (fun a i => k * g a i) (fun a => k * φ a) := by
  intro a i o; have := hg a i o; rw [← mul_sub, ← mul_sub, this]

/-- Adding a game without strategic effect keeps a potential. -/
theorem IsPotential.add_noEffect {g h : Game S O} {φ : (S → O) → ℝ} (hg : IsPotential g φ)
    (hh : NoEffect h) : IsPotential (fun a i => g a i + h a i) φ := by
  intro a i o; have := hg a i o; have := hh a i o; linarith

/-- A profile at which a potential is largest is at rest. -/
theorem IsPotential.rest {g : Game S O} {φ : (S → O) → ℝ} (hg : IsPotential g φ) {a : S → O}
    (ha : ∀ b, φ b ≤ φ a) (i : S) (o : O) : g (Function.update a i o) i ≤ g a i := by
  have := hg a i o; have := ha (Function.update a i o); linarith

section Open

variable [Fintype S]

/-- The game with an open future: with probability `θ` positions are drawn afresh, so each is
paid `(1 − θ)` times her own payoff plus `θ` times the mean payoff of all. -/
noncomputable def openFuture (θ : ℝ) (g : Game S O) : Game S O :=
  fun a i => (1 - θ) * g a i + θ * ((∑ j, g a j) / Fintype.card S)

/-- **Proposition 6 (a).** The open game is `(1 − θ)` times the game plus a potential game, the
common payoff `θ` times the mean; at `θ = 1` it is a potential game with the mean as potential,
so that a profile that maximises the total is at rest. That the harmonic part is then `(1 − θ)`
times that of the game is the linearity of the decomposition, which is cited. -/
theorem openFuture_split (θ : ℝ) (g : Game S O) :
    IsPotential (fun a i => openFuture θ g a i - (1 - θ) * g a i)
      (fun a => θ * ((∑ j, g a j) / Fintype.card S)) := by
  intro a i o; simp only [openFuture]; ring

theorem openFuture_one (g : Game S O) :
    IsPotential (openFuture 1 g) (fun a => (∑ j, g a j) / Fintype.card S) := by
  intro a i o; simp [openFuture]

theorem openFuture_one_rest (g : Game S O) {a : S → O} (ha : ∀ b, ∑ j, g b j ≤ ∑ j, g a j)
    (i : S) (o : O) : openFuture 1 g (Function.update a i o) i ≤ openFuture 1 g a i :=
  (openFuture_one g).rest (fun b => div_le_div_of_nonneg_right (ha b) (Nat.cast_nonneg _)) i o

/-- Changing one coordinate of a profile changes a sum of terms, one for each side, by the
change in that side's term. -/
lemma sum_update (f : S → O → ℝ) (a : S → O) (i : S) (o : O) :
    ∑ j, f j (Function.update a i o j) = f i o + ∑ j ∈ univ.erase i, f j (a j) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma sum_self (f : S → O → ℝ) (a : S → O) (i : S) :
    ∑ j, f j (a j) = f i (a i) + ∑ j ∈ univ.erase i, f j (a j) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]

/-! #### The random ballot -/

/-- The random ballot: sides with shares `w` name options, and the option named by a side drawn
with its share is taken; side `i` has utilities `u i`. -/
def ballot (w : S → ℝ) (u : S → O → ℝ) : Game S O := fun a i => ∑ j, w j * u i (a j)

lemma ballot_update (w : S → ℝ) (u : S → O → ℝ) (a : S → O) (i : S) (o : O) :
    ballot w u (Function.update a i o) i = w i * u i o + ∑ j ∈ univ.erase i, w j * u i (a j) :=
  sum_update (fun j x => w j * u i x) a i o

/-- **Proposition 2**, for any number of sides. A side's payoff under the random ballot is its
share times the utility of what it names plus a term without strategic effect. -/
theorem ballot_separable (w : S → ℝ) (u : S → O → ℝ) :
    (∀ a i, ballot w u a i = w i * u i (a i) + ∑ j ∈ univ.erase i, w j * u i (a j)) ∧
      NoEffect (fun a i => ∑ j ∈ univ.erase i, w j * u i (a j)) := by
  refine ⟨fun a i => sum_self (fun j x => w j * u i x) a i, fun a i o => ?_⟩
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Proposition 2.** The random ballot is a potential game, with the sum of the own terms as
potential. -/
theorem ballot_potential (w : S → ℝ) (u : S → O → ℝ) :
    IsPotential (ballot w u) (fun a => ∑ j, w j * u j (a j)) := by
  intro a i o
  show _ = ∑ j, w j * u j (Function.update a i o j) - ∑ j, w j * u j (a j)
  have h1 := sum_self (fun j x => w j * u i x) a i
  have h2 := sum_self (fun j x => w j * u j x) a i
  have h3 := sum_update (fun j x => w j * u j x) a i o
  rw [ballot_update, h3]
  simp only [ballot]
  linarith

end Open

/-! #### Floors -/

section Floors

variable [Fintype O]

/-- A lottery over the options. -/
def IsLot (σ : O → ℝ) : Prop := (∀ o, 0 ≤ σ o) ∧ ∑ o, σ o = 1

/-- Side `i`'s expected payoff when she draws her choice from `σ` and the others choose as in
`a` (the choice `a i` is ignored). Against lotteries of the others the payoff is the mean of
these, so the others' pure choices suffice for the floor. -/
noncomputable def mixed (g : Game S O) (i : S) (σ : O → ℝ) (a : S → O) : ℝ :=
  ∑ o, σ o * g (Function.update a i o) i

/-- `i` secures `v`: some lottery over her own choices gives her at least `v` whatever the
others do. -/
def Secures (g : Game S O) (i : S) (v : ℝ) : Prop :=
  ∃ σ, IsLot σ ∧ ∀ a, v ≤ mixed g i σ a

/-- `v` is `i`'s floor: she secures it, and against every lottery of hers the others can hold
her to it. -/
def IsFloor (g : Game S O) (i : S) (v : ℝ) : Prop :=
  Secures g i v ∧ ∀ σ, IsLot σ → ∃ a, mixed g i σ a ≤ v

theorem IsFloor.ge {g : Game S O} {i : S} {v f : ℝ} (hf : IsFloor g i f) (hv : Secures g i v) :
    v ≤ f := by
  obtain ⟨σ, hσ, h⟩ := hv
  obtain ⟨a, ha⟩ := hf.2 σ hσ
  exact (h a).trans ha

theorem IsFloor.unique {g : Game S O} {i : S} {f f' : ℝ} (hf : IsFloor g i f)
    (hf' : IsFloor g i f') : f = f' :=
  le_antisymm (hf'.ge hf.1) (hf.ge hf'.1)

/-- The part without strategic effect of side `i`: her payoff when she draws her own choice
uniformly. -/
noncomputable def still (g : Game S O) (i : S) (a : S → O) : ℝ :=
  (∑ o, g (Function.update a i o) i) / Fintype.card O

theorem still_noEffect (g : Game S O) : NoEffect (fun a i => still g i a) := by
  intro a i o; simp [still]

/-- **Proposition 5 (a).** The uniform lottery secures every lower bound of the part without
strategic effect; so the floor is at least its least value. -/
theorem secures_still [Nonempty O] (g : Game S O) (i : S) {v : ℝ}
    (hv : ∀ a, v ≤ still g i a) : Secures g i v := by
  have hc : (0 : ℝ) < Fintype.card O := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ => 1 / Fintype.card O, ⟨fun _ => by positivity, ?_⟩, fun a => ?_⟩
  · simp [Finset.card_univ]
  · have : mixed g i (fun _ => 1 / Fintype.card O) a = still g i a := by
      simp only [mixed, still, ← Finset.mul_sum]; ring
    rw [this]; exact hv a

theorem floor_ge_still [Nonempty O] {g : Game S O} {i : S} {f v : ℝ} (hf : IsFloor g i f)
    (hv : ∀ a, v ≤ still g i a) : v ≤ f :=
  hf.ge (secures_still g i hv)

/-- The point mass at an option. -/
def pt [DecidableEq O] (x : O) : O → ℝ := fun o => if o = x then 1 else 0

lemma pt_lot [DecidableEq O] (x : O) : IsLot (pt x) :=
  ⟨fun o => by unfold pt; split_ifs <;> norm_num, by simp [pt]⟩

lemma mixed_pt [DecidableEq O] (g : Game S O) (i : S) (x : O) (a : S → O) :
    mixed g i (pt x) a = g (Function.update a i x) i := by
  simp [mixed, pt]

lemma mixed_le {g : Game S O} {i : S} {σ : O → ℝ} (hσ : IsLot σ) {a : S → O} {v : ℝ}
    (h : ∀ o, g (Function.update a i o) i ≤ v) : mixed g i σ a ≤ v := by
  calc mixed g i σ a ≤ ∑ o, σ o * v :=
        Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (hσ.1 o)
    _ = v := by rw [← Finset.sum_mul, hσ.2, one_mul]

end Floors

variable [Fintype S] [Fintype O]

omit [Fintype O] in
lemma erase_sum_eq {w : S → ℝ} (hs : ∑ j, w j = 1) (i : S) :
    ∑ j ∈ univ.erase i, w j = 1 - w i := by
  rw [← hs, ← Finset.add_sum_erase _ _ (mem_univ i)]; ring

/-- **Proposition 5 (b).** Under the random ballot a side with share `w i`, whose utilities
range from `u i ow` to `u i ob`, has the floor `w i · best + (1 − w i) · worst`: naming her best
secures it, and the others hold her to it by all naming her worst. -/
theorem ballot_floor [DecidableEq O] {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (u : S → O → ℝ) (i : S) {ob ow : O} (hb : ∀ o, u i o ≤ u i ob) (hwo : ∀ o, u i ow ≤ u i o) :
    IsFloor (ballot w u) i (w i * u i ob + (1 - w i) * u i ow) := by
  refine ⟨⟨pt ob, pt_lot ob, fun a => ?_⟩, fun σ hσ => ⟨fun _ => ow, mixed_le hσ fun o => ?_⟩⟩
  · rw [mixed_pt, ballot_update, ← erase_sum_eq hs i, Finset.sum_mul]
    have : ∑ j ∈ univ.erase i, w j * u i ow ≤ ∑ j ∈ univ.erase i, w j * u i (a j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwo _) (hw j)
    linarith
  · rw [ballot_update, ← erase_sum_eq hs i, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left (hb o) (hw i)
    linarith

/-- **Proposition 5 (b), the comparison.** Under the random ballot the part without strategic
effect is at least `w i · mean + (1 − w i) · worst`, with equality where the others all name her
worst; the floor exceeds this least value by `w i · (best − mean)`. -/
theorem ballot_still [DecidableEq O] [Nonempty O] {w : S → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) (u : S → O → ℝ) (i : S) {ow : O} (hwo : ∀ o, u i ow ≤ u i o) :
    (∀ a, w i * ((∑ o, u i o) / Fintype.card O) + (1 - w i) * u i ow ≤ still (ballot w u) i a) ∧
      still (ballot w u) i (fun _ => ow) =
        w i * ((∑ o, u i o) / Fintype.card O) + (1 - w i) * u i ow := by
  have hc : (Fintype.card O : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ a, still (ballot w u) i a =
      w i * ((∑ o, u i o) / Fintype.card O) + ∑ j ∈ univ.erase i, w j * u i (a j) := by
    intro a
    simp only [still, ballot_update, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  refine ⟨fun a => ?_, ?_⟩
  · rw [key, ← erase_sum_eq hs i, Finset.sum_mul]
    have : ∑ j ∈ univ.erase i, w j * u i ow ≤ ∑ j ∈ univ.erase i, w j * u i (a j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwo _) (hw j)
    linarith
  · rw [key, ← erase_sum_eq hs i, Finset.sum_mul]

/-! #### Plurality -/

/-- The total share of the sides that name `o`. -/
def tally (w : S → ℝ) (a : S → O) (o : O) [DecidableEq O] : ℝ :=
  ∑ j ∈ univ.filter (fun j => a j = o), w j

/-- A plurality rule: the outcome has the largest total share, with ties broken in any way. -/
def IsPlurality [DecidableEq O] (w : S → ℝ) (r : (S → O) → O) : Prop :=
  ∀ a o, tally w a o ≤ tally w a (r a)

/-- The game of a rule: each side is paid her utility of the outcome. -/
def byRule (r : (S → O) → O) (u : S → O → ℝ) : Game S O := fun a i => u i (r a)

omit [Fintype O] in
/-- Under plurality an option named by sides of more than half the total share wins. -/
theorem plurality_majority [DecidableEq O] {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    {r : (S → O) → O} (hr : IsPlurality w r) {a : S → O} {o : O} (ho : 1 / 2 < tally w a o) :
    r a = o := by
  by_contra hne
  have h1 := hr a o
  have hdis : Disjoint (univ.filter (fun j => a j = o)) (univ.filter (fun j => a j = r a)) := by
    rw [Finset.disjoint_filter]; intro j _ h h'; exact hne (h'.symm.trans h)
  have : tally w a o + tally w a (r a) ≤ 1 := by
    rw [tally, tally, ← Finset.sum_union hdis, ← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw j
  linarith

/-- **Proposition 5 (c)**, for any number of sides: under plurality a side with less than half
the total share has her worst outcome as floor, since the others can name it together. -/
theorem plurality_floor [DecidableEq O] {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    {r : (S → O) → O} (hr : IsPlurality w r) (u : S → O → ℝ) {i : S} (hi : w i < 1 / 2)
    {ow : O} (hwo : ∀ o, u i ow ≤ u i o) :
    IsFloor (byRule r u) i (u i ow) := by
  refine ⟨⟨pt ow, pt_lot ow, fun a => by rw [mixed_pt]; exact hwo _⟩,
    fun σ hσ => ⟨fun _ => ow, mixed_le hσ fun o => le_of_eq ?_⟩⟩
  unfold byRule
  congr 1
  refine plurality_majority hw hs hr ?_
  have : ∑ j ∈ univ.erase i, w j ≤ tally w (Function.update (fun _ => ow) i o) ow := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hw j
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [erase_sum_eq hs i] at this
  linarith

/-- Under plurality the part without strategic effect of such a side has the worst outcome as
least value, so it equals the floor. -/
theorem plurality_still [DecidableEq O] [Nonempty O] {w : S → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) {r : (S → O) → O} (hr : IsPlurality w r) (u : S → O → ℝ) {i : S}
    (hi : w i < 1 / 2) {ow : O} (hwo : ∀ o, u i ow ≤ u i o) :
    (∀ a, u i ow ≤ still (byRule r u) i a) ∧ still (byRule r u) i (fun _ => ow) = u i ow := by
  have hc : (0 : ℝ) < Fintype.card O := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun a => ?_, ?_⟩
  · rw [still, le_div_iff₀ hc]
    calc u i ow * Fintype.card O = ∑ _o : O, u i ow := by simp [Finset.card_univ, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun o _ => hwo _
  · have h : ∀ o, byRule r u (Function.update (fun _ => ow) i o) i = u i ow := by
      intro o
      unfold byRule; congr 1
      refine plurality_majority hw hs hr ?_
      have : ∑ j ∈ univ.erase i, w j ≤ tally w (Function.update (fun _ => ow) i o) ow := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hw j
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [erase_sum_eq hs i] at this
      linarith
    simp only [still, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

omit [Fintype O] in
/-- Two other sides that together outnumber a side leave her less than half. With three sides
of which any two outnumber the third, so every side, which is Proposition 5 (c) as stated. -/
theorem half_of_two {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) {i j k : S}
    (hij : j ≠ i) (hik : k ≠ i) (hjk : j ≠ k) (h : w i < w j + w k) : w i < 1 / 2 := by
  have : w j + w k ≤ ∑ l ∈ univ.erase i, w l := by
    rw [← Finset.sum_pair hjk]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => hw l
    intro l hl; simp at hl; rcases hl with rfl | rfl <;> simp [*]
  rw [erase_sum_eq hs i] at this
  linarith

end Sides

/-! ### Proposition 7 (b): the range of the larger side's defection

Two sides with shares `p` and `1 − p`, payoffs `T > R > S` of the dilemma, and
`b = (R − S)/(T − S)`. The lottery lets the larger side defect with probability `d` and gives
mutual cooperation otherwise; the random ballot gives the larger side `p T + (1 − p) S` and the
smaller `p S + (1 − p) T`. -/

/-- The larger side accepts exactly when `d ≥ (p − b)/(1 − b)`. -/
theorem large_accepts_iff {T R S : ℝ} (hTR : R < T) (hRS : S < R) (p d : ℝ) :
    p * T + (1 - p) * S ≤ (1 - d) * R + d * T ↔
      (p - (R - S) / (T - S)) / (1 - (R - S) / (T - S)) ≤ d := by
  have hT : 0 < T - S := by linarith
  have hb1 : 1 - (R - S) / (T - S) = (T - R) / (T - S) := by field_simp; ring
  have hp : p - (R - S) / (T - S) = (p * (T - S) - (R - S)) / (T - S) := by field_simp
  have e : (p - (R - S) / (T - S)) / (1 - (R - S) / (T - S)) =
      (p * (T - S) - (R - S)) / (T - R) := by
    rw [hp, hb1, div_div_div_cancel_right₀ (ne_of_gt hT)]
  rw [e, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The smaller side accepts exactly when `d ≤ 1 − (1 − p)/b`. -/
theorem small_accepts_iff' {T R S : ℝ} (hTR : R < T) (hRS : S < R) (p d : ℝ) :
    p * S + (1 - p) * T ≤ (1 - d) * R + d * S ↔ d ≤ 1 - (1 - p) / ((R - S) / (T - S)) := by
  have hT : 0 < T - S := by linarith
  have e : 1 - (1 - p) / ((R - S) / (T - S)) = ((R - S) - (1 - p) * (T - S)) / (R - S) := by
    field_simp
  rw [e, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Proposition 7 (b), the range.** For `b ≤ p ≤ 1` and `b < 1` the lower end lies in
`[0, 1]` and is at most the upper end exactly when `b ≥ 1/2` or `p = 1`; the upper end is below
one for `p < 1`. And `b ≥ 1/2` is `2R ≥ T + S`. -/
theorem range_nonempty {b p : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hp : p ≤ 1) :
    ((p - b) / (1 - b) ≤ 1 - (1 - p) / b ↔ (1 / 2 ≤ b ∨ p = 1)) ∧
      (p < 1 → 1 - (1 - p) / b < 1) := by
  have h1 : 0 < 1 - b := by linarith
  have e : (p - b) / (1 - b) = 1 - (1 - p) / (1 - b) := by field_simp; ring
  refine ⟨?_, fun hp1 => by have : 0 < (1 - p) / b := div_pos (by linarith) hb0; linarith⟩
  rw [e, sub_le_sub_iff_left, div_le_div_iff₀ hb0 h1]
  constructor
  · intro h
    rcases eq_or_lt_of_le hp with h' | h'
    · exact Or.inr h'
    · left; nlinarith
  · rintro (h | h)
    · nlinarith
    · subst h; simp

theorem half_iff {T R S : ℝ} (hTS : S < T) : 1 / 2 ≤ (R - S) / (T - S) ↔ T + S ≤ 2 * R := by
  rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

end GameParts
