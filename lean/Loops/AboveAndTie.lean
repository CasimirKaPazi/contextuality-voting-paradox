/-
  "Above" and the tie: *More than Loops* (`notes/loops/more-than-loops.md`, Section 8f),
  Propositions 21, 22 and 23 (a), (b).

  Proposition 23, in the encoding of `Symmetry.EqualityVA`: three alternatives `Fin 3`
  (a, b, c are 0, 1, 2), profiles as multisets of ballots (so rules are anonymous), `ValidP`
  for profiles of strict rankings, `Balanced` for sums of pairs of a ranking and its reverse,
  `Settled`, `Neutral`, `Lottery`, and the margins `margZ`.

  * `six`, `mem_six_of_valid`: the six strict rankings. `D k p`: for the pairs of the rankings
    abc, acb, bac (`r 0`, `r 1`, `r 2`) and their reverses, the number of ballots with the
    ranking less the number with its reverse (`D_eq_count`).
  * `marg_eq_D`: at a strict profile every margin is a combination of the three differences;
    `margins_three`: the margins x, y, z of a over b, b over c and c over a are
    x = D₀ + D₁ − D₂, y = D₀ − D₁ + D₂, z = −D₀ − D₁ − D₂. `D_of_margins`: **the deciding
    step**, the inverse of this map (determinant 4): 2 D₀ = x + y, 2 D₁ = −(y + z),
    2 D₂ = −(x + z), so the margins determine the three differences.
  * `balanced_of_symm`: a profile of strict rankings in which every ranking occurs as often as
    its reverse is balanced.
  * `margins_eq_iff`: **Proposition 23 (a)**. Two strict profiles have the same margins
    exactly when they become equal after balanced profiles are added to each.
    `settled_eq_of_margins`: two settled strict profiles with the same margins have the same
    lottery, under any rule (no further condition on the rule is used).
  * `settled_map`: a renaming of a settled strict profile is settled, for a neutral rule.
  * `uniform_of_equal_margins`: **Proposition 23 (b)**. For a neutral lottery rule, at a
    settled strict profile whose three margins x, y, z are equal, the lottery is 1/3 each.

  Proposition 21 (b), for a relation `R` on a finite type in which every two elements are
  related one way or the other (`Complete R`); `R x y` is the claim that x is not below y,
  `Reach = ReflTransGen R`, and two elements lie on a common closed chain when each reaches
  the other.

  * `meets_iff_reach`: heights `h` (in any preorder) meet the claims exactly when
    `Reach x y → h y ≤ h x`; `meets_level`: so they are equal on every class.
  * `reach_total`, `class_beats`: of two classes one reaches the other; where `y` does not
    reach `x`, every member of the class of `x` strictly beats (`R` one way and not the other)
    every member of the class of `y`. So the classes stand in a line.
  * `finest`: the height `x ↦` the number of elements that `x` reaches. `finest_le_iff`:
    `finest y ≤ finest x ↔ Reach x y`; `finest_meets`; `finest_eq_iff`: two elements are on one
    level exactly when they lie on a common closed chain.
  * `meets_iff_coarsening`: **Proposition 21 (b)**. Heights meet the claims exactly when they
    are a coarsening of `finest`: `finest y ≤ finest x → h y ≤ h x`, that is, `h` is a
    monotone function of the position in the line of classes.
  * `above_iff`: **Proposition 21 (a)**. Heights that also put every strict step above exist
    exactly when no closed chain has a strict step, which for a complete relation is
    transitivity (`no_strict_back_iff_trans`).
  * `top_iff`, `top_cycle`: the top level is the top cycle, the least non-empty set whose
    members strictly beat everyone outside it.
  * `finest_perm`, `level_iff_back`: **Proposition 21 (c)**. The finest heights are renamed with
    the alternatives; with x beating y the two are level exactly when a chain leads back.

  Proposition 22 (b), on the maximal lotteries `ClonesMaximal.IsMaxL` of a skew-symmetric real
  margin matrix `G` on `Fin 3` (x, y, z are `G 0 1`, `G 1 2`, `G 2 0`).

  * `isMaxL_three`: the three conditions of a maximal lottery written out;
    `isMaxL_perm`: renaming the alternatives renames the maximal lotteries.
  * `eq_zero_of_beats`: if a beats both others, every maximal lottery is a alone.
  * `two_max_of_zero`: if x = 0 and c does not beat both a and b, two different maximal
    lotteries, by the cases of the note (c beats neither; c beats a and b beats or ties c;
    c beats b and a beats or ties c).
  * `prop22b`: **Proposition 22 (b)**. The maximal lottery is unique exactly when no margin is
    zero or some alternative beats both others. For a strict cycle every maximal lottery
    satisfies p_a (x + y + z) = y, p_b (x + y + z) = z, p_c (x + y + z) = x, from
    z A + x B + y C = 0 for the three conditions A, B, C ≥ 0; the other zero margins are turned
    into the first by `isMaxL_perm`; existence is `MaximalLotteries.exists_maxL`.
  * `NoHeights`, `prop22a`: **Proposition 22 (a)**. The set B is the two closed cycle cones
    without the origin. `prop22c_cycles`, `prop22c_ties`, `prop22c_both`: **Proposition 22 (c)**,
    B without U, U without B, and what they share.

  Differences from the note. Proposition 22 (b) is stated for any skew-symmetric real margins,
  not only those of profiles, and as the complement of U (the note's set U is where the
  maximal lottery is not unique). Proposition 23 (b) holds for any settled strict profile with three
  equal margins, the full tie with margins zero included, not only for cycles; it needs the
  rule to give lotteries (sum one), which the note takes for granted; anonymity is in the
  encoding. Proposition 23 (a): that settled profiles with the same margins have the same
  lottery uses only the definition of "settled", not anonymity or neutrality. Proposition 21
  (b): "closed chain" is mutual reachability under `ReflTransGen R` (for a complete relation
  `R x x` holds, so this is the same with `TransGen`); "the orders with ties that arise from the
  line of classes by putting neighbouring classes on one level" is stated as the heights that
  are a monotone function of `finest`, which for a line is the same thing. That the
  finest heights depend only on which margins are positive needs no statement: they are defined
  from the claims alone. Proposition 23 (c) and (d)
  are in `Loops.TieRules`.
-/
module

public import Mathlib
public import Symmetry.EqualityVA
public import Symmetry.MaximalLotteries

@[expose] public section

namespace AboveAndTie

open EqualityVA

/-! ### Proposition 23: margins and reversal pairs for three alternatives -/

/-- The six strict rankings of three alternatives. -/
def six : Finset (List (Fin 3)) :=
  {[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]}

lemma mem_six_of_valid {b : List (Fin 3)} (hb : ValidB b) : b ∈ six := by
  obtain ⟨hnd, hlen⟩ := hb
  match b, hlen, hnd with
  | [x, y, z], _, hnd =>
    revert hnd; revert x y z; decide

lemma valid_of_mem_six {b : List (Fin 3)} (hb : b ∈ six) : ValidB b := by
  revert b; decide

lemma reverse_mem_six {b : List (Fin 3)} (hb : b ∈ six) : b.reverse ∈ six := by
  revert b; decide

/-- The rankings abc, acb, bac; with their reverses they are the six. -/
def r : Fin 3 → List (Fin 3) := ![[0, 1, 2], [0, 2, 1], [1, 0, 2]]

/-- The contribution of one ballot to the difference for the pair of `r k`. -/
def g (k : Fin 3) (b : List (Fin 3)) : ℤ :=
  (if b = r k then 1 else 0) - (if b = (r k).reverse then 1 else 0)

/-- The number of ballots with the ranking `r k` less the number with its reverse. -/
def D (k : Fin 3) (p : Multiset (List (Fin 3))) : ℤ := (p.map (g k)).sum

/-- The contribution of one ballot to the margin of x over y. -/
def f (x y : Fin 3) (b : List (Fin 3)) : ℤ :=
  if above b x y then 1 else if above b y x then -1 else 0

lemma margZ_eq (p : Multiset (List (Fin 3))) (x y : Fin 3) :
    margZ p x y = (p.map (f x y)).sum := rfl

lemma sum_ite_eq_count (p : Multiset (List (Fin 3))) (c : List (Fin 3)) :
    (p.map fun b => if b = c then (1 : ℤ) else 0).sum = p.count c := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons a p ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases hac : a = c
    · subst hac; simp; ring
    · simp [hac, Ne.symm hac]

lemma D_eq_count (k : Fin 3) (p : Multiset (List (Fin 3))) :
    D k p = (p.count (r k) : ℤ) - p.count (r k).reverse := by
  rw [D, ← sum_ite_eq_count, ← sum_ite_eq_count, ← Multiset.sum_map_sub]
  rfl

/-- Per ballot: the contribution to a margin is a combination of the three contributions `g`,
with the coefficients `f x y (r k)`. -/
lemma f_eq_g : ∀ b ∈ six, ∀ x y : Fin 3,
    f x y b = f x y (r 0) * g 0 b + f x y (r 1) * g 1 b + f x y (r 2) * g 2 b := by
  decide

/-- At a strict profile every margin is a combination of the three differences. -/
theorem marg_eq_D {p : Multiset (List (Fin 3))} (hp : ValidP p) (x y : Fin 3) :
    margZ p x y = f x y (r 0) * D 0 p + f x y (r 1) * D 1 p + f x y (r 2) * D 2 p := by
  rw [margZ_eq, Multiset.map_congr rfl (fun b hb => f_eq_g b (mem_six_of_valid (hp b hb)) x y),
    Multiset.sum_map_add, Multiset.sum_map_add, Multiset.sum_map_mul_left,
    Multiset.sum_map_mul_left, Multiset.sum_map_mul_left]
  rfl

lemma coef : f 0 1 (r 0) = 1 ∧ f 0 1 (r 1) = 1 ∧ f 0 1 (r 2) = -1 ∧
    f 1 2 (r 0) = 1 ∧ f 1 2 (r 1) = -1 ∧ f 1 2 (r 2) = 1 ∧
    f 2 0 (r 0) = -1 ∧ f 2 0 (r 1) = -1 ∧ f 2 0 (r 2) = -1 := by
  decide

/-- The margins x, y, z of a over b, b over c and c over a in the three differences. -/
theorem margins_three {p : Multiset (List (Fin 3))} (hp : ValidP p) :
    margZ p 0 1 = D 0 p + D 1 p - D 2 p ∧ margZ p 1 2 = D 0 p - D 1 p + D 2 p ∧
      margZ p 2 0 = -D 0 p - D 1 p - D 2 p := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := coef
  refine ⟨?_, ?_, ?_⟩ <;> rw [marg_eq_D hp]
  · rw [c1, c2, c3]; ring
  · rw [c4, c5, c6]; ring
  · rw [c7, c8, c9]; ring

/-- **The deciding step of Proposition 23 (a).** The map from the three differences to the
three margins has determinant 4, and its inverse gives the differences from the margins. -/
theorem D_of_margins {p : Multiset (List (Fin 3))} (hp : ValidP p) :
    2 * D 0 p = margZ p 0 1 + margZ p 1 2 ∧ 2 * D 1 p = -(margZ p 1 2 + margZ p 2 0) ∧
      2 * D 2 p = -(margZ p 0 1 + margZ p 2 0) := by
  obtain ⟨h1, h2, h3⟩ := margins_three hp
  refine ⟨?_, ?_, ?_⟩ <;> omega

lemma balanced_zero : Balanced (0 : Multiset (List (Fin m))) := ⟨[], by simp, by simp⟩

lemma balanced_add {p q : Multiset (List (Fin m))} (hp : Balanced p) (hq : Balanced q) :
    Balanced (p + q) := by
  obtain ⟨bs, hbs, rfl⟩ := hp
  obtain ⟨cs, hcs, rfl⟩ := hq
  refine ⟨bs ++ cs, fun b hb => ?_, by simp⟩
  rcases List.mem_append.mp hb with h | h
  exacts [hbs b h, hcs b h]

lemma balanced_pair {b : List (Fin m)} (hb : ValidB b) : Balanced (pair b) :=
  ⟨[b], by simpa using hb, by simp⟩

/-- A strict profile together with the reverse of every ballot is balanced. -/
lemma balanced_add_reverse {q : Multiset (List (Fin m))} (hq : ValidP q) :
    Balanced (q + q.map List.reverse) := by
  induction q using Multiset.induction_on with
  | empty => simpa using balanced_zero
  | cons b q ih =>
    have hb : ValidB b := hq b (Multiset.mem_cons_self b q)
    have hq' : ValidP q := fun c hc => hq c (Multiset.mem_cons_of_mem hc)
    have : b ::ₘ q + (b ::ₘ q).map List.reverse = pair b + (q + q.map List.reverse) := by
      show _ = (b ::ₘ b.reverse ::ₘ 0) + _
      simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, zero_add]
      rw [Multiset.cons_swap]
    rw [this]
    exact balanced_add (balanced_pair hb) (ih hq')

/-- A strict profile of three alternatives in which every ranking occurs as often as its reverse
is balanced. -/
lemma reverse_ne_of_mem_six : ∀ b ∈ six, b.reverse ≠ b := by decide

theorem balanced_of_symm (M : Multiset (List (Fin 3))) (hv : ValidP M)
    (hs : ∀ c, M.count c = M.count c.reverse) : Balanced M := by
  induction hk : M.card using Nat.strong_induction_on generalizing M with
  | _ k ih =>
    rcases Multiset.empty_or_exists_mem M with h0 | ⟨b, hb⟩
    · rw [h0]; exact balanced_zero
    have hne := reverse_ne_of_mem_six b (mem_six_of_valid (hv b hb))
    obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem hb
    have hrb : b.reverse ∈ M₁ := by
      have h1 : 0 < (b ::ₘ M₁).count b.reverse := by
        rw [← hs b]; exact Multiset.count_pos.mpr hb
      rw [Multiset.count_cons_of_ne hne] at h1
      exact Multiset.count_pos.mp h1
    obtain ⟨M₂, rfl⟩ := Multiset.exists_cons_of_mem hrb
    have hv₂ : ValidP M₂ := fun c hc =>
      hv c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
    have hs₂ : ∀ c, M₂.count c = M₂.count c.reverse := by
      intro c
      have := hs c
      simp only [Multiset.count_cons] at this
      have e1 : (c.reverse = b.reverse) ↔ (c = b) := List.reverse_inj
      have e2 : (c.reverse = b) ↔ (c = b.reverse) :=
        ⟨fun h => by rw [← h, List.reverse_reverse], fun h => by rw [h, List.reverse_reverse]⟩
      simp only [e1, e2] at this
      split_ifs at this <;> omega
    have hcard : M₂.card < k := by rw [← hk]; simp
    have := ih _ hcard M₂ hv₂ hs₂ rfl
    have e : b ::ₘ b.reverse ::ₘ M₂ = pair b + M₂ := by
      show _ = (b ::ₘ b.reverse ::ₘ 0) + _
      simp only [Multiset.cons_add, zero_add]
    rw [e]
    exact balanced_add (balanced_pair (hv b hb)) this

lemma margZ_add (p q : Multiset (List (Fin m))) (x y : Fin m) :
    margZ (p + q) x y = margZ p x y + margZ q x y := by
  simp [margZ, Multiset.map_add]

lemma f_pair : ∀ b ∈ six, ∀ x y : Fin 3, f x y b + f x y b.reverse = 0 := by decide

lemma margZ_balanced {P : Multiset (List (Fin 3))} (hP : Balanced P) (x y : Fin 3) :
    margZ P x y = 0 := by
  obtain ⟨bs, hbs, rfl⟩ := hP
  induction bs with
  | nil => simp [margZ]
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, margZ_add, ih (fun c hc => hbs c (List.mem_cons_of_mem b hc))]
    have := f_pair b (mem_six_of_valid (hbs b (by simp))) x y
    simp [margZ, pair, f] at this ⊢
    simpa [f] using this

/-- **Proposition 23 (a).** Two strict profiles of three alternatives have the same margins
exactly when they become equal after balanced profiles are added to each. -/
theorem margins_eq_iff {p q : Multiset (List (Fin 3))} (hp : ValidP p) (hq : ValidP q) :
    (∀ x y, margZ p x y = margZ q x y) ↔
      ∃ P Q, Balanced P ∧ Balanced Q ∧ p + P = q + Q := by
  constructor
  · intro hm
    have hD : ∀ k, D k p = D k q := by
      obtain ⟨a1, a2, a3⟩ := D_of_margins hp
      obtain ⟨b1, b2, b3⟩ := D_of_margins hq
      simp only [hm] at a1 a2 a3
      have h0 : D 0 p = D 0 q := by omega
      have h1 : D 1 p = D 1 q := by omega
      have h2 : D 2 p = D 2 q := by omega
      intro k; fin_cases k
      exacts [h0, h1, h2]
    refine ⟨q + q.map List.reverse, p + q.map List.reverse, balanced_add_reverse hq, ?_, by abel⟩
    have hvQ : ValidP (p + q.map List.reverse) := validP_add hp (fun c hc => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hc
      exact validB_reverse (hq b hb))
    refine balanced_of_symm _ hvQ (fun c => ?_)
    have hcnt : ∀ c' : List (Fin 3), (q.map List.reverse).count c' = q.count c'.reverse := by
      intro c'
      conv_lhs => rw [← List.reverse_reverse c']
      exact Multiset.count_map_eq_count' _ _ List.reverse_injective _
    rw [Multiset.count_add, Multiset.count_add, hcnt, hcnt, List.reverse_reverse]
    by_cases hc : c ∈ six
    · -- `c` is `r k` or its reverse; the counts are those of the difference `D k`
      have key : ∀ k, (p.count (r k) : ℤ) + q.count (r k).reverse =
          p.count (r k).reverse + q.count (r k) := by
        intro k; have := hD k; rw [D_eq_count, D_eq_count] at this; omega
      have hc' : c = r 0 ∨ c = r 1 ∨ c = r 2 ∨ c = (r 0).reverse ∨ c = (r 1).reverse ∨
          c = (r 2).reverse := by revert c; decide
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try rw [List.reverse_reverse])
      all_goals first
        | (have := key 0; omega)
        | (have := key 1; omega)
        | (have := key 2; omega)
    · have hc2 : c.reverse ∉ six := fun h => hc (by simpa using reverse_mem_six h)
      have z : ∀ (s : Multiset (List (Fin 3))), ValidP s → ∀ d, d ∉ six → s.count d = 0 :=
        fun s hs d hd => Multiset.count_eq_zero.mpr (fun h => hd (mem_six_of_valid (hs d h)))
      rw [z p hp c hc, z p hp _ hc2, z q hq c hc, z q hq _ hc2]
  · rintro ⟨P, Q, hP, hQ, he⟩ x y
    have := congrArg (fun s => margZ s x y) he
    simp only [margZ_add, margZ_balanced hP, margZ_balanced hQ, add_zero] at this
    exact this

/-- So two settled strict profiles with the same margins have the same lottery, for any rule. -/
theorem settled_eq_of_margins {L : Rule 3} {p q : Multiset (List (Fin 3))} (hp : ValidP p)
    (hq : ValidP q) (sp : Settled L p) (sq : Settled L q) (hm : ∀ x y, margZ p x y = margZ q x y) :
    L p = L q := by
  obtain ⟨P, Q, hP, hQ, he⟩ := (margins_eq_iff hp hq).mp hm
  rw [← sp P hP, he, sq Q hQ]

lemma map_map_perm (τ : Equiv.Perm (Fin m)) (p : Multiset (List (Fin m))) :
    (p.map (List.map τ)).map (List.map τ.symm) = p := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id p]
  congr 1
  funext b; simp [Function.comp_def]

lemma validP_map (τ : Equiv.Perm (Fin m)) {p : Multiset (List (Fin m))} (hp : ValidP p) :
    ValidP (p.map (List.map τ)) := fun c hc => by
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hc
  exact validB_map τ (hp b hb)

/-- For a neutral rule, a renaming of a settled strict profile is settled. -/
theorem settled_map {L : Rule m} (hn : Neutral L) (τ : Equiv.Perm (Fin m))
    {p : Multiset (List (Fin m))} (hp : ValidP p) (sp : Settled L p) :
    Settled L (p.map (List.map τ)) := by
  intro q hq
  have hq' : Balanced (q.map (List.map τ.symm)) := balanced_map τ.symm hq
  have e : p.map (List.map τ) + q = (p + q.map (List.map τ.symm)).map (List.map τ) := by
    rw [Multiset.map_add, ← map_map_perm τ.symm q]
    simp
  funext y
  rw [e]
  have h1 := hn τ (p + q.map (List.map τ.symm)) (validP_add hp (validP_balanced hq')) (τ.symm y)
  have h2 := hn τ p hp (τ.symm y)
  simp only [Equiv.apply_symm_apply] at h1 h2
  rw [h1, h2, sp _ hq']

/-- The turn a ↦ b ↦ c ↦ a. -/
def turn : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide
  right_inv := by decide

lemma f_turn : ∀ b ∈ six, ∀ x y : Fin 3, f x y (b.map turn) = f (turn.symm x) (turn.symm y) b := by
  decide

lemma coef_turn : ∀ u v : Fin 3,
    f (turn.symm u) (turn.symm v) (r 0) - f (turn.symm u) (turn.symm v) (r 1) -
      f (turn.symm u) (turn.symm v) (r 2) = f u v (r 0) - f u v (r 1) - f u v (r 2) := by
  decide

lemma margZ_turn {p : Multiset (List (Fin 3))} (hp : ValidP p) (x y : Fin 3) :
    margZ (p.map (List.map turn)) x y = margZ p (turn.symm x) (turn.symm y) := by
  rw [margZ_eq, margZ_eq, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun b hb =>
    f_turn b (mem_six_of_valid (hp b hb)) x y)

/-- **Proposition 23 (b).** For a neutral lottery rule on three alternatives, at a settled
strict profile whose three margins (a over b, b over c, c over a) are equal, the lottery is
uniform. -/
theorem uniform_of_equal_margins {L : Rule 3} (hlot : Lottery L) (hn : Neutral L)
    {p : Multiset (List (Fin 3))} (hp : ValidP p) (sp : Settled L p)
    (h1 : margZ p 0 1 = margZ p 1 2) (h2 : margZ p 1 2 = margZ p 2 0) (x : Fin 3) :
    L p x = 1 / 3 := by
  -- the margins of the turned profile are those of `p`
  have hm : ∀ u v, margZ (p.map (List.map turn)) u v = margZ p u v := by
    intro u v
    rw [margZ_turn hp, marg_eq_D hp, marg_eq_D hp]
    obtain ⟨a1, a2, a3⟩ := D_of_margins hp
    have e0 : D 0 p = margZ p 0 1 := by omega
    have e1 : D 1 p = -margZ p 0 1 := by omega
    have e2 : D 2 p = -margZ p 0 1 := by omega
    rw [e0, e1, e2]
    have := coef_turn u v
    linear_combination this * margZ p 0 1
  have hL : L (p.map (List.map turn)) = L p :=
    settled_eq_of_margins (validP_map turn hp) hp (settled_map hn turn hp sp) sp hm
  have hfix : ∀ y, L p (turn y) = L p y := fun y => by
    have := hn turn p hp y
    rwa [hL] at this
  have h01 : L p 1 = L p 0 := hfix 0
  have h12 : L p 2 = L p 1 := hfix 1
  have hsum := hlot p hp
  rw [Fin.sum_univ_three, h12, h01] at hsum
  fin_cases x <;> simp <;> linarith [h01, h12]

/-! ### Proposition 21 (b): the line of classes -/

section Classes

variable {α : Type*} (R : α → α → Prop)

/-- Every two elements are related one way or the other. -/
def Complete : Prop := ∀ x y, R x y ∨ R y x

/-- Reachability along the claims. -/
abbrev Reach : α → α → Prop := Relation.ReflTransGen R

variable {R}

/-- Heights meet the claims exactly when they do not rise along a chain of claims. -/
theorem meets_iff_reach {β : Type*} [Preorder β] (h : α → β) :
    (∀ x y, R x y → h y ≤ h x) ↔ ∀ x y, Reach R x y → h y ≤ h x := by
  constructor
  · intro H x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ hbc ih => exact (H _ _ hbc).trans ih
  · intro H x y hxy
    exact H x y (Relation.ReflTransGen.single hxy)

/-- Heights that meet the claims are equal along a closed chain. -/
theorem meets_level {β : Type*} [PartialOrder β] {h : α → β} (H : ∀ x y, R x y → h y ≤ h x)
    {x y : α} (hxy : Reach R x y) (hyx : Reach R y x) : h x = h y :=
  le_antisymm ((meets_iff_reach h).mp H y x hyx) ((meets_iff_reach h).mp H x y hxy)

theorem reach_total (hc : Complete R) (x y : α) : Reach R x y ∨ Reach R y x :=
  (hc x y).imp Relation.ReflTransGen.single Relation.ReflTransGen.single

/-- If `y` does not reach `x`, every member of the class of `x` strictly beats every member of
the class of `y`. -/
theorem class_beats (hc : Complete R) {x y : α} (hyx : ¬ Reach R y x) {x' y' : α}
    (hx' : Reach R x' x) (hy' : Reach R y y') : R x' y' ∧ ¬ R y' x' := by
  have hn : ¬ R y' x' := fun h =>
    hyx (hy'.trans ((Relation.ReflTransGen.single h).trans hx'))
  exact ⟨(hc x' y').resolve_right hn, hn⟩

open Classical in
/-- The finest heights: the number of elements that `x` reaches. -/
noncomputable def finest [Fintype α] (R : α → α → Prop) (x : α) : ℕ :=
  (Finset.univ.filter fun z => Reach R x z).card

open Classical in
theorem finest_le_iff [Fintype α] (hc : Complete R) (x y : α) :
    finest R y ≤ finest R x ↔ Reach R x y := by
  constructor
  · intro hle
    by_contra hxy
    have hyx : Reach R y x := (reach_total hc x y).resolve_left hxy
    have hss : (Finset.univ.filter fun z => Reach R x z) ⊂
        (Finset.univ.filter fun z => Reach R y z) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun he => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hyx.trans hz
      · have : y ∈ Finset.univ.filter fun z => Reach R x z := by
          rw [he]; simp [Relation.ReflTransGen.refl]
        simp at this
        exact hxy this
    have := Finset.card_lt_card hss
    unfold finest at hle
    omega
  · intro hxy
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hxy.trans hz

theorem finest_meets [Fintype α] (hc : Complete R) : ∀ x y, R x y → finest R y ≤ finest R x :=
  fun x y hxy => (finest_le_iff hc x y).mpr (Relation.ReflTransGen.single hxy)

/-- In the finest heights two elements are level exactly when they lie on a common closed
chain. -/
theorem finest_eq_iff [Fintype α] (hc : Complete R) (x y : α) :
    finest R x = finest R y ↔ Reach R x y ∧ Reach R y x := by
  rw [le_antisymm_iff, finest_le_iff hc, finest_le_iff hc]
  exact and_comm

/-- **Proposition 21 (b).** For a complete relation on a finite set, heights (in any preorder)
meet the claims exactly when they are a coarsening of the finest heights, the line of the
classes of closed chains. -/
theorem meets_iff_coarsening [Fintype α] (hc : Complete R) {β : Type*} [Preorder β] (h : α → β) :
    (∀ x y, R x y → h y ≤ h x) ↔ ∀ x y, finest R y ≤ finest R x → h y ≤ h x := by
  simp only [finest_le_iff hc]
  exact meets_iff_reach h

/-! ### Proposition 21 (a) and (c), and the top level -/

/-- Heights that also put every strict step above exist only if no closed chain has one. -/
theorem no_strict_back {β : Type*} [Preorder β] {h : α → β} (H : ∀ x y, R x y → h y ≤ h x)
    (Hs : ∀ x y, R x y → ¬ R y x → h y < h x) {x y : α} (hxy : R x y) (hyx : ¬ R y x) :
    ¬ Reach R y x := fun hr =>
  (Hs x y hxy hyx).not_ge ((meets_iff_reach h).mp H y x hr)

/-- **Proposition 21 (a).** Heights that meet "above" in full exist exactly when no closed chain
has a strict step. -/
theorem above_iff [Fintype α] (hc : Complete R) :
    (∃ h : α → ℕ, (∀ x y, R x y → h y ≤ h x) ∧ ∀ x y, R x y → ¬ R y x → h y < h x) ↔
      ∀ x y, R x y → ¬ R y x → ¬ Reach R y x := by
  constructor
  · rintro ⟨h, H, Hs⟩ x y hxy hyx
    exact no_strict_back H Hs hxy hyx
  · intro h
    exact ⟨finest R, finest_meets hc, fun x y hxy hyx =>
      not_le.1 fun hle => h x y hxy hyx ((finest_le_iff hc y x).1 hle)⟩

/-- For a relation in which every pair is compared the condition is transitivity. -/
theorem no_strict_back_iff_trans (hc : Complete R) :
    (∀ x y, R x y → ¬ R y x → ¬ Reach R y x) ↔ ∀ x y z, R x y → R y z → R x z := by
  constructor
  · intro h x y z hxy hyz
    by_contra hxz
    exact h z x ((hc x z).resolve_left hxz) hxz
      ((Relation.ReflTransGen.single hxy).tail hyz)
  · intro h x y hxy hyx hr
    apply hyx
    clear hyx hxy
    induction hr with
    | refl => exact (hc y y).elim id id
    | tail _ hbc ih => exact h _ _ _ ih hbc

/-- The top level of the finest heights: those who reach everybody. -/
theorem top_iff [Fintype α] (hc : Complete R) (x : α) :
    (∀ y, finest R y ≤ finest R x) ↔ ∀ y, Reach R x y :=
  forall_congr' fun y => finest_le_iff hc x y

/-- **The top level is the top cycle**: it is not empty, every member strictly beats every other
alternative, and it lies in every non-empty set with that property. -/
theorem top_cycle [Fintype α] [Nonempty α] (hc : Complete R) :
    (∃ x, ∀ y, Reach R x y) ∧
      (∀ x y, (∀ z, Reach R x z) → (¬ ∀ z, Reach R y z) → R x y ∧ ¬ R y x) ∧
      ∀ S : Set α, S.Nonempty → (∀ x ∈ S, ∀ y ∉ S, R x y ∧ ¬ R y x) →
        ∀ x, (∀ y, Reach R x y) → x ∈ S := by
  refine ⟨?_, fun x y hx hy => ?_, fun S ⟨s, hs⟩ hS x hx => ?_⟩
  · obtain ⟨x, hx⟩ := Finite.exists_max (finest R)
    exact ⟨x, (top_iff hc x).1 hx⟩
  · have hn : ¬ R y x := fun h => hy fun z => (Relation.ReflTransGen.single h).trans (hx z)
    exact ⟨(hc x y).resolve_right hn, hn⟩
  · by_contra hxS
    have key : ∀ z, Reach R x z → z ∉ S := fun z hz => by
      induction hz with
      | refl => exact hxS
      | tail _ hbc ih => exact fun hcS => (hS _ hcS _ ih).2 hbc
    exact key s (hx s) hs

/-- **Proposition 21 (c).** With `x` beating `y`, the two are level exactly when some chain leads
back. -/
theorem level_iff_back [Fintype α] (hc : Complete R) {x y : α} (hxy : R x y) :
    finest R x = finest R y ↔ Reach R y x := by
  rw [finest_eq_iff hc]
  exact and_iff_right (Relation.ReflTransGen.single hxy)

/-- **Proposition 21 (c).** The finest heights are renamed with the alternatives. -/
theorem finest_perm [Fintype α] (τ : Equiv.Perm α) (x : α) :
    finest (fun a b => R (τ a) (τ b)) x = finest R (τ x) := by
  classical
  have key : ∀ a b, Reach (fun a b => R (τ a) (τ b)) a b ↔ Reach R (τ a) (τ b) := fun a b => by
    constructor
    · intro h
      exact Relation.ReflTransGen.lift (p := R) τ (fun _ _ h => h) _ _ h
    · intro h
      have := Relation.ReflTransGen.lift (p := fun a b => R (τ a) (τ b)) τ.symm
        (fun u v (huv : R u v) => by
          change R (τ (τ.symm u)) (τ (τ.symm v))
          simpa using huv) _ _ h
      simpa [Function.onFun] using this
  unfold finest
  refine Finset.card_bij (fun z _ => τ z) (fun z hz => ?_) (fun _ _ _ _ h => τ.injective h)
    fun z hz => ⟨τ.symm z, ?_, by simp⟩
  · simpa [key] using hz
  · simpa [key] using hz

end Classes

/-! ### Proposition 22 (b): where the maximal lottery is unique -/

section Unique

open ClonesMaximal

/-- Renaming the alternatives renames the maximal lotteries. -/
lemma isMaxL_perm (G : Fin 3 → Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)) (π : Fin 3 → ℝ) :
    IsMaxL (fun a b => G (τ a) (τ b)) (π ∘ τ) ↔ IsMaxL G π := by
  unfold IsMaxL
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => by simpa using h1 (τ.symm a), ?_, fun b => ?_⟩
    · rw [← h2]; exact (Equiv.sum_comp τ π).symm
    · have := h3 (τ.symm b)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      rwa [Equiv.sum_comp τ (fun a => π a * G a b)] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => h1 (τ a), ?_, fun b => ?_⟩
    · rw [← h2]; exact Equiv.sum_comp τ π
    · simp only [Function.comp_apply]
      rw [Equiv.sum_comp τ (fun a => π a * G a (τ b))]
      exact h3 (τ b)

lemma skew_perm {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) (τ : Equiv.Perm (Fin 3)) :
    Skew (fun a b => G (τ a) (τ b)) := fun _ _ => hG _ _

/-- The three conditions of a maximal lottery for three alternatives. -/
lemma isMaxL_three {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) (π : Fin 3 → ℝ) :
    IsMaxL G π ↔ (0 ≤ π 0 ∧ 0 ≤ π 1 ∧ 0 ≤ π 2) ∧ π 0 + π 1 + π 2 = 1 ∧
      0 ≤ -π 1 * G 0 1 + π 2 * G 2 0 ∧ 0 ≤ π 0 * G 0 1 - π 2 * G 1 2 ∧
      0 ≤ -π 0 * G 2 0 + π 1 * G 1 2 := by
  have h00 : G 0 0 = 0 := by linarith [hG 0 0]
  have h11 : G 1 1 = 0 := by linarith [hG 1 1]
  have h22 : G 2 2 = 0 := by linarith [hG 2 2]
  have h10 := hG 1 0; have h21 := hG 2 1; have h02 := hG 0 2
  unfold IsMaxL
  simp only [Fin.forall_fin_succ, Fin.sum_univ_three, IsEmpty.forall_iff, and_true]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h00, h11, h22, h10, h21, h02]
  constructor
  · rintro ⟨⟨a, b, c⟩, s, d, e, f⟩
    exact ⟨⟨a, b, c⟩, s, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨a, b, c⟩, s, d, e, f⟩
    exact ⟨⟨a, b, c⟩, s, by linarith, by linarith, by linarith⟩

/-- If `a` beats every other alternative, a maximal lottery gives the others nothing. -/
lemma eq_zero_of_beats {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) {a : Fin 3}
    (ha : ∀ b, b ≠ a → 0 < G a b) {π : Fin 3 → ℝ} (hπ : IsMaxL G π) (b : Fin 3) (hb : b ≠ a) :
    π b = 0 := by
  have hcol := hπ.2.2 a
  have hle : ∀ c ∈ Finset.univ, π c * G c a ≤ 0 := by
    intro c _
    by_cases hc : c = a
    · subst hc; have := hG c c; rw [show G c c = 0 by linarith]; simp
    · rw [hG c a]; nlinarith [hπ.1 c, ha c hc]
  have hsum : ∑ c, π c * G c a = 0 := le_antisymm (Finset.sum_nonpos hle) hcol
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum b (Finset.mem_univ b)
  rw [hG b a] at this
  have hne : -G a b ≠ 0 := by linarith [ha b hb]
  exact (mul_eq_zero.mp this).resolve_right hne

/-- Some margin zero and no alternative beating both others: two maximal lotteries, when the
margin of a over b is zero. -/
lemma two_max_of_zero {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) (h01 : G 0 1 = 0)
    (hc : ¬ (0 < G 2 0 ∧ 0 < G 2 1)) :
    ∃ π π', IsMaxL G π ∧ IsMaxL G π' ∧ π ≠ π' := by
  have h21 := hG 2 1
  obtain ⟨y, hy⟩ : ∃ y, G 1 2 = y := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, G 2 0 = z := ⟨_, rfl⟩
  rw [hy] at h21
  have hc' : ¬ (0 < z ∧ y < 0) := fun h => hc ⟨hz ▸ h.1, by linarith [h.2]⟩
  simp only [isMaxL_three hG, h01, hy, hz]
  have ne : ∀ π π' : Fin 3 → ℝ, (∃ c, π c ≠ π' c) → π ≠ π' :=
    fun π π' ⟨c, hc⟩ h => hc (congrFun h c)
  -- the cases of the note: c beats a, c beats b, c beats neither
  by_cases hz0 : 0 < z
  · have hy0 : 0 ≤ y := by by_contra h; exact hc' ⟨hz0, by linarith⟩
    rcases hy0.lt_or_eq with hy0 | hy0
    · -- b beats c: the lotteries on a and b with p_a z ≤ p_b y
      have hyz : 0 < y + z := by linarith
      refine ⟨![0, 1, 0], ![y / (y + z), z / (y + z), 0], ?_, ?_, ne _ _ ⟨0, ?_⟩⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        refine ⟨⟨le_rfl, zero_le_one, le_rfl⟩, by ring, by simp, by simp, by nlinarith⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        refine ⟨⟨by positivity, by positivity, le_rfl⟩, by rw [add_zero, ← add_div,
          div_self hyz.ne'], by simp, by simp, ?_⟩
        apply le_of_eq; field_simp; ring
      · simp only [Matrix.cons_val_zero]
        exact (div_pos hy0 hyz).ne
    · -- b ties c: all lotteries on b and c
      subst hy0
      refine ⟨![0, 1, 0], ![0, 0, 1], ?_, ?_, ne _ _ ⟨1, by simp⟩⟩
      · simp
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        refine ⟨⟨le_rfl, le_rfl, zero_le_one⟩, by ring, by linarith, by simp, by simp⟩
  · have hz0' : z ≤ 0 := not_lt.mp hz0
    by_cases hy0 : y < 0
    · rcases hz0'.lt_or_eq with hz0' | hz0'
      · -- c beats b and a beats c: the lotteries on a and b with p_b (−y) ≤ p_a (−z)
        have hyz : y + z < 0 := by linarith
        refine ⟨![1, 0, 0], ![y / (y + z), z / (y + z), 0], ?_, ?_, ne _ _ ⟨1, ?_⟩⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          refine ⟨⟨zero_le_one, le_rfl, le_rfl⟩, by ring, by simp, by simp, by nlinarith⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          refine ⟨⟨div_nonneg_of_nonpos hy0.le hyz.le, div_nonneg_of_nonpos hz0'.le hyz.le,
            le_rfl⟩, by rw [add_zero, ← add_div, div_self hyz.ne], by simp, by simp, ?_⟩
          apply le_of_eq; field_simp; ring
        · simp only [Matrix.cons_val_one]
          exact (div_pos_of_neg_of_neg hz0' hyz).ne
      · -- c beats b and ties a: all lotteries on a and c
        subst hz0'
        refine ⟨![1, 0, 0], ![0, 0, 1], ?_, ?_, ne _ _ ⟨0, by simp⟩⟩
        · simp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          refine ⟨⟨le_rfl, le_rfl, zero_le_one⟩, by ring, by simp, by linarith, by simp⟩
    · -- c beats neither: all lotteries on a and b
      have hy0' : 0 ≤ y := not_lt.mp hy0
      refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ne _ _ ⟨0, by simp⟩⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        refine ⟨⟨zero_le_one, le_rfl, le_rfl⟩, by ring, by simp, by simp, by linarith⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        refine ⟨⟨le_rfl, zero_le_one, le_rfl⟩, by ring, by simp, by simp, by linarith⟩

/-- **Proposition 22 (b).** For three alternatives with skew-symmetric margins, the maximal
lottery is unique exactly when no margin is zero or some alternative beats both others. -/
theorem prop22b {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) :
    (∃! π, IsMaxL G π) ↔
      (G 0 1 ≠ 0 ∧ G 1 2 ≠ 0 ∧ G 2 0 ≠ 0) ∨ ∃ a, ∀ b, b ≠ a → 0 < G a b := by
  have t0 : turn 0 = 1 := rfl
  have t1 : turn 1 = 2 := rfl
  have t2 : turn 2 = 0 := rfl
  have s0 : turn.symm 0 = 2 := rfl
  have s1 : turn.symm 1 = 0 := rfl
  have s2 : turn.symm 2 = 1 := rfl
  constructor
  · intro hu
    by_contra hn
    push Not at hn
    obtain ⟨hz0, hbeat⟩ := hn
    have hb : ∀ a, ∃ b, b ≠ a ∧ G a b ≤ 0 := hbeat
    obtain ⟨π₀, -, hπ₀⟩ := hu
    have two : ∃ π π', IsMaxL G π ∧ IsMaxL G π' ∧ π ≠ π' := by
      by_cases hx : G 0 1 = 0
      · refine two_max_of_zero hG hx (fun ⟨h1, h2⟩ => ?_)
        obtain ⟨b, hb2, hb'⟩ := hb 2
        fin_cases b
        · exact absurd hb' (not_le.mpr h1)
        · exact absurd hb' (not_le.mpr h2)
        · exact hb2 rfl
      by_cases hy : G 1 2 = 0
      · -- turn once: the margin of b over c becomes the first
        have := two_max_of_zero (skew_perm hG turn) (show G (turn 0) (turn 1) = 0 by
            rw [t0, t1]; exact hy)
          (fun ⟨h1, h2⟩ => by
            obtain ⟨b, hb2, hb'⟩ := hb 0
            simp only [t0, t1, t2] at h1 h2
            fin_cases b
            · exact hb2 rfl
            · exact absurd hb' (not_le.mpr h1)
            · exact absurd hb' (not_le.mpr h2))
        obtain ⟨π, π', h1, h2, hne⟩ := this
        refine ⟨π ∘ turn.symm, π' ∘ turn.symm, ?_, ?_, fun h => hne ?_⟩
        · rw [← isMaxL_perm G turn]; simpa [Function.comp_def] using h1
        · rw [← isMaxL_perm G turn]; simpa [Function.comp_def] using h2
        · funext a; simpa using congrFun h (turn a)
      · have hz : G 2 0 = 0 := by tauto
        have := two_max_of_zero (skew_perm hG turn.symm) (show G (turn.symm 0) (turn.symm 1) = 0
            by rw [s0, s1]; exact hz)
          (fun ⟨h1, h2⟩ => by
            obtain ⟨b, hb2, hb'⟩ := hb 1
            simp only [s0, s1, s2] at h1 h2
            fin_cases b
            · exact absurd hb' (not_le.mpr h2)
            · exact hb2 rfl
            · exact absurd hb' (not_le.mpr h1))
        obtain ⟨π, π', h1, h2, hne⟩ := this
        refine ⟨π ∘ turn, π' ∘ turn, ?_, ?_, fun h => hne ?_⟩
        · rw [← isMaxL_perm G turn.symm]; simpa [Function.comp_def] using h1
        · rw [← isMaxL_perm G turn.symm]; simpa [Function.comp_def] using h2
        · funext a; simpa using congrFun h (turn.symm a)
    obtain ⟨π, π', h1, h2, hne⟩ := two
    exact hne ((hπ₀ π h1).trans (hπ₀ π' h2).symm)
  · intro h
    obtain ⟨π₀, h₀⟩ := MaximalLotteries.exists_maxL hG
    refine ⟨π₀, h₀, fun π hπ => ?_⟩
    have h10 := hG 1 0; have h21 := hG 2 1; have h02 := hG 0 2
    obtain ⟨x, hxd⟩ : ∃ x, G 0 1 = x := ⟨_, rfl⟩
    obtain ⟨y, hyd⟩ : ∃ y, G 1 2 = y := ⟨_, rfl⟩
    obtain ⟨z, hzd⟩ : ∃ z, G 2 0 = z := ⟨_, rfl⟩
    rw [hxd] at h10; rw [hyd] at h21; rw [hzd] at h02
    rw [hxd, hyd, hzd] at h
    -- no margin zero: a strict cycle, or some alternative beats both others
    have hcases : (∃ a, ∀ b, b ≠ a → 0 < G a b) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ ((0 < x ∧ 0 < y ∧ 0 < z) ∨ (x < 0 ∧ y < 0 ∧ z < 0))) := by
      rcases h with ⟨hx, hy, hz⟩ | hb
      · rcases hx.lt_or_gt with hx' | hx' <;> rcases hy.lt_or_gt with hy' | hy' <;>
          rcases hz.lt_or_gt with hz' | hz'
        · exact Or.inr ⟨hx, hy, hz, Or.inr ⟨hx', hy', hz'⟩⟩
        · exact Or.inl ⟨2, fun b hb => by fin_cases b <;> simp_all⟩
        · exact Or.inl ⟨1, fun b hb => by fin_cases b <;> simp_all⟩
        · exact Or.inl ⟨1, fun b hb => by fin_cases b <;> simp_all⟩
        · exact Or.inl ⟨0, fun b hb => by fin_cases b <;> simp_all⟩
        · exact Or.inl ⟨2, fun b hb => by fin_cases b <;> simp_all⟩
        · exact Or.inl ⟨0, fun b hb => by fin_cases b <;> simp_all⟩
        · exact Or.inr ⟨hx, hy, hz, Or.inl ⟨hx', hy', hz'⟩⟩
      · exact Or.inl hb
    rcases hcases with ⟨a, ha⟩ | ⟨hx, hy, hz, hsign⟩
    · have e : ∀ ρ, IsMaxL G ρ → ∀ c, ρ c = if c = a then 1 else 0 := by
        intro ρ hρ c
        have hz : ∀ b, b ≠ a → ρ b = 0 := fun b hb => eq_zero_of_beats hG ha hρ b hb
        split_ifs with hc
        · subst hc
          have := hρ.2.1
          rwa [Finset.sum_eq_single c (fun b _ hb => hz b hb) (by simp)] at this
        · exact hz c hc
      funext c; rw [e π hπ c, e π₀ h₀ c]
    · have hs : x + y + z ≠ 0 := by
        rcases hsign with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> intro h <;> linarith
      have e : ∀ ρ, IsMaxL G ρ → ρ 0 * (x + y + z) = y ∧ ρ 1 * (x + y + z) = z ∧
          ρ 2 * (x + y + z) = x := by
        intro ρ hρ
        rw [isMaxL_three hG, hxd, hyd, hzd] at hρ
        obtain ⟨⟨a0, a1, a2⟩, s, c0, c1, c2⟩ := hρ
        -- z A + x B + y C = 0 with A, B, C ≥ 0 and x, y, z of one sign
        have hid : z * (ρ 0 * x - ρ 2 * y) + x * (-ρ 0 * z + ρ 1 * y) +
            y * (-ρ 1 * x + ρ 2 * z) = 0 := by ring
        have hA : ρ 0 * x - ρ 2 * y = 0 ∧ -ρ 0 * z + ρ 1 * y = 0 := by
          rcases hsign with ⟨px, py, pz⟩ | ⟨px, py, pz⟩
          · constructor <;> nlinarith [mul_nonneg pz.le c1, mul_nonneg px.le c2,
              mul_nonneg py.le c0]
          · constructor <;> nlinarith [mul_nonneg_of_nonpos_of_nonpos pz.le (neg_nonpos.mpr c1),
              mul_nonneg_of_nonpos_of_nonpos px.le (neg_nonpos.mpr c2),
              mul_nonneg_of_nonpos_of_nonpos py.le (neg_nonpos.mpr c0)]
        obtain ⟨hA, hB⟩ := hA
        have e0 : ρ 0 * (x + y + z) = y := by
          apply mul_left_cancel₀ hy
          linear_combination y ^ 2 * s + y * hA - y * hB
        have e1 : ρ 1 * (x + y + z) = z := by
          apply mul_left_cancel₀ hy
          linear_combination (x + y + z) * hB + z * e0
        have e2 : ρ 2 * (x + y + z) = x := by
          apply mul_left_cancel₀ hy
          linear_combination -(x + y + z) * hA + x * e0
        exact ⟨e0, e1, e2⟩
      obtain ⟨p0, p1, p2⟩ := e π hπ
      obtain ⟨q0, q1, q2⟩ := e π₀ h₀
      funext c
      fin_cases c
      · exact mul_right_cancel₀ hs (p0.trans q0.symm)
      · exact mul_right_cancel₀ hs (p1.trans q1.symm)
      · exact mul_right_cancel₀ hs (p2.trans q2.symm)

/-! ### Proposition 22 (a) and (c): the two sets of profiles -/

/-- The claims of a profile with the margins `G`: `x` is not below `y`. -/
def claims (G : Fin 3 → Fin 3 → ℝ) (x y : Fin 3) : Prop := 0 ≤ G x y

lemma claims_complete {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) : Complete (claims G) := fun x y => by
  unfold claims
  rw [hG y x]
  rcases le_total 0 (G x y) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- The set B: "above" in full has no heights. -/
def NoHeights (G : Fin 3 → Fin 3 → ℝ) : Prop :=
  ¬∃ h : Fin 3 → ℕ, (∀ x y, claims G x y → h y ≤ h x) ∧
    ∀ x y, claims G x y → ¬ claims G y x → h y < h x

lemma trans_three {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) :
    (∀ x y z, claims G x y → claims G y z → claims G x z) ↔
      (0 ≤ G 0 1 → 0 ≤ G 1 2 → G 2 0 ≤ 0) ∧ (0 ≤ G 1 2 → 0 ≤ G 2 0 → G 0 1 ≤ 0) ∧
      (0 ≤ G 2 0 → 0 ≤ G 0 1 → G 1 2 ≤ 0) ∧ (G 0 1 ≤ 0 → G 1 2 ≤ 0 → 0 ≤ G 2 0) ∧
      (G 1 2 ≤ 0 → G 2 0 ≤ 0 → 0 ≤ G 0 1) ∧ (G 2 0 ≤ 0 → G 0 1 ≤ 0 → 0 ≤ G 1 2) := by
  have h00 : G 0 0 = 0 := by linarith [hG 0 0]
  have h11 : G 1 1 = 0 := by linarith [hG 1 1]
  have h22 : G 2 2 = 0 := by linarith [hG 2 2]
  have h10 := hG 1 0; have h21 := hG 2 1; have h02 := hG 0 2
  unfold claims
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · have := h 0 1 2 a b; linarith
    · have := h 1 2 0 a b; linarith
    · have := h 2 0 1 a b; linarith
    · exact h 2 1 0 (by linarith) (by linarith)
    · exact h 0 2 1 (by linarith) (by linarith)
    · exact h 1 0 2 (by linarith) (by linarith)
  · rintro ⟨a, b, c, d, e, f⟩ x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h11, h22, h10, h21, h02] <;>
      grind

/-- **Proposition 22 (a).** "Above" in full has no heights exactly on the two closed cycle cones
without the origin. -/
theorem prop22a {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) :
    NoHeights G ↔ ((0 ≤ G 0 1 ∧ 0 ≤ G 1 2 ∧ 0 ≤ G 2 0) ∨ (G 0 1 ≤ 0 ∧ G 1 2 ≤ 0 ∧ G 2 0 ≤ 0)) ∧
      ¬(G 0 1 = 0 ∧ G 1 2 = 0 ∧ G 2 0 = 0) := by
  unfold NoHeights
  rw [above_iff (claims_complete hG), no_strict_back_iff_trans (claims_complete hG), trans_three hG]
  grind

lemma beats_three {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) :
    (∃ a, ∀ b, b ≠ a → 0 < G a b) ↔ (0 < G 0 1 ∧ G 2 0 < 0) ∨ (0 < G 1 2 ∧ G 0 1 < 0) ∨
      (0 < G 2 0 ∧ G 1 2 < 0) := by
  have h10 := hG 1 0; have h21 := hG 2 1; have h02 := hG 0 2
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact Or.inl ⟨ha 1 (by decide), by have := ha 2 (by decide); simp at this; linarith⟩
    · exact Or.inr (Or.inl ⟨ha 2 (by decide), by have := ha 0 (by decide); simp at this; linarith⟩)
    · exact Or.inr (Or.inr ⟨ha 0 (by decide), by have := ha 1 (by decide); simp at this; linarith⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, fun b hb => ?_⟩
      have : b = 1 ∨ b = 2 := by omega
      rcases this with rfl | rfl <;> linarith
    · refine ⟨1, fun b hb => ?_⟩
      have : b = 0 ∨ b = 2 := by omega
      rcases this with rfl | rfl <;> linarith
    · refine ⟨2, fun b hb => ?_⟩
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> linarith

/-- **Proposition 22 (c), B without U**: the strict cycles. -/
theorem prop22c_cycles {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) :
    (NoHeights G ∧ ∃! π, IsMaxL G π) ↔
      (0 < G 0 1 ∧ 0 < G 1 2 ∧ 0 < G 2 0) ∨ (G 0 1 < 0 ∧ G 1 2 < 0 ∧ G 2 0 < 0) := by
  rw [prop22a hG, prop22b hG, beats_three hG]
  grind

/-- **Proposition 22 (c), U without B**: the full tie, and two alternatives that tie and both beat
the third. -/
theorem prop22c_ties {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) :
    (¬ NoHeights G ∧ ¬∃! π, IsMaxL G π) ↔
      (G 0 1 = 0 ∧ G 1 2 = 0 ∧ G 2 0 = 0) ∨ (G 0 1 = 0 ∧ 0 < G 1 2 ∧ G 2 0 < 0) ∨
        (G 1 2 = 0 ∧ 0 < G 2 0 ∧ G 0 1 < 0) ∨ (G 2 0 = 0 ∧ 0 < G 0 1 ∧ G 1 2 < 0) := by
  rw [prop22a hG, prop22b hG, beats_three hG]
  grind

/-- **Proposition 22 (c), what B and U share**: the faces and edges of the cycle cones. -/
theorem prop22c_both {G : Fin 3 → Fin 3 → ℝ} (hG : Skew G) :
    (NoHeights G ∧ ¬∃! π, IsMaxL G π) ↔
      ((0 ≤ G 0 1 ∧ 0 ≤ G 1 2 ∧ 0 ≤ G 2 0) ∨ (G 0 1 ≤ 0 ∧ G 1 2 ≤ 0 ∧ G 2 0 ≤ 0)) ∧
        (G 0 1 = 0 ∨ G 1 2 = 0 ∨ G 2 0 = 0) ∧ ¬(G 0 1 = 0 ∧ G 1 2 = 0 ∧ G 2 0 = 0) := by
  rw [prop22a hG, prop22b hG, beats_three hG]
  grind

end Unique

end AboveAndTie
