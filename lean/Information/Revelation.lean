/-
  Propositions 2, 3 and 4 of *What a Ballot Reveals*
  (`notes/strategy/strategic-information/revelation.md`, Sections 2 to 4).

  Proposition 3, certainty reveals least. A method chooses a single winner
  from the ballots, without chance; the voter's belief gives probabilities
  `p j` to k possibilities for the other ballots, and `w j b` is the winner in
  possibility j when the voter casts b. The lottery of b is `lot p w b`.
  * `menu_card`: the menu has at most m^k different lotteries, since a
    lottery is determined by the k winners.
  * `certainty`: under certainty the lotteries are sure winners `w b`. A voter
    with a unique best winner (`BestUnique`) chooses it. If the ballot reveals
    the comparison of i and j (`Reveals`: two voters with the same unique best
    winner agree on i against j), then every attainable winner is i or j: a
    third candidate c could be the favourite of voters on both sides.

  Proposition 4, the theorem of Gibbard and Satterthwaite. A method g gives a
  winner for every profile of ballots, and φ fills in a ballot from a
  preference. Preferences are orderings in Gibbard's sense (`Arrow.IsOrdering`,
  ties allowed), as in `Gibbard73.lean`.
  * `prop4`: if φ P is a dominant ballot for every voter at every ordering P,
    whatever the other ballots are, and the composite `fillComp g φ` reaches
    three different winners, then on the ballots filled in by φ the method is
    a dictatorship: some voter can force every winner that filled ballots can
    reach. The proof is the revelation principle. The composite, on its range
    (`Composition.GameForm.ofRange`), is straightforward: an ordering of the
    reachable winners lifts to an ordering of all candidates with the others
    at the bottom (`lift`), and reporting the lifted ordering is dominant
    since its filled ballot is. Gibbard's theorem (`Gibbard73.gibbard`) gives
    the dictator.

  Proposition 2, revealed comparisons as edges. The menu is a finite set S
  of points (the lotteries P(b)), a voter's utilities u score a point x by
  u · x (`val`), and x is the unique best point for u (`IsBest`). The menu
  reveals the comparison of i and j (`RevealsM`) if two voters with the
  same unique best point agree on i against j.
  * `prop2_first`: statement 1, the definition read as the note does.
  * `prop2_edge`: statement 2. Let u₀ lie on the wall u_i = u_j at a generic
    point: every utility within δ of u₀ off the wall has a unique best
    point. Then near u₀ the best point is one vertex v on the side of i and
    one vertex v′ on the side of j, and v − v′ = c (e_i − e_j) with c > 0.
    The proof is the note's: on each side the best point is constant, since
    the half-balls are connected and the sets where a given point is the
    unique best are open (`best_const`); both are best on the wall near u₀,
    by continuity; so u · (v − v′) vanishes on an open piece of the wall,
    and v − v′ is orthogonal to the wall. The entries of v − v′ need not be
    known to add up to zero: the wall in utility space contains the
    constant direction, so orthogonality alone gives a multiple of
    e_i − e_j. Revealing makes v ≠ v′, and v is best on the side of i, so
    c > 0.

  Not here: Proposition 1 (menus as polytopes), an observation. Proposition 4
  for strict rankings is in `RevelationStrict.lean`.
-/

module

public import Mathlib
public import Alignment.Composition

@[expose] public section

open Finset

namespace Revelation

/-! ### Proposition 3 -/

section Menu

variable {Bal X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

/-- The lottery of a ballot: the probability of each candidate, over the k
    possibilities for the other ballots. -/
def lot (p : Fin k → ℝ) (w : Fin k → Bal → X) (b : Bal) (x : X) : ℝ :=
  ∑ j, if w j b = x then p j else 0

open Classical in
/-- **The menu is small.** At most m^k different lotteries. -/
theorem menu_card (p : Fin k → ℝ) (w : Fin k → Bal → X) (B : Finset Bal) :
    (B.image (lot p w)).card ≤ Fintype.card X ^ k := by
  have e : B.image (lot p w) =
      (B.image fun b j => w j b).image (fun τ x => ∑ j, if τ j = x then p j else 0) := by
    rw [Finset.image_image]
    rfl
  rw [e]
  calc _ ≤ (B.image fun b j => w j b).card := card_image_le
    _ ≤ Fintype.card (Fin k → X) := card_le_univ _
    _ = Fintype.card X ^ k := by simp

/-- Under certainty: x is attainable and better for the voter than every
    other attainable winner. -/
def BestUnique (u : X → ℝ) (w : Bal → X) (x : X) : Prop :=
  (∃ b, w b = x) ∧ ∀ b, w b ≠ x → u (w b) < u x

/-- The ballot reveals the comparison of i and j: two voters with the same
    unique best winner agree on whether they prefer i to j. -/
def Reveals (w : Bal → X) (i j : X) : Prop :=
  ∀ (u v : X → ℝ) x, BestUnique u w x → BestUnique v w x → (u j < u i ↔ v j < v i)

omit [Fintype X] in
/-- **Certainty reveals least.** If the ballot reveals the comparison of i and
    j, only i and j can be made to win. -/
theorem certainty (w : Bal → X) {i j : X} (hij : i ≠ j) (h : Reveals w i j) (b : Bal) :
    w b = i ∨ w b = j := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hci, hcj⟩ := hc
  generalize hcdef : w b = c at hci hcj
  let u : X → ℝ := fun y => if y = c then 2 else if y = i then 1 else 0
  let v : X → ℝ := fun y => if y = c then 2 else if y = j then 1 else 0
  have hu : BestUnique u w c := ⟨⟨b, hcdef⟩, fun b' hb' => by
    simp only [u]
    split_ifs <;> first | (exfalso; tauto) | norm_num⟩
  have hv : BestUnique v w c := ⟨⟨b, hcdef⟩, fun b' hb' => by
    simp only [v]
    split_ifs <;> first | (exfalso; tauto) | norm_num⟩
  have := h u v c hu hv
  simp [u, v, Ne.symm hci, Ne.symm hcj, Ne.symm hij, hij] at this
  norm_num at this

end Menu

/-! ### Proposition 4 -/

section GS

open Arrow Gibbard73 Composition

variable {X I Bal : Type} [DecidableEq X] [DecidableEq I]

/-- Orderings in Gibbard's sense. -/
abbrev Ord (X : Type) := {P : Rel X // IsOrdering P}

/-- The method composed with the way of filling in the ballot. -/
def fillComp (g : (I → Bal) → X) (φ : Rel X → Bal) : (I → Ord X) → X :=
  fun Q => g fun i => φ (Q i).1

open Classical in
/-- An ordering of the reachable winners, extended to all candidates with the
    unreachable ones at the bottom. -/
noncomputable def lift (h : (I → Ord X) → X) (P : Rel (Range h)) : Rel X := fun x y =>
  if hx : ∃ s, h s = x then (if hy : ∃ s, h s = y then P ⟨x, hx⟩ ⟨y, hy⟩ else true) else false

omit [DecidableEq X] [DecidableEq I] in
lemma lift_ord (h : (I → Ord X) → X) {P : Rel (Range h)} (hP : IsOrdering P) :
    IsOrdering (lift h P) where
  asymm := by
    intro x y hxy
    by_cases hx : ∃ s, h s = x <;> by_cases hy : ∃ s, h s = y <;>
      simp [lift, hx, hy] at hxy ⊢
    exact hP.asymm _ _ hxy
  negTrans := by
    intro x y z hxz
    by_cases hx : ∃ s, h s = x <;> by_cases hy : ∃ s, h s = y <;> by_cases hz : ∃ s, h s = z <;>
      simp [lift, hx, hy, hz] at hxz ⊢
    exact hP.negTrans _ _ _ hxz

omit [DecidableEq X] [DecidableEq I] in
lemma lift_range (h : (I → Ord X) → X) (P : Rel (Range h)) (Q Q' : I → Ord X) :
    lift h P (h Q) (h Q') = P (toRange h Q) (toRange h Q') := by
  simp [lift, toRange]

/-- **Proposition 4.** If filling in the ballot from the preference is always
    a dominant ballot, and filled ballots can make three different winners,
    then on filled ballots the method is a dictatorship. -/
theorem prop4 (g : (I → Bal) → X) (allX : List X) (hallX : ∀ x, x ∈ allX) (allI : List I)
    (hallI : ∀ i, i ∈ allI) (φ : Rel X → Bal)
    (hφ : ∀ P : Rel X, IsOrdering P → ∀ k, Dominant g P k (φ P))
    (Q₁ Q₂ Q₃ : I → Ord X) (h₁₂ : fillComp g φ Q₁ ≠ fillComp g φ Q₂)
    (h₁₃ : fillComp g φ Q₁ ≠ fillComp g φ Q₃) (h₂₃ : fillComp g φ Q₂ ≠ fillComp g φ Q₃) :
    ∃ k, ∀ Q₀ : I → Ord X, ∃ t : Ord X, ∀ Q, Q k = t → fillComp g φ Q = fillComp g φ Q₀ := by
  let Gf := GameForm.ofRange (fillComp g φ) allX hallX allI hallI Q₁ Q₂ Q₃ h₁₂ h₁₃ h₂₃
  have hs : Straightforward Gf.g := by
    intro P hP k
    refine ⟨⟨lift (fillComp g φ) P, lift_ord _ hP⟩, fun Q => ?_⟩
    have hd := hφ (lift (fillComp g φ) P) (lift_ord _ hP) k (fun i => φ (Q i).1)
    have e : upd (fun i => φ (Q i).1) k (φ (lift (fillComp g φ) P)) =
        fun i => φ ((upd Q k ⟨lift (fillComp g φ) P, lift_ord _ hP⟩) i).1 := by
      funext i
      unfold upd
      split_ifs <;> rfl
    rw [e] at hd
    show P (toRange (fillComp g φ) Q)
      (toRange (fillComp g φ) (upd Q k ⟨lift (fillComp g φ) P, lift_ord _ hP⟩)) = false
    rw [← lift_range (fillComp g φ) P Q (upd Q k ⟨lift (fillComp g φ) P, lift_ord _ hP⟩)]
    exact hd
  obtain ⟨k, hk⟩ := gibbard Gf hs
  exact ⟨k, (isDictator_toRange (fillComp g φ) k).mp hk⟩

end GS

/-! ### Proposition 2 -/

section Prop2

open Topology Filter

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The expected utility u · x of a lottery x. -/
def val (u x : X → ℝ) : ℝ := ∑ a, u a * x a

/-- x is the unique best lottery of the menu S for the utilities u. -/
def IsBest (S : Finset (X → ℝ)) (u x : X → ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, y ≠ x → val u y < val u x

/-- The menu reveals the comparison of i and j: two voters with the same
    unique best lottery agree on whether they prefer i to j. -/
def RevealsM (S : Finset (X → ℝ)) (i j : X) : Prop :=
  ∀ u v x, IsBest S u x → IsBest S v x → (u j < u i ↔ v j < v i)

omit [DecidableEq X] in
/-- **Proposition 2, statement 1.** No lottery is the unique best one both of
    a voter who prefers i to j and of one who prefers j to i. -/
theorem prop2_first {S : Finset (X → ℝ)} {i j : X} (h : RevealsM S i j) {u v x : X → ℝ}
    (hu : IsBest S u x) (hv : IsBest S v x) (hui : u j < u i) : ¬ v i < v j :=
  fun hvj => absurd ((h u v x hu hv).1 hui) (not_lt.2 hvj.le)

lemma val_add (u x : X → ℝ) (t : ℝ) (k : X) :
    val (u + t • Pi.single k 1) x = val u x + t * x k := by
  simp [val, add_mul, sum_add_distrib, Pi.single_apply]

omit [DecidableEq X] in
lemma continuous_val (x : X → ℝ) : Continuous fun u : X → ℝ => val u x :=
  continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

lemma dist_single_le (u : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : X) :
    dist (u + t • Pi.single k 1) u ≤ t := by
  rw [dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg ht).2 fun a => ?_
  by_cases h : a = k
  · subst h; simp [abs_of_nonneg ht]
  · simp [h, ht]

omit [DecidableEq X] in
/-- On a preconnected set of utilities at each of which the best lottery is
    unique, it is the same lottery throughout. -/
lemma best_const {S : Finset (X → ℝ)} {A : Set (X → ℝ)} (hA : IsPreconnected A)
    (hgen : ∀ u ∈ A, ∃ x, IsBest S u x) {p v : X → ℝ} (hp : p ∈ A) (hv : IsBest S p v) :
    ∀ u ∈ A, IsBest S u v := by
  set U := ⋂ y ∈ S.erase v, {u : X → ℝ | val u y < val u v}
  set V := ⋃ x ∈ S.erase v, ⋂ y ∈ S.erase x, {u : X → ℝ | val u y < val u x}
  have hUo : IsOpen U := isOpen_biInter_finset fun y _ => isOpen_lt (continuous_val y)
    (continuous_val v)
  have hVo : IsOpen V := isOpen_biUnion fun x _ =>
    isOpen_biInter_finset fun y _ => isOpen_lt (continuous_val y) (continuous_val x)
  have memU : ∀ u, u ∈ U ↔ IsBest S u v := fun u => by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, mem_erase, IsBest, hv.1, true_and]
    exact ⟨fun h y hy hyv => h y ⟨hyv, hy⟩, fun h y ⟨hyv, hy⟩ => h y hy hyv⟩
  have memV : ∀ u, u ∈ V ↔ ∃ x, x ≠ v ∧ IsBest S u x := fun u => by
    simp only [V, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, mem_erase, IsBest]
    constructor
    · rintro ⟨x, ⟨hxv, hx⟩, h⟩
      exact ⟨x, hxv, hx, fun y hy hyx => h y ⟨hyx, hy⟩⟩
    · rintro ⟨x, hxv, hx, h⟩
      exact ⟨x, ⟨hxv, hx⟩, fun y ⟨hyx, hy⟩ => h y hy hyx⟩
  have hcover : A ⊆ U ∪ V := fun u hu => by
    obtain ⟨x, hx⟩ := hgen u hu
    by_cases hxv : x = v
    · subst hxv; exact Or.inl ((memU u).2 hx)
    · exact Or.inr ((memV u).2 ⟨x, hxv, hx⟩)
  intro u hu
  by_contra hnot
  have huV : u ∈ V := (hcover hu).resolve_left fun h => hnot ((memU u).1 h)
  obtain ⟨w, hwA, hwU, hwV⟩ := hA U V hUo hVo hcover ⟨p, hp, (memU p).2 hv⟩ ⟨u, hu, huV⟩
  obtain ⟨x, hxv, hx⟩ := (memV w).1 hwV
  have h1 := ((memU w).1 hwU).2 x hx.1 hxv
  have h2 := hx.2 v hv.1 (Ne.symm hxv)
  linarith

/-- **Proposition 2, statement 2.** Let the menu reveal the comparison of i
    and j, and let u₀ lie on the wall u_i = u_j at a generic point: every
    utility within δ of u₀ and off the wall has a unique best lottery. Then
    on the side of i near u₀ the best lottery is one vertex v, on the side of
    j one vertex v′, and v − v′ is a positive multiple of e_i − e_j: a voter
    who changes sides moves probability from j to i and changes nothing
    else. -/
theorem prop2_edge {S : Finset (X → ℝ)} {i j : X} (hij : i ≠ j) (h : RevealsM S i j)
    {u₀ : X → ℝ} (hw : u₀ i = u₀ j) {δ : ℝ} (hδ : 0 < δ)
    (hgen : ∀ u, dist u u₀ < δ → u i ≠ u j → ∃ x, IsBest S u x) :
    ∃ (v v' : X → ℝ) (c : ℝ), 0 < c ∧ v - v' = c • (Pi.single i 1 - Pi.single j 1) ∧
      (∀ u, dist u u₀ < δ → u j < u i → IsBest S u v) ∧
      (∀ u, dist u u₀ < δ → u i < u j → IsBest S u v') := by
  set Ap := {u : X → ℝ | dist u u₀ < δ} ∩ {u | u j - u i < 0}
  set Am := {u : X → ℝ | dist u u₀ < δ} ∩ {u | u i - u j < 0}
  have hlin : ∀ a b : X, IsLinearMap ℝ fun u : X → ℝ => u a - u b := fun a b =>
    ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  have hAp : IsPreconnected Ap :=
    ((convex_ball u₀ δ).inter (convex_halfSpace_lt (hlin j i) 0)).isPreconnected
  have hAm : IsPreconnected Am :=
    ((convex_ball u₀ δ).inter (convex_halfSpace_lt (hlin i j) 0)).isPreconnected
  set p := u₀ + (δ / 2) • Pi.single i 1
  set q := u₀ + (δ / 2) • Pi.single j 1
  have hd2 : 0 ≤ δ / 2 := by linarith
  have hpd : dist p u₀ < δ := lt_of_le_of_lt (dist_single_le u₀ hd2 i) (by linarith)
  have hqd : dist q u₀ < δ := lt_of_le_of_lt (dist_single_le u₀ hd2 j) (by linarith)
  have hpi : q i < q j ∧ p j < p i := by
    simp [p, q, hij, Ne.symm hij, hw, hδ]
  have hpA : p ∈ Ap := ⟨hpd, by simp only [Set.mem_ofPred_eq]; linarith [hpi.2]⟩
  have hqA : q ∈ Am := ⟨hqd, by simp only [Set.mem_ofPred_eq]; linarith [hpi.1]⟩
  obtain ⟨v, hv⟩ := hgen p hpd (ne_of_gt hpi.2)
  obtain ⟨v', hv'⟩ := hgen q hqd (ne_of_lt hpi.1)
  have hgp : ∀ u ∈ Ap, ∃ x, IsBest S u x := fun u ⟨h1, h2⟩ =>
    hgen u h1 (fun e => by simp only [Set.mem_ofPred_eq] at h2; linarith)
  have hgm : ∀ u ∈ Am, ∃ x, IsBest S u x := fun u ⟨h1, h2⟩ =>
    hgen u h1 (fun e => by simp only [Set.mem_ofPred_eq] at h2; linarith)
  have sideP := best_const hAp hgp hpA hv
  have sideM := best_const hAm hgm hqA hv'
  -- on the wall near u₀ both are best
  have wall : ∀ u, dist u u₀ < δ → u i = u j → val u v = val u v' := by
    intro u hu hui
    have lim : ∀ (k : X) (z w : X → ℝ), (∀ t : ℝ, 0 < t → t < δ - dist u u₀ →
        val (u + t • Pi.single k 1) z ≤ val (u + t • Pi.single k 1) w) → val u z ≤ val u w := by
      intro k z w hzw
      have hT : Tendsto (fun t : ℝ => val (u + t • Pi.single k 1) w - val (u + t • Pi.single k 1) z)
          (𝓝[>] 0) (𝓝 (val u w - val u z)) := by
        simp only [val_add]
        have : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        convert ((tendsto_const_nhds.add (this.mul_const (w k))).sub
          (tendsto_const_nhds.add (this.mul_const (z k)))) using 2
        ring
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ val (u + t • Pi.single k 1) w -
          val (u + t • Pi.single k 1) z := by
        have hpos : 0 < δ - dist u u₀ := by linarith
        filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
        exact sub_nonneg.2 (hzw t ht.1 ht.2)
      exact sub_nonneg.1 (ge_of_tendsto hT hev)
    have inA : ∀ (k : X) (t : ℝ), 0 < t → t < δ - dist u u₀ →
        dist (u + t • Pi.single k 1) u₀ < δ := fun k t h1 h2 =>
      lt_of_le_of_lt (dist_triangle _ u _)
        (by linarith [dist_single_le u h1.le k])
    have le1 : val u v' ≤ val u v := lim i v' v fun t h1 h2 => by
      have hb := sideP _ ⟨inA i t h1 h2, by
        simp [Ne.symm hij, hui]; linarith⟩
      by_cases hvv : v' = v
      · rw [hvv]
      · exact (hb.2 v' hv'.1 hvv).le
    have le2 : val u v ≤ val u v' := lim j v v' fun t h1 h2 => by
      have hb := sideM _ ⟨inA j t h1 h2, by
        simp [hij, hui]; linarith⟩
      by_cases hvv : v = v'
      · rw [hvv]
      · exact (hb.2 v hv.1 hvv).le
    exact le_antisymm le2 le1
  set d := v - v'
  have hval : ∀ u, val u d = val u v - val u v' := fun u => by
    simp [val, d, mul_sub, sum_sub_distrib]
  have hu0 : val u₀ d = 0 := by rw [hval, wall u₀ (by simp [hδ]) hw]; ring
  -- moving along the wall changes nothing
  have hk : ∀ k, k ≠ i → k ≠ j → d k = 0 := by
    intro k hki hkj
    have := wall (u₀ + (δ / 2) • Pi.single k 1)
      (lt_of_le_of_lt (dist_single_le u₀ hd2 k) (by linarith))
      (by simp [hki.symm, hkj.symm, hw])
    rw [← sub_eq_zero, ← hval, val_add, hu0, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hij' : d i + d j = 0 := by
    have hd4 : 0 ≤ δ / 4 := by linarith
    have hwall : dist (u₀ + (δ / 4) • Pi.single i 1 + (δ / 4) • Pi.single j 1) u₀ < δ := by
      refine lt_of_le_of_lt (dist_triangle _ (u₀ + (δ / 4) • Pi.single i 1) _) ?_
      linarith [dist_single_le (u₀ + (δ / 4) • Pi.single i 1) hd4 j, dist_single_le u₀ hd4 i]
    have := wall _ hwall (by simp [hij, Ne.symm hij, hw])
    rw [← sub_eq_zero, ← hval, val_add, val_add, hu0, zero_add] at this
    have h2 : δ / 4 * (d i + d j) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  have hvne : v ≠ v' := by
    intro he
    rw [← he] at hv'
    exact absurd ((h p q v hv hv').1 hpi.2) (not_lt.2 hpi.1.le)
  have hpos : 0 < d i := by
    have h1 := hv.2 v' hv'.1 (Ne.symm hvne)
    have h2 : 0 < val p d := by rw [hval]; linarith
    rw [val_add, hu0, zero_add] at h2
    exact pos_of_mul_pos_right h2 hd2
  refine ⟨v, v', d i, hpos, ?_, fun u h1 h2 => sideP u ⟨h1, by simp; linarith⟩,
    fun u h1 h2 => sideM u ⟨h1, by simp; linarith⟩⟩
  have hdij : d i + d j = 0 := hij'
  simp only [d, Pi.sub_apply] at hdij
  funext a
  by_cases hai : a = i
  · subst hai; simp [hij, d]
  · by_cases haj : a = j
    · subst haj; simp [hai, d]; linarith
    · simp [hai, haj]; exact hk a hai haj

end Prop2

end Revelation
