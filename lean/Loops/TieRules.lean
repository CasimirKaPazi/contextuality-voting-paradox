/-
  Rules that answer a cycle with a tie: *More than Loops* (`notes/loops/more-than-loops.md`,
  Section 8f), Proposition 23 (c) and (d).

  Profiles, rules, `Settled`, `Balanced` and independence of clones are those of
  `Symmetry.EqualityVA`; `x` is not below `y` when the margin of x over y is not negative
  (`mclaims`), and the top level (`topSet`) holds the alternatives that reach everybody along
  these claims, the top cycle by `AboveAndTie.top_cycle`.

  * `cycle_ballot`: one ballot leaves a strict cycle with margins of two or more a strict cycle.
    `prop23c`: **Proposition 23 (c)**. If every tie becomes settled by some ballot, such a cycle
    is settled or becomes a settled strict cycle by one ballot.
  * `uniformTop`: the uniform lottery on the top level. `uniformTop_settled`: every strict
    profile is settled for it, for any number of alternatives. `uniformTop_not_indep`: it is
    not independent of clones, by the cycle of three with one alternative cloned.
  * `topSet_indep`: the top level is independent of clones as a set, for any number of
    alternatives. So a drawn voter's favourite on the top level is independent of clones
    (`drawn_indep`, from `ClonesWinners.remark_winners`).
  * `drawn_tie`: for this rule every strict cycle of three is a tie; `drawn_not_settled`: with
    margins of two or more no ballot settles it. `drawn_fails`: so the second condition of the
    criterion fails, at two copies of the cycle of three voters.

  Difference from the note: the second condition is used in the form "some ballot settles the
  tie"; the failure in (d) is shown for every ballot.
-/
module

public import Mathlib
public import Symmetry.ClonesWinners
public import Symmetry.ClonesMaximal
public import Symmetry.MaximalLotteries
public import Loops.AboveAndTie

@[expose] public section

namespace TieRules

open EqualityVA AboveAndTie ClonesWinners

variable {m : ℕ}

/-! ### The claims of a profile and the top level -/

/-- `x` is not below `y`. -/
def mclaims (p : Multiset (List (Fin m))) (x y : Fin m) : Prop := 0 ≤ margZ p x y

lemma mclaims_complete {p : Multiset (List (Fin m))} (hp : ValidP p) : Complete (mclaims p) :=
  fun x y => by
    unfold mclaims
    rw [MaximalLotteries.margZ_skew hp y x]
    omega

open Classical in
/-- The top level: those who reach everybody. -/
noncomputable def topSet : WinnersRule := fun _ p =>
  Finset.univ.filter fun x => ∀ y, Reach (mclaims p) x y

lemma mem_topSet {p : Multiset (List (Fin m))} {x : Fin m} :
    x ∈ topSet m p ↔ ∀ y, Reach (mclaims p) x y := by simp [topSet]

/-- A balanced profile changes no claim, so it leaves the top level as it is. -/
lemma topSet_add {p q : Multiset (List (Fin m))} (hq : Balanced q) :
    topSet m (p + q) = topSet m p := by
  have : mclaims (p + q) = mclaims p := by
    funext x y
    simp [mclaims, MaximalLotteries.margZ_add, (MaximalLotteries.balanced_margZ hq).1]
  ext x
  rw [mem_topSet, mem_topSet, this]

/-! ### Strict cycles of three and one ballot: Proposition 23 (c) -/

/-- A strict cycle of three whose margins are at least `k`. -/
def CycleOf (k : ℤ) (p : Multiset (List (Fin 3))) : Prop :=
  (k ≤ margZ p 0 1 ∧ k ≤ margZ p 1 2 ∧ k ≤ margZ p 2 0) ∨
    (margZ p 0 1 ≤ -k ∧ margZ p 1 2 ≤ -k ∧ margZ p 2 0 ≤ -k)

lemma margZ_single (b : List (Fin 3)) (x y : Fin 3) : margZ {b} x y = f x y b := by
  rw [AboveAndTie.margZ_eq]; simp

lemma f_bound (x y : Fin 3) (b : List (Fin 3)) : -1 ≤ f x y b ∧ f x y b ≤ 1 := by
  unfold f; split_ifs <;> simp

/-- One ballot changes every margin by at most one. -/
theorem cycle_ballot {p : Multiset (List (Fin 3))} (h : CycleOf 2 p) (b : List (Fin 3)) :
    CycleOf 1 (p + {b}) := by
  have h1 := f_bound 0 1 b
  have h2 := f_bound 1 2 b
  have h3 := f_bound 2 0 b
  unfold CycleOf at h ⊢
  simp only [AboveAndTie.margZ_add, margZ_single]
  omega

/-- **Proposition 23 (c).** -/
theorem prop23c {L : Rule 3}
    (hL : ∀ p, ValidP p → ¬ Settled L p → ∃ b, ValidB b ∧ Settled L (p + {b}))
    {p : Multiset (List (Fin 3))} (hp : ValidP p) (hc : CycleOf 2 p) :
    Settled L p ∨ ∃ b, ValidB b ∧ Settled L (p + {b}) ∧ CycleOf 1 (p + {b}) := by
  by_cases hs : Settled L p
  · exact Or.inl hs
  · obtain ⟨b, hb, hs'⟩ := hL p hp hs
    exact Or.inr ⟨b, hb, hs', cycle_ballot hc b⟩

/-! ### The uniform lottery on the top level -/

/-- The uniform lottery on the top level. -/
noncomputable def uniformTop : ∀ m, Rule m := fun m p x =>
  if x ∈ topSet m p then 1 / ((topSet m p).card : ℝ) else 0

/-- Every profile is settled for the uniform lottery on the top level. -/
theorem uniformTop_settled (p : Multiset (List (Fin m))) : Settled (uniformTop m) p :=
  fun q hq => by
    funext x
    simp only [uniformTop, topSet_add hq]

/-- The cycle of three voters. -/
def cyc : Multiset (List (Fin 3)) := {[0, 1, 2], [1, 2, 0], [2, 0, 1]}

/-- The same with the first alternative replaced by two clones, `0` and `3`. -/
def cycClone : Multiset (List (Fin 4)) := {[0, 3, 1, 2], [1, 2, 0, 3], [2, 0, 3, 1]}

lemma cyc_valid : ValidP cyc := by unfold ValidP cyc; decide

lemma cycClone_valid : ValidP cycClone := by unfold ValidP cycClone; decide

lemma cycClone_map : cycClone.map (unclone (0 : Fin 3)) = cyc := by decide

lemma cycClone_clone : ∀ b ∈ cycClone, IsClone (0 : Fin 3) b := by
  intro b hb
  simp only [cycClone, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨[], [1, 2], Or.inl rfl⟩
  · exact ⟨[1, 2], [], Or.inl rfl⟩
  · exact ⟨[2], [1], Or.inl rfl⟩

/-- Where one closed chain passes through everybody, the top level is everybody. -/
lemma top_of_chain {p : Multiset (List (Fin m))} (x₀ : Fin m)
    (h1 : ∀ y, Reach (mclaims p) x₀ y) (h2 : ∀ y, Reach (mclaims p) y x₀) :
    topSet m p = Finset.univ := by
  ext x
  simp only [mem_topSet, Finset.mem_univ, iff_true]
  exact fun y => (h2 x).trans (h1 y)

lemma top_cyc : topSet 3 cyc = Finset.univ := by
  have a : Reach (mclaims cyc) 0 1 := .single (by unfold mclaims; decide)
  have b : Reach (mclaims cyc) 1 2 := .single (by unfold mclaims; decide)
  have c : Reach (mclaims cyc) 2 0 := .single (by unfold mclaims; decide)
  refine top_of_chain 0 (fun y => ?_) fun y => ?_
  · fin_cases y
    exacts [.refl, a, a.trans b]
  · fin_cases y
    exacts [.refl, b.trans c, c]

lemma top_cycClone : topSet 4 cycClone = Finset.univ := by
  have a : Reach (mclaims cycClone) 0 3 := .single (by unfold mclaims; decide)
  have b : Reach (mclaims cycClone) 3 1 := .single (by unfold mclaims; decide)
  have c : Reach (mclaims cycClone) 1 2 := .single (by unfold mclaims; decide)
  have d : Reach (mclaims cycClone) 2 0 := .single (by unfold mclaims; decide)
  refine top_of_chain 0 (fun y => ?_) fun y => ?_
  · fin_cases y
    exacts [.refl, a.trans b, (a.trans b).trans c, a]
  · fin_cases y
    exacts [.refl, c.trans d, d, (b.trans c).trans d]

/-- **Proposition 23 (d), the first rule**: the uniform lottery on the top level is not
independent of clones. In the cycle of three the clones get one half together, the original one
third. -/
theorem uniformTop_not_indep : ¬ IndepClones uniformTop := fun h => by
  have := (h 3 0 cycClone cycClone_valid cycClone_clone).2
  rw [cycClone_map] at this
  simp only [uniformTop, top_cyc, show topSet (3 + 1) cycClone = Finset.univ from top_cycClone,
    Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_fin] at this
  norm_num at this

/-! ### A drawn voter's favourite on the top level -/

/-- The top level is independent of clones as a set. -/
theorem topSet_indep : WinnersIndep topSet := by
  intro m x p hp hcl
  have hq : ValidP (p.map (unclone x)) := ClonesMaximal.validP_unclone hp
  have cast : ∀ u v, mclaims p (Fin.castSucc u) (Fin.castSucc v) ↔
      mclaims (p.map (unclone x)) u v := fun u v => by
    unfold mclaims; rw [ClonesMaximal.margZ_cast (x := x) hp]
  have left : ∀ v, v ≠ x → (mclaims p (Fin.last m) (Fin.castSucc v) ↔
      mclaims (p.map (unclone x)) x v) := fun v hv => by
    unfold mclaims; rw [ClonesMaximal.margZ_last_left hp hcl hv]
  have right : ∀ v, v ≠ x → (mclaims p (Fin.castSucc v) (Fin.last m) ↔
      mclaims (p.map (unclone x)) v x) := fun v hv => by
    unfold mclaims; rw [ClonesMaximal.margZ_last_right hp hcl hv]
  -- a chain with the clones gives a chain without them
  have down : ∀ a b, Reach (mclaims p) a b →
      Reach (mclaims (p.map (unclone x))) (merge x a) (merge x b) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      induction b using Fin.lastCases with
      | last =>
        induction c using Fin.lastCases with
        | last => exact .refl
        | cast c =>
          rw [merge_last, merge_castSucc']
          by_cases hc : c = x
          · rw [hc]
          · exact .single ((left c hc).1 hbc)
      | cast b =>
        induction c using Fin.lastCases with
        | last =>
          rw [merge_last, merge_castSucc']
          by_cases hb : b = x
          · rw [hb]
          · exact .single ((right b hb).1 hbc)
        | cast c =>
          rw [merge_castSucc', merge_castSucc']
          exact .single ((cast b c).1 hbc)
  -- and back, between the old names
  have up : ∀ a b, Reach (mclaims (p.map (unclone x))) a b →
      Reach (mclaims p) (Fin.castSucc a) (Fin.castSucc b) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((cast _ _).2 hbc)
  -- an outsider that reaches x reaches the new clone
  have toLast : ∀ a b, Reach (mclaims (p.map (unclone x))) a b → b = x → a ≠ x →
      Reach (mclaims p) (Fin.castSucc a) (Fin.last m) := by
    intro a b h
    induction h with
    | refl => exact fun h1 h2 => absurd h1 h2
    | @tail b c hab hbc ih =>
      intro hc ha
      by_cases hb : b = x
      · exact ih hb ha
      · subst hc
        exact (up _ _ hab).tail ((right b hb).2 hbc)
  have proj : ∀ a, (∀ z, Reach (mclaims p) a z) →
      ∀ z, Reach (mclaims (p.map (unclone x))) (merge x a) z := fun a h z => by
    have := down _ _ (h (Fin.castSucc z))
    rwa [merge_castSucc'] at this
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [mem_topSet, mem_topSet]
    constructor
    · intro h
      have := proj _ h
      rwa [merge_castSucc'] at this
    · intro h z
      induction z using Fin.lastCases with
      | last => exact toLast y x (h x) rfl hy
      | cast z => exact up _ _ (h z)
  · rw [mem_topSet, mem_topSet, mem_topSet]
    constructor
    · rintro (h | h)
      · have := proj _ h
        rwa [merge_castSucc'] at this
      · have := proj _ h
        rwa [merge_last] at this
    · intro h
      rcases mclaims_complete hp (Fin.castSucc x) (Fin.last m) with hc | hc
      · left
        intro z
        induction z using Fin.lastCases with
        | last => exact .single hc
        | cast z => exact up _ _ (h z)
      · right
        intro z
        induction z using Fin.lastCases with
        | last => exact .refl
        | cast z => exact (Relation.ReflTransGen.single hc).trans (up _ _ (h z))

/-- **Proposition 23 (d), the second rule**: a drawn voter's favourite on the top level is
independent of clones. -/
theorem drawn_indep : IndepClones (favRule topSet) := remark_winners topSet topSet_indep

lemma top_of_cycle {p : Multiset (List (Fin 3))} (hp : ValidP p) (h : CycleOf 1 p) :
    topSet 3 p = Finset.univ := by
  have s01 := MaximalLotteries.margZ_skew hp 1 0
  have s12 := MaximalLotteries.margZ_skew hp 2 1
  have s20 := MaximalLotteries.margZ_skew hp 0 2
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have a : Reach (mclaims p) 0 1 := .single (by unfold mclaims; omega)
    have b : Reach (mclaims p) 1 2 := .single (by unfold mclaims; omega)
    have c : Reach (mclaims p) 2 0 := .single (by unfold mclaims; omega)
    refine top_of_chain 0 (fun y => ?_) fun y => ?_
    · fin_cases y
      exacts [.refl, a, a.trans b]
    · fin_cases y
      exacts [.refl, b.trans c, c]
  · have a : Reach (mclaims p) 1 0 := .single (by unfold mclaims; omega)
    have b : Reach (mclaims p) 2 1 := .single (by unfold mclaims; omega)
    have c : Reach (mclaims p) 0 2 := .single (by unfold mclaims; omega)
    refine top_of_chain 0 (fun y => ?_) fun y => ?_
    · fin_cases y
      exacts [.refl, c.trans b, c]
    · fin_cases y
      exacts [.refl, a, b.trans a]

/-- The number of voters with `x` on top. -/
def tops (p : Multiset (List (Fin 3))) (x : Fin 3) : ℕ :=
  p.countP fun b => fav Finset.univ b = some x

lemma tops_sum {p : Multiset (List (Fin 3))} (hp : ValidP p) :
    tops p 0 + tops p 1 + tops p 2 = p.card := by
  induction p using Multiset.induction_on with
  | empty => simp [tops]
  | cons b p ih =>
    have ih := ih fun c hc => hp c (Multiset.mem_cons_of_mem hc)
    have hb : ∀ b ∈ six, (if fav Finset.univ b = some (0 : Fin 3) then 1 else 0) +
        (if fav Finset.univ b = some (1 : Fin 3) then 1 else 0) +
        (if fav Finset.univ b = some (2 : Fin 3) then 1 else 0) = 1 := by decide
    have := hb b (mem_six_of_valid (hp b (Multiset.mem_cons_self b p)))
    simp only [tops, Multiset.countP_cons, Multiset.card_cons] at ih ⊢
    omega

lemma favRule_of_top {p : Multiset (List (Fin 3))} (h : topSet 3 p = Finset.univ) (x : Fin 3) :
    favRule topSet 3 p x = (tops p x : ℝ) / p.card := by
  simp only [favRule, h, tops]

/-- If a ranking with `x` at one end and its reverse change nothing, half the voters have `x` on
top. -/
lemma half_of_settled {p : Multiset (List (Fin 3))} (h : topSet 3 p = Finset.univ)
    (h0 : 0 < p.card) (hs : Settled (favRule topSet 3) p) {b : List (Fin 3)} (hb : ValidB b)
    {x : Fin 3} (hx : tops (pair b) x = 1) : 2 * tops p x = p.card := by
  have hB := EqualityVA.balanced_pair hb
  have e := congrFun (hs _ hB) x
  rw [favRule_of_top h, favRule_of_top ((topSet_add hB).trans h)] at e
  have ht : tops (p + pair b) x = tops p x + 1 := by
    rw [← hx]; simp [tops]
  have hc : (p + pair b).card = p.card + 2 := by simp [pair]
  rw [ht, hc] at e
  have hr : (0 : ℝ) < p.card := by exact_mod_cast h0
  push_cast at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  have : (2 * tops p x : ℝ) = p.card := by linarith
  exact_mod_cast this

/-- **Proposition 23 (d)**: for a drawn voter's favourite on the top level every strict cycle of
three is a tie. -/
theorem drawn_tie {p : Multiset (List (Fin 3))} (hp : ValidP p) (h : CycleOf 1 p) :
    ¬ Settled (favRule topSet 3) p := fun hs => by
  have ht := top_of_cycle hp h
  have h0 : 0 < p.card := by
    rw [Multiset.card_pos]
    rintro rfl
    simp [CycleOf, margZ] at h
  have a := half_of_settled ht h0 hs (b := [0, 1, 2]) (by decide) (x := 0) (by decide)
  have b := half_of_settled ht h0 hs (b := [1, 0, 2]) (by decide) (x := 1) (by decide)
  have c := half_of_settled ht h0 hs (b := [2, 0, 1]) (by decide) (x := 2) (by decide)
  have := tops_sum hp
  omega

/-- **Proposition 23 (d)**: with margins of two or more no ballot settles it. -/
theorem drawn_not_settled {p : Multiset (List (Fin 3))} (hp : ValidP p) (h : CycleOf 2 p)
    {b : List (Fin 3)} (hb : ValidB b) : ¬ Settled (favRule topSet 3) (p + {b}) :=
  drawn_tie (validP_add hp fun c hc => by rwa [Multiset.mem_singleton.1 hc]) (cycle_ballot h b)

/-- So the second condition of the criterion fails. -/
theorem drawn_fails : ∃ p, ValidP p ∧ ¬ Settled (favRule topSet 3) p ∧
    ∀ b, ValidB b → ¬ Settled (favRule topSet 3) (p + {b}) := by
  have hv : ValidP (cyc + cyc) := validP_add cyc_valid cyc_valid
  have h2 : CycleOf 2 (cyc + cyc) := by unfold CycleOf; decide
  have h1 : CycleOf 1 (cyc + cyc) := by unfold CycleOf; decide
  exact ⟨cyc + cyc, hv, drawn_tie hv h1, fun b hb => drawn_not_settled hv h2 hb⟩

end TieRules
