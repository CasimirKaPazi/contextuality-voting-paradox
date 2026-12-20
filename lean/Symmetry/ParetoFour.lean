/-
  Local Pareto rules are dictatorships from four alternatives on, for any number of voters: *Equivariant Obstructions*
  (`notes/symmetry/equivariant-obstructions.md`), Theorems 16 and 17, here without a hypothesis (`dict_pareto_four`,
  `pareto_dictator`).

  The proof for four alternatives uses windings around hexagons only, and no degree of a map of the sphere of rankings.

  * The rankings with x first form a hexagon, and so do those with x last (`hex`, `Fac`). Where all ballots are in such
    a hexagon, the outcome is too, by Pareto, so there the rule is a local Pareto rule for three alternatives. By
    `LocalPareto.lean` one voter i has degree 1 in it: while i walks once around the hexagon, so does the outcome
    (`walks`).
  * When another voter takes a step, also out of the hexagon, the outcome still walks once around the hexagon
    (`hex_step`, a check of a few thousand cases by the kernel). A square of two steps is too short to wind around a
    hexagon.
  * So whenever i puts x first, the outcome has x first, whatever the others report (`keeps`), and the same for last.
    Two different voters cannot both have this for two such conditions that exclude each other, so one voter i has it
    for all of them.
  * The outcome then has the first and the last alternative of i's ranking in their places, so it is at most one step
    from this ranking (`first_last`), and a local map with this property is the identity (`near_id`).
-/
module

public import Mathlib
public import Symmetry.LocalPareto
public import Symmetry.ManyVoters

@[expose] public section

open Finset

namespace Permutohedron

namespace Four

/-- The eight hexagons, as cycles: x first for x = 0, …, 3, then x last. -/
def hexes : List (List (Fin 24)) :=
  [[0, 1, 3, 5, 4, 2],
   [6, 7, 13, 19, 18, 12],
   [8, 10, 16, 22, 20, 14],
   [9, 11, 17, 23, 21, 15],
   [18, 19, 21, 23, 22, 20],
   [4, 5, 11, 17, 16, 10],
   [1, 3, 9, 15, 13, 7],
   [0, 2, 8, 14, 12, 6]]

/-- The three pairs of alternatives whose order changes along a hexagon, in the order of the changes. -/
def hexPairs : List (List (Fin 4 × Fin 4)) :=
  [[(2, 3), (1, 3), (1, 2)],
   [(2, 3), (0, 3), (0, 2)],
   [(1, 3), (0, 3), (0, 1)],
   [(1, 2), (0, 2), (0, 1)],
   [(2, 3), (1, 3), (1, 2)],
   [(2, 3), (0, 3), (0, 2)],
   [(1, 3), (0, 3), (0, 1)],
   [(1, 2), (0, 2), (0, 1)]]

def num (b : Bool) (x : Fin 4) : ℕ := if b then x else x + 4

def hex (b : Bool) (x : Fin 4) (k : Fin 6) : Fin 24 := (hexes.getD (num b x) []).getD k 0

def pair (b : Bool) (x : Fin 4) (e : Fin 3) : Fin 4 × Fin 4 := (hexPairs.getD (num b x) []).getD e (0, 0)

/-- x is first (`true`) or last (`false`). -/
def Fac (b : Bool) (x : Fin 4) (r : Rk 4) : Prop := ∀ z, z ≠ x → (if b then r x else r z) < if b then r z else r x

instance (b : Bool) (x : Fin 4) (r : Rk 4) : Decidable (Fac b x r) := by unfold Fac; infer_instance

lemma fac_iff : ∀ b x i, Fac b x (tab i) ↔ ∃ k, hex b x k = i := by decide +kernel

lemma hex_adj : ∀ b x k l, (ball (hex b x k)).testBit (hex b x l) = true → GlobalForm.Adj k l := by
  unfold GlobalForm.Adj; decide +kernel

lemma hex_succ : ∀ b x k, dist (tab (hex b x k)) (tab (hex b x (k + 1))) ≤ 1 := by decide +kernel

lemma pair_true : ∀ b x e k, GlobalForm.bit e k = true ↔
    tab (hex b x k) (pair b x e).1 < tab (hex b x k) (pair b x e).2 := by decide +kernel

lemma pair_false : ∀ b x e k, GlobalForm.bit e k = false ↔
    tab (hex b x k) (pair b x e).2 < tab (hex b x k) (pair b x e).1 := by decide +kernel

/-! ### A step of another voter -/

def near4 (i : Fin 24) : List (Fin 24) := i :: nbrs.getD i []

lemma near4_spec : ∀ i j : Fin 24, (ball i).testBit j = true → j ∈ near4 i := by decide +kernel

def adj (i j : Fin 24) : Prop := (ball i).testBit j = true

instance (i j : Fin 24) : Decidable (adj i j) := by unfold adj; infer_instance

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma hex_cases : ∀ b x t, ∀ v0 ∈ near4 (hex b x (0 + t)), ∀ v1 ∈ near4 (hex b x (1 + t)), adj v0 v1 →
    ∀ v2 ∈ near4 (hex b x (2 + t)), adj v1 v2 → ∀ v3 ∈ near4 (hex b x (3 + t)), adj v2 v3 →
    ∀ v4 ∈ near4 (hex b x (4 + t)), adj v3 v4 → ∀ v5 ∈ near4 (hex b x (5 + t)), adj v4 v5 → adj v5 v0 →
    ∃ u, v0 = hex b x (0 + u) ∧ v1 = hex b x (1 + u) ∧ v2 = hex b x (2 + u) ∧ v3 = hex b x (3 + u) ∧
      v4 = hex b x (4 + u) ∧ v5 = hex b x (5 + u) := by decide +kernel

/-- A closed walk of six steps that stays within one step of a walk once around a hexagon is such a walk too. -/
lemma hex_step (b : Bool) (x : Fin 4) (t : Fin 6) (v : Fin 6 → Fin 24) (h1 : ∀ k, adj (hex b x (k + t)) (v k))
    (h2 : ∀ k, adj (v k) (v (k + 1))) : ∃ u, ∀ k, v k = hex b x (k + u) := by
  obtain ⟨u, e0, e1, e2, e3, e4, e5⟩ := hex_cases b x t _ (near4_spec _ _ (h1 0)) _ (near4_spec _ _ (h1 1)) (h2 0)
    _ (near4_spec _ _ (h1 2)) (h2 1) _ (near4_spec _ _ (h1 3)) (h2 2) _ (near4_spec _ _ (h1 4)) (h2 3)
    _ (near4_spec _ _ (h1 5)) (h2 4) (h2 5)
  refine ⟨u, fun k => ?_⟩
  fin_cases k <;> assumption

/-! ### The voter of a hexagon -/

lemma delta_one : ∀ a b : Fin 6, GlobalForm.delta a b = 1 → b = a + 1 := by decide

lemma wind_full {w : Fin 6 → Fin 6} (h : GlobalForm.wind w = 6) (k : Fin 6) : w k = k + w 0 := by
  have hb := LocalPareto.delta_bound
  unfold GlobalForm.wind at h
  have b0 := (hb (w 0) (w 1)).2
  have b1 := (hb (w 1) (w 2)).2
  have b2 := (hb (w 2) (w 3)).2
  have b3 := (hb (w 3) (w 4)).2
  have b4 := (hb (w 4) (w 5)).2
  have b5 := (hb (w 5) (w 0)).2
  have e1 := delta_one _ _ (by omega : GlobalForm.delta (w 0) (w 1) = 1)
  have e2 := delta_one _ _ (by omega : GlobalForm.delta (w 1) (w 2) = 1)
  have e3 := delta_one _ _ (by omega : GlobalForm.delta (w 2) (w 3) = 1)
  have e4 := delta_one _ _ (by omega : GlobalForm.delta (w 3) (w 4) = 1)
  have e5 := delta_one _ _ (by omega : GlobalForm.delta (w 4) (w 5) = 1)
  have key : ∀ a : Fin 6, a = 0 + a ∧ a + 1 = 1 + a ∧ a + 1 + 1 = 2 + a ∧ a + 1 + 1 + 1 = 3 + a ∧
      a + 1 + 1 + 1 + 1 = 4 + a ∧ a + 1 + 1 + 1 + 1 + 1 = 5 + a := by decide
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := key (w 0)
  rw [e1] at e2
  rw [e2] at e3
  rw [e3] at e4
  rw [e4] at e5
  fin_cases k
  · exact k0
  · exact e1.trans k1
  · exact e2.trans k2
  · exact e3.trans k3
  · exact e4.trans k4
  · exact e5.trans k5

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- In each hexagon there is a voter with whom the outcome walks once around, while the others stand at one ranking of
the hexagon. -/
lemma walks {F : (ι → Rk 4) → Rk 4} (hF : LocalRule F) (hP : Pareto F) (b : Bool) (x : Fin 4) :
    ∃ i, ∃ t, ∀ k, F (Function.update (fun _ => tab (hex b x 0)) i (tab (hex b x k))) = tab (hex b x (k + t)) := by
  have hin : ∀ π : ι → Fin 6, ∃ k, tab (hex b x k) = F fun j => tab (hex b x (π j)) := fun π => by
    have h1 : Fac b x (F fun j => tab (hex b x (π j))) := fun z hz => by
      have h2 : ∀ j, Fac b x (tab (hex b x (π j))) := fun j => (fac_iff b x _).2 ⟨_, rfl⟩
      cases b with
      | true => exact hP _ _ _ fun j => h2 j z hz
      | false => exact hP _ _ _ fun j => h2 j z hz
    obtain ⟨i, hi⟩ := tab_bij.2 (F fun j => tab (hex b x (π j)))
    rw [← hi] at h1 ⊢
    obtain ⟨k, hk⟩ := (fac_iff b x i).1 h1
    exact ⟨k, by rw [hk]⟩
  choose G hG using hin
  have upd : ∀ (π : ι → Fin 6) (i : ι) (a : Fin 6), (fun j => tab (hex b x (Function.update π i a j))) =
      Function.update (fun j => tab (hex b x (π j))) i (tab (hex b x a)) := fun π i a => by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have gL : LocalPareto.Local G := fun π i => by
    refine hex_adj b x _ _ (ball_spec _ _ ?_)
    rw [hG, hG, upd]
    exact hF _ _ _ (hex_succ b x _)
  have gP : LocalPareto.Pareto G := fun π e c h => by
    cases c with
    | true => rw [pair_true b x, hG]; exact hP _ _ _ fun j => (pair_true b x e _).1 (h j)
    | false => rw [pair_false b x, hG]; exact hP _ _ _ fun j => (pair_false b x e _).1 (h j)
  have hs := LocalPareto.deg_sum gL gP fun _ => 0
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hw : GlobalForm.W G {i} (fun _ => 0) = 6 :=
    ((LocalPareto.deg_cases gL gP i fun _ => 0).resolve_left fun h => hi h.1).2
  have hset : ∀ k, GlobalForm.setS {i} k (fun _ => 0) = Function.update (fun _ => (0 : Fin 6)) i k := fun k => by
    funext j
    by_cases h : j = i
    · subst h; simp [GlobalForm.setS]
    · simp [GlobalForm.setS, h]
  refine ⟨i, G (GlobalForm.setS {i} 0 fun _ => 0), fun k => ?_⟩
  rw [← wind_full hw k, hG, hset, upd]

/-- Whenever the voter of the hexagon puts x first (or last), so does the outcome. -/
lemma keeps {F : (ι → Rk 4) → Rk 4} (hF : LocalRule F) (hP : Pareto F) (b : Bool) (x : Fin 4) :
    ∃ i, ∀ c : ι → Rk 4, Fac b x (c i) → Fac b x (F c) := by
  obtain ⟨i, hi⟩ := walks hF hP b x
  have all : ∀ c : ι → Rk 4, ∃ t, ∀ k, F (Function.update c i (tab (hex b x k))) = tab (hex b x (k + t)) := by
    refine all_profiles (P := fun c => ∃ t, ∀ k, F (Function.update c i (tab (hex b x k))) = tab (hex b x (k + t)))
      (fun e j s he hs => ?_) hi
    by_cases hj : j = i
    · subst hj; simpa using he
    obtain ⟨t, ht⟩ := he
    choose v hv using fun k => tab_bij.2 (F (Function.update (Function.update e j s) i (tab (hex b x k))))
    have near : ∀ k, adj (hex b x (k + t)) (v k) := fun k => ball_spec _ _ (by
      rw [hv, ← ht, Function.update_comm hj]
      exact hF (Function.update e i (tab (hex b x k))) j s (by rw [Function.update_of_ne hj]; exact hs))
    have walk : ∀ k, adj (v k) (v (k + 1)) := fun k => ball_spec _ _ (by
      rw [hv, hv]
      have := hF (Function.update (Function.update e j s) i (tab (hex b x k))) i (tab (hex b x (k + 1)))
        (by rw [Function.update_self]; exact hex_succ b x k)
      rwa [Function.update_idem] at this)
    obtain ⟨u, hu⟩ := hex_step b x t v near walk
    exact ⟨u, fun k => by rw [← hv, hu]⟩
  refine ⟨i, fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := tab_bij.2 (c i)
  rw [← ha] at hc
  obtain ⟨k, hk⟩ := (fac_iff b x a).1 hc
  obtain ⟨t, ht⟩ := all c
  have h := ht k
  rw [hk, ha, Function.update_eq_self] at h
  rw [h]
  exact (fac_iff b x _).2 ⟨_, rfl⟩

/-- With the first and the last alternative in place a ranking is at most one step away. -/
lemma first_last : ∀ a v : Fin 24, (∀ b x, Fac b x (tab a) → Fac b x (tab v)) → dist (tab a) (tab v) ≤ 1 := by
  decide +kernel

end Four

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Theorem 16**: every local Pareto rule on four alternatives is a dictatorship, for any number of voters. -/
theorem dict_pareto_four : DictFor ι 4 := by
  intro F hF hP
  choose I hI using fun b x => Four.keeps hF hP b x
  have hat : ∀ b x, Four.Fac b x (Four.tab (Four.hex b x 0)) := fun b x => (Four.fac_iff b x _).2 ⟨_, rfl⟩
  -- conditions that exclude each other have the same voter
  have same : ∀ b x b' x', (∀ r : Rk 4, Four.Fac b x r → Four.Fac b' x' r → False) → I b x = I b' x' := by
    intro b x b' x' hno
    by_contra hne
    let c : ι → Rk 4 := fun j => if j = I b x then Four.tab (Four.hex b x 0) else Four.tab (Four.hex b' x' 0)
    refine hno (F c) (hI b x c ?_) (hI b' x' c ?_)
    · simp only [c, ite_true]; exact hat b x
    · simp only [c, ite_eq_right (Ne.symm hne)]; exact hat b' x'
  have h1 : ∀ x x', I true x = I true x' := fun x x' => by
    by_cases h : x = x'
    · rw [h]
    · exact same _ _ _ _ fun r h1 h2 => lt_asymm (h1 x' (Ne.symm h)) (h2 x h)
  have h2 : ∀ x, I false x = I true x := fun x => by
    obtain ⟨z, hz⟩ := exists_ne x
    exact same _ _ _ _ fun r h1 h2 => lt_asymm (h1 z hz) (h2 z hz)
  have hi : ∀ b x, I b x = I true 0 := fun b x => by
    cases b with
    | true => exact h1 x 0
    | false => exact (h2 x).trans (h1 x 0)
  refine ⟨I true 0, fun c => ?_⟩
  have h := near_id le_rfl (ψ := fun s => F (Function.update c (I true 0) s)) (fun s s' h => ?_) fun s => ?_
  · have := congrFun h (c (I true 0))
    simpa using this
  · have := hF (Function.update c (I true 0) s) (I true 0) s' (by rw [Function.update_self]; exact h)
    rwa [Function.update_idem] at this
  · obtain ⟨a, ha⟩ := Four.tab_bij.2 s
    obtain ⟨v, hv⟩ := Four.tab_bij.2 (F (Function.update c (I true 0) s))
    show dist s (F (Function.update c (I true 0) s)) ≤ 1
    rw [← hv, ← ha]
    refine Four.first_last a v fun b x hb => ?_
    rw [hv, ← hi b x]
    refine hI b x _ ?_
    rw [Function.update_self, ← ha]
    exact hb

/-- **Theorem 17**: for every n ≥ 4, every local Pareto rule on n alternatives is a dictatorship, for any number of
voters. -/
theorem pareto_dictator {n : ℕ} (hn : 4 ≤ n) {F : (ι → Rk n) → Rk n} (hF : LocalRule F) (hP : Pareto F) :
    ∃ i, ∀ c, F c = c i := many_voters dict_pareto_four n hn F hF hP

end Permutohedron
