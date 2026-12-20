/-
  The degree of a local map of the rankings of four alternatives, and Theorem 10 of *Equivariant Obstructions*
  (`notes/symmetry/equivariant-obstructions.md`, Section 6.5).

  The rankings of four alternatives are the vertices of a sphere with eight hexagons and six squares, here oriented
  alike (`hx`, `sq`), so that every edge is run through once in each direction. A closed walk of at most six steps winds
  around a hexagon only if it is the walk along it. So the winding number `w B v` of a walk v of six steps around the
  hexagon B is 1 or −1 for the two directions, and 0 otherwise. The degree `deg` of a map at B is the sum over the
  hexagons A of the winding number around B of the image of A. The images of squares do not count, since four steps do
  not wind around a hexagon.

  * `face_indep`: the degree does not depend on B. The difference of the winding numbers around two hexagons is a sum
    over the steps of the walk (`th`, `walk_six`; checked on all closed walks by the kernel, `run_all`), and over all faces these
    sums cancel (`cancel`).
  * `degree_step`, `degree_context`: the degree of a voter of a local rule does not depend on the others' rankings,
    since the winding number around a hexagon does not change when a walk moves by one step at most (`w_near`).
  * `auto_of_degree`: a local map of degree other than 0 is an automorphism, and its degree is 1 or −1
    (`degree_abs`).
  * `theorem10`: a local rule has at most one voter of degree other than 0. A slice of such a voter is an automorphism,
    and then the rule depends on this voter only (`one_slice`).
  * `theorem10_pareto`: a local Pareto rule has exactly one voter of degree 1, and all others have degree 0.
-/
module

public import Mathlib
public import Symmetry.ParetoFour

@[expose] public section

open Finset

namespace Permutohedron

namespace Four

/-! ### The sphere -/

/-- The hexagons, oriented alike. -/
def hxs : List (List (Fin 24)) :=
  [[0, 1, 3, 5, 4, 2], [6, 12, 18, 19, 13, 7], [8, 10, 16, 22, 20, 14], [9, 15, 21, 23, 17, 11],
   [18, 20, 22, 23, 21, 19], [4, 5, 11, 17, 16, 10], [1, 7, 13, 15, 9, 3], [0, 2, 8, 14, 12, 6]]

def hx (B : Fin 8) (k : Fin 6) : Fin 24 := (hxs.getD B []).getD k 0

/-- The squares, oriented as the hexagons. -/
def sqs : List (List (Fin 24)) :=
  [[0, 6, 7, 1], [2, 4, 10, 8], [3, 9, 11, 5], [12, 14, 20, 18], [13, 19, 21, 15], [16, 17, 23, 22]]

def sq (Q : Fin 6) (k : Fin 4) : Fin 24 := (sqs.getD Q []).getD k 0

/-- For each hexagon B the steps that a path of faces from the hexagon 0 to B crosses. -/
def ths : List (List (Fin 24 × Fin 24)) :=
  [[], [(6, 7), (0, 1)], [(16, 10), (5, 4)], [(15, 9), (1, 3)], [(18, 19), (6, 7), (0, 1)], [(5, 4)], [(1, 3)], [(2, 0)]]

def th (B : Fin 8) (u v : Fin 24) : ℤ :=
  if (ths.getD B []).contains (u, v) then -1 else if (ths.getD B []).contains (v, u) then 1 else 0

lemma th_anti : ∀ B u v, th B v u = -th B u v := by decide +kernel

/-- The directed edges of the faces. -/
def dart : (Fin 8 × Fin 6) ⊕ (Fin 6 × Fin 4) → Fin 24 × Fin 24
  | .inl (A, k) => (hx A k, hx A (k + 1))
  | .inr (Q, k) => (sq Q k, sq Q (k + 1))

lemma dart_inj : Function.Injective dart := by unfold Function.Injective; decide +kernel

lemma dart_rev : ∀ x, ∃ y, dart y = (dart x).swap := by decide +kernel

/-- A function that changes its sign with the direction has sum 0 over the directed edges of all faces. -/
lemma cancel (g : Fin 24 → Fin 24 → ℤ) (hg : ∀ u v, g v u = -g u v) : ∑ x, g (dart x).1 (dart x).2 = 0 := by
  choose r hr using dart_rev
  have hi : Function.Involutive r := fun x => dart_inj (by rw [hr, hr, Prod.swap_swap])
  have h := Equiv.sum_comp (hi.toPerm r) fun x => g (dart x).1 (dart x).2
  simp only [Function.Involutive.coe_toPerm, hr, Prod.fst_swap, Prod.snd_swap] at h
  simp only [fun x => hg (dart x).1 (dart x).2, sum_neg_distrib] at h
  omega

/-! ### Winding numbers -/

/-- The winding number of a closed walk of six steps around the hexagon B. -/
def w (B : Fin 8) (v : Fin 6 → Fin 24) : ℤ :=
  if ∃ u, ∀ k, v k = hx B (k + u) then 1 else if ∃ u, ∀ k, v k = hx B (u - k) then -1 else 0

/-- A closed walk: each place is within one step of the last. -/
def Walk {m : ℕ} [NeZero m] (v : Fin m → Fin 24) : Prop := ∀ k, adj (v k) (v (k + 1))

/-! The comparison is checked on all closed walks of six steps by a search on numbers. A step (i, j) has the weight
Σ_B (th B i j + 1)·16^B, so that six steps have the weight `whole` exactly when the sum of the steps is 0 for every B. -/

/-- For each ranking the rankings within one step, with the weight of the step. -/
def steps : List (List (ℕ × ℕ)) :=
  [[(0, 286331153), (1, 286265601), (2, 554766609), (6, 286331153)],
   [(1, 286331153), (0, 286396705), (3, 269549841), (7, 286331153)],
   [(2, 286331153), (0, 17895697), (4, 286331153), (8, 286331153)],
   [(3, 286331153), (1, 303112465), (5, 286331153), (9, 286331153)],
   [(4, 286331153), (2, 286331153), (5, 287379985), (10, 286331153)],
   [(5, 286331153), (3, 286331153), (4, 285282321), (11, 286331153)],
   [(6, 286331153), (0, 286331153), (7, 286265601), (12, 286331153)],
   [(7, 286331153), (1, 286331153), (6, 286396705), (13, 286331153)],
   [(8, 286331153), (2, 286331153), (10, 286331153), (14, 286331153)],
   [(9, 286331153), (3, 286331153), (11, 286331153), (15, 286335249)],
   [(10, 286331153), (4, 286331153), (8, 286331153), (16, 286331409)],
   [(11, 286331153), (5, 286331153), (9, 286331153), (17, 286331153)],
   [(12, 286331153), (6, 286331153), (14, 286331153), (18, 286331153)],
   [(13, 286331153), (7, 286331153), (15, 286331153), (19, 286331153)],
   [(14, 286331153), (8, 286331153), (12, 286331153), (20, 286331153)],
   [(15, 286331153), (9, 286327057), (13, 286331153), (21, 286331153)],
   [(16, 286331153), (10, 286330897), (17, 286331153), (22, 286331153)],
   [(17, 286331153), (11, 286331153), (16, 286331153), (23, 286331153)],
   [(18, 286331153), (12, 286331153), (19, 286265617), (20, 286331153)],
   [(19, 286331153), (13, 286331153), (18, 286396689), (21, 286331153)],
   [(20, 286331153), (14, 286331153), (18, 286331153), (22, 286331153)],
   [(21, 286331153), (15, 286331153), (19, 286331153), (23, 286331153)],
   [(22, 286331153), (16, 286331153), (20, 286331153), (23, 286331153)],
   [(23, 286331153), (17, 286331153), (21, 286331153), (22, 286331153)]]

def whole : ℕ := 1717986918

/-- The walks along the hexagons in both directions, as numbers with the digits v 0, …, v 5 to the base 24. -/
def codes : List ℕ :=
  [376226, 9029424, 25603201, 41167899, 32514701, 15940924, 52017151, 101793774, 149814876, 155703474, 105926851,
   57905749, 67253102, 85250648, 134985802, 182011648, 164014102, 114278948, 76944227, 126734673, 175087527,
   188938173, 139147727, 90794873, 150280651, 166882074, 183110276, 190381174, 173779751, 157551549, 33671626,
   43707124, 93456101, 140813699, 130778201, 81029224, 10473627, 60264073, 108616927, 122467573, 72677127, 24324273,
   782502, 18780048, 68515202, 115541048, 97543502, 47808348, 721801, 7992699, 24220901, 40822324, 33551426,
   17323224, 50289276, 97646874, 147395851, 157431349, 110073751, 60324774, 68635402, 82486048, 130838902,
   180629348, 166778702, 118425848, 75561927, 122587773, 172322927, 190320473, 143294627, 93559473, 149935076,
   165499774, 182073551, 190726749, 175162051, 158588274, 35399501, 41288099, 89309201, 139085824, 133197226,
   85176124, 9091327, 56117173, 105852327, 123849873, 76824027, 27088873, 2164802, 16015448, 64368302, 114158748,
   100308102, 51955248]

/-- All walks that go on from u for n steps and then return to v0 have the whole weight or run along a hexagon. -/
def run (v0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, u, acc, code => (steps.getD u []).all fun p => !(p.1 == v0) || (acc + p.2 == whole || codes.contains code)
  | n + 1, u, acc, code => (steps.getD u []).all fun p => run v0 n p.1 (acc + p.2) (code * 24 + p.1)

lemma run_all : ((List.range 24).all fun v0 => run v0 5 v0 0 v0) = true := by decide +kernel

def weight (i j : Fin 24) : ℕ := (((steps.getD i []).find? fun p => p.1 == j.val).getD (0, 0)).2

lemma weight_mem : ∀ i j : Fin 24, adj i j → (j.val, weight i j) ∈ steps.getD i.val [] := by decide +kernel

lemma weight_eq : ∀ i j : Fin 24, adj i j → (weight i j : ℤ) = (th 0 i j + 1) + (th 1 i j + 1) * 16 +
    (th 2 i j + 1) * 256 + (th 3 i j + 1) * 4096 + (th 4 i j + 1) * 65536 + (th 5 i j + 1) * 1048576 +
    (th 6 i j + 1) * 16777216 + (th 7 i j + 1) * 268435456 := by decide +kernel

lemma th_bound (B : Fin 8) (i j : Fin 24) : -1 ≤ th B i j ∧ th B i j ≤ 1 := by
  unfold th; split_ifs <;> constructor <;> norm_num

def codeOf (v : Fin 6 → Fin 24) : ℕ :=
  ((((v 0 * 24 + v 1) * 24 + v 2) * 24 + v 3) * 24 + v 4) * 24 + v 5

lemma codeOf_inj {v v' : Fin 6 → Fin 24} (h : codeOf v = codeOf v') : v = v' := by
  unfold codeOf at h
  have b := fun k => (v k).2
  have b' := fun k => (v' k).2
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5
  have := b' 0; have := b' 1; have := b' 2; have := b' 3; have := b' 4; have := b' 5
  funext k
  fin_cases k <;> apply Fin.ext <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega

lemma codes_spec : ∀ c ∈ codes, ∃ B u, c = codeOf (fun k => hx B (k + u)) ∨ c = codeOf fun k => hx B (u - k) := by
  decide +kernel

lemma along_fwd : ∀ B' u B, w B (fun k => hx B' (k + u)) - w 0 (fun k => hx B' (k + u)) =
    ∑ k, th B (hx B' (k + u)) (hx B' (k + 1 + u)) := by decide +kernel

lemma along_bwd : ∀ B' u B, w B (fun k => hx B' (u - k)) - w 0 (fun k => hx B' (u - k)) =
    ∑ k, th B (hx B' (u - k)) (hx B' (u - (k + 1))) := by decide +kernel

set_option synthInstance.maxSize 4000 in
lemma four_cases : ∀ v0, ∀ v1 ∈ near4 v0, ∀ v2 ∈ near4 v1, ∀ v3 ∈ near4 v2, adj v3 v0 →
    ∀ B, th B v0 v1 + th B v1 v2 + th B v2 v3 + th B v3 v0 = 0 := by decide +kernel

lemma digit {a b : ℤ} (h : a + 16 * b = 0) (h1 : -6 ≤ a ∧ a ≤ 6) : a = 0 ∧ b = 0 := by omega

/-- Small digits to the base 16 with the sum 0 are all 0. -/
lemma digits {S : Fin 8 → ℤ} (hS : ∀ B, -6 ≤ S B ∧ S B ≤ 6)
    (h : S 0 + 16 * (S 1 + 16 * (S 2 + 16 * (S 3 + 16 * (S 4 + 16 * (S 5 + 16 * (S 6 + 16 * S 7)))))) = 0) (B : Fin 8) :
    S B = 0 := by
  obtain ⟨h0, h⟩ := digit h (hS 0)
  obtain ⟨h1, h⟩ := digit h (hS 1)
  obtain ⟨h2, h⟩ := digit h (hS 2)
  obtain ⟨h3, h⟩ := digit h (hS 3)
  obtain ⟨h4, h⟩ := digit h (hS 4)
  obtain ⟨h5, h⟩ := digit h (hS 5)
  obtain ⟨h6, h7⟩ := digit h (hS 6)
  fin_cases B <;> assumption

/-- A closed walk of six steps runs along a hexagon or has the sum 0 for every B. -/
lemma along_or_zero {v : Fin 6 → Fin 24} (h : Walk v) :
    (∃ B u, (v = fun k => hx B (k + u)) ∨ v = fun k => hx B (u - k)) ∨ ∀ B, ∑ k, th B (v k) (v (k + 1)) = 0 := by
  have h0 := List.all_eq_true.1 run_all _ (List.mem_range.2 (v 0).2)
  have a0 : adj (v 0) (v 1) := h 0
  have a1 : adj (v 1) (v 2) := h 1
  have a2 : adj (v 2) (v 3) := h 2
  have a3 : adj (v 3) (v 4) := h 3
  have a4 : adj (v 4) (v 5) := h 4
  have a5 : adj (v 5) (v 0) := h 5
  have h1 := List.all_eq_true.1 h0 _ (weight_mem _ _ a0)
  have h2 := List.all_eq_true.1 h1 _ (weight_mem _ _ a1)
  have h3 := List.all_eq_true.1 h2 _ (weight_mem _ _ a2)
  have h4 := List.all_eq_true.1 h3 _ (weight_mem _ _ a3)
  have h5 := List.all_eq_true.1 h4 _ (weight_mem _ _ a4)
  have h6 := List.all_eq_true.1 h5 _ (weight_mem _ _ a5)
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    zero_add] at h6
  rcases h6 with h6 | h6
  · right
    have e : (weight (v 0) (v 1) : ℤ) + weight (v 1) (v 2) + weight (v 2) (v 3) + weight (v 3) (v 4) +
        weight (v 4) (v 5) + weight (v 5) (v 0) = whole := by exact_mod_cast h6
    rw [weight_eq _ _ a0, weight_eq _ _ a1, weight_eq _ _ a2, weight_eq _ _ a3, weight_eq _ _ a4, weight_eq _ _ a5,
      whole] at e
    push_cast at e
    have key := digits (S := fun B => th B (v 0) (v 1) + th B (v 1) (v 2) + th B (v 2) (v 3) + th B (v 3) (v 4) +
        th B (v 4) (v 5) + th B (v 5) (v 0)) (fun B => by
      have := th_bound B (v 0) (v 1); have := th_bound B (v 1) (v 2); have := th_bound B (v 2) (v 3)
      have := th_bound B (v 3) (v 4); have := th_bound B (v 4) (v 5); have := th_bound B (v 5) (v 0)
      constructor <;> linarith) (by linarith)
    intro B
    rw [← key B]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Fin.succ_zero_eq_one, add_zero, ← add_assoc]
    rfl
  · left
    obtain ⟨B, u, hB⟩ := codes_spec _ h6
    exact ⟨B, u, hB.imp (fun e => codeOf_inj e) fun e => codeOf_inj e⟩

/-- The winding numbers around B and around the hexagon 0 differ by the sum of the steps across the path between them. -/
lemma walk_six {v : Fin 6 → Fin 24} (h : Walk v) (B : Fin 8) : w B v - w 0 v = ∑ k, th B (v k) (v (k + 1)) := by
  have along : (∃ B u, (v = fun k => hx B (k + u)) ∨ v = fun k => hx B (u - k)) →
      w B v - w 0 v = ∑ k, th B (v k) (v (k + 1)) := by
    rintro ⟨B', u, rfl | rfl⟩
    · exact along_fwd B' u B
    · exact along_bwd B' u B
  by_cases ha : ∃ B u, (v = fun k => hx B (k + u)) ∨ v = fun k => hx B (u - k)
  · exact along ha
  · have hw : ∀ B, w B v = 0 := fun B => by
      unfold w
      rw [ite_eq_right fun ⟨u, hu⟩ => ha ⟨B, u, Or.inl (funext hu)⟩,
        ite_eq_right fun ⟨u, hu⟩ => ha ⟨B, u, Or.inr (funext hu)⟩]
    rw [hw, hw, (along_or_zero h).resolve_left ha B, sub_zero]

lemma walk_four {v : Fin 4 → Fin 24} (h : Walk v) (B : Fin 8) : ∑ k, th B (v k) (v (k + 1)) = 0 := by
  have := four_cases (v 0) _ (near4_spec _ _ (h 0)) _ (near4_spec _ _ (h 1)) _ (near4_spec _ _ (h 2)) (h 3) B
  rw [← this]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, add_zero, ← add_assoc]
  rfl

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma near_cases : ∀ B t, ∀ v0 ∈ near4 (hx B (0 + t)), ∀ v1 ∈ near4 (hx B (1 + t)), adj v0 v1 →
    ∀ v2 ∈ near4 (hx B (2 + t)), adj v1 v2 → ∀ v3 ∈ near4 (hx B (3 + t)), adj v2 v3 →
    ∀ v4 ∈ near4 (hx B (4 + t)), adj v3 v4 → ∀ v5 ∈ near4 (hx B (5 + t)), adj v4 v5 → adj v5 v0 →
    ∃ u, v0 = hx B (0 + u) ∧ v1 = hx B (1 + u) ∧ v2 = hx B (2 + u) ∧ v3 = hx B (3 + u) ∧
      v4 = hx B (4 + u) ∧ v5 = hx B (5 + u) := by decide +kernel

lemma adj_symm : ∀ i j, adj i j → adj j i := by decide +kernel

lemma near_fwd {B : Fin 8} {v v' : Fin 6 → Fin 24} (h' : Walk v') (hn : ∀ k, adj (v k) (v' k))
    (h : ∃ u, ∀ k, v k = hx B (k + u)) : ∃ u, ∀ k, v' k = hx B (k + u) := by
  obtain ⟨t, ht⟩ := h
  simp only [ht] at hn
  obtain ⟨u, e0, e1, e2, e3, e4, e5⟩ := near_cases B t _ (near4_spec _ _ (hn 0)) _ (near4_spec _ _ (hn 1)) (h' 0)
    _ (near4_spec _ _ (hn 2)) (h' 1) _ (near4_spec _ _ (hn 3)) (h' 2) _ (near4_spec _ _ (hn 4)) (h' 3)
    _ (near4_spec _ _ (hn 5)) (h' 4) (h' 5)
  refine ⟨u, fun k => ?_⟩
  fin_cases k <;> assumption

lemma near_bwd {B : Fin 8} {v v' : Fin 6 → Fin 24} (h' : Walk v') (hn : ∀ k, adj (v k) (v' k))
    (h : ∃ u, ∀ k, v k = hx B (u - k)) : ∃ u, ∀ k, v' k = hx B (u - k) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := near_fwd (B := B) (v := fun k => v (-k)) (v' := fun k => v' (-k))
    (fun k => adj_symm _ _ (by
      have := h' (-(k + 1))
      rwa [(by decide : ∀ k : Fin 6, -(k + 1) + 1 = -k) k] at this)) (fun k => hn _)
    ⟨t, fun k => by rw [ht, sub_neg_eq_add, add_comm]⟩
  exact ⟨u, fun k => by have := hu (-k); rwa [neg_neg, neg_add_eq_sub] at this⟩

/-- The winding number does not change when the walk moves by one step at most. -/
lemma w_near {v v' : Fin 6 → Fin 24} (h : Walk v) (h' : Walk v') (hn : ∀ k, adj (v k) (v' k)) (B : Fin 8) :
    w B v = w B v' := by
  have hn' : ∀ k, adj (v' k) (v k) := fun k => adj_symm _ _ (hn k)
  unfold w
  rw [if_congr ⟨near_fwd h' hn, near_fwd h hn'⟩ rfl (if_congr ⟨near_bwd h' hn, near_bwd h hn'⟩ rfl rfl)]

/-! ### The degree -/

/-- A local map, on the numbers of the rankings. -/
def Loc (φ : Fin 24 → Fin 24) : Prop := ∀ i j, adj i j → adj (φ i) (φ j)

/-- The degree of a map at the hexagon B. -/
def deg (φ : Fin 24 → Fin 24) (B : Fin 8) : ℤ := ∑ A, w B fun k => φ (hx A k)

lemma hx_walk : ∀ A k, adj (hx A k) (hx A (k + 1)) := by decide +kernel

lemma sq_walk : ∀ Q k, adj (sq Q k) (sq Q (k + 1)) := by decide +kernel

/-- The degree is the same at every hexagon. -/
theorem face_indep {φ : Fin 24 → Fin 24} (hφ : Loc φ) (B : Fin 8) : deg φ B = deg φ 0 := by
  have h := cancel (fun u v => th B (φ u) (φ v)) fun u v => th_anti B _ _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [dart] at h
  rw [sum_congr rfl fun A _ => (walk_six (v := fun k => φ (hx A k)) (fun k => hφ _ _ (hx_walk A k)) B).symm,
    sum_eq_zero (s := (univ : Finset (Fin 6))) fun Q _ =>
      walk_four (v := fun k => φ (sq Q k)) (fun k => hφ _ _ (sq_walk Q k)) B, add_zero, sum_sub_distrib] at h
  exact sub_eq_zero.1 h

lemma w_ne {B : Fin 8} {v : Fin 6 → Fin 24} (h : w B v ≠ 0) : ∃ p : Fin 6 → Fin 6, ∀ k, v k = hx B (p k) ∧
    ∀ l, ∃ k, p k = l := by
  unfold w at h
  split_ifs at h with h1 h2
  · obtain ⟨u, hu⟩ := h1
    exact ⟨fun k => k + u, fun k => ⟨hu k, fun l => ⟨l - u, sub_add_cancel _ _⟩⟩⟩
  · obtain ⟨u, hu⟩ := h2
    exact ⟨fun k => u - k, fun k => ⟨hu k, fun l => ⟨u - l, sub_sub_cancel _ _⟩⟩⟩
  · exact absurd rfl h

lemma hx_sub : ∀ B B', (∀ k, ∃ l, hx B k = hx B' l) → B = B' := by decide +kernel

lemma w_unique {B B' : Fin 8} {v : Fin 6 → Fin 24} (h : w B v ≠ 0) (h' : w B' v ≠ 0) : B = B' := by
  obtain ⟨p, hp⟩ := w_ne h
  obtain ⟨p', hp'⟩ := w_ne h'
  refine hx_sub _ _ fun l => ?_
  obtain ⟨k, hk⟩ := (hp 0).2 l
  exact ⟨p' k, by rw [← hk, ← (hp k).1, (hp' k).1]⟩

lemma hx_cover : ∀ a, ∃ B k, hx B k = a := by decide +kernel

lemma w_bound (B : Fin 8) (v : Fin 6 → Fin 24) : |w B v| ≤ 1 := by
  unfold w; split_ifs <;> simp

/-- A local map of degree other than 0 is onto, and its degree is 1 or −1. -/
lemma onto_of_deg {φ : Fin 24 → Fin 24} (hφ : Loc φ) (h : deg φ 0 ≠ 0) :
    Function.Surjective φ ∧ ∀ B, |deg φ B| ≤ 1 := by
  have h1 : ∀ B, ∃ A, w B (fun k => φ (hx A k)) ≠ 0 := fun B => by
    have h2 : deg φ B ≠ 0 := by rw [face_indep hφ]; exact h
    obtain ⟨A, -, hA⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨A, hA⟩
  choose α hα using h1
  have hinj : Function.Injective α := fun B B' e => w_unique (hα B) (by rw [e]; exact hα B')
  refine ⟨fun a => ?_, fun B => ?_⟩
  · obtain ⟨B, l, rfl⟩ := hx_cover a
    obtain ⟨p, hp⟩ := w_ne (hα B)
    obtain ⟨k, hk⟩ := (hp 0).2 l
    exact ⟨hx (α B) k, by rw [(hp k).1, hk]⟩
  · have : deg φ B = w B fun k => φ (hx (α B) k) := by
      refine Fintype.sum_eq_single _ fun A hA => ?_
      obtain ⟨B', rfl⟩ := Finite.surjective_of_injective hinj A
      by_contra h3
      exact hA (by rw [w_unique h3 (hα B')])
    rw [this]
    exact w_bound _ _

lemma adj_dist : ∀ i j, adj i j → dist (tab i) (tab j) ≤ 1 := by decide +kernel

lemma w_const : ∀ B a, w B (fun _ => a) = 0 := by decide +kernel

lemma deg_id : deg id 0 = 1 := by decide +kernel

noncomputable def numb : Rk 4 ≃ Fin 24 := (Equiv.ofBijective tab tab_bij).symm

lemma tab_numb (r : Rk 4) : tab (numb r) = r := (Equiv.ofBijective tab tab_bij).apply_symm_apply r

lemma numb_tab (a : Fin 24) : numb (tab a) = a := (Equiv.ofBijective tab tab_bij).symm_apply_apply a

end Four

/-! ### Rankings and rules -/

open Four

/-- The degree of a map of the rankings of four alternatives. -/
noncomputable def degree (φ : Rk 4 → Rk 4) : ℤ := deg (fun a => numb (φ (tab a))) 0

lemma loc_numb {φ : Rk 4 → Rk 4} (hφ : Local1 φ) : Loc fun a => numb (φ (tab a)) := fun i j h =>
  ball_spec _ _ (by rw [tab_numb, tab_numb]; exact hφ _ _ (adj_dist i j h))

/-- Two local maps that are within one step of each other have the same degree. -/
theorem degree_step {φ φ' : Rk 4 → Rk 4} (hφ : Local1 φ) (hφ' : Local1 φ') (h : ∀ r, dist (φ r) (φ' r) ≤ 1) :
    degree φ = degree φ' := by
  unfold degree deg
  exact sum_congr rfl fun A _ => w_near (fun k => loc_numb hφ _ _ (hx_walk A k)) (fun k => loc_numb hφ' _ _ (hx_walk A k))
    (fun k => ball_spec _ _ (by rw [tab_numb, tab_numb]; exact h _)) 0

/-- A local map of degree other than 0 is an automorphism. -/
theorem auto_of_degree {φ : Rk 4 → Rk 4} (hφ : Local1 φ) (h : degree φ ≠ 0) : IsAuto φ := by
  have hs : Function.Surjective φ := fun r => by
    obtain ⟨a, ha⟩ := (onto_of_deg (loc_numb hφ) h).1 (numb r)
    exact ⟨tab a, numb.injective ha⟩
  have hb : Function.Bijective φ := ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  -- the steps are finitely many, so every step is the image of a step
  let E := {p : Rk 4 × Rk 4 // dist p.1 p.2 ≤ 1}
  let Φ : E → E := fun p => ⟨(φ p.1.1, φ p.1.2), hφ _ _ p.2⟩
  have hΦ : Function.Injective Φ := fun p q e => by
    have e1 := congrArg (fun p : E => p.1.1) e
    have e2 := congrArg (fun p : E => p.1.2) e
    exact Subtype.ext (Prod.ext (hb.1 e1) (hb.1 e2))
  have back : ∀ r s, dist (φ r) (φ s) ≤ 1 → dist r s ≤ 1 := fun r s hrs => by
    obtain ⟨p, hp⟩ := Finite.surjective_of_injective hΦ ⟨(φ r, φ s), hrs⟩
    have e1 := congrArg (fun p : E => p.1.1) hp
    have e2 := congrArg (fun p : E => p.1.2) hp
    rw [← hb.1 e1, ← hb.1 e2]
    exact p.2
  have zero : ∀ r s : Rk 4, dist r s = 0 ↔ r = s := fun r s => ⟨eq_of_dist_zero, fun e => by rw [e, dist_self]⟩
  refine ⟨hb, fun r s => ?_⟩
  have h1 := hφ r s
  have h2 := back r s
  have h3 : dist (φ r) (φ s) = 0 ↔ dist r s = 0 := by rw [zero, zero]; exact hb.1.eq_iff
  omega

theorem degree_abs {φ : Rk 4 → Rk 4} (hφ : Local1 φ) : |degree φ| ≤ 1 := by
  by_cases h : degree φ = 0
  · rw [h]; simp
  · exact (onto_of_deg (loc_numb hφ) h).2 0

lemma degree_id : degree id = 1 := by
  have : (fun a => numb (id (tab a))) = id := funext fun a => numb_tab a
  unfold degree
  rw [this, deg_id]

lemma degree_const (r : Rk 4) : degree (fun _ => r) = 0 := by
  unfold degree deg
  exact sum_eq_zero fun _ _ => w_const _ _

variable {ι : Type*} [DecidableEq ι]

lemma slice_local {F : (ι → Rk 4) → Rk 4} (hF : LocalRule F) (i : ι) (c : ι → Rk 4) : Local1 (slice F i c) :=
  fun s s' h => by
    have := hF (Function.update c i s) i s' (by rw [Function.update_self]; exact h)
    rwa [Function.update_idem] at this

/-- The degree of a voter does not depend on the rankings of the others. -/
theorem degree_context [Fintype ι] {F : (ι → Rk 4) → Rk 4} (hF : LocalRule F) (i : ι) (c c' : ι → Rk 4) :
    degree (slice F i c) = degree (slice F i c') := by
  refine all_profiles (P := fun e => degree (slice F i e) = degree (slice F i c')) (fun e j t he ht => ?_) rfl c
  rw [← he]
  by_cases hj : j = i
  · subst hj
    have : slice F j (Function.update e j t) = slice F j e := funext fun s => by simp [slice]
    rw [this]
  refine degree_step (slice_local hF _ _) (slice_local hF _ _) fun s => ?_
  have := hF (Function.update e i s) j t (by rw [Function.update_of_ne hj]; exact ht)
  rw [Function.update_comm (Ne.symm hj)] at this
  rw [dist_symm]
  exact this

/-- **Theorem 10**: for four alternatives a local rule has at most one voter of degree other than 0. -/
theorem theorem10 [Fintype ι] {F : (ι → Rk 4) → Rk 4} (hF : LocalRule F) {i j : ι} {c c' : ι → Rk 4}
    (hi : degree (slice F i c) ≠ 0) (hj : degree (slice F j c') ≠ 0) : i = j := by
  by_contra hij
  have h := one_slice le_rfl hF i c (auto_of_degree (slice_local hF i c) hi)
  refine hj ?_
  have : slice F j c' = fun _ => slice F i c (c' i) := funext fun s => by
    show F (Function.update c' j s) = _
    rw [h, Function.update_of_ne hij]
  rw [this, degree_const]

/-- **Theorem 10**, second sentence: a local Pareto rule has exactly one voter of degree 1, and all others have degree
0. -/
theorem theorem10_pareto [Fintype ι] {F : (ι → Rk 4) → Rk 4} (hF : LocalRule F) (hP : Pareto F) :
    ∃ i, ∀ c, degree (slice F i c) = 1 ∧ ∀ j, j ≠ i → degree (slice F j c) = 0 := by
  obtain ⟨i, hi⟩ := dict_pareto_four F hF hP
  refine ⟨i, fun c => ⟨?_, fun j hj => ?_⟩⟩
  · have : slice F i c = id := funext fun s => by simp [slice, hi]
    rw [this, degree_id]
  · have : slice F j c = fun _ => c i := funext fun s => by
      rw [slice, hi, Function.update_of_ne (Ne.symm hj)]
    rw [this, degree_const]

end Permutohedron
