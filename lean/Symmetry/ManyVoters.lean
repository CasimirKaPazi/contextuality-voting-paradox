/-
  Any number of voters and of alternatives: *Equivariant Obstructions* (`notes/symmetry/equivariant-obstructions.md`),
  Section 6.5a, Theorem 17. If every local Pareto rule on four alternatives is a dictatorship, so is every local Pareto
  rule on n ≥ 4 alternatives, for the same voters (`many_voters`). With unanimity in place of Pareto this fails for many
  voters (`HubRule.lean`).

  The step from n to n + 1 alternatives:

  * `facet_voter`: on the rankings with x first one voter i decides the order of the others, by the statement for n;
    the same holds for x last.
  * `leave_facet`: then i decides this order whatever the other voters report, also outside the facet. Read without x,
    the slice of i is a local map of the rankings of n alternatives. It is the identity while the others are in the
    facet, and when one of them takes a step it stays within one step of the identity, so it stays the identity
    (`near_id`).
  * The voter is the same for every facet (`clash`, from `TwoVoters.lean`).
  * So the outcome orders all alternatives but the first of i's ranking as i does, and all but the last. Only the pair
    of the first and the last is left, and a third alternative between them settles it.

  `many_voters_of_slice` takes from Theorem 10 only that a local Pareto rule on four alternatives has a slice that is an
  automorphism.
-/
module

public import Mathlib
public import Symmetry.NearIdentity
public import Symmetry.TwoVoters

@[expose] public section

open Finset

namespace Permutohedron

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

/-- Pareto: what all voters prefer, the outcome prefers. -/
def Pareto (F : (ι → Rk n) → Rk n) : Prop := ∀ c x y, (∀ j, c j x < c j y) → F c x < F c y

omit [DecidableEq ι] in
lemma Pareto.unanimous {F : (ι → Rk n) → Rk n} (hF : Pareto F) (r : Rk n) : F (fun _ => r) = r :=
  (ext_lt fun y z h => hF _ y z fun _ => h).symm

/-- Every local Pareto rule of the voters ι on n alternatives is a dictatorship. -/
def DictFor (ι : Type*) [DecidableEq ι] (n : ℕ) : Prop :=
  ∀ F : (ι → Rk n) → Rk n, LocalRule F → Pareto F → ∃ i, ∀ c, F c = c i

/-- What holds at one profile and is kept by every step of a voter holds at every profile. -/
lemma all_profiles [Fintype ι] {P : (ι → Rk n) → Prop} (step : ∀ e j t, P e → dist (e j) t ≤ 1 → P (Function.update e j t))
    {d : ι → Rk n} (hd : P d) (c : ι → Rk n) : P c := by
  have one : ∀ (e : ι → Rk n) (j : ι) (t : Rk n), P e → P (Function.update e j t) := by
    intro e j t he
    have hpath := connected (e j) t
    induction hpath with
    | refl => rwa [Function.update_eq_self]
    | @tail b' c' _ hst ih =>
      have := step _ j c' ih (by rw [Function.update_self]; exact hst.le)
      rwa [Function.update_idem] at this
  have key : ∀ S : Finset ι, P (fun j => if j ∈ S then c j else d j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hd
    | insert j S _ ih =>
      have e : (fun k => if k ∈ insert j S then c k else d k) =
          Function.update (fun k => if k ∈ S then c k else d k) j (c j) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [e]
      exact one _ j _ ih
  simpa using key univ

lemma ins_update (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) (d : ι → Rk n) (j : ι) (t : Rk n) :
    (fun k => ins x hc (Function.update d j t k)) = Function.update (fun k => ins x hc (d k)) j (ins x hc t) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- On the facet with x at the place c one voter decides the order of the others. -/
lemma facet_voter (hD : DictFor ι n) {F : (ι → Rk (n + 1)) → Rk (n + 1)} (hF : LocalRule F)
    (hu : Pareto F) (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) :
    ∃ i, ∀ d : ι → Rk n, del x (F fun j => ins x hc (d j)) = d i := by
  refine hD (fun d => del x (F fun j => ins x hc (d j))) (fun d j t h => ?_) fun d y z h => ?_
  swap
  · rw [del_lt]
    exact hu _ _ _ fun j => (ins_lt x hc (d j) y z).2 (h j)
  simp only [ins_update]
  exact (del_dist _ _ _).trans (hF _ _ _ ((ins_dist x hc _ _).trans h))

/-- A voter who decides the order of the others on the facet decides it whatever the other voters report. -/
lemma leave_facet [Fintype ι] (h4 : 4 ≤ n) {F : (ι → Rk (n + 1)) → Rk (n + 1)} (hF : LocalRule F) {x : Fin (n + 1)}
    {c : ℕ} (hc : c = 0 ∨ c = n + 1) {i : ι} (hi : ∀ d : ι → Rk n, del x (F fun j => ins x hc (d j)) = d i)
    (e : ι → Rk (n + 1)) (he : At (e i) x c) : del x (F e) = del x (e i) := by
  have h : ∀ e : ι → Rk (n + 1), ∀ s : Rk n, del x (F (Function.update e i (ins x hc s))) = s := by
    refine all_profiles (P := fun e => ∀ s : Rk n, del x (F (Function.update e i (ins x hc s))) = s)
      (fun e j t he ht => ?_) (d := fun _ => ins x hc 1) fun s => ?_
    · by_cases hj : j = i
      · subst hj; simpa using he
      refine fun s => congrFun (near_id h4 (ψ := fun s => del x (F (Function.update (Function.update e j t) i (ins x hc s))))
        (fun s s' hs => ?_) fun s => ?_) s
      · have h1 := hF (Function.update (Function.update e j t) i (ins x hc s)) i (ins x hc s')
          (by rw [Function.update_self]; exact (ins_dist x hc _ _).trans hs)
        rw [Function.update_idem] at h1
        exact (del_dist _ _ _).trans h1
      · have h1 := hF (Function.update e i (ins x hc s)) j t (by rw [Function.update_of_ne hj]; exact ht)
        rw [Function.update_comm (Ne.symm hj)] at h1
        have h2 := (del_dist x _ _).trans h1
        rwa [he s] at h2
    · have := hi (Function.update (fun _ => 1) i s)
      rwa [ins_update, Function.update_self] at this
  have := h e (del x (e i))
  rwa [ins_del hc he, Function.update_eq_self] at this

/-- Two rankings that are equal without x order the other alternatives alike. -/
lemma lt_of_del {x : Fin (n + 1)} {G s : Rk (n + 1)} (h : del x G = del x s) {y z : Fin (n + 1)} (hy : y ≠ x)
    (hz : z ≠ x) : G y < G z ↔ s y < s z := by
  obtain ⟨y, rfl⟩ := (Fin.eq_self_or_eq_succAbove x y).resolve_left hy
  obtain ⟨z, rfl⟩ := (Fin.eq_self_or_eq_succAbove x z).resolve_left hz
  rw [← del_lt, ← del_lt, h]

lemma avoid (h3 : 3 ≤ n) (x y : Fin n) : ∃ w, w ≠ x ∧ w ≠ y := by
  by_contra h
  push Not at h
  have h1 : (univ : Finset (Fin n)) ⊆ {x, y} := fun w _ => by
    rw [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.2 (h w)
  have h2 := (card_le_card h1).trans card_le_two
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-- The step from n to n + 1 alternatives. -/
theorem dict_succ [Fintype ι] (h4 : 4 ≤ n) (hD : DictFor ι n) : DictFor ι (n + 1) := by
  intro F hF hu
  choose I hI using fun x => facet_voter hD hF hu x (Or.inl rfl : 0 = 0 ∨ 0 = n + 1)
  choose J hJ using fun y => facet_voter hD hF hu y (Or.inr rfl : n + 1 = 0 ∨ n + 1 = n + 1)
  have top : ∀ x e, IsTop (e (I x)) x → del x (F e) = del x (e (I x)) := fun x e h =>
    leave_facet h4 hF _ (hI x) e (Or.inl ⟨rfl, h⟩)
  have bot : ∀ y e, IsBot (e (J y)) y → del y (F e) = del y (e (J y)) := fun y e h =>
    leave_facet h4 hF _ (hJ y) e (Or.inr ⟨rfl, h⟩)
  have toTop' : ∀ {r : Rk (n + 1)} {x}, At r x 0 → IsTop r x := fun h => h.elim And.right fun h => absurd h.1 (by omega)
  have toBot' : ∀ {r : Rk (n + 1)} {x}, At r x (n + 1) → IsBot r x := fun h =>
    h.elim (fun h => absurd h.1 (by omega)) And.right
  -- the facets "x first" and "y last" have the same voter
  have same : ∀ x y, x ≠ y → I x = J y := fun x y hxy => by
    by_contra hne
    refine clash (F := fun s t => F fun k => if k = I x then s else t) (by omega) hxy
      (fun s t hs _ u v hu hv => ?_) fun s t hs _ u v hu hv => ?_
    · have := top x (fun k => if k = I x then s else t) (by simpa using toTop' hs)
      exact lt_of_del (by simpa using this) hu hv
    · have := bot y (fun k => if k = I x then t else s) (by simpa [Ne.symm hne] using toBot' hs)
      exact lt_of_del (by simpa [Ne.symm hne] using this) hu hv
  have hI0 : ∀ x, I x = I 0 := fun x => by
    obtain ⟨y, h1, h2⟩ := avoid (by omega : 3 ≤ n + 1) x 0
    rw [same x y h1.symm, same 0 y h2.symm]
  have hJ0 : ∀ y, J y = I 0 := fun y => by
    obtain ⟨x, h1, -⟩ := avoid (by omega : 3 ≤ n + 1) y y
    rw [← same x y h1, hI0]
  refine ⟨I 0, fun e => ?_⟩
  obtain ⟨x, hx⟩ := exists_top (by omega) (e (I 0))
  obtain ⟨y, hy⟩ := exists_bot (by omega) (e (I 0))
  have tx := top x e (by rw [hI0]; exact hx)
  have ty := bot y e (by rw [hJ0]; exact hy)
  rw [hI0] at tx
  rw [hJ0] at ty
  refine (ext_lt fun u v huv => ?_).symm
  have hv : v ≠ x := fun h => by
    subst h
    exact lt_asymm huv (hx u fun h => by subst h; exact lt_irrefl _ huv)
  have hu' : u ≠ y := fun h => by
    subst h
    exact lt_asymm huv (hy v fun h => by subst h; exact lt_irrefl _ huv)
  by_cases h1 : u = x
  · by_cases h2 : v = y
    · subst h1 h2
      obtain ⟨w, hw1, hw2⟩ := avoid (by omega : 3 ≤ n + 1) u v
      exact ((lt_of_del ty hu' hw2).2 (hx w hw1)).trans ((lt_of_del tx hw1 hv).2 (hy w hw2))
    · exact (lt_of_del ty hu' h2).2 huv
  · exact (lt_of_del tx h1 hv).2 huv

/-- **Theorem 17**: if every local Pareto rule of the voters ι on four alternatives is a dictatorship, so is every
local Pareto rule of these voters on n ≥ 4 alternatives. -/
theorem many_voters [Fintype ι] (h : DictFor ι 4) (n : ℕ) (hn : 4 ≤ n) : DictFor ι n := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact dict_succ hn ih

/-- The same from the part of Theorem 10 that gives one slice that is an automorphism. -/
theorem many_voters_of_slice [Fintype ι] (h : ∀ F : (ι → Rk 4) → Rk 4, LocalRule F → Pareto F →
    ∃ i d, IsAuto (slice F i d)) (n : ℕ) (hn : 4 ≤ n) : DictFor ι n :=
  many_voters (fun F hF hu => by
    obtain ⟨i, d, hd⟩ := h F hF hu
    exact ⟨i, thm16 le_rfl hF hu.unanimous i d hd⟩) n hn

end Permutohedron
