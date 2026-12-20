/-
  Unanimity is not enough for many voters: *Equivariant Obstructions* (`notes/symmetry/equivariant-obstructions.md`),
  Section 6.5a, Proposition 18. For n ≥ 2 alternatives and at least n(n − 1) voters there is a local unanimous rule that
  treats all voters alike, so no voter is a dictator (`hub_rule`).

  The distance of a profile from "all report r" is the sum of the voters' distances from r (`tot`). The unanimous
  profiles are at least as far apart as there are voters, and two rankings differ in at most M = n(n − 1)/2 pairs
  (`dist_le`). So within distance less than M of a profile there is at most one unanimous profile. If it is "all report
  r", at distance j, the outcome is the j-th ranking on a path from r to a fixed ranking, the hub (`exists_path`).
  Otherwise it is the hub. A step of one voter changes the distance by at most one, so the rule is local. This rule is
  not Pareto: near "all report r" it leaves r, also on pairs that all voters order alike.
-/
module

public import Mathlib
public import Symmetry.NearIdentity
public import Symmetry.TwoVoters

@[expose] public section

open Finset

namespace Permutohedron

variable {n : ℕ} {ι : Type*}

/-- Two rankings differ in at most n(n − 1)/2 pairs. -/
lemma dist_le (r s : Rk n) : 2 * dist r s ≤ n * (n - 1) := by
  have h1 : dist r s = #(univ.filter fun p : Fin n × Fin n => r p.1 < r p.2 ∧ s p.2 < s p.1) := rfl
  have h2 : dist s r = #(univ.filter fun p : Fin n × Fin n => s p.1 < s p.2 ∧ r p.2 < r p.1) := rfl
  have hd : Disjoint (univ.filter fun p : Fin n × Fin n => r p.1 < r p.2 ∧ s p.2 < s p.1)
      (univ.filter fun p : Fin n × Fin n => s p.1 < s p.2 ∧ r p.2 < r p.1) :=
    disjoint_filter.2 fun p _ h h' => lt_asymm h.1 h'.2
  have h3 := card_le_card (s := (univ.filter fun p : Fin n × Fin n => r p.1 < r p.2 ∧ s p.2 < s p.1) ∪
    univ.filter fun p : Fin n × Fin n => s p.1 < s p.2 ∧ r p.2 < r p.1) (t := (univ : Finset (Fin n)).offDiag)
    fun p hp => by
      rw [mem_offDiag]
      refine ⟨mem_univ _, mem_univ _, fun e => ?_⟩
      rw [mem_union, Finset.mem_filter, Finset.mem_filter, e] at hp
      rcases hp with hp | hp <;> exact lt_irrefl _ hp.2.1
  rw [card_union_of_disjoint hd, ← h1, ← h2, dist_symm s r, offDiag_card, card_univ, Fintype.card_fin,
    ← Nat.mul_sub_one] at h3
  omega

/-- A path from r to the hub, which stays there. -/
lemma exists_path (r : Rk n) : ∃ p : ℕ → Rk n, p 0 = r ∧ (∀ j, dist (p j) (p (j + 1)) ≤ 1) ∧
    ∀ j, dist r 1 ≤ j → p j = 1 := by
  induction h : dist r 1 using Nat.strong_induction_on generalizing r with
  | _ k ih =>
    by_cases hr : r = 1
    · exact ⟨fun _ => 1, hr.symm, fun _ => by rw [dist_self]; exact zero_le_one, fun _ _ => rfl⟩
    obtain ⟨x, y, hxy, hs⟩ := exists_adjacent hr
    obtain ⟨h1, h2⟩ := step_towards hxy hs
    obtain ⟨p, p0, p1, p2⟩ := ih (dist (Equiv.swap (r x) (r y) * r) 1) (by omega) _ rfl
    refine ⟨fun j => j.casesOn r p, rfl, fun j => ?_, fun j hj => ?_⟩
    · cases j with
      | zero => show dist r (p 0) ≤ 1; rw [p0]; omega
      | succ j => exact p1 j
    · cases j with
      | zero => omega
      | succ j => exact p2 j (by omega)

/-- The distance of a profile from "all report r". -/
def tot [Fintype ι] (c : ι → Rk n) (r : Rk n) : ℕ := ∑ j, dist (c j) r

lemma tot_far [Fintype ι] (c : ι → Rk n) {r s : Rk n} (h : r ≠ s) : Fintype.card ι ≤ tot c r + tot c s := by
  have h1 : ∀ j ∈ (univ : Finset ι), 1 ≤ dist (c j) r + dist (c j) s := fun j _ => by
    by_contra h0
    exact h ((eq_of_dist_zero (by omega : dist (c j) r = 0)).symm.trans (eq_of_dist_zero (by omega)))
  have h2 := sum_le_sum h1
  rw [sum_const, card_univ, smul_eq_mul, mul_one, sum_add_distrib] at h2
  exact h2

lemma tot_step [Fintype ι] [DecidableEq ι] {c : ι → Rk n} {j : ι} {t : Rk n} (h : dist (c j) t ≤ 1) (r : Rk n) :
    tot (Function.update c j t) r ≤ tot c r + 1 ∧ tot c r ≤ tot (Function.update c j t) r + 1 := by
  have e1 : tot c r = dist (c j) r + ∑ k ∈ univ.erase j, dist (c k) r := (add_sum_erase _ _ (mem_univ j)).symm
  have e2 : tot (Function.update c j t) r = dist t r + ∑ k ∈ univ.erase j, dist (c k) r := by
    unfold tot
    rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
    refine congrArg _ (sum_congr rfl fun k hk => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have h1 := dist_triangle t (c j) r
  have h2 := dist_triangle (c j) t r
  rw [dist_symm t (c j)] at h1
  omega

/-- **Proposition 18**: for n ≥ 2 alternatives and at least n(n − 1) voters there is a local unanimous rule that treats
all voters alike; in particular no voter is a dictator. -/
theorem hub_rule [Fintype ι] [DecidableEq ι] (hn : 2 ≤ n) (hk : n * (n - 1) ≤ Fintype.card ι) :
    ∃ F : (ι → Rk n) → Rk n, LocalRule F ∧ (∀ r, F (fun _ => r) = r) ∧ (∀ (σ : Equiv.Perm ι) c, F (c ∘ σ) = F c) ∧
      ¬ ∃ i, ∀ c, F c = c i := by
  classical
  choose p p0 p1 p2 using fun r : Rk n => exists_path r
  obtain ⟨M, hM⟩ : ∃ M, n * (n - 1) = 2 * M := (Nat.even_mul_pred_self n).two_dvd
  have hMd : ∀ r s : Rk n, dist r s ≤ M := fun r s => by have := dist_le r s; omega
  have hM0 : 0 < M := by
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  let G : (Rk n → ℕ) → Rk n := fun T => if h : ∃ r, T r < M then p h.choose (T h.choose) else 1
  -- two unanimous profiles are not both near
  have uniq : ∀ (c : ι → Rk n) (r s : Rk n), tot c r < M → tot c s ≤ M → s = r := fun c r s h1 h2 => by
    by_contra h
    have := tot_far c h
    omega
  have val : ∀ (c c' : ι → Rk n) (r : Rk n), tot c r < M → (∀ s, tot c s ≤ tot c' s + 1) →
      G (tot c') = p r (tot c' r) := fun c c' r hr hc => by
    by_cases h : ∃ s, tot c' s < M
    · have e : h.choose = r := uniq c r _ hr (by have := h.choose_spec; have := hc h.choose; omega)
      simp only [G, dite_eq_left h]
      rw [e]
    · simp only [G, dite_eq_right h]
      push Not at h
      exact (p2 r _ ((hMd r 1).trans (h r))).symm
  have near : ∀ (r : Rk n) (a b : ℕ), a ≤ b + 1 → b ≤ a + 1 → dist (p r a) (p r b) ≤ 1 := fun r a b h1 h2 => by
    rcases (by omega : a = b ∨ b = a + 1 ∨ a = b + 1) with h | h | h
    · rw [h, dist_self]; exact zero_le_one
    · rw [h]; exact p1 r a
    · rw [h, dist_symm]; exact p1 r b
  have hun : ∀ r, G (tot fun _ : ι => r) = r := fun r => by
    have h0 : tot (fun _ : ι => r) r = 0 := by unfold tot; simp [dist_self]
    rw [val (fun _ => r) (fun _ => r) r (by omega) fun s => Nat.le_succ _, h0, p0]
  have han : ∀ (σ : Equiv.Perm ι) (c : ι → Rk n), tot (c ∘ σ) = tot c := fun σ c =>
    funext fun r => Equiv.sum_comp σ fun j => dist (c j) r
  refine ⟨fun c => G (tot c), fun c j t h => ?_, hun, fun σ c => by simp only [han], ?_⟩
  · have hs := tot_step (c := c) h
    show dist (G (tot c)) (G (tot (Function.update c j t))) ≤ 1
    by_cases h1 : ∃ r, tot c r < M
    · obtain ⟨r, hr⟩ := h1
      rw [val c c r hr fun s => Nat.le_succ _, val c _ r hr fun s => (hs s).2]
      exact near r _ _ (hs r).2 (hs r).1
    by_cases h2 : ∃ r, tot (Function.update c j t) r < M
    · obtain ⟨r, hr⟩ := h2
      rw [val _ c r hr fun s => (hs s).1, val _ _ r hr fun s => Nat.le_succ _]
      exact near r _ _ (hs r).2 (hs r).1
    · simp only [G, dite_eq_right h1, dite_eq_right h2, dist_self]; exact zero_le_one
  · rintro ⟨i, hi⟩
    have hc : 1 < Fintype.card ι := by omega
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hc i
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : Equiv.swap a b ≠ (1 : Rk n) := fun h => by
      have := congrArg (fun r : Rk n => r a) h
      simp [a, b, Fin.ext_iff] at this
    refine hab ?_
    have h1 := hi (Function.update (fun _ => 1) i (Equiv.swap a b))
    have h2 := hi (Function.update (fun _ => 1) i (Equiv.swap a b) ∘ Equiv.swap i j)
    simp only [han, Function.comp_apply, Equiv.swap_apply_left, Function.update_of_ne hj] at h2
    simp only [Function.update_self] at h1
    exact h1.symm.trans h2

end Permutohedron
