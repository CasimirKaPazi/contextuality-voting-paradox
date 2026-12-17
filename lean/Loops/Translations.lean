/-
  Translations between loops: *Agreement between Views*
  (`notes/loops/agreement-between-views.md`, Section 8a).

  The setting is that of `Loops.LoopsOfRelations`: relations R i on one type of
  values, contexts i < n, `Section R n` a global section. A translation along the
  same loop is a family of maps f i, periodic in i, that sends pairs allowed by
  R to pairs allowed by S.

  * `carry_section`, `carry_chain`: sections go to sections, and a run of any
    length that closes goes to one that closes.
  * `equivariant_iff`: for one-to-one monodromies h and g a map f with
    f ∘ h = g ∘ f exists exactly when every number of turns after which h has a
    fixed point is one after which g has one. The values may be infinitely many.
  * `order_three_levels`: if "above" on three levels is translated, around a
    loop, into steps that are functions, there is a section.
  * `order_finite`: if "above" on the whole numbers is translated, around a
    loop, into any relations on finitely many values, there is a section.
    `order_any`: the same for any system with finitely many variables and values.

  Not here: loops of different lengths (by hand, and computed in
  `scripts/contextuality/translations.py`).
-/
module

public import Mathlib
public import Loops.LoopsOfRelations

@[expose] public section

namespace Translations

open Loops

variable {V W : Type*}

theorem carry_section {R : ℕ → V → V → Prop} {S : ℕ → W → W → Prop} {n : ℕ} (f : ℕ → V → W)
    (hp : ∀ i, f (i + n) = f i)
    (hf : ∀ i a b, R (i % n) a b → S (i % n) (f i a) (f (i + 1) b)) :
    Section R n → Section S n := by
  rintro ⟨s, hs, h⟩
  exact ⟨fun i => f i (s i), fun i => by simp only [hp, hs], fun i => hf i _ _ (h i)⟩

theorem carry_chain {R : ℕ → V → V → Prop} {S : ℕ → W → W → Prop} (f : ℕ → V → W)
    (hf : ∀ i a b, R i a b → S i (f i a) (f (i + 1) b)) {m : ℕ} (hm : f m = f 0) {x : V}
    (h : Chain R m x x) : Chain S m (f 0 x) (f 0 x) := by
  obtain ⟨s, h0, h1, hs⟩ := h
  exact ⟨fun i => f i (s i), by simp only [h0], by simp only [h1, hm],
    fun i hi => hf i _ _ (hs i hi)⟩

theorem equivariant_iff [Nonempty W] (h : Equiv.Perm V) (g : Equiv.Perm W) :
    (∃ f : V → W, ∀ x, f (h x) = g (f x)) ↔
      ∀ j : ℕ, 0 < j → (∃ x, (h ^ j) x = x) → ∃ y, (g ^ j) y = y := by
  constructor
  · rintro ⟨f, hf⟩ j _ ⟨x, hx⟩
    have key : ∀ (j : ℕ) x, f ((h ^ j) x) = (g ^ j) (f x) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro x
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, ih]
    exact ⟨f x, by rw [← key, hx]⟩
  · intro H
    -- for every start r a value w that comes back whenever r does
    have hw : ∀ r : V, ∃ w : W, ∀ i : ℤ, (h ^ i) r = r → (g ^ i) w = w := by
      intro r
      by_cases hr : ∃ j : ℕ, 0 < j ∧ (h ^ j) r = r
      · classical
        obtain ⟨hp, hr'⟩ := Nat.find_spec hr
        set p := Nat.find hr with hpdef
        obtain ⟨w, hw⟩ := H p hp ⟨r, hr'⟩
        refine ⟨w, fun i hi => ?_⟩
        have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
        have e : i = p * (i / p) + i % p := (Int.mul_ediv_add_emod i p).symm
        have hhp : ∀ k : ℤ, (h ^ ((p : ℤ) * k)) r = r := fun k => by
          rw [zpow_mul]
          exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by simpa using hr') k
        have hgp : ∀ k : ℤ, (g ^ ((p : ℤ) * k)) w = w := fun k => by
          rw [zpow_mul]
          exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by simpa using hw) k
        have hm : (h ^ (i % p)) r = r := by
          have h1 := hi
          rw [e, add_comm, zpow_add, Equiv.Perm.mul_apply, hhp] at h1
          exact h1
        have hz : i % p = 0 := by
          by_contra hne
          have h0 := Int.emod_nonneg i hp0.ne'
          have hlt := Int.emod_lt_of_pos i hp0
          obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le h0
          rw [hq] at hm hlt hne
          have : q < p := by exact_mod_cast hlt
          exact Nat.find_min hr this ⟨by omega, by simpa using hm⟩
        rw [e, hz, add_zero]
        exact hgp _
      · refine ⟨Classical.arbitrary W, fun i hi => ?_⟩
        have : i = 0 := by
          by_contra hne
          refine hr ⟨i.natAbs, Int.natAbs_pos.2 hne, ?_⟩
          rcases Int.natAbs_eq i with h1 | h1
          · rw [h1, zpow_natCast] at hi; exact hi
          · rw [h1, zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq] at hi
            exact hi.symm
        simp [this]
    choose w hw using hw
    -- a start for every orbit, and the way from it
    let s := Equiv.Perm.SameCycle.setoid h
    let r : V → V := fun x => (Quotient.mk s x).out
    have hr : ∀ x, ∃ i : ℤ, (h ^ i) (r x) = x := fun x => Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    choose i hi using hr
    have hrr : ∀ x, r (h x) = r x := fun x => by
      have : Quotient.mk s (h x) = Quotient.mk s x := Quotient.sound ⟨-1, by simp⟩
      simp only [r, this]
    refine ⟨fun x => (g ^ i x) (w (r x)), fun x => ?_⟩
    have h1 : (h ^ (-(i x + 1) + i (h x))) (r x) = r x := by
      have h2 := hi (h x)
      rw [hrr] at h2
      rw [zpow_add, Equiv.Perm.mul_apply, h2, zpow_neg, Equiv.Perm.inv_eq_iff_eq,
        add_comm (i x) 1, zpow_add, Equiv.Perm.mul_apply, hi, zpow_one]
    have h3 := hw (r x) _ h1
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq] at h3
    change (g ^ i (h x)) (w (r (h x))) = g ((g ^ i x) (w (r x)))
    rw [hrr, h3, add_comm (i x) 1, zpow_add, Equiv.Perm.mul_apply, zpow_one]

/-- Steps that are functions σ i; levels 0, 1, 2 with "x above y". -/
theorem order_three_levels {n : ℕ} (hn : 0 < n) (σ : ℕ → W → W) (f : ℕ → Fin 3 → W)
    (hp : ∀ i, f (i + n) = f i)
    (hf : ∀ i x y, y < x → f (i + 1) y = σ (i % n) (f i x)) :
    Section (fun i a b => b = σ i a) n := by
  have h01 : ∀ i, f (i + 1) 0 = f (i + 1) 1 := fun i =>
    (hf i 2 0 (by decide)).trans (hf i 2 1 (by decide)).symm
  have h01' : ∀ i, f i 0 = f i 1 := fun i => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := h01 (i + m)
    rwa [add_assoc, hp] at this
  refine ⟨fun i => f i 1, fun i => by simp only [hp], fun i => ?_⟩
  change f (i + 1) 1 = σ (i % n) (f i 1)
  rw [← h01', hf i 1 0 (by decide)]

theorem order_finite [Finite W] {n : ℕ} (hn : 0 < n) (S : ℕ → W → W → Prop) (f : ℕ → ℤ → W)
    (hp : f n = f 0) (hf : ∀ i < n, ∀ x y, y < x → S i (f i x) (f (i + 1) y)) :
    Section S n := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℤ => f 0 (n * k)
  wlog hlt : b < a generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hab)
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hle : (n : ℤ) * b ≤ n * a - n := by nlinarith
  refine (prop1a S hn).2 ⟨f 0 (n * a), fun i => if i < n then f i (n * a - i) else f n (n * b),
    by simp [hn], by simp only [lt_irrefl, ite_false, hp]; exact he.symm, fun i hi => ?_⟩
  simp only [hi, ite_true]
  split_ifs with h
  · exact hf i hi _ _ (by push_cast; linarith)
  · obtain rfl : i + 1 = n := by omega
    exact hf i hi _ _ (by push_cast at hle ⊢; linarith)

/-- T is any system: finitely many variables I with finitely many values W, contexts k, and
    `Ok k s` if the assignment s is allowed in context k. Variable i of T reads variable
    `read i` of S, and S says in the context read by k that p k is above q k. -/
theorem order_any {I B K : Type*} [Finite I] [Finite W] [DecidableEq B] (read : I → B)
    (p q : K → B) (hpq : ∀ k, p k ≠ q k) (Ok : K → (I → W) → Prop) (f : I → ℤ → W)
    (hf : ∀ k (l : B → ℤ), l (q k) < l (p k) → Ok k fun i => f i (l (read i))) :
    ∃ s, ∀ k, Ok k s := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite fun (x : ℤ) (i : I) => f i x
  wlog hlt : b < a generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hab)
  refine ⟨fun i => f i a, fun k => ?_⟩
  have h := hf k (fun v => if v = p k then a else b) (by simp [(hpq k).symm, hlt])
  convert h using 2 with i
  split_ifs
  · rfl
  · exact congrFun he i

end Translations
