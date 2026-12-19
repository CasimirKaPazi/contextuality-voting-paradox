/-
  Translations between loops: *Numbers on Loops*
  (`notes/loops/numbers-on-loops.md`, Section 3).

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

  * `run`, `run_add`, `translation_iff_equivariant`: for loops of the same length with
    one-to-one steps `σ i`, `τ i` (permutations, periodic in `i`), a translation along the
    same loop is exactly a map `f₀` with `f₀ ∘ h = g ∘ f₀` for the monodromies
    `h = run σ n`, `g = run τ n`: its value map at variable 0 is one, and from one the value
    maps at the other variables are `run τ i ∘ f₀ ∘ (run σ i)⁻¹`. `translation_iff`: with
    `equivariant_iff`, Proposition 10 for loops of the same length with the variables kept.

  Not here: loops of different lengths, translations that change which variable is read,
  and the necessity by the winding of the walk of variables read, with the case of winding
  zero (by hand, and computed in `scripts/contextuality/translations.py`).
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

/-! ### A translation along the same loop is an equivariant map of the monodromies -/

section SameLoop

/-- The run of the first `k` steps, as a permutation: `run σ (k + 1) = σ k ∘ run σ k`. -/
def run (σ : ℕ → Equiv.Perm V) : ℕ → Equiv.Perm V
  | 0 => 1
  | k + 1 => σ k * run σ k

lemma run_add {σ : ℕ → Equiv.Perm V} {n : ℕ} (hσ : ∀ i, σ (i + n) = σ i) (i : ℕ) :
    run σ (n + i) = run σ i * run σ n := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [← add_assoc, run, ih, run, add_comm n i, hσ, mul_assoc]

/-- **Proposition 10, same length, variables kept.** For loops of `n` contexts with one-to-one
steps `σ i` and `τ i` (periodic in `i`), a translation along the same loop (value maps `f i`,
periodic, sending the pairs allowed by `σ` to pairs allowed by `τ`) exists exactly when there
is a map `f₀` with `f₀ ∘ h = g ∘ f₀` for the monodromies `h = run σ n` and `g = run τ n`. -/
theorem translation_iff_equivariant {σ : ℕ → Equiv.Perm V} {τ : ℕ → Equiv.Perm W} {n : ℕ}
    (hσ : ∀ i, σ (i + n) = σ i) (hτ : ∀ i, τ (i + n) = τ i) :
    (∃ f : ℕ → V → W, (∀ i, f (i + n) = f i) ∧
        ∀ i a b, b = σ i a → f (i + 1) b = τ i (f i a)) ↔
      ∃ f₀ : V → W, ∀ x, f₀ (run σ n x) = run τ n (f₀ x) := by
  constructor
  · rintro ⟨f, hp, hf⟩
    refine ⟨f 0, fun x => ?_⟩
    have key : ∀ k x, f k (run σ k x) = run τ k (f 0 x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        show f (k + 1) (σ k (run σ k x)) = τ k (run τ k (f 0 x))
        rw [hf k (run σ k x) _ rfl, ih]
    have := key n x
    rwa [show f n = f 0 by simpa using hp 0] at this
  · rintro ⟨f₀, hf₀⟩
    refine ⟨fun i a => run τ i (f₀ ((run σ i)⁻¹ a)), fun i => ?_, fun i a b hb => ?_⟩
    · funext a
      simp only
      rw [add_comm i n, run_add hσ, run_add hτ, mul_inv_rev, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply]
      congr 1
      have : run σ n ((run σ n)⁻¹ ((run σ i)⁻¹ a)) = (run σ i)⁻¹ a := by simp
      rw [← this, hf₀]
      simp
    · subst hb
      show run τ (i + 1) (f₀ ((σ i * run σ i)⁻¹ (σ i a))) = τ i (run τ i (f₀ ((run σ i)⁻¹ a)))
      simp [run, mul_inv_rev]

/-- **Proposition 10 for loops of the same length, with the variables kept**: a translation
exists exactly when the target closes after every number of turns after which the source
closes. -/
theorem translation_iff [Nonempty W] {σ : ℕ → Equiv.Perm V} {τ : ℕ → Equiv.Perm W} {n : ℕ}
    (hσ : ∀ i, σ (i + n) = σ i) (hτ : ∀ i, τ (i + n) = τ i) :
    (∃ f : ℕ → V → W, (∀ i, f (i + n) = f i) ∧
        ∀ i a b, b = σ i a → f (i + 1) b = τ i (f i a)) ↔
      ∀ j : ℕ, 0 < j → (∃ x, (run σ n ^ j) x = x) → ∃ y, (run τ n ^ j) y = y := by
  rw [translation_iff_equivariant hσ hτ, ← equivariant_iff]

end SameLoop

end Translations
