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

  Loops of different lengths, with the variable read changing (section `General`). The loop S
  has `n` contexts with steps `σ i`, the loop T has `n'` with steps `τ j`, all permutations,
  indexed by `ZMod n` and `ZMod n'`; context i has the variables i and i + 1, and its allowed
  pairs are (a, σ i a). The monodromy `mono σ` is the run of the n steps from variable 0, and
  S closes after m turns when `mono σ ^ m` has a fixed point.

  * `IsTranslation σ τ read f`: variable j of T reads variable `read j` of S and turns its
    value a into `f j a`; for every context j of T some context i of S contains both
    variables read, and every assignment allowed in i is turned into one allowed in j.
    Constants that read nothing are not part of this definition.
  * `IsLine`, `lineAt`, `line_unique`, `line_period_mul`: assignments of the line that covers
    S, one through every value, unique given one value, and periodic with period m n when the
    value at 0 is fixed by the m-th power of the monodromy.
  * `step_line`: for `n ≥ 3`, the values of a line at two integers at most one apart, lying
    over the variables read by a context of T, are turned into an allowed pair; this is where
    `n ≥ 3` enters, so that a context of S determines how the two integers lie.
    `lift_exists`: the variables read lift to integers R k with steps of at most one, with
    R (k + n') = R k + D, n dividing D and |D| ≤ n' (D/n is the number of times the
    variables read go around). `transport`: along the lift, a line of S is carried to a run
    of T.
  * `prop10_necessary`: **Proposition 10, necessity**. If T has no section, D = 0 is excluded
    (a line carried along would be a section of T), so n ≤ |D| ≤ n'; and if `mono σ ^ m`
    fixes a value, the line through it is periodic with period m n, and carried m times
    around T gives a value fixed by `mono τ ^ m`.
  * `prop10_sufficient`: **Proposition 10, sufficiency**, for `1 ≤ n ≤ n'`: variable k of T
    reads variable `min k n` of S, the value maps built from a map F with
    F ∘ mono σ = mono τ ∘ F (`equivariant_iff`). T may have a section here.
  * `prop10`: **Proposition 10**. For `n ≥ 3`, values in non-empty types (finitely or
    infinitely many) and T without section, a translation exists exactly when n ≤ n' and T
    closes after every number of turns after which S closes.

  Difference from the note: the hypotheses used are n ≥ 3 (not n' ≥ 3, which follows) and that
  T has no section; that S has no section is not needed (it follows from a translation, since
  sections are carried forwards). The value sets are to be non-empty. Constants are left out of
  the definition of a translation; `Loops.ArrangementTranslations` has Proposition 10 with them. Not here: the remarks on what is preserved and on steps that
  are not one-to-one (by hand, and computed in `scripts/contextuality/translations.py`).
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

/-! ### Loops of different lengths, with the variables read changing -/

section General

variable {n n' : ℕ}

/-- The steps of a loop indexed by `ZMod n`, read along the natural numbers. -/
def stepsN (σ : ZMod n → Equiv.Perm V) : ℕ → Equiv.Perm V := fun i => σ (i : ZMod n)

/-- The monodromy: the steps of one turn, from variable 0. -/
def mono (σ : ZMod n → Equiv.Perm V) : Equiv.Perm V := run (stepsN σ) n

lemma stepsN_periodic (σ : ZMod n → Equiv.Perm V) (i : ℕ) :
    stepsN σ (i + n) = stepsN σ i := by
  simp [stepsN]

lemma run_mul (σ : ZMod n → Equiv.Perm V) (m : ℕ) :
    run (stepsN σ) (m * n) = mono σ ^ m := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, run_add (stepsN_periodic σ), ih, pow_succ, mono]

/-- **A translation** from the loop S of `n` contexts with steps `σ` to the loop T of `n'`
contexts with steps `τ`. Variable `j` of T reads variable `read j` of S and turns its value `a`
into `f j a`. For every context `j` of T (variables `j`, `j + 1`) there is a context `i` of S
(variables `i`, `i + 1`) that contains both variables read, and every assignment allowed in it
(`s (i + 1) = σ i (s i)`; `s` is free elsewhere) is turned into one allowed in `j`. -/
def IsTranslation (σ : ZMod n → Equiv.Perm V) (τ : ZMod n' → Equiv.Perm W)
    (read : ZMod n' → ZMod n) (f : ZMod n' → V → W) : Prop :=
  ∀ j : ZMod n', ∃ i : ZMod n, (read j = i ∨ read j = i + 1) ∧
    (read (j + 1) = i ∨ read (j + 1) = i + 1) ∧
    ∀ s : ZMod n → V, s (i + 1) = σ i (s i) → f (j + 1) (s (read (j + 1))) = τ j (f j (s (read j)))

/-- A section of a loop. -/
def HasSection (τ : ZMod n' → Equiv.Perm W) : Prop := ∃ t : ZMod n' → W, ∀ j, t (j + 1) = τ j (t j)

/-- An assignment of the line that covers S: every step allowed. -/
def IsLine (σ : ZMod n → Equiv.Perm V) (v : ℤ → V) : Prop := ∀ l : ℤ, v (l + 1) = σ l (v l)

/-- The steps backwards from 0. -/
def back (σ : ZMod n → Equiv.Perm V) : ℕ → Equiv.Perm V
  | 0 => 1
  | k + 1 => back σ k * σ ((-((k : ℤ) + 1) : ℤ) : ZMod n)

/-- The assignment of the line with the value x at 0. -/
def lineAt (σ : ZMod n → Equiv.Perm V) (x : V) : ℤ → V
  | Int.ofNat k => run (stepsN σ) k x
  | Int.negSucc k => (back σ (k + 1))⁻¹ x

lemma lineAt_zero (σ : ZMod n → Equiv.Perm V) (x : V) : lineAt σ x 0 = x := rfl

lemma lineAt_line (σ : ZMod n → Equiv.Perm V) (x : V) : IsLine σ (lineAt σ x) := by
  intro l
  rcases l with k | k
  · show run (stepsN σ) (k + 1) x = _
    simp [run, stepsN, lineAt]
  · rcases k with _ | k
    · show x = σ ((Int.negSucc 0 : ℤ) : ZMod n) ((back σ 1)⁻¹ x)
      simp [back, Int.negSucc_eq]
    · show (back σ (k + 1))⁻¹ x = σ ((Int.negSucc (k + 1) : ℤ) : ZMod n) ((back σ (k + 2))⁻¹ x)
      rw [show back σ (k + 2) = back σ (k + 1) * σ ((-(((k + 1 : ℕ) : ℤ) + 1) : ℤ) : ZMod n)
        from rfl]
      rw [mul_inv_rev, Equiv.Perm.mul_apply, Int.negSucc_eq]
      simp

lemma line_unique {σ : ZMod n → Equiv.Perm V} {v w : ℤ → V} (hv : IsLine σ v) (hw : IsLine σ w)
    {a : ℤ} (h : v a = w a) : ∀ l, v l = w l := by
  intro l
  induction l using Int.inductionOn' (b := a) with
  | zero => exact h
  | succ k _ ih => rw [hv, hw, ih]
  | pred k _ ih =>
    have h1 := hv (k - 1); have h2 := hw (k - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2] at h1
    exact (σ _).injective h1.symm

lemma line_nat {σ : ZMod n → Equiv.Perm V} {v : ℤ → V} (hv : IsLine σ v) (k : ℕ) :
    v k = run (stepsN σ) k (v 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    push_cast
    rw [hv, ih]; simp [run, stepsN]

lemma line_period [NeZero n] {σ : ZMod n → Equiv.Perm V} {v : ℤ → V} (hv : IsLine σ v) {m : ℕ}
    (hm : (mono σ ^ m) (v 0) = v 0) : ∀ l : ℤ, v (l + (m * n : ℕ)) = v l := by
  have hw : IsLine σ fun l => v (l + (m * n : ℕ)) := fun l => by
    show v (l + 1 + (m * n : ℕ)) = σ l (v (l + (m * n : ℕ)))
    rw [show l + 1 + ((m * n : ℕ) : ℤ) = (l + (m * n : ℕ)) + 1 by ring, hv]
    congr 2
    push_cast; simp
  refine line_unique hw hv (a := 0) ?_
  show v (0 + ((m * n : ℕ) : ℤ)) = v 0
  rw [zero_add, line_nat hv, run_mul, hm]

lemma line_period_mul [NeZero n] {σ : ZMod n → Equiv.Perm V} {v : ℤ → V} (hv : IsLine σ v)
    {m : ℕ} (hm : (mono σ ^ m) (v 0) = v 0) (c l : ℤ) : v (l + c * (m * n : ℕ)) = v l := by
  have hp := line_period hv hm
  induction c using Int.induction_on generalizing l with
  | zero => simp
  | succ c ih => rw [add_mul, one_mul, ← add_assoc, hp, ih]
  | pred c ih =>
    rw [← hp (l + (-(c : ℤ) - 1) * ((m * n : ℕ) : ℤ)), ← ih l]
    congr 1; ring

lemma zmod_one_ne (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
  have := Nat.le_of_dvd one_pos this; omega

lemma zmod_two_ne (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd two_pos this; omega

/-- **The step.** Along a translation, if integers a and b, at most one apart, lie over the
variables read by the context `j` of T, the values of a line of S at a and b are turned into an
allowed pair of `j`. -/
theorem step_line (hn : 3 ≤ n) {σ : ZMod n → Equiv.Perm V} {τ : ZMod n' → Equiv.Perm W}
    {read : ZMod n' → ZMod n} {f : ZMod n' → V → W} (hT : IsTranslation σ τ read f)
    {v : ℤ → V} (hv : IsLine σ v) (j : ZMod n') {a b : ℤ} (ha : (a : ZMod n) = read j)
    (hb : (b : ZMod n) = read (j + 1)) (hab : b = a - 1 ∨ b = a ∨ b = a + 1) :
    f (j + 1) (v b) = τ j (f j (v a)) := by
  classical
  obtain ⟨i, hi1, hi2, hs⟩ := hT j
  have h1 := zmod_one_ne hn
  have h2 := zmod_two_ne hn
  -- an integer I over i with a and b in {I, I + 1}
  obtain ⟨I, hI, haI, hbI⟩ : ∃ I : ℤ, (I : ZMod n) = i ∧ (a = I ∨ a = I + 1) ∧
      (b = I ∨ b = I + 1) := by
    rcases hi1 with h | h
    · refine ⟨a, by rw [ha, h], Or.inl rfl, ?_⟩
      rcases hab with rfl | rfl | rfl
      · exfalso
        push_cast at hb
        rw [ha, h] at hb
        rcases hi2 with h' | h'
        · apply h1; linear_combination -(hb.trans h')
        · apply h2; linear_combination -(hb.trans h')
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ⟨a - 1, by push_cast; rw [ha, h]; ring, Or.inr (by ring), ?_⟩
      rcases hab with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by ring)
      · exfalso
        push_cast at hb
        rw [ha, h] at hb
        rcases hi2 with h' | h'
        · apply h2; linear_combination (hb.trans h')
        · apply h1; linear_combination (hb.trans h')
  have hne : i + 1 ≠ i := fun h => h1 (by linear_combination h)
  let s : ZMod n → V := fun u => if u = i then v I else v (I + 1)
  have hsI : s (i + 1) = σ i (s i) := by
    simp only [s, hne, ↓reduceIte]; rw [hv, hI]
  have hsv : ∀ c : ℤ, (c = I ∨ c = I + 1) → s (c : ZMod n) = v c := by
    rintro c (rfl | rfl)
    · simp [s, hI]
    · have : ((I + 1 : ℤ) : ZMod n) = i + 1 := by push_cast; rw [hI]
      simp only [s, this, hne, ↓reduceIte]
  have := hs s hsI
  rwa [← ha, ← hb, hsv a haI, hsv b hbI] at this

/-- The variables read, lifted to the integers so that each step is at most one. -/
theorem lift_exists [NeZero n] [NeZero n'] {σ : ZMod n → Equiv.Perm V}
    {τ : ZMod n' → Equiv.Perm W} {read : ZMod n' → ZMod n} {f : ZMod n' → V → W}
    (hT : IsTranslation σ τ read f) :
    ∃ R : ℕ → ℤ, ∃ D : ℤ, (∀ k, (R k : ZMod n) = read k) ∧
      (∀ k, R (k + 1) = R k - 1 ∨ R (k + 1) = R k ∨ R (k + 1) = R k + 1) ∧
      (∀ k, R (k + n') = R k + D) ∧ (n : ℤ) ∣ D ∧ |D| ≤ n' := by
  have hδ : ∀ j : ZMod n', ∃ δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧ read (j + 1) = read j + δ := by
    intro j
    obtain ⟨i, hi1, hi2, -⟩ := hT j
    rcases hi1 with h | h <;> rcases hi2 with h' | h'
    · exact ⟨0, by norm_num, by rw [h, h']; simp⟩
    · exact ⟨1, by norm_num, by rw [h, h']; simp⟩
    · exact ⟨-1, by norm_num, by rw [h, h']; push_cast; ring⟩
    · exact ⟨0, by norm_num, by rw [h, h']; simp⟩
  choose δ hδ1 hδ2 using hδ
  let d : ℕ → ℤ := fun k => δ (k : ZMod n')
  let R : ℕ → ℤ := fun k => ((read 0).val : ℤ) + ∑ l ∈ Finset.range k, d l
  have hR : ∀ k, (R k : ZMod n) = read k := by
    intro k
    induction k with
    | zero => simp [R]
    | succ k ih =>
      simp only [R, Finset.sum_range_succ] at ih ⊢
      push_cast at ih ⊢
      rw [← add_assoc, ih, hδ2]
  have hRs : ∀ k, R (k + 1) = R k + d k := fun k => by
    simp only [R, Finset.sum_range_succ]; ring
  have hdp : ∀ l, d (n' + l) = d l := fun l => by simp [d]
  refine ⟨R, R n' - R 0, hR, fun k => ?_, fun k => ?_, ?_, ?_⟩
  · rw [hRs]
    rcases hδ1 (k : ZMod n') with h | h | h
    · left; simp [d, h]; ring
    · right; left; simp [d, h]
    · right; right; simp [d, h]
  · simp only [R, add_comm k n', Finset.sum_range_add, hdp]; ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hR, hR]; simp
  · have : R n' - R 0 = ∑ l ∈ Finset.range n', d l := by simp [R]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ l ∈ Finset.range n', |d l| ≤ 1 := fun l _ => by
      rcases hδ1 (l : ZMod n') with h | h | h <;> simp [d, h]
    refine (Finset.sum_le_sum this).trans ?_
    simp

/-- Along the lift, every line of S is carried to a run of T. -/
theorem transport (hn : 3 ≤ n) {σ : ZMod n → Equiv.Perm V} {τ : ZMod n' → Equiv.Perm W}
    {read : ZMod n' → ZMod n} {f : ZMod n' → V → W} (hT : IsTranslation σ τ read f)
    {R : ℕ → ℤ} (hR : ∀ k, (R k : ZMod n) = read k)
    (hRs : ∀ k, R (k + 1) = R k - 1 ∨ R (k + 1) = R k ∨ R (k + 1) = R k + 1)
    {v : ℤ → V} (hv : IsLine σ v) (k : ℕ) :
    f k (v (R k)) = run (stepsN τ) k (f 0 (v (R 0))) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have := step_line hn hT hv (k : ZMod n') (hR k) (by rw [hR]; push_cast; rfl) (hRs k)
    push_cast
    rw [this, ih]; rfl

/-- **Proposition 10, necessity.** If T has no section, a translation from S to T gives
`n ≤ n'`, and T closes after every number of turns after which S closes. -/
theorem prop10_necessary (hn : 3 ≤ n) [NeZero n] [NeZero n'] [Nonempty V]
    {σ : ZMod n → Equiv.Perm V} {τ : ZMod n' → Equiv.Perm W} (hTs : ¬ HasSection τ)
    {read : ZMod n' → ZMod n} {f : ZMod n' → V → W} (hT : IsTranslation σ τ read f) :
    n ≤ n' ∧ ∀ m : ℕ, 0 < m → (∃ x, (mono σ ^ m) x = x) → ∃ y, (mono τ ^ m) y = y := by
  obtain ⟨R, D, hR, hRs, hRp, hdvd, hD⟩ := lift_exists hT
  have hRpm : ∀ m k, R (k + m * n') = R k + m * D := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro k; rw [Nat.succ_mul, ← add_assoc, hRp, ih]; push_cast; ring
  have hfp : ∀ m k : ℕ, f ((k + m * n' : ℕ) : ZMod n') = f k := fun m k => by simp
  refine ⟨?_, ?_⟩
  · -- the walk goes around: D ≠ 0
    have hD0 : D ≠ 0 := by
      intro hD0
      apply hTs
      obtain ⟨v, hv⟩ : ∃ v, IsLine σ v :=
        ⟨lineAt σ (Classical.arbitrary V), lineAt_line σ (Classical.arbitrary V)⟩
      let t' : ℕ → W := fun k => f k (v (R k))
      have ht'p : ∀ k, t' (k + n') = t' k := fun k => by
        simp only [t']
        rw [hRp, hD0, add_zero]
        congr 1; simp
      have ht' : ∀ k, t' (k + 1) = τ k (t' k) := fun k => by
        simp only [t']
        have := step_line hn hT hv (k : ZMod n') (hR k) (by rw [hR]; push_cast; rfl) (hRs k)
        push_cast; exact this
      have hper : Function.Periodic t' n' := ht'p
      refine ⟨fun j => t' j.val, fun j => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod n') = j := ⟨j.val, ZMod.natCast_zmod_val j⟩
      have hval : ∀ m : ℕ, t' ((m : ZMod n').val) = t' m := fun m => by
        rw [ZMod.val_natCast, hper.map_mod_nat]
      show t' (((k : ZMod n') + 1).val) = τ k (t' (k : ZMod n').val)
      rw [show (k : ZMod n') + 1 = ((k + 1 : ℕ) : ZMod n') by push_cast; rfl, hval, hval, ht']
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hD0 hc
    have : (n : ℤ) ≤ n' := by
      calc (n : ℤ) ≤ n * |c| := le_mul_of_one_le_right (by positivity)
              (Int.one_le_abs hc0)
        _ = |D| := by rw [hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
        _ ≤ n' := hD
    exact_mod_cast this
  · rintro m - ⟨x, hx⟩
    obtain ⟨v, hv, hv0⟩ : ∃ v, IsLine σ v ∧ v 0 = x := ⟨lineAt σ x, lineAt_line σ x, rfl⟩
    refine ⟨f 0 (v (R 0)), ?_⟩
    have h1 := transport hn hT hR hRs hv (m * n')
    rw [show ((m * n' : ℕ) : ZMod n') = 0 by simp] at h1
    have h2 : R (m * n') = R 0 + m * D := by simpa using hRpm m 0
    obtain ⟨c, hc⟩ := hdvd
    have h3 : v (R 0 + c * ((m * n : ℕ) : ℤ)) = v (R 0) :=
      line_period_mul hv (by rw [hv0]; exact hx) c (R 0)
    rw [h2, show (m : ℤ) * D = c * ((m * n : ℕ) : ℤ) by rw [hc]; push_cast; ring, h3,
      run_mul] at h1
    exact h1.symm

lemma val_cast_eq [NeZero n'] {X : Type*} (g : ℕ → X) (hg : g n' = g 0) (k : ℕ) (hk : k ≤ n') :
    g ((k : ZMod n').val) = g k := by
  rw [ZMod.val_natCast]
  rcases hk.lt_or_eq with h | rfl
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_self, hg]

/-- **Proposition 10, sufficiency.** If `1 ≤ n ≤ n'` and T closes after every number of turns
after which S closes, there is a translation: variable `k` of T reads variable `min k n` of S,
so that the variables of T beyond `n` read variable 0. -/
theorem prop10_sufficient [NeZero n] [NeZero n'] [Nonempty W] (hnn : n ≤ n')
    {σ : ZMod n → Equiv.Perm V} {τ : ZMod n' → Equiv.Perm W}
    (H : ∀ m : ℕ, 0 < m → (∃ x, (mono σ ^ m) x = x) → ∃ y, (mono τ ^ m) y = y) :
    ∃ read f, IsTranslation σ τ read f := by
  obtain ⟨F, hF⟩ := (equivariant_iff (mono σ) (mono τ)).mpr H
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  let ρ : ℕ → ZMod n := fun k => ((min k n : ℕ) : ZMod n)
  let φ : ℕ → V → W := fun k a => run (stepsN τ) k (F ((run (stepsN σ) (min k n))⁻¹ a))
  have hφn : φ n' = φ 0 := by
    funext a
    simp only [φ, min_eq_right hnn, Nat.zero_min, run, Equiv.Perm.one_apply, inv_one]
    have := hF ((run (stepsN σ) n)⁻¹ a)
    simp only [mono] at this
    rw [show (run (stepsN σ) n) ((run (stepsN σ) n)⁻¹ a) = a from by simp] at this
    exact this.symm
  have hρn : ρ n' = ρ 0 := by simp [ρ, min_eq_right hnn]
  refine ⟨fun j => ρ j.val, fun j => φ j.val, fun j => ?_⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < n' ∧ (k : ZMod n') = j :=
    ⟨j.val, ZMod.val_lt j, ZMod.natCast_zmod_val j⟩
  have e1 : ((k : ZMod n') + 1) = ((k + 1 : ℕ) : ZMod n') := by push_cast; rfl
  simp only [e1]
  rw [val_cast_eq ρ hρn k hk.le, val_cast_eq ρ hρn (k + 1) hk, val_cast_eq φ hφn k hk.le, val_cast_eq φ hφn (k + 1) hk]
  refine ⟨((min k (n - 1) : ℕ) : ZMod n), ?_, ?_, fun s hs => ?_⟩
  · rcases lt_or_ge k n with h | h
    · left; have : min k n = min k (n - 1) := by omega
      simp only [ρ, this]
    · right; have : min k n = min k (n - 1) + 1 := by omega
      simp only [ρ, this]; push_cast; rfl
  · right; have : min (k + 1) n = min k (n - 1) + 1 := by omega
    simp only [ρ, this]; push_cast; rfl
  · rcases lt_or_ge k n with h | h
    · have e2 : min (k + 1) n = k + 1 := by omega
      have e3 : min k n = k := by omega
      have e4 : min k (n - 1) = k := by omega
      simp only [ρ, φ, e2, e3]
      rw [show ((k + 1 : ℕ) : ZMod n) = ((min k (n - 1) : ℕ) : ZMod n) + 1 by
        rw [e4]; push_cast; rfl, hs, e4]
      simp [run, stepsN, mul_inv_rev]
    · have e2 : min (k + 1) n = n := by omega
      have e3 : min k n = n := by omega
      simp only [ρ, φ, e2, e3, run, stepsN, Equiv.Perm.mul_apply]

/-- **Proposition 10.** For loops S and T of `n ≥ 3` and `n'` contexts with one-to-one steps,
values in non-empty types (finitely or infinitely many), and T without section, a translation
from S to T exists exactly when `n ≤ n'` and T closes after every number of turns after which S
closes. -/
theorem prop10 (hn : 3 ≤ n) [NeZero n] [NeZero n'] [Nonempty V] [Nonempty W]
    (σ : ZMod n → Equiv.Perm V) (τ : ZMod n' → Equiv.Perm W) (hTs : ¬ HasSection τ) :
    (∃ read f, IsTranslation σ τ read f) ↔
      n ≤ n' ∧ ∀ m : ℕ, 0 < m → (∃ x, (mono σ ^ m) x = x) → ∃ y, (mono τ ^ m) y = y := by
  constructor
  · rintro ⟨read, f, hT⟩; exact prop10_necessary hn hTs hT
  · rintro ⟨hnn, H⟩; exact prop10_sufficient hnn H

end General

end Translations
