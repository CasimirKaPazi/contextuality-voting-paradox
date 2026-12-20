/-
  Paradoxes on surfaces and other shapes: *More than Loops*
  (`notes/loops/more-than-loops.md`).

  Contexts N and variables E, both finite. Every variable e lies in two contexts,
  `src e` and `tgt e`, and has values in a commutative group A. An assignment x
  gives each context the sum `total src tgt x v` of its variables, counted with
  + in `src` and with − in `tgt`. The context v asks that this is c v. A loop is
  the case in which every context has two variables; a closed oriented surface
  has its edges as variables and its faces as contexts.

  * `sum_total`: the sums of any assignment add up to zero.
  * `solvable_iff`: if the contexts are connected, all can be satisfied exactly
    when the numbers asked for add up to zero.
  * `all_but_one`: all contexts but any given one can always be satisfied.
  * `cover_iff`: if every context is taken j times, connected in any way, all can be
    satisfied exactly when j times the sum is zero.
  * `steps_close`: one-to-one steps that close around every closed path, as on a
    sphere, give a section through every value at every place.
  * `circulation`: numbers for the triples of a set come from numbers for its pairs
    exactly when they add up to zero around every four.
  * `square_total`: Section 8c. Steps of at most one place round a square of two
    voters add up to zero.
  * `bounds_total`, `bounds_total_strict`, `cover_bound`, `cover_sum`: Section 8d, bounds in
    place of sums.
  * `odd_exclusions`, `odd_exclusions_half`, `alike_two`, `alike_three`: Section 8e, bounds on
    whole-number values. `odd_exclusions_n`, `odd_exclusions_n_half`: **Proposition 18** for
    every odd number 2k + 1 of variables, whole values (not only 0 and 1) add up to at most k,
    halves to (2k + 1)/2; `even_exclusions`: for an even number the alternating values reach
    half the number of variables.
  * `nae_not_sum`, `sum_rule`: Section 8b. "Not all equal" is not a sum; for sums
    the views of n voters can be added variable by variable.
  * `rev`, `Cyc`, `rev_cycles`, `rev_adjacent`, `rev_rev`, `rev_named`,
    `rev_one_between`: **Proposition 17**, on
    `Fin m`. After the claim between the places i < j of a ranking is reversed, the cycles of
    three are exactly those of i, j and a place between them; for neighbours there is none; a
    cycle that does not use a pair is untouched by reversing it (`cyc_rev_of_not`); reversing
    the claim again repairs everything; and with two or more places between, the reversed
    claim is the only single claim whose reversal leaves no cycle; with one place between,
    these are exactly the three claims of the one cycle.
  * `totals_vanish`, `located`: Section 8a, variables in three or more contexts. What
    any assignment shows is zero on every total; with five or more alternatives a
    triple is the intersection of the sets of four that contain it.
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace MoreThanLoops

variable {N E A : Type*} [Fintype N] [DecidableEq N] [Fintype E] [AddCommGroup A]

/-- The sum that the assignment x gives the context v. -/
def total (src tgt : E → N) (x : E → A) (v : N) : A :=
  ∑ e, ((if src e = v then x e else 0) - if tgt e = v then x e else 0)

/-- Any two contexts are joined by a chain of shared variables. -/
def Connected (src tgt : E → N) : Prop :=
  ∀ u v, Relation.EqvGen (fun a b => ∃ e, src e = a ∧ tgt e = b) u v

theorem sum_total (src tgt : E → N) (x : E → A) : ∑ v, total src tgt x v = 0 := by
  simp only [total]
  rw [sum_comm]
  simp [sum_sub_distrib]

omit [Fintype N] in
theorem total_add (src tgt : E → N) (x y : E → A) (v : N) :
    total src tgt (x + y) v = total src tgt x v + total src tgt y v := by
  simp only [total, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

omit [Fintype N] in
theorem total_neg (src tgt : E → N) (x : E → A) (v : N) :
    total src tgt (-x) v = -total src tgt x v := by
  simp only [total, ← sum_neg_distrib, Pi.neg_apply]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

omit [Fintype N] in
/-- An amount a can be moved from any context to any other. -/
theorem move [DecidableEq E] {src tgt : E → N} (h : Connected src tgt) (u v : N) (a : A) :
    ∃ x : E → A, ∀ w, total src tgt x w = (if u = w then a else 0) - if v = w then a else 0 := by
  have := h u v
  induction this with
  | rel u v huv =>
    obtain ⟨e, rfl, rfl⟩ := huv
    refine ⟨Pi.single e a, fun w => ?_⟩
    rw [total, sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  | refl u => exact ⟨0, fun w => by simp [total]⟩
  | symm u v _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨-x, fun w => by rw [total_neg, hx]; abel⟩
  | trans u v t _ _ ih1 ih2 =>
    obtain ⟨x, hx⟩ := ih1
    obtain ⟨y, hy⟩ := ih2
    exact ⟨x + y, fun w => by rw [total_add, hx, hy]; abel⟩

theorem all_but_one {src tgt : E → N} (h : Connected src tgt) (c : N → A) (o : N) :
    ∃ x : E → A, (∀ v, v ≠ o → total src tgt x v = c v) ∧
      total src tgt x o = c o - ∑ v, c v := by
  classical
  choose X hX using fun v => move (A := A) h v o (c v)
  have key : ∀ (s : Finset N) w, total src tgt (∑ v ∈ s, X v) w =
      ∑ v ∈ s, ((if v = w then c v else 0) - if o = w then c v else 0) := by
    intro s w
    induction s using Finset.induction_on with
    | empty => simp [total]
    | insert a s ha ih => rw [sum_insert ha, total_add, ih, hX, sum_insert ha]
  refine ⟨∑ v, X v, fun v hv => ?_, ?_⟩
  · rw [key]; simp [Ne.symm hv]
  · rw [key]; simp [sum_sub_distrib]

theorem solvable_iff [Nonempty N] {src tgt : E → N} (h : Connected src tgt) (c : N → A) :
    (∃ x : E → A, ∀ v, total src tgt x v = c v) ↔ ∑ v, c v = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← sum_total src tgt x]
    exact sum_congr rfl fun v _ => (hx v).symm
  · intro h0
    obtain ⟨x, h1, h2⟩ := all_but_one h c (Classical.arbitrary N)
    refine ⟨x, fun v => ?_⟩
    by_cases hv : v = Classical.arbitrary N
    · rw [hv, h2, h0, sub_zero]
    · exact h1 v hv

/-- N' lies over N with j contexts over each. -/
theorem cover_iff {N' E' : Type*} [Fintype N'] [DecidableEq N'] [Nonempty N'] [Fintype E']
    {src tgt : E' → N'} (h : Connected src tgt) (p : N' → N) {j : ℕ}
    (hp : ∀ v, #{w | p w = v} = j) (c : N → A) :
    (∃ x : E' → A, ∀ w, total src tgt x w = c (p w)) ↔ j • ∑ v, c v = 0 := by
  rw [solvable_iff h, ← sum_fiberwise (g := p), smul_sum]
  have : ∀ v, ∑ w with p w = v, c (p w) = j • c v := by
    intro v
    rw [sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_const, hp]
  simp only [this]

/-- Passages g u v between places; they close if going u, v, w is going u, w. -/
theorem steps_close {P V : Type*} (g : P → P → V → V)
    (hid : ∀ u x, g u u x = x) (hg : ∀ u v w x, g v w (g u v x) = g u w x) (o : P) (x : V) :
    ∃ s : P → V, s o = x ∧ ∀ u v, g u v (s u) = s v :=
  ⟨fun u => g o u x, hid o x, fun u v => hg o u v x⟩

/-- m a b for pairs, c a b d for triples, the latter changing sign when the last two are exchanged. -/
theorem circulation {X : Type*} [Nonempty X] (c : X → X → X → A)
    (h2 : ∀ a b d, c a d b = -c a b d) :
    (∃ m : X → X → A, (∀ a b, m b a = -m a b) ∧ ∀ a b d, m a b + m b d + m d a = c a b d) ↔
      ∀ o a b d, c a b d = c o a b + c o b d + c o d a := by
  constructor
  · rintro ⟨m, hm, h⟩ o a b d
    rw [← h, ← h, ← h, ← h, hm a o, hm b o, hm d o]
    abel
  · intro h
    obtain ⟨o⟩ := ‹Nonempty X›
    exact ⟨fun a b => c o a b, fun a b => h2 o a b, fun a b d => (h o a b d).symm⟩

/-! ### Variables in three or more contexts (Section 8a) -/

/-- **Proposition 8**, the direction that needs no field: a total, that is, weights `l` on the
contexts with `∑ v, l v * M v e = 0` for every variable `e`, gives zero on the sums that any
assignment shows. So a claim on which some total is not zero cannot be satisfied. -/
theorem totals_vanish {N E R : Type*} [Fintype N] [Fintype E] [CommRing R]
    (M : N → E → R) (l : N → R) (hl : ∀ e, ∑ v, l v * M v e = 0) (x : E → R) :
    ∑ v, l v * ∑ e, M v e * x e = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hl, zero_mul, Finset.sum_const_zero]

/-- **Proposition 10**, the counting step: with five or more alternatives, every alternative outside
a triple is left out by some set of four that contains the triple. So the triple is the
intersection of the sets of four that contain it. -/
theorem located {m : ℕ} (hm : 5 ≤ m) {T : Finset (Fin m)} (hT : T.card = 3) {x : Fin m}
    (hx : x ∉ T) : ∃ y, y ∉ T ∧ y ≠ x := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ insert x T := fun y _ => by
    by_cases hy : y ∈ T
    · exact Finset.mem_insert_of_mem hy
    · rw [h y hy]; exact Finset.mem_insert_self _ _
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hx, hT] at hc
  omega

/-! ### Arrow's scenario (Section 8b) -/

/-- **Proposition 11.** "Not all equal" is not a sum: there are no two values for each of three
variables in a commutative group, and no claim `c`, such that the three values add up to `c`
exactly when they are not all the first or all the second. -/
theorem nae_not_sum (u0 u1 u2 d0 d1 d2 c : A) :
    ¬ ∀ e0 e1 e2 : Bool, (u0 + (if e0 then d0 else 0) + (u1 + (if e1 then d1 else 0)) +
      (u2 + (if e2 then d2 else 0)) = c) ↔ ¬ (e0 = e1 ∧ e1 = e2) := by
  intro h
  have h100 := (h true false false).2 (by simp)
  have h110 := (h true true false).2 (by simp)
  have h010 := (h false true false).2 (by simp)
  have h000 := (h false false false).1
  simp at h100 h110 h010 h000
  have hd1 : d1 = 0 := by
    have e : u0 + d0 + (u1 + d1) + u2 = u0 + d0 + u1 + u2 + d1 := by abel
    rw [e, h100] at h110
    simpa using h110
  rw [hd1, add_zero] at h010
  exact h000 h010

/-- **Proposition 12.** For contexts that ask for sums, the views of `n` voters can be added
variable by variable: if every voter's assignment satisfies every context, and `n` times a claim is
the claim, the sum satisfies every context. -/
theorem sum_rule {N E R ι : Type*} [Fintype E] [CommRing R] (M : N → E → R) (c : N → R)
    (s : Finset ι) (x : ι → E → R) (hx : ∀ i ∈ s, ∀ v, ∑ e, M v e * x i e = c v)
    (hc : ∀ v, (s.card : R) * c v = c v) (v : N) : ∑ e, M v e * ∑ i ∈ s, x i e = c v := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi => hx i hi v, Finset.sum_const, nsmul_eq_mul]
  exact hc v

/-! ### The degree as a total (Section 8c) -/

/-- **Proposition 13 (a).** Four steps of the result, each of at most one place on the hexagon,
that lead back to the same ranking add up to zero. So the claims of the arrangement of heights add
up to zero around every square. -/
theorem square_total {a b c d : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (h : (6 : ℤ) ∣ a + b + c + d) : a + b + c + d = 0 := by
  rw [abs_le] at ha hb hc hd
  omega

/-! ### Bounds in place of sums (Section 8d) -/

/-- **Proposition 15**, the direction that refutes. Let every context `k` ask that its sum of
the variables is at least `c k`. A combination of contexts with weights `y ≥ 0` in which every
variable cancels has a value `∑ y k * c k` of at most zero, if the claims can be met. -/
theorem bounds_total {N E : Type*} [Fintype N] [Fintype E] (M : N → E → ℝ) (c : N → ℝ)
    (x : E → ℝ) (y : N → ℝ) (hy : ∀ k, 0 ≤ y k) (hM : ∀ e, ∑ k, y k * M k e = 0)
    (hx : ∀ k, c k ≤ ∑ e, M k e * x e) : ∑ k, y k * c k ≤ 0 := by
  have h1 : ∑ k, y k * c k ≤ ∑ k, y k * ∑ e, M k e * x e :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k) (hy k)
  have h2 : ∑ k, y k * ∑ e, M k e * x e = ∑ e, (∑ k, y k * M k e) * x e := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2] at h1
  simpa [hM] using h1

/-- The same with a strict claim: if a context that asks for more than `c k₀` has positive
weight, the value is below zero. So claims "above" round a closed chain cannot be met, whatever
the heights of the steps. -/
theorem bounds_total_strict {N E : Type*} [Fintype N] [Fintype E] (M : N → E → ℝ) (c : N → ℝ)
    (x : E → ℝ) (y : N → ℝ) (hy : ∀ k, 0 ≤ y k) (hM : ∀ e, ∑ k, y k * M k e = 0)
    (hx : ∀ k, c k ≤ ∑ e, M k e * x e) (k₀ : N) (hk : 0 < y k₀) (hs : c k₀ < ∑ e, M k₀ e * x e) :
    ∑ k, y k * c k < 0 := by
  have h1 : ∑ k, y k * c k < ∑ k, y k * ∑ e, M k e * x e :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hx k) (hy k))
      ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hs hk⟩
  have h2 : ∑ k, y k * ∑ e, M k e * x e = ∑ e, (∑ k, y k * M k e) * x e := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2] at h1
  simpa [hM] using h1

/-- **Proposition 16**, the cover. Round a loop run `j` times the total of the claims is `j`
times the total: with bounds it keeps its sign, and with sums mod `k` it vanishes when `k`
divides `j`. -/
theorem cover_bound (t : ℝ) (j : ℕ) (hj : 0 < j) (ht : 0 < t) : 0 < (j : ℝ) * t :=
  mul_pos (by exact_mod_cast hj) ht

theorem cover_sum (k j : ℕ) (h : k ∣ j) (t : ZMod k) : (j : ZMod k) * t = 0 := by
  rw [(ZMod.natCast_eq_zero_iff j k).mpr h, zero_mul]

/-! ### Bounds on whole-number values (Section 8e) -/

/-- **Proposition 18.** Three exclusions in a loop: whole values add up to at most one, though
the three bounds added give only three halves. -/
theorem odd_exclusions (x y z : ℤ) (h1 : x + y ≤ 1) (h2 : y + z ≤ 1) (h3 : z + x ≤ 1) :
    x + y + z ≤ 1 := by omega

/-- The value one half at each of the three meets the bounds and adds up to three halves. -/
theorem odd_exclusions_half :
    ((1 : ℝ) / 2 + 1 / 2 ≤ 1) ∧ ((1 : ℝ) / 2 + 1 / 2 + 1 / 2 = 3 / 2) := by norm_num

/-- **Proposition 18** for every odd number 2k + 1 of variables in a loop, each excluding the
next (`finRotate`): whole values add up to at most k. Values 0 or 1 are not needed, only whole
numbers. -/
theorem odd_exclusions_n (k : ℕ) (x : Fin (2 * k + 1) → ℤ)
    (h : ∀ i, x i + x (finRotate _ i) ≤ 1) : ∑ i, x i ≤ k := by
  have e : ∑ i, (x i + x (finRotate _ i)) = 2 * ∑ i, x i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate _) x]; ring
  have : ∑ i, (x i + x (finRotate _ i)) ≤ ∑ _i : Fin (2 * k + 1), (1 : ℤ) := Finset.sum_le_sum fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  push_cast at this
  omega

/-- With values between 0 and 1 the sum can be n/2: one half everywhere meets the bounds. -/
theorem odd_exclusions_n_half (k : ℕ) :
    (∀ _i : Fin (2 * k + 1), (1 : ℝ) / 2 + 1 / 2 ≤ 1) ∧
      ∑ _i : Fin (2 * k + 1), (1 : ℝ) / 2 = (2 * k + 1) / 2 := by
  refine ⟨fun _ => by norm_num, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- For an even number 2(k + 1) there is no difference: the values 1, 0, 1, 0, … are whole,
meet the bounds with equality, and add up to k + 1, half the number of variables. -/
theorem even_exclusions (k : ℕ) :
    let x : Fin (2 * k + 2) → ℤ := fun i => if i.val % 2 = 0 then 1 else 0
    (∀ i, x i + x (finRotate _ i) = 1) ∧ ∑ i, x i = k + 1 := by
  intro x
  have hx : ∀ i, x i + x (finRotate _ i) = 1 := fun i => by
    have hr : (finRotate (2 * k + 1 + 1) i).val = if i = Fin.last _ then 0 else i.val + 1 := by
      exact coe_finRotate i
    show (if i.val % 2 = 0 then (1 : ℤ) else 0) +
      (if (finRotate (2 * k + 1 + 1) i).val % 2 = 0 then 1 else 0) = 1
    rw [hr]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff] <;> omega
  refine ⟨hx, ?_⟩
  have e : ∑ i, (x i + x (finRotate _ i)) = 2 * ∑ i, x i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate _) x]; ring
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at e
  push_cast at e
  omega

/-- **Proposition 19**, two voters treated alike. The bounds of six profiles force the value of
a split vote to be zero on each of the three pairs. -/
theorem alike_two (a b c : ℝ) (h1 : a + 1 + c ≤ 1) (h2 : -1 ≤ a - 1 + c) (h3 : b + 1 + a ≤ 1)
    (h4 : -1 ≤ b - 1 + a) (h5 : c + 1 + b ≤ 1) (h6 : -1 ≤ c - 1 + b) : a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Proposition 19**, three voters treated alike. The value `s` of two votes against one is
between zero and one third, so it is not a whole number other than zero. -/
theorem alike_three (s : ℤ) (h1 : 3 * s ≤ 1) (h2 : 1 - 2 * s ≤ 1) : s = 0 := by omega

/-! ### Proposition 17: a reversed claim in a ranking -/

section Reversal

variable {m : ℕ}

/-- The claims `A` with the claim between `u` and `v` reversed. -/
def rev (A : Fin m → Fin m → Prop) (u v : Fin m) (x y : Fin m) : Prop :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then A y x else A x y

/-- A cycle of three claims. -/
def Cyc (A : Fin m → Fin m → Prop) (x y z : Fin m) : Prop := A x y ∧ A y z ∧ A z x

/-- **Proposition 17, the step of the proof**: after the claim between the places `i < j` of a
ranking is reversed, the cycles of three are exactly those of `i`, `j` and a place between
them, in each of its three rotations. -/
theorem rev_cycles {i j : Fin m} (hij : i < j) (x y z : Fin m) :
    Cyc (rev (· < ·) i j) x y z ↔
      (x = j ∧ y = i ∧ i < z ∧ z < j) ∨ (y = j ∧ z = i ∧ i < x ∧ x < j) ∨
        (z = j ∧ x = i ∧ i < y ∧ y < j) := by
  simp only [Cyc, rev, Fin.ext_iff, Fin.lt_def] at *
  split_ifs <;> omega

/-- Places next to each other: nothing fails. -/
theorem rev_adjacent {i j : Fin m} (hij : i < j) (hn : j.val = i.val + 1) (x y z : Fin m) :
    ¬ Cyc (rev (· < ·) i j) x y z := by
  rw [rev_cycles hij]
  simp only [Fin.ext_iff, Fin.lt_def]
  omega

lemma rev_iff (A : Fin m → Fin m → Prop) (u v x y : Fin m) :
    rev A u v x y ↔ (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ A y x) ∨
      (¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ A x y) := by
  unfold rev; split_ifs with h <;> tauto

/-- A cycle that does not use the pair `u`, `v` is not touched by reversing it. -/
lemma cyc_rev_of_not {A : Fin m → Fin m → Prop} {u v x y z : Fin m}
    (hxy : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) (hyz : ¬ ((y = u ∧ z = v) ∨ (y = v ∧ z = u)))
    (hzx : ¬ ((z = u ∧ x = v) ∨ (z = v ∧ x = u))) :
    Cyc (rev A u v) x y z ↔ Cyc A x y z := by
  simp only [Cyc, rev, hxy, hyz, hzx, ↓reduceIte]

/-- Reversing the reversed claim again gives back the ranking. -/
lemma rev_rev {i j : Fin m} {u v : Fin m} (huv : (u = i ∧ v = j) ∨ (u = j ∧ v = i))
    (x y : Fin m) : rev (rev (· < ·) i j) u v x y ↔ x < y := by
  simp only [rev_iff, Fin.ext_iff, Fin.lt_def] at *
  omega

lemma no_cyc_lt (x y z : Fin m) : ¬ Cyc (· < ·) x y z := by
  simp only [Cyc, Fin.lt_def]; omega

/-- **Proposition 17, two or more places between**: the reversed claim is the only single claim
whose reversal leaves no cycle. -/
theorem rev_named {i j : Fin m} (hij : i < j) (hn : i.val + 3 ≤ j.val) (u v : Fin m) :
    (∀ x y z, ¬ Cyc (rev (rev (· < ·) i j) u v) x y z) ↔
      (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  constructor
  · intro h
    by_contra hne
    have k1 : i.val + 1 < m := by omega
    have k2 : i.val + 2 < m := by omega
    let a : Fin m := ⟨i.val + 1, k1⟩
    let b : Fin m := ⟨i.val + 2, k2⟩
    have c1 : Cyc (rev (· < ·) i j) j i a :=
      (rev_cycles hij j i a).2 (Or.inl ⟨rfl, rfl, by simp [a, Fin.lt_def], by
        simp only [a, Fin.lt_def]; omega⟩)
    have c2 : Cyc (rev (· < ·) i j) j i b :=
      (rev_cycles hij j i b).2 (Or.inl ⟨rfl, rfl, by simp [b, Fin.lt_def], by
        simp only [b, Fin.lt_def]; omega⟩)
    have ha : a.val = i.val + 1 := rfl
    have hb : b.val = i.val + 2 := rfl
    by_cases p1 : ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) ∨ ((i = u ∧ a = v) ∨ (i = v ∧ a = u)) ∨
        ((a = u ∧ j = v) ∨ (a = v ∧ j = u))
    · by_cases p2 : ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) ∨ ((i = u ∧ b = v) ∨ (i = v ∧ b = u)) ∨
          ((b = u ∧ j = v) ∨ (b = v ∧ j = u))
      · simp only [Fin.ext_iff, ha, hb] at p1 p2 hne
        omega
      · exact h j i b ((cyc_rev_of_not (fun h' => p2 (Or.inl h')) (fun h' => p2 (Or.inr (Or.inl h')))
          (fun h' => p2 (Or.inr (Or.inr h')))).2 c2)
    · exact h j i a ((cyc_rev_of_not (fun h' => p1 (Or.inl h')) (fun h' => p1 (Or.inr (Or.inl h')))
        (fun h' => p1 (Or.inr (Or.inr h')))).2 c1)
  · intro huv x y z hc
    apply no_cyc_lt x y z
    simp only [Cyc] at hc ⊢
    rw [rev_rev huv, rev_rev huv, rev_rev huv] at hc
    exact hc

/-- Claims that are those of heights have no cycle. -/
lemma no_cyc_of_heights {A : Fin m → Fin m → Prop} (h : Fin m → ℕ) (hA : ∀ x y, A x y → h x < h y)
    (x y z : Fin m) : ¬ Cyc A x y z := fun hc => by
  have h1 := hA _ _ hc.1
  have h2 := hA _ _ hc.2.1
  have h3 := hA _ _ hc.2.2
  omega

/-- **Proposition 17, one place between**: after the claim between `i` and `i + 2` is reversed, the
single claims whose reversal leaves no cycle are exactly the three of the one cycle. With `k` between
them, reversing `i`, `k` gives the ranking k, j, i, and reversing `k`, `j` the ranking j, i, k. -/
theorem rev_one_between {i k j : Fin m} (hk : k.val = i.val + 1) (hj : j.val = i.val + 2)
    (u v : Fin m) :
    (∀ x y z, ¬ Cyc (rev (rev (· < ·) i j) u v) x y z) ↔
      ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∨ ((u = i ∧ v = k) ∨ (u = k ∧ v = i)) ∨
        ((u = k ∧ v = j) ∨ (u = j ∧ v = k)) := by
  have hij : i < j := by rw [Fin.lt_def]; omega
  constructor
  · intro h
    by_contra hne
    have c : Cyc (rev (· < ·) i j) j i k :=
      (rev_cycles hij j i k).2 (Or.inl ⟨rfl, rfl, by rw [Fin.lt_def]; omega, by
        rw [Fin.lt_def]; omega⟩)
    refine h j i k ((cyc_rev_of_not ?_ ?_ ?_).2 c) <;>
      · simp only [Fin.ext_iff] at hne ⊢
        omega
  · rintro (huv | huv | huv)
    · intro x y z hc
      apply no_cyc_lt x y z
      simp only [Cyc] at hc ⊢
      rw [rev_rev huv, rev_rev huv, rev_rev huv] at hc
      exact hc
    · refine no_cyc_of_heights (fun x => if x.val = i.val then i.val + 2
        else if x.val = i.val + 1 then i.val else if x.val = i.val + 2 then i.val + 1 else x.val)
        fun x y hxy => ?_
      simp only [rev_iff, Fin.ext_iff, Fin.lt_def] at hxy huv
      split_ifs <;> omega
    · refine no_cyc_of_heights (fun x => if x.val = i.val then i.val + 1
        else if x.val = i.val + 1 then i.val + 2 else if x.val = i.val + 2 then i.val else x.val)
        fun x y hxy => ?_
      simp only [rev_iff, Fin.ext_iff, Fin.lt_def] at hxy huv
      split_ifs <;> omega

end Reversal

end MoreThanLoops
