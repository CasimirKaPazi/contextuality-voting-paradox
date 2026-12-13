module

public import Mathlib
public import Loops.LoopsOfRelations

@[expose] public section

/-!
# Loops inside a system of programs

The statements of the working note *Loops inside a System* (`notes/loops/loops-in-systems.md`),
which joins the loops of *Loops of Relations* to the diagonal of *Walls and Strategy*.

A loop of contexts enters only through its monodromy `M : V → V → Prop` (by Proposition 1(a) of
*Loops of Relations*, `Loops.prop1a`, the loop has a global section exactly when `M x x` for
some `x`). A *system* is a type `A` of programs, which are also the inputs, with an application
`T : A → A → V`: `T a a'` is what program `a` returns on program `a'`.

* `Realises T M b`: on every program `a`, the row `b` returns a value that `M` allows after the
  value of `a` on itself. The row goes once around the loop on the diagonal.
* `StepClosed T M`: for every row there is a row that is one step further around the loop at
  every input.

Results, by their names here:

* `section_of_realises`, `section_iff_realised` (Theorem 1): a loop has a section exactly when
  some system realises its monodromy; the section is the value of the realising row on itself.
* `runnable_iff_stepClosed` (Theorem 2): a non-empty system closed under steps exists exactly
  when some non-empty set of values is closed under successors; `runnable_of_compatible` and
  `cycle_of_runnable` relate this to compatible models and finite covers.
* `antidiagonal_not_row`, `stepClosed_not_diagonal` (Theorem 3): without a section, no function
  that steps the diagonal is a row of any system.
* `diverges_of_realises`, `no_total_realiser` (Theorem 4): with programs that need not halt, a
  program that goes around a loop without section through itself does not halt on itself, and
  no program that always halts does so.
* `section_of_correct`, `universal_of_correct` (Theorem 5): the adversarial form, which contains
  Lemma 2 of *Walls and Strategy* (`dominant_of_correct`).
* `realises_map`: reduction along a map of values.
* `mixed_universal_iff` (Theorem 9): against opponents whose allowed answers do not depend on
  the strategist's lottery, a lottery is a universal fixed point exactly when a strategy is.
* `row_orbit` (Proposition 6, one direction): with single moves of a group acting freely, the
  rows reached from one row by stepping return to it exactly after multiples of the order of
  the holonomy.
* `invariant_circle`, `no_invariant_lottery_line`, `window_moved` (Proposition 11): the uniform
  lottery is the only one fixed by a step on a circle of m places; on the line none is, and the
  uniform lottery on a window of N places is moved at two places by 1 / N.
* `selfDiverges`, `no_universal_total`, `halting_from_liar`: the same for the partial recursive
  functions of Mathlib: the staircase loop gives a program that diverges on itself and excludes
  a computable enumeration of the total computable functions; the Liar loop gives the
  undecidability of halting.

What is not here: Kleene's recursion theorem as the case of a loop with an edge "computes the
same function" (the note states it as a reading and cites it).
-/

namespace LoopsInSystems

variable {A V : Type*}

/-- Row `b` goes once around the loop on the diagonal: its value at `a` is allowed by the
monodromy after the value of `a` on itself. -/
def Realises (T : A → A → V) (M : V → V → Prop) (b : A) : Prop :=
  ∀ a, M (T a a) (T b a)

/-- Every row has a row one step further around the loop at every input. -/
def StepClosed (T : A → A → V) (M : V → V → Prop) : Prop :=
  ∀ a, ∃ b, ∀ a', M (T a a') (T b a')

/-! ## Theorem 1: sections are what a system can realise -/

/-- **Theorem 1, first half.** The value of a realising row on itself is a fixed point of the
monodromy. -/
theorem section_of_realises {T : A → A → V} {M : V → V → Prop} {b : A}
    (h : Realises T M b) : M (T b b) (T b b) :=
  h b

/-- **Theorem 1.** The monodromy has a fixed point exactly when some system realises it. -/
theorem section_iff_realised (M : V → V → Prop) :
    (∃ x, M x x) ↔ ∃ T : Unit → Unit → V, ∃ b, Realises T M b := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun _ _ => x, (), fun _ => hx⟩
  · rintro ⟨T, b, h⟩
    exact ⟨T b b, section_of_realises h⟩

/-- Theorem 1 for systems of any type of programs. -/
theorem section_of_system {M : V → V → Prop} (T : A → A → V) (b : A)
    (h : Realises T M b) : ∃ x, M x x :=
  ⟨T b b, section_of_realises h⟩

/-- Reduction: a map of values that carries one monodromy into another carries realising
programs to realising programs. So where the image cannot be realised, neither can the loop. -/
theorem realises_map {W : Type*} {T : A → A → V} {M : V → V → Prop} {M' : W → W → Prop}
    (φ : V → W) (hφ : ∀ x y, M x y → M' (φ x) (φ y)) {b : A} (h : Realises T M b) :
    Realises (fun a a' => φ (T a a')) M' b :=
  fun a => hφ _ _ (h a)

/-! ## Theorem 2: loops that can be run -/

/-- The loop can be run: a non-empty set of values in which every value has a successor. -/
def Runnable (M : V → V → Prop) : Prop :=
  ∃ S : Set V, S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, M x y

/-- **Theorem 2.** A loop can be run exactly when some non-empty system is closed under
steps. -/
theorem runnable_iff_stepClosed (M : V → V → Prop) :
    Runnable M ↔ ∃ (S : Set V) (T : S → S → V), Nonempty S ∧ StepClosed T M := by
  constructor
  · rintro ⟨S, hne, hs⟩
    refine ⟨S, fun a _ => a.1, hne.to_subtype, ?_⟩
    intro a
    obtain ⟨y, hy, hM⟩ := hs a.1 a.2
    exact ⟨⟨y, hy⟩, fun _ => hM⟩
  · rintro ⟨S, T, ⟨a0⟩, hstep⟩
    refine ⟨Set.range (fun p : S × S => T p.1 p.2), ⟨T a0 a0, ⟨(a0, a0), rfl⟩⟩, ?_⟩
    rintro x ⟨⟨a, a'⟩, rfl⟩
    obtain ⟨b, hb⟩ := hstep a
    exact ⟨T b a', ⟨(b, a'), rfl⟩, hb a'⟩

/-- Any non-empty system closed under steps shows that the loop can be run. -/
theorem runnable_of_stepClosed {M : V → V → Prop} [Nonempty A] (T : A → A → V)
    (hstep : StepClosed T M) : Runnable M := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  refine ⟨Set.range (fun p : A × A => T p.1 p.2), ⟨T a0 a0, ⟨(a0, a0), rfl⟩⟩, ?_⟩
  rintro x ⟨⟨a, a'⟩, rfl⟩
  obtain ⟨b, hb⟩ := hstep a
  exact ⟨T b a', ⟨(b, a'), rfl⟩, hb a'⟩

/-- A section makes the loop runnable. -/
theorem runnable_of_section {M : V → V → Prop} (h : ∃ x, M x x) : Runnable M := by
  obtain ⟨x, hx⟩ := h
  exact ⟨{x}, ⟨x, rfl⟩, fun y hy => ⟨x, rfl, by rw [Set.mem_singleton_iff.mp hy]; exact hx⟩⟩

/-- The monodromy of a compatible model (Proposition 1(b) of *Loops of Relations*) can be
run. -/
theorem runnable_of_compatible (R : ℕ → V → V → Prop) {n : ℕ} {S : ℕ → Set V}
    (hS : ∀ i, S (i + n) = S i) (hne : (S 0).Nonempty)
    (hfwd : ∀ i, ∀ a ∈ S i, ∃ b ∈ S (i + 1), R (i % n) a b) :
    Runnable (fun x y => Loops.Chain R n x y) := by
  refine ⟨S 0, hne, fun x hx => ?_⟩
  -- walk `m` steps from `x`, staying inside the sets
  have walk : ∀ m, m ≤ n → ∃ y ∈ S m, Loops.Chain R m x y := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨x, hx, Loops.chain_zero R x⟩
    | succ m ih =>
      intro hm
      obtain ⟨y, hy, hc⟩ := ih (by omega)
      obtain ⟨z, hz, hr⟩ := hfwd m y hy
      rw [Nat.mod_eq_of_lt (by omega)] at hr
      exact ⟨z, hz, Loops.chain_snoc hc hr⟩
  obtain ⟨y, hy, hc⟩ := walk n le_rfl
  have h0 : S n = S 0 := by simpa using hS 0
  exact ⟨y, h0 ▸ hy, hc⟩

/-- On a finite set of values, a loop that can be run has a section on a finite cover: some
power of the monodromy has a fixed point. -/
theorem cycle_of_runnable [Finite V] {M : V → V → Prop} (h : Runnable M) :
    ∃ x, Relation.TransGen M x x := by
  obtain ⟨S, hne, hs⟩ := h
  exact Loops.cycle_of_successor M S hne hs

/-! ## Theorem 3: without a section the diagonal leaves every system -/

/-- **Theorem 3.** If the monodromy has no fixed point, a function that steps the diagonal of a
system is not one of its rows. -/
theorem antidiagonal_not_row {M : V → V → Prop} (hM : ¬ ∃ x, M x x) (T : A → A → V)
    (d : A → V) (hd : ∀ a, M (T a a) (d a)) : ¬ ∃ b, T b = d := by
  rintro ⟨b, rfl⟩
  exact hM ⟨T b b, hd b⟩

/-- **Theorem 3, as a statement about systems.** Without a section no system realises the loop,
closed under steps or not. -/
theorem stepClosed_not_diagonal {M : V → V → Prop} (hM : ¬ ∃ x, M x x) (T : A → A → V) :
    ¬ ∃ b, Realises T M b :=
  fun ⟨b, h⟩ => hM ⟨T b b, section_of_realises h⟩

/-- Cantor's theorem is the case of the Liar loop on two values. -/
theorem cantor (T : A → A → Bool) : ∃ d : A → Bool, ¬ ∃ b, T b = d :=
  ⟨fun a => !(T a a),
    antidiagonal_not_row (M := fun x y => y = !x) (by simp) T _ (fun _ => rfl)⟩

/-! ## Theorem 4: programs that need not halt -/

/-- Row `b` goes around the loop wherever the diagonal is defined: if `a` halts on itself with
`x`, then `b` halts on `a` with a value allowed after `x`. -/
def RealisesPartial (T : A → A → Part V) (M : V → V → Prop) (b : A) : Prop :=
  ∀ a, ∀ x ∈ T a a, ∃ y ∈ T b a, M x y

/-- **Theorem 4.** A program that goes around a loop without section through itself does not
halt on itself. -/
theorem diverges_of_realises {M : V → V → Prop} (hM : ¬ ∃ x, M x x) {T : A → A → Part V}
    {b : A} (h : RealisesPartial T M b) : T b b = Part.none := by
  rw [Part.eq_none_iff]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h b x hx
  rw [Part.mem_unique hy hx] at hxy
  exact hM ⟨x, hxy⟩

/-- **Theorem 4, second half.** No program that halts on itself goes around a loop without
section; in particular none that halts everywhere. -/
theorem no_total_realiser {M : V → V → Prop} (hM : ¬ ∃ x, M x x) (T : A → A → Part V)
    (b : A) (hb : (T b b).Dom) : ¬ RealisesPartial T M b := by
  intro h
  rw [diverges_of_realises hM h] at hb
  exact hb

/-- The partial form is Theorem 1 for the loop with one value added, "does not halt", which the
monodromy fixes. -/
theorem realises_lift {M : V → V → Prop} {T : A → A → Part V} {b : A} :
    RealisesPartial T M b ↔ Realises T (fun u v => ∀ x ∈ u, ∃ y ∈ v, M x y) b :=
  Iff.rfl

/-! ## Theorem 5: an edge chosen by an adversary -/

section Adversary

variable {E B C : Type*}

/-- The strategist answers every input with a value that `BR` allows after the opponents'
value at that input. -/
def Correct (BR : C → B → Prop) (S : E → B) (opp : E → C) : Prop :=
  ∀ e, BR (opp e) (S e)

/-- The opponents can answer the strategist's value by any function inside the allowed
relation `Al`. -/
def CanAnswer (Al : B → C → Prop) (S : E → B) (opp : E → C) : Prop :=
  ∀ f : B → C, (∀ b, Al b (f b)) → ∃ e, opp e = f (S e)

/-- **Theorem 5, first half.** Against opponents who can answer by `f`, a correct strategist's
value is a section of the loop with the edges `f` and `BR`. -/
theorem section_of_correct {BR : C → B → Prop} {Al : B → C → Prop} {S : E → B} {opp : E → C}
    (hS : Correct BR S opp) (hA : CanAnswer Al S opp) (f : B → C) (hf : ∀ b, Al b (f b)) :
    ∃ b, BR (f b) b := by
  obtain ⟨e, he⟩ := hA f hf
  exact ⟨S e, he ▸ hS e⟩

/-- **Theorem 5.** A correct strategist exists only where some strategy is a section for every
allowed answer (a universal fixed point). -/
theorem universal_of_correct {BR : C → B → Prop} {Al : B → C → Prop} {S : E → B} {opp : E → C}
    (hS : Correct BR S opp) (hA : CanAnswer Al S opp) :
    ∃ b, ∀ c, Al b c → BR c b := by
  classical
  by_contra hno
  push Not at hno
  -- every strategy has an allowed answer that refutes it
  choose r hr using hno
  obtain ⟨b, hb⟩ := section_of_correct hS hA r (fun b => (hr b).1)
  exact (hr b).2 hb

/-- Conversely, a universal fixed point is a correct strategist against every opponent inside
the allowed relation. -/
theorem correct_of_universal {BR : C → B → Prop} {Al : B → C → Prop} {b : B}
    (hb : ∀ c, Al b c → BR c b) (opp : E → C) (hopp : ∀ e, Al b (opp e)) :
    Correct BR (fun _ => b) opp :=
  fun e => hb _ (hopp e)

/-- Lemma 2 of *Walls and Strategy* (in the form of `Diagonal.diagonal_lemma` for a strategist
that always halts): with opponents unrestricted, a correct strategist exists only where some
strategy is a best reply to everything. -/
theorem dominant_of_correct {BR : C → B → Prop} {S : E → B} {opp : E → C}
    (hS : Correct BR S opp) (hA : ∀ f : B → C, ∃ e, opp e = f (S e)) :
    ∃ b, ∀ c, BR c b := by
  obtain ⟨b, hb⟩ := universal_of_correct (Al := fun _ _ => True) hS (fun f _ => hA f)
  exact ⟨b, fun c => hb c trivial⟩

/-- **Theorem 9 of the note.** A lottery over strategies enters only through its support `s`: it
is a best reply exactly when every strategy in its support is one. Against opponents whose
allowed answers do not depend on the lottery, a lottery is a universal fixed point exactly when
some single strategy is, so randomising does not help. -/
theorem mixed_universal_iff (BR : C → B → Prop) (Al : C → Prop) :
    (∃ s : Set B, s.Nonempty ∧ ∀ c, Al c → ∀ b ∈ s, BR c b) ↔ ∃ b, ∀ c, Al c → BR c b := by
  constructor
  · rintro ⟨s, ⟨b, hb⟩, h⟩
    exact ⟨b, fun c hc => h c hc b hb⟩
  · rintro ⟨b, h⟩
    exact ⟨{b}, ⟨b, rfl⟩, fun c hc b' hb' => by rw [Set.mem_singleton_iff.mp hb']; exact h c hc⟩

end Adversary

/-! ## Proposition 6: how many rows a loop needs -/

section Orbit

variable {G : Type*} [Group G] [MulAction G V]

/-- With the single move `h` of a group that acts freely, stepping a row `k` times gives the
same row exactly when the order of `h` divides `k`. So the rows reached from one row are as
many as the order of the holonomy. -/
theorem row_orbit [Nonempty A] (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (h : G)
    (r : A → V) (k : ℕ) : ((fun a => h ^ k • r a) = r) ↔ orderOf h ∣ k := by
  constructor
  · intro hk
    obtain ⟨a⟩ := ‹Nonempty A›
    exact orderOf_dvd_of_pow_eq_one (hfree _ _ (congrFun hk a))
  · intro hk
    funext a
    rw [orderOf_dvd_iff_pow_eq_one.mp hk, one_smul]

end Orbit

/-! ## Lotteries fixed by a step: on a circle and on the line -/

section Invariant

/-- On a circle of `m` places, a weighting that one step leaves in place gives every place the
same weight: the uniform lottery is the only lottery fixed by the step. -/
theorem invariant_circle (m : ℕ) [NeZero m] (p : ZMod m → ℝ) (h : ∀ x, p (x + 1) = p x)
    (x : ZMod m) : p x = p 0 := by
  have hn : ∀ n : ℕ, p (n : ZMod m) = p 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih]
  rw [← ZMod.natCast_zmod_val x]
  exact hn x.val

/-- On the line a weighting that one step leaves in place is constant as well. -/
theorem invariant_line (p : ℤ → ℝ) (h : ∀ x, p (x + 1) = p x) (x : ℤ) : p x = p 0 := by
  induction x using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [h, ih]
  | pred n ih =>
    have := h (-(n : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

/-- So on the line no lottery is fixed by the step: constant weights do not add up to one. -/
theorem no_invariant_lottery_line :
    ¬ ∃ p : ℤ → ℝ, HasSum p 1 ∧ ∀ x, p (x + 1) = p x := by
  rintro ⟨p, hsum, h⟩
  have hconst : p = fun _ => p 0 := funext (invariant_line p h)
  have h0 : p 0 = 0 := by
    have hs : Summable (fun _ : ℤ => p 0) := hconst ▸ hsum.summable
    exact (summable_const_iff (p 0)).1 hs
  rw [hconst, h0] at hsum
  exact one_ne_zero (hsum.unique hasSum_zero)

/-- The uniform lottery on a window of `N` consecutive places is moved by one step at two
places only, by `1 / N` at each: it is fixed up to `2 / N`. -/
theorem window_moved (N : ℕ) (x : ℤ) :
    (if 0 ≤ x - 1 ∧ x - 1 < N then (1 : ℝ) / N else 0) - (if 0 ≤ x ∧ x < N then (1 : ℝ) / N else 0)
      = if x = N then (1 : ℝ) / N else if x = 0 then -(1 : ℝ) / N else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  split_ifs <;> first | (exfalso; omega) | ring

end Invariant

/-! ## The partial recursive functions -/

section Computable

open Nat.Partrec (Code)
open Encodable Denumerable

/-- The system of the partial recursive functions: program `a` run on the code of `a'`. -/
def run (a a' : Code) : Part ℕ := Code.eval a (encode a')

/-- Every computable way `h` of going on from a value is realised by a program on the diagonal
of the partial recursive functions. -/
theorem exists_realiser (h : ℕ → ℕ) (hc : Computable h) :
    ∃ b : Code, RealisesPartial run (fun x y => y = h x) b := by
  have hf : Partrec (fun n : ℕ => (Code.eval (ofNat Code n) n).map h) :=
    (Code.eval_part.comp (Computable.ofNat Code) Computable.id).map
      (hc.comp Computable.snd).to₂
  obtain ⟨b, hb⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨b, fun a x hx => ⟨h x, ?_, rfl⟩⟩
  show h x ∈ Code.eval b (encode a)
  rw [hb]
  simp only [ofNat_encode]
  exact Part.mem_map h hx

/-- A loop without section whose monodromy is a computable function gives a program that does
not halt on itself: the program that runs its input on itself and goes one step on. With
`h = Nat.succ` this is the staircase of the Condorcet cycle. -/
theorem selfDiverges (h : ℕ → ℕ) (hc : Computable h) (hfix : ∀ n, h n ≠ n) :
    ∃ b : Code, RealisesPartial run (fun x y => y = h x) b ∧ run b b = Part.none := by
  obtain ⟨b, hb⟩ := exists_realiser h hc
  exact ⟨b, hb, diverges_of_realises (fun ⟨x, hx⟩ => hfix x hx.symm) hb⟩

/-- The staircase loop excludes a computable table of all total computable functions. -/
theorem no_universal_total :
    ¬ ∃ U : ℕ → ℕ → ℕ, Computable₂ U ∧ ∀ f : ℕ → ℕ, Computable f → ∃ b, U b = f := by
  rintro ⟨U, hU, huniv⟩
  have hd : Computable (fun n => U n n + 1) :=
    Computable.succ.comp (hU.comp Computable.id Computable.id)
  exact antidiagonal_not_row (M := fun x y => y = x + 1) (by simp) U _ (fun _ => rfl)
    (huniv _ hd)

/-- The Liar loop on the two values "halts" and "does not halt" gives the undecidability of
halting: a decision procedure would let a program go around the loop. -/
theorem halting_from_liar :
    ¬ ComputablePred (fun n : ℕ => (Code.eval (ofNat Code n) n).Dom) := by
  rintro ⟨hdec, hcomp⟩
  have hf : Partrec (fun n : ℕ =>
      cond (decide ((Code.eval (ofNat Code n) n).Dom)) (Part.none : Part ℕ) (Part.some 0)) :=
    Partrec.cond hcomp Partrec.none (Computable.const 0).partrec
  obtain ⟨b, hb⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
  refine stepClosed_not_diagonal (M := fun p q : Prop => q ↔ ¬ p) (by simp)
    (fun a a' : Code => (run a a').Dom) ⟨b, fun a => ?_⟩
  show (Code.eval b (encode a)).Dom ↔ ¬ (Code.eval a (encode a)).Dom
  rw [hb]
  simp only [ofNat_encode]
  by_cases h : (Code.eval a (encode a)).Dom <;> simp [h]

end Computable

end LoopsInSystems
