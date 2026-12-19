/-
  The transport of a loop: *Where the Fixed Point Goes*
  (`notes/loops/where-the-fixed-point-goes.md`, Section 3c, Proposition 13 and Corollary 14).

  Setting: that of the section `General` of `Loops.Translations`. A loop of `n` contexts with
  one-to-one steps `σ i` (permutations of the values `V`, indexed by `ZMod n`); context `i` has
  the variables `i` and `i + 1`, and an assignment `a : ZMod n → V` meets it when
  `a (i + 1) = σ i (a i)` (`Meets`).

  * `transport σ`, `transport_succ`: the transport T, a permutation of the assignments, with
    `(T a) (i + 1) = σ i (a i)`.
  * `meets_transport_iff`: **Proposition 13 (a)**. `T a` meets context `i + 1` exactly when `a`
    meets context `i`; `missed_transport`: the contexts that `T a` misses are those that `a`
    misses, moved on by one.
  * `transport_fixed_iff`: **Proposition 13 (b)**. `T a = a` exactly when `a` is a section.
  * `monoAt σ j`: the monodromy at variable `j`, the `n` steps from `j` round to `j`.
    `monoAt_natCast`: at variable `i` it is the conjugate `run i * mono σ * (run i)⁻¹` of the
    monodromy `mono σ` at variable 0, where `run i` is the run of the first `i` steps.
    `monoAt_succ`: `monoAt (j + 1) ∘ σ j = σ j ∘ monoAt j`.
  * `transport_pow_apply`: T done `r` times carries the value at `j` along the `r` steps from
    `j`. `transport_pow_n`: **Proposition 13 (c)**, T done `n` times is at every variable `j`
    the monodromy at `j`. `transport_pow_eq_one_iff`, `orderOf_transport`: for at least two
    values, `T ^ r = 1` exactly when `n` divides `r` and the monodromy to the power `r / n` is
    the identity, so the order of T is `n` times the order of the monodromy.
  * `cut j x`: the assignment that puts `x` behind the cut of context `j` (at variable `j + 1`)
    and follows the steps round to variable `j`. `cut_meets`: it meets every context but `j`;
    `cut_meets_iff`: it meets `j` exactly when `x` is fixed by the monodromy at `j + 1`;
    `meets_all_but_eq_cut`: it is the only such assignment with value `x` at `j + 1`.
    `transport_cut`: **Corollary 14, the deciding step**. T carries `cut j x` to
    `cut (j + 1) (σ (j + 1) x)`.

  Differences from the note. In (c) the number k of the note is the order of the monodromy
  (the number of turns after which every value has come back), not the least number of turns
  after which some value has come back (the sense of "closes" in `Loops.Translations`). The
  order statement needs at least two values (with one value T is the identity) and `n ≥ 1`; with
  infinitely many values both orders may be 0, and `orderOf_transport` still holds.

  Not here: Proposition 13 (d) and the statements of Corollary 14 about lotteries (models,
  the laws that give up a context, their divergences and the mean over the powers of T). They
  are push-forwards along the maps above: the law that gives up j is the image of the lottery
  of the value behind the cut under `cut j`, and by `transport_cut` its image under T is the
  law that gives up j + 1 after the value has been carried by `σ (j + 1)`; the chance of
  meeting context j is the weight of the set fixed by `monoAt σ (j + 1)` (`cut_meets_iff`),
  and `monoAt_succ` carries that set onto the one fixed by the next monodromy. Corollary 15 is
  not here.
-/
module

public import Mathlib
public import Loops.Translations

@[expose] public section

namespace Transport

open Translations

variable {V : Type*} {n : ℕ}

/-- The assignment `a` meets context `i`. -/
def Meets (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (i : ZMod n) : Prop :=
  a (i + 1) = σ i (a i)

/-- **The transport**: every value is pushed one step on, `(T a) (i + 1) = σ i (a i)`. -/
def transport (σ : ZMod n → Equiv.Perm V) : Equiv.Perm (ZMod n → V) where
  toFun a i := σ (i - 1) (a (i - 1))
  invFun b i := (σ i)⁻¹ (b (i + 1))
  left_inv a := by funext i; simp
  right_inv b := by funext i; simp

@[simp] lemma transport_succ (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (i : ZMod n) :
    transport σ a (i + 1) = σ i (a i) := by
  simp [transport]

lemma transport_apply (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (i : ZMod n) :
    transport σ a i = σ (i - 1) (a (i - 1)) := rfl

/-- **Proposition 13 (a).** `T a` meets context `i + 1` exactly when `a` meets context `i`. -/
theorem meets_transport_iff (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (i : ZMod n) :
    Meets σ (transport σ a) (i + 1) ↔ Meets σ a i := by
  unfold Meets
  rw [transport_succ, transport_succ]
  exact (σ (i + 1)).injective.eq_iff

/-- The contexts missed by `T a` are those missed by `a`, moved on by one. So T carries the
assignments that miss only context `i` onto those that miss only context `i + 1`. -/
theorem missed_transport (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (i : ZMod n) :
    ¬ Meets σ (transport σ a) i ↔ ¬ Meets σ a (i - 1) := by
  rw [← meets_transport_iff σ a (i - 1), sub_add_cancel]

/-- **Proposition 13 (b).** The assignments that T leaves in place are the sections. -/
theorem transport_fixed_iff (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) :
    transport σ a = a ↔ ∀ i, Meets σ a i := by
  constructor
  · intro h i
    unfold Meets
    conv_lhs => rw [← h]
    exact transport_succ σ a i
  · intro h
    funext i
    have := h (i - 1)
    unfold Meets at this
    rw [sub_add_cancel] at this
    rw [transport_apply, this]

/-- The run of `r` steps from variable `j`. -/
def runFrom (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (r : ℕ) : Equiv.Perm V :=
  run (fun k => σ (j + k)) r

/-- The monodromy at variable `j`: the `n` steps from `j` round to `j`. -/
def monoAt (σ : ZMod n → Equiv.Perm V) (j : ZMod n) : Equiv.Perm V := runFrom σ j n

lemma runFrom_succ (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (r : ℕ) :
    runFrom σ j (r + 1) = σ (j + r) * runFrom σ j r := rfl

/-- The first step taken off at the start. -/
lemma runFrom_succ' (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (r : ℕ) :
    runFrom σ j (r + 1) = runFrom σ (j + 1) r * σ j := by
  induction r with
  | zero => simp [runFrom, run]
  | succ r ih =>
    rw [runFrom_succ, ih, runFrom_succ, ← mul_assoc]
    congr 3
    push_cast; ring

/-- **Proposition 13 (c), the step.** T done `r` times carries the value at `j` along the `r`
steps from `j`. -/
theorem transport_pow_apply (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (j : ZMod n) (r : ℕ) :
    (transport σ ^ r) a (j + r) = runFrom σ j r (a j) := by
  induction r with
  | zero => simp [runFrom, run]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, show j + ((r + 1 : ℕ) : ZMod n) = (j + r) + 1 by
      push_cast; ring, transport_succ, ih, runFrom_succ]
    rfl

/-- **Proposition 13 (c).** T done `n` times is, at every variable `j`, the monodromy at `j`. -/
theorem transport_pow_n (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (j : ZMod n) :
    (transport σ ^ n) a j = monoAt σ j (a j) := by
  have := transport_pow_apply σ a j n
  rwa [ZMod.natCast_self, add_zero] at this

/-- The runs from variable 0 are the runs of `Translations`. -/
lemma runFrom_zero (σ : ZMod n → Equiv.Perm V) (r : ℕ) : runFrom σ 0 r = run (stepsN σ) r := by
  unfold runFrom stepsN
  congr 1
  funext k; simp

/-- The run from variable `i` composed after the first `i` steps is the first `i + r` steps. -/
lemma runFrom_comp (σ : ZMod n → Equiv.Perm V) (i r : ℕ) :
    runFrom σ (i : ZMod n) r * run (stepsN σ) i = run (stepsN σ) (i + r) := by
  induction r with
  | zero => simp [runFrom, run]
  | succ r ih =>
    rw [runFrom_succ, mul_assoc, ih, ← add_assoc]
    show _ = stepsN σ (i + r) * _
    simp [stepsN]

/-- The monodromy at variable `i` is the monodromy at variable 0 conjugated by the run of the
first `i` steps. -/
theorem monoAt_natCast (σ : ZMod n → Equiv.Perm V) (i : ℕ) :
    monoAt σ (i : ZMod n) = run (stepsN σ) i * mono σ * (run (stepsN σ) i)⁻¹ := by
  have h := runFrom_comp σ i n
  rw [add_comm, run_add (stepsN_periodic σ)] at h
  rw [monoAt, mono, ← h]
  simp

theorem monoAt_zero (σ : ZMod n → Equiv.Perm V) : monoAt σ 0 = mono σ := by
  rw [monoAt, runFrom_zero, mono]

/-- The monodromies at neighbouring variables are carried onto each other by the step. -/
theorem monoAt_succ (σ : ZMod n → Equiv.Perm V) (j : ZMod n) :
    monoAt σ (j + 1) * σ j = σ j * monoAt σ j := by
  rw [monoAt, monoAt, ← runFrom_succ', runFrom_succ, ZMod.natCast_self, add_zero]

/-- Every variable is `i` for a natural number `i`, so all monodromies are conjugates of
`mono σ`. -/
theorem monoAt_eq_conj [NeZero n] (σ : ZMod n → Equiv.Perm V) (j : ZMod n) :
    monoAt σ j = run (stepsN σ) j.val * mono σ * (run (stepsN σ) j.val)⁻¹ := by
  rw [← monoAt_natCast, ZMod.natCast_zmod_val]

lemma monoAt_pow_eq_one_iff [NeZero n] (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (m : ℕ) :
    monoAt σ j ^ m = 1 ↔ mono σ ^ m = 1 := by
  rw [monoAt_eq_conj, ← MulAut.conj_apply, ← map_pow, MulEquiv.map_eq_one_iff]

lemma transport_pow_mul_apply (σ : ZMod n → Equiv.Perm V) (a : ZMod n → V) (j : ZMod n)
    (m : ℕ) : (transport σ ^ (n * m)) a j = (monoAt σ j ^ m) (a j) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ih, transport_pow_n, pow_succ,
      Equiv.Perm.mul_apply]

/-- **Proposition 13 (c), the order.** For at least two values, T done `r` times is the
identity exactly when `n` divides `r` and the monodromy to the power `r / n` is the identity. -/
theorem transport_pow_eq_one_iff [NeZero n] [Nontrivial V] (σ : ZMod n → Equiv.Perm V) (r : ℕ) :
    transport σ ^ r = 1 ↔ n ∣ r ∧ mono σ ^ (r / n) = 1 := by
  constructor
  · intro h
    have hdiv : n ∣ r := by
      by_contra hnd
      have hne : ((r : ℕ) : ZMod n) ≠ 0 := by
        rwa [Ne, ZMod.natCast_eq_zero_iff]
      obtain ⟨u, w, huw⟩ := exists_pair_ne V
      -- the assignment with value `w` at `r` and `u` elsewhere, and the constant `u`, would
      -- both have at `r` the value that the run of `r` steps gives `u`
      have h1 := transport_pow_apply σ (fun i => if i = (r : ZMod n) then w else u) 0 r
      have h2 := transport_pow_apply σ (fun _ => u) 0 r
      rw [h, zero_add] at h1 h2
      simp only [Equiv.Perm.one_apply, ite_true, Ne.symm hne, ite_false] at h1 h2
      exact huw (h2.trans h1.symm)
    refine ⟨hdiv, ?_⟩
    obtain ⟨m, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_neZero n)]
    rw [← monoAt_pow_eq_one_iff σ 0]
    ext x
    have := transport_pow_mul_apply σ (fun _ => x) 0 m
    rw [h] at this
    simpa using this.symm
  · rintro ⟨⟨m, rfl⟩, hm⟩
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_neZero n)] at hm
    ext a j
    rw [transport_pow_mul_apply, (monoAt_pow_eq_one_iff σ j m).mpr hm]
    rfl

/-- The order of T is `n` times the order of the monodromy (for at least two values). -/
theorem orderOf_transport [NeZero n] [Nontrivial V] (σ : ZMod n → Equiv.Perm V) :
    orderOf (transport σ) = n * orderOf (mono σ) := by
  have hn := Nat.pos_of_neZero n
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [transport_pow_eq_one_iff]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [Nat.mul_div_cancel_left _ hn]
    exact pow_orderOf_eq_one _
  · have h := (transport_pow_eq_one_iff σ _).mp (pow_orderOf_eq_one (transport σ))
    obtain ⟨⟨m, hm⟩, h2⟩ := h
    rw [hm, Nat.mul_div_cancel_left _ hn] at h2
    rw [hm]
    exact Nat.mul_dvd_mul_left n (orderOf_dvd_of_pow_eq_one h2)

/-! ### The cut, and Corollary 14 -/

/-- The assignment that puts `x` behind the cut of context `j`, at variable `j + 1`, and
follows the steps round to variable `j`. -/
def cut [NeZero n] (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (x : V) : ZMod n → V :=
  fun i => runFrom σ (j + 1) (i - (j + 1)).val x

lemma cut_apply [NeZero n] (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (x : V) {k : ℕ}
    (hk : k < n) : cut σ j x (j + 1 + k) = runFrom σ (j + 1) k x := by
  simp [cut, ZMod.val_natCast, Nat.mod_eq_of_lt hk]

/-- Every variable is `j + 1 + k` for some `k < n`. -/
lemma exists_offset [NeZero n] (c i : ZMod n) : ∃ k < n, i = c + k :=
  ⟨(i - c).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩

lemma natCast_succ_ne [NeZero n] {k : ℕ} (hk : k + 1 < n) : ((k + 1 : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk

/-- The cut assignment meets every context but `j`. -/
theorem cut_meets [NeZero n] (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (x : V) (i : ZMod n)
    (hi : i ≠ j) : Meets σ (cut σ j x) i := by
  obtain ⟨k, hk, rfl⟩ := exists_offset (j + 1) i
  have hk1 : k + 1 < n := by
    by_contra h
    have : k + 1 = n := by omega
    apply hi
    have h' : ((k + 1 : ℕ) : ZMod n) = 0 := by rw [this, ZMod.natCast_self]
    push_cast at h'
    linear_combination h'
  unfold Meets
  rw [show j + 1 + (k : ZMod n) + 1 = j + 1 + ((k + 1 : ℕ) : ZMod n) by push_cast; ring,
    cut_apply σ j x hk1, cut_apply σ j x hk, runFrom_succ]
  rfl

/-- The cut assignment meets context `j` exactly when `x` is fixed by the monodromy at the
variable `j + 1` behind the cut. -/
theorem cut_meets_iff [NeZero n] (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (x : V) :
    Meets σ (cut σ j x) j ↔ monoAt σ (j + 1) x = x := by
  have hn := Nat.pos_of_neZero n
  have h0 := cut_apply σ j x hn
  have h1 := cut_apply σ j x (Nat.sub_lt hn one_pos)
  rw [show j + 1 + ((n - 1 : ℕ) : ZMod n) = j by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring] at h1
  have h2 := cut_apply σ j x (k := 0) hn
  simp only [Nat.cast_zero, add_zero] at h2
  have e : runFrom σ (j + 1) n = runFrom σ (j + 1) (n - 1 + 1) := congrArg _ (by omega)
  unfold Meets
  rw [h1, h2, monoAt, e, runFrom_succ]
  simp only [Equiv.Perm.mul_apply]
  rw [show j + 1 + (((n - 1 : ℕ)) : ZMod n) = j by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring]
  simp only [runFrom, run, Equiv.Perm.one_apply]
  exact eq_comm

/-- An assignment that meets every context but `c` is determined by its value at `c + 1`:
it is the cut assignment of `c` with that value. -/
theorem meets_all_but_eq_cut [NeZero n] (σ : ZMod n → Equiv.Perm V) (c : ZMod n)
    (a : ZMod n → V) (ha : ∀ i, i ≠ c → Meets σ a i) : a = cut σ c (a (c + 1)) := by
  have key : ∀ k, k < n → a (c + 1 + k) = runFrom σ (c + 1) k (a (c + 1)) := by
    intro k
    induction k with
    | zero => intro _; simp [runFrom, run]
    | succ k ih =>
      intro hk
      have hne : c + 1 + (k : ZMod n) ≠ c := by
        intro h
        apply natCast_succ_ne hk
        push_cast
        linear_combination h
      have := ha _ hne
      unfold Meets at this
      rw [show c + 1 + ((k + 1 : ℕ) : ZMod n) = c + 1 + (k : ZMod n) + 1 by push_cast; ring,
        this, ih (by omega), runFrom_succ]
      rfl
  funext i
  obtain ⟨k, hk, rfl⟩ := exists_offset (c + 1) i
  rw [key k hk, cut_apply σ c _ hk]

/-- **Corollary 14, the deciding step.** T carries the assignment that puts `x` behind the cut
of context `j` to the one that puts `σ (j + 1) x` behind the cut of context `j + 1`. -/
theorem transport_cut [NeZero n] (σ : ZMod n → Equiv.Perm V) (j : ZMod n) (x : V) :
    transport σ (cut σ j x) = cut σ (j + 1) (σ (j + 1) x) := by
  have h := meets_all_but_eq_cut σ (j + 1) (transport σ (cut σ j x)) (fun i hi => by
    have := (meets_transport_iff σ (cut σ j x) (i - 1))
    rw [sub_add_cancel] at this
    exact this.mpr (cut_meets σ j x _ (fun h => hi (by rw [← h]; ring))))
  rw [h, transport_succ]
  congr 1
  have := cut_apply σ j x (k := 0) (Nat.pos_of_neZero n)
  simpa [runFrom, run] using this

end Transport
