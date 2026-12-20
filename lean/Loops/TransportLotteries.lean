/-
  The transport of a loop on lotteries: *Where the Fixed Point Goes*
  (`notes/loops/where-the-fixed-point-goes.md`, Section 3c), Proposition 13 (d) and
  Corollaries 14 and 15.

  The loop is that of `Loops.Transport`: n contexts, one-to-one steps `σ i` on the values `V`,
  here finite; `transport σ` is the motion T on assignments, `monoAt σ j` the monodromy at the
  variable j, `cut σ j x` the assignment that gives up the context j with x behind the cut.

  * `IsModel`: a lottery on pairs in every context, with one lottery at every variable (`first`);
    `Allowed`: only allowed pairs have weight.
  * `first_succ`, `first_fixed`, `model_exists_unique`: **Proposition 13 (d)**. Such a model is a
    lottery on the values that the monodromy leaves in place, carried on by the steps, and
    every such lottery is that of exactly one model. `model_transport`: T leaves it in place.
  * `law`: the law that gives up j. `law_transport`: **Corollary 14**, T carries it to the law that
    gives up j + 1; `shown_transport`, `div_transport`: what a law shows at a context, and its
    divergence from the model there, to the next. `chance_law`: it meets the context it gives
    up with the weight that the model gives to the values left in place by the monodromy;
    `chance_succ`: the same for every context. `meanLaw_transport`, `meanLaw_eq`: the mean of the
    n laws is the mean of one of them over the powers of T, and T leaves it in place.
  * `least_invariant`: for every whole there is one that T leaves in place and loses no more,
    with the same divergence in every context. So if there is a whole of least loss, there is
    such a one.
  * `mean_fixed`, `extreme_iff`, `value_iff`: **Corollary 15**. The mean over the powers of the
    jump is left in place by it; among the lotteries left in place those that cannot be mixed
    from others are the uniform ones on the sets of values that the jump takes round in a
    circle; a value is left in place exactly when the loop has a section.
-/
module

public import Mathlib
public import Loops.Transport
public import Loops.LoopMeasures

@[expose] public section

open Finset

namespace TransportLotteries

open Translations Transport LoopMeasures

/-- A lottery on a finite type. -/
def IsLot {X : Type*} [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

lemma inv_app {α : Type*} (e : Equiv.Perm α) (x : α) : e⁻¹ (e x) = x := e.symm_apply_apply x

lemma app_inv {α : Type*} (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x := e.apply_symm_apply x

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-! ### Models that show only allowed pairs: Proposition 13 (d) -/

/-- The lottery at the first variable of a context. -/
def first (P : ZMod n → V × V → ℝ) (i : ZMod n) (x : V) : ℝ := ∑ y, P i (x, y)

/-- A model: lotteries on pairs that agree at the variable two contexts share. -/
def IsModel (P : ZMod n → V × V → ℝ) : Prop :=
  (∀ i, IsLot (P i)) ∧ ∀ i y, ∑ x, P i (x, y) = first P (i + 1) y

/-- Only allowed pairs have weight. -/
def Allowed (σ : ZMod n → Equiv.Perm V) (P : ZMod n → V × V → ℝ) : Prop :=
  ∀ i x y, y ≠ σ i x → P i (x, y) = 0

section Models

variable {σ : ZMod n → Equiv.Perm V} {P : ZMod n → V × V → ℝ}

lemma pair_eq (hA : Allowed σ P) (i : ZMod n) (x y : V) :
    P i (x, y) = if y = σ i x then first P i x else 0 := by
  split_ifs with h
  · subst h
    unfold first
    rw [sum_eq_single (σ i x) (fun y _ hy => hA i x y hy) (by simp)]
  · exact hA i x y h

/-- The lottery is carried on by the steps. -/
theorem first_succ (hM : IsModel P) (hA : Allowed σ P) (i : ZMod n) (x : V) :
    first P (i + 1) (σ i x) = first P i x := by
  rw [← hM.2 i, sum_eq_single x]
  · rw [pair_eq hA]; simp
  · intro z _ hz
    exact hA i z _ fun h => hz ((σ i).injective h.symm)
  · simp

theorem first_run (hM : IsModel P) (hA : Allowed σ P) (j : ZMod n) (x : V) (r : ℕ) :
    first P (j + r) (runFrom σ j r x) = first P j x := by
  induction r with
  | zero => simp [runFrom, run]
  | succ r ih =>
    rw [runFrom_succ, ← ih, Nat.cast_succ, ← add_assoc]
    exact first_succ hM hA _ _

/-- **Proposition 13 (d)**: the monodromy leaves the lottery in place. -/
theorem first_fixed (hM : IsModel P) (hA : Allowed σ P) (j : ZMod n) (x : V) :
    first P j (monoAt σ j x) = first P j x := by
  have := first_run hM hA j x n
  rwa [ZMod.natCast_self, add_zero] at this

omit [DecidableEq V] in
lemma first_lot (hM : IsModel P) (i : ZMod n) : IsLot (first P i) := by
  refine ⟨fun x => sum_nonneg fun y _ => (hM.1 i).1 _, ?_⟩
  rw [← (hM.1 i).2, Fintype.sum_prod_type]
  rfl

/-- **Proposition 13 (d)**: T leaves the model in place. -/
theorem model_transport (hM : IsModel P) (hA : Allowed σ P) (i : ZMod n) (x y : V) :
    P (i + 1) (σ i x, σ (i + 1) y) = P i (x, y) := by
  rw [pair_eq hA, pair_eq hA, first_succ hM hA]
  simp only [(σ (i + 1)).injective.eq_iff]

/-- **Proposition 13 (d)**: every lottery that the monodromy leaves in place is the lottery of
exactly one such model. -/
theorem model_exists_unique [NeZero n] (σ : ZMod n → Equiv.Perm V) {ν : V → ℝ} (hν : IsLot ν)
    (hfix : ∀ x, ν (monoAt σ 0 x) = ν x) :
    ∃! P : ZMod n → V × V → ℝ, IsModel P ∧ Allowed σ P ∧ first P 0 = ν := by
  let μ : ZMod n → V → ℝ := fun i x => ν ((runFrom σ 0 i.val)⁻¹ x)
  have hμ : ∀ i x, μ (i + 1) (σ i x) = μ i x := fun i x => by
    have hstep : runFrom σ 0 (i.val + 1) = σ i * runFrom σ 0 i.val := by
      rw [runFrom_succ, zero_add, ZMod.natCast_zmod_val]
    have hi := ZMod.val_lt i
    by_cases h : i.val + 1 < n
    · have hv : (i + 1).val = i.val + 1 := by
        have : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
        rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt h]
      simp only [μ, hv, hstep, mul_inv_rev, Equiv.Perm.mul_apply, inv_app]
    · have hn : i.val + 1 = n := by omega
      have h0 : i + 1 = 0 := by
        have : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
        rw [this, hn, ZMod.natCast_self]
      rw [hn] at hstep
      have h1 := hfix ((runFrom σ 0 i.val)⁻¹ x)
      rw [monoAt, hstep, Equiv.Perm.mul_apply, app_inv] at h1
      simp only [μ, h0, ZMod.val_zero]
      rw [← h1]
      rfl
  have hμlot : ∀ i, IsLot (μ i) := fun i =>
    ⟨fun x => hν.1 _, by rw [← hν.2]; exact Equiv.sum_comp (runFrom σ 0 i.val)⁻¹ ν⟩
  let P : ZMod n → V × V → ℝ := fun i q => if q.2 = σ i q.1 then μ i q.1 else 0
  have hf : ∀ i, first P i = μ i := fun i => by
    funext x; simp [first, P]
  have hA : Allowed σ P := fun i x y h => by simp [P, h]
  refine ⟨P, ⟨⟨fun i => ⟨fun q => ?_, ?_⟩, fun i y => ?_⟩, hA, ?_⟩, ?_⟩
  · simp only [P]; split_ifs
    exacts [(hμlot i).1 _, le_rfl]
  · rw [Fintype.sum_prod_type]
    have : ∀ x, ∑ y, P i (x, y) = μ i x := fun x => congrFun (hf i) x
    simp only [this]
    exact (hμlot i).2
  · rw [hf, sum_eq_single ((σ i)⁻¹ y)]
    · have := hμ i ((σ i)⁻¹ y)
      rw [app_inv] at this
      simp [P, this]
    · intro x _ hx
      exact hA i x y fun h => hx (by rw [h, inv_app])
    · simp
  · rw [hf]; funext x; simp only [μ, ZMod.val_zero]; rfl
  · rintro Q ⟨hQ, hQA, hQ0⟩
    have hfirst : ∀ i, first Q i = μ i := fun i => by
      funext x
      have := first_run hQ hQA 0 ((runFrom σ 0 i.val)⁻¹ x) i.val
      rw [app_inv, zero_add, ZMod.natCast_zmod_val, hQ0] at this
      exact this
    funext i ⟨x, y⟩
    rw [pair_eq hQA, hfirst]

end Models

/-! ### The laws that give up a context: Corollary 14 -/

section Laws

variable [NeZero n] {σ : ZMod n → Equiv.Perm V} {P : ZMod n → V × V → ℝ}

/-- The law that gives up the context j. -/
noncomputable def law (σ : ZMod n → Equiv.Perm V) (P : ZMod n → V × V → ℝ) (j : ZMod n)
    (a : ZMod n → V) : ℝ := ∑ x, if cut σ j x = a then first P (j + 1) x else 0

/-- What a lottery on assignments shows in a context. -/
def shown (q : (ZMod n → V) → ℝ) (i : ZMod n) (z : V × V) : ℝ :=
  ∑ a, if a i = z.1 ∧ a (i + 1) = z.2 then q a else 0

/-- The chance that the context i is met. -/
noncomputable def chance (σ : ZMod n → Equiv.Perm V) (q : (ZMod n → V) → ℝ) (i : ZMod n) : ℝ :=
  open Classical in ∑ a, if Meets σ a i then q a else 0

lemma law_lot (hM : IsModel P) (j : ZMod n) : IsLot (law σ P j) := by
  refine ⟨fun a => sum_nonneg fun x _ => ?_, ?_⟩
  · split_ifs
    exacts [(first_lot hM _).1 x, le_rfl]
  · unfold law
    rw [sum_comm, ← (first_lot hM (j + 1)).2]
    exact sum_congr rfl fun x _ => by simp

/-- **Corollary 14**: T carries the law that gives up j to the law that gives up j + 1. -/
theorem law_transport (hM : IsModel P) (hA : Allowed σ P) (j : ZMod n) (a : ZMod n → V) :
    law σ P (j + 1) (transport σ a) = law σ P j a := by
  unfold law
  rw [← Equiv.sum_comp (σ (j + 1))]
  refine sum_congr rfl fun x _ => ?_
  rw [← transport_cut, first_succ hM hA]
  simp only [(transport σ).injective.eq_iff]

/-- What is shown at a context is carried to what is shown at the next. -/
theorem shown_transport {q q' : (ZMod n → V) → ℝ} (h : ∀ a, q' (transport σ a) = q a)
    (i : ZMod n) (x y : V) : shown q' (i + 1) (σ i x, σ (i + 1) y) = shown q i (x, y) := by
  unfold shown
  rw [← Equiv.sum_comp (transport σ)]
  refine sum_congr rfl fun a _ => ?_
  rw [h, transport_succ, transport_succ]
  simp only [(σ i).injective.eq_iff, (σ (i + 1)).injective.eq_iff]

/-- So are the divergences from the model. -/
theorem div_transport (hM : IsModel P) (hA : Allowed σ P) {q q' : (ZMod n → V) → ℝ}
    (h : ∀ a, q' (transport σ a) = q a) (i : ZMod n) :
    div (P (i + 1)) (shown q' (i + 1)) = div (P i) (shown q i) := by
  unfold div
  rw [← Equiv.sum_comp (Equiv.prodCongr (σ i) (σ (i + 1)))]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨x, y⟩ := z
  simp only [Equiv.prodCongr_apply, Prod.map_apply]
  rw [model_transport hM hA, shown_transport h]

omit [DecidableEq V] in
theorem chance_succ {q q' : (ZMod n → V) → ℝ} (h : ∀ a, q' (transport σ a) = q a) (i : ZMod n) :
    chance σ q' (i + 1) = chance σ q i := by
  classical
  unfold chance
  rw [← Equiv.sum_comp (transport σ)]
  refine sum_congr rfl fun a _ => ?_
  simp only [h, meets_transport_iff]

open Classical in
/-- **Corollary 14**: the chance to meet the context given up is the weight of the values that the
monodromy leaves in place. -/
theorem chance_law (j : ZMod n) : chance σ (law σ P j) j =
    ∑ x, if monoAt σ (j + 1) x = x then first P (j + 1) x else 0 := by
  unfold chance law
  simp only [← sum_filter]
  simp only [sum_filter]
  have e : ∀ a : ZMod n → V, (if Meets σ a j then
      ∑ x, (if cut σ j x = a then first P (j + 1) x else 0) else 0) =
      ∑ x, if cut σ j x = a then (if Meets σ a j then first P (j + 1) x else 0) else 0 := by
    intro a
    split_ifs with h
    · rfl
    · simp
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [cut_meets_iff]

/-- The mean of the n laws. -/
noncomputable def meanLaw (σ : ZMod n → Equiv.Perm V) (P : ZMod n → V × V → ℝ)
    (a : ZMod n → V) : ℝ := (∑ j, law σ P j a) / n

/-- T leaves the mean of the laws in place. -/
theorem meanLaw_transport (hM : IsModel P) (hA : Allowed σ P) (a : ZMod n → V) :
    meanLaw σ P (transport σ a) = meanLaw σ P a := by
  unfold meanLaw
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n))]
  simp only [Equiv.coe_addRight, law_transport hM hA]

lemma law_pow (hM : IsModel P) (hA : Allowed σ P) (j : ZMod n) (r : ℕ) (a : ZMod n → V) :
    law σ P (j + r) ((transport σ ^ r) a) = law σ P j a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Nat.cast_succ, ← add_assoc, law_transport hM hA, ih]

/-- The mean of the laws is the mean of one of them over the powers of T. -/
theorem meanLaw_eq (hM : IsModel P) (hA : Allowed σ P) (a : ZMod n → V) :
    meanLaw σ P a = (∑ r ∈ range n, law σ P 0 ((transport σ ^ r)⁻¹ a)) / n := by
  unfold meanLaw
  congr 1
  symm
  refine sum_bij (fun r _ => (r : ZMod n)) (fun _ _ => mem_univ _) (fun i hi j hj h => ?_)
    (fun i _ => ⟨i.val, by simpa using ZMod.val_lt i, by simp⟩) fun r _ => ?_
  · rw [mem_range] at hi hj
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · have := law_pow hM hA 0 r ((transport σ ^ r)⁻¹ a)
    rw [app_inv, zero_add] at this
    exact this.symm

/-! ### A whole that T leaves in place -/

/-- The divergence is convex in the second lottery. -/
lemma div_mean {X : Type*} [Fintype X] {e : X → ℝ} (he : ∀ a, 0 ≤ e a) {N : ℕ} (hN : 0 < N)
    {q : ℕ → X → ℝ} (hq : ∀ r < N, ∀ a, 0 < e a → 0 < q r a) :
    div e (fun a => (∑ r ∈ range N, q r a) / N) ≤ (∑ r ∈ range N, div e (q r)) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold div
  rw [sum_comm, sum_div]
  refine sum_le_sum fun a _ => ?_
  rcases (he a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hpos : ∀ r ∈ range N, 0 < q r a := fun r hr => hq r (mem_range.1 hr) a h0
  have hS : 0 < ∑ r ∈ range N, q r a := sum_pos hpos (nonempty_range_iff.2 hN.ne')
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range N)
    (w := fun _ => (N : ℝ)⁻¹) (p := fun r => q r a) (fun _ _ => by positivity)
    (by simp [hN'.ne']) hpos
  simp only [smul_eq_mul, ← mul_sum] at hJ
  beta_reduce
  rw [← mul_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have e1 : ∀ r ∈ range N, Real.log (e a / q r a) = Real.log (e a) - Real.log (q r a) :=
    fun r hr => Real.log_div h0.ne' (hpos r hr).ne'
  rw [sum_congr rfl e1, sum_sub_distrib, Real.log_div h0.ne' (by positivity), sum_const,
    card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hN'.ne', div_eq_inv_mul,
    div_eq_inv_mul]
  linarith

/-- The summed divergence of a whole from the model. -/
noncomputable def loss (P : ZMod n → V × V → ℝ) (q : (ZMod n → V) → ℝ) : ℝ :=
  ∑ i, div (P i) (shown q i)

/-- **Corollary 14, the last statement.** For every whole of finite loss there is one that T leaves
in place, that loses no more, and at which every context carries the same divergence. -/
theorem least_invariant (hM : IsModel P) (hA : Allowed σ P) {q : (ZMod n → V) → ℝ} (hq : IsLot q)
    (hfin : ∀ i z, 0 < P i z → 0 < shown q i z) :
    ∃ q', IsLot q' ∧ (∀ i z, 0 < P i z → 0 < shown q' i z) ∧ (∀ a, q' (transport σ a) = q' a) ∧
      loss P q' ≤ loss P q ∧ ∀ i j, div (P i) (shown q' i) = div (P j) (shown q' j) := by
  let T := transport σ
  let N := orderOf T
  have hN : 0 < N := orderOf_pos T
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let Q : ℕ → (ZMod n → V) → ℝ := fun r a => q ((T ^ r)⁻¹ a)
  have hQ : ∀ r a, Q (r + 1) (T a) = Q r a := fun r a => by
    simp only [Q]
    rw [pow_succ', mul_inv_rev, Equiv.Perm.mul_apply, inv_app]
  have hQ0 : Q 0 = q := by funext a; simp only [Q, pow_zero, inv_one]; rfl
  -- every power of T keeps the loss finite and the same
  have hQfin : ∀ r, ∀ i z, 0 < P i z → 0 < shown (Q r) i z := fun r => by
    induction r with
    | zero => rw [hQ0]; exact hfin
    | succ r ih =>
      intro i z hz
      obtain ⟨x, y⟩ := z
      have h1 := shown_transport (hQ r) (i - 1) ((σ (i - 1))⁻¹ x) ((σ (i - 1 + 1))⁻¹ y)
      have h2 := model_transport hM hA (i - 1) ((σ (i - 1))⁻¹ x) ((σ (i - 1 + 1))⁻¹ y)
      rw [app_inv, app_inv, sub_add_cancel] at h1 h2
      rw [h1]
      exact ih _ _ (by rw [← h2]; exact hz)
  have hQloss : ∀ r, loss P (Q r) = loss P q := fun r => by
    induction r with
    | zero => rw [hQ0]
    | succ r ih =>
      rw [← ih]
      unfold loss
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n))]
      exact sum_congr rfl fun i _ => div_transport hM hA (hQ r) i
  let q' : (ZMod n → V) → ℝ := fun a => (∑ r ∈ range N, Q r a) / N
  have hshown : ∀ i z, shown q' i z = (∑ r ∈ range N, shown (Q r) i z) / N := fun i z => by
    unfold shown
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [q']
  have hinv : ∀ a, q' (T a) = q' a := fun a => by
    simp only [q']
    congr 1
    have h1 := sum_range_succ (fun r => Q r (T a)) N
    have h2 := sum_range_succ' (fun r => Q r (T a)) N
    have h3 : Q N (T a) = Q 0 (T a) := by
      simp [Q, N, pow_orderOf_eq_one]
    simp only [hQ] at h2
    linarith
  refine ⟨q', ⟨fun a => div_nonneg (sum_nonneg fun r _ => hq.1 _) hN'.le, ?_⟩, fun i z hz => ?_,
    hinv, ?_, ?_⟩
  · simp only [q']
    rw [← sum_div, sum_comm]
    have : ∀ r ∈ range N, ∑ a, Q r a = 1 := fun r _ => by
      rw [← hq.2]; exact Equiv.sum_comp (T ^ r)⁻¹ q
    rw [sum_congr rfl this]
    simp [hN'.ne']
  · rw [hshown]
    exact div_pos (sum_pos (fun r _ => hQfin r i z hz) (nonempty_range_iff.2 hN.ne')) hN'
  · have h1 : ∀ i, div (P i) (shown q' i) ≤ (∑ r ∈ range N, div (P i) (shown (Q r) i)) / N :=
      fun i => by
        rw [show shown q' i = fun z => (∑ r ∈ range N, shown (Q r) i z) / N from
          funext (hshown i)]
        exact div_mean (hM.1 i).1 hN fun r _ z hz => hQfin r i z hz
    calc loss P q' ≤ ∑ i, (∑ r ∈ range N, div (P i) (shown (Q r) i)) / N :=
          sum_le_sum fun i _ => h1 i
      _ = (∑ r ∈ range N, loss P (Q r)) / N := by
          rw [← sum_div, sum_comm]; rfl
      _ = loss P q := by
          rw [sum_congr rfl fun r _ => hQloss r]; simp [hN'.ne']
  · have step : ∀ i, div (P (i + 1)) (shown q' (i + 1)) = div (P i) (shown q' i) :=
      fun i => div_transport hM hA hinv i
    have all : ∀ r : ℕ, div (P r) (shown q' r) = div (P 0) (shown q' 0) := fun r => by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.cast_succ, step, ih]
    intro i j
    have hi := all i.val
    have hj := all j.val
    rw [ZMod.natCast_zmod_val] at hi hj
    rw [hi, hj]

end Laws

/-! ### The jump on lotteries: Corollary 15 -/

section Jump

omit [Fintype V] [DecidableEq V] in
/-- The mean over the powers of the jump is left in place. -/
theorem mean_fixed (h : Equiv.Perm V) (ν : V → ℝ) (x : V) :
    (∑ r ∈ range (orderOf h), ν ((h ^ r) (h x))) / orderOf h =
      (∑ r ∈ range (orderOf h), ν ((h ^ r) x)) / orderOf h := by
  congr 1
  have h1 := sum_range_succ (fun r => ν ((h ^ r) x)) (orderOf h)
  have h2 := sum_range_succ' (fun r => ν ((h ^ r) x)) (orderOf h)
  have h3 : ∀ r, (h ^ (r + 1)) x = (h ^ r) (h x) := fun r => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  simp only [h3, pow_orderOf_eq_one, pow_zero] at h1 h2
  linarith

open Classical in
/-- The uniform lottery on the circle of `x`. -/
noncomputable def circle (h : Equiv.Perm V) (x y : V) : ℝ :=
  if h.SameCycle x y then 1 / ((univ.filter fun z => h.SameCycle x z).card : ℝ) else 0

lemma circle_card_pos (h : Equiv.Perm V) (x : V) :
    open Classical in (0 : ℝ) < (univ.filter fun z => h.SameCycle x z).card := by
  classical
  exact_mod_cast card_pos.2 ⟨x, by simp [Equiv.Perm.SameCycle.refl]⟩

lemma circle_lot (h : Equiv.Perm V) (x : V) : IsLot (circle h x) := by
  classical
  have hp := circle_card_pos h x
  refine ⟨fun y => ?_, ?_⟩
  · unfold circle; split_ifs
    · positivity
    · exact le_rfl
  · unfold circle
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    field_simp

lemma circle_fixed (h : Equiv.Perm V) (x y : V) : circle h x (h y) = circle h x y := by
  unfold circle
  simp only [Equiv.Perm.sameCycle_apply_right]

omit [DecidableEq V] in
/-- A lottery that the jump leaves in place is constant on every circle. -/
lemma const_on_circle {h : Equiv.Perm V} {ν : V → ℝ} (hν : ∀ x, ν (h x) = ν x) {x y : V}
    (hxy : h.SameCycle x y) : ν y = ν x := by
  obtain ⟨i, -, rfl⟩ := hxy.exists_pow_eq'
  clear hxy
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hν, ih]

/-- A lottery left in place with no weight outside the circle of `x` is the uniform one there. -/
lemma eq_circle {h : Equiv.Perm V} {ν : V → ℝ} (hl : IsLot ν) (hν : ∀ x, ν (h x) = ν x) {x : V}
    (h0 : ∀ y, ¬ h.SameCycle x y → ν y = 0) : ν = circle h x := by
  classical
  have hp := circle_card_pos h x
  have h1 : (univ.filter fun z => h.SameCycle x z).card * ν x = 1 := by
    rw [← hl.2, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · exact (const_on_circle hν hy).symm
    · exact (h0 y hy).symm
  funext y
  unfold circle
  split_ifs with hy
  · rw [const_on_circle hν hy, eq_div_iff hp.ne']; linarith
  · exact h0 y hy

/-- **Corollary 15**: of the lotteries that the jump leaves in place, those that cannot be mixed
from others are the uniform ones on its circles. -/
theorem extreme_iff {h : Equiv.Perm V} {ν : V → ℝ} (hl : IsLot ν) (hν : ∀ x, ν (h x) = ν x) :
    (∀ a b : V → ℝ, IsLot a → IsLot b → (∀ x, a (h x) = a x) → (∀ x, b (h x) = b x) →
      ∀ t : ℝ, 0 < t → t < 1 → (∀ x, ν x = t * a x + (1 - t) * b x) → a = ν ∧ b = ν) ↔
      ∃ x, ν = circle h x := by
  classical
  constructor
  · intro hext
    obtain ⟨x, hx⟩ : ∃ x, 0 < ν x := by
      by_contra hn
      push Not at hn
      have : ∑ x, ν x ≤ 0 := sum_nonpos fun x _ => hn x
      rw [hl.2] at this
      linarith
    refine ⟨x, ?_⟩
    by_contra hne
    have hp := circle_card_pos h x
    set m : ℝ := ((univ.filter fun z => h.SameCycle x z).card : ℝ) with hm
    have hsum : ∑ y, (if h.SameCycle x y then ν y else 0) = m * ν x := by
      rw [← sum_filter, sum_congr rfl fun y hy => const_on_circle hν (mem_filter.1 hy).2,
        sum_const, nsmul_eq_mul]
    have hrest : ∑ y, (if h.SameCycle x y then 0 else ν y) = 1 - m * ν x := by
      rw [← hsum, ← hl.2, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by split_ifs <;> simp
    have hnn : ∀ y, 0 ≤ (if h.SameCycle x y then 0 else ν y) := fun y => by
      split_ifs
      exacts [le_rfl, hl.1 y]
    have ht1 : m * ν x < 1 := by
      refine lt_of_le_of_ne ?_ fun he => hne (eq_circle hl hν fun y hy => ?_)
      · have := sum_nonneg fun y (_ : y ∈ univ) => hnn y
        linarith
      · rw [he, sub_self] at hrest
        have := (sum_eq_zero_iff_of_nonneg fun y _ => hnn y).1 hrest y (mem_univ y)
        simpa [hy] using this
    have ht0 : 0 < m * ν x := mul_pos hp hx
    have h1t : 0 < 1 - m * ν x := by linarith
    have := (hext (circle h x) (fun y => (if h.SameCycle x y then 0 else ν y) / (1 - m * ν x))
      (circle_lot h x) ⟨fun y => div_nonneg (hnn y) h1t.le, by
        rw [← sum_div, hrest, div_self h1t.ne']⟩ (circle_fixed h x)
      (fun y => by simp only [Equiv.Perm.sameCycle_apply_right, hν]) (m * ν x) ht0 ht1
      fun y => by
        unfold circle
        rw [← hm]
        split_ifs with hy
        · rw [const_on_circle hν hy]; field_simp; ring
        · field_simp; ring).1
    exact hne this.symm
  · rintro ⟨x, rfl⟩ a b ha hb ha' hb' t ht0 ht1 hmix
    have out : ∀ y, ¬ h.SameCycle x y → a y = 0 ∧ b y = 0 := fun y hy => by
      have h1 := hmix y
      rw [circle, ite_eq_right hy] at h1
      have h2 := mul_nonneg ht0.le (ha.1 y)
      have h3 := mul_nonneg (sub_pos.2 ht1).le (hb.1 y)
      exact ⟨(mul_eq_zero.1 (by linarith : t * a y = 0)).resolve_left ht0.ne',
        (mul_eq_zero.1 (by linarith : (1 - t) * b y = 0)).resolve_left (sub_pos.2 ht1).ne'⟩
    exact ⟨eq_circle ha ha' fun y hy => (out y hy).1, eq_circle hb hb' fun y hy => (out y hy).2⟩

omit [Fintype V] [DecidableEq V] in
/-- **Corollary 15**: a value is left in place by the jump exactly when the loop has a section. -/
theorem value_iff [NeZero n] (σ : ZMod n → Equiv.Perm V) :
    (∃ x, monoAt σ 0 x = x) ↔ ∃ a : ZMod n → V, ∀ i, Meets σ a i := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨cut σ (-1) x, fun i => ?_⟩
    by_cases hi : i = -1
    · subst hi
      rw [cut_meets_iff, neg_add_cancel]; exact hx
    · exact cut_meets σ _ x i hi
  · rintro ⟨a, ha⟩
    refine ⟨a 0, ?_⟩
    have h1 := (transport_fixed_iff σ a).2 ha
    have h2 := transport_pow_n σ a 0
    rw [← h2]
    have h3 : ∀ r : ℕ, (transport σ ^ r) a = a := fun r => by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, Equiv.Perm.mul_apply, h1, ih]
    rw [h3]

end Jump

end TransportLotteries
