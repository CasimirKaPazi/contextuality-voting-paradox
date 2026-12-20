/-
  The loss on a loop as a price: *Numbers on Loops*
  (`notes/loops/numbers-on-loops.md`, Section 2) and *How Cycles
  Compose* (`notes/loops/how-cycles-compose.md`, Section 4a).

  * `path_sum`, `trace_sections`: the product of the tables of a loop, taken
    around it, has as its trace the sum over all assignments of the products
    of the entries. `trace_count`: for tables of zeros and ones this is the
    number of sections.
  * `weighted_loss_ge`: contexts asked with chances w, and shares q that add up
    to at most c: the mean of log (1/q) is at least the entropy of w less
    log c. With c = n − 1 this is the loss of a loop without section.
  * `chain`: the divergence of a product of two lotteries from any joint
    lottery is the divergence on the first part plus the mean divergence of
    the second from the conditional lotteries.
    `loss_add`: so a joint whole of two independent models loses at least the
    sum of what the two lose, for any finite families of contexts and any
    weights.
  * `fence`: if every ranking in an electorate puts b j over a i for i ≠ j, the
    shares of voters with a i over b i add up to at most 1.

  Not here: the wholes that reach the bounds, the quadratic loss and the
  behaviour under renaming (by hand, and computed in
  `scripts/contextuality/loop_prices.py`).
-/
module

public import Mathlib
public import Loops.LoopMeasures

@[expose] public section

open Finset

namespace LossAsPrice

/-! ### Sections as a trace -/

section Trace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The product of the first n tables. -/
def around (R : ℕ → Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | n + 1 => around R n * R n

theorem path_sum (R : ℕ → Matrix V V ℝ) (n : ℕ) (g : V → V → ℝ) :
    ∑ x, ∑ y, around R n x y * g x y =
      ∑ s : Fin (n + 1) → V, (∏ i : Fin n, R i (s i.castSucc) (s i.succ)) *
        g (s 0) (s (Fin.last n)) := by
  induction n generalizing g with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    simp [around, Matrix.one_apply]
  | succ n ih =>
    have h := ih (fun x z => ∑ y, R n z y * g x y)
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => V)).sum_comp, Fintype.sum_prod_type_right]
    calc ∑ x, ∑ y, around R (n + 1) x y * g x y
        = ∑ x, ∑ z, around R n x z * ∑ y, R n z y * g x y := by
          refine sum_congr rfl fun x _ => ?_
          simp only [around, Matrix.mul_apply, sum_mul, mul_sum]
          rw [sum_comm]
          simp only [mul_assoc]
      _ = _ := by
          rw [h]
          refine sum_congr rfl fun s _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          have h0 : (Fin.snoc s y : Fin (n + 2) → V) 0 = s 0 := by
            rw [← Fin.castSucc_zero, Fin.snoc_castSucc (α := fun _ => V)]
          simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
          rw [Fin.prod_univ_castSucc, h0]
          simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_castSucc,
            Fin.val_castSucc, Fin.val_last]
          ring

theorem trace_sections (R : ℕ → Matrix V V ℝ) (n : ℕ) :
    (around R n).trace =
      ∑ s : Fin (n + 1) → V, (∏ i : Fin n, R i (s i.castSucc) (s i.succ)) *
        if s 0 = s (Fin.last n) then 1 else 0 := by
  rw [← path_sum R n fun x y => if x = y then 1 else 0]
  simp [Matrix.trace]

theorem trace_count (r : ℕ → V → V → Prop) [∀ i x y, Decidable (r i x y)] (n : ℕ) :
    (around (fun i => Matrix.of fun x y => if r i x y then (1 : ℝ) else 0) n).trace =
      #{s : Fin (n + 1) → V | (∀ i : Fin n, r i (s i.castSucc) (s i.succ)) ∧
        s 0 = s (Fin.last n)} := by
  rw [trace_sections, card_filter]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  simp only [Matrix.of_apply, prod_ite_zero, prod_const_one, mem_univ, true_imp_iff]
  split_ifs <;> simp_all

end Trace

/-! ### Contexts asked with unequal chances -/

theorem weighted_loss_ge {ι : Type*} [Fintype ι] {w q : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hq : ∀ i, 0 < q i) {c : ℝ} (hc : 0 < c) (hs : ∑ i, q i ≤ c) :
    -∑ i, w i * Real.log (w i) - Real.log c ≤ ∑ i, w i * Real.log (1 / q i) := by
  have hterm : ∀ i ∈ univ, -(w i * Real.log (w i)) - w i * Real.log c + w i - q i / c ≤
      w i * Real.log (1 / q i) := by
    intro i _
    have hqi := hq i
    rcases (hw i).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have hl := Real.log_le_sub_one_of_pos (show 0 < q i / (c * w i) by positivity)
      rw [Real.log_div hqi.ne' (by positivity), Real.log_mul hc.ne' h0.ne'] at hl
      have h2 := mul_le_mul_of_nonneg_left hl h0.le
      have e2 : w i * (q i / (c * w i) - 1) = q i / c - w i := by field_simp
      rw [e2] at h2
      rw [one_div, Real.log_inv]
      nlinarith
  have := sum_le_sum hterm
  simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← sum_mul, h1, ← sum_div] at this
  have h3 : (∑ i, q i) / c ≤ 1 := (div_le_one hc).2 hs
  linarith

/-! ### The loss adds over independent models -/

section Add

open LoopMeasures

variable {A B : Type*} [Fintype A] [Fintype B]

theorem exists_pos {C : Type*} [Fintype C] (g : C → ℝ) (hg : ∑ c, g c = 1) : ∃ c, 0 < g c := by
  by_contra hne
  push Not at hne
  have := sum_nonpos fun c (_ : c ∈ univ) => hne c
  linarith

theorem chain {e : A → ℝ} {f : B → ℝ} {q : A → B → ℝ} (he : ∀ a, 0 ≤ e a)
    (hf : ∀ b, 0 ≤ f b) (hf1 : ∑ b, f b = 1) (hq : ∀ a b, 0 ≤ q a b)
    (hpos : ∀ a b, 0 < e a → 0 < f b → 0 < q a b) :
    ∑ a, ∑ b, e a * f b * Real.log (e a * f b / q a b) =
      div e (fun a => ∑ b, q a b) +
        ∑ a, e a * div f (fun b => q a b / ∑ b', q a b') := by
  simp only [div]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (he a).eq_or_lt with h0 | h0
  · simp [← h0]
  have hQ : 0 < ∑ b, q a b := by
    obtain ⟨b, hb⟩ := exists_pos f hf1
    exact sum_pos' (fun b _ => hq a b) ⟨b, mem_univ b, hpos a b h0 hb⟩
  have : ∀ b, e a * f b * Real.log (e a * f b / q a b) =
      f b * (e a * Real.log (e a / ∑ b', q a b')) +
        e a * (f b * Real.log (f b / (q a b / ∑ b', q a b'))) := by
    intro b
    rcases (hf b).eq_or_lt with h | h
    · simp [← h]
    · have hqb := hpos a b h0 h
      rw [Real.log_div (by positivity) hqb.ne', Real.log_mul h0.ne' h.ne',
        Real.log_div h0.ne' hQ.ne', Real.log_div h.ne' (by positivity),
        Real.log_div hqb.ne' hQ.ne']
      ring
  simp only [this, sum_add_distrib, ← sum_mul, hf1, one_mul, ← mul_sum]

/-- Two models e, f on contexts C : I and D : J with weights w, v. Global assignments are
    X and Y, shown in a context by α C and β D. If every whole for e loses at least l and
    every whole for f at least m, a joint whole loses at least l + m on the pairs of
    contexts. A whole is asked to be positive where the model is. -/
theorem loss_add {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq B] {w : I → ℝ} {v : J → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hv1 : ∑ j, v j = 1)
    {e : I → A → ℝ} {f : J → B → ℝ} (he : ∀ i a, 0 ≤ e i a) (he1 : ∀ i, ∑ a, e i a = 1)
    (hf : ∀ j b, 0 ≤ f j b) (hf1 : ∀ j, ∑ b, f j b = 1) (α : I → X → A) (β : J → Y → B)
    {l m : ℝ}
    (hl : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (∀ i a, 0 < e i a → 0 < ∑ x with α i x = a, p x) →
      l ≤ ∑ i, w i * div (e i) fun a => ∑ x with α i x = a, p x)
    (hm : ∀ p : Y → ℝ, (∀ y, 0 ≤ p y) → ∑ y, p y = 1 →
      (∀ j b, 0 < f j b → 0 < ∑ y with β j y = b, p y) →
      m ≤ ∑ j, v j * div (f j) fun b => ∑ y with β j y = b, p y)
    (p : X → Y → ℝ) (hp : ∀ x y, 0 ≤ p x y) (hp1 : ∑ x, ∑ y, p x y = 1)
    (hpos : ∀ i j a b, 0 < e i a → 0 < f j b →
      0 < ∑ x with α i x = a, ∑ y with β j y = b, p x y) :
    l + m ≤ ∑ i, ∑ j, w i * v j * ∑ a, ∑ b, e i a * f j b *
      Real.log (e i a * f j b / ∑ x with α i x = a, ∑ y with β j y = b, p x y) := by
  classical
  -- the share of the first part alone
  have marg : ∀ i j a, ∑ b, ∑ x with α i x = a, ∑ y with β j y = b, p x y =
      ∑ x with α i x = a, ∑ y, p x y := by
    intro i j a
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_fiberwise _ _ _
  have nn : ∀ i j a b, 0 ≤ ∑ x with α i x = a, ∑ y with β j y = b, p x y :=
    fun i j a b => sum_nonneg fun x _ => sum_nonneg fun y _ => hp x y
  obtain ⟨j0, -⟩ := exists_pos v hv1
  have mpos : ∀ i a, 0 < e i a → 0 < ∑ x with α i x = a, ∑ y, p x y := by
    intro i a ha
    obtain ⟨b, hb⟩ := exists_pos (f j0) (hf1 j0)
    rw [← marg i j0 a]
    exact sum_pos' (fun b _ => nn i j0 a b) ⟨b, mem_univ b, hpos i j0 a b ha hb⟩
  -- the first part
  have h1 := hl (fun x => ∑ y, p x y) (fun x => sum_nonneg fun y _ => hp x y) hp1 mpos
  -- the second part, given what the first shows
  have h2 : ∀ i a, 0 < e i a → m ≤ ∑ j, v j * div (f j) fun b =>
      (∑ x with α i x = a, ∑ y with β j y = b, p x y) /
        ∑ b', ∑ x with α i x = a, ∑ y with β j y = b', p x y := by
    intro i a ha
    have hP := mpos i a ha
    have hcond : ∀ j b, ∑ y with β j y = b,
        (∑ x with α i x = a, p x y) / ∑ x with α i x = a, ∑ y, p x y =
        (∑ x with α i x = a, ∑ y with β j y = b, p x y) /
          ∑ x with α i x = a, ∑ y, p x y := by
      intro j b
      rw [← sum_div, sum_comm]
    have := hm (fun y => (∑ x with α i x = a, p x y) / ∑ x with α i x = a, ∑ y, p x y)
      (fun y => div_nonneg (sum_nonneg fun x _ => hp x y) hP.le)
      (by rw [← sum_div, sum_comm, div_self hP.ne'])
      (fun j b hb => by rw [hcond]; exact div_pos (hpos i j a b ha hb) hP)
    simpa only [hcond, marg] using this
  -- together
  have h3 : ∀ i, m ≤ ∑ a, e i a * ∑ j, v j * div (f j) fun b =>
      (∑ x with α i x = a, ∑ y with β j y = b, p x y) /
        ∑ b', ∑ x with α i x = a, ∑ y with β j y = b', p x y := by
    intro i
    calc m = ∑ a, e i a * m := by rw [← sum_mul, he1, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => by
        rcases (he i a).eq_or_lt with h0 | h0
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (h2 i a h0) h0.le
  have h4 : m ≤ ∑ i, w i * ∑ a, e i a * ∑ j, v j * div (f j) fun b =>
      (∑ x with α i x = a, ∑ y with β j y = b, p x y) /
        ∑ b', ∑ x with α i x = a, ∑ y with β j y = b', p x y := by
    calc m = ∑ i, w i * m := by rw [← sum_mul, hw1, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 i) (hw i)
  refine (add_le_add h1 h4).trans (le_of_eq ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hc : ∀ j, w i * v j * ∑ a, ∑ b, e i a * f j b *
      Real.log (e i a * f j b / ∑ x with α i x = a, ∑ y with β j y = b, p x y) =
      v j * (w i * div (e i) fun a => ∑ x with α i x = a, ∑ y, p x y) +
        w i * ∑ a, e i a * (v j * div (f j) fun b =>
          (∑ x with α i x = a, ∑ y with β j y = b, p x y) /
            ∑ b', ∑ x with α i x = a, ∑ y with β j y = b', p x y) := by
    intro j
    rw [chain (he i) (hf j) (hf1 j) (nn i j) (hpos i j)]
    simp only [marg, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun a _ => by ring
  simp only [hc, sum_add_distrib, ← sum_mul, hv1, one_mul, ← mul_sum]
  congr 2
  rw [sum_comm]
  simp only [mul_sum]

end Add

/-! ### Six alternatives: what triples do not see -/

/-- Rankings r of alternatives, as places in a linear order; a and b list the two sides. -/
theorem fence {R N O : Type*} [Fintype R] [Fintype N] [DecidableEq N] [LinearOrder O]
    {X : Type*} (r : R → X → O) (a b : N → X) (p : R → ℝ) (hp : ∀ s, 0 ≤ p s)
    (h1 : ∑ s, p s = 1) (h : ∀ s, 0 < p s → ∀ i j, i ≠ j → r s (b j) < r s (a i)) :
    ∑ i, ∑ s with r s (a i) < r s (b i), p s ≤ 1 := by
  rw [← h1]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rcases (hp s).eq_or_lt with h0 | h0
  · simp [← h0]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : #{i | r s (a i) < r s (b i)} ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra hne
    simp only [mem_filter, mem_univ, true_and] at hi hj
    have h2 := h s h0 j i (Ne.symm hne)
    have h3 := h s h0 i j hne
    exact lt_irrefl _ (((hi.trans h2).trans hj).trans h3)
  have : (#{i | r s (a i) < r s (b i)} : ℝ) ≤ 1 := by exact_mod_cast hc
  nlinarith

/-- Twice the share of voters who put x over y, in the table of *How Cycles Compose*, Proposition 3: the
alternatives are a_i (`false`) and b_j (`true`), all voters put b_j over a_i for i ≠ j, and every other
pair is tied. -/
def twice (x y : Bool × Fin 3) : ℕ :=
  if x.1 = true ∧ y.1 = false ∧ x.2 ≠ y.2 then 2
  else if x.1 = false ∧ y.1 = true ∧ x.2 ≠ y.2 then 0 else 1

/-- The two shares of a pair add up to 1, and around every triple the shares add up to at least 1 and at
most 2: every triple satisfies the condition. -/
theorem twice_triples : (∀ x y, twice x y + twice y x = 2) ∧
    ∀ x y z, 2 ≤ twice x y + twice y z + twice z x ∧ twice x y + twice y z + twice z x ≤ 4 := by
  unfold twice
  decide

/-- **Proposition 3 of *How Cycles Compose*.** No electorate has these shares. -/
theorem twice_no_electorate {R O : Type*} [Fintype R] [LinearOrder O] (r : R → Bool × Fin 3 → O)
    (p : R → ℝ) (hp : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) :
    ¬ ∀ x y, x ≠ y → ∑ s with r s x < r s y, p s = (twice x y : ℝ) / 2 := by
  intro h
  have h2 : ∀ s, 0 < p s → ∀ i j : Fin 3, i ≠ j → r s (true, j) < r s (false, i) := by
    intro s hs i j hij
    by_contra hno
    have e := h (true, j) (false, i) (by simp)
    have e2 : twice (true, j) (false, i) = 2 := by simp [twice, hij.symm]
    rw [e2] at e
    have h3 := sum_filter_add_sum_filter_not univ (fun s => r s (true, j) < r s (false, i)) p
    have h4 := single_le_sum (f := p) (fun t _ => hp t)
      (mem_filter.2 ⟨mem_univ s, hno⟩ : s ∈ univ.filter fun s => ¬ r s (true, j) < r s (false, i))
    push_cast at e
    linarith
  have h3 := fence r (fun i : Fin 3 => (false, i)) (fun i => (true, i)) p hp h1 h2
  rw [sum_congr rfl fun i _ => h (false, i) (true, i) (by simp)] at h3
  simp [twice] at h3
  norm_num at h3

end LossAsPrice
