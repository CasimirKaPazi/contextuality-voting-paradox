module

public import Mathlib
public import Loops.MoreThanLoops
public import Loops.LoopMeasures

@[expose] public section

/-!
# The loss on arrangements

Proposition 3 of *More than Loops* (`notes/loops/more-than-loops.md`), in the encoding of
`Loops/MoreThanLoops.lean`: contexts `N`, variables `E` with values in a finite commutative group `A`,
each variable in the two contexts `src e` and `tgt e`, and the claim that the signed sum `total` in
the context `v` is `c v`. The values shown in a context are written as an assignment that is zero
outside the context (`rest v x`), so that all contexts have the same type of values.

* `extend`: the step that carries the proposition. If the arrangement stays connected without the
  context `C` (`ConnectedOff`), every choice of values in `C` with the right sum extends to an
  assignment that satisfies all contexts but a given other one `D`.
* `fib_card`: the assignments that satisfy all contexts but `D` therefore show the uniform lottery in
  every other context.
* `loss_upper`: one whole, drawn as in the note, has at most the divergence `log (n / (n - 1))` from
  the uniform lottery on the allowed values in each of the `n` contexts.
* `loss_lower`: without a section, the divergences of any whole add up to at least
  `n * log (n / (n - 1))`.
* `arrangement_loss` (Proposition 3): so the whole of `loss_upper` loses exactly
  `log (n / (n - 1))` in every context, and no whole has less on average or in its worst context.

The connectedness of the whole arrangement is a hypothesis beside that without a context. For three or
more contexts it follows, for two it does not: two contexts without a common variable.

Propositions 5 and 6, on translations between arrangements, are in `Loops.ArrangementTranslations`.
-/

namespace ArrangementLoss

open Finset MoreThanLoops LoopMeasures

variable {N E A : Type*} [Fintype N] [DecidableEq N] [Fintype E] [AddCommGroup A]

/-- Any two contexts other than `C` are joined by a chain of variables that are not in `C`. -/
def ConnectedOff (src tgt : E → N) (C : N) : Prop :=
  ∀ u v, u ≠ C → v ≠ C →
    Relation.EqvGen (fun a b => a ≠ C ∧ b ≠ C ∧ ∃ e, src e = a ∧ tgt e = b) u v

/-- The values that an assignment shows in the context `v`, zero elsewhere. -/
def rest (src tgt : E → N) (v : N) (x : E → A) : E → A :=
  fun e => if src e = v ∨ tgt e = v then x e else 0

section Basic

variable {src tgt : E → N}

omit [Fintype N] [Fintype E] in
lemma rest_add (v : N) (x y : E → A) :
    rest src tgt v (x + y) = rest src tgt v x + rest src tgt v y := by
  funext e; simp only [rest, Pi.add_apply]; split_ifs <;> simp

omit [Fintype N] [Fintype E] in
lemma rest_neg (v : N) (x : E → A) : rest src tgt v (-x) = -rest src tgt v x := by
  funext e; simp only [rest, Pi.neg_apply]; split_ifs <;> simp

omit [Fintype N] [Fintype E] in
lemma rest_rest (v : N) (x : E → A) :
    rest src tgt v (rest src tgt v x) = rest src tgt v x := by
  funext e; simp only [rest]; split_ifs <;> rfl

omit [Fintype N] in
lemma total_rest (v : N) (x : E → A) :
    total src tgt (rest src tgt v x) v = total src tgt x v := by
  simp only [total, rest]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : src e = v <;> by_cases h2 : tgt e = v <;> simp [h1, h2]

omit [Fintype N] in
/-- An amount can be moved between two contexts without touching `C`. -/
lemma move_off [DecidableEq E] {C : N} {u v : N} (a : A)
    (h : Relation.EqvGen (fun a b => a ≠ C ∧ b ≠ C ∧ ∃ e, src e = a ∧ tgt e = b) u v) :
    ∃ x : E → A, rest src tgt C x = 0 ∧
      ∀ w, total src tgt x w = (if u = w then a else 0) - if v = w then a else 0 := by
  induction h with
  | rel u v huv =>
    obtain ⟨h1, h2, e, rfl, rfl⟩ := huv
    refine ⟨Pi.single e a, ?_, fun w => ?_⟩
    · funext b
      by_cases hb : b = e
      · subst hb; simp [rest, h1, h2]
      · simp [rest, hb]
    · rw [total, sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  | refl u => exact ⟨0, by funext; simp [rest], fun w => by simp [total]⟩
  | symm u v _ ih =>
    obtain ⟨x, h0, hx⟩ := ih
    exact ⟨-x, by rw [rest_neg, h0, neg_zero], fun w => by rw [total_neg, hx]; abel⟩
  | trans u v t _ _ ih1 ih2 =>
    obtain ⟨x, h0, hx⟩ := ih1
    obtain ⟨y, h0', hy⟩ := ih2
    exact ⟨x + y, by rw [rest_add, h0, h0', add_zero], fun w => by rw [total_add, hx, hy]; abel⟩

/-- **The step that carries Proposition 3.** A choice of values in `C` with the right sum extends to
an assignment that satisfies all contexts but `D`. -/
theorem extend {C D : N} (h : ConnectedOff src tgt C) (hD : D ≠ C) (c : N → A) {a : E → A}
    (ha : rest src tgt C a = a) (hc : total src tgt a C = c C) :
    ∃ x, rest src tgt C x = a ∧ ∀ v, v ≠ D → total src tgt x v = c v := by
  classical
  have key : ∀ (b : N → A) (s : Finset N), C ∉ s → ∃ y : E → A, rest src tgt C y = 0 ∧
      ∀ w, total src tgt y w = ∑ v ∈ s, ((if v = w then b v else 0) - if D = w then b v else 0) := by
    intro b s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by funext; simp [rest], fun w => by simp [total]⟩
    | insert v s hv ih =>
      intro hs
      rw [mem_insert, not_or] at hs
      obtain ⟨y, h0, hy⟩ := ih hs.2
      obtain ⟨x, h0', hx⟩ := move_off (b v) (h v D (Ne.symm hs.1) hD)
      exact ⟨x + y, by rw [rest_add, h0, h0', add_zero], fun w => by
        rw [total_add, hx, hy, sum_insert hv]⟩
  obtain ⟨y, h0, hy⟩ := key (fun v => c v - total src tgt a v) (univ.erase C) (by simp)
  refine ⟨a + y, by rw [rest_add, ha, h0, add_zero], fun v hv => ?_⟩
  rw [total_add, hy]
  have hDv : (D = v) = False := eq_false (Ne.symm hv)
  simp only [hDv, ite_false, sub_zero, sum_ite_eq', mem_erase, mem_univ, and_true]
  by_cases hvC : v = C
  · subst hvC; simp [hc]
  · simp [hvC]

end Basic

/-! ### The whole of the note -/

section Loss

variable [DecidableEq E] [Fintype A] [DecidableEq A] (src tgt : E → N) (c : N → A)

/-- The allowed values in the context `v`. -/
def allowed (v : N) : Finset (E → A) := {a | rest src tgt v a = a ∧ total src tgt a v = c v}

/-- The uniform lottery on the allowed values. -/
noncomputable def unif (v : N) (a : E → A) : ℝ :=
  if a ∈ allowed src tgt c v then ((#(allowed src tgt c v) : ℕ) : ℝ)⁻¹ else 0

/-- What a lottery over assignments shows in the context `v`. -/
noncomputable def marg (p : (E → A) → ℝ) (v : N) (a : E → A) : ℝ :=
  ∑ x, if rest src tgt v x = a then p x else 0

/-- The assignments that satisfy all contexts but `D`. -/
def sat (D : N) : Finset (E → A) := {x | ∀ v, v ≠ D → total src tgt x v = c v}

/-- Draw a context at random, then an assignment that satisfies all others. -/
noncomputable def whole (x : E → A) : ℝ :=
  ∑ D, (Fintype.card N : ℝ)⁻¹ * if x ∈ sat src tgt c D then ((#(sat src tgt c D) : ℕ) : ℝ)⁻¹ else 0

variable {src tgt c}

omit [Fintype N] in
lemma rest_mem_allowed {v : N} {x : E → A} :
    rest src tgt v x ∈ allowed src tgt c v ↔ total src tgt x v = c v := by
  simp [allowed, rest_rest, total_rest]

lemma fib_card_le {C D : N} (h : ConnectedOff src tgt C) (hD : D ≠ C) {a b : E → A}
    (ha : a ∈ allowed src tgt c C) (hb : b ∈ allowed src tgt c C) :
    #{x ∈ sat src tgt c D | rest src tgt C x = a} ≤ #{x ∈ sat src tgt c D | rest src tgt C x = b} := by
  simp only [allowed, mem_filter, mem_univ, true_and] at ha hb
  obtain ⟨x, hx, hx'⟩ := extend h hD c ha.1 ha.2
  obtain ⟨y, hy, hy'⟩ := extend h hD c hb.1 hb.2
  refine card_le_card_of_injOn (fun z => z + (y + -x)) ?_ fun z _ w _ e => add_right_cancel e
  intro z hz
  simp only [sat, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [total_add, total_add, total_neg, hz.1 v hv, hx' v hv, hy' v hv]; abel
  · rw [rest_add, rest_add, rest_neg, hz.2, hx, hy]; abel

/-- Each allowed choice in `C` is shown by the same number of the assignments that satisfy all
contexts but `D`. -/
theorem fib_card {C D : N} (h : ConnectedOff src tgt C) (hD : D ≠ C) {a : E → A}
    (ha : a ∈ allowed src tgt c C) :
    #(sat src tgt c D) = #(allowed src tgt c C) * #{x ∈ sat src tgt c D | rest src tgt C x = a} := by
  rw [card_eq_sum_card_fiberwise (f := rest src tgt C) (t := allowed src tgt c C),
    sum_congr rfl fun b hb => le_antisymm (fib_card_le h hD hb ha) (fib_card_le h hD ha hb),
    sum_const, smul_eq_mul]
  intro x hx
  simp only [sat, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
  exact mem_coe.2 (rest_mem_allowed.2 (hx C hD.symm))

lemma sat_nonempty (hc : Connected src tgt) (D : N) : (sat src tgt c D).Nonempty := by
  obtain ⟨x, hx, -⟩ := all_but_one hc c D
  exact ⟨x, by simpa [sat] using hx⟩

lemma allowed_nonempty (hc : Connected src tgt) (hn : 2 ≤ Fintype.card N) (v : N) :
    (allowed src tgt c v).Nonempty := by
  have : Nontrivial N := Fintype.one_lt_card_iff_nontrivial.1 hn
  obtain ⟨D, hD⟩ := exists_ne v
  obtain ⟨x, hx⟩ := sat_nonempty (c := c) hc D
  simp only [sat, mem_filter, mem_univ, true_and] at hx
  exact ⟨_, rest_mem_allowed.2 (hx v hD.symm)⟩

omit [Fintype N] in
lemma unif_nonneg (v : N) (a : E → A) : 0 ≤ unif src tgt c v a := by
  unfold unif; split_ifs <;> positivity

lemma unif_sum (hc : Connected src tgt) (hn : 2 ≤ Fintype.card N) (v : N) :
    ∑ a, unif src tgt c v a = 1 := by
  have h : ((#(allowed src tgt c v) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 (allowed_nonempty hc hn v)).ne'
  simp only [unif, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ h

lemma whole_nonneg (x : E → A) : 0 ≤ whole src tgt c x :=
  sum_nonneg fun D _ => mul_nonneg (by positivity) (by split_ifs <;> positivity)

lemma whole_sum (hc : Connected src tgt) (hn : 2 ≤ Fintype.card N) :
    ∑ x, whole src tgt c x = 1 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card N ≠ 0)
  unfold whole
  rw [sum_comm]
  have : ∀ D, ∑ x, (Fintype.card N : ℝ)⁻¹ *
      (if x ∈ sat src tgt c D then ((#(sat src tgt c D) : ℕ) : ℝ)⁻¹ else 0)
      = (Fintype.card N : ℝ)⁻¹ := fun D => by
    have h : ((#(sat src tgt c D) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.2 (sat_nonempty hc D)).ne'
    rw [← mul_sum]
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [mul_inv_cancel₀ h, mul_one]
  simp only [this, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hN

/-- The whole shows each context correctly with probability `(n - 1) / n` at least. -/
lemma unif_le (hc : Connected src tgt) (hoff : ∀ C, ConnectedOff src tgt C)
    (hn : 2 ≤ Fintype.card N) (C : N) (a : E → A) :
    unif src tgt c C a ≤ (Fintype.card N : ℝ) / (Fintype.card N - 1)
      * marg src tgt (whole src tgt c) C a := by
  have hn2 : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < Fintype.card N - 1 := by linarith
  have hm0 : 0 ≤ marg src tgt (whole src tgt c) C a :=
    sum_nonneg fun x _ => by split_ifs; exacts [whole_nonneg x, le_rfl]
  by_cases ha : a ∈ allowed src tgt c C
  swap
  · rw [unif, ite_eq_right ha]
    exact mul_nonneg (div_nonneg (by linarith) hn1.le) hm0
  -- each context but `C`, if drawn, shows `a` with its uniform chance
  have hD : ∀ D, D ≠ C → ∑ x, (if rest src tgt C x = a then
      (if x ∈ sat src tgt c D then ((#(sat src tgt c D) : ℕ) : ℝ)⁻¹ else 0) else 0)
      = unif src tgt c C a := fun D hD => by
    have h1 := fib_card (hoff C) hD ha
    have h2 := (card_pos.2 (sat_nonempty (c := c) hc D)).ne'
    have e : ∀ x, (if rest src tgt C x = a then
        (if x ∈ sat src tgt c D then ((#(sat src tgt c D) : ℕ) : ℝ)⁻¹ else 0) else 0)
        = if x ∈ {x ∈ sat src tgt c D | rest src tgt C x = a}
          then ((#(sat src tgt c D) : ℕ) : ℝ)⁻¹ else 0 := fun x => by
      by_cases k1 : rest src tgt C x = a <;> by_cases k2 : x ∈ sat src tgt c D <;> simp [k1, k2]
    simp only [e, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [unif, ite_eq_left ha]
    rw [h1] at h2 ⊢
    have h3 : ((#(allowed src tgt c C) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast left_ne_zero_of_mul h2
    have h4 : ((#{x ∈ sat src tgt c D | rest src tgt C x = a} : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul h2
    push_cast
    field_simp
  have hm : (Fintype.card N : ℝ)⁻¹ * ((Fintype.card N - 1) * unif src tgt c C a)
      ≤ marg src tgt (whole src tgt c) C a := by
    have e : marg src tgt (whole src tgt c) C a = ∑ D, (Fintype.card N : ℝ)⁻¹ *
        ∑ x, (if rest src tgt C x = a then
          (if x ∈ sat src tgt c D then ((#(sat src tgt c D) : ℕ) : ℝ)⁻¹ else 0) else 0) := by
      unfold marg whole
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases k : rest src tgt C x = a <;> simp [k]
    rw [e, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← add_sum_erase _ _ (mem_univ C),
      sum_congr rfl fun D h => hD D (ne_of_mem_erase h), sum_const, card_erase_of_mem (mem_univ C),
      card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    refine le_add_of_nonneg_left (sum_nonneg fun x _ => ?_)
    split_ifs <;> positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hn1]
  rw [inv_mul_le_iff₀ (by linarith)] at hm
  linarith

/-- **Proposition 3, "at most".** -/
theorem loss_upper (hc : Connected src tgt) (hoff : ∀ C, ConnectedOff src tgt C)
    (hn : 2 ≤ Fintype.card N) (C : N) :
    div (unif src tgt c C) (marg src tgt (whole src tgt c) C)
      ≤ Real.log (Fintype.card N / (Fintype.card N - 1)) := by
  have hn2 : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hn
  exact div_le (unif_nonneg C) (unif_sum hc hn C) (div_pos (by linarith) (by linarith))
    (unif_le hc hoff hn C)

/-- **Proposition 3, "at least".** Without a section every whole `p` whose divergences are finite
loses at least `log (n / (n - 1))` per context. -/
theorem loss_lower (hc : Connected src tgt) (hn : 2 ≤ Fintype.card N) (h0 : ∑ v, c v ≠ 0)
    {p : (E → A) → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hpos : ∀ v a, 0 < unif src tgt c v a → 0 < marg src tgt p v a) :
    Fintype.card N * Real.log (Fintype.card N / (Fintype.card N - 1))
      ≤ ∑ v, div (unif src tgt c v) (marg src tgt p v) := by
  let φ := (Fintype.equivFin N).symm
  have h := loss_ge hn (e := fun i => unif src tgt c (φ i)) (q := fun i => marg src tgt p (φ i))
    (fun i => unif_nonneg (φ i)) (fun i => unif_sum hc hn (φ i))
    (fun i a => sum_nonneg fun x _ => by split_ifs; exacts [hp x, le_rfl])
    (fun i => hpos (φ i)) (fun i => allowed src tgt c (φ i))
    (fun i a ha => by simp [unif, ha]) ?_
  · rwa [Equiv.sum_comp φ fun v => div (unif src tgt c v) (marg src tgt p v)] at h
  rw [Equiv.sum_comp φ fun v => ∑ a ∈ allowed src tgt c v, marg src tgt p v a]
  have e : ∀ v, ∑ a ∈ allowed src tgt c v, marg src tgt p v a
      = ∑ x, p x * if total src tgt x v = c v then 1 else 0 := fun v => by
    unfold marg
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq]
    simp [rest_mem_allowed]
  simp only [e]
  rw [sum_comm]
  simp only [← mul_sum]
  calc ∑ x, p x * ∑ v, (if total src tgt x v = c v then (1 : ℝ) else 0)
      ≤ ∑ x, p x * ((Fintype.card N : ℝ) - 1) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
        obtain ⟨v, hv⟩ : ∃ v, total src tgt x v ≠ c v := by
          by_contra hcon
          push Not at hcon
          exact h0 (by rw [← sum_total src tgt x]; exact sum_congr rfl fun v _ => (hcon v).symm)
        rw [← add_sum_erase _ _ (mem_univ v), ite_eq_right hv, zero_add]
        refine (sum_le_card_nsmul _ _ (1 : ℝ) fun w _ => by split_ifs <;> norm_num).trans ?_
        rw [card_erase_of_mem (mem_univ v), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega)]
        simp
    _ = _ := by rw [← sum_mul, hp1, one_mul]

/-- **Proposition 3.** Let an arrangement of `n ≥ 2` contexts be connected, and stay so without any
one context, and let it have no section. Then some whole loses exactly `log (n / (n - 1))` in every
context, and every whole with finite divergences loses at least as much in some context, and on
average. -/
theorem arrangement_loss (hc : Connected src tgt) (hoff : ∀ C, ConnectedOff src tgt C)
    (hn : 2 ≤ Fintype.card N) (h0 : ¬∃ x : E → A, ∀ v, total src tgt x v = c v) :
    (∃ p : (E → A) → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      ∀ v, div (unif src tgt c v) (marg src tgt p v)
        = Real.log (Fintype.card N / (Fintype.card N - 1))) ∧
    ∀ p : (E → A) → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (∀ v a, 0 < unif src tgt c v a → 0 < marg src tgt p v a) →
      Fintype.card N * Real.log (Fintype.card N / (Fintype.card N - 1))
          ≤ ∑ v, div (unif src tgt c v) (marg src tgt p v) ∧
        ∃ v, Real.log (Fintype.card N / (Fintype.card N - 1))
          ≤ div (unif src tgt c v) (marg src tgt p v) := by
  have hne : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  have h0' : ∑ v, c v ≠ 0 := fun h => h0 ((solvable_iff hc c).2 h)
  have hn2 : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hn
  set L := Real.log ((Fintype.card N : ℝ) / (Fintype.card N - 1)) with hL
  have hconst : ∑ _v : N, L = Fintype.card N * L := by simp
  refine ⟨⟨whole src tgt c, whole_nonneg, whole_sum hc hn, ?_⟩, fun p hp hp1 hpos => ?_⟩
  · have hlow := loss_lower hc hn h0' whole_nonneg (whole_sum hc hn) fun v a ha => by
      have h1 := ha.trans_le (unif_le hc hoff hn v a)
      exact (mul_pos_iff_of_pos_left (div_pos (by linarith) (by linarith))).1 h1
    have hup := fun v => loss_upper (c := c) hc hoff hn v
    rw [← hL, ← hconst] at hlow
    have heq := (sum_eq_sum_iff_of_le fun v _ => hup v).1
      (le_antisymm (sum_le_sum fun v _ => hup v) hlow)
    exact fun v => heq v (mem_univ v)
  · have hlow := loss_lower hc hn h0' hp hp1 hpos
    refine ⟨hlow, ?_⟩
    rw [← hL, ← hconst] at hlow
    obtain ⟨v, -, hv⟩ := exists_le_of_sum_le univ_nonempty hlow
    exact ⟨v, hv⟩

end Loss

end ArrangementLoss
