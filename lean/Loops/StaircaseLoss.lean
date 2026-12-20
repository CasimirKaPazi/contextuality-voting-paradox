/-
  The loss of the staircase: *Where the Fixed Point Goes* (`notes/loops/where-the-fixed-point-goes.md`,
  Section 5b, "The loss of the staircase").

  A loop of K + 1 ≥ 2 contexts with whole numbers as values, in which every context says that the next
  value is one more. It has no section. A finite lottery μ that the shift leaves in place
  (`LineLottery.Rests`) gives it a model, `stepModel μ` in every context (`step_fst`, `step_snd`: both
  variables of a context have the lottery μ). A whole is a finite lottery over assignments, `context W i`
  what it shows in context i. The divergence is taken over a division of the pairs into finitely many
  sets (`divOn`), and the loss over all divisions.

  * `whole`, `whole_shows`: the loop is cut at a context drawn uniformly. The whole gives every set of
    pairs at least K/(K + 1) times the share the model gives it.
  * `staircase_upper`: so under every finite division every divergence is at most log ((K + 1)/K).
  * `staircase_lower`: for every whole there is one division, by the residues mod K + 2 of the two values,
    for which the divergences add up to at least (K + 1) log ((K + 1)/K). As in
    `LoopMeasures.loss_ge_loop`, from which it follows, the whole is to give a positive share wherever
    the model does, the divergence being infinite otherwise.
-/
module

public import Mathlib
public import Loops.LineLottery
public import Loops.LoopMeasures

@[expose] public section

open Finset LineLottery LoopMeasures LoopModels

namespace StaircaseLoss

variable {K : ℕ}

/-! ### The model -/

/-- What every context shows: a value drawn from μ, and the next one. -/
def stepModel (μ : Share ℤ) : Share (ℤ × ℤ) := μ.push fun x => (x, x + 1)

lemma shift_iter {μ : Share ℤ} (h : Rests μ) (k : ℕ) (A : Set ℤ) :
    μ.val {x | x + k ∈ A} = μ.val A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← h {x | x + (k : ℤ) ∈ A}]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [add_right_comm, add_assoc]

/-- Both variables of a context have the lottery μ, so the contexts agree on shared variables. -/
theorem step_fst (μ : Share ℤ) (A : Set ℤ) : (stepModel μ).val {p | p.1 ∈ A} = μ.val A := rfl

theorem step_snd {μ : Share ℤ} (h : Rests μ) (A : Set ℤ) :
    (stepModel μ).val {p | p.2 ∈ A} = μ.val A := h A

/-- What a whole shows in the context i. -/
def context (W : Share (Fin (K + 1) → ℤ)) (i : Fin (K + 1)) : Share (ℤ × ℤ) :=
  W.push fun g => (g i, g (i + 1))

/-- The divergence over a division of the pairs into finitely many sets. -/
noncomputable def divOn {B : Type*} [Fintype B] (q : ℤ × ℤ → B) (P Q : Share (ℤ × ℤ)) : ℝ :=
  div (fun b => P.val (q ⁻¹' {b})) fun b => Q.val (q ⁻¹' {b})

/-! ### The whole that cuts the loop at a random context -/

/-- The assignment that starts with x after the context C and goes up by one at every other context. -/
def path (C : Fin (K + 1)) (x : ℤ) (v : Fin (K + 1)) : ℤ := x + ((v - (C + 1) : Fin (K + 1)) : ℕ)

lemma path_step {C D : Fin (K + 1)} (h : D ≠ C) (x : ℤ) : path C x (D + 1) = path C x D + 1 := by
  have hne : D - (C + 1) ≠ Fin.last K := by
    intro e
    apply h
    have h1 : D = Fin.last K + (C + 1) := by rw [← e, sub_add_cancel]
    rw [h1, add_comm C 1, ← add_assoc, Fin.last_add_one, zero_add]
  have e : D + 1 - (C + 1) = D - (C + 1) + 1 := by abel
  unfold path
  rw [e, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hne)]
  push_cast
  ring

/-- The whole: the context at which the loop is cut is drawn uniformly, the first value from μ. -/
noncomputable def whole (K : ℕ) (μ : Share ℤ) : Share (Fin (K + 1) → ℤ) where
  val A := (∑ C : Fin (K + 1), μ.val (path C ⁻¹' A)) / (K + 1)
  nonneg A := div_nonneg (sum_nonneg fun C _ => μ.nonneg _) (by positivity)
  univ := by
    simp only [Set.preimage_univ, μ.univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast
    exact div_self (by positivity)
  add A B h := by
    simp only [Set.preimage_union, μ.add _ _ (h.preimage _), sum_add_distrib, add_div]

/-- In every context the whole gives every set of pairs at least K/(K + 1) times its share. -/
theorem whole_shows {μ : Share ℤ} (h : Rests μ) (D : Fin (K + 1)) (A : Set (ℤ × ℤ)) :
    (K : ℝ) * (stepModel μ).val A ≤ (K + 1) * (context (whole K μ) D).val A := by
  have e : (K + 1 : ℝ) * (context (whole K μ) D).val A =
      ∑ C : Fin (K + 1), μ.val {x | (path C x D, path C x (D + 1)) ∈ A} := by
    change (K + 1 : ℝ) * ((∑ C : Fin (K + 1), _) / (K + 1)) = _
    rw [mul_div_cancel₀ _ (by positivity)]
    rfl
  have hC : ∀ C ∈ univ.erase D, μ.val {x | (path C x D, path C x (D + 1)) ∈ A} =
      (stepModel μ).val A := fun C hC => by
    have hne : D ≠ C := (ne_of_mem_erase hC).symm
    have := shift_iter h (D - (C + 1) : Fin (K + 1)) {x | (x, x + 1) ∈ A}
    rw [show (stepModel μ).val A = μ.val {x | (x, x + 1) ∈ A} from rfl, ← this]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, path_step hne]
    rfl
  rw [e, ← add_sum_erase _ _ (mem_univ D), sum_congr rfl hC, sum_const,
    card_erase_of_mem (mem_univ D), card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel]
  linarith [μ.nonneg {x | (path D x D, path D x (D + 1)) ∈ A}]

lemma sum_fibres {X B : Type*} [Fintype B] (P : Share X) (q : X → B) :
    ∑ b, P.val (q ⁻¹' {b}) = 1 := by
  classical
  have := (P.push q).finset univ
  rw [coe_univ, (P.push q).univ] at this
  exact this.symm

/-- **The upper bound.** Some whole has, in every context and under every finite division, divergence at most
log ((K + 1)/K). -/
theorem staircase_upper (hK : 1 ≤ K) {μ : Share ℤ} (h : Rests μ) :
    ∃ W : Share (Fin (K + 1) → ℤ), ∀ (i : Fin (K + 1)) (B : Type) [Fintype B] (q : ℤ × ℤ → B),
      divOn q (stepModel μ) (context W i) ≤ Real.log ((K + 1) / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨whole K μ, fun i B _ q => div_le (fun b => (stepModel μ).nonneg _) (sum_fibres _ q)
    (by positivity) fun b => ?_⟩
  have := whole_shows (K := K) h i (q ⁻¹' {b})
  rw [div_mul_eq_mul_div, le_div_iff₀ hK']
  linarith

/-! ### No whole does better -/

/-- The division by the residues mod m of the two values. -/
def residues (m : ℕ) (p : ℤ × ℤ) : ZMod m × ZMod m := (p.1, p.2)

/-- The model on the circle of m places. -/
noncomputable def circle (m : ℕ) (a b : ZMod m) : ℝ := if b = a + 1 then 1 / m else 0

lemma step_residues {μ : Share ℤ} (h : Rests μ) (m : ℕ) [NeZero m] (a b : ZMod m) :
    (stepModel μ).val (residues m ⁻¹' {(a, b)}) = circle m a b := by
  have e : (stepModel μ).val (residues m ⁻¹' {(a, b)}) =
      μ.val {x : ℤ | (x : ZMod m) = a ∧ (x : ZMod m) + 1 = b} := by
    change μ.val _ = _
    congr 1
    ext x
    simp [residues]
  rw [e]
  unfold circle
  split_ifs with hb
  · rw [← residue h m a]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, hb, and_iff_left_iff_imp]
    rintro rfl; rfl
  · rw [← μ.empty]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl h2
    exact hb h2.symm

lemma circle_model (K m : ℕ) [NeZero m] :
    LoopModel (V := ZMod m) (K := K) fun _ => circle m := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hrow : ∀ a, ∑ b, circle m a b = 1 / m := fun a => by simp [circle]
  have hcol : ∀ b, ∑ a, circle m a b = 1 / m := fun b => by
    simp only [circle, ← sub_eq_iff_eq_add]
    simp
  refine ⟨fun _ a b => by dsimp only; unfold circle; split_ifs <;> positivity, fun _ => ?_, fun _ b => ?_⟩
  · simp only [hrow, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  · rw [hcol, hrow]

/-- On a circle whose number of places does not divide the number of contexts no assignment goes up by one
in every context. -/
lemma circle_miss {K m : ℕ} [NeZero m] (hm : ((K + 1 : ℕ) : ZMod m) ≠ 0)
    (g : Fin (K + 1) → ZMod m) : ∃ i, g (i + 1) ≠ g i + 1 := by
  by_contra hn
  push Not at hn
  apply hm
  have h1 : ∑ i, g (i + 1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1 : Fin (K + 1))) g
  rw [sum_congr rfl fun i _ => hn i, sum_add_distrib] at h1
  simpa using h1

/-- **The lower bound.** For every whole the divergences, taken over the residues mod K + 2, add up to at least
(K + 1) log ((K + 1)/K). -/
theorem staircase_lower (hK : 1 ≤ K) {μ : Share ℤ} (h : Rests μ) (W : Share (Fin (K + 1) → ℤ))
    (hpos : ∀ i c, 0 < (stepModel μ).val (residues (K + 2) ⁻¹' {c}) →
      0 < (context W i).val (residues (K + 2) ⁻¹' {c})) :
    ((K + 1 : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) / ((K + 1 : ℕ) - 1)) ≤
      ∑ i, divOn (residues (K + 2)) (stepModel μ) (context W i) := by
  classical
  let red : (Fin (K + 1) → ℤ) → Fin (K + 1) → ZMod (K + 2) := fun g v => (g v : ZMod (K + 2))
  let p : (Fin (K + 1) → ZMod (K + 2)) → ℝ := fun g => (W.push red).val {g}
  have hmarg : ∀ i a b, marg2 p i (i + 1) a b =
      (context W i).val (residues (K + 2) ⁻¹' {(a, b)}) := fun i a b => by
    unfold marg2
    rw [← sum_filter, ← (W.push red).finset]
    change W.val _ = W.val _
    congr 1
    ext g
    simp [red, residues]
  have hmiss : ((K + 1 : ℕ) : ZMod (K + 2)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have key := loss_ge_loop (circle_model K (K + 2)) hK (fun ν h0 hν => ?_) (p := p)
    (fun g => (W.push red).nonneg _) ?_ fun i a b hab => ?_
  · refine key.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    unfold divOn
    congr 1
    · funext c; exact (step_residues h (K + 2) c.1 c.2).symm
    · funext c; exact hmarg i c.1 c.2
  · refine sum_eq_zero fun g _ => le_antisymm ?_ (h0 g)
    obtain ⟨i, hi⟩ := circle_miss hmiss g
    have h1 := hν i (g i) (g (i + 1))
    rw [circle, ite_eq_right hi] at h1
    refine le_trans ?_ h1
    unfold marg2
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x => if x i = g i ∧ x (i + 1) = g (i + 1)
      then ν x else 0) (fun x _ => by split_ifs; exacts [h0 x, le_rfl]) (mem_univ g))
    simp
  · have := (W.push red).finset univ
    rw [coe_univ, (W.push red).univ] at this
    exact this.symm
  · rw [hmarg]
    exact hpos i (a, b) (by rw [step_residues h]; exact hab)

end StaircaseLoss
