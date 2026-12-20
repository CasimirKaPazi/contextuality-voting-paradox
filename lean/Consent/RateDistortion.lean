/-
  The zero lottery as a problem of rate and distortion: *Agreement and Width*
  (`notes/consent/agreement-and-width.md`), Proposition 1.

  A participant J is drawn uniformly and an outcome T by a rule that may depend on J. The rules here have finitely
  many outcomes, the points t i of a real inner product space; r j i is the chance of t i if j was drawn. `out r`
  is the distribution of T, `info r` the mutual information of J and T, and `cost` adds 1/(2s²) times the expected
  squared distance from T to the ideal of J.

  * `gibbs`: Σ r_i log(r_i/a_i) ≥ −log Σ a_i for a lottery r and weights a that vanish only where r does.
  * `cost_ge`: the cost of a rule is at least −1/n times the sum of the logarithms of the expected utilities under
    its own distribution of outcomes.
  * `cost_best`: for a lottery w the rule proportional to w_i u_j(t_i) costs at most −1/n times that sum for w.
  * `prop1`: a finite lottery is a zero lottery exactly when it is the distribution of the outcome under a rule
    of least cost, among all rules with finitely many outcomes.
-/
module

public import Mathlib
public import Consent.AgreementWidth

@[expose] public section

open Finset Real

namespace AgreementWidth

variable {V : Type*} [Fintype V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inequality of Gibbs. -/
lemma gibbs {ι : Type*} [Fintype ι] {r a : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (ha : ∀ i, 0 ≤ a i) (hra : ∀ i, a i = 0 → r i = 0) :
    -log (∑ i, a i) ≤ ∑ i, r i * log (r i / a i) := by
  have hA : 0 < ∑ i, a i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => ha i) fun h => ?_
    have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 h.symm
    rw [sum_eq_zero fun i hi => hra i (h0 i hi)] at hr1
    exact zero_ne_one hr1
  set A := ∑ i, a i with hAdef
  have key : ∀ i, r i - a i / A ≤ r i * log (r i / a i) + r i * log A := fun i => by
    rcases (hr i).eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul, zero_sub, add_zero]
      exact neg_nonpos.2 (div_nonneg (ha i) hA.le)
    · have hai : 0 < a i := lt_of_le_of_ne (ha i) fun e => h.ne' (hra i e.symm)
      have h1 := log_le_sub_one_of_pos (show 0 < a i / (r i * A) by positivity)
      have h2 : log (a i / (r i * A)) = -(log (r i / a i) + log A) := by
        rw [log_div hai.ne' (by positivity), log_mul h.ne' hA.ne', log_div h.ne' hai.ne']; ring
      have h3 := mul_le_mul_of_nonneg_left h1 h.le
      rw [h2] at h3
      have h4 : r i * (a i / (r i * A) - 1) = a i / A - r i := by field_simp
      linarith
  have h := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_mul, hr1, ← hAdef, div_self hA.ne'] at h
  linarith

variable {m : ℕ}

/-- A rule: for every participant a lottery over the outcomes. -/
def IsRule (r : V → Fin m → ℝ) : Prop := ∀ j, (∀ i, 0 ≤ r j i) ∧ ∑ i, r j i = 1

/-- The distribution of the outcome if the participant is drawn uniformly. -/
noncomputable def out (r : V → Fin m → ℝ) (i : Fin m) : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ j, r j i

/-- The mutual information of the participant drawn and the outcome. -/
noncomputable def info (r : V → Fin m → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ j, ∑ i, r j i * log (r j i / out r i)

/-- The information plus 1/(2s²) times the expected squared distance to the ideal of the participant drawn. -/
noncomputable def cost (s : ℝ) (p : V → E) (t : Fin m → E) (r : V → Fin m → ℝ) : ℝ :=
  info r + 1 / (2 * s ^ 2) * ((Fintype.card V : ℝ)⁻¹ * ∑ j, ∑ i, r j i * ‖t i - p j‖ ^ 2)

omit [InnerProductSpace ℝ E] in
lemma cost_eq (s : ℝ) (p : V → E) (t : Fin m → E) (r : V → Fin m → ℝ) :
    cost s p t r = (Fintype.card V : ℝ)⁻¹ *
      ∑ j, ∑ i, (r j i * log (r j i / out r i) + r j i * (‖t i - p j‖ ^ 2 / (2 * s ^ 2))) := by
  unfold cost info
  simp only [sum_add_distrib, mul_add, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

omit [InnerProductSpace ℝ E] in
lemma log_u (s : ℝ) (q x : E) : log (u s q x) = -(‖x - q‖ ^ 2 / (2 * s ^ 2)) := by
  unfold u; rw [log_exp, neg_div]

omit [InnerProductSpace ℝ E] in
lemma u_pos' (s : ℝ) (q x : E) : 0 < u s q x := exp_pos _

lemma out_nonneg {r : V → Fin m → ℝ} (hr : IsRule r) (i : Fin m) : 0 ≤ out r i :=
  mul_nonneg (by positivity) (sum_nonneg fun j _ => (hr j).1 i)

lemma out_sum [Nonempty V] {r : V → Fin m → ℝ} (hr : IsRule r) : ∑ i, out r i = 1 := by
  unfold out
  rw [← mul_sum, sum_comm, sum_congr rfl fun j _ => (hr j).2]
  simp

lemma out_zero [Nonempty V] {r : V → Fin m → ℝ} (hr : IsRule r) {i : Fin m} (h : out r i = 0) (j : V) :
    r j i = 0 := by
  have hn : (Fintype.card V : ℝ)⁻¹ ≠ 0 := by simp
  exact (sum_eq_zero_iff_of_nonneg fun j _ => (hr j).1 i).1 ((mul_eq_zero.1 h).resolve_left hn) j
    (mem_univ j)

omit [InnerProductSpace ℝ E] in
/-- **The cost of a rule** against its own distribution of outcomes. -/
theorem cost_ge [Nonempty V] (s : ℝ) (p : V → E) (t : Fin m → E) {r : V → Fin m → ℝ} (hr : IsRule r) :
    -((Fintype.card V : ℝ)⁻¹ * nash s p (out r) t) ≤ cost s p t r := by
  rw [cost_eq, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold nash
  rw [← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  refine (gibbs (hr j).1 (hr j).2 (fun i => mul_nonneg (out_nonneg hr i) (u_pos' s (p j) (t i)).le)
    fun i hi => out_zero hr ((mul_eq_zero.1 hi).resolve_right (u_pos' _ _ _).ne') j).trans (le_of_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  rcases ((hr j).1 i).eq_or_lt with h | h
  · rw [← h]; simp
  · have ho : out r i ≠ 0 := fun e => h.ne' (out_zero hr e j)
    rw [← div_div, log_div (div_ne_zero h.ne' ho) (u_pos' _ _ _).ne', log_u]; ring

/-- The rule proportional to w_i u_j(t_i). -/
noncomputable def best (s : ℝ) (p : V → E) (w : Fin m → ℝ) (t : Fin m → E) (j : V) (i : Fin m) : ℝ :=
  w i * u s (p j) (t i) / ∑ i, w i * u s (p j) (t i)

omit [Fintype V] [InnerProductSpace ℝ E] in
lemma util_pos (s : ℝ) (q : E) {w : Fin m → ℝ} (t : Fin m → E) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    0 < ∑ i, w i * u s q (t i) := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    rw [sum_eq_zero fun i _ => le_antisymm (h i) (hw i)] at hw1
    exact zero_ne_one hw1
  exact sum_pos' (fun i _ => mul_nonneg (hw i) (u_pos' _ _ _).le) ⟨i, mem_univ i, mul_pos hi (u_pos' _ _ _)⟩

omit [Fintype V] [InnerProductSpace ℝ E] in
lemma best_rule (s : ℝ) (p : V → E) {w : Fin m → ℝ} (t : Fin m → E) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) : IsRule (best s p w t) := fun j => by
  have h := util_pos s (p j) t hw hw1
  refine ⟨fun i => div_nonneg (mul_nonneg (hw i) (u_pos' _ _ _).le) h.le, ?_⟩
  unfold best
  rw [← sum_div, div_self h.ne']

omit [InnerProductSpace ℝ E] in
/-- **The cost of that rule.** -/
theorem cost_best [Nonempty V] (s : ℝ) (p : V → E) {w : Fin m → ℝ} (t : Fin m → E) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    cost s p t (best s p w t) ≤ -((Fintype.card V : ℝ)⁻¹ * nash s p w t) := by
  have hr := best_rule s p t hw hw1
  set r := best s p w t with hrdef
  have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
  have hwr : ∀ j i, w i = 0 → r j i = 0 := fun j i h => by
    rw [hrdef]; unfold best; rw [h, zero_mul, zero_div]
  -- the distribution of the outcome against w
  have h0 : 0 ≤ ∑ i, out r i * log (out r i / w i) := by
    have := gibbs (out_nonneg hr) (out_sum hr) hw fun i h => by
      unfold out; rw [sum_eq_zero fun j _ => hwr j i h, mul_zero]
    rwa [hw1, log_one, neg_zero] at this
  have term : ∀ j i, r j i * log (r j i / out r i) + r j i * (‖t i - p j‖ ^ 2 / (2 * s ^ 2)) =
      r j i * -log (∑ i, w i * u s (p j) (t i)) - r j i * log (out r i / w i) := fun j i => by
    rcases ((hr j).1 i).eq_or_lt with h | h
    · rw [← h]; simp
    · have hwi : w i ≠ 0 := fun e => h.ne' (hwr j i e)
      have ho : out r i ≠ 0 := fun e => h.ne' (out_zero hr e j)
      have hU := (util_pos s (p j) t hw hw1).ne'
      have e : log (r j i) = log (w i) + log (u s (p j) (t i)) - log (∑ i, w i * u s (p j) (t i)) := by
        rw [hrdef]; unfold best
        rw [log_div (mul_ne_zero hwi (u_pos' _ _ _).ne') hU, log_mul hwi (u_pos' _ _ _).ne']
      rw [log_div h.ne' ho, log_div ho hwi, e, log_u]; ring
  have total : cost s p t r = -((Fintype.card V : ℝ)⁻¹ * nash s p w t) -
      ∑ i, out r i * log (out r i / w i) := by
    rw [cost_eq]
    simp only [term, sum_sub_distrib, ← sum_mul, (hr _).2, one_mul, sum_neg_distrib]
    rw [mul_sub, mul_neg]
    congr 1
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun i _ => by unfold out; rw [← sum_mul]; ring
  rw [total]; linarith

/-- A rule of least cost among all rules with finitely many outcomes. -/
def IsLeast' (s : ℝ) (p : V → E) (t : Fin m → E) (r : V → Fin m → ℝ) : Prop :=
  IsRule r ∧ ∀ (m' : ℕ) (t' : Fin m' → E) (r' : V → Fin m' → ℝ), IsRule r' → cost s p t r ≤ cost s p t' r'

omit [InnerProductSpace ℝ E] in
/-- **Proposition 1 (rate and distortion)**: the zero lotteries are the distributions of the outcome under the
rules of least cost. -/
theorem prop1 [DecidableEq V] [Nonempty V] (s : ℝ) (p : V → E) (w : Fin m → ℝ) (t : Fin m → E) :
    IsZero s p w t ↔ ∃ r, IsLeast' s p t r ∧ out r = w := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · intro h
    obtain ⟨hw, hw1, hmax⟩ := h
    refine ⟨best s p w t, ⟨best_rule s p t hw hw1, fun m' t' r' hr' => ?_⟩, ?_⟩
    · refine (cost_best s p t hw hw1).trans (le_trans (neg_le_neg ?_) (cost_ge s p t' hr'))
      exact mul_le_mul_of_nonneg_left (hmax m' (out r') t' (out_nonneg hr') (out_sum hr')) (by positivity)
    · funext i
      rcases (hw i).eq_or_lt with hi | hi
      · unfold out best; rw [← hi]; simp
      · have hc := zero_cond_eq ⟨hw, hw1, hmax⟩ i hi
        unfold out best
        have e : ∑ j, w i * u s (p j) (t i) / ∑ i, w i * u s (p j) (t i) =
            w i * ∑ j, u s (p j) (t i) / eu s (p j) w t := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by unfold eu; rw [mul_div_assoc]
        rw [e, hc]; field_simp
  · rintro ⟨r, ⟨hr, hmin⟩, rfl⟩
    refine ⟨out_nonneg hr, out_sum hr, fun m' w' t' hw' hw1' => ?_⟩
    have h1 := (cost_ge s p t hr).trans ((hmin m' t' _ (best_rule s p t' hw' hw1')).trans
      (cost_best s p t' hw' hw1'))
    exact le_of_mul_le_mul_left (neg_le_neg_iff.1 h1) (inv_pos.2 hn)

end AgreementWidth
