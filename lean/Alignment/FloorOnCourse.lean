/-
  *Who Can Compute Whom* (`notes/alignment/who-computes-whom.md`), Corollary 2 and Propositions 4
  and 6, on `Alignment/WhoComputesWhom.lean`.

  Setting. `u a c` is what participant i has from its action a when the others together choose c, with
  values in [0, 1]. A rule without draws is a function of the history, the list of what was chosen
  so far; `hist ρ o t` is the history before stage t when i follows ρ and the others follow o.

  * `Secures u v`: some lottery secures v in the mean against every c. `IsFloor u v`: v is the most
    that a lottery secures, the floor; `exists_floor`: there is one.
  * `cor2_best`, `cor2`: **Corollary 2**. Under the rule of weights the mean over the first T stages is
    at least the mean of any single action, and at least the floor, less √(log m / (2T)), whatever
    the others do. The step from the actions to the floor is the easy half of the minimax theorem:
    a lottery that secures v has the mean v against the frequencies of the others' choices, so some
    action has it.
  * `prop4a`, `prop4b`, `prop4c`: **Proposition 4**. Others who run a rule without draws hold it to its
    pure floor w; the rule of weights holds the floor against every conduct; and where i holds the
    mean v − ε against others who answer a forecast with what is worst for i, the forecast is right
    at most at the share (1 − v + ε)/(1 − w) of the stages, which is below 1 for ε < v − w
    (`share_lt_one`).
  * `first`, `follow`, `prop6`: **Proposition 6**. If the others follow the rule at place k of a list,
    counted from 0, then i, who answers the first rule of the list that has agreed so far, misses
    the best answer at most at k stages. `best_ge_floor`: the best answer earns at least the floor.

  Not here: that the rule of Proposition 6 can be computed by one who can run the list, and the
  statements on what is drawn as against the lotteries.
-/
module

public import Mathlib
public import Alignment.WhoComputesWhom

@[expose] public section

open Finset Real

namespace FloorOnCourse

open WhoComputesWhom

variable {A C : Type*}

/-! ### The floor -/

/-- Some lottery secures v in the mean, whatever the others choose. -/
def Secures [Fintype A] (u : A → C → ℝ) (v : ℝ) : Prop :=
  ∃ p : A → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ c, v ≤ ∑ a, p a * u a c

/-- The floor: the most that a lottery secures. -/
def IsFloor [Fintype A] (u : A → C → ℝ) (v : ℝ) : Prop :=
  Secures u v ∧ ∀ v', Secures u v' → v' ≤ v

theorem exists_floor [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] (u : A → C → ℝ) :
    ∃ v, IsFloor u v := by
  classical
  let f : (A → ℝ) → ℝ := fun p => univ.inf' univ_nonempty fun c => ∑ a, p a * u a c
  let P : Set (A → ℝ) := {p | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}
  have hP : IsCompact P := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : A => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ fun p hp a _ =>
        ⟨hp.1 a, hp.2 ▸ single_le_sum (fun b _ => hp.1 b) (mem_univ a)⟩
    have : P = (⋂ a, {p : A → ℝ | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by ext; simp [P]
    rw [this]
    exact (isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  have hf : Continuous f :=
    Continuous.finset_inf'_apply univ_nonempty fun c _ => by fun_prop
  obtain ⟨p, hp, hmax⟩ := hP.exists_isMaxOn
    ⟨Pi.single (Classical.arbitrary A) 1, fun a => by
      by_cases h : a = Classical.arbitrary A
      · rw [h]; simp
      · simp [h], by simp⟩ hf.continuousOn
  refine ⟨f p, ⟨p, hp.1, hp.2, fun c => inf'_le _ (mem_univ c)⟩, ?_⟩
  rintro v' ⟨q, q0, q1, hq⟩
  exact (le_inf' _ _ fun c _ => hq c).trans (isMaxOn_iff.1 hmax q ⟨q0, q1⟩)

/-- Against any choice of the others some action earns at least what a lottery secures. -/
theorem best_ge_floor [Fintype A] {u : A → C → ℝ} {v : ℝ} (hv : Secures u v) (c : C) :
    ∃ a, v ≤ u a c := by
  obtain ⟨p, p0, p1, hp⟩ := hv
  by_contra hno
  push Not at hno
  have h1 : ∑ a, p a * u a c ≤ ∑ a, p a * v :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hno a).le (p0 a)
  have h2 : ∑ a, p a * (v - u a c) = 0 := by
    have : ∑ a, p a * (v - u a c) = ∑ a, p a * v - ∑ a, p a * u a c := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
    rw [this, ← sum_mul, p1]
    rw [← sum_mul, p1] at h1
    linarith [hp c]
  have h3 := (sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (p0 a) (sub_nonneg.2 (hno a).le)).1 h2
  have : ∑ a, p a = 0 := sum_eq_zero fun a ha =>
    (mul_eq_zero.1 (h3 a ha)).resolve_right (sub_pos.2 (hno a)).ne'
  rw [p1] at this
  exact one_ne_zero this

/-! ### Corollary 2 -/

section Cor2

variable [Fintype A] [Nonempty A]

/-- **Corollary 2**, the second statement: the mean under the rule of weights is at least what any
    single action would have earned on average, less √(log m / (2T)). -/
theorem cor2_best (hA : 1 < Fintype.card A) {T : ℕ} (hT : 0 < T) {u : A → C → ℝ}
    (hu : ∀ a c, 0 ≤ u a c ∧ u a c ≤ 1) (c : ℕ → C) (a : A) :
    (∑ t ∈ range T, u a (c t)) / T - √(log (Fintype.card A) / (2 * T)) ≤
      (∑ t ∈ range T, gain (√(8 * log (Fintype.card A) / T)) (fun t a => u a (c t)) t) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h := prop1_tuned hA hT (fun t a => u a (c t)) (fun t a => hu a (c t)) a
  have e : √(T * log (Fintype.card A) / 2) = √(log (Fintype.card A) / (2 * T)) * T := by
    rw [← sqrt_sq hT'.le, ← sqrt_mul' _ (sq_nonneg _), sqrt_sq hT'.le]
    congr 1
    field_simp
  rw [e] at h
  rw [le_div_iff₀ hT', sub_mul, div_mul_cancel₀ _ hT'.ne']
  exact h

/-- **Corollary 2 (a floor along the course).** -/
theorem cor2 (hA : 1 < Fintype.card A) {T : ℕ} (hT : 0 < T) {u : A → C → ℝ}
    (hu : ∀ a c, 0 ≤ u a c ∧ u a c ≤ 1) (c : ℕ → C) {v : ℝ} (hv : Secures u v) :
    v - √(log (Fintype.card A) / (2 * T)) ≤
      (∑ t ∈ range T, gain (√(8 * log (Fintype.card A) / T)) (fun t a => u a (c t)) t) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨p, p0, p1, hp⟩ := hv
  -- the means of the actions against the frequencies of the others' choices
  obtain ⟨a, ha⟩ := best_ge_floor (u := fun a (_ : Unit) => (∑ t ∈ range T, u a (c t)) / T) (v := v)
    ⟨p, p0, p1, fun _ => by
      have e : ∑ a, p a * ((∑ t ∈ range T, u a (c t)) / T) =
          (∑ t ∈ range T, ∑ a, p a * u a (c t)) / T := by
        rw [sum_comm, sum_div]
        exact sum_congr rfl fun a _ => by rw [← mul_sum]; ring
      rw [e, le_div_iff₀ hT']
      calc v * T = ∑ _t ∈ range T, v := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun t _ => hp (c t)⟩ ()
  linarith [cor2_best hA hT hu c a]

end Cor2

/-! ### The course of two rules -/

/-- The history before stage t when i follows ρ and the others follow o. -/
def hist (ρ : List (A × C) → A) (o : List (A × C) → C) : ℕ → List (A × C)
  | 0 => []
  | t + 1 => hist ρ o t ++ [(ρ (hist ρ o t), o (hist ρ o t))]

lemma hist_length (ρ : List (A × C) → A) (o : List (A × C) → C) (t : ℕ) :
    (hist ρ o t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [hist, ih]

section Prop4

variable [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]

/-- The pure floor: the most that one action secures. -/
noncomputable def pureFloor (u : A → C → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun a => univ.inf' univ_nonempty (u a)

/-- **Proposition 4 (a).** Against a rule without draws the others, who can run it, have a conduct that
    holds it to its pure floor. -/
theorem prop4a (u : A → C → ℝ) (ρ : List (A × C) → A) :
    ∃ o : List (A × C) → C, ∀ T, ∑ t ∈ range T, u (ρ (hist ρ o t)) (o (hist ρ o t)) ≤
      T * pureFloor u := by
  choose worst hworst using fun a => Finite.exists_min (u a)
  exact ⟨fun h => worst (ρ h), fun T =>
    prop3_no_draws u worst hworst (fun t => ρ (hist ρ (fun h => worst (ρ h)) t)) T⟩

omit [Fintype C] [Nonempty C] in
/-- **Proposition 4 (b).** The rule of weights holds the floor against every conduct of the others. -/
theorem prop4b (hA : 1 < Fintype.card A) {u : A → C → ℝ} (hu : ∀ a c, 0 ≤ u a c ∧ u a c ≤ 1) {v : ℝ}
    (hv : IsFloor u v) {T : ℕ} (hT : 0 < T) (c : ℕ → C) :
    v - √(log (Fintype.card A) / (2 * T)) ≤
      (∑ t ∈ range T, gain (√(8 * log (Fintype.card A) / T)) (fun t a => u a (c t)) t) / T :=
  cor2 hA hT hu c hv.1

/-- **Proposition 4 (c).** Let the others answer the forecast f with what is worst for i, and let ρ be
    anything that i does. If i holds the mean v − ε over T stages, the share of the stages at which
    the forecast is right is at most (1 − v + ε)/(1 − w). -/
theorem prop4c [DecidableEq A] {u : A → C → ℝ} (hu : ∀ a c, u a c ≤ 1) (hw : pureFloor u < 1)
    (f : List (A × C) → A) : ∃ o : List (A × C) → C, ∀ (ρ : List (A × C) → A) (v ε : ℝ) (T : ℕ),
      0 < T → T * (v - ε) ≤ ∑ t ∈ range T, u (ρ (hist ρ o t)) (o (hist ρ o t)) →
        (((range T).filter fun t => f (hist ρ o t) = ρ (hist ρ o t)).card : ℝ) / T ≤
          (1 - v + ε) / (1 - pureFloor u) := by
  choose worst hworst using fun a => Finite.exists_min (u a)
  refine ⟨fun h => worst (f h), fun ρ v ε T hT hm => ?_⟩
  set H := hist ρ fun h => worst (f h)
  exact prop3_share (fun t => ρ (H t)) (fun t => f (H t)) (fun t => u (ρ (H t)) (worst (f (H t)))) hw
    (fun t => hu _ _) (fun t ht => prop3_worst u worst hworst (fun t => ρ (H t)) (fun t => f (H t)) t ht)
    hT hm

omit [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] in
/-- The share is below one when ε is less than the distance of the two floors. -/
theorem share_lt_one {v w ε : ℝ} (hw : w < 1) (hε : ε < v - w) : (1 - v + ε) / (1 - w) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

end Prop4

/-! ### Proposition 6 -/

section Prop6

/-- The rule r of the others agrees with the history h at all its stages. -/
def Agree (r : List (A × C) → C) (h : List (A × C)) : Prop :=
  ∀ h' x, h' ++ [x] <+: h → x.2 = r h'

lemma agree_of_append {r : List (A × C) → C} {h : List (A × C)} {x : A × C}
    (H : Agree r (h ++ [x])) : Agree r h ∧ x.2 = r h :=
  ⟨fun h' y hy => H h' y (hy.trans (List.prefix_append _ _)), H h x (List.prefix_refl _)⟩

lemma agree_hist (ρ : List (A × C) → A) (o : List (A × C) → C) (t : ℕ) :
    Agree o (hist ρ o t) := by
  induction t with
  | zero =>
    intro h' x hx
    have := hx.length_le
    simp [hist] at this
  | succ t ih =>
    intro h' x hx
    rw [hist, List.prefix_concat_iff] at hx
    rcases hx with hx | hx
    · obtain ⟨rfl, rfl⟩ := List.append_inj' hx rfl |>.imp id fun h => List.singleton_inj.1 h
      rfl
    · exact ih h' x hx

open Classical in
/-- The place of the first rule of the list that agrees with the history. -/
noncomputable def first (L : ℕ → List (A × C) → C) (h : List (A × C)) : ℕ :=
  if H : ∃ j, Agree (L j) h then Nat.find H else 0

lemma first_spec {L : ℕ → List (A × C) → C} {h : List (A × C)} {k : ℕ} (hk : Agree (L k) h) :
    Agree (L (first L h)) h ∧ ∀ j, Agree (L j) h → first L h ≤ j := by
  classical
  have H : ∃ j, Agree (L j) h := ⟨k, hk⟩
  have e : first L h = Nat.find H := by
    unfold first
    exact dite_eq_left H
  rw [e]
  exact ⟨Nat.find_spec H, fun j hj => Nat.find_min' H hj⟩

/-- The rule of i: answer the first rule that has agreed so far. -/
noncomputable def follow (best : C → A) (L : ℕ → List (A × C) → C) (h : List (A × C)) : A :=
  best (L (first L h) h)

/-- **Proposition 6.** Let the others follow the rule at place k of the list, counted from 0. Then at
    all but at most k stages the action of i is a best answer to what the others do there. -/
theorem prop6 {u : A → C → ℝ} {best : C → A} (hbest : ∀ c a, u a c ≤ u (best c) c)
    (L : ℕ → List (A × C) → C) (k T : ℕ) [DecidablePred fun t =>
      ¬∀ a, u a (L k (hist (follow best L) (L k) t)) ≤
        u (follow best L (hist (follow best L) (L k) t)) (L k (hist (follow best L) (L k) t))] :
    ((range T).filter fun t => ¬∀ a, u a (L k (hist (follow best L) (L k) t)) ≤
      u (follow best L (hist (follow best L) (L k) t)) (L k (hist (follow best L) (L k) t))).card ≤
        k := by
  set H := hist (follow best L) (L k) with hH
  have hk : ∀ t, Agree (L k) (H t) := fun t => agree_hist _ _ t
  have hcount : ((range T).filter fun t => ¬∀ a, u a (L k (H t)) ≤
      u (follow best L (H t)) (L k (H t))).card ≤ first L (H T) := by
    induction T with
    | zero => simp
    | succ T ih =>
      have hs := (first_spec (hk (T + 1))).1
      have hstep : H (T + 1) = H T ++ [(follow best L (H T), L k (H T))] := rfl
      rw [hstep] at hs
      obtain ⟨h1, h2⟩ := agree_of_append hs
      rw [← hstep] at h1 h2
      have hmono := (first_spec (hk T)).2 _ h1
      rw [range_add_one, filter_insert]
      split_ifs with hmiss
      · exact ih.trans hmono
      · -- a miss strikes the rule that was followed
        refine (card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt ih ?_))
        refine lt_of_le_of_ne hmono fun he => hmiss fun a => ?_
        rw [← he] at h2
        have : follow best L (H T) = best (L k (H T)) := by rw [follow, ← h2]
        rw [this]
        exact hbest _ a
  convert hcount.trans ((first_spec (hk T)).2 k (hk T))

end Prop6

end FloorOnCourse
