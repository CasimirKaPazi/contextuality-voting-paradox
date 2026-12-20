/-
  Rules that give lotteries on electorates and agendas: *Electorates and Agendas*
  (`notes/consistency/two-directions.md`, Section 4a, Theorem 2).

  With four or more alternatives the rules that are faithful and satisfy both conditions in full are those that
  draw a voter, with weights in proportion across electorates, and take the first alternative of that
  voter. The theorem of Pattanaik and Peleg (1986, Theorem 4.11) is a hypothesis (`PattanaikPeleg`): it
  gives the weights on every agenda except the whole set of alternatives.

  * `pareto`, `regular`: the conditions give the assumptions of the cited theorem.
  * `proportional`: the weights are in proportion, by agendas of three alternatives.
  * `whole`: the step to the whole set of alternatives, by induction on the number of voters. The chances c and
    the weights W of the alternatives satisfy c x · W y = c y · W x, and adding over y gives c = W.
  * `theorem2`: the characterisation in both directions.
-/
module

public import Mathlib
public import Consistency.WeightsAcrossElectorates

@[expose] public section

open Finset WeightsAcrossElectorates

namespace LotteriesBothDirections

variable {V : Type*} [DecidableEq V] {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

open Classical in
/-- The chance of x when voter i of N is drawn with chance w i. -/
noncomputable def draw (w : V → ℝ) (N : Finset V) (B : Finset A) (P : V → A ≃ Fin (m + 3)) (x : A) : ℝ :=
  ∑ i ∈ N, w i * if First (P i) B x then 1 else 0

open Classical in
/-- A faithful rule that gives lotteries, with both conditions in full. -/
structure BothFull (f : Finset V → Finset A → (V → A ≃ Fin (m + 3)) → A → ℝ) : Prop where
  restrict : ∀ N B P P', (∀ i ∈ N, Agree (P i) (P' i) B) → f N B P = f N B P'
  faithful : ∀ i B P x, First (P i) B x → ∀ a, f {i} B P a = sure x a
  between : ∀ N₁ N₂ B P, N₁.Nonempty → N₂.Nonempty → B.Nonempty → Disjoint N₁ N₂ →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ a, f (N₁ ∪ N₂) B P a = t * f N₁ B P a + (1 - t) * f N₂ B P a
  rankings : ∀ N P, N.Nonempty → ∃ μ : (A ≃ Fin (m + 3)) → ℝ, (∀ R, 0 ≤ μ R) ∧ ∑ R, μ R = 1 ∧
    ∀ B : Finset A, B.Nonempty → ∀ x, f N B P x = ∑ R, μ R * if First R B x then 1 else 0

/-- **The theorem of Pattanaik and Peleg** for the electorate N, as a hypothesis: lotteries on agendas that
depend on the rankings of the agenda only, give no chance to an alternative to which all prefer another, and
whose chances do not rise with the agenda, draw a voter with fixed chances on every agenda but the whole. -/
def PattanaikPeleg (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) (N : Finset V) : Prop :=
  ∀ g : Finset A → (V → A ≃ Fin (m + 3)) → A → ℝ,
    (∀ B P, B.Nonempty → (∀ x, 0 ≤ g B P x) ∧ ∑ x, g B P x = 1 ∧ ∀ x, x ∉ B → g B P x = 0) →
    (∀ B P P', (∀ i ∈ N, Agree (P i) (P' i) B) → g B P = g B P') →
    (∀ B P, ∀ x ∈ B, ∀ y ∈ B, (∀ i ∈ N, P i y < P i x) → g B P x = 0) →
    (∀ B B' P, B' ⊆ B → ∀ x ∈ B', g B P x ≤ g B' P x) →
    ∃ w : V → ℝ, (∀ i ∈ N, 0 ≤ w i) ∧ ∑ i ∈ N, w i = 1 ∧
      ∀ B P, B.Nonempty → B ≠ univ → ∀ x, g B P x = draw w N B P x

/-! ### The assumptions of the cited theorem -/

omit [Fintype A] [DecidableEq A] in
lemma exists_first (R : A ≃ Fin (m + 3)) {B : Finset A} (hB : B.Nonempty) : ∃ x, First R B x := by
  obtain ⟨x, hx, h⟩ := exists_min_image B R hB
  exact ⟨x, hx, h⟩

omit [DecidableEq A] in
open Classical in
lemma sum_first (R : A ≃ Fin (m + 3)) {B : Finset A} (hB : B.Nonempty) :
    ∑ x, (if First R B x then (1 : ℝ) else 0) = 1 := by
  obtain ⟨x, hx⟩ := exists_first R hB
  rw [sum_eq_single x (fun y _ hy => ite_eq_right fun h => hy (first_unique h hx))
    (fun h => absurd (mem_univ x) h), ite_eq_left hx]

variable {f : Finset V → Finset A → (V → A ≃ Fin (m + 3)) → A → ℝ}

/-- The values are lotteries on the agenda. -/
lemma lottery (hf : BothFull f) {N : Finset V} (hN : N.Nonempty) {B : Finset A} (hB : B.Nonempty)
    (P : V → A ≃ Fin (m + 3)) :
    (∀ x, 0 ≤ f N B P x) ∧ ∑ x, f N B P x = 1 ∧ ∀ x, x ∉ B → f N B P x = 0 := by
  classical
  obtain ⟨μ, h0, h1, h⟩ := hf.rankings N P hN
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · rw [h B hB]
    exact sum_nonneg fun R _ => mul_nonneg (h0 R) (by split_ifs <;> norm_num)
  · simp only [h B hB]
    rw [sum_comm]
    exact (sum_congr rfl fun R _ => by rw [← mul_sum, sum_first R hB, mul_one]).trans h1
  · rw [h B hB]
    exact sum_eq_zero fun R _ => by rw [ite_eq_right fun h' => hx h'.1, mul_zero]

/-- No chance for an alternative that nobody has first. -/
theorem pareto (hf : BothFull f) {N : Finset V} (hN : N.Nonempty) {B : Finset A} (hB : B.Nonempty)
    (P : V → A ≃ Fin (m + 3)) {x : A} (h : ∀ i ∈ N, ¬ First (P i) B x) : f N B P x = 0 := by
  induction hN using Finset.Nonempty.cons_induction with
  | singleton i =>
    obtain ⟨y, hy⟩ := exists_first (P i) hB
    rw [hf.faithful i B P y hy]
    exact ite_eq_right fun e => h i (by simp) (by rw [e]; exact hy)
  | cons i N hi hN ih =>
    obtain ⟨t, -, -, ht⟩ := hf.between {i} N B P (singleton_nonempty i) hN hB
      (disjoint_singleton_left.2 hi)
    obtain ⟨y, hy⟩ := exists_first (P i) hB
    have e1 : f {i} B P x = 0 := by
      rw [hf.faithful i B P y hy]
      exact ite_eq_right fun e => h i (by simp) (by rw [e]; exact hy)
    rw [cons_eq_insert, insert_eq, ht, e1, ih fun j hj => h j (by simp [hj])]
    ring

/-- A chance does not rise when the agenda grows. -/
theorem regular (hf : BothFull f) {N : Finset V} (hN : N.Nonempty) {B B' : Finset A} (hsub : B' ⊆ B)
    (P : V → A ≃ Fin (m + 3)) {x : A} (hx : x ∈ B') : f N B P x ≤ f N B' P x := by
  classical
  obtain ⟨μ, h0, -, h⟩ := hf.rankings N P hN
  rw [h B ⟨x, hsub hx⟩, h B' ⟨x, hx⟩]
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (h0 R)
  by_cases h1 : First R B x
  · rw [ite_eq_left h1, ite_eq_left (show First R B' x from ⟨hx, fun y hy => h1.2 y (hsub hy)⟩)]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-- The weights on every agenda but the whole. -/
theorem weights (hf : BothFull f) {N : Finset V} (hN : N.Nonempty)
    (hPP : PattanaikPeleg A m N) : ∃ w : V → ℝ, (∀ i ∈ N, 0 ≤ w i) ∧ ∑ i ∈ N, w i = 1 ∧
      ∀ B P, B.Nonempty → B ≠ univ → ∀ x, f N B P x = draw w N B P x :=
  hPP (f N) (fun _ P hB => lottery hf hN hB P) (fun B P P' h => hf.restrict N B P P' h)
    (fun _ P x hx y hy h => pareto hf hN ⟨x, hx⟩ P fun i hi h' =>
      absurd (h i hi) (not_lt.2 (h'.2 y hy)))
    (fun _ _ P hsub _ hx => regular hf hN hsub P hx)

/-! ### The weights are in proportion -/

omit [DecidableEq V] [Fintype A] in
open Classical in
/-- With given first alternatives the draw is the one of `WeightsAcrossElectorates.drawn`. -/
lemma draw_eq (w : Finset V → V → ℝ) (N : Finset V) {B : Finset A} {P : V → A ≃ Fin (m + 3)}
    {top : V → A} (h : ∀ i, First (P i) B (top i)) (x : A) :
    draw (w N) N B P x = drawn w N top x := by
  unfold draw drawn
  refine sum_congr rfl fun i _ => ?_
  congr 1
  exact if_congr ⟨fun h' => first_unique (h i) h', fun e => e ▸ h i⟩ rfl rfl

theorem proportional (hf : BothFull f) (R₀ : A ≃ Fin (m + 3)) (hm : 1 ≤ m) {w : Finset V → V → ℝ}
    (h0 : ∀ N, ∀ i ∈ N, 0 ≤ w N i) (h1 : ∀ N : Finset V, N.Nonempty → ∑ i ∈ N, w N i = 1)
    (hw : ∀ N : Finset V, N.Nonempty → ∀ B P, B.Nonempty → B ≠ univ → ∀ x,
      f N B P x = draw (w N) N B P x) : TwoDirectionsLotteries.Proportional w := by
  classical
  let a : Fin 3 → A := fun k => R₀.symm ⟨k.1, by omega⟩
  have ha : Function.Injective a := fun j k h => by
    have := R₀.symm.injective h
    simpa [Fin.ext_iff] using this
  let B : Finset A := univ.image a
  have haB : ∀ k, a k ∈ B := fun k => mem_image_of_mem a (mem_univ k)
  have hB : B ≠ univ := fun h => by
    have h2 : B.card = 3 := by rw [card_image_of_injective _ ha]; rfl
    rw [h, card_univ, Fintype.card_congr R₀, Fintype.card_fin] at h2
    omega
  refine (between_iff (A := Fin 3) h0 h1 (x := 0) (y := 1) (z := 2) (by decide) (by decide)
    (by decide)).1 fun N₁ N₂ hn1 hn2 hd top => ?_
  have hR : ∀ i, ∃ R : A ≃ Fin (m + 3), R (a (top i)) = ⟨0, by omega⟩ := fun i =>
    (move R₀ (a (top i)) _).imp fun _ h => h.1
  choose P hP using hR
  have hfirst : ∀ i, First (P i) B (a (top i)) := fun i =>
    ⟨haB _, fun y _ => by rw [hP i]; exact Fin.mk_le_of_le_val (Nat.zero_le _)⟩
  have e : ∀ N : Finset V, N.Nonempty → ∀ k, f N B P (a k) = drawn w N top k := fun N hN k => by
    rw [hw N hN B P ⟨_, haB 0⟩ hB, draw_eq w N hfirst]
    unfold drawn
    exact sum_congr rfl fun i _ => by
      congr 1; exact if_congr ha.eq_iff rfl rfl
  obtain ⟨t, t0, t1, ht⟩ := hf.between N₁ N₂ B P hn1 hn2 ⟨_, haB 0⟩ hd
  exact ⟨t, t0, t1, fun k => by
    rw [← e _ (hn1.mono subset_union_left), ← e _ hn1, ← e _ hn2, ht]⟩

/-! ### The whole set of alternatives -/

/-- **The step to the whole set of alternatives.** -/
theorem whole (hf : BothFull f) (R₀ : A ≃ Fin (m + 3)) {w : Finset V → V → ℝ}
    (h0 : ∀ N, ∀ i ∈ N, 0 ≤ w N i) (h1 : ∀ N : Finset V, N.Nonempty → ∑ i ∈ N, w N i = 1)
    (hw : ∀ N : Finset V, N.Nonempty → ∀ B P, B.Nonempty → B ≠ univ → ∀ x,
      f N B P x = draw (w N) N B P x) (hprop : TwoDirectionsLotteries.Proportional w)
    (P : V → A ≃ Fin (m + 3)) :
    ∀ (n : ℕ) (N : Finset V), N.card = n → N.Nonempty → ∀ x, f N univ P x = draw (w N) N univ P x := by
  classical
  have hne : (univ : Finset A).Nonempty := ⟨R₀.symm ⟨0, by omega⟩, mem_univ _⟩
  choose top htop using fun i => exists_first (P i) hne
  have third : ∀ x y : A, ∃ z, z ≠ x ∧ z ≠ y := fun x y => by
    have hc : ({x, y} : Finset A).card < (univ : Finset A).card := by
      rw [card_univ, Fintype.card_congr R₀, Fintype.card_fin]
      exact (card_le_two).trans_lt (by omega)
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card hc
    simp only [mem_insert, mem_singleton, not_or] at hz
    exact ⟨z, hz⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hcard hN
  obtain ⟨c0, c1, -⟩ := lottery hf hN hne P
  set c := f N univ P with hc
  -- the weight of an alternative
  let W : A → ℝ := fun x => ∑ i ∈ N, w N i * if top i = x then 1 else 0
  have hW : ∀ x, draw (w N) N univ P x = W x := fun x => draw_eq w N htop x
  have W0 : ∀ x, 0 ≤ W x := fun x => sum_nonneg fun i hi =>
    mul_nonneg (h0 N i hi) (by split_ifs <;> norm_num)
  have W1 : ∑ x, W x = 1 := by
    rw [sum_comm]
    exact (sum_congr rfl fun i _ => by rw [← mul_sum]; simp).trans (h1 N hN)
  have voter : ∀ x, 0 < W x → ∃ k ∈ N, top k = x := fun x hx => by
    by_contra h
    push Not at h
    exact hx.ne' (sum_eq_zero fun i hi => by rw [ite_eq_right (h i hi), mul_zero])
  -- an upper bound by a smaller agenda
  have upper : ∀ (B : Finset A), B ≠ univ → ∀ x ∈ B, (∀ i ∈ N, top i ≠ x → First (P i) B x →
      w N i = 0) → c x ≤ W x := by
    intro B hB x hx h
    refine (regular hf hN (subset_univ B) P hx).trans ?_
    rw [hw N hN B P ⟨x, hx⟩ hB]
    refine sum_le_sum fun i hi => ?_
    by_cases ht : top i = x
    · rw [ite_eq_left ht]
      exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (h0 N i hi)
    · rw [ite_eq_right ht, mul_zero]
      by_cases hF : First (P i) B x
      · rw [h i hi ht hF, zero_mul]
      · rw [ite_eq_right hF, mul_zero]
  -- it is enough to compare one way, since both add up to 1
  have enough : (∀ x, c x ≤ W x) → ∀ x, c x = W x := fun h x =>
    (sum_eq_sum_iff_of_le fun y _ => h y).1 (c1.trans W1.symm) x (mem_univ x)
  intro x
  rw [hW]
  by_cases hsure : ∃ k ∈ N, w N k = 1
  · -- one voter has all the weight
    obtain ⟨k, hk, hk1⟩ := hsure
    have others : ∀ i ∈ N, i ≠ k → w N i = 0 := fun i hi hik => by
      have hs := h1 N hN
      rw [← add_sum_erase N _ hk, hk1] at hs
      exact (sum_eq_zero_iff_of_nonneg fun j hj => h0 N j (mem_of_mem_erase hj)).1
        (by linarith) i (mem_erase.2 ⟨hik, hi⟩)
    refine enough (fun u => ?_) x
    by_cases hu : u = top k
    · have : W u = 1 := by
        change ∑ i ∈ N, _ = _
        rw [sum_eq_single k (fun i hi hik => by rw [others i hi hik, zero_mul])
          (fun h => absurd hk h), hk1, hu, ite_eq_left rfl, mul_one]
      rw [this, ← c1]
      exact single_le_sum (fun y _ => c0 y) (mem_univ u)
    · obtain ⟨y, hyu, hyk⟩ := third u (top k)
      refine upper (univ.erase y) (fun h => by
        have := mem_univ y; rw [← h] at this; simp at this) u (by simp [Ne.symm hyu])
        fun i hi _ hF => ?_
      by_cases hik : i = k
      · subst hik
        have h2 := hF.2 (top i) (by simp [Ne.symm hyk])
        exact absurd ((P i).injective (le_antisymm h2 ((htop i).2 u (mem_univ u)))) hu
      · exact others i hi hik
  · push Not at hsure
    have lt1 : ∀ k ∈ N, w N k < 1 := fun k hk => lt_of_le_of_ne
      (by rw [← h1 N hN]; exact single_le_sum (fun j hj => h0 N j hj) hk) (hsure k hk)
    -- one voter against the others
    have split : ∀ k ∈ N, ∃ τ : ℝ, ∀ u, u ≠ top k → c u = τ * W u := by
      intro k hk
      have hrest : (N.erase k).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        have hs := h1 N hN
        rw [← add_sum_erase N _ hk, h, sum_empty, add_zero] at hs
        exact hsure k hk hs
      obtain ⟨t, -, -, ht⟩ := hf.between {k} (N.erase k) univ P (singleton_nonempty k) hrest hne
        (disjoint_singleton_left.2 (notMem_erase k N))
      rw [← insert_eq, insert_erase hk] at ht
      have hs : ∑ j ∈ N.erase k, w N j = 1 - w N k := by
        have := h1 N hN
        rw [← add_sum_erase N _ hk] at this
        linarith
      have hpos : 0 < 1 - w N k := by linarith [lt1 k hk]
      refine ⟨(1 - t) / (1 - w N k), fun u hu => ?_⟩
      rw [hc, ht, hf.faithful k univ P _ (htop k), show sure (top k) u = 0 from ite_eq_right hu,
        ih _ (by rw [← hcard]; exact card_erase_lt_of_mem hk) _ rfl hrest,
        draw_eq w _ htop]
      have e : W u = (1 - w N k) * drawn w (N.erase k) top u := by
        change ∑ i ∈ N, _ = _
        rw [← add_sum_erase N _ hk, ite_eq_right (Ne.symm hu), mul_zero, zero_add]
        unfold drawn
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by
          rw [hprop N _ (erase_subset k N) i hi, hs, mul_assoc]
      rw [e]
      field_simp
      ring
    have zero : ∀ u, W u = 0 → c u = 0 := fun u hu => by
      obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, 0 < W v := by
        by_contra h
        push Not at h
        have := sum_nonpos h
        linarith
      obtain ⟨k, hk, hkv⟩ := voter v hv
      obtain ⟨τ, hτ⟩ := split k hk
      rw [hτ u (fun e => by rw [e, hkv] at hu; exact hv.ne' hu), hu, mul_zero]
    have cross : ∀ u v, c u * W v = c v * W u := by
      intro u v
      by_cases huv : u = v
      · rw [huv]
      rcases (W0 u).eq_or_lt with hu | hu
      · rw [zero u hu.symm, ← hu, zero_mul, mul_zero]
      rcases (W0 v).eq_or_lt with hv | hv
      · rw [zero v hv.symm, ← hv, zero_mul, mul_zero]
      by_cases h3 : ∃ z, z ≠ u ∧ z ≠ v ∧ 0 < W z
      · obtain ⟨z, hzu, hzv, hz⟩ := h3
        obtain ⟨k, hk, hkz⟩ := voter z hz
        obtain ⟨τ, hτ⟩ := split k hk
        rw [hτ u (by rw [hkz]; exact hzu.symm), hτ v (by rw [hkz]; exact hzv.symm)]
        ring
      · -- only u and v have weight
        push Not at h3
        have hB : ({u, v} : Finset A) ≠ univ := fun h => by
          obtain ⟨z, hzu, hzv⟩ := third u v
          have := mem_univ z
          rw [← h] at this
          simp [hzu, hzv] at this
        have nobody : ∀ i ∈ N, top i ≠ u → top i ≠ v → w N i = 0 := fun i hi h1' h2' => by
          have hz := le_antisymm (h3 (top i) h1' h2') (W0 _)
          have := (sum_eq_zero_iff_of_nonneg fun j hj =>
            mul_nonneg (h0 N j hj) (by split_ifs <;> norm_num)).1 hz i hi
          simpa using this
        have second : ∀ {i : V} {p q : A}, top i = p → p ∈ ({u, v} : Finset A) → q ≠ p →
            ¬ First (P i) {u, v} q := fun hp hpB hqp hF =>
          hqp ((P _).injective (le_antisymm (hF.2 _ hpB)
            (by rw [← hp]; exact (htop _).2 _ (mem_univ _))))
        have all : ∀ y, c y ≤ W y := fun y => by
          by_cases hyu : y = u
          · subst hyu
            refine upper _ hB y (by simp) fun i hi h2 hF => ?_
            by_cases h4 : top i = v
            · exact absurd hF (second h4 (by simp) huv)
            · exact nobody i hi h2 h4
          by_cases hyv : y = v
          · subst hyv
            refine upper _ hB y (by simp) fun i hi h2 hF => ?_
            by_cases h4 : top i = u
            · exact absurd hF (second h4 (by simp) (Ne.symm huv))
            · exact nobody i hi h4 h2
          · have hz := le_antisymm (h3 y hyu hyv) (W0 _)
            rw [zero y hz, hz]
        rw [enough all u, enough all v]; ring
    calc c x = ∑ y, c x * W y := by rw [← mul_sum, W1, mul_one]
      _ = ∑ y, c y * W x := sum_congr rfl fun y _ => cross x y
      _ = W x := by rw [← sum_mul, c1, one_mul]

/-- **Theorem 2.** With four or more alternatives, and with the theorem of Pattanaik and Peleg, a rule that gives
lotteries is faithful and satisfies both conditions in full exactly when it draws a voter with weights in
proportion and takes that voter's first alternative. -/
theorem theorem2 (R₀ : A ≃ Fin (m + 3)) (hm : 1 ≤ m)
    (hPP : ∀ N : Finset V, N.Nonempty → PattanaikPeleg A m N)
    (hempty : ∀ (N : Finset V) P x, N.Nonempty → f N ∅ P x = 0) (hno : ∀ B P x, f ∅ B P x = 0) :
    BothFull f ↔ ∃ w : Finset V → V → ℝ, (∀ N, ∀ i ∈ N, 0 ≤ w N i) ∧
      (∀ N : Finset V, N.Nonempty → ∑ i ∈ N, w N i = 1) ∧ TwoDirectionsLotteries.Proportional w ∧
      ∀ N B P x, f N B P x = draw (w N) N B P x := by
  classical
  constructor
  · intro hf
    have hex : ∀ N : Finset V, ∃ w : V → ℝ, (∀ i ∈ N, 0 ≤ w i) ∧ (N.Nonempty → ∑ i ∈ N, w i = 1 ∧
        ∀ B P, B.Nonempty → B ≠ univ → ∀ x, f N B P x = draw w N B P x) := fun N => by
      by_cases hN : N.Nonempty
      · obtain ⟨w, a, b, c⟩ := weights hf hN (hPP N hN)
        exact ⟨w, a, fun _ => ⟨b, c⟩⟩
      · exact ⟨0, fun _ _ => le_rfl, fun h => absurd h hN⟩
    choose w h0 hw using hex
    have h1 := fun N hN => (hw N hN).1
    have h2 := fun N hN => (hw N hN).2
    have hp := proportional hf R₀ hm h0 h1 h2
    refine ⟨w, h0, h1, hp, fun N B P x => ?_⟩
    rcases N.eq_empty_or_nonempty with rfl | hN
    · rw [hno]; simp [draw]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [hempty N P x hN]; simp [draw, First]
    by_cases hu : B = univ
    · rw [hu]; exact whole hf R₀ h0 h1 h2 hp P _ N rfl hN x
    · exact h2 N hN B P hB hu x
  · rintro ⟨w, h0, h1, hp, h⟩
    refine ⟨fun N B P P' hP => ?_, fun i B P x hx a => ?_, fun N₁ N₂ B P hn1 hn2 hB hd => ?_,
      fun N P hN => ?_⟩
    · funext x
      rw [h, h]
      exact sum_congr rfl fun i hi => by
        congr 1; exact if_congr (agree_first (hP i hi) x) rfl rfl
    · have hs := h1 {i} (singleton_nonempty i)
      rw [sum_singleton] at hs
      rw [h, draw, sum_singleton, hs, one_mul]
      exact if_congr ⟨fun h' => first_unique h' hx, fun e => e ▸ hx⟩ rfl rfl
    · choose top htop using fun i => exists_first (P i) hB
      have h3 := (between_iff (A := Fin 3) h0 h1 (x := 0) (y := 1) (z := 2) (by decide) (by decide)
        (by decide)).2 hp
      have hs : ∑ j ∈ N₁, w (N₁ ∪ N₂) j + ∑ j ∈ N₂, w (N₁ ∪ N₂) j = 1 := by
        rw [← sum_union hd, h1 _ (hn1.mono subset_union_left)]
      have p1 : 0 ≤ ∑ j ∈ N₁, w (N₁ ∪ N₂) j :=
        sum_nonneg fun j hj => h0 _ j (mem_union_left _ hj)
      have p2 : 0 ≤ ∑ j ∈ N₂, w (N₁ ∪ N₂) j :=
        sum_nonneg fun j hj => h0 _ j (mem_union_right _ hj)
      refine ⟨_, p1, by linarith, fun a => ?_⟩
      rw [show 1 - ∑ j ∈ N₁, w (N₁ ∪ N₂) j = ∑ j ∈ N₂, w (N₁ ∪ N₂) j by linarith, h, h, h]
      unfold draw
      rw [sum_union hd, mul_sum, mul_sum]
      congr 1
      · exact sum_congr rfl fun j hj => by rw [hp _ N₁ subset_union_left j hj, mul_assoc]
      · exact sum_congr rfl fun j hj => by rw [hp _ N₂ subset_union_right j hj, mul_assoc]
    · obtain ⟨μ, m0, m1, hμ⟩ := drawn_agendas N (w N) (h0 N) (h1 N hN) P
      exact ⟨μ, m0, m1, fun B _ x => by rw [h]; exact hμ B x⟩

end LotteriesBothDirections
