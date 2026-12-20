module

public import Mathlib

@[expose] public section

/-!
# The rational diagonal against strategists who randomise

The statements of *Loops inside a System* (`notes/loops/loops-in-systems.md`, Section 10a). The
form is `g : A → B → X`; the strategist chooses in `A` with utility `u`, the opponent in `B` with
utility `v`, reads the lottery `β` of the strategist and answers with a best reply to it.

* `Right g u v β`: at every best reply of the opponent to `β`, every strategy in the support of
  `β` is a best reply.
* `Steers g v y L D`: in every column of `D` the first entry of the list `L` that differs from
  `y` is worse than `y` for the opponent.
* `right_of_steers` (Theorem 1, first half): such a list gives a lottery that is right, for the
  given utility of the opponent.
* `steers_of_right` (Theorem 1, second half): at utilities whose gaps grow fast enough, a lottery
  that is right gives such a list: its support, by falling weight.
* `not_tight_keeps` (Proposition 2): on a finite form that is not tight there are injective
  utilities at which no lottery is right.
* `strike_out` (Proposition 3): in the form with rows bbc, cac, cba, baa, where the opponent
  strikes out one outcome and the strategist chooses from the other two, some lottery is right
  for all injective utilities, the opponent can impose no outcome, and at one pair of orders no
  single strategy is right.
* `lottery_best`, `universal_iff`, `universal_exists`: Section 10, Theorem 9 with lotteries as
  weights. A lottery has the largest expected utility against `c` exactly when every strategy of
  its support is a best reply to `c`.
* `prop10a`, `prop10a_lottery`: Proposition 10 (a), a form with a rational diagonal against single
  strategies at exactly the orders in which y is best for the opponent and worst for the
  strategist, and with none against lotteries.
* `best_is_answer`, `window`, `window_ends`: Section 10b, two opponents who answer each other.
-/

namespace LotteryLists

open Finset

variable {A B X : Type*}

/-- The mean utility of column `c` for the opponent. -/
def mean [Fintype A] (g : A → B → X) (v : X → ℝ) (β : A → ℝ) (c : B) : ℝ := ∑ b, β b * v (g b c)

/-- `β` is a lottery. -/
def IsLottery [Fintype A] (β : A → ℝ) : Prop := (∀ b, 0 ≤ β b) ∧ ∑ b, β b = 1

/-- `β` is a best reply to every best reply of the opponent to it. -/
def Right [Fintype A] (g : A → B → X) (u v : X → ℝ) (β : A → ℝ) : Prop :=
  ∀ c, (∀ c', mean g v β c' ≤ mean g v β c) → ∀ b, 0 < β b → ∀ x, u (g x c) ≤ u (g b c)

/-- In every column of `D`, the first entry of the list that differs from `y` is worse than `y`. -/
def Steers (g : A → B → X) (v : X → ℝ) (y : X) : List A → (B → Prop) → Prop
  | [], _ => True
  | b :: L, D => (∀ c, D c → g b c = y ∨ v (g b c) < v y) ∧
      Steers g v y L fun c => D c ∧ g b c = y

/-! ## A list gives a lottery -/

theorem steers_lottery [Fintype A] [Finite B] {g : A → B → X} {v : X → ℝ} {y : X} :
    ∀ (L : List A) (D : B → Prop), L ≠ [] → Steers g v y L D →
      ∃ β : A → ℝ, IsLottery β ∧ (∀ b, 0 < β b ↔ b ∈ L) ∧
        ∀ c, D c → (∀ b ∈ L, g b c = y) ∨ mean g v β c < v y := by
  classical
  intro L
  induction L with
  | nil => intro D h; exact absurd rfl h
  | cons b L ih =>
    intro D _ hS
    obtain ⟨h1, h2⟩ := hS
    by_cases hL : L = []
    · subst hL
      refine ⟨Pi.single b 1, ⟨fun a => ?_, by simp⟩, fun a => ?_, fun c hc => ?_⟩
      · by_cases h : a = b
        · subst h; simp
        · simp [h]
      · by_cases h : a = b
        · subst h; simp
        · simp [h]
      · rcases h1 c hc with h | h
        · left; simpa using h
        · right; simpa [mean, Pi.single_apply] using h
    obtain ⟨β, ⟨hβ0, hβ1⟩, hβs, hβ⟩ := ih _ hL h2
    -- for a small weight ε on β, every column closed by `b` stays below `y`
    have hε : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ c, v (g b c) < v y →
        (1 - ε) * v (g b c) + ε * mean g v β c < v y := by
      have : ∀ c, ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → v (g b c) < v y →
          (1 - ε) * v (g b c) + ε * mean g v β c < v y := by
        intro c
        by_cases hc : v (g b c) < v y
        · refine ⟨(v y - v (g b c)) / (|mean g v β c - v (g b c)| + 1),
            div_pos (by linarith) (by positivity), fun ε h0 h _ => ?_⟩
          rw [lt_div_iff₀ (by positivity)] at h
          have := mul_le_mul_of_nonneg_left (le_abs_self (mean g v β c - v (g b c))) h0.le
          nlinarith
        · exact ⟨1, one_pos, fun _ _ _ h => absurd h hc⟩
      choose δ hδ0 hδ using this
      cases nonempty_fintype B
      obtain ⟨ε, h0, h⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ c, ε < δ c := by
        by_cases hB : Nonempty B
        · obtain ⟨c₀, hc₀⟩ := Finite.exists_min δ
          refine ⟨min 1 (δ c₀) / 2, half_pos (lt_min one_pos (hδ0 _)), ?_, fun c => ?_⟩
          · have := min_le_left 1 (δ c₀); linarith
          · have := min_le_right 1 (δ c₀); have := hc₀ c; have := hδ0 c₀
            have : 0 < min 1 (δ c₀) := lt_min one_pos (hδ0 _)
            linarith
        · exact ⟨1 / 2, by norm_num, by norm_num, fun c => absurd ⟨c⟩ hB⟩
      exact ⟨ε, h0, h.1, fun c hc => hδ c ε h0 (h.2 c) hc⟩
    obtain ⟨ε, h0, h1', hε⟩ := hε
    let γ : A → ℝ := fun a => (1 - ε) * (if a = b then 1 else 0) + ε * β a
    have hm : ∀ c, mean g v γ c = (1 - ε) * v (g b c) + ε * mean g v β c := by
      intro c
      simp only [mean, γ, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      simp
    refine ⟨γ, ⟨fun a => ?_, ?_⟩, fun a => ?_, fun c hc => ?_⟩
    · have := hβ0 a
      dsimp only [γ]
      split_ifs <;> nlinarith [mul_nonneg h0.le this]
    · simp [γ, sum_add_distrib, ← mul_sum, hβ1]
    · have ha := hβ0 a
      have hs := hβs a
      dsimp only [γ]
      by_cases hab : a = b
      · simp only [hab, ite_true, List.mem_cons, true_or, iff_true]
        have := mul_nonneg h0.le (hβ0 b)
        linarith
      · simp only [hab, ite_false, mul_zero, zero_add, List.mem_cons, false_or]
        rw [← hs]
        exact ⟨fun h => pos_of_mul_pos_right h h0.le, fun h => mul_pos h0 h⟩
    · rcases h1 c hc with h | h
      · rcases hβ c ⟨hc, h⟩ with h' | h'
        · left
          rintro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          exacts [h, h' a ha]
        · right
          rw [hm, h]
          nlinarith
      · right
        rw [hm]
        exact hε c h

/-- **Theorem 1, first half.** A list that steers the opponent to `y`, with a column in which all
its entries are `y`, and with `y` the strategist's best outcome in every such column, gives a
lottery that is right. -/
theorem right_of_steers [Fintype A] [Finite B] {g : A → B → X} {u v : X → ℝ} {y : X} {L : List A}
    (hL : L ≠ []) (hS : Steers g v y L fun _ => True) (c₀ : B) (h₀ : ∀ b ∈ L, g b c₀ = y)
    (hy : ∀ c, (∀ b ∈ L, g b c = y) → ∀ x, u (g x c) ≤ u y) :
    ∃ β, IsLottery β ∧ Right g u v β := by
  obtain ⟨β, hβ, hs, h⟩ := steers_lottery L _ hL hS
  refine ⟨β, hβ, fun c hc b hb x => ?_⟩
  have e : mean g v β c₀ = v y := by
    have : ∀ a, β a * v (g a c₀) = β a * v y := fun a => by
      by_cases ha : a ∈ L
      · rw [h₀ a ha]
      · have : β a = 0 := le_antisymm (not_lt.1 fun h => ha ((hs a).1 h)) (hβ.1 a)
        simp [this]
    simp only [mean, this, ← sum_mul, hβ.2, one_mul]
  rcases h c trivial with h' | h'
  · rw [h' b ((hs b).1 hb)]
    exact hy c h' x
  · have := hc c₀
    rw [e] at this
    exact absurd h' (not_lt.2 this)

/-! ## A lottery gives a list -/

/-- The step of the converse, along a list of falling weight. `G o` bounds the gaps: every outcome
better than `y` is better by more than `|L|` times what any outcome can be worse by. -/
theorem steers_of_sum {g : A → B → X} {v : X → ℝ} (hv : Function.Injective v) {y : X} {β : A → ℝ}
    {w : ℝ} (hw : 0 ≤ w) (hlow : ∀ o, v y - w ≤ v o) {n : ℕ}
    (hgap : ∀ o, v y < v o → n * w < v o - v y) :
    ∀ (L : List A) (D : B → Prop), L.length ≤ n → (∀ b ∈ L, 0 < β b) →
      L.Pairwise (fun a b => β b ≤ β a) →
      (∀ c, D c → (L.map fun b => β b * (v (g b c) - v y)).sum ≤ 0) → Steers g v y L D := by
  intro L
  induction L with
  | nil => intros; trivial
  | cons b L ih =>
    intro D hn hpos hp hsum
    rw [List.pairwise_cons] at hp
    simp only [List.length_cons] at hn
    have hb := hpos b (by simp)
    have key : ∀ c, D c → g b c = y ∨ v (g b c) < v y := by
      intro c hc
      by_contra hne
      push Not at hne
      have hlt : v y < v (g b c) := lt_of_le_of_ne hne.2 fun h => hne.1 (hv h).symm
      have hs := hsum c hc
      simp only [List.map_cons, List.sum_cons] at hs
      have hrest : ∀ M : List A, (∀ a ∈ M, β a ≤ β b ∧ 0 < β a) →
          -(M.length * (β b * w)) ≤ (M.map fun a => β a * (v (g a c) - v y)).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons a M ihM =>
          have h1 := ihM fun x hx => hM x (by simp [hx])
          obtain ⟨ha1, ha2⟩ := hM a (by simp)
          have h2 : -(β b * w) ≤ β a * (v (g a c) - v y) := by
            have := hlow (g a c)
            nlinarith [mul_le_mul_of_nonneg_right ha1 hw]
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
          linarith
      have h1 := hrest L fun a ha => ⟨hp.1 a ha, hpos a (by simp [ha])⟩
      have h2 := mul_lt_mul_of_pos_left (hgap _ hlt) hb
      have h3 : (L.length : ℝ) * (β b * w) ≤ n * (β b * w) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ _).trans hn)
          (mul_nonneg hb.le hw)
      nlinarith
    refine ⟨key, ih _ (by omega) (fun a ha => hpos a (by simp [ha])) hp.2 ?_⟩
    rintro c ⟨hc, hy⟩
    have := hsum c hc
    simpa [hy] using this

/-- **Theorem 1, second half.** If a lottery is right, and every outcome the opponent prefers to
another is better by more than `|A|` times all gaps below, then the support by falling weight is a
list as in `right_of_steers`, for some `y`. -/
theorem steers_of_right [Fintype A] [Finite B] [Nonempty B] {g : A → B → X} {u v : X → ℝ}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hgap : ∀ y o o', v y < v o → (Fintype.card A : ℝ) * (v y - v o') < v o - v y)
    (hlow : ∃ m, ∀ o, v m ≤ v o) {β : A → ℝ} (hβ : IsLottery β) (hR : Right g u v β) :
    ∃ (y : X) (L : List A), L ≠ [] ∧ Steers g v y L (fun _ => True) ∧
      (∃ c₀, ∀ b ∈ L, g b c₀ = y) ∧ ∀ c, (∀ b ∈ L, g b c = y) → ∀ x, u (g x c) ≤ u y := by
  classical
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max (mean g v β)
  obtain ⟨m, hm⟩ := hlow
  obtain ⟨b₀, hb₀⟩ : ∃ b, 0 < β b := by
    by_contra hne
    push Not at hne
    have := sum_nonpos fun b (_ : b ∈ univ) => hne b
    rw [hβ.2] at this
    linarith
  have hconst : ∀ b, 0 < β b → g b c₀ = g b₀ c₀ := fun b hb =>
    hu (le_antisymm (hR c₀ hc₀ b₀ hb₀ b) (hR c₀ hc₀ b hb b₀))
  set y := g b₀ c₀ with hy
  let r : A → A → Prop := fun a b => β b ≤ β a
  let L := (univ.filter fun b => 0 < β b).toList.insertionSort r
  have : Std.Total r := ⟨fun a b => le_total (β b) (β a)⟩
  have : IsTrans A r := ⟨fun a b c h1 h2 => le_trans h2 h1⟩
  have hmem : ∀ b, b ∈ L ↔ 0 < β b := fun b => by simp [L, List.mem_insertionSort]
  have hcon : ∀ c, (∀ b, 0 < β b → g b c = y) → mean g v β c = v y := by
    intro c hc
    have : ∀ a, β a * v (g a c) = β a * v y := fun a => by
      rcases (hβ.1 a).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [hc a h]
    simp only [mean, this, ← sum_mul, hβ.2, one_mul]
  have e₀ := hcon c₀ hconst
  have hsumL : ∀ c, (L.map fun b => β b * (v (g b c) - v y)).sum = mean g v β c - v y := by
    intro c
    have h1 : (L.map fun b => β b * (v (g b c) - v y)).sum
        = ∑ b with 0 < β b, β b * (v (g b c) - v y) := by
      rw [← Finset.sum_map_toList]
      exact (List.Perm.map _ (List.perm_insertionSort r _)).sum_eq
    rw [h1, sum_filter_of_ne fun b _ h => lt_of_le_of_ne (hβ.1 b) fun h0 => h (by simp [← h0])]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hβ.2, one_mul, mean]
  refine ⟨y, L, fun h => ?_, ?_, ⟨c₀, fun b hb => hconst b ((hmem b).1 hb)⟩, fun c hc x => ?_⟩
  · have := (hmem b₀).2 hb₀
    rw [h] at this
    simp at this
  · refine steers_of_sum hv (β := β) (w := v y - v m) (by linarith [hm y]) (fun o => by
      linarith [hm o]) (n := Fintype.card A) (fun o ho => hgap y o m ho) L _ ?_
      (fun b hb => (hmem b).1 hb) (List.pairwise_insertionSort r _) fun c _ => ?_
    · simp only [L, List.length_insertionSort, length_toList]
      exact card_le_univ _
    · rw [hsumL]
      linarith [hc₀ c]
  · have hcy : ∀ b, 0 < β b → g b c = y := fun b hb => hc b ((hmem b).2 hb)
    have := hR c (fun c' => by rw [hcon c hcy, ← e₀]; exact hc₀ c') b₀ hb₀ x
    rwa [hcy b₀ hb₀] at this

/-! ## Forms that are not tight -/

/-- **Proposition 2.** If the strategist cannot keep the outcome in `S` and the opponent cannot
keep it out of `S`, there are opposite strict preferences and a utility at which no lottery is
right. -/
theorem not_tight_keeps [Fintype A] [Fintype B] [Nonempty B] [Finite X] (g : A → B → X)
    (S : Set X) (h1 : ¬ ∃ a, ∀ b, g a b ∈ S) (h2 : ¬ ∃ b, ∀ a, g a b ∉ S) :
    ∃ u v : X → ℝ, Function.Injective u ∧ Function.Injective v ∧
      ¬ ∃ β, IsLottery β ∧ Right g u v β := by
  classical
  cases nonempty_fintype X
  let n : ℝ := Fintype.card B
  have hn : 0 < n := by simp [n, Fintype.card_pos]
  let k : ℝ := Fintype.card X
  let e := Fintype.equivFin X
  let d : X → ℝ := fun x => (e x : ℝ) / (2 * (n + 1) * (k + 1))
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hd0 : ∀ x, 0 ≤ d x := fun x => by positivity
  have hd1 : ∀ x, d x * (2 * (n + 1)) < 1 := fun x => by
    have : (e x : ℝ) < k + 1 := by
      have : (e x : ℝ) < k := Nat.cast_lt.2 (e x).2
      linarith
    dsimp only [d]
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith
  have hdi : Function.Injective d := fun x x' h => by
    dsimp only [d] at h
    rw [div_left_inj₀ (by positivity)] at h
    exact e.injective (Fin.ext (by exact_mod_cast h))
  let v : X → ℝ := fun x => (if x ∈ S then 0 else 1) + d x
  have hdl : ∀ x, d x < 1 := fun x => by nlinarith [hd0 x, hd1 x]
  have hvi : Function.Injective v := fun x x' h => by
    dsimp only [v] at h
    have := hd0 x; have := hd0 x'; have := hdl x; have := hdl x'
    by_cases hx : x ∈ S <;> by_cases hx' : x' ∈ S <;> simp only [hx, hx', ite_true, ite_false] at h
    · exact hdi (by linarith)
    · linarith
    · linarith
    · exact hdi (by linarith)
  refine ⟨fun x => -v x, v, fun x x' h => hvi (neg_injective h), hvi, ?_⟩
  rintro ⟨β, hβ, hR⟩
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max (mean g v β)
  obtain ⟨b₀, hb₀⟩ : ∃ b, 0 < β b := by
    by_contra hne
    push Not at hne
    have := sum_nonpos fun b (_ : b ∈ univ) => hne b
    rw [hβ.2] at this
    linarith
  have hmin : ∀ b, 0 < β b → ∀ x, v (g b c₀) ≤ v (g x c₀) := fun b hb x => by
    have := hR c₀ hc₀ b hb x
    linarith
  set y := g b₀ c₀
  have e₀ : mean g v β c₀ = v y := by
    have : ∀ a, β a * v (g a c₀) = β a * v y := fun a => by
      rcases (hβ.1 a).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [le_antisymm (hmin a h b₀) (hmin b₀ hb₀ a)]
    simp only [mean, this, ← sum_mul, hβ.2, one_mul]
  by_cases hy : y ∈ S
  · -- every column leaves `S` with a small probability, so some strategy never does
    have hcol : ∀ c, ∑ b, β b * (if g b c ∈ S then 0 else 1) ≤ d y := by
      intro c
      have h := hc₀ c
      rw [e₀] at h
      have : v y = d y := by simp [v, hy]
      rw [this] at h
      refine le_trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hβ.1 b)) h
      have := hd0 (g b c)
      dsimp only [v]
      linarith
    have hone : ∀ b, β b ≤ β b * ∑ c, (if g b c ∈ S then (0 : ℝ) else 1) := by
      intro b
      refine le_mul_of_one_le_right (hβ.1 b) ?_
      push Not at h1
      obtain ⟨c, hc⟩ := h1 b
      calc (1 : ℝ) = if g b c ∈ S then 0 else 1 := by simp [hc]
        _ ≤ _ := single_le_sum (f := fun c => if g b c ∈ S then (0 : ℝ) else 1)
          (fun c _ => by split_ifs <;> norm_num) (mem_univ c)
    have : (1 : ℝ) ≤ n * d y := by
      calc (1 : ℝ) = ∑ b, β b := hβ.2.symm
        _ ≤ ∑ b, β b * ∑ c, (if g b c ∈ S then (0 : ℝ) else 1) := sum_le_sum fun b _ => hone b
        _ = ∑ c, ∑ b, β b * (if g b c ∈ S then (0 : ℝ) else 1) := by
          simp_rw [mul_sum]; exact sum_comm
        _ ≤ ∑ _c : B, d y := sum_le_sum fun c _ => hcol c
        _ = n * d y := by simp [n]
    nlinarith [hd1 y, hd0 y]
  · refine h2 ⟨c₀, fun a ha => ?_⟩
    have := hmin b₀ hb₀ a
    have h3 : v (g a c₀) = d (g a c₀) := by simp [v, ha]
    have h4 : v y = 1 + d y := by simp [v, hy]
    rw [h3] at this
    have h5 : v (g b₀ c₀) = 1 + d y := h4
    linarith [hdl (g a c₀), hd0 y]

/-! ## Strike out one outcome, then choose -/

/-- Outcomes a, b, c are 0, 1, 2. The columns leave {b, c}, {a, b}, {a, c}. -/
def strike : Fin 4 → Fin 3 → Fin 3 := ![![1, 1, 2], ![2, 0, 2], ![2, 1, 0], ![1, 0, 0]]

/-- The opponent can impose no outcome. -/
theorem strike_imposes_none : ∀ c x, ∃ b, strike b c ≠ x := by decide

/-- With the strategist's order a, c, b and the opponent's b, c, a no single strategy is right. -/
theorem strike_diagonal (u v : Fin 3 → ℝ) (h1 : u 1 < u 2) (h2 : u 2 < u 0) (h3 : v 0 < v 2)
    (h4 : v 2 < v 1) (b : Fin 4) :
    ¬ ∀ c, (∀ c', v (strike b c') ≤ v (strike b c)) →
      ∀ x, u (strike x c) ≤ u (strike b c) := by
  intro h
  fin_cases b
  · have := h 0 (by intro c'; fin_cases c' <;> simp [strike]; linarith) 1
    simp [strike] at this; linarith
  · have := h 2 (by intro c'; fin_cases c' <;> simp [strike]; linarith) 2
    simp [strike] at this; linarith
  · have := h 1 (by intro c'; fin_cases c' <;> simp [strike] <;> linarith) 1
    simp [strike] at this; linarith
  · have := h 0 (by intro c'; fin_cases c' <;> simp [strike] <;> linarith) 1
    simp [strike] at this; linarith

set_option maxHeartbeats 4000000 in
-- the 36 pairs of orders are tried against twelve lists
/-- **Proposition 3.** In this form some lottery is right for all strict preferences and all
utilities of the opponent. -/
theorem strike_out (u v : Fin 3 → ℝ) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ β, IsLottery β ∧ Right strike u v β := by
  have one : ∀ (b : Fin 4) (c₀ : Fin 3),
      (∀ c, strike b c = strike b c₀ ∨ v (strike b c) < v (strike b c₀)) →
      (∀ c, strike b c = strike b c₀ → ∀ x, u (strike x c) ≤ u (strike b c₀)) →
      ∃ β, IsLottery β ∧ Right strike u v β := fun b c₀ h1 h2 =>
    right_of_steers (L := [b]) (by simp) ⟨fun c _ => h1 c, trivial⟩ c₀ (by simp)
      fun c hc => h2 c (by simpa using hc)
  have two : ∀ (a b : Fin 4) (c₀ : Fin 3), strike b c₀ = strike a c₀ →
      (∀ c, strike a c = strike a c₀ ∨ v (strike a c) < v (strike a c₀)) →
      (∀ c, strike a c = strike a c₀ →
        strike b c = strike a c₀ ∨ v (strike b c) < v (strike a c₀)) →
      (∀ c, strike a c = strike a c₀ → strike b c = strike a c₀ →
        ∀ x, u (strike x c) ≤ u (strike a c₀)) →
      ∃ β, IsLottery β ∧ Right strike u v β := fun a b c₀ h0 h1 h2 h3 =>
    right_of_steers (L := [a, b]) (by simp)
      ⟨fun c _ => h1 c, fun c hc => h2 c hc.2, trivial⟩ c₀ (by simpa using h0)
      fun c hc => h3 c (hc a (by simp)) (hc b (by simp))
  have u01 := hu.ne (show (0 : Fin 3) ≠ 1 by decide)
  have u02 := hu.ne (show (0 : Fin 3) ≠ 2 by decide)
  have u12 := hu.ne (show (1 : Fin 3) ≠ 2 by decide)
  have v01 := hv.ne (show (0 : Fin 3) ≠ 1 by decide)
  have v02 := hv.ne (show (0 : Fin 3) ≠ 2 by decide)
  have v12 := hv.ne (show (1 : Fin 3) ≠ 2 by decide)
  -- one or two strategies suffice at each of the 36 pairs of orders
  rcases lt_or_gt_of_ne u01 with a1 | a1 <;> rcases lt_or_gt_of_ne u02 with a2 | a2 <;>
  rcases lt_or_gt_of_ne u12 with a3 | a3 <;> rcases lt_or_gt_of_ne v01 with b1 | b1 <;>
  rcases lt_or_gt_of_ne v02 with b2 | b2 <;> rcases lt_or_gt_of_ne v12 with b3 | b3 <;>
  first
  | (exfalso; linarith)
  | (refine one 0 0 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 0 2 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 1 0 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 1 1 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 2 0 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 2 1 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 2 2 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 3 0 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine one 3 1 ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine two 1 2 0 ?_ ?_ ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine two 0 2 1 ?_ ?_ ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)
  | (refine two 3 2 2 ?_ ?_ ?_ ?_ <;> simp [strike, Fin.forall_fin_succ] <;> grind)

/-! ### Section 10: lotteries as weights -/

/-- A lottery has the largest expected utility exactly when its support consists of best replies. -/
theorem lottery_best [Fintype A] {β : A → ℝ} (hβ : IsLottery β) (w : A → ℝ) :
    (∀ β', IsLottery β' → ∑ b, β' b * w b ≤ ∑ b, β b * w b) ↔ ∀ b, 0 < β b → ∀ x, w x ≤ w b := by
  classical
  constructor
  · intro h b hb x
    have hne : Nonempty A := ⟨b⟩
    obtain ⟨m, hm⟩ := Finite.exists_max w
    have h1 := h (Pi.single m 1) ⟨fun a => by
      by_cases ha : a = m
      · subst ha; simp
      · simp [ha], by simp⟩
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true] at h1
    have h2 : ∑ a, β a * (w m - w a) ≤ 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hβ.2, one_mul]
      linarith
    have h3 : β b * (w m - w b) ≤ 0 := le_trans
      (single_le_sum (f := fun a => β a * (w m - w a))
        (fun a _ => mul_nonneg (hβ.1 a) (sub_nonneg.2 (hm a))) (mem_univ b)) h2
    have h4 : w m ≤ w b := by
      by_contra h5
      exact absurd (mul_pos hb (sub_pos.2 (not_le.1 h5))) (not_lt.2 h3)
    exact (hm x).trans h4
  · intro h β' hβ'
    obtain ⟨b, hb⟩ : ∃ b, 0 < β b := by
      by_contra h0
      push Not at h0
      have := sum_nonpos fun b (_ : b ∈ univ) => h0 b
      rw [hβ.2] at this
      linarith
    have e1 : ∑ a, β a * w a = w b := by
      rw [← one_mul (w b), ← hβ.2, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rcases (hβ.1 a).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · rw [le_antisymm (h b hb a) (h a h0 b)]
    rw [e1, ← one_mul (w b), ← hβ'.2, sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h b hb a) (hβ'.1 a)

/-- **Theorem 9.** If the answers allowed do not depend on the lottery, it is a best reply to all of
them exactly when every strategy of its support is. -/
theorem universal_iff {C : Type*} [Fintype A] (pay : A → C → ℝ) (Al : C → Prop) {β : A → ℝ}
    (hβ : IsLottery β) :
    (∀ c, Al c → ∀ β', IsLottery β' → ∑ b, β' b * pay b c ≤ ∑ b, β b * pay b c) ↔
      ∀ b, 0 < β b → ∀ c, Al c → ∀ x, pay x c ≤ pay b c := by
  constructor
  · exact fun h b hb c hc => (lottery_best hβ fun b => pay b c).1 (h c hc) b hb
  · exact fun h c hc => (lottery_best hβ fun b => pay b c).2 fun b hb => h b hb c hc

/-- So there is such a lottery exactly when there is such a strategy. -/
theorem universal_exists {C : Type*} [Fintype A] (pay : A → C → ℝ) (Al : C → Prop) :
    (∃ β, IsLottery β ∧
        ∀ c, Al c → ∀ β', IsLottery β' → ∑ b, β' b * pay b c ≤ ∑ b, β b * pay b c) ↔
      ∃ b, ∀ c, Al c → ∀ x, pay x c ≤ pay b c := by
  classical
  constructor
  · rintro ⟨β, hβ, h⟩
    obtain ⟨b, hb⟩ : ∃ b, 0 < β b := by
      by_contra h0
      push Not at h0
      have := sum_nonpos fun b (_ : b ∈ univ) => h0 b
      rw [hβ.2] at this
      linarith
    exact ⟨b, (universal_iff pay Al hβ).1 h b hb⟩
  · rintro ⟨b, h⟩
    have hβ : IsLottery (Pi.single b 1 : A → ℝ) := ⟨fun a => by
      by_cases ha : a = b
      · subst ha; simp
      · simp [ha], by simp⟩
    refine ⟨_, hβ, (universal_iff pay Al hβ).2 fun a ha => ?_⟩
    by_cases hab : a = b
    · subst hab; exact h
    · simp [hab] at ha

/-- The form of Proposition 10 (a), with the outcomes x = 0, y = 1, z = 2: the rows T, M, B are
zyy, yyx, yyy. -/
def steer : Fin 3 → Fin 3 → Fin 3 := ![![2, 1, 1], ![1, 1, 0], ![1, 1, 1]]

/-- **Proposition 10 (a)**, single strategies: no row is a best reply to every best reply to it
exactly when y is the best outcome of the opponent and the worst of the strategist. -/
theorem prop10a {u v : Fin 3 → ℝ} (hu : Function.Injective u) (hv : Function.Injective v) :
    (∀ b, ¬∀ c, (∀ c', v (steer b c') ≤ v (steer b c)) → ∀ x, u (steer x c) ≤ u (steer b c)) ↔
      (v 0 < v 1 ∧ v 2 < v 1) ∧ u 1 < u 0 ∧ u 1 < u 2 := by
  have v01 : v 0 ≠ v 1 := hv.ne (by decide)
  have v21 : v 2 ≠ v 1 := hv.ne (by decide)
  have u01 : u 0 ≠ u 1 := hu.ne (by decide)
  have u21 : u 2 ≠ u 1 := hu.ne (by decide)
  simp only [Fin.forall_fin_succ, steer]
  simp
  grind

/-- **Proposition 10 (a)**, lotteries: there every lottery that gives weight to T and to M is right, and c₂ is
the only best reply to it. -/
theorem prop10a_lottery {u v : Fin 3 → ℝ} (h0 : v 0 < v 1) (h2 : v 2 < v 1) {β : Fin 3 → ℝ}
    (hT : 0 < β 0) (hM : 0 < β 1) :
    (∀ c, (∀ c', mean steer v β c' ≤ mean steer v β c) → c = 1) ∧ Right steer u v β := by
  have hc : ∀ c, (∀ c', mean steer v β c' ≤ mean steer v β c) → c = 1 := by
    intro c hc
    have h := hc 1
    fin_cases c
    · simp [mean, steer, Fin.sum_univ_three] at h
      exact absurd (mul_lt_mul_of_pos_left h2 hT) (not_lt.2 h)
    · rfl
    · simp [mean, steer, Fin.sum_univ_three] at h
      exact absurd (mul_lt_mul_of_pos_left h0 hM) (not_lt.2 h)
  refine ⟨hc, fun c h b _ x => ?_⟩
  rw [hc c h]
  fin_cases b <;> fin_cases x <;> simp [steer]

/-! ### Two opponents who answer each other (Section 10b) -/

/-- **Proposition 4 (a).** Two opponents with one utility: a pair of actions that is best for
them among all pairs is one from which neither gains by changing alone. So two such opponents
have every answer of one opponent who chooses both actions. -/
theorem best_is_answer {B₁ B₂ : Type*} (w : B₁ → B₂ → ℝ) (c₁ : B₁) (c₂ : B₂)
    (h : ∀ d₁ d₂, w d₁ d₂ ≤ w c₁ c₂) : (∀ d₁, w d₁ c₂ ≤ w c₁ c₂) ∧ ∀ d₂, w c₁ d₂ ≤ w c₁ c₂ :=
  ⟨fun d₁ => h d₁ c₂, fun d₂ => h c₁ d₂⟩

/-- **Proposition 5.** The form with rows `c b a b` and `b c c b` over the answers Ll, Lr, Rl,
Rr, with the weight `p` on the first row and one utility `u a > u b > u c` for both opponents.
For weights between the two bounds, Rr is an answer and no other pair is. -/
theorem window (ua ub uc p : ℝ) (hbc : uc < ub) (hp : p < 1)
    (lo : ub - uc < p * (ua + ub - 2 * uc)) (hi : p * (ua - uc) < ub - uc) :
    let Ll := p * uc + (1 - p) * ub
    let Lr := p * ub + (1 - p) * uc
    let Rl := p * ua + (1 - p) * uc
    let Rr := ub
    (Lr ≤ Rr ∧ Rl ≤ Rr) ∧ ¬ (Rl ≤ Ll ∧ Lr ≤ Ll) ∧ ¬ (Rr ≤ Lr ∧ Ll ≤ Lr) ∧ ¬ (Ll ≤ Rl ∧ Rr ≤ Rl) := by
  intro Ll Lr Rl Rr
  simp only [Ll, Lr, Rl, Rr]
  refine ⟨⟨by nlinarith, by nlinarith⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [h.1]
  · nlinarith [h.1]
  · nlinarith [h.2]

/-- Below the lower bound Ll is an answer, and from the upper bound on Rl is one. -/
theorem window_ends (ua ub uc p : ℝ) (hbc : uc < ub) (h0 : 0 ≤ p) :
    (p * (ua + ub - 2 * uc) ≤ ub - uc → p ≤ 1 / 2 →
      p * ua + (1 - p) * uc ≤ p * uc + (1 - p) * ub ∧ p * ub + (1 - p) * uc ≤ p * uc + (1 - p) * ub) ∧
    (ub - uc ≤ p * (ua - uc) → ub ≤ ua →
      p * uc + (1 - p) * ub ≤ p * ua + (1 - p) * uc ∧ ub ≤ p * ua + (1 - p) * uc) := by
  refine ⟨fun h hp => ⟨by nlinarith, by nlinarith⟩, fun h hab => ⟨by nlinarith, by nlinarith⟩⟩

end LotteryLists
